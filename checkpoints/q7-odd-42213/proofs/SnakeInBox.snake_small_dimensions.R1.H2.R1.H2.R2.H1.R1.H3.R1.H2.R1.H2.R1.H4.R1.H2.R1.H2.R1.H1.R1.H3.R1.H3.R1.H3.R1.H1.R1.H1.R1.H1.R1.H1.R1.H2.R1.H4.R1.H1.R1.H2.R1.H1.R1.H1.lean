import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2430152 : Store4 := (node (node (node (node (node (lf 57349) (lf 5302181903) (lf 1153061708313116862) (lf 57349)) (node (lf 85771907383428) (lf 972895731106496662) (lf 3293533) (lf 85771907383428)) (node (lf 16040468655) (lf 15436906723) (lf 138553901154406) (lf 16040468655)) (node (lf 125908377215173) (lf 13503584176538181550126) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 1543577607) (lf 53331750395977) (lf 3178761) (lf 1543577607)) (node (lf 102265051635858) (lf 53332555817045) (lf 3342715) (lf 102265051635858)) (node (lf 4094058517) (lf 56631493189671) (lf 4094058517) (lf 4094058517)) (node (lf 12027736546106405347334) (lf 1007699) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 9731907717) (lf 6107603027) (lf 3227943) (lf 9731907717)) (node (lf 1892519) (lf 53332690034775) (lf 1638472) (lf 1892519)) (node (lf 8389107771) (lf 7047274569) (lf 8389107771) (lf 8389107771)) (node (lf 468418346611163144) (lf 8389615675) (lf 468418346611163144) (lf 468418346611163144))) (node (node (lf 10403094675) (lf 118761551708356) (lf 3342661) (lf 10403094675)) (node (lf 3020201997) (lf 1144036915530088654) (lf 123159530176596) (lf 3020201997)) (node (lf 17114325167) (lf 7315497005) (lf 17114325167) (lf 17114325167)) (node (lf 6241787981) (lf 140754468946108) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 1204359) (lf 14027448519) (lf 17249059040) (lf 1204359)) (node (lf 5838659591) (lf 123709622509769) (lf 3318163) (lf 5838659591)) (node (lf 1450033) (lf 57731139018789) (lf 1450033) (lf 1450033)) (node (lf 125908377182341) (lf 131407076245678) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 4764917767) (lf 6510223433) (lf 3211543) (lf 4764917767)) (node (lf 846764701413179532) (lf 53332555767885) (lf 117657408552976) (lf 846764701413179532)) (node (lf 4026941460) (lf 495453140528185382) (lf 4026941460) (lf 4026941460)) (node (lf 118210990497927) (lf 679987) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 95118293082253) (lf 14430150867) (lf 3195179) (lf 95118293082253)) (node (lf 1044931881714614408) (lf 69825498701903) (lf 1867876) (lf 1044931881714614408)) (node (lf 499741) (lf 7047258185) (lf 499741) (lf 499741)) (node (lf 8560262142083443769540) (lf 17114833147) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 1220629) (lf 118761551593620) (lf 3342663) (lf 1220629)) (node (lf 12684992677) (lf 6510313552) (lf 139652204838996) (lf 12684992677)) (node (lf 507952) (lf 139104127590573) (lf 507952) (lf 507952)) (node (lf 7315628109) (lf 69827243663423) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 2483101701) (lf 16040714439) (lf 3195139) (lf 2483101701)) (node (lf 1543675913) (lf 1794139) (lf 3260781) (lf 1543675913)) (node (lf 401425) (lf 468429893160960036) (lf 401425) (lf 401425)) (node (lf 56630151028807) (lf 7449747505) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 13355901063) (lf 123709085573321) (lf 3244315) (lf 13355901063)) (node (lf 6778298373) (lf 68725718556749) (lf 1277980) (lf 6778298373)) (node (lf 104465551376534) (lf 1044962122311188646) (lf 104465551376534) (lf 104465551376534)) (node (lf 963883583378350214) (lf 2056371) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 7674638247921714299016) (lf 14430134419) (lf 3326251) (lf 7674638247921714299016)) (node (lf 1433773) (lf 12913288357932669026382) (lf 116561655005256) (lf 1433773)) (node (lf 139100906021021) (lf 15638257865) (lf 139100906021021) (lf 139100906021021)) (node (lf 745549) (lf 17114816699) (lf 745549) (lf 745549))) (node (node (lf 237589) (lf 52232641372183) (lf 3260747) (lf 237589)) (node (lf 1433647) (lf 1153045214564909216) (lf 138552827412566) (lf 1433647)) (node (lf 55530505183301) (lf 8523735143) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906480325) (lf 69827176415294) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 13221568645) (lf 53331750412361) (lf 3293443) (lf 13221568645)) (node (lf 163848) (lf 6376087635) (lf 3285391) (lf 163848)) (node (lf 417811) (lf 1062977070778040484) (lf 417811) (lf 417811)) (node (lf 56630687948871) (lf 60480388137008) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 4899020805) (lf 1008921229322191048) (lf 3227941) (lf 4899020805)) (node (lf 1368103) (lf 105181121531399715726917660) (lf 125354795368476) (lf 1368103)) (node (lf 12819341499) (lf 7047274597) (lf 12819341499) (lf 12819341499)) (node (lf 44535120453641) (lf 137454121795762) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 1812127763) (lf 51132995510293) (lf 3350935) (lf 1812127763)) (node (lf 3288703013) (lf 140202833862871) (lf 126457259802696) (lf 3288703013)) (node (lf 8523341883) (lf 7315693645) (lf 8523341883) (lf 8523341883)) (node (lf 1794253) (lf 68727664902204) (lf 1794253) (lf 1794253))) (node (node (lf 5704491029) (lf 51682885550102) (lf 3178845) (lf 5704491029)) (node (lf 4228243495) (lf 1859683) (lf 139653010145376) (lf 4228243495)) (node (lf 11953868503918762827780) (lf 8523735087) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376005711) (lf 140203773386943) (lf 6376005711) (lf 6376005711))))) (node (node (node (node (lf 155653) (lf 7449862223) (lf 1148555359906676926) (lf 155653)) (node (lf 116558232961156) (lf 999917328870719638) (lf 3342685) (lf 116558232961156)) (node (lf 16040452263) (lf 1876069) (lf 139653412798566) (lf 16040452263)) (node (lf 117111478853765) (lf 140203773452495) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 2617319431) (lf 5436448841) (lf 3211529) (lf 2617319431)) (node (lf 270231922305826828) (lf 68725987057755) (lf 1179664) (lf 270231922305826828)) (node (lf 3422855189) (lf 495453140528414790) (lf 3422855189) (lf 3422855189)) (node (lf 12027736550504854511622) (lf 1007667) (lf 12027736550504854511622) (lf 12027736550504854511622))) (node (node (lf 13490004101) (lf 5704933395) (lf 3309863) (lf 13490004101)) (node (lf 15503581351) (lf 69825498701915) (lf 1736788) (lf 15503581351)) (node (lf 4094124061) (lf 7047274569) (lf 4094124061) (lf 4094124061)) (node (lf 468418346611146760) (lf 8523833435) (lf 468418346611146760) (lf 468418346611146760))) (node (node (lf 12013707411) (lf 118761551708308) (lf 3211591) (lf 12013707411)) (node (lf 7315234853) (lf 1843297) (lf 125358553464916) (lf 7315234853)) (node (lf 4228358193) (lf 68726792429645) (lf 4228358193) (lf 4228358193)) (node (lf 7315529805) (lf 139105000063164) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 9798992004) (lf 14966989007) (lf 17249042656) (lf 9798992004)) (node (lf 1252047976952643590) (lf 123709622493385) (lf 3162467) (lf 1252047976952643590)) (node (lf 3288719377) (lf 59930162274341) (lf 3288719377) (lf 3288719377)) (node (lf 1026932878649892996) (lf 139654017433774) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 4765048839) (lf 5436416017) (lf 3277079) (lf 4765048839)) (node (lf 123705863938193) (lf 68725987057749) (lf 125353990062096) (lf 123705863938193)) (node (lf 3355738132) (lf 131407143526599) (lf 3355738132) (lf 3355738132)) (node (lf 127007083520135) (lf 67076786634802) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 113261375774854) (lf 14698586323) (lf 3244331) (lf 113261375774854)) (node (lf 385069) (lf 69825364451415) (lf 1884262) (lf 385069)) (node (lf 1024061) (lf 860233) (lf 1024061) (lf 1024061)) (node (lf 8560226109437932765320) (lf 16980599003) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 172051) (lf 1761367) (lf 3162443) (lf 172051)) (node (lf 15906218149) (lf 123710025179297) (lf 123159664394326) (lf 15906218149)) (node (lf 491568) (lf 139104127393965) (lf 491568) (lf 491568)) (node (lf 3984911095072614285324) (lf 69826438225983) (lf 3984911095072614285324) (lf 3984911095072614285324)))) (node (node (node (lf 4630585349) (lf 16040845519) (lf 3227907) (lf 4630585349)) (node (lf 180244) (lf 6376104027) (lf 3309933) (lf 180244)) (node (lf 11879686289) (lf 486445941139210276) (lf 11879686289) (lf 11879686289)) (node (lf 56630687899719) (lf 7315726385) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1122313) (lf 123709085573265) (lf 3293467) (lf 1122313)) (node (lf 1315106069726666756) (lf 51132995575837) (lf 109961632350236) (lf 1315106069726666756)) (node (lf 4228358203) (lf 1071984270166769830) (lf 4228358203) (lf 4228358203)) (node (lf 1035941177416278150) (lf 1859795) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 7674638256168252833928) (lf 14698569875) (lf 3211583) (lf 7674638256168252833928)) (node (lf 1532079) (lf 12913288357382577635406) (lf 117661166649416) (lf 1532079)) (node (lf 139100905906333) (lf 15638241481) (lf 139100905906333) (lf 139100905906333)) (node (lf 745551) (lf 2072701) (lf 745551) (lf 745551))) (node (node (lf 172037) (lf 51682885648454) (lf 3293515) (lf 172037)) (node (lf 3288719399) (lf 1153045214564843680) (lf 139652339056726) (lf 3288719399)) (node (lf 55531042054213) (lf 7449927759) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906480269) (lf 69826371108926) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 13221601413) (lf 5436465225) (lf 3318163) (lf 13221601413)) (node (lf 1270064576834273307) (lf 4501428942933745877018) (lf 3252619) (lf 1270064576834273307)) (node (lf 1532083) (lf 1044961022799544484) (lf 1532083) (lf 1532083)) (node (lf 56630151012359) (lf 60480119504944) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 4899086345) (lf 941365585509941392) (lf 3309861) (lf 4899086345)) (node (lf 161631296610310) (lf 105181121517887267174711324) (lf 126454307012636) (lf 161631296610310)) (node (lf 12685107355) (lf 7047274597) (lf 12685107355) (lf 12685107355)) (node (lf 44535120437257) (lf 2056315) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 5570224147) (lf 50583239802948) (lf 3178821) (lf 5570224147)) (node (lf 4094042157) (lf 140202833862863) (lf 138551887888456) (lf 4094042157)) (node (lf 8523341871) (lf 7315693613) (lf 8523341871) (lf 8523341871)) (node (lf 1794255) (lf 68727664771132) (lf 1794255) (lf 1794255))) (node (node (lf 5704425477) (lf 118211661586583) (lf 3195229) (lf 5704425477)) (node (lf 7449468967) (lf 6913040483) (lf 126459138850916) (lf 7449468967)) (node (lf 11953940561512800755716) (lf 7449731119) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449747535) (lf 1153061709118554334) (lf 7449747535) (lf 7449747535))))) (node (node (node (node (lf 141838207991812) (lf 7449731087) (lf 141304359002337) (lf 141838207991812)) (node (lf 1237015) (lf 123709622509781) (lf 3211615) (lf 1237015)) (node (lf 16040583343) (lf 59930162520101) (lf 16040583343) (lf 16040583343)) (node (lf 125908377247941) (lf 140203773452463) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 4764803079) (lf 6510223437) (lf 3293449) (lf 4764803079)) (node (lf 103914654638235) (lf 53332555816989) (lf 109960827043856) (lf 103914654638235)) (node (lf 4093943829) (lf 495453140528414758) (lf 4093943829) (lf 4093943829)) (node (lf 118211393167559) (lf 811091) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 13490069641) (lf 6107619411) (lf 3326247) (lf 13490069641)) (node (lf 15503515783) (lf 53332690001999) (lf 1753174) (lf 15503515783)) (node (lf 8389107771) (lf 860261) (lf 8389107771) (lf 8389107771)) (node (lf 119310502125765) (lf 8523833403) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 14161191059) (lf 972894631594852500) (lf 3227975) (lf 14161191059)) (node (lf 7315365933) (lf 6510329948) (lf 126458065109076) (lf 7315365933)) (node (lf 4161241136) (lf 13429788191944442740780) (lf 4161241136) (lf 4161241136)) (node (lf 6241755205) (lf 140754468831420) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 1089541) (lf 16040730831) (lf 3162371) (lf 1089541)) (node (lf 14429642899) (lf 119311374647496) (lf 3342691) (lf 14429642899)) (node (lf 401455) (lf 486445941139456068) (lf 401455) (lf 401455)) (node (lf 1630279) (lf 7449976913) (lf 1630279) (lf 1630279))) (node (node (lf 11208302727) (lf 6510223377) (lf 3293463) (lf 11208302727)) (node (lf 1351717) (lf 68725987057741) (lf 126453501706256) (lf 1351717)) (node (lf 4026826772) (lf 1071984270166999238) (lf 4026826772) (lf 4026826772)) (node (lf 127008023109831) (lf 2056419) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 6493974569610265067656) (lf 14295916691) (lf 3260715) (lf 6493974569610265067656)) (node (lf 483373) (lf 69825364418639) (lf 2064508) (lf 483373)) (node (lf 8389107757) (lf 128108608659657) (lf 8389107757) (lf 8389107757)) (node (lf 8560262142083443769480) (lf 16980598971) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 5704425491) (lf 52232641470535) (lf 3195211) (lf 5704425491)) (node (lf 15906349229) (lf 1153045214564909264) (lf 125358687682646) (lf 15906349229)) (node (lf 1613893) (lf 130307430383788) (lf 1613893) (lf 1613893)) (node (lf 14027432133) (lf 69827176546398) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 2483200005) (lf 16040714383) (lf 3252619) (lf 2483200005)) (node (lf 1476558856) (lf 6241869907) (lf 3342701) (lf 1476558856)) (node (lf 1466419) (lf 130307497681061) (lf 1466419) (lf 1466419)) (node (lf 47833655336967) (lf 7315529777) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 4899020807) (lf 123709085556937) (lf 3178789) (lf 4899020807)) (node (lf 15369347237) (lf 105180088500219139439820828) (lf 116558702215196) (lf 15369347237)) (node (lf 4094124059) (lf 1071983720075411622) (lf 4094124059) (lf 4094124059)) (node (lf 1646665) (lf 1859763) (lf 1646665) (lf 1646665))) (node (node (lf 1204243) (lf 981902380739747986) (lf 3277119) (lf 1204243)) (node (lf 12483674284) (lf 123710025195735) (lf 123158724870216) (lf 12483674284)) (node (lf 103916332482716) (lf 1941613) (lf 103916332482716) (lf 103916332482716)) (node (lf 181425459019852) (lf 68726792364093) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 5704425477) (lf 51682885648406) (lf 3342667) (lf 5704425477)) (node (lf 4228259887) (lf 9445746397715736690848) (lf 125359358771296) (lf 4228259887)) (node (lf 46734143692805) (lf 7449927727) (lf 46734143692805) (lf 46734143692805)) (node (lf 1695823) (lf 141304358887615) (lf 1695823) (lf 1695823)))) (node (node (node (lf 13221666949) (lf 6510223439) (lf 3326211) (lf 13221666949)) (node (lf 1270064576834265106) (lf 16846151899) (lf 3187075) (lf 1270064576834265106)) (node (lf 1466515) (lf 1062977070777794724) (lf 1466515) (lf 1466515)) (node (lf 56630687883271) (lf 59380607877168) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 9740205138888510980100) (lf 1728595) (lf 3326245) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 105181121531399715324264476) (lf 138548935098396) (lf 15503581351)) (node (lf 1548349) (lf 57731273498697) (lf 1548349) (lf 1548349)) (node (lf 468418346611163204) (lf 8523849851) (lf 468418346611163204) (lf 468418346611163204))) (node (node (lf 3025491222364862709779) (lf 50583239802900) (lf 3227973) (lf 3025491222364862709779)) (node (lf 7315267629) (lf 140202699612375) (lf 139651399532616) (lf 7315267629)) (node (lf 1432213954964701230) (lf 8389501005) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14631420108) (lf 68726725247036) (lf 14631420108) (lf 14631420108))) (node (node (lf 117108525670547) (lf 999917878962176198) (lf 3244381) (lf 117108525670547)) (node (lf 7449600047) (lf 194620404039779) (lf 138553766936676) (lf 7449600047)) (node (lf 11953940565911115702276) (lf 69826438291535) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6375989319) (lf 1153061709118554302) (lf 6375989319) (lf 6375989319))))) (node (node (node (node (lf 1106053) (lf 4058707078566841466894) (lf 17249059068) (lf 1106053)) (node (lf 5838659603) (lf 119311441764553) (lf 3244383) (lf 5838659603)) (node (lf 16040452239) (lf 55531981545509) (lf 16040452239) (lf 16040452239)) (node (lf 117111747289221) (lf 139654017630414) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 2617434119) (lf 5436448785) (lf 3244301) (lf 2617434119)) (node (lf 103914654638229) (lf 68725718605909) (lf 116557896908816) (lf 103914654638229)) (node (lf 4026941476) (lf 468430992672604198) (lf 4026941476) (lf 4026941476)) (node (lf 127008023060679) (lf 811059) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 9887797121270329483268) (lf 5839151123) (lf 3162411) (lf 9887797121270329483268)) (node (lf 1368229) (lf 69825498701911) (lf 1835104) (lf 1368229)) (node (lf 499757) (lf 7047258185) (lf 499757) (lf 499757)) (node (lf 119310502109321) (lf 13946306041455445753914) (lf 119310502109321) (lf 119310502109321))) (node (node (lf 10403111059) (lf 117112082825364) (lf 3293511) (lf 10403111059)) (node (lf 15906250925) (lf 6510329936) (lf 138552693194836) (lf 15906250925)) (node (lf 507964) (lf 139104127590605) (lf 507964) (lf 507964)) (node (lf 7315497029) (lf 2089087) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 872488965) (lf 14966972615) (lf 3187075) (lf 872488965)) (node (lf 14429642887) (lf 123159866687688) (lf 3178861) (lf 14429642887)) (node (lf 401453) (lf 486445941139456036) (lf 401453) (lf 401453)) (node (lf 47834058006599) (lf 7449976881) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 13355786375) (lf 101553310987325458780586000) (lf 3162395) (lf 13355786375)) (node (lf 6778363941) (lf 53332555702301) (lf 138548129792016) (lf 6778363941)) (node (lf 1564823) (lf 1071984270166999206) (lf 1564823) (lf 1564823)) (node (lf 127008023044231) (lf 2056403) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 7674566190327676371080) (lf 14698602707) (lf 3309867) (lf 7674566190327676371080)) (node (lf 163831125229612) (lf 12913153249393756520526) (lf 2080894) (lf 163831125229612)) (node (lf 8389107741) (lf 15638257893) (lf 8389107741) (lf 8389107741)) (node (lf 8560262142083443753096) (lf 17114816731) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 5704425491) (lf 47834326425623) (lf 3244363) (lf 5704425491)) (node (lf 15906218125) (lf 1013431976446263456) (lf 126458199326806) (lf 15906218125)) (node (lf 46734412161093) (lf 1957999) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906513101) (lf 69827176546366) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 4630814725) (lf 1712209) (lf 3260675) (lf 4630814725)) (node (lf 180232) (lf 8255152219) (lf 3211631) (lf 180232)) (node (lf 483379) (lf 1062977070778040516) (lf 483379) (lf 483379)) (node (lf 56629748359175) (lf 60480388137040) (lf 56629748359175) (lf 56629748359175))) (node (node (lf 1140924421) (lf 123709085556881) (lf 3195173) (lf 1140924421)) (node (lf 15369281669) (lf 105181121531399715726983196) (lf 117658213859356) (lf 15369281669)) (node (lf 8254890043) (lf 1908841) (lf 8254890043) (lf 8254890043)) (node (lf 40136939708425) (lf 1728691) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1543675923) (lf 1744981) (lf 3326271) (lf 1543675923)) (node (lf 1417261) (lf 140202833862875) (lf 125357748158536) (lf 1417261)) (node (lf 1564735) (lf 8389501029) (lf 1564735) (lf 1564735)) (node (lf 1695949) (lf 68727664902236) (lf 1695949) (lf 1695949))) (node (node (lf 696341) (lf 47834259308566) (lf 3211601) (lf 696341)) (node (lf 7449485359) (lf 1153045214162190496) (lf 138553498501216) (lf 7449485359)) (node (lf 55531042021381) (lf 8523735119) (lf 55531042021381) (lf 55531042021381)) (node (lf 5436465223) (lf 140204578824383) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 1105927) (lf 5436465169) (lf 3350935) (lf 1105927)) (node (lf 120407060603027) (lf 1126021967331868826) (lf 3219847) (lf 120407060603027)) (node (lf 4094058533) (lf 1892455) (lf 4094058533) (lf 4094058533)) (node (lf 12027664488512367419398) (lf 1007715) (lf 12027664488512367419398) (lf 12027664488512367419398))) (node (node (lf 13490004103) (lf 5839167571) (lf 3211559) (lf 13490004103)) (node (lf 1368199) (lf 1826911) (lf 139648446742556) (lf 1368199)) (node (lf 499771) (lf 860263) (lf 499771) (lf 499771)) (node (lf 468414498119122952) (lf 8389615707) (lf 468414498119122952) (lf 468414498119122952))) (node (node (lf 10134659219) (lf 46734747664404) (lf 3293509) (lf 10134659219)) (node (lf 4094009381) (lf 140202699579599) (lf 117661971955796) (lf 4094009381)) (node (lf 17114325179) (lf 8389500973) (lf 17114325179) (lf 17114325179)) (node (lf 5436448837) (lf 140754468946156) (lf 5436448837) (lf 5436448837))) (node (node (lf 117108525670533) (lf 999917878962176150) (lf 3277149) (lf 117108525670533)) (node (lf 11879702671) (lf 15504023779) (lf 139653278580836) (lf 11879702671)) (node (lf 117111747322053) (lf 69826438291503) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449731143) (lf 1153061709118423230) (lf 7449731143) (lf 7449731143))))))
set_option maxRecDepth 65536 in
private def p2430152 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ca282c19304e5 0x24a283c199058a 0xef41f8450980ee 0x143611f82748a17) (w 0x96e1eb83a104b5 0x4a2287c3a107e1 0xb7c13e451180ee 0x145621a80b28a27)) (q (w 0x145e002840d081e 0xfba28cc3b5065d 0xec04b451b86e2 0xf7c1d782628a3b) (w 0x14861e483de8a3f 0xf6a291c23f04b9 0x1c40944525877a 0xc8a293c3a90292))) (q (q (w 0x127c236452985f6 0x124624c84908a57 0xcc2296c3c907c1 0x69c140452f8182) (w 0x14ce1de83ec8a63 0x9cc29ac3a107d9 0x14e60bf82608a6f 0x14b229dc23f04bd)) (q (w 0x5fc134453d880a 0x15060ab81688a7f 0xe8c08b83ed02b9 0x106e20d842c8a87) (w 0x754227848908e5 0x81429b442d819e 0x107c22842018402 0x9241314205819e)))) (q (q (q (w 0x15161b883f288a3 0x3522a3c0c10665 0xf2c14f454982be 0x15361d4825e8a97) (w 0xa7a227c44f019d 0x4a204fc253013e 0x4440b542538292 0x15460c0831a8a9f)) (q (w 0xb9a2a9c3a90251 0x52c1ed45558452 0x15661e483fa8aaf 0x112c2adc49b0825) (w 0x156c237455d800a 0x11ba2adc1d5000a 0xb1c139455f8936 0x5440a980d48ac3))) (q (q (w 0x107620f841c8ac7 0xee220fc3a50619 0xef41eb45658236 0x15a61e583b88acf) (w 0xba22b5c14b0251 0x52c0b3456d8452 0xf461e880d48adf 0xb9a2b8c14b02d5)) (q (w 0x104c0024573845a 0x2140494413882a 0x15d60f383d6882b 0x33a05ec0bd01a9) (w 0xe8c094455d8aba 0x155c0a580770aef 0x33a2bcc2ab0aaf 0xe7c186444b8896))))) (q (q (q (q (w 0x11be23781d48af7 0x4aa2bec3a107b5 0x1dc095457f8a9a 0x14602580508b03) (w 0xfc22c1c3690631 0x103400245858746 0x1dc291440d881e 0x148e0428278881f)) (q (w 0x9da2c3c3c907f9 0xb1c1734589847e 0x16360c4831a8b17 0xf6a2c7c0730131) (w 0x4a22c8c1290746 0x1c42b54593822a 0x10be24e842e8ad7 0x9fa0c4c18904d1))) (q (q (w 0x5341ec45958492 0x14ac242435f86be 0xb4e169852b83aa 0x133a2cbc1110945) (w 0x52c1ec4599858e 0x16760b682688b37 0xc8a2cfc3550731 0x168e13b85a1874a)) (q (w 0xcc22d2c37107d9 0xb5413e45a785fe 0x94414045a9849e 0xbec1924251811a) (w 0x16b6108838a8b57 0xbda2d7c2ff065d 0xb5417845b1846a 0x16d61ab83d88b67)))) (q (q (q (w 0xcc22dbc18d0669 0x64c13c45b9831a 0x165614285948b77 0xcc22dec37109c9) (w 0x8ac0e145bf805e 0x107620e80048b83 0x7320b0c1610a91 0xdc41cc45498356)) (q (w 0x171617d83268b87 0x157c22e45c78326 0xd742afc17b03aa 0xcf42e345c986ae) (w 0x80616682008b8f 0x1220cc4190009 0x105c00244118822 0x105e22380ce800b))) (q (q (w 0x33a223c449019d 0x11ac0ea40cf889a 0x113623681d48893 0x752235c47103a9) (w 0x11d40ea446d88e6 0x11c624682fc83ab 0xf1a17ec48b05f9 0x127420b43c78942)) (q (w 0x112624e8448882f 0x10da17ec49d05f9 0x127c23d4437893e 0x104624f841088e7) (w 0x1132223c49f088d 0x126c21c444d893e 0x110624d84408873 0x119222ec49b08b9)))))) (q (q (q (q (q (w 0x126400244658936 0x33e24c80ce800b 0x1092235c49908d5 0x122421944258912) (w 0x117e244845e8867 0x1202233c48908cd 0x122420c44758912 0x11b6244846c8833)) (q (w 0x10f222bc45908ad 0x1164222443d88b2 0x11661d3812a888b 0x9a412681830015) (w 0x45c2ae447b84c6 0x5240b544818232 0x122e07683e08913 0x7c41d7848d86da))) (q (q (w 0x126628f826304d2 0x9e412381950825 0x4440b4449b84ea 0x13241a484c0893b) (w 0x123624683de893f 0x90612182410ab5 0x4a2250c2290385 0xf241ff451f8a9a)) (q (w 0x87411281d48abb 0x17361ac81d48b97 0x173e2e583c307d9 0x10aa2e8c359072d) (w 0xd92002c08b000a 0x144a215c46d0926 0xdc41914493834a 0x894174451385f6)))) (q (q (q (w 0x17561de85b48ba7 0x98a2ebc06904c5 0x3dc1f745d9850e 0x69c13e45db81ea) (w 0x77c2bd83d68bbb 0xa4193436386c6 0x3dc07985aa8bbf 0x7f410183228bc3)) (q (w 0x9e01385de8bc7 0x17622efc2fb0619 0xf141f845d98492 0x7a418645e582b2) (w 0xcb60d3832c8bcf 0x99a2f4c2fb004d 0x4f40b345eb8492 0x17be1f081570bdb))) (q (q (w 0xb2417381fb07d9 0x17ce0ac81668be3 0xf62182c3050755 0x102c1ff457b8af6) (w 0x92414385308beb 0x17de0ab83f08a63 0x17ca1e2c3c507dd 0x56c0b441418282)) (q (w 0x57622a815c8be7 0x11560d4808f0501 0x7522fcc2490505 0x9242ee45fb82e2) (w 0xdbc1f645dd850e 0x17fe0d381cc8bfb 0xb0e16482c308d9 0x1806042818d0505))))) (q (q (q (q (w 0x180e14183b30661 0xc320d2c1a503b9 0x640e4460583be 0x4141c441c9839a) (w 0x181e2ae8559039b 0xb9a304c3bd0a35 0x182e10c81bd03fa 0x62a306c5e102d1)) (q (w 0xd40d1418b83e2 0xb9a0d1c1c3037a 0xac0cf45e38bc6 0x18461df83da8c1f) (w 0xc8a309c0330191 0x7ee2f181fb03ee 0x14ca2f1c1150755 0xd5c2bd461586e2))) (q (q (w 0xb601685be8c2f 0x6ca2dfc14b0c2d 0xc8a30bc27f041e 0x5ea30cc3730322) (w 0xa0222dc40d08b6 0x22420e461b8492 0x75424d861d810e 0x804103461f88de)) (q (w 0x982100c377031e 0x60413042078492 0xa1422846218516 0x170601d85c088a3) (w 0x188e17d8339061d 0x972312c2ad0ad9 0x98a14cc2930532 0x24a313c261003a)))) (q (q (q (w 0x60c134462980e2 0x604132462b80fe 0x18b621c80b284cb 0xa02317c1810639) (w 0x9fa107c27f041e 0xdb2318c27d0062 0x7341ff463383e2 0xa1c29c41cd87f6)) (q (w 0x60413443fb8492 0x936126826287ff 0x152a18dc2ff0635 0xebc1ef453985aa) (w 0x69c199454b84c2 0x444115839a8c6b 0x6ce0d9827c8457 0x9fa103c181040d))) (q (q (w 0x10142904637849e 0x406080838a8c73 0x18ee0f4829303a9 0xc8c19380fb0175) (w 0x18fe17f852e8c7b 0x88c1eb81e50379 0xd0430c464186ba 0x14e612785388683)) (q (w 0x8d6118823503b9 0x4a230cc1610b0d 0xd3c31f44818902 0x18b6316844a8c7f) (w 0x9d2061c0c30b5d 0xa1c13245358a6a 0x4f41f142658492 0x8b41ce816b06aa))))))) (q (q (q (q (q (q (w 0xcac14145af8222 0xbfc196432b8772 0x190e0f381bc865b 0xdb2322c18104cd) (w 0x174a077c1f301de 0x1a409641f38552 0x82c17b45d3827a 0x191e0f082ba8417)) (q (w 0x1712103c287040d 0xcec2f445c58676 0x11ee145847a8c93 0x80219cc3390a25) (w 0x7841b14201859a 0x80610d820086c7 0x144e15082a903a9 0x2a61f280ef0151))) (q (q (w 0x1562077c0b10255 0x21c13b4559880a 0x19360c9864b848e 0xbec327c1930645) (w 0x194e01180ba8ca3 0xb4232ac08704e9 0x9da168c44d090a 0x166426244858326)) (q (w 0x19661c283328caf 0xa0a105c20b05e1 0x3ec1cd465b85b2 0xb6c179465d81e6) (w 0xd6c21642318462 0x197e188830f03ce 0xfb22d4c1a70b51 0x682330c3c30596)))) (q (q (q (w 0xb34216446988d2 0x45c28846638596 0x8dc11981dc8a23 0x19961d982668467) (w 0x199e17381e105c9 0x191c235c46b08fd 0xcb61a6832c8cd3 0x19ae20c84430175)) (q (w 0xbfc060834f065d 0x19be030829e8cdb 0x108601e840d0841 0x19c622584410175) (w 0xe6a339c2cd07e5 0x63c0de46758452 0x11e415a46778432 0x5428b46798892))) (q (q (w 0x55233dc1270252 0x49a069c0d101a6 0xb04237467d815e 0x584201467f858a) (w 0xbe01781b08d03 0x14ea341c0770129 0x1074234468580ee 0x4c40c6852288d3)) (q (w 0x2a343c3350a47 0x189a00ec01d00c2 0x1dc28f46898492 0x1a360a581648d17) (w 0x1a3e0ab80850261 0xf62348c3750859 0xd642164693877a 0x5cc12f469586b6))))) (q (q (q (q (w 0x1a6608b81268d2f 0x122adc2cb0ab5 0x179c174469b8232 0xf122f3c22102e2) (w 0xa8c2e5469d82b2 0xf6234fc2e505ce 0xd921e0c3c1028a 0x3741cb46a183c6)) (q (w 0xba2352c39b0d47 0x7841cb46a78552 0x113a1ebc35d07ae 0x752354c15b02b2) (w 0x1fc0c446ab83fe 0x1ab61cf83248313 0x1abe07c80fd0649 0x1ac610181f90735))) (q (q (w 0x9da359c4050ab9 0x1ad630e841d033a 0x14ca35bc2970755 0x120c15c46b983fe) (w 0x9dc139861d0532 0x8fc12e825f03ca 0xa9e15386108d77 0x1aec23c81fd0891)) (q (w 0x97c0f282990572 0x144a23cc23f04ba 0x97416280930c3a 0xeec1f64611847e) (w 0x6dc22d46bb87c6 0x6dc2af46bd8026 0x9dc04a81fd0026 0x1b0600980988d7f)))) (q (q (q (w 0x184611f825f0c22 0x79428682990d7d 0x1afe11f825d04be 0x2be0a380af0259) (w 0xfc41f982970d55 0x2bc30e84190d52 0x21c0f2807702ee 0x187404946ab8112)) (q (w 0x9740f282cd03aa 0x1dc12f81770532 0x10f423846c3847e 0x1b16062833088e3) (w 0x7fe0fb81ff072d 0x1a62363c1e906c9 0x79422d4699828a 0xf1a364c25d04be))) (q (q (w 0x10ea09bc297026e 0x15621e3c17b08be 0x3dc1c046cb870a 0x9721c0c397073a) (w 0x9c31e46cd80ee 0x1b460a583dc8d9f 0x25c20e802504ed 0x1b611f806d0c3a)) (q (w 0xc6a369c3a3024d 0x51c227431b869e 0x158c29646d5827e 0x1b603a806c8daf) (w 0x184236bc4050dad 0x1452308c4c700ee 0xf64206830b01c6 0x4a409683a3002e)))))) (q (q (q (q (q (w 0x1dc04480870d16 0x7f40a585890a2b 0x1844171829305a2 0x11e22c4c40f0562) (w 0x162403b825f0d82 0x11e630882e3047e 0x1204023810b0911 0x10c404e80a301c2)) (q (w 0x4b400b8413084e 0x22404381490a22 0x97c16881fd04ee 0x18441718293047e) (w 0x103c23c82b300f2 0x1e617d863c808f 0x1b430e86c104bd 0x7dc289406d847e))) (q (q (w 0x1434139806d05ce 0x1b6023823f05ca 0x107418381370755 0x97c095812901de) (w 0x28e07483e4813b 0x1452070c1090a81 0x5c36440e98296 0x1b603684c68217)) (q (w 0x974095809d0215 0x51c33e409d84be 0x30419284ca826f 0x1864098836f0172) (w 0xace1d3811502c2 0x113c08683750731 0x7fc0bb84690832 0xacc1b480d70992)))) (q (q (q (w 0xd5412f809d022e 0x132c31f84c8813b 0x148404e819302e6 0x63404284cd080a) (w 0x97c13980e90052 0x1dc2868087047e 0x11e267804700da 0xfba036c0d902d5)) (q (w 0x840df409d86f2 0x19b2074c19504ee 0x49a0cac63f0b5a 0xe3c0b241ff81c6) (w 0xf641af86a907de 0x592159c3bd0296 0xde41cc42d18bb6 0x1874009858e87b3))) (q (q (w 0x75412c86c30d7e 0x11c16682cb03ca 0x262207c40f0d0a 0x96435580870d7a) (w 0x9cc023802903ca 0x1a14207850d047e 0x2ca023c23f0d9a 0x103e095812901be)) (q (w 0xcba0f0c1e10379 0x22420c44278b5a 0x11a605a85828863 0x1562170c1d905c1) (w 0x56c16844798706 0xd5c0b9857a85a3 0x144e2bb859a8a1b 0x4341ec45158296))))) (q (q (q (q (w 0x15060c6827287b3 0x6c22bbc1930671 0x5c28f41b18706 0xc1e183825e8b13) (w 0xe6a308c4410cfd 0x10bc21a467d845a 0x42c096442f8136 0x44096410b8a3e)) (q (w 0x2240ce85a28d0b 0x1af608786708d57 0x1572361c56307c1 0x84e1e483fd0426) (w 0x13d2184c30904bd 0xe1419743fd868a 0x109e21383308abb 0x1b22366c39f0b49))) (q (q (w 0x1b0422d46c98232 0x116e04480870a76 0x1572360c33f09f5 0x158a2aec0d5017a) (w 0x186236cc619070a 0x54c36c46db870a 0xe261c485868dbb 0x1232215c1e30855)) (q (w 0x84c1c441ef83de 0x4e609c81548427 0xf920aac1ef07bd 0x7be2b180d506d6) (w 0x28e1b480a30b05 0x1b521c4c3eb0735 0xe140614583821a 0xe161b986908187)))) (q (q (q (w 0x1a222d4c2890b51 0xcfc2e14689850a 0xcf619e86508b87 0x262215c42b0735) (w 0xec409846518076 0x1b7e07283988d23 0x1b8604b80330395 0xfca2a0c5410661)) (q (w 0xed41b7813102ae 0x63404283310666 0x1586163856104ea 0x11a360c3450d81) (w 0xf82371c4c9068a 0x116c35f46e5875a 0x14ec11f825d03ca 0x1b8c18180470696))) (q (q (w 0x4fc33d423f80ee 0xcfc26540cd819a 0x14ee19f84d888b7 0x120235fc1190255) (w 0x1b8e057812d0162 0x1482126c07d0499 0x5a2245c3c90916 0x1aa42c1c1670b06)) (q (w 0x33e067815c8dcf 0x1b8a080c1010191 0x88c1cb415d821a 0x24c34781668dd3) (w 0x26408486128d1f 0x184e09680ad02d6 0x16b408284150d21 0xf84372832f0a5e)))))))) (q (q (q (q (q (q (q (w 0x184a082c52d0182 0x304082852d827a 0x16b608786a8820b 0x164e0a485930d1d) (w 0x2b406480e707c5 0xed408d812b0aba 0x1a3e1e480c1022a 0x39e07580e70191)) (q (w 0x1a3c098816107c6 0xcc29683c90182 0x3040498099010a 0x148a075c1050812) (w 0x55c1b783330a32 0x15841d0850f07da 0x8440804105858e 0x1464095852f015a))) (q (q (w 0x4060608115076a 0xe441c782b703d5 0x198c1658013001e 0x161423a841907de) (w 0x4ac373810d0746 0x42406480ad099e 0x404098815702d2 0xcc3098147027e)) (q (w 0x26404280870112 0xb8c11f83d30126 0x198a007c0c10b26 0x274188830f03ce) (w 0xe8c1d3811f0b0a 0x19cc33085cc8203 0x104c225837907b2 0x4fc08080ef0c3a)))) (q (q (q (w 0x4060448087015e 0x224080815d02c9 0x3b436c4101868a 0xf2420283df0962) (w 0x3042c9800f0a7a 0x1b5c24586da801f 0x3c0754165880a 0x18742fd81bc801f)) (q (w 0xe41388293058a 0x264114856d0aaa 0x131c26084c90126 0x406080809281d7) (w 0x3bc04980870861 0x45420a813083cf 0x4040ab86a903ce 0x12c40578165099e))) (q (q (w 0xd3c06085930992 0x59c2d6816a8203 0xd4408080ea83d7 0x3e0078337069e) (w 0x19840ea83590dd1 0x406009831081d7 0x1b9c0f580cb0da9 0x4c2187c41903d7)) (q (w 0x4a2188c1610236 0x1b40964431822e 0x4940b3406d828e 0xd1c1f283550626) (w 0x8cc11d412582da 0x492189c1ed0412 0x1a41d782670bda 0x4942f683e0824b))))) (q (q (q (q (w 0xd1c10280ea824b 0x56c1f58159059a 0x197a075c137024a 0x83419a41258692) (w 0x7b418980bd03ba 0x4de05482f302a6 0xb2c0b3815b0249 0x45c0908123059a)) (q (w 0x99a075c0eb074e 0xeb41d783cb026e 0xbcc054815502a2 0x126414584c08243) (w 0x1a418180eb0247 0xcc410481dc81d7 0xf2c13380bd030a 0xd3c17f83af079a))) (q (q (w 0x4de0698194824b 0x19b20cac34b072d 0xf7c1aa819506de 0x28c1798217024a) (w 0x772092c34f05fe 0x614198832f0422 0xf341e58267017a 0x7b61a782ff075e)) (q (w 0xc4e055859702d5 0x7b41f0813d026e 0xbfc1a780a3024a 0x3c03483e70992) (w 0xa2c1ff40a3857e 0x48e09184c1024b 0x3c03480eb0146 0x17f434340a3898e)))) (q (q (q (w 0x3ae1d683b10776 0x5b424f85c10945 0xebc09082670156 0xbca090c4990516) (w 0xf840aa813d0626 0x17dc07541218242 0x75c17040eb8776 0x54405e80eb091a)) (q (w 0x48417580a902a6 0x1a424c83e704d6 0x12c405ec0690246 0x12e2090c0710606) (w 0x14da05ec071017a 0x18fc336818d06de 0x2f60078121017a 0x19941a8823d0a81))) (q (q (w 0x12640f8828f04ce 0x4861ef826b091a 0x28e05180bd098d 0x130a05ec18503b9) (w 0x28e0518123847e 0x3ac082834f0241 0x1a416382e30182 0x8fc26180a3001e)) (q (w 0x1cc044830e8147 0xd418740eb80d6 0x1ac03980eb012e 0xecc29740eb8982) (w 0xd4423d82630356 0x102403480eb0516 0x48c00780a307ce 0xecc2dc82768147)))))) (q (q (q (q (q (w 0x59426740eb847a 0x1c405184c70962 0x1b6c3614105801e 0x5aa090c3c90916) (w 0x18ec1c041378daa 0x107413a856d092e 0x19dc07480910822 0x9a411e816d0942)) (q (w 0xd2c114828f04c6 0x1cc034826b036a 0x133a074c2e300d6 0x1c425841518146) (w 0x41418f80e882a7 0xdb2051c00f0146 0x19642b183e301ce 0x98c32281c502fe))) (q (q (w 0x39e1a883c904ce 0xcc260835101d6 0x71c07340e9812e 0xcba073c26704c6) (w 0xedc1d9813107ea 0x214260835101ce 0x30407481210182 0x3c0a980a300d2)) (q (w 0x3e11f84c302a2 0x28e165824504e9 0x982073c14902cd 0xd9c0ee40e98496) (w 0x4161a5853a81d7 0x152a090c05f0101 0x84a0a8c0bd01d6 0x29e053813901a6)))) (q (q (q (w 0x11e2069c53d0916 0xabc174413985b6 0x596034864482a7 0xd541cc836f0b0d) (w 0x1a841cd41858a42 0x33a0d5c3710b86 0x8940a941c581fa 0x71e23582ba82a7)) (q (w 0x75e1b981990a51 0x64c1d286cf04f1 0x9c437041ed8a0a 0xa942e54213831a) (w 0x191a133c2e705ca 0x7b4122843f08e6 0x4c0be41ed8a0a 0x194a147c1c1037a))) (q (q (w 0xdd40e085e70c22 0x64c19e85c705f6 0x117433f42a58452 0xba40de81e5051e) (w 0xe5c0f481c6837b 0x1cc035841c855f 0xabe15782e8858f 0x2e419085e30261)) (q (w 0xd4c0c081ca8173 0x5ac08f86228397 0x6f208fc391071a 0x6f61148193054a) (w 0xa961d2826d0645 0x25c12380730841 0x9e40ce82750126 0x141429381ec85c3))))) (q (q (q (q (w 0x149c0fd866883db 0x572175c3a5048a 0x576244814900e2 0x9cc12285270cd1) (w 0x35c0868670861f 0x2e40ab816102d2 0xeac08b811f064a 0xbec0ae8669052e)) (q (w 0x128c02281cb0992 0x63410e82170982 0x16bc11f83d304de 0xc3c04480850792) (w 0x16bc170821d0cce 0x8fc17382e503da 0x402022c3c907a6 0x150a058c58f0162))) (q (q (w 0x4340b3812908ae 0x52403882670722 0x133a05cc2e70912 0x2e433482970b4a) (w 0x8fc1e982eb0a0e 0x11417282e70cce 0x1b3a022c00f0996 0x9c430e801108b2)) (q (w 0x1c405cc0930132 0x19fc0ea81c70882 0x54c06bc2c1058a 0xb0416282e9055e) (w 0x2e622280b88203 0x2e4039806b0d69 0xb042e581008173 0xc7205cc2a50172)))) (q (q (q (w 0xd4c0c080b506d2 0xf2426084c90d02 0x7940f485df0203 0x6f415f82e901ae) (w 0x8fc02280b906de 0x11b409b40d787a6 0xdd406b82250722 0xb1411f83d30172)) (q (w 0x1142cc80450582 0x1542022c00f0996 0xd2c26040b986a6 0x47e19f84ba81af) (w 0xf8a09bc0710b25 0x5761d686650ba6 0x9d2030c0610101 0x6f6322823d0cae))) (q (q (w 0x4b408c80890a2d 0x1c4094809300da 0x1fc33241cb8292 0x2dc05c81cb023e) (w 0x4140c08345001a 0x2620f6c0450d82 0x1c40e582178d0a 0x59409541cb8292)) (q (w 0x4020b2c115076e 0x77415f8213041a 0x92c042827504ee 0x5841dc8131047a) (w 0x17bc09841018792 0xfc42674213875e 0xf8434881570cae 0x184c095813d0746))))))) (q (q (q (q (q (q (w 0x9ac109864500d2 0x1a40de421382ca 0x102410980850126 0x2b406381650202) (w 0x6041a582e30172 0xd141358337020a 0x114360836906ce 0x4c407080c88173)) (q (w 0x2c0428033017e 0x1a403e80930132 0x2e41da83150cca 0x7b41a281cb023e) (w 0x1b0408283370302 0x2b40ae407d808a 0x60403e8317063a 0x11419b86c1020a))) (q (q (w 0x12741174045801e 0x11b422686a908ee 0xe641cd835b06b2 0x2e61d386ae80fb) (w 0x19c434a810f0b85 0x75c2d58661033a 0x56c0ac83710672 0x14a40ce866a817f)) (q (w 0x91c32a40c78b56 0x46403581e681c3 0x40405880c68203 0x14a40ce80bb0886) (w 0x2c617d86af0b56 0x1862063c045098d 0x101424580b106de 0x2c606384cf0d82)))) (q (q (q (w 0x31c26785ed0a79 0x1af2058c4c90162 0xf140ce807d0bc2 0xce42bb86610b56) (w 0x11405f837103ae 0x11636080b10992 0x43c22683610b85 0x1f605d8671087e)) (q (w 0x1aac08783a70cf5 0x5841b781850c9e 0x14f4245813d0c32 0x2c63268303080a) (w 0x133a05fc1170199 0x8c2058c0c70162 0x494074815101a6 0x1014260828b0302))) (q (q (w 0x133c02280c70162 0x123c0b181aa8163 0x31e05f84170cf6 0x43c0a381ff0b85) (w 0xe9c1cf851b018e 0xdc405f807d064a 0x103c09a842e818f 0x464035805d0252)) (q (w 0x10ac1ec40cd8006 0x31e06380cb021a 0x14d40cc826d019a 0x1aac18181cb0b46) (w 0x31a065c3710cc2 0x31e1b886610332 0x146c166815b00f9 0xca4191839f0d9a))))) (q (q (q (q (w 0x32c04380bf018e 0x2c41b886ab0cc2 0x116022830307a6 0x11203ec235039d) (w 0x11600784cb067e 0x2c630183f90665 0x2fe124828504f9 0x181a063c3550b35)) (q (w 0x29405040cb880a 0x19e1f080670276 0x2860ec81db0475 0xf2c050862102a9) (w 0x1dc04c40a18496 0x8fc262403b8076 0x14e40338636819b 0x19e17883cb019a))) (q (q (w 0xa7a050c0a10985 0x92c131862700c2 0xf2c05080ab0986 0x18603382f105da) (w 0x19e04b86010381 0x4a401080390d35 0x42a050c0930132 0x107a069c3a90232)) (q (w 0x4f41f2825f06aa 0x23400540e98d16 0xb64359408f811e 0xf8c1e484088203) (w 0x94193410b87ca 0x25e32480970046 0x47e102849506c9 0xc7209ac2250ba1)))) (q (q (q (w 0x4a405683a3018e 0x1382063c14b025a 0x9ca09dc23f008a 0x7820a8c2450526) (w 0xe54147415583ca 0x14ac167415986ae 0x59616c855882bb 0x1bc0c2c24304b9)) (q (w 0x102c1e4840280df 0x10f4059419d8802 0xd7412d41ab88c2 0x183c191416f82de) (w 0xb642ca41bd864a 0x75e12c83dc839f 0x5ba0ecc0230129 0xe8413b416f8562))) (q (q (w 0x186202806083c3 0x18320f3c06b0821 0xba20f6c2fb0d5e 0xe8c2da41ff855a) (w 0x87615f85548427 0x39607280dd02d5 0x18da0bec1df02f9 0x41c02541df85aa)) (q (w 0x8be0038080820f 0x18c13f829d0771 0x854083405f80be 0xe401a841280c7) (w 0xd340818330820f 0xe1c1c581a705fe 0xae01586708207 0xa02065c2d90195)))))) (q (q (q (q (q (w 0x241174215835e 0x98400e829e845f 0x7361e781cc803b 0x14c2118c0ab05dd) (w 0x79a0c1c183011e 0x74415b41e780e6 0x6bc36241d1857a 0x91e12785688477)) (q (w 0x93e1dc83f70261 0x30c05a831101a9 0x2f412cc34f0636 0xc6405a855c817b) (w 0x96412781f10236 0x954336834f05fe 0x3140d78031017a 0x130a018c00b03ba))) (q (q (w 0xbe42db40bd808a 0x159c0f18642818b 0x3f4299411b82aa 0xb5c03041e38a16) (w 0x7c603586be80c3 0x25a0acc39302b1 0x1dc07440978676 0x13c07f804a81d3)) (q (w 0xd2c26d404b80a6 0xefc14983da809f 0x3fe11086a680a7 0x1392110c2d90c61) (w 0x8ca127c23f008a 0x8ce05582f70b66 0x13ba12ac11f072d 0x7f435c424f849e)))) (q (q (q (w 0x3e407e832884b3 0x7040be81be81f3 0x5f6125862081fb 0x7fa0dfc67f04cd) (w 0xb1416081d50b96 0xd8c0e141d58d3e 0x86417341ff82e2 0x56c20b4219858a)) (q (w 0x2c60d380b084b7 0x1592133c27b0261 0x19fa06ac0d507a2 0xca2137c1c1020e) (w 0x3e40b480f301ee 0x70a13ac41701f3 0x76c0e642778072 0x76e120825e839b))) (q (q (w 0x772120c1e50ae9 0x2a13dc2d705b6 0x8fc2734215842a 0xb740e6427f89e2) (w 0x13cc11f84e8839b 0x12dc11f84b48503 0x9440ef81a4852f 0x14fa046c289011a)) (q (w 0x38c09641df8516 0x4ee09d84ea853b 0x19ea152c13f0a21 0x7aa157c12900d6) (w 0x8dc17b42b78586 0xaf60a58552846f 0x3a2160c3570a29 0x23c10a42c382e6))))) (q (q (q (q (w 0x1dc15e8696842b 0xd5c2ce857a857b 0xb60168548859b 0xb6e1738293038d) (w 0x57211bc0ab046d 0xb5c0ee415d8786 0x82e11b82f10416 0x75e2bd81d70251)) (q (w 0x75a063c16d018d 0x1f20ebc3570426 0x75a03ec18102fa 0x74131417d8296) (w 0x18c026401d8796 0xe941838580809b 0xf2031c077074e 0x7d40cf4181884a))) (q (q (w 0x7d60a5859083af 0x46c13c864b0ab5 0xde42ed839a8427 0x45c2ea82ae846f) (w 0x9e61de835f028a 0x1ac02e856b0135 0x10cc165826d0232 0x112c227849b0826)) (q (w 0x84c0dc823704f2 0x80401a83bd06be 0xe240b4405d8696 0x6e6038806c8137) (w 0x5ac2cd80d90da5 0x70a06cc14701ca 0x3ba072c2410446 0x15fa077c1770a9a)))) (q (q (q (w 0x4b2008c0130022 0x48a009c07b0b12 0x3342614123808a 0x84e11a82ec82ef) (w 0x124a120c2890bfd 0x232136c249050e 0xa24313408d87f6 0x92422a800b0492)) (q (w 0x10b2046c08d0512 0x92c0ee42d78be2 0x6642d0827285c3 0x175a0ccc2c506e6) (w 0x24c162c2850492 0x50416b42e5810a 0x5ac15682a301ba 0x52c292859b05a2))) (q (q (w 0x4fc21840dd877a 0x1dc063868a855b 0x8a40ca40c78296 0xb5e10d8396832b) (w 0xc640b680ad0afd 0x1ab2175c077062e 0x8de1b882370cba 0x3ce2ed80f30d59)) (q (w 0x7e60fc86a30d61 0xbbe0ad810d02d1 0x84a03dc07b01dd 0xa2416c840500c2) (w 0x1a740ad866281df 0xdc4304861507ae 0xcc2109c3bd06be 0xf20d8c32f0362))))))))) (q (q (q (q (q (q (q (q (w 0x11a144c08b0006 0x4cc1e242f1867e 0xfec00e81a48267 0x27200ec1a90492) (w 0x3d4240409d82b6 0x5ac01081670372 0x1c40a480990126 0x696145862a81eb)) (q (w 0x6a6254823f094d 0xa5e25b8045052d 0x77217bc08d0985 0x17217cc2dd05be) (w 0x95202ec2710072 0x182c101810d02e6 0xadc169813f0d62 0x8a4173806d0142))) (q (q (w 0x80e1a58077008e 0x17a12ac1e905d1 0x2ac105405f80ca 0x82e1a3850c80cb) (w 0xb42079c0f701e5 0xd740ac40f7877a 0x7fe1a481fe82b3 0x25a008c0750021)) (q (w 0x3c127407585f6 0x2d4064400f84d6 0x2d61d486c8812f 0x61412f81e502f5) (w 0x10ec206845f0486 0x8405a840f086a 0x9c604c80930022 0xb4632480230d05)))) (q (q (q (w 0xb44338813f0dc5 0x2bc2e2852901f6 0x37c13a843481f7 0xe9c22c8129081e) (w 0x104408c840e81bf 0x37c31e4275886e 0xa9407d8275087e 0x1dc04c8039006a)) (q (w 0x52410b80f481bf 0x118407e40f580e2 0x3f61b982d681f7 0x11bc230821b051d) (w 0xe401a8107083a 0xbfc1a783188293 0x413c4217815a 0x46c02e80e484f3))) (q (q (w 0x11b4159405d877a 0x133406b82cb00ba 0x17626082010246 0xd7c30f82790859) (w 0xd742cd40e5877a 0x78c1de820101ca 0xe3400b81c281cb 0x52c2cd8073025a)) (q (w 0xd7c22581070826 0x39405180890bca 0x17429981e301c2 0x35c26684c1077a) (w 0x114268405d8246 0x5600a80b281af 0x83401681c90015 0xcb41a682ff0206))))) (q (q (q (q (w 0xa404a402d834e 0x9942704025804a 0x322014c06900ee 0x185c30d40c98212) (w 0xbfc05b858c81c3 0x92407040b7869e 0x3960a2843081c3 0x10600380410099)) (q (w 0x13604f80830151 0x20e16c82210365 0x80a054c4190b05 0x1dc07f85550532) (w 0x3fe1e984c30982 0x8a417482ab0999 0x131c07f84c30982 0x8a4312826e81ff))) (q (q (w 0x1ada081c5550c9a 0x8f432d4109852a 0x24c0db808504be 0x37c03b818d0132) (w 0x59410682f281bf 0x32e16c84050196 0x37e07f810501bd 0x132a08dc0f50979)) (q (w 0x101403240df81be 0x19407a829680cb 0xa3413f803b0352 0xe6a01dc0ff01be) (w 0x105c10d810d06f6 0x38c05984350892 0x1dc1528515025a 0x52c153820b02de)))) (q (q (q (w 0x41401d814b0026 0x129405580ca8077 0x55c073849d0966 0x8fc26984db0202) (w 0xe140cd832280cb 0x38c2e483a701a6 0x1454094812d0562 0x1dc15285570d16)) (q (w 0x52c153817d0026 0xec03284d9020a 0x145201dc4c301fe 0x7dc2af4065853a) (w 0x58c0f680f90736 0x6042c140cb819e 0xa841c280cb093a 0x90c0c2812904be))) (q (q (w 0x4401080050232 0x142404c806d03e6 0x32e2658077054a 0x32a069c1110cf9) (w 0xec13581b507ce 0xf1c20740cb898e 0x97412f82a9002e 0x32e22d80ca802f)) (q (w 0x38c18581ab02f5 0x4c096851f0562 0x1dc0a585570a2a 0x32c07781b5099a) (w 0x130c06684c30076 0x4a405c80ce8077 0x67c31e40b981ca 0x32203ac2fb00ea)))))) (q (q (q (q (q (w 0xf40f88675015a 0x8401980d30116 0x9d421184290022 0x26404980210022) (w 0xdbc181807704d6 0xbfc060834f065e 0xedc13340c98076 0xbfc234816101aa)) (q (w 0x3041a785a70186 0x15e402780c88197 0x13da027c03b0196 0xd3c065804f018e) (w 0x1a5c264404f8076 0x1412184c100ee 0x24c010801104d6 0x33402780770132))) (q (q (w 0x326063827e809f 0x32c1a780c70999 0x10402640d38076 0x2ac024811303ba) (w 0x12e425586dd03de 0x1b2c0af81610586 0xf2408081650272 0x1322020c2d9080a)) (q (w 0x4dc02084cd057a 0x34c24f80770ca2 0x1304027803b0182 0xa3403080c88083) (w 0xe0c00480070062 0xd3c2d3832f0362 0x12601d80c105fe 0x5cc13f840501d1)))) (q (q (q (w 0xd2c02484ed02fa 0x13c11f804109a6 0x12605881308083 0x122026c309002d) (w 0x14bc1da8077082a 0x1040d383510182 0x31201dc0cd0076 0x4d40aa85e706de)) (q (w 0xee01d84c28083 0x1a6407283570029 0x43421e82050782 0x52c0b581d501b2) (w 0x8d413d82f4802b 0x12620280610b62 0x24c0ab806b0151 0x17e41b780850806))) (q (q (w 0x5540f4818d072e 0x9240338039006a 0x1244363404f8076 0xbe400e827c8153) (w 0x76143824907f6 0x2a2055c3fb03b9 0xdcc0fc847f05f6 0x71c15d834101fa)) (q (w 0x8a4149804f01ea 0x130426585550ada 0xf4c082803b04ae 0xd5c0a4404f8792) (w 0xb4c03580fd0322 0x13340a586250142 0x8a414980670996 0x95c1f385550ada))))) (q (q (q (q (w 0x1304135803b0492 0x1302027c105009e 0x131c02782bf0aaa 0x102c0e680aa809f) (w 0xec027801d04da 0x147411884ae803b 0xb34255404f8236 0x19e118807f0312)) (q (w 0x147403386290961 0x214142804f0296 0x153c03384b2809f 0x13c26d814b0c52) (w 0x4140478085050a 0x8442ac8209039e 0xa141248083017e 0x72027c01d0076))) (q (q (w 0x13e01d804f011a 0x2a033c041038d 0xa0c09881af023a 0xa0a041c0c1011e) (w 0xe0c0d6819d025e 0x17ac33781dc8153 0x4f4085818b06d6 0x5840d781670016)) (q (w 0x23c041828302ae 0x32c1e485dd0492 0x1322055c03b009e 0x95c2b6860b00ce) (w 0x44c02840678076 0x294085863301a2 0xa7c03384a50096 0x640ee82390522)))) (q (q (q (w 0x17ac0b681870036 0x4dc06585dd00fe 0xf242d7804f0182 0xec12480ab000e) (w 0x13c06081370962 0x1322003c4cd098e 0x20c1dd80b70b6a 0x15bc0a581570bea)) (q (w 0xf4c01d804f0492 0x6e16d82e88033 0x92400c80a9000d 0x73a003c03b009e) (w 0x1e003803b05ca 0x2c1fb811d0655 0x23c041823b065e 0xcdc24f80b705fe))) (q (q (w 0x177412480c1000e 0x874003c03b009e 0x130400382d9098e 0x214298801c8033) (w 0xb6413480690126 0xb740ee817f050e 0x6401d800705be 0x660dd81da800f)) (q (w 0x762098057081d 0x2a025c007099d 0xc0402f404f80aa 0x83c1fd820703ba) (w 0x484117808101c2 0x42415c40518492 0x189c0c1805080ab 0x92414385d904c2))))))) (q (q (q (q (q (q (w 0x15e0ba827680a3 0x6fa02fc1ad01d5 0x224043861d0826 0x8a42c5406782a6) (w 0x2061e1846c80ff 0xfe021803f0015 0x702021c0db0dbd 0x68a041c035004a)) (q (w 0xadc164846703ca 0x15b403f855503d6 0x1fe267834b0452 0x21e0cb80350381) (w 0x15540ca81e9056d 0x1fc26783710ada 0x114262407f898e 0x2a601d8007014b))) (q (q (w 0x18a404c803900cd 0x18fc27e406780e2 0x6c0aa8041031a 0xd2c2b6821900ce) (w 0x140427880c10452 0x1c01d82570152 0x1c262404180fe 0x10403f80150153)) (q (w 0x2ae12785008083 0x66403381550035 0x15b411483430326 0x1c01d8257098a) (w 0xaba00dc04100fe 0x1a9429483a707aa 0x6441b9834101fa 0x15542b682a305a6)))) (q (q (q (w 0xd0c11480870c4a 0x64c1a1810280cf 0x1fc1f3801b00ce 0x186a00dc4c70082) (w 0x13a020c28505ca 0xe42658005035e 0x1a404c8093006a 0x6c02084510d12)) (q (w 0x86c11180188083 0xbf423a80548033 0x79405984350876 0x90c037825f0d2e) (w 0x20c002811903e2 0x13e03b834b00ae 0x13c01a80390031 0x1dc049809900da))) (q (q (w 0x6c17184c301ea 0x17c17540198082 0x10617f834f0c7e 0x28200cc0190989) (w 0x128a027c071029e 0xa1402784b10466 0xf4c203814b0a9e 0x96431d8532809f)) (q (w 0x117c0ac838f040a 0x15c40a080f70a4a 0xd7c0a582b30b36 0x13cc12b8055877a) (w 0x11c41d5404f809e 0x4640f882430166 0x26401a8039000a 0xd7c03b82bd0126))))) (q (q (q (q (w 0x15600c8055077a 0xaf427f834f018d 0x13c02a850309d2 0x7200cc01b0032) (w 0x41c05d81190b56 0x4cc22584390882 0x24c05080350072 0x761b8834b0132)) (q (w 0xb140504035858a 0xdc41a580350086 0x88c0ae8544806b 0x8dc0ad809d0436) (w 0x10c00e40398696 0xd426180770142 0xdc41a582e30072 0x6600c801b098a))) (q (q (w 0x76288862d0259 0xae191802b0649 0x130a01ac4510985 0x64267403980ee) (w 0xe3c01540198152 0xe9c05c868d021a 0x6d402e84ce8087 0x24407d404f8032)) (q (w 0x63c10d81c080ab 0xd2c02381ff0cf2 0x15c083847c80af 0x5c436883bf056a) (w 0x11c2df83570b6a 0x133202bc14b0696 0x64027803b008a 0x51c09f81c480bb)))) (q (q (q (w 0xd2c2a7822b093a 0x19e32884ac80bf 0x4b41aa82170955 0xb040a585150ca2) (w 0x44c04b406780ce 0x24018824b01aa 0x6c40618383005e 0x2dc1a7866d0c7e)) (q (w 0x1322004c0c105fe 0x19c26580090582 0xec00c826b036a 0x128a017c05d009e) (w 0x1322018c3e700be 0xc4265800900ae 0x6d4017807100d6 0xec135801b05c6))) (q (q (w 0x2602e8019009e 0x5441d383410cf1 0x14540fa812906ba 0x52c0c9834b008e) (w 0xdcc3208678805f 0x168c0f080530afa 0xd2c02385bb090a 0xd5c0e540318326)) (q (w 0x152027c0710a26 0x15c01782c700e6 0x52c02780310112 0x64c326834b008e) (w 0x17400c801b05c6 0x93410a40098012 0x6614282490d12 0xe8c1d3809d0055)))))) (q (q (q (q (q (w 0x1c277401b86e2 0x12c262402f8a06 0x11e07985f28063 0x1322025c14d00c9) (w 0x50c094404f8cda 0x8404c4053822e 0x15e182812a80ab 0x18d202ac0550125)) (q (w 0x18141cb405d86a2 0x8b404d405f86b2 0xa22032c1110ae6 0x19e049809900aa) (w 0x2ac27d82650b79 0x13e1b7804f09b2 0xe5a037c3c30b95 0x81408f82b70b9e))) (q (q (w 0x9541cb407f8d3a 0x13e027807f044a 0x304262805d0981 0xb9a02ec36f0996) (w 0x81415b83ed00de 0x13c02e869d026a 0x194033806900ee 0x13e0f584250836)) (q (w 0xd442d482350481 0x19b427684d709ea 0x89c14d846c80bb 0x15c031839d03a2) (w 0x1641f583e90756 0x44424e811900b6 0x109407a80670116 0x15404983770836)))) (q (q (q (w 0x132c04c803300ba 0x6426a403386de 0x151a00cc4b309a2 0x131400c8351034e) (w 0x15c10f808080b3 0xe641cd840f06b2 0x44401b811900b6 0x106c21280670116)) (q (w 0x10e402a80990126 0x13142ee801880af 0xcc02b405d8986 0x814227844b0906) (w 0x132a019c04f055a 0x1dc07a804f00b2 0x167c35d40578066 0x1661f9813d02c6))) (q (q (w 0x1024228847b09a5 0x5e4186835507be 0x16409380b300be 0xfb42a183bb073e) (w 0x17426182bf07e6 0x10e41b783e7099a 0x118420c8453003e 0x81422784470896)) (q (w 0x1ac02b836f0d3a 0xcc034807700e6 0xce07a804f0996 0x1094067849d00cd) (w 0x13b2027c44f0836 0xc202bc4ff000e 0xbbc01840338066 0x1762019c0090066))))) (q (q (q (q (w 0x14c4042809300d2 0x7c402d804c80b3 0x8400880050232 0x17631f84e2809b) (w 0x1dc284804d0131 0x16402fc4c3009b 0x132c00480330982 0x2c006840e80b3)) (q (w 0x112c04f81150872 0x3c416a83cb048e 0x109c03b82a50082 0xbfc06080190476) (w 0x1c19b8345093e 0x136c26a80f50966 0xff4128802c801b 0x69c003808d050e))) (q (q (w 0x10d412d81688033 0xf405a840f0222 0x26421280210022 0xa9403b81eb0126) (w 0x69c1a2801900ba 0x7c402d83088033 0x24c04c8021000a 0x32016c07b00ee)) (q (w 0xcc26580590032 0x189c047400d8012 0x13a200cc531050e 0x15c1d98019005a) (w 0xcc19b863f0a5e 0x2400384dd034e 0x36262800d005e 0x36006800f0999)))) (q (q (q (w 0x340a3810f02d5 0xbec0fd8074801b 0x22c01b8119081e 0x119c21c844100ce) (w 0x113c22584250836 0x1b4049809900aa 0x1154005400f855a 0x66143862b049a)) (q (w 0x24260824900a2 0x11c01c800e805b 0x24006802d04d6 0x24135802d00be) (w 0x661248018805b 0x16c0f881ed002d 0x134002800f0232 0x142404c80110042))) (q (q (w 0x12fc00c84e900ee 0x1c01684dd01ea 0x16006800904d6 0x1600280a502ed) (w 0x1712007c03b0501 0x4603b802505a2 0x6e412980530035 0x22c049401780e2)) (q (w 0x67a000c0010006 0xe015863d06fa 0xab4227841b0001 0x9c0ec83268003) (w 0xe9c08c8419004a 0x105c21a8001081e 0x603682ad089e 0x10fc22784670005)))))))) (q (q (q (q (q (w 0x9ac0004003888e 0x135401484f48033 0x6600c8069006a 0x9404a80230b89) (w 0xab405780030bd2 0xd200dc2fb04d6 0x6400d84c700d2 0x66004800d000a)) (q (w 0x6f41678465090d 0xe7c1e1832303fa 0xdfc0ad83ef07e6 0xe05780028037) (w 0xa9400082fb0022 0x6c00c80770003 0x34004800504d6 0xa2c1a9807c8023))) (q (q (w 0xbec15680028033 0xb840eb80788007 0x98c29f843f08c6 0x13b4001806903ce) (w 0xfc005801f0032 0x12dc145824d034a 0x4ec269801709be 0x2001c047017a)) (q (w 0xc11f80770036 0x2400680050022 0xe03b82708003 0x6006833f0001) (w 0x13a2005c0d709a5 0x1c26e84f9011a 0x9ec05381de800f 0x124076823505da)))) (q (q (q (w 0x18e429e8061080a 0x2c022828b09e6 0x1e003800f0276 0x1b419d81ed009d) (w 0x1dc156823f0006 0x14000831f000e 0x6266800d0012 0x13a2001c03101ba)) (q (w 0x5400140058076 0xd4c31740038002 0x2e17b84c4800f 0x28c13980890341) (w 0x360e982cb048a 0xad403b80130039 0xd742338475001a 0x1a4c159835f0396))) (q (q (w 0xef407b85250baa 0xd142df400d8296 0x49413484c902da 0x1c264400f8516) (w 0x4b41aa8357015a 0x52c00780690a2a 0x131c260823f000a 0xcfc1094007801a)) (q (w 0xb3409284c8801b 0x4a2007c28b00d2 0x1454156804b0086 0x1302008c33f0296) (w 0x1400884c7001e 0x1c19f82f1001a 0x2400080030296 0x1e00584c0800b))))) (q (w 0x131c03b80050012 0x3dc00e400b8006 0x145428f812d0616 0x1c0a580130096) (w 0x40058009000a 0x140188003098e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2430152 : (runProg 5 (evenMask 217) (s2430152,get4 s2430152 0) p2430152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h12 h15 h16 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h110 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u91 := (R (R (R Z3965 u15 15) u27 27) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u90 := (R u92 (R u91 (R u84 Z1422 84) 91) 92)
  have u124 := (R u92 (R u91 (R u84 Z1429 84) 91) 92)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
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
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have good : Claims4 f s2430152 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 Z1971 37),(R Z3262 u123 123),(R u1 Z3 1)⟩,⟨(R (R Z506 u76 76) u90 90),(R Z2220 u123 123),Z3747,(R (R Z506 u76 76) u90 90)⟩,⟨(R u85 Z1159 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4152,(R u85 Z1159 85)⟩,⟨Z1752,(R Z2832 u53 53),Z1752,Z1752⟩⟩,⟨⟨(R u1 Z90 1),Z2022,Z3351,(R u1 Z90 1)⟩,⟨(R (R Z665 u69 69) u79 79),Z2330,Z3872,(R (R Z665 u69 69) u79 79)⟩,⟨(R u26 Z1294 26),Z2610,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z1788 u33 33),(R u57 Z2924 57),(R Z1788 u33 33),(R Z1788 u33 33)⟩⟩,⟨⟨(R u84 Z179 84),(R u57 Z2070 57),Z3501,(R u84 Z179 84)⟩,⟨(R u91 (R u84 Z971 84) 91),Z2383,(R (R Z3969 u15 15) u79 79),(R u91 (R u84 Z971 84) 91)⟩,⟨(R u32 Z1504 32),(R u56 Z2653 56),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z1843 u44 44) u164 164),(R u57 Z3112 57),(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2164 u110 110) u122 122),Z3641,(R u65 Z437 65)⟩,⟨(R u21 Z1082 21),(R Z2434 u79 79),Z4115,(R u21 Z1082 21)⟩,⟨(R u91 Z1597 91),(R u56 Z2769 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z1907 37),(R (R Z3207 u110 110) u122 122),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1985 101),(R (R (R Z3315 u96 96) u120 120) u124 124),(R u65 Z25 65)⟩,⟨(R u12 Z521 12),Z2254,Z3756,(R u12 Z521 12)⟩,⟨Z1182,Z2557,Z1182,Z1182⟩,⟨Z1758,(R (R Z2855 u117 117) u120 120),Z1758,Z1758⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z2028 56),Z3424,(R u1 Z103 1)⟩,⟨(R Z723 u110 110),Z2340,Z3908,(R Z723 u110 110)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R Z2619 u59 59) u179 179),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩,⟨Z1800,(R u57 Z2928 57),Z1800,Z1800⟩⟩,⟨⟨Z287,(R u121 Z2093 121),Z3519,Z287⟩,⟨(R u84 Z1038 84),Z2390,(R (R Z3973 u15 15) u79 79),(R u84 Z1038 84)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R u60 Z2661 60),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z1865,(R u121 Z3132 121),Z1865,Z1865⟩⟩,⟨⟨Z459,(R (R Z2169 u110 110) u122 122),Z3651,Z459⟩,⟨(R u85 Z1107 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4123,(R u85 Z1107 85)⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2797,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160)⟩,⟨(R u37 Z1913 37),Z3226,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1996 101),Z3319,(R u1 Z38 1)⟩,⟨(R u12 Z567 12),Z2276,Z3814,(R u12 Z567 12)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2565 u58 58) u178 178),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1771,(R u56 Z2869 56),Z1771,Z1771⟩⟩,⟨⟨(R u65 Z129 65),Z2042,Z3445,(R u65 Z129 65)⟩,⟨(R u26 Z903 26),Z2346,(R (R Z3940 u15 15) u79 79),(R u26 Z903 26)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z2644 u123 123),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z1813 u97 97),(R u121 Z2941 121),(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨Z402,(R u121 Z2106 121),Z3525,Z402⟩,⟨(R u85 Z1060 85),(R Z2406 u15 15),Z4103,(R u85 Z1060 85)⟩,⟨Z1536,(R u84 Z2683 84),Z1536,Z1536⟩,⟨(R u37 Z1875 37),(R u121 Z3144 121),(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z2188,Z3666,(R u26 (R u12 Z471 12) 26)⟩,⟨Z1129,(R Z2484 u110 110),Z4131,Z1129⟩,⟨Z1724,(R u56 Z2811 56),Z1724,Z1724⟩,⟨(R u101 Z1937 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2016,Z3325,(R u65 Z65 65)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z2287 37),Z3823,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z2589 u122 122),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z1782,(R (R (R u56 Z2881 56) u64 64) u184 184),Z1782,Z1782⟩⟩,⟨⟨(R u12 Z156 12),(R Z2058 u120 120),Z3491,(R u12 Z156 12)⟩,⟨Z936,Z2353,Z3953,Z936⟩,⟨(R u85 Z1475 85),(R u56 Z2648 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1825,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1825,Z1825⟩⟩,⟨⟨(R u1 Z417 1),Z2135,Z3613,(R u1 Z417 1)⟩,⟨(R u21 Z1077 21),Z2414,Z4107,(R u21 Z1077 21)⟩,⟨(R u32 Z1557 32),(R u56 Z2765 56),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u101 Z1891 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3742,(R u26 Z478 26)⟩,⟨(R u21 Z1140 21),Z2488,Z4140,(R u21 Z1140 21)⟩,⟨(R Z1734 u33 33),(R u56 Z2815 56),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u37 Z1960 37),Z3257,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u37 Z1972 37),(R Z3263 u123 123),(R u1 Z5 1)⟩,⟨(R (R Z509 u76 76) u90 90),(R Z2222 u123 123),Z3749,(R (R Z509 u76 76) u90 90)⟩,⟨(R u85 Z1168 85),Z2541,Z4153,(R u85 Z1168 85)⟩,⟨Z1753,Z2849,Z1753,Z1753⟩⟩,⟨⟨(R u1 Z91 1),(R u56 Z2023 56),Z3352,(R u1 Z91 1)⟩,⟨(R (R Z692 u16 16) u142 142),Z2332,(R (R Z3897 u15 15) u79 79),(R (R Z692 u16 16) u142 142)⟩,⟨(R u26 Z1296 26),(R (R Z2615 u59 59) u179 179),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z1791 u33 33),(R u57 Z2925 57),(R Z1791 u33 33),(R Z1791 u33 33)⟩⟩,⟨⟨(R u84 Z183 84),(R u57 Z2074 57),Z3505,(R u84 Z183 84)⟩,⟨(R u91 Z980 91),Z2385,(R (R Z3970 u15 15) u79 79),(R u91 Z980 91)⟩,⟨(R u26 Z1506 26),(R u60 Z2655 60),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z1844 u44 44) u164 164),(R u57 Z3117 57),(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2166 u110 110) u122 122),Z3644,(R u65 Z440 65)⟩,⟨(R u21 Z1083 21),Z2435,Z4116,(R u21 Z1083 21)⟩,⟨(R u32 Z1608 32),Z2770,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u37 Z1908 37),(R (R Z3209 u110 110) u122 122),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z1986 101),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R Z538 u15 15) u27 27),Z2260,Z3765,(R (R Z538 u15 15) u27 27)⟩,⟨(R u32 Z1190 32),Z2560,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z1761 u97 97),(R (R Z2856 u117 117) u120 120),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z2030 56),Z3427,(R u1 Z104 1)⟩,⟨Z818,Z2341,Z3910,Z818⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2632,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z1801,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1801,Z1801⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u121 Z2096 121),Z3521,(R (R Z352 u69 69) u79 79)⟩,⟨(R u21 Z1044 21),Z2394,(R (R Z3974 u15 15) u79 79),(R u21 Z1044 21)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R u60 (R u56 Z2664 56) 60),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z1867,(R u121 Z3137 121),Z1867,Z1867⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),Z2170,Z3661,(R u26 (R u12 Z462 12) 26)⟩,⟨(R u85 Z1109 85),Z2468,Z4124,(R u85 Z1109 85)⟩,⟨(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2799,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160)⟩,⟨(R Z1931 u166 166),Z3231,(R Z1931 u166 166),(R Z1931 u166 166)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1998 101),Z3321,(R u1 Z39 1)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z2278 37),Z3816,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1220 84),(R (R Z2567 u58 58) u178 178),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1773,(R u56 Z2872 56),Z1773,Z1773⟩⟩,⟨⟨Z141,Z2046,Z3447,Z141⟩,⟨(R (R Z906 u17 17) u20 20),Z2347,Z3949,(R (R Z906 u17 17) u20 20)⟩,⟨(R u21 Z1449 21),(R Z2645 u123 123),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z1814 u97 97),(R u121 Z2942 121),(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨Z405,(R u121 Z2109 121),Z3608,Z405⟩,⟨(R u85 Z1066 85),(R Z2408 u15 15),Z4104,(R u85 Z1066 85)⟩,⟨Z1546,(R u84 Z2689 84),Z1546,Z1546⟩,⟨(R u37 Z1879 37),Z3158,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3668,(R u26 (R u12 Z473 12) 26)⟩,⟨(R u21 Z1130 21),(R Z2485 u110 110),Z4132,(R u21 Z1130 21)⟩,⟨Z1726,(R u56 Z2812 56),Z1726,Z1726⟩,⟨(R u101 Z1941 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u56 Z2017 56),Z3326,(R u65 Z68 65)⟩,⟨(R (R Z642 u5 5) u15 15),(R Z2299 u173 173),Z3854,(R (R Z642 u5 5) u15 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2591 u122 122),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1784,(R (R (R u56 Z2884 56) u64 64) u184 184),Z1784,Z1784⟩⟩,⟨⟨(R u12 Z159 12),(R Z2060 u120 120),Z3495,(R u12 Z159 12)⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),Z2354,Z3954,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u85 Z1481 85),(R u60 Z2649 60),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z1831,Z3105,Z1831,Z1831⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3632,(R u1 Z421 1)⟩,⟨(R u21 Z1078 21),Z2416,Z4112,(R u21 Z1078 21)⟩,⟨(R u32 Z1562 32),(R u56 Z2766 56),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u101 Z1895 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u26 Z479 26),Z2211,Z3743,(R u26 Z479 26)⟩,⟨(R u21 Z1142 21),(R u57 Z2490 57),Z4141,(R u21 Z1142 21)⟩,⟨(R Z1735 u33 33),(R u56 Z2816 56),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u37 Z1961 37),(R Z3258 u123 123),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1974 37),Z3293,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z512,Z2250,Z3752,Z512⟩,⟨(R u85 Z1170 85),Z2548,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1755,Z2850,Z1755,Z1755⟩⟩,⟨⟨(R u1 Z92 1),(R u56 Z2025 56),Z3357,(R u1 Z92 1)⟩,⟨Z700,Z2333,Z3906,Z700⟩,⟨(R u26 Z1305 26),(R (R Z2616 u59 59) u179 179),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z1796,(R u57 Z2926 57),Z1796,Z1796⟩⟩,⟨⟨(R u84 Z186 84),(R u57 Z2076 57),Z3506,(R u84 Z186 84)⟩,⟨(R u91 Z982 91),Z2387,(R (R Z3971 u15 15) u79 79),(R u91 Z982 91)⟩,⟨(R u26 Z1507 26),(R u60 (R u56 Z2658 56) 60),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z1846,(R u57 Z3118 57),Z1846,Z1846⟩⟩,⟨⟨(R u65 Z441 65),(R Z2167 u122 122),Z3645,(R u65 Z441 65)⟩,⟨(R u21 Z1085 21),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4117,(R u21 Z1085 21)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2778 u53 53),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩,⟨(R u37 Z1910 37),(R (R Z3210 u110 110) u122 122),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1987 101),Z3317,Z35⟩,⟨(R u91 Z554 91),(R (R Z2273 u76 76) u124 124),Z3774,(R u91 Z554 91)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2562 u58 58) u178 178),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1765,(R u56 Z2862 56),Z1765,Z1765⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z2031 56),Z3428,(R u65 Z117 65)⟩,⟨Z883,Z2343,Z3911,Z883⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R Z2641 u123 123),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩,⟨Z1808,(R u121 Z2939 121),Z1808,Z1808⟩⟩,⟨⟨Z400,(R u121 Z2100 121),Z3522,Z400⟩,⟨(R u21 Z1046 21),Z2399,(R (R Z3979 u15 15) u79 79),(R u21 Z1046 21)⟩,⟨(R u26 Z1518 26),Z2676,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z1869,(R u121 Z3138 121),Z1869,Z1869⟩⟩,⟨⟨(R u12 Z463 12),Z2181,Z3663,(R u12 Z463 12)⟩,⟨(R u85 Z1111 85),(R Z2482 u110 110),Z4125,(R u85 Z1111 85)⟩,⟨Z1712,(R (R Z2802 u117 117) u120 120),Z1712,Z1712⟩,⟨(R u101 Z1932 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z2000 101),Z3322,(R u1 Z43 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z2281 37),Z3817,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1235,Z2574,Z1235,Z1235⟩,⟨Z1774,(R u56 Z2875 56),Z1774,Z1774⟩⟩,⟨⟨(R u12 Z150 12),Z2048,Z3488,(R u12 Z150 12)⟩,⟨(R u84 Z922 84),Z2351,Z3950,(R u84 Z922 84)⟩,⟨(R u21 Z1455 21),(R Z2646 u123 123),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z1818,(R u121 Z2943 121),Z1818,Z1818⟩⟩,⟨⟨Z406,(R Z2112 u97 97),Z3610,Z406⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2409,Z4105,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1547 u90 90) u96 96),Z2753,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3178,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u12 Z474 12),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3670,(R u12 Z474 12)⟩,⟨(R u21 Z1131 21),Z2486,Z4133,(R u21 Z1131 21)⟩,⟨Z1727,(R u56 Z2813 56),Z1727,Z1727⟩,⟨Z1958,Z3246,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u56 Z2019 56),Z3327,(R u65 Z70 65)⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z2316 101),Z3866,(R (R Z644 u5 5) u15 15)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2593 u122 122),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1785,(R (R (R u56 Z2885 56) u64 64) u184 184),Z1785,Z1785⟩⟩,⟨⟨(R Z164 u20 20),Z2064,Z3496,(R Z164 u20 20)⟩,⟨(R u84 Z969 84),Z2355,Z3959,(R u84 Z969 84)⟩,⟨Z1500,Z2650,Z1500,Z1500⟩,⟨(R (R Z1839 u44 44) u164 164),(R u57 Z3106 57),(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩⟩,⟨⟨(R Z429 u137 137),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3635,(R Z429 u137 137)⟩,⟨(R u21 Z1080 21),Z2420,Z4113,(R u21 Z1080 21)⟩,⟨(R (R Z1579 u15 15) u27 27),(R u56 Z2767 56),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z492,(R Z2217 u123 123),Z3745,Z492⟩,⟨(R u21 Z1144 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4146,(R u21 Z1144 21)⟩,⟨(R Z1737 u33 33),Z2823,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u37 Z1969 37),(R Z3259 u123 123),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1983 u167 167),(R (R (R Z3312 u96 96) u120 120) u124 124),(R u65 Z19 65)⟩,⟨(R u12 Z516 12),Z2251,Z3753,(R u12 Z516 12)⟩,⟨(R u85 Z1171 85),Z2551,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1756,(R (R Z2853 u117 117) u120 120),Z1756,Z1756⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z2027 56),Z3375,(R u1 Z102 1)⟩,⟨Z709,Z2335,Z3907,Z709⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R Z2618 u59 59) u179 179),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩,⟨Z1799,(R u57 Z2927 57),Z1799,Z1799⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z2080 57),Z3517,(R Z270 u5 5)⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2388,(R (R Z3972 u15 15) u79 79),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R u56 Z2659 56),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z1859,(R Z3129 u53 53),Z1859,Z1859⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2168 u110 110) u122 122),Z3649,(R u65 Z443 65)⟩,⟨(R u85 Z1106 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4122,(R u85 Z1106 85)⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2796,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160)⟩,⟨(R u37 Z1911 37),Z3211,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 Z1995 101),Z3318,(R u1 Z36 1)⟩,⟨(R u91 Z558 91),(R (R Z2274 u76 76) u124 124),Z3810,(R u91 Z558 91)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2563 u58 58) u178 178),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z1770,(R u56 Z2863 56),Z1770,Z1770⟩⟩,⟨⟨(R u65 Z118 65),Z2033,Z3441,(R u65 Z118 65)⟩,⟨(R u26 Z901 26),Z2344,Z3916,(R u26 Z901 26)⟩,⟨(R u92 (R u91 Z1373 91) 92),(R Z2642 u123 123),(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨Z1811,(R u121 Z2940 121),Z1811,Z1811⟩⟩,⟨⟨Z401,(R u121 Z2102 121),Z3524,Z401⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2404 u15 15),(R (R Z3980 u15 15) u79 79),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u26 Z1519 26),(R u84 Z2677 84),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z1870,(R u121 Z3143 121),Z1870,Z1870⟩⟩,⟨⟨(R u26 Z469 26),Z2185,Z3665,(R u26 Z469 26)⟩,⟨(R u85 Z1112 85),(R Z2483 u110 110),Z4126,(R u85 Z1112 85)⟩,⟨Z1723,Z2806,Z1723,Z1723⟩,⟨(R u101 Z1934 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2011,Z3323,(R u1 Z45 1)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z2284 37),Z3820,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2588 u122 122),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1775,(R (R (R u56 Z2880 56) u64 64) u184 184),Z1775,Z1775⟩⟩,⟨⟨(R u12 Z152 12),Z2052,Z3489,(R u12 Z152 12)⟩,⟨(R u84 Z925 84),Z2352,Z3951,(R u84 Z925 84)⟩,⟨(R u21 Z1456 21),Z2647,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z1822,(R u121 Z2944 121),Z1822,Z1822⟩⟩,⟨⟨(R u1 Z408 1),Z2117,Z3612,(R u1 Z408 1)⟩,⟨Z1076,Z2411,Z4106,Z1076⟩,⟨Z1553,(R u56 Z2764 56),Z1553,Z1553⟩,⟨(R u101 Z1889 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3690,(R u26 (R u12 Z475 12) 26)⟩,⟨(R u21 Z1133 21),(R Z2487 u110 110),Z4139,(R u21 Z1133 21)⟩,⟨Z1732,(R u56 Z2814 56),Z1732,Z1732⟩,⟨(R u37 Z1959 37),Z3252,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z2021 56),Z3328,Z88⟩,⟨Z651,(R Z2325 u110 110),Z3868,Z651⟩,⟨(R u26 Z1293 26),Z2594,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z1787 u33 33),(R u57 Z2923 57),(R Z1787 u33 33),(R Z1787 u33 33)⟩⟩,⟨⟨(R u84 Z177 84),(R u57 Z2067 57),Z3500,(R u84 Z177 84)⟩,⟨(R u91 (R u84 Z970 84) 91),Z2382,Z3960,(R u91 (R u84 Z970 84) 91)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R u60 (R u56 Z2652 56) 60),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R (R Z1842 u44 44) u164 164),(R u57 Z3111 57),(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3639,(R u65 Z434 65)⟩,⟨(R u21 Z1081 21),Z2425,Z4114,(R u21 Z1081 21)⟩,⟨(R u91 Z1592 91),(R u56 Z2768 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z1906 37),(R (R Z3205 u110 110) u122 122),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z503,(R Z2219 u123 123),Z3746,Z503⟩,⟨(R u85 Z1158 85),(R u121 Z2516 121),Z4147,(R u85 Z1158 85)⟩,⟨Z1749,Z2824,Z1749,Z1749⟩,⟨(R u37 Z1970 37),(R Z3260 u123 123),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2430152 ok2430152)
