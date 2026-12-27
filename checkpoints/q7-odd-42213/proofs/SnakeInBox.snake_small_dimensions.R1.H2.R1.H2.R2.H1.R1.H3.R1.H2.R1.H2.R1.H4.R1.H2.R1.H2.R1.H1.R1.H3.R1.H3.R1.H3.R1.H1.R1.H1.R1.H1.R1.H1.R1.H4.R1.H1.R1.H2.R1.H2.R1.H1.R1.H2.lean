import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2721055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435915366) (lf 57349) (lf 57349)) (lf 106114751783081) (lf 51682885648454) (lf 69826371108926)) (node (lf 927837190414786694) (lf 35738221912093) (lf 140202699612375) (lf 3309867)) (node (lf 1270064576834265106) (lf 55531042021381) (lf 1941613) (lf 139647641436176)) (node (lf 97318121824421) (lf 14832738445) (lf 2023651) (lf 117659824472116))) (node (node (node (lf 4630814725) (lf 139654083887216) (lf 4630814725) (lf 4630814725)) (lf 3959857203) (lf 14564384921) (lf 141304358904001)) (node (lf 14161240211) (lf 1432179870104240174) (lf 1153043565163184288) (lf 3227973)) (node (lf 122058542629006) (lf 12027736546106338197510) (lf 9298226494919463764140) (lf 16912678936)) (node (lf 1925293) (lf 13893165199) (lf 16980549813) (lf 15772155968))) (node (node (lf 4764917767) (lf 32988905898004) (lf 6376087579) (lf 3252619)) (node (lf 99516071190675) (lf 2089151) (lf 1099008066820260004) (lf 3178845)) (node (lf 319523) (lf 972891882010476680) (lf 140203773452463) (lf 2064412)) (node (lf 11879686285) (lf 16174948497) (lf 1153058410315284696) (lf 16107044931))) (node (node (lf 92919001325701) (lf 4094124083) (lf 139103053717709) (lf 3244315)) (node (lf 1253401) (lf 869299194305052832) (lf 1108012517094375590) (lf 83572547584016)) (node (lf 810742502202318980) (lf 1925339) (lf 9445818464107209818288) (lf 1376323)) (node (lf 12819243183) (lf 51132995510293) (lf 139104664395965) (lf 139652204838996)))) (node (node (node (node (lf 1204357) (lf 16913317990) (lf 1204357) (lf 1204357)) (lf 106114751766697) (lf 9076798002144061571270) (lf 9445881521099734106334)) (node (lf 7674566190327676371080) (lf 139101174472891) (lf 14967038159) (lf 3162419)) (node (lf 51131384602653) (lf 15369609413) (lf 13429734148749317144652) (lf 98966247473176)) (node (lf 96768366002340) (lf 6376005711) (lf 2056403) (lf 15772057652))) (node (node (lf 13221568645) (lf 12550840499) (lf 16711885013) (lf 141304224751809)) (node (lf 29138736029715) (lf 140200686117051) (lf 6913040483) (lf 3227975)) (node (lf 35736342732817) (lf 15503909063) (lf 62129856897071) (lf 12080021532)) (node (lf 128655344124076) (lf 62127843434513) (lf 17114800375) (lf 139650862661696))) (node (node (lf 11208351879) (lf 1098981675319574692) (lf 1810525) (lf 3326211)) (node (lf 117108257235077) (lf 35738356260897) (lf 1099008066820014244) (lf 3211615)) (node (lf 29140078338053) (lf 118761216049288) (lf 9372026984762365821102) (lf 12885426211)) (node (lf 15906218149) (lf 6107603027) (lf 140754200477912) (lf 2064451))) (node (node (lf 10268844169) (lf 8254906427) (lf 69825364418639) (lf 3227941)) (node (lf 17593863946260) (lf 1153027620231053472) (lf 66527500755045) (lf 105562780467216)) (node (lf 1324083581831888902) (lf 6241787981) (lf 1007699) (lf 15302197348)) (node (lf 16040452263) (lf 50583239688212) (lf 9445872513900345000124) (lf 15772336214)))) (node (node (node (node (lf 1597587) (lf 16643981419) (lf 1597587) (lf 1597587)) (lf 106114751733905) (lf 1108007568621101254) (lf 9445881518900173848766)) (node (lf 1204243) (lf 139101174472877) (lf 14966988961) (lf 3309875)) (node (lf 3394471141484863324172) (lf 15369543813) (lf 132507057823949) (lf 116558433779736)) (node (lf 96768365985928) (lf 7449862223) (lf 1728691) (lf 139650057355316))) (node (node (lf 13221666949) (lf 12550824083) (lf 16711884953) (lf 17249018097)) (node (lf 29139004497941) (lf 12953575599) (lf 59930162520101) (lf 3195211)) (node (lf 12953329817) (lf 127007486173319) (lf 69826438291503) (lf 14227767324)) (node (lf 7315267629) (lf 16174948559) (lf 17114783975) (lf 14362894422))) (node (node (lf 13745036271623) (lf 1098981675319459988) (lf 12839352759550854397980) (lf 3293449)) (node (lf 954846693886673028) (lf 35738289143856) (lf 495453140528414790) (lf 3178861)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 62129856913457) (lf 15435874339)) (node (lf 3288719399) (lf 14430150867) (lf 8523833403) (lf 117661971955796))) (node (node (lf 42333143965709) (lf 16845889723) (lf 17114587355) (lf 3211559)) (node (lf 119307280490633) (lf 680003) (lf 893035) (lf 117657408552976)) (node (lf 127005338443943) (lf 5167947789) (lf 679987) (lf 16107503728)) (node (lf 1450033) (lf 9002984002601856041108) (lf 2089087) (lf 139652339056726)))) (node (node (node (node (lf 4630585349) (lf 17046683755) (lf 4630585349) (lf 4630585349)) (lf 7084346957107568115856) (lf 1777879) (lf 141304359002305)) (node (lf 5570224147) (lf 1135011022429913260) (lf 17248755873) (lf 3211583)) (node (lf 104464343318670) (lf 1630279) (lf 139104127590605) (lf 10201423896)) (node (lf 876603) (lf 16040730831) (lf 16712114389) (lf 117660629778496))) (node (node (lf 1543577607) (lf 33538661720085) (lf 6241869907) (lf 3162371)) (node (lf 46732801155093) (lf 17114325179) (lf 486445941139456068) (lf 3342667)) (node (lf 1581217) (lf 14564253893) (lf 140203907735759) (lf 876572)) (node (lf 7315365933) (lf 14027432081) (lf 2023655) (lf 876611))) (node (node (lf 92919001325703) (lf 16510238886) (lf 139103053766869) (lf 3211543)) (node (lf 47830433718291) (lf 35738154827808) (lf 495452590436827174) (lf 3252619)) (node (lf 125906229469349) (lf 1925325) (lf 508966138500743216) (lf 2064419)) (node (lf 7449468967) (lf 14430134419) (lf 16980598971) (lf 15772319828))) (node (node (lf 11745239183) (lf 35738222026781) (lf 1827031) (lf 3162411)) (node (lf 118757524668552) (lf 1728707) (lf 1941739) (lf 15771762704)) (node (lf 15503581351) (lf 15906513101) (lf 2007267) (lf 105565196386356)) (node (lf 62126769446957) (lf 52232641470535) (lf 69826438225983) (lf 131956697071716))))) (node (node (node (node (node (lf 155653) (lf 15772467302) (lf 155653) (lf 155653)) (lf 132503030849705) (lf 51682885648406) (lf 141304358887647)) (node (lf 26939175837705) (lf 11658630518499585654812) (lf 14967070935) (lf 3326251)) (node (lf 14698111123) (lf 11953868503918561476612) (lf 62129722662989) (lf 10200776728)) (node (lf 97318121824393) (lf 15906480269) (lf 2023635) (lf 125356405981236))) (node (node (node (lf 9463472261) (lf 16913465464) (lf 9463472261) (lf 9463472261)) (lf 3557187603) (lf 1777877) (lf 17249067201)) (node (lf 945853788618653843) (lf 1432213954964701230) (lf 1153043564894748832) (lf 3293509)) (node (lf 1318945) (lf 14430101703) (lf 1957999) (lf 139648178307096)) (node (lf 1532079) (lf 16040845519) (lf 16443547861) (lf 131954281152576))) (node (node (lf 4765048839) (lf 103915996881045) (lf 14967087323) (lf 3260675)) (node (lf 117108257235091) (lf 17114325167) (lf 1062975421309026468) (lf 3277149)) (node (lf 417827) (lf 114362498449544) (lf 131407143362735) (lf 17046683676)) (node (lf 15906250925) (lf 16174948497) (lf 140754200477940) (lf 16107724912))) (node (node (lf 10268778629) (lf 4094124059) (lf 1135028616763703500) (lf 3293467)) (node (lf 18143619768341) (lf 1153027620231151792) (lf 1108016365720617126) (lf 9663905808)) (node (lf 1026915284316102788) (lf 1053962173398220994) (lf 1153054011731607728) (lf 1597608)) (node (lf 16040468655) (lf 50583239802948) (lf 139104127525053) (lf 125358687682646)))) (node (node (node (node (lf 1597573) (lf 139653412798566) (lf 1597573) (lf 1597573)) (lf 97318390276241) (lf 999917878962176198) (lf 9445881521099734106302)) (node (lf 7674638256168252850316) (lf 139100906021045) (lf 17114587351) (lf 3195187)) (node (lf 2213753419977885646860) (lf 13758931077) (lf 13429734148749316948012) (lf 105563317338136)) (node (lf 792726454291169416) (lf 7449747535) (lf 2056371) (lf 131953475846196))) (node (node (lf 10000375941) (lf 12148170899) (lf 14564368537) (lf 17249050865)) (node (lf 46730922074131) (lf 12953575599) (lf 15504023779) (lf 3293511)) (node (lf 35736342700049) (lf 14430036103) (lf 69826572574799) (lf 12885426204)) (node (lf 1417261) (lf 62127843418129) (lf 16712130791) (lf 14227767363))) (node (node (lf 13356032135) (lf 1098981675319574676) (lf 51133398294557) (lf 3350935)) (node (lf 117110136316053) (lf 35738356162593) (lf 1892455) (lf 3244383)) (node (lf 55528894341157) (lf 647245) (lf 9372022478413690945710) (lf 1597475)) (node (lf 15906349229) (lf 5704933395) (lf 140754200461528) (lf 2064579))) (node (node (lf 11342585993) (lf 12819341499) (lf 1576312102422495310) (lf 3309861)) (node (lf 13745371906056) (lf 1153027620096835744) (lf 66528037642343) (lf 9664225296)) (node (lf 1324114368157466630) (lf 7315529805) (lf 1007667) (lf 15436415078)) (node (lf 12819226767) (lf 9003002018649834406084) (lf 9445872513899808129212) (lf 131955757547606)))) (node (node (node (node (lf 106662426886276) (lf 16644923512) (lf 106662426886276) (lf 106662426886276)) (lf 132504104607913) (lf 1108007568553951430) (lf 9408965512754617893054)) (node (lf 1543675923) (lf 139100905971885) (lf 17248805025) (lf 3277117)) (node (lf 3394471143134332092428) (lf 125908377247941) (lf 139104396091597) (lf 117657945423896)) (node (lf 385069) (lf 6375989263) (lf 9224480056518695862450) (lf 12885450816))) (node (node (lf 13221798021) (lf 1482805) (lf 16711884953) (lf 17249018049)) (node (lf 46731190542357) (lf 140200686117039) (lf 55531981545509) (lf 3244363)) (node (lf 1319065) (lf 127008023044231) (lf 140203907735783) (lf 14362001436)) (node (lf 4094009381) (lf 16174948559) (lf 17114783959) (lf 15302418532))) (node (node (lf 13745036271621) (lf 12752142502) (lf 1567303803656044572) (lf 3326217)) (node (lf 954862087250813074) (lf 35738289143840) (lf 495453140528414758) (lf 3309933)) (node (lf 95119098552453) (lf 1695949) (lf 508967238281003088) (lf 1925155)) (node (lf 4228259887) (lf 14698586323) (lf 13946306040904549089338) (lf 125358553464916))) (node (node (lf 9887797121270329483268) (lf 9224227824150620029082) (lf 1827035) (lf 3227943)) (node (lf 87971199090824) (lf 811075) (lf 909419) (lf 125353990062096)) (node (lf 11342766215) (lf 7315628109) (lf 67076786634802) (lf 16644374648)) (node (lf 35737416622097) (lf 9003002017000365523092) (lf 69827243663455) (lf 126459138850916)))) (node (node (node (node (lf 4630618117) (lf 17047576702) (lf 4630618117) (lf 4630618117)) (lf 8855301943827497320616) (lf 16711885015) (lf 17249067257)) (node (lf 3025491222364862709779) (lf 1564735) (lf 1153043565163249872) (lf 3277119)) (node (lf 122056529363086) (lf 56630687948871) (lf 139104127590573) (lf 15771828248)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 16712114357) (lf 125357211287616))) (node (node (lf 2617319431) (lf 32988906012708) (lf 8255152219) (lf 3187075)) (node (lf 29139004465157) (lf 17114325179) (lf 486445941139456036) (lf 3178833)) (node (lf 10805780625) (lf 14564253833) (lf 140203907735727) (lf 1925148)) (node (lf 3984766962290204639244) (lf 16174948557) (lf 2023639) (lf 1925187))) (node (node (lf 10268778631) (lf 16510337190) (lf 14832804045) (lf 3277079)) (node (lf 47830433718279) (lf 106115691421857) (lf 1108016365720846534) (lf 3187075)) (node (lf 125905424130181) (lf 1695939) (lf 1153054011731837136) (lf 17046683683)) (node (lf 7449600047) (lf 14698569875) (lf 17114816731) (lf 131955623329876))) (node (node (lf 13892722831) (lf 33539064504349) (lf 17114587343) (lf 3195179)) (node (lf 118757994471560) (lf 1859779) (lf 1958123) (lf 131951059927056)) (node (lf 127005338427527) (lf 14832738501) (lf 2007251) (lf 12080144436)) (node (lf 62126769446929) (lf 52232641470487) (lf 69827176546398) (lf 136354743648356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131956831289446) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607919) (lf 47834259308566) (lf 141304358887615)) (node (lf 44531361882121) (lf 11658617006051033448476) (lf 17114587355) (lf 3178801)) (node (lf 14698373275) (lf 11953940561512599404548) (lf 62129722662957) (lf 10200834072)) (node (lf 97318121808009) (lf 1695823) (lf 2023603) (lf 126455917625396))) (node (node (node (lf 10000343173) (lf 139654620758136) (lf 10000343173) (lf 10000343173)) (lf 11289668610479358230546) (lf 16711885013) (lf 141304224751857)) (node (lf 1220629) (lf 12953575611) (lf 1153042465383121056) (lf 3342661)) (node (lf 18143888220177) (lf 15503843527) (lf 69826572574823) (lf 286748)) (node (lf 1925295) (lf 16040714383) (lf 16443547829) (lf 136352327729216))) (node (node (lf 11208302727) (lf 134702322458773) (lf 14698569883) (lf 3293443)) (node (lf 117110136283283) (lf 1581121) (lf 1099004218327990436) (lf 3293533)) (node (lf 811043) (lf 118760544960648) (lf 9372026984762366017710) (lf 1376291)) (node (lf 12684992677) (lf 1728595) (lf 1153058410315284696) (lf 16643981379))) (node (node (lf 11342520453) (lf 8254890043) (lf 1826911) (lf 3326241)) (node (lf 144128933447761928) (lf 1153027620231151776) (lf 9076870067985174806694) (lf 11275468816)) (node (lf 1026919682631049348) (lf 1679437) (lf 1153054011597390000) (lf 14228455508)) (node (lf 12819226791) (lf 50583239802900) (lf 9445872513900345131228) (lf 126458199326806)))) (node (node (node (node (lf 1204359) (lf 16107044971) (lf 1204359) (lf 1204359)) (lf 132503030833321) (lf 1108007568621101266) (lf 9445881521099733975230)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 17114587343) (lf 3227955)) (node (lf 3394345040695296950284) (lf 15369674949) (lf 13429720636300764741676) (lf 10201096216)) (node (lf 92919873962120) (lf 6375989319) (lf 1859795) (lf 136351522422836))) (node (node (lf 11074117765) (lf 1532083) (lf 2040025) (lf 141304224686273)) (node (lf 46732801122323) (lf 1581247) (lf 1053968771944571074) (lf 3342663)) (node (lf 1297071879269613584) (lf 15503777927) (lf 69826572574767) (lf 548892)) (node (lf 3288703013) (lf 1513254010252525584) (lf 16712130775) (lf 14228676692))) (node (node (lf 891803995215036551) (lf 1098977826827436180) (lf 51132995575837) (lf 3178761)) (node (lf 117110136283269) (lf 35738221944865) (lf 61029808365639) (lf 3318163)) (node (lf 55528894275589) (lf 745549) (lf 1974385) (lf 14227767331)) (node (lf 15906218125) (lf 6107619411) (lf 2056315) (lf 17046683715))) (node (node (lf 11342651529) (lf 12685107355) (lf 1576329145188302926) (lf 3326245)) (node (lf 17593863946248) (lf 565315) (lf 66528037642341) (lf 13087408144)) (node (lf 11745435815) (lf 6241755205) (lf 811091) (lf 1376363)) (node (lf 16040583343) (lf 8117540287063797563540) (lf 9335178535360133824700) (lf 136353804124246)))) (node (node (node (node (lf 1089541) (lf 2064491) (lf 1089541) (lf 1089541)) (lf 132503030800529) (lf 14564384981) (lf 141304359002353)) (node (lf 1812127763) (lf 864795044787683500) (lf 17248788689) (lf 3309885)) (node (lf 12819112091) (lf 125908377182341) (lf 139104396091565) (lf 125354526933016)) (node (lf 483373) (lf 14027448519) (lf 16980582645) (lf 13087801408))) (node (node (lf 7231862348606289805445) (lf 33538661834789) (lf 1794139) (lf 17248952513)) (node (lf 29138736029701) (lf 17114341567) (lf 57731139018789) (lf 3260747)) (node (lf 12953329809) (lf 8486466157489704943750) (lf 132507192058063) (lf 15301640220)) (node (lf 3020201997) (lf 1712333) (lf 2089207) (lf 15435874371))) (node (node (lf 1188959098322862084) (lf 135252682358950) (lf 14832853205) (lf 3244301)) (node (lf 954862087049461892) (lf 292768064666468384) (lf 468430992672604198) (lf 3342701)) (node (lf 125905692598437) (lf 1679555) (lf 508967238281003056) (lf 16107044899)) (node (lf 7449485359) (lf 14295916691) (lf 17114833147) (lf 126458065109076))) (node (node (lf 112161729912964) (lf 1548349) (lf 14967038159) (lf 3260711)) (node (lf 972865490711117960) (lf 1614019) (lf 876643) (lf 126453501706256)) (node (lf 15503532199) (lf 14027432133) (lf 2023669) (lf 2064552)) (node (lf 62126769446959) (lf 9003002018649834291348) (lf 69827243663423) (lf 15301697636)))) (node (node (node (node (lf 2483200005) (lf 136355548954736) (lf 2483200005) (lf 2483200005)) (lf 8855301943827497320592) (lf 14564384921) (lf 141304358969537)) (node (lf 10403094675) (lf 69823350956091) (lf 999920078052524192) (lf 3350935)) (node (lf 999903581619568782) (lf 56630687883271) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 1433773) (lf 14966972615) (lf 16980549861) (lf 126456722931776))) (node (node (lf 4764803079) (lf 32988906012692) (lf 6376087635) (lf 3195139)) (node (lf 46732801187861) (lf 1564847) (lf 468429893160960036) (lf 3211601)) (node (lf 12953329817) (lf 14027366537) (lf 132507191861423) (lf 16107044892)) (node (lf 11879686309) (lf 1974481) (lf 2039929) (lf 1597547))) (node (node (lf 11342520455) (lf 135252682358950) (lf 16980353237) (lf 3293463)) (node (lf 1252013892092182534) (lf 106115557105825) (lf 1108016365720846502) (lf 3219847)) (node (lf 125906229502117) (lf 1925327) (lf 1153054011731837104) (lf 12080971828)) (node (lf 4058562945784431820814) (lf 8043744303020015894674) (lf 17114816699) (lf 136353669906516))) (node (node (lf 11745222791) (lf 35738221977645) (lf 1827023) (lf 3244331)) (node (lf 972865490711117960) (lf 1613893) (lf 1925347) (lf 136349106503696)) (node (lf 15503515783) (lf 15906480325) (lf 2007219) (lf 13087703092)) (node (lf 11215908654132681342992) (lf 47834326425623) (lf 69827176546366) (lf 16913301604))))) (node (node (node (node (node (lf 1106053) (lf 136354877866086) (lf 1106053) (lf 1106053)) (lf 132503030849681) (lf 51682885550102) (lf 140203773386943)) (node (lf 2951695233922430500872) (lf 106115557187765) (lf 140202699579599) (lf 3211569)) (node (lf 119859250946194) (lf 14295867589) (lf 62129722466349) (lf 11275534360)) (node (lf 792726454291169416) (lf 5436465223) (lf 2056419) (lf 12080472116))) (node (node (node (lf 11074084997) (lf 17047715966) (lf 11074084997) (lf 11074084997)) (lf 1482931) (lf 14564368537) (lf 17249050873)) (node (lf 15944596496403) (lf 12953575611) (lf 1859683) (lf 3211591)) (node (lf 35736342732825) (lf 13893165191) (lf 62129856897103) (lf 1376284)) (node (lf 1925307) (lf 1712209) (lf 16443416757) (lf 16913006656))) (node (node (lf 13355786375) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3318163)) (node (lf 99516071190661) (lf 35738356260913) (lf 9003074083391570215076) (lf 3342685)) (node (lf 1351717) (lf 118761216065672) (lf 8855513644349823500462) (lf 12080021539)) (node (lf 11611185293) (lf 5839167571) (lf 136905708437720) (lf 16644595832))) (node (node (lf 92919001391241) (lf 4228341811) (lf 69825364451415) (lf 3178789)) (node (lf 144128933447761928) (lf 9445602264933595480224) (lf 62129454243941) (lf 98965710602256)) (node (lf 1368103) (lf 5436448837) (lf 1007715) (lf 14362673238)) (node (lf 11745419407) (lf 46734747664404) (lf 9445872513900345131196) (lf 14362173526)))) (node (node (node (node (lf 1597575) (lf 16108052592) (lf 1597575) (lf 1597575)) (lf 132504104607917) (lf 1108004270019068102) (lf 9445881521099197104318)) (node (lf 7674638256168252833928) (lf 139101174472885) (lf 14967087265) (lf 3277107)) (node (lf 3394471143134332141588) (lf 14295801989) (lf 139104396091621) (lf 13087473688)) (node (lf 96768366002312) (lf 7449731143) (lf 1859763) (lf 16912908340))) (node (node (lf 11074183301) (lf 1466515) (lf 1777817) (lf 17249050817)) (node (lf 15944596496389) (lf 17114341567) (lf 1876069) (lf 3162443)) (node (lf 10805780625) (lf 127008023109831) (lf 69826438291535) (lf 1597468)) (node (lf 4094042157) (lf 1712335) (lf 2040055) (lf 14362001475))) (node (node (lf 1122313) (lf 9002857884217955877012) (lf 1567303803656110156) (lf 3211529)) (node (lf 810731505810817156) (lf 292768064666468384) (lf 61029808136231) (lf 3342687)) (node (lf 10773348923200854310916) (lf 745551) (lf 62129856946225) (lf 15301640227)) (node (lf 1433647) (lf 5839151123) (lf 8523833435) (lf 17047249022))) (node (node (lf 15944059559941) (lf 12819325083) (lf 14967070935) (lf 3162407)) (node (lf 17593863929864) (lf 581699) (lf 1925227) (lf 116557896908816)) (node (lf 96218610196615) (lf 7315497029) (lf 811059) (lf 1925288)) (node (lf 16040452239) (lf 9003002018649834406036) (lf 9445872510601273245884) (lf 16913186902)))) (node (node (node (node (lf 2483101701) (lf 2064619) (lf 2483101701) (lf 2483101701)) (lf 132504104607889) (lf 14564384981) (lf 17249067261)) (node (lf 3422740499) (lf 1135012671898730668) (lf 17248788641) (lf 3326269)) (node (lf 14966841505) (lf 8412670172895966150788) (lf 132507057627309) (lf 126454038577176)) (node (lf 876589) (lf 14966989007) (lf 16712114405) (lf 116561118134336))) (node (node (lf 1105927) (lf 29140480991253) (lf 6376104027) (lf 9482770506747171700928)) (node (lf 46730922074117) (lf 1564859) (lf 59930162274341) (lf 3293515)) (node (lf 1319057) (lf 14027382981) (lf 132507192058031) (lf 15435874332)) (node (lf 7315234853) (lf 16174948557) (lf 16577781975) (lf 15436636262))) (node (node (lf 9731907719) (lf 16510337202) (lf 16980353243) (lf 3293453)) (node (lf 954862087250813060) (lf 35738289045536) (lf 495453140528185382) (lf 3285391)) (node (lf 99517145063557) (lf 1794253) (lf 508967238012370992) (lf 16643981347)) (node (lf 4228243495) (lf 14698602707) (lf 16980599003) (lf 14227955796))) (node (node (lf 9731956871) (lf 35738222026805) (lf 17114587351) (lf 3309863)) (node (lf 118757994471572) (lf 1630403) (lf 1007723) (lf 9664552976)) (node (lf 127004935774343) (lf 14832771277) (lf 2056437) (lf 17047027838)) (node (lf 35737416605713) (lf 1761367) (lf 69827243532351) (lf 15772450916)))) (node (node (node (node (lf 4630683653) (lf 16913399920) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 16711885015) (lf 17249067249)) (node (lf 14161191059) (lf 69823350956079) (lf 1153043565163249824) (lf 3178821)) (node (lf 122058542678158) (lf 12027664488512300269574) (lf 9298240007368015970476) (lf 136349643374616)) (node (lf 1532077) (lf 16040714439) (lf 16980549845) (lf 12885778496))) (node (node (lf 2617434119) (lf 29140413874196) (lf 8255168603) (lf 3227907)) (node (lf 46732801122309) (lf 17114325167) (lf 1099008066820260036) (lf 3342673)) (node (lf 303139) (lf 118761216065732) (lf 140203773452495) (lf 16643981340)) (node (lf 12685025453) (lf 1712273) (lf 141303956283609) (lf 1925315))) (node (node (lf 9731907717) (lf 4228358203) (lf 16980353229) (lf 3162395)) (node (lf 1252047976952643590) (lf 141300197728433) (lf 1071983720075411622) (lf 3342715)) (node (lf 125906229436549) (lf 1794243) (lf 1085498367919390896) (lf 12886278208)) (node (lf 11879702695) (lf 1744981) (lf 141304224653501) (lf 16913170516))) (node (node (lf 13892706439) (lf 35738221977629) (lf 2089183) (lf 3260715)) (node (lf 1270064576834273307) (lf 55531042086981) (lf 2056427) (lf 16912613392)) (node (lf 1035923583082487942) (lf 15906611405) (lf 2056439) (lf 116560312827956)) (node (lf 11216124826914795126800) (lf 52232641372183) (lf 69827176415294) (lf 139653278580836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cfa2e9c4f70ba5 0x161412d482984fe 0x15f4128425384a6 0x89c12b4247848e) (w 0x20ae1e3840284b7 0xaa615482b30351 0xc5a159c5690bfd 0x17aa416c5a50b4e)) (q (w 0x8f22f5c5ef0aee 0x121c20445ef8172 0x2e4074482f8b66 0x130c2bc84c89063) (w 0x18ec333814e8987 0x202264c0050c72 0x163c26e483383de 0x14942fe48358b0a))) (q (q (w 0x160c2c48608906f 0x11f423983629073 0x20f62b884029077 0xfb61fa857b07d9) (w 0x167c2f2858907dd 0x167c2ea85e487eb 0x21061e383e4907f 0x1042421c5b30819)) (q (w 0xc8c205c40b0b06 0xc3c1f8484588ea 0x8b40834847819a 0x1b5c33a4849845e) (w 0x166c2d088228ceb 0x213609c87a69097 0x6a2427c13301f5 0x1342153c2a70562)))) (q (q (q (w 0x10a43bf42b18952 0x10ac3ee48518f1a 0x10b438f48538866 0x18642f44855885e) (w 0x32c1f748578baa 0x216e09c87a490b3 0x17262e585750b91 0x17a22e5c6dd0d61)) (q (w 0x16542e0485d8baa 0x2186275855690bf 0x218e2da82c104ad 0xca42db817509c1) (w 0x21963cc875f0f3a 0x95a433c32909c1 0xca420748698b76 0x21b623c840c90d7))) (q (q (w 0xfaa437c5690bf5 0xf1c1f34871860e 0x21d62ea85e690e7 0x104243bc22710c5) (w 0x10462d9848b0656 0x6a242cc5a710b1 0x21e60a881590fee 0x217243dc32b0815)) (q (w 0x196406e485d8c2e 0x21f62c2824a8cb3 0xbaa43fc2090351 0xef425248818426) (w 0x221614d82d69107 0x221e3b280cb0eb9 0x22262cd85950f1d 0x2224445c5af0b8d))))) (q (q (q (q (w 0x223e28785ea911b 0x1f72323c6470cb9 0x1dfa32ec5950b3e 0x1ada448c5a10b3e) (w 0x66c1a886810d9a 0x16842ca878c9127 0x225e0b98258912b 0x92a44cc5af0b89)) (q (w 0x4a44dc0c50456 0x18a42e4489d8656 0x228614d8256913f 0x1684451c28f0bd1) (w 0x66c3258682914b 0x229e2da82568d07 0x47a454c17304a5 0x8bc12b48ab856a))) (q (q (w 0x22be2ec81a8915b 0x962458c5250c01 0x89c12548b38afa 0xd141ba8346916b) (w 0x22e60de81a8916f 0x1fb23e3c7c70025 0x103a219c4210866 0x13b438a48bb8656)) (q (w 0x8bc00948bd8e3a 0x23060b68252917f 0x95a15cc2b90351 0xbdc44e48c3855a) (w 0x23162c8840e913b 0x102a463c13d0ebd 0x164412c48c988f2 0x175c22348cb8b06)))) (q (q (q (w 0x233e22f849a919b 0xf9a468c5b504b1 0x1a040cd48d38ae2 0x23562d485c48d03) (w 0x235e099847f0945 0x96246cc177031d 0x5d42dc832d117e 0x110c1bd8362917f)) (q (w 0x236e25184a5073a 0x159246ec57d0bc9 0x22aa46fc515041a 0x100a455c13908fe) (w 0x16ec12c48e18566 0x23962cc85c691c7 0x1c0a473c30d0989 0x10a42e348e984fe))) (q (q (w 0x15c411e48eb8b32 0x23be2ea860891db 0x19f4478c6d90c7d 0x72428f48f3800a) (w 0x64247ac4bf098a 0x23de28f81c30392 0x23e614582930351 0xd4400288f10d65)) (q (w 0x23ee36c86b291e3 0x130247ec519097d 0x17642c948ff8a32 0x192c32449018462) (w 0xf8c2b684b88c93 0xadc0e281a88c97 0x89c12d824d0496 0x241611685929207)))))) (q (q (q (q (q (w 0x241e1f182fd097d 0x242614d85cd0bfd 0x170a485c22d0351 0x16ac2e1490d8b36) (w 0x170621485c0921f 0x1ca2488c5dd0351 0x18fc00249138166 0x77c171463f8c82)) (q (w 0x242c12b464183ca 0x89c124491582f2 0x24661388592922f 0x17f20b8c1710351) (w 0x23cc0cd491b8536 0x24762b5823c91e7 0x12e233ec67d0335 0x1acc1a8491f8ace))) (q (q (w 0x248614381a88d67 0x1cf2480c3d91201 0xbc12549238166 0x249e0e2824a924b) (w 0x244a494c0b9047d 0x146c26049138172 0x24b617e83e69257 0x12497c56b0bfd)) (q (w 0x1d0231cc63b0c72 0x13fc488463b8166 0x24c6059872a9223 0x182a499c1750ebd) (w 0x15ac2fd49358baa 0x16ae2d585c6926f 0x184a49cc3150989 0x2d4077493b8582)))) (q (q (q (w 0x197e36d865e927b 0x164a49fc21f04ad 0x46a4a0c3d5045e 0xf442064943813a) (w 0xd442e586c8928b 0x2060f380808b97 0xb624a3c06d01f9 0xa34490494983f6)) (q (w 0x252e23c849c9243 0xfb24a6c0bd0e85 0xf642c9494f85fa 0x10142b684d092a3) (w 0x162c0de824892a7 0x17ea4aac1c30bce 0x16642e049578a4a 0x256623a84088b83))) (q (q (w 0x89c492c925122d 0xf5c237840892b7 0x257e1ec840e92bb 0x11dc30649618b76) (w 0x24824b1c5bb055e 0x18324b2c28f102e 0x12a4269496788fe 0x25ae21685c692d3)) (q (w 0x67c11481630491 0x25b60258258833f 0x224a4b7c39f0a91 0x126a4b8c52f0a62) (w 0x12ac26e49738892 0x25de292896892eb 0x12924bcc56709a1 0x25f622f897b876a))))) (q (q (q (q (w 0x20ee3be87891075 0xa9a4bfc243098d 0x260617282eb041e 0x3da4c1c4790945) (w 0x171a4c2c0fb004a 0x5e412a49878b2e 0x16d415782549313 0x263620a89449317)) (q (w 0x179a4b1c62312c5 0x78445c498f8a1e 0x264602384e09173 0x92c12882291171) (w 0x163c124425185d6 0x16c427049938af2 0x15e42c7824c932b 0x26661de8562932f))) (q (q (w 0x102a324c6490009 0x814490499b88ee 0xba41558920933b 0xafc15c499f85d6) (w 0x26861de85648573 0x9524d1c5230c15 0x79412c49a583d2 0x6a40f2c22704b6)) (q (w 0x26224d3c57f0bb2 0x16e412d49a98b72 0x26b619683469357 0x210a493c9270499) (w 0xa6c12949af88ee 0x18044d9c1671363 0x26de2928554936b 0x47a4dcc29b04a9)))) (q (q (q (w 0x79e15e825303ce 0x13524ddc1df04a5 0x79448149bd8952 0x26fe488860a9207) (w 0xfc44e0c30d02c5 0xef41a349c3849a 0x271e04f8592938b 0x12fa4e4c45d07dd)) (q (w 0x6a2288c5110612 0xa624e5c2910512 0x182a14cc19d0346 0x12ac26d49cd8b16) (w 0xaac4dd82e8939f 0x274615682529377 0x24424e9c42d0b91 0x2756308860d0a76))) (q (q (w 0xc141a888fb0d41 0x267c4ce89808d43 0x17942c384c691f7 0x6a415d860c933b) (w 0x13e42f342bb9222 0xb9412582510b16 0x15fc3084251851e 0xe94419460f8c1e)) (q (w 0x12602480808c23 0xcd2040c4fb0a95 0x13ec2a3433585ee 0x151627d85448a8f) (w 0xf72256c2fb0959 0xbd418b43dd85f2 0x152e17a882c862f 0x1522416c4191089))))))) (q (q (q (q (q (q (w 0x13e428e454989f6 0x147e27c851e8a3b 0x96a290c4f90a41 0x13ec4b748338b5e) (w 0x267e31889d292df 0x1432284c4f10a11 0x13c4285450d89e2 0x5ae0a0816a8a17)) (q (w 0x8920b4c14102d1 0xbb418242258286 0xc7e177831e860b 0xc0a190c2ef0641) (w 0x4fc0a7430385da 0x236602e88d8829f 0x239a47fc59d11fd 0x167449548e78b46))) (q (q (w 0x24e62d189389257 0x25524cec59d1339 0xbd446d49558526 0x24562dc891491b7) (w 0x25da47bc4f911ed 0xbdc45f497789ce 0x25c62798970917f 0x12264c13f0991)) (q (w 0x18f400246458c8a 0x1632180048c7b 0x66a321c6790335 0x19fc0cd46798cf6) (w 0x19ee34682248337 0x89233fc68f0449 0x1a44112468b8d16 0x89634482248d1b)))) (q (q (q (w 0xd42344c6af06a1 0x1ad41a8468f8d62 0x1abe35b83508d23 0x174a1a8c6b906a1) (w 0x1b6c33745d38dbe 0x190e36d86428cdf 0x1a22112c6db0449 0x1b7431e46898db6)) (q (w 0x19e636e86788c7b 0x1a3a345c6dd0d15 0x1b64334468f8dba 0x19ce36c86728cd3) (w 0x19ea354c6d90d51 0x1b5c002467b8db2 0x66e36b819a800b 0x1942348c6d70d21))) (q (q (w 0x1b3432b46518d9a 0x198e36686628caf 0x1aaa351c6cd0d45 0x1b3436246ab8d9a) (w 0x191636686448d63 0x19b2357c6cd0d5d 0x1a74329466d8d3a 0x1a5e34e86968ca7)) (q (w 0x4a332c69d0cc9 0xd6c009469d8f7e 0xbe617c801286b7 0x4a17ac2f50025) (w 0x1ef400946b58e96 0xbde17b80128d6f 0x4a17dc2fb0025 0xd7c009435586aa))))) (q (q (q (q (w 0x1ae63b1801286bf 0x4a362c7b30025 0x1e5400946cd8f5a 0x1b663e580128daf) (w 0x4a36dc7cf0025 0x1ec400946dd8f86 0x1d2e3db80128dbf 0x4a387c70f0025)) (q (w 0x1bb400947638efa 0x4e39780128ddb 0xd8a008c01106c5 0x3c1b1400b8016) (w 0xd8e2cd895a801f 0x94a397c5a112a9 0x15bc11f477d922a 0x3c00582f88f2b))) (q (q (w 0xf5441c85390f5b 0x1ec423d87ac8f63 0xf541e984f90a26 0x167c22e83ef07ea) (w 0xf5418782f88f5b 0x167c22e83ef07da 0x1ece13f87408f63 0x1ede111822111e5)) (q (w 0x1ef61de830d0691 0x934493802702c5 0x3c00887c68f7f 0xb623e1c8130016) (w 0x16e427047cb84fe 0xa52479c1750f9f 0x17942b285d9041a 0x24562ce850f0bd6)))) (q (q (q (w 0x255629289b512d1 0x14744adc1cb0bd1 0xfb41be8589136b 0x11741fa859f07de) (w 0x249c14b824a87eb 0x229a2eec58b0bba 0x2f41f349d78572 0x6c41b7889293b3)) (q (w 0x276e25d84bd09e2 0x27763c585250f09 0x9324efc1fb05ad 0x168411389e182ae) (w 0x1e2c276878293c7 0x1ffc276882093cb 0x1ff4276881e93cf 0x17762bb85dc93d3))) (q (q (w 0x201627484ed1009 0x126a4dac9b50bc9 0xdf44da49eb8766 0x167c41f85d507d6) (w 0x5d426e49ed88ba 0x27c615582e893df 0x173427285230bf9 0xbc12449f38b0e)) (q (w 0x23c20cfc19f0452 0x14721e4c3cb0792 0x234c11e49f58392 0x17a40e188ae93ef) (w 0x175430648af8bd6 0xbc0e4816293f3 0x17a42c582490496 0x67c12541638bd6)))))) (q (q (q (q (q (w 0x140c1a8419f8452 0x37c002865a93f7 0x1abc369850c93fb 0x230e11388c28da7) (w 0x16cc4fc49ff8b76 0x280e2ec85e89403 0xd02502c41707dd 0xc8c4174a07864e)) (q (w 0x282e23088709413 0x283624484830f85 0x105c50585bb081a 0x29c3224a0f87a2) (w 0x284629284d0814f 0x4436b4a138952 0x1b6a50ac00b001e 0x285e40d800b001e))) (q (q (w 0xf9250cc61913f1 0xab41704a1b8892 0x13c42798552943b 0x51425d874e943f) (w 0x12242054a21827e 0x28962d986129447 0x17f2423c5a7108d 0xf8a513c1d303aa)) (q (w 0x1802514c2f105da 0x142a515c1d303aa 0x6c427886890da2 0x1aee34486ba945b) (w 0x28be2db83290811 0x23ba518c1b10a15 0xb044fc4a338c2a 0x28de27a84ba946b)))) (q (q (q (w 0x19ee133867b0cf9 0x28e627d81e911f1 0x25a251dc04109a9 0x12ea51ec1d503a2) (w 0xbfc1e44a3f8952 0xf2651483e507d2 0x22d2520c39109a1 0x28ea521c5a1051e)) (q (w 0x12a425c403f807e 0x168414789169477 0x291e15782e2948b 0x2812524c2a10bf9) (w 0x14541534a0587a2 0x28b61b98a2c9497 0x13c451886830da9 0x13dc27985fa9463))) (q (q (w 0xa742e885fe949b 0x29461b984b8949f 0x136a529c5a70fbd 0x12a401f4a558652) (w 0x28de2788a3694af 0xbd2258c4b10ae5 0x3143624a598066 0x4400786c494b7)) (q (w 0x105c4354a5d8016 0x16845294a5f87a2 0x29862dd825a94a7 0x17fa531c0cd0db1) (w 0x1e8450a4a658536 0x299e2c8840c942b 0x192e1b3836b0c95 0x21d2534c5d10bf9))))) (q (q (q (q (w 0x29ae2d082930a2a 0xbda48dc5231235 0x292c2b24a6d8022 0x5e426e4a4b85ce) (w 0x3c36f4a6f8a6e 0x29c63f480110016 0x270a539c2ad05c5 0x169c11580c5124e)) (q (w 0x16ec45d49c3908e 0x29ac15c860c9177 0x26fa535c5d50c2a 0x188410782050552) (w 0xf0409a8a4a937f 0x28ba09ac62d042e 0x102a10bc41707a2 0xca41a343c18632))) (q (q (w 0xec41db87c2945f 0x29d62ec85e69497 0x6a447c85150bcd 0x29e60078a5894ef) (w 0x138a4eac2c313a9 0x285a53dc535064a 0x6a250bc81b0022 0x1382102c20f040a)) (q (w 0x29b253ec4130b1a 0x1b72195c3230656 0x29b64078011001e 0xbda53fc3670971) (w 0xf444234a81818a 0x2a1618583489507 0xcfa256c4fd0959 0xcfa543c3470052)))) (q (q (q (w 0x3141f84a89862e 0x2a360f685469517 0x20fa500ca0111de 0x2622547c51308c2) (w 0xe642a44989857a 0x2a4e51e82d69523 0x62a54ac043063d 0xe1c2684a97809e)) (q (w 0x8c045438b8716 0x7dc16c4a99811a 0x2a6e0b6825483ef 0x2a7618080b707d1) (w 0x376002865b01b9 0x1d232dc4290b91 0x8e045808d0046 0x11f4045c3af0945))) (q (q (w 0x217e313885e953f 0x1d246ac61b11a9 0x2340e0802b0702 0xe7419a402b8112) (w 0x30402d86b88703 0x2582550c0f701f6 0x31c07e4aa38652 0x168412840fd80c6)) (q (w 0x16d449a42518c5e 0x2a9e31585e4954b 0x1792554c45d07d9 0x8144f84aab8a1e) (w 0x26064c082891396 0x26fe2d88533137d 0x2642556c41d10d9 0x2f43934991808a)))))))) (q (q (q (q (q (q (q (w 0x96402280f8955f 0x1da427687709563 0x2ad630c89349567 0x1712316c62d1301) (w 0x103a4c0c5950c4a 0x16c17c4ab79196 0x270618789c09573 0x2aee31c869f0609)) (q (w 0x1dc2308c6110c25 0x2afe3b58abd89d6 0x1842560c51b0bd9 0x12ac26046118b16) (w 0x26960f689a49587 0x1ae24e0c9c107d9 0x262a562c0cd018a 0x2b1e0bc8541139a))) (q (q (w 0x17ea564c0b907c9 0x70c1714acb8a56 0x2b3e1e883ea959b 0xfaa568c41f0b8d) (w 0x2702569c423061a 0x11742f549c18846 0x12a427384ba95ab 0x10641de84a295af)) (q (w 0x10dc21e83e495b3 0xf9c059872c95b7 0xfba56ec2ed05e2 0x3a256fc3eb0062) (w 0xbc41f34ae18162 0x2f43964ae385da 0x109c42c4ae395c6 0xef420c849a90b3)))) (q (q (q (w 0x2b9e09b849c95cb 0x2ba631583c30941 0x14fc575c32509b5 0x14cc3044aed8b62) (w 0x16dc52a4aef8b62 0x2bce036876095e3 0x2f457ac27f0479 0x2be618683f095ef)) (q (w 0x3e257dc1c902c1 0x16dc4354afd80da 0x2bfe23f860e90d7 0x144c544ca871511) (w 0x2c064d083bd0832 0x16742ea82910bcd 0x19a40a74b038a36 0x2c1e05983e6960b))) (q (q (w 0x2722584c4ab11cd 0x2b743d54b0b8b3e 0x2c3613f82d295bb 0x21b2587c13905c9) (w 0x19c079486d8836 0xa6c1744067825e 0x4dc2514b1183e2 0x2c562d68ad09627)) (q (w 0x126a58bc50f0981 0x11f424d4b1988ca 0x2c7618684be9637 0x282a57cc5a315f1) (w 0xf4420b8a0b8b3e 0x2c86244887a963f 0x2652555c59d1555 0x265619684ab02ee))))) (q (q (q (q (w 0x127a591c5890bd1 0xb4a592c62f027a 0x106443d4b27824e 0x78c2ad4b2988f2) (w 0x2cb618683ec9657 0x11dc24d4b2f8196 0x29d62878a749663 0x2be20e6c1cd0a3d)) (q (w 0x12ac2624b3387aa 0x2cde23e849c966b 0x228a466c46f1199 0x16744c748a38c5e) (w 0xfac2c485e4931f 0x167c1ba83791673 0x16dc19484e29677 0x2cfe09984a4967b))) (q (q (w 0x147a589c47f1625 0xbbc200451f8396 0x1b43df42f185e2 0x2d061d885628f7f) (w 0x2d0e2b283990ab9 0xec45a2c30d067d 0x14f42ae4b478646 0x2d2e0bb818c9693)) (q (w 0x12e2597c42b165d 0x2d3617982ed09d2 0x1032567c30d159d 0x10325a7c3d70906) (w 0x2bec25f4b5187ae 0x2bee2bd858d098a 0x6325a9c3bd0691 0x30c5994b5582ea)))) (q (q (q (w 0x2d6602d80fa96af 0x223a4c3c5af130d 0x16ec12e4b5b8c56 0x143c30a85e496bb) (w 0x24ea5afc59d0baa 0x16bc472493b8b6a 0x2d86036834891cb 0x167c1f54b63877a)) (q (w 0x185c41f4b6588ba 0x2bcc4274b6788ba 0x5d412c4af3885e 0x2dae09980f696d3) (w 0xa6014803101f1 0x16ec0228047156d 0x25162dd8944956f 0x21d25b6c21f0479))) (q (q (w 0x165c4b54875959a 0x2dbe22485ec959b 0x2dc611385a50499 0x16940ac80c10499) (w 0x2dd603680fa96e7 0x1efc07c4b77885e 0x2de623b86088f7f 0xbce17982ef1421)) (q (w 0x962508c1c702c1 0x5645b84b7b844e 0x1c342118adc96fb 0x443664add95e6) (w 0x2dfe3ec800f0016 0x2e0606080c70d99 0x9225c1c1e30a91 0x21fa5c2c1590452)))))) (q (q (q (q (q (w 0x16e412a487f8402 0x2e261e38404970f 0x241252fc5b714bd 0xcc0b049058b72) (w 0x13540ec81688067 0x12ac4794b8b89a2 0x2b405f8648971b 0x3c008870e971f)) (q (w 0x23325c8c71b0016 0x6a2466c45707ae 0xaf415b88f91582 0x160c30b89669583) (w 0xed400749678b12 0x25fc2f64b93875e 0x25fe2c6857b0b12 0x6a2552c2b91549))) (q (q (w 0x17940e58b9584d6 0x2c5364b978bd2 0x1edc11e4a6d901e 0x2b3e2d18ace8f6f) (w 0x372034c06901e5 0x8f412082230042 0x116c43840dd87c2 0x2e662c6857910e3)) (q (w 0x2e6e0f783a50a8d 0x271a5cec3870641 0x6a435a84ad04e2 0x1d4c0a8817302ea) (w 0x1d142d7859b044e 0x92c1b185af04b2 0x1d4c15e88f90492 0x1d121b1c2270b36)))) (q (q (q (w 0x23e4124836302b2 0x166c1138753057a 0x10b446a43639066 0x23560df81869067) (w 0xb4a2e2c42d0b89 0xaac54d49c78536 0xd8e1b18758973f 0x27825d0c0a51081)) (q (w 0x2a0a4f0c5a7019a 0x16e44c44a83882e 0x63415b88b89313 0x5cc02c8253031e) (w 0x1d4c06080c70d6a 0x89c21787be9747 0x1efe5d18b7d0aea 0x91c0c881bf1729))) (q (q (w 0x2e563a9815700c2 0xa5c0df806d0321 0x91c2d0892104d6 0x96c0f28753049a) (w 0x28a14bc7bf044e 0x6a413789030af6 0x2e5435a829702a2 0x5cc12d81e50ea6)) (q (w 0x28e3df822704b2 0x28c06080c70d69 0x89c3df825902e6 0x6a425689188147) (w 0x1d4c122815102b2 0x9be2d08758848b 0x644093804f01dd 0x92449081bf0e92))))) (q (q (q (q (w 0x91415b81a904de 0x1c143a9809f0e4a 0x96c0f280a50146 0x916113825902ea) (w 0x6a40df826f1249 0x55c0128191056e 0x96c0b982450d6a 0x89c3a9825903ca)) (q (w 0xa5e09380e8848b 0x1d5410983bd0abd 0x134c28085230a4a 0x13a40a281411442) (w 0xd8c3ab81590e9e 0x16e43a885b50eb6 0xaac4604141848a 0x5041248921028b))) (q (q (w 0x9142ba82270ea6 0x7c402781908283 0x1c9409382d901de 0x1d240518705014a) (w 0x15d412482750282 0x622051c227048a 0xaf4129414183c2 0x1ad23a7c16d06c7)) (q (w 0x94c1398173013a 0x5443a781a9056e 0x15fc051802f0486 0x28e1138753048a) (w 0x1d3c3a988f90eb1 0x28c113826f0496 0x9160bc89748147 0x100a051c0a30e89)))) (q (q (q (w 0x14742f3426f90de 0x574495451d88be 0xf4420b8af88e8b 0x1d562c688e68ea3) (w 0x1d5e29985b11269 0x1d6e28082750bd9 0x20d23dfc4ab14a9 0x18cc4e9486f83c6)) (q (w 0x187630e890c8c67 0x270a486c4190819 0xa1c5c2491987aa 0x49407749218b4a) (w 0x270e02c80f292eb 0x1c92510c5af11d5 0x14e45a04a558162 0x5dc19684e09683))) (q (q (w 0x2e8e0a98190972b 0x220a5d2c22d04a9 0x9fc11d4883885e 0x8fa5d3c7490e4a) (w 0x1d1c0a1813f017a 0x10bc4a34ba98146 0x2ea65d48724928f 0x1d1c09f8143047d)) (q (w 0x16bc2e14bab8146 0x253e052894e8b87 0x27225d6c53b1395 0x167c213845d1646) (w 0xe5e1cb84a49647 0x1d24007813d164a 0x1c945b2827f06fa 0x30c2c485d70d6a))))))) (q (q (q (q (q (q (w 0x2c8c56a85e90192 0x28c3a3875304ea 0x8ec22e84270b3e 0x1d343ac813f0286) (w 0x1c1405187471752 0x50c3178ba68d6b 0x28c3a38759027e 0x173c2b9413f8d6a)) (q (w 0x1d1c52a8baa8287 0x1292051c13f0146 0x91209fc3bd0846 0xabc55a42458b72) (w 0x165c56846b58b6a 0x1c961dd85648e0b 0x10544e447478a26 0x1c323a4c3d10b3e))) (q (q (w 0xe0c0e6470d95e6 0xe0e30c8b02839b 0x2e023a6c6150ead 0x105c56747538196) (w 0x1d662158b568eaf 0x18724e4c4231731 0x108455145a98b52 0x1ef621187bc8c3b)) (q (w 0x25a24dec4e91379 0x13a452b4a5589d2 0x2b3e2d18ad29547 0x21b21bbc3771675) (w 0x167453a486d8b5a 0x228e2d088a294eb 0x2d1a44bc5bb112d 0x16945c24ad3882e)))) (q (q (q (w 0x21f62ba887c95e7 0x284a3d8c4230f61 0x17542ee4a1389ce 0x28fe2748a3e8bbb) (w 0x1eb2507c59f141d 0x185c4f647ad8c3e 0x1b4e27886d293db 0x2802535c5b514d5)) (q (w 0x16840b14a018b66 0x2b1e2dc8ac682c7 0x29da4f9c57f13e5 0x18ac5804a778b42) (w 0x34c00480d69603 0x137c2c084e28013 0x35e1158b7281a7 0x2b1a26fc3690c95))) (q (q (w 0x1ac37e44e3857e 0x13a437a464b8ee6 0x1743e346f58de6 0x5445224ac78ee6) (w 0x28c05780a69607 0x2be0088a78814f 0x2aea53cc14d047d 0x185c4774abb8146)) (q (w 0x2cee50d85e49647 0x17aa5a3c4ad0b25 0x189432d4b5786fa 0x2dce1de84a08c4b) (w 0x17ea51ac5b51469 0x52c2b587b70a5a 0x2e060518241047a 0x17ec322852d0d01))))) (q (q (q (q (w 0x8fc2b582230442 0x2e160518505096e 0x17aa52ec7f714b9 0x126a5ccc5150526) (w 0x3525d3c3bd0846 0x23c206ac00d000e 0x20ac20080d90636 0x1b2423648f18146)) (q (w 0x140c25c46c98d1e 0x2a060668a809753 0x2a041f9833907dd 0x16cc1eb84129757) (w 0x2ec606080f6975f 0x2ece2be857516d1 0x3c00580110dd9 0xe5c24f46ed8df2))) (q (q (w 0x7440ec8556872f 0x2b2e2b48aca83b3 0x7da5dac41516c9 0x141444941f78256) (w 0x28c25e84bb06de 0x16dc194895c976f 0x173c23385fa92bb 0x2eee35683209773)) (q (w 0x28c23384691125 0x17be11085ee977b 0x179251ac6171469 0xfca5dfc9b50a36) (w 0x26025e0c5790b1a 0x28c4b849818b5a 0x276e05189da92e3 0x1231cc0a30c71)))) (q (q (q (w 0x28c31e40058146 0x192605186488c7b 0x191231fc0a30c7d 0x28c34046458146) (w 0x1a0e05186828d03 0x190a33ec0a30cf9 0x28c33c46438146 0x66e051819a8cf3)) (q (w 0x27f21e4c0a30791 0x28c44949fd8146 0x19ee051867a9127 0x372518c0a31461) (w 0x28c3db40dd8146 0x28e0518b8e8f6f 0x5a25c7c6450d01 0x27ba5e1c6450cee))) (q (q (w 0x5b40d44bc58956 0x15fc2c585d904b2 0x15431c864c978f 0x19f433981688c9b) (w 0x2f2e23486009793 0x2f3628983b70ab5 0x10325e7c64906a1 0x2f4e1ec8bd18b76)) (q (w 0x2f561de850f0ac9 0x2ad25abc37b16ad 0x9c0c44bad975a 0x162c46e4bd7831e) (w 0x2f66058873091bb 0x160c12b4bdb8172 0x1b042284bdd8b22 0x7426444518d12)))))) (q (q (q (q (q (w 0x196200ec23b047a 0x68c14a46598c7a 0x6b43db41a3833a 0x3bc12080db002e) (w 0xccc2704bdf81d2 0x242a199c5b702ee 0x242e12989d702da 0x2da24ebc2b90c25)) (q (w 0x10ac1f64b698b72 0xd025f0c30f0192 0x2f8e18783ed004a 0x1dba5f2c17509c9) (w 0x1cea5f3c80f0426 0xef42ad4be9817a 0x2f125f5c4f909f6 0x168c58e4bed8b72))) (q (q (w 0x1a7258ec4fd09f2 0x24941258593013e 0x1dba5f7c4fd09fe 0x1aa41904bf182ea) (w 0x16144924bf38d66 0x16842f34bf58aea 0x1dba5fbc4f909fe 0x2f9a5fcc0fb00b2)) (q (w 0x2e40754be789d6 0x1aee35d83ac97f7 0x155c5dc846906d6 0x13bc29289b704de) (w 0x16b43824bfd8f76 0xf061e084d68b5b 0x203a382c4fb15fd 0x2e4439497792ee)))) (q (q (q (w 0xbf43ec87e917ff 0x8f4058873a9803 0x205c27d86b49807 0x2c449b823c8d6b) (w 0x9d44b287890e76 0x13e40d284ff0bce 0xea44494c05902e 0x173c0eb85030a0a)) (q (w 0x18044db88610ba2 0x167452e89690bf6 0x13bc1b0835d06b2 0x3012603c5250f76) (w 0x1bb40f88c070c5e 0xd641b0835d0422 0x203c5f388170a4a 0x1ad440d876f0426))) (q (q (w 0x1acc021863e980b 0x11041d484d309a2 0x15bc111807100de 0x8f4089810f10c2) (w 0x1e2439d80b1024a 0x179413a89650892 0x13bc0d284ff0bce 0x1be40b87bb09f2)) (q (w 0x25a4603c16704a9 0x15d42be859d14ba 0x7c4602862f00de 0xd7410886ed055a) (w 0x205c292835906c2 0x1dbc109880f17ce 0x1292037c6b51036 0x4f421782e50bc2))))) (q (q (q (q (w 0x2dda1aec861074e 0x7c41ae85e705ba 0x149415684f909fe 0x1dbc109880f102e) (w 0x1bc38d86b51036 0x274a037c8170c5e 0x205c03788130c52 0x16e45f884dc80df)) (q (w 0x200c1aec4fb09fa 0x19245dd406f80de 0x13ec27e89ee86c3 0x25945fb45e18b72) (w 0x12fa2f3c817034a 0x1a72019c4c10066 0x16c455a4629915a 0x304063869c8d6b))) (q (q (w 0xd1c1df821c915b 0xc404e82f693df 0x13fc2cf85e4956b 0x21e42604bbb89f2) (w 0x13e40d381a50fee 0x9fc39d487989fa 0x2ed61e88bb497cf 0x11742cf83d115bd)) (q (w 0x2fde465840c97e3 0x13f427d85b917c9 0x1b4217884e97cb 0x30264e289ee980b) (w 0x2ff2605c1290e75 0x18042b384d107fe 0x203c2758525106e 0x200c0f886f9042a)))) (q (q (q (w 0x302c16b4bfd86ba 0x2ff403787a103e2 0x1cea5fec5bb0fd2 0x303638d8c0b824e) (w 0xf8a5fec9b117f9 0x16d440d4c0f8892 0x87c12a4bfd97fa 0x304e2ce88169823)) (q (w 0x30560378be70f41 0x13ec27f84770c25 0x24362c8890c982f 0x7c460a89b105a1) (w 0x184a60ac06f0f42 0x169443c461388fe 0x2ff45bd48798fee 0x12ea5fecc150f12))) (q (q (w 0x2de260ac1b30372 0x2de627d84ff0b66 0x204a60cc1470975 0x205a60dcbfd085a) (w 0x306c4458c1d8b2a 0x9525fecbfd1026 0x152c3c44c1b8afa 0xc5c43984c10172)) (q (w 0x13f427c83590fb2 0x187c2ad454b85fa 0x307e27c84fb0786 0x2bfa5fecbfd0edd) (w 0x92257fc4fb0536 0x5fa610c5750b0a 0x13020c1c0450306 0x2ff427e84f90302))))))))) (q (q (q (q (q (q (q (q (w 0x18262da86089847 0x3022612c5a31845 0x68421189bd0632 0x6940c1816700de) (w 0x1fdc1ae880317fa 0x2712604c76f184a 0x59c40189bd0632 0x6941ae8bfd0306)) (q (w 0xf9c5f48788984b 0x13540bf856d10f2 0xd1c17e83190096 0x59c1de8c2516a6) (w 0x200c0d28bfd0306 0x2fa660487d906ba 0xf8a613c1810985 0xbf4232863712e6))) (q (q (w 0x308c61389570b3a 0x1fdc2b3856d074e 0x14944b484d30aae 0x6845f4880f0436) (w 0x59c0f884f9034a 0xd7440185bd17fa 0x1bc2f88c090fb2 0x25ce6098c228c6f)) (q (w 0x304e3b78be98fee 0xd74401863709d2 0x1fa42a5871a8c6f 0x309c20c842f0622) (w 0x13a43b787f70302 0x2ff41ae880309f2 0x1c6a614c6371812 0x106421787e917fe)))) (q (q (q (w 0x1cea5ffc7d905fa 0x1bc3d081f10f96 0x1e24610825a9857 0xb5c61582750536) (w 0x4ac0c081f105b2 0x1be431b842f0e36 0x25a4292880f042a 0x30a45fe816717d2)) (q (w 0xd74401806f0f42 0x30944f746378ede 0x6940c1806f0342 0xd7440189bd0632) (w 0x10bc37ccbfd02ce 0xc442a549ef9826 0x2ff427c8181184e 0x307c10d41819812))) (q (q (w 0x6940d081810432 0x1c6c31b881b00de 0x60620c87e913de 0x1e2210cc61f17d5) (w 0xc5c5ff803113c6 0x86c1df8343102e 0x26f418c8219043a 0xd640d081810fee)) (q (w 0x6945fe818302ce 0x206c604835d1006 0xc637c806f0c6e 0x68410c89730435) (w 0x18dc40d806f034a 0x204a018c0310fee 0x204c2e18031183a 0x9d416c406f8062))))) (q (q (q (q (w 0x18c44bb881a8303 0x16fc61187f71066 0x204c0b3835d1006 0x1be0378bfd0062) (w 0x1bc018888b1025 0x1dbc0188813183a 0x1be31389d28063 0x51c1204183902e)) (q (w 0x14142818892834b 0x86e1e283e48433 0xba210ec2751805 0x2d453c4317855a) (w 0x2a8c1ff8b8a86b3 0x11a41a8435d8952 0x16fe2cf8a048a97 0x157440b862b101d))) (q (q (w 0xc427c84fb101e 0x1be605c89f68c6f 0x1562419c29d14d1 0x252a26fc50309be) (w 0x2b2c200488b8832 0xb04309494b870e 0x184e2da84fb09fe 0x25ce06c80db0c91)) (q (w 0x14942f0c5e11005 0x1dbc31b855712ef 0x200c18c8be493c7 0xf344ab89ef8802) (w 0x28163b786370b9e 0x1aee3dd84ef0d75 0x2b2e1b589b70bc1 0x4ac4f1894b0d76)))) (q (q (q (w 0x1c6c502876f0c6e 0x16e45e287f68d77 0x14ac44988030a06 0x15642ab81b90a4a) (w 0x18dc3dd84ef09f6 0xa0439d4be58ede 0x2fa4565889297d3 0x1aec16c8be51296)) (q (w 0x18dc3dd84ef140a 0x1aee14e829f0ede 0x1aec502c4eb0bc1 0x1dbc31b81831026) (w 0x2b2e30b8afe8d77 0x27ba35dc6bb1036 0x18dc30082b30a4a 0x184c40d4aff8ede))) (q (q (w 0x1aee35d8aff0c27 0x95a57fc45d1775 0x179446e82ad0aea 0xf1c05c83e50892) (w 0x179c3c48aff0fb2 0x1aec5ddc7a10c5e 0x205c38d84f909fe 0x2f965f387888d77)) (q (w 0x29545f3c36b0a19 0x5d44018525136e 0x1b544f189b102ce 0x303416c8be90d06) (w 0xa7c3b7863709de 0x16ec60b881b053a 0x278e0c188130536 0x18dc0c18a051025)))))) (q (q (q (q (q (w 0x278e4f18a058ede 0x16ec171893f0439 0x1e2410ec71b0062 0x278c3d0862f0bce) (w 0xb5a49fc8170536 0x17aa4f1c71b1816 0xf9411e844904ea 0x1f6405c82b3125e)) (q (w 0x179c57f881b0f12 0x278c3d0862f16f2 0x13e435d87e9127e 0x134a35dc8170e36) (w 0x9bc2b380db1792 0x17844f1c52512ae 0x1dbc31b84ef053a 0x2b2c40d8a050e36))) (q (q (w 0xacc4f189ee8bc3 0x281431b84ef149e 0x1784309871b0ede 0x2eec31b81f903ea) (w 0x205c38d84f909fe 0xe45c08b048bc3 0x3a407782410032 0x1eec27780b90df2)) (q (w 0x26343ec86370e36 0x19f423c825b0f12 0x2b2c40d85bb053a 0x13bc14d82cb058e) (w 0x278e31b81f503f2 0x18dc3b789770c01 0x27be30b8b7892ef 0x27bc40d89e312ed)))) (q (q (q (w 0x18bc14d821c92ef 0xdb40d7889293c7 0x173c2e8823d0a56 0x24bc30083e707ca) (w 0x28ac4f182b30bfe 0x2bfc3c487d90172 0x25dc3d0862f0bce 0x17843f489ef1036)) (q (w 0x1c6c3dd84ef0d76 0x200a159c8170c6e 0x13f427d84eb15e2 0x1cea2f0c1831026) (w 0x18bc17446bb8166 0xc409181270f42 0x6432442e98e36 0x3a407780d901b6))) (q (q (w 0x1b0c22982e91007 0x11a4233869106a2 0x205c15987bb09de 0x1c12174c36d0e36) (w 0x1aec174881b0c2e 0x2ef2174c71b102e 0x2fa413c870583ea 0x1e8409382d305ae)) (q (w 0x1a4436182ad08a6 0x1c6c3dd84ef08d2 0x25de14d82b30c6e 0x13ec27f86170c11) (w 0xdb44bb82e88c13 0x1c6c35d88731082 0x205c304881b08ce 0x155a174c2b308ca))))) (q (q (q (q (w 0x49c165845106d2 0x18dc38d87bb09de 0xda41b9855288a3 0x114416c81f9177a) (w 0x13bc2fc829f053a 0x119c23486370f76 0x302c16944518566 0x206c38d845112ef)) (q (w 0x9d415984650c12 0x117427c859f0bda 0x2bfc31787a109fe 0x114640b82e90fb2) (w 0x155c1d384230939 0x119431b81230596 0x18bc3d0845d0566 0xdc3d849e395fe))) (q (q (w 0x29405a80a90c7e 0x9d43dd84ef17be 0x117427c859f0bda 0x108c5854a0589fe) (w 0x3a404a81009597 0x160c56580a5021e 0x28143c4873b04b6 0x7e4340867d0cc6)) (q (w 0xa7c14e89e305b2 0x18dc277829b0bf2 0x182440d84670e36 0x17b413a82b308ca) (w 0x13fc22e84f90b3e 0x25dc57f862f0f42 0x18bc13a87a108a2 0x11742cf8aff0bda)))) (q (q (q (w 0x13e427f82e90fb2 0xc5a087c71b102e 0x48c60687a10c5e 0x1eda174c8170062) (w 0x1e244fb82410042 0xa7c12d82c703f2 0x1eec277829b127e 0x1aec4f7881b0c6e)) (q (w 0x11462dd871b102e 0x1684113889717dd 0xb4c13a8be50b76 0x3bc01c876f08a2) (w 0x1c6c40b86bb01d2 0x1e24156821c88a3 0x11443d0862f0bce 0x205c08787e905d2))) (q (q (w 0xba620a8944843b 0x43c3f4821d0fb2 0x3002087c2b308ca 0x2c7425f87890bc2) (w 0x13b43fb88790b3a 0x13f427c8817021e 0x18dc38d81831026 0xefc250410f8ede)) (q (w 0x8761b485588307 0x1a020fbc1f700a9 0x3da159c29f053a 0x43c2178b59115a) (w 0x20da1b4c10f0266 0x10bc07b445192f2 0x17861de856089fb 0x294420829516dd))))))) (q (q (q (q (q (q (w 0x13e40d384ff0342 0x69e217810e8343 0x52c1688705125d 0x113431487f70536) (w 0x90411085750b3a 0x9fc57b81a11082 0x294061873b0fb2 0x69c4c280f70d3a)) (q (w 0x1e8408787bb09de 0x17820d0c3690f12 0xc427c84fb0c56 0x69c5fc4369902e) (w 0x203c40b810f0342 0x4cc08741a186d2 0x2ab20d0c1a1034f 0x3dc55b869d013e))) (q (q (w 0x10740d380fb130a 0x6843f4810f0b76 0x69e1c783508343 0x43c09e8031062d) (w 0xc60d088170c5e 0x184a087c16709ad 0x159c26940318062 0xda629289570343)) (q (w 0x13be0eb81db09a5 0x2dd227cc0c901f1 0xe3c2ab44fb8842 0x18f43538b9d0642) (w 0x20ac20080d901b6 0xe242ab44ff878e 0x4ac4ef45e18722 0x100417784fe8bcf)))) (q (q (q (w 0x11fc51a44ff878e 0x7ec2f084fe8c13 0x18f41a8864f00aa 0x64225844d0c92) (w 0xf941f380d901b6 0x49c05980e901de 0x1d843b687070e4e 0x185c4fc44ff878e)) (q (w 0x192418e84048c27 0xacc5e5462992e6 0x305434a82848c6f 0xb5c16c864504be) (w 0xa1625480e31546 0x198e17f8a5107c5 0x13dc0cc867f0ae5 0x19fe21d85728333))) (q (q (w 0x1a56478831b1481 0x1aca34ec12b00a9 0x1431f81990d2a 0x1b0c2294199878e) (w 0x1b1c22946918d22 0x1014200897315b6 0xf941f3836d05da 0xef41a14695878e)) (q (w 0x1b0e1a784528d77 0x1c16229834f0641 0x25cc09386ad0d8e 0x13c07580ef01b6) (w 0x1a5238dc3190d76 0x49c35686c70e0a 0x3ac07780db12e6 0xf941f3836d05da))))) (q (q (q (q (w 0x36c0cc4705878e 0x49c22580e901b2 0xf941f3836d05da 0x6662548727078e) (w 0xd4453584690eed 0x10044b9846515b6 0xbf43ba871b080a 0xf941f3836d05da)) (q (w 0x664018876d078e 0xf1c1f383010466 0xf9c18081988e77 0x1cec3b884ff078e) (w 0x1c9a0ccc23301c2 0x6660cc84ff8166 0x1ea239dc28f0e55 0x16e4461476f8c12))) (q (q (w 0x3423c4c8090f4e 0x1e865218a45005e 0x1a54360838d0d11 0xf9c1b68adb08a6) (w 0x1dd234ac3c707ca 0xf9422487bb9146 0xab412d857f078e 0x6660cc875f09fe)) (q (w 0x58e147862f02c5 0x2aea3ecc36d1575 0x49c39347e98032 0x36c3f480ef0fef) (w 0x1d840cc882b01b2 0xf1c1f283e706da 0xe3400c86a0901f 0x3ba409c40501d6)))) (q (q (q (w 0x152c3bb48178032 0x1dd400c860912e6 0x204c393812701de 0x1d840cc880f15b6) (w 0xf941f3836d0eda 0x2b6c4094199878e 0xf941f3836d1056 0x15fc3dd480f878e)) (q (w 0x6643af82ad04b6 0x13fc1e383e50892 0x1e3c30487908333 0xa0c0cd869284b7) (w 0x1a4e08482408337 0x1e1c4b9854b04b5 0x1a36322868c8f77 0xbbc06d80d91575))) (q (q (w 0x9f40a582409037 0x180421d81a690f3 0x1dd20d3c2b30bfe 0x19140d348a38c12) (w 0xc0443c8973034f 0x36c06c836d0172 0x206e1b6881a915b 0x24a412082c9125d)) (q (w 0x1fa4077881b0042 0x1d7c4518777115a 0xf9c1b6876d0ec2 0x10043ae80b907ca) (w 0x20ac06d80d9078e 0x112c39348c38332 0xf1c3ae80b907ca 0x272c09a493f8332)))))) (q (q (q (q (q (w 0x1a042a981cf0ee2 0x9042f7814b096e 0x1db409281090dca 0x154a09ac0310172) (w 0x13c35d8771170a 0x1dd4229813501de 0x23c41a88b9d071e 0xdb417e876d127e)) (q (w 0x230c200831907ca 0x1ab406d80d90c8a 0xf9c18089730d8e 0x20ac1e3875d0172) (w 0x1dda09ac7610332 0x4d609a88c39146 0x24fe12081090e4d 0x1fa4077881b0042))) (q (q (w 0x100406c80db026a 0xf9c1b687611056 0xf1c3ae80b907ca 0xf434e41358332) (w 0x25cc20280eb01d2 0x11a4461469d8ca6 0x1d84180869d06a2 0xf941f3836d0eda)) (q (w 0x1d7c09a8adb078e 0x206e0cc875d0172 0x6449e812708a5 0xd4434489730d82) (w 0x203c451877708d2 0x1db43b0875f1036 0xf1c1f283e706da 0x1d7405c813515b6)))) (q (q (q (w 0x49434a481b8332 0x3ac074803d00aa 0xd443298973080a 0x2b6c1f2836d08d2) (w 0xf1c05c83e70602 0xabc50c87748ca7 0x1d8432987770b6a 0x11940cc875d0eda)) (q (w 0x24f2461c81b026a 0x25cc00c8021127e 0x23d249fc0b90ec2 0x2dcc2bb8587076a) (w 0x16d4304860d0942 0xd4423487770c46 0x1da409c82ad127e 0x2b6c40d88c3101e))) (q (q (w 0x1db43b0813508ca 0xf9c1b682fd0892 0xf1c3ae80b907ca 0x220a09ac0310332) (w 0x15de09981998c56 0xcfa40dc61f16e5 0x13342b948c3877a 0xd3c21d8bb90642)) (q (w 0xa3c31782ea91eb 0x69e32481a6927f 0x25161b489b31161 0x13824bbc031134d) (w 0x242417249a782fa 0x299412b49098bd2 0x95a4d9c57f0b9a 0x154a4f1c031054e))))) (q (q (q (q (w 0xd424f7c387071e 0x18042ff838f0b9e 0x14945dc86a0940b 0xe3c3484a358636) (w 0x29062ff86010b9e 0x132528c52d0c01 0x18243ff407780ee 0x29ae2da825c94cb)) (q (w 0xae2552c0311549 0x29ae53582b98062 0x1b0a556c50f0985 0x1f641f346c38696) (w 0x9942e947d987ca 0x6944ce42658876 0x2d6c315843b84ea 0x9d40d245d38a1e))) (q (q (w 0x143c21d888e933b 0x1a441b9821c8877 0xb60168a10843b 0x8762f084370439) (w 0xdce2da82af1431 0x284630b862f0f51 0x1e2a2a5c4670a95 0x1a8c3354a198c56)) (q (w 0x161c25f4ab7860a 0x13f609984fc95ff 0x2c162d885411645 0xaa258ec51b02c1) (w 0xc40d442a98062 0x236e01888da8353 0x1df2153c031054d 0xc4481477d8062)))) (q (q (q (w 0x23ee01888fa9207 0x272a45cc0311171 0xc447c49cb8062 0xaee01882ba91f3) (w 0x22ba005c0310015 0xc400748af8062 0x460188010801f 0x81253bc03114ed)) (q (w 0xc44df42058062 0x18b6018862c937f 0x2b02195c0310655 0xc45cb4ac18062) (w 0x21fe018887e96df 0x2ba5bac0311725 0xc44eb40af8062 0x5c6018817093af))) (q (q (w 0x242a5bcc0311759 0xc45e3490b8062 0x1c3404986588063 0x2e4e31a88fa9703) (w 0x1c8a5cbc00b0ec5 0xebc50b4b9d8c12 0x4d43834bad876a 0x2f1e31483509777)) (q (w 0xf8c51480ab05fe 0x28a61e38a9d07ca 0x1d0a18bc213062d 0x18ec1f24bdf8166) (w 0x2f4381463b878e 0x2fa605c878e97cb 0x1c22491c9230e39 0x2e5a5f5c91317ca)))))))) (q (q (q (q (q (q (q (w 0x1e425cbc011001e 0xb04485494d929a 0x218c2c5860c97df 0x47a5fcc5b50582) (w 0xb0443180670c22 0x2f92033c5b51386 0xab458746118172 0x2c00886b89387)) (q (w 0x24842ec851c961f 0x804397887f115e 0x1684147893f1102 0xb94152887e8a3b) (w 0x21fc4f8488185d6 0x220449fc2891396 0x24c6498870a93e3 0x251a5f2c06b0685))) (q (q (w 0x9f434049478266 0x21dc3bb4bfd84ee 0x3006036834497ff 0x2e844a34c03885e) (w 0x26f44044ba18eea 0x1b44e24c0982ce 0x2e8439049c5885e 0x73c47c463b8c76)) (q (w 0x2d8e2178b629743 0x2ffa605c4a90979 0x29412588f90e9e 0x18ec11385a11082) (w 0x1e0c05c871497ff 0x304e5f583e4981b 0x21024a6c94d07c9 0x182431d4c1597d6)))) (q (q (q (w 0x18ee1e38bff129a 0x2a6a4a6c1591669 0x10dc3644a9b8572 0x2e6e0ba8b9a97ff) (w 0x96a60bcbff0c75 0x8340d44c1d90ee 0x308e0c58c1f8406 0xf9a612c1f9029d)) (q (w 0x11b41b686cf0146 0xa0a051c4370d92 0x4b41108087035e 0x8fc12086970cca) (w 0x8400d86c701de 0xe241c986c30032 0x1a5400080a307ce 0x307431d83c70172))) (q (q (w 0x28e5ce8720810f 0x19bc321816b03b9 0x134416682c904fa 0xe4c1c886c10442) (w 0x8fc3ca8241071a 0x4348845301de 0x1a541b680190042 0x2e457183e7010e)) (q (w 0x18ec21b83c70146 0x4e43b74087983a 0x2e6c307412d909a 0xb0431189d11156) (w 0xdcc3b7416b8f4e 0x4b6096881b02d6 0x1cc0b5c1f30f95 0x40408581b50f6e))))) (q (q (q (q (w 0x8431f86550cc2 0x9fc09385ef0482 0x101406d80d9025a 0x2b8c1f386c9071a) (w 0x112423283c70146 0x307405e8bbb086e 0x21e31d8087089a 0x2db20eec62317f1)) (q (w 0x19e0338863014a 0x21a0f9c6090e81 0x1dbc3d342838266 0x77623281dd06e7) (w 0x77413f80671145 0x119404381f30506 0x56448b4067983a 0xadc0d440878b4a))) (q (q (w 0x12a45c541dd857a 0x270c09c893e8507 0x1ddc3d48a110727 0x1996033846d904e) (w 0x1ffc0b48ba1010d 0x202c338835d09ae 0x36400c8b690c7a 0x3bc1c6839101b6)) (q (w 0x49c60b83e701d2 0x89c3a1844d0166 0x19944138777078e 0x18ec03387cd0e46) (w 0xb3410e88208cdf 0x1ffc07782410ba6 0x1a5418080190042 0x18ec3e688270892)))) (q (q (q (w 0x2e41f382fd00ce 0x20c03945d3878e 0xa6c08582cf036a 0x1954330825d0202) (w 0x202c31f85b902ea 0x3bc12084d10032 0x9fc10f856f0442 0x3642e98af7024e)) (q (w 0xe341c8840501b6 0x2e41f3836d182e 0x1c8c332866f0f22 0x1ddc31d8437078e) (w 0x27c2080c0670f9a 0x1ea4508810b827a 0x11343e68bfe836b 0xb3e033863b0e86))) (q (q (w 0x21c12982bd11f1 0xac426b87ff02ce 0x2da4405838d0722 0x209c1678777044e) (w 0x19c3a1439180ce 0xfc5b4880a8ba7 0x2bdc06e821f0ade 0x10142e9827f13b2)) (q (w 0xe443c882cf071a 0xf1c08080e1036a 0x209c3e687770c76 0x824485406780ce) (w 0x23c2080c2af05c6 0x2fc5c041b58042 0x12cc1328572859f 0x8fc11e8a790c92)))))) (q (q (q (q (q (w 0x1f4026426587ce 0x3c009407d82de 0xb3a009c00b0022 0x17a21c8c4010082) (w 0x2f922e9c5a111f2 0x843ec463b877e 0xf9411f82650cab 0x52c11d426587ce)) (q (w 0x11fc096466184fa 0x18441e383e50892 0xb3a096cc1d1776 0xf1c20080410172) (w 0x199660e80671056 0x193c340816b00a9 0x1fa431e864510f2 0x88412080ef0042))) (q (q (w 0x7cc57b827f024e 0xf9c1b680a301b2 0x104571866507ca 0x4b441583c70802) (w 0x1572051c067183a 0x372096c533041a 0x3c58740dd84fe 0x4cc5bb88a282d7)) (q (w 0x9f426440a38146 0x28c23641f38042 0x132609e8b7688db 0x23c2332c301179d) (w 0x49c22580ef0032 0xf9c1f2836d0e86 0x89c5b4880b17be 0x1f343bb83c70f22)))) (q (q (q (w 0x19c41580db0146 0x14a42ab466f88da 0x8d41d68a3f0a16 0x13bc16b82d10256) (w 0x1b5443c8681147a 0x25cc3ec86450d7e 0x15bc56483e706da 0x36405c82650442)) (q (w 0x19bc3e6882b01b6 0x28c39184010636 0x142e03383c708da 0x3bc0958be50e01) (w 0x2eb428582fd0032 0xdb418c8691086a 0xc6c05c877707ce 0xf1c56487cd0802))) (q (q (w 0x28c391846d0cde 0x6d4120443580ce 0x1f3421a827f0896 0xdb4033882b01b6) (w 0x19bc05c83e71592 0x11b40518723078e 0x1c6c1c28548836b 0x34c15e830106c2)) (q (w 0x2e340ba825d0ffe 0x87c0da880b0b72 0xf9c1b682fd04ca 0xc6433780b91592) (w 0x20ac06d80d90802 0x1ddc03383c70e46 0x19e23680a30f9a 0x1dda0dac22716d1))))) (q (q (q (q (w 0x19e0518067180a 0x28e5b4858f11e5 0x2a82132c1fb0f95 0x2eec09e842f01fa) (w 0x2e1a07ec75f0eba 0x9443a0443582ea 0x290c39042518272 0x24c405282510166)) (q (w 0x11b6317851c84a3 0x89c4f1450b8e42 0x1476123887d02a2 0x1474294c14512c9) (w 0x9cc0b681a88a3b 0x27401882a713a2 0xf7c1138b030f42 0x301a337c84d051e))) (q (q (w 0x14940688a5517ea 0x1443248bf30122 0x4944b980e7080a 0x137c10e830106a2) (w 0x7c410886ff07ce 0x207c1568a1d1082 0x11b45c987c90ffa 0x11a423383c707be)) (q (w 0x21c113850b00ce 0x94428e866f0a52 0x1d3c47c40e781fa 0x9462d088b5043b) (w 0x12f417f8301178d 0x2440da879d0952 0x24943cd814701a2 0xf1c1ef8087122e)))) (q (q (q (w 0x89c033846908ce 0x168410e87930e16 0x3f407387a704a2 0x137e317839281cf) (w 0x39c285c7790f1e 0x59c1b440e781fa 0x11b440f878913a2 0x19c28e866f1726)) (q (w 0x6a2073c0e701fa 0x5b404e846d84e6 0xc445482530dae 0x245c492815103ba) (w 0xc612885a1044e 0x147647c81dd1181 0x63a294c21d0061 0x14a43d3466f983e))) (q (q (w 0x3f428580fd01ce 0x248443f819081cf 0x301407e450b82b2 0x10bc5ac40e781ce) (w 0x31c35c813301fb 0x13f65dd84fd0182 0xf1c1f083010d39 0x2ac05b86488a53)) (q (w 0x14a629488128d2b 0x147234bc8f30e6d 0x168428ec8b5124e 0x1cda360c2270e42) (w 0xf1c31486c3836a 0x1a5a314c0b30156 0xd4433184a70952 0x2cc39a80b70c52))))))) (q (q (q (q (q (q (w 0x11a423383c70d82 0x2df418c82ef00ce 0xdb42948350894f 0x11a423383e71082) (w 0xf1c033840505de 0x14a425384fc8a53 0x39c1e384050d82 0x49c40b44a789fa)) (q (w 0xd44348869d0c53 0x2a8c141469786da 0x1a2a141c7150e2e 0x17cc2b982d304c2) (w 0xac425486710bf2 0x2cc39a873706ba 0x3641ff83c701c6 0xf9c176869684c3))) (q (q (w 0x6d436082611082 0x39c1e384a716fa 0x19c234846709fa 0x2954292871c84c3) (w 0x73c0b681691846 0x94492828b11f2 0x192404880d102ae 0x1a842d082270642)) (q (w 0x1a9c357867706a2 0x21a048c2ed0d1e 0xc0438a8321843a 0x28c18e871686bb) (w 0xc6423484670122 0xd741e383df080a 0x2da41908282894f 0x1c8411384a707fe)))) (q (q (q (w 0x11a423386af0cee 0x200a141c2ed00ce 0xd443488283024e 0x11a4233884106da) (w 0xf1c05283e705da 0x13f4073826100ce 0xa0e29685fc84c3 0x21a253c1dd04a5)) (q (w 0x17ce3f9880911f2 0x1a2e48b815103b9 0x1a5e47c81e1030d 0x13f2345c8f90d15) (w 0x986130869d980a 0x12e2350c1b50e2d 0x255425488f5145a 0x1cd4356831b050a))) (q (q (w 0x2cc34a87370d1a 0x2df436081b5016e 0x100402082ef149e 0xf9c04980a507c6) (w 0x198a142c82b078e 0xa1427e43e38952 0x39c13080670d3a 0x12a40a18a28850b)) (q (w 0x2df436187350636 0x1045c080b3078e 0x100400f83e1014a 0x1a34033882b078e) (w 0x293c27e8093003e 0xf1c200804105de 0xa1403380e71056 0x2b04460401f84c2))))) (q (q (q (q (w 0x1fcc40485f30b4a 0xd743904093836a 0x1b4428481ba8287 0x13342b982250cf6) (w 0xb2c2e78bb912ae 0x2904348829f0592 0xc6c0a180ef024e 0xc04010801b0126)) (q (w 0xbbc52783c70032 0x89c4d9836d0892 0xa040fb87048037 0x193c47a845311e2) (w 0x69c32c86ad0d8e 0x293c324863d0d1a 0xf1c200804105de 0x100400d84fc8127))) (q (q (w 0xdb4049869d078e 0x984415801f1082 0x6e142806701ce 0xc6c4ab85cf0d21) (w 0x15cc2e780908287 0x56455640918952 0x24451a87150e3a 0x1c8435086c10636)) (q (w 0x6c00180d9012e 0x10417784fd07be 0x1a7441583c70802 0x21041b6826105fa) (w 0x6e1428067003e 0xf9c052894717d5 0x7e00d875d078e 0x16e45c6896f1789)))) (q (q (q (w 0x6c602875c8123 0x4ac31d86e6812f 0x6c04b8bea834f 0x1a4431487ba8377) (w 0x6ec420852906da 0x11a400f80970e12 0x1dec03380e708ce 0x69c07741bb8036)) (q (w 0xbf418c80930032 0x3643ae83c70802 0x1c24609836d07c2 0x6ec415801f012e) (w 0x6c03380e7078e 0x29409980f28037 0x7e1e3806d07ce 0x2da419d822d0cdd))) (q (q (w 0x8ea049c1750146 0x2fac1f34097836e 0x7c00d8233078e 0x1c8426f870a81cf) (w 0x18ac1d984a0834f 0x39c55783e68377 0x1e9a073c01b078e 0xb420fbc6350c56)) (q (w 0x21e41598bbd144e 0x8ee2968554844b 0x88401082250609 0x9fc57b82410ad6) (w 0x1a7c35783e10036 0x119c234836d0d12 0x24f2112c2ed00ce 0x25cc00c80210d26)))))) (q (q (q (q (q (w 0xf8400d8653101e 0x11a4233836d06a2 0x8940d382ed00ce 0x11a4233836d0d22) (w 0x301407382ed00ce 0x301400d8233182a 0x18bc4e582e4834f 0x4cc3af81e7055a)) (q (w 0xdb4112869083cf 0xbb4033846908ce 0x89455783e4844b 0x69c5dd877503ce) (w 0x6c1e3846501ce 0x79e0ba8736834f 0x300a06ec2ed01b9 0x69c1e384010632))) (q (q (w 0x1cf2112c0e705fa 0x167457f42618c5a 0x902142caab0a1e 0x1f6407780210592) (w 0xf1c45680d90fd2 0x1041b683e105da 0xbb452087030597 0xb2c497433b86da)) (q (w 0xcec0208af701ba 0xf1c200801b00ce 0x982165c1a71056 0x98639587410272) (w 0xc045c289ef06c1 0x3643ce8b8d0f36 0xbb400d80670e16 0xf1c20080410632)))) (q (q (q (w 0x6ac341433b9056 0x28140d4852d0ba2 0xa9415586010bfe 0x79c19d82530536) (w 0xbb403382610286 0xf1c200836d07c2 0x3bc09286e88287 0x1e8c35d804f00d6)) (q (w 0x100418c82fd0e16 0x7dc18b41e7878e 0x137c0fbc81f109a 0x1a6415041e783ce) (w 0x6c42e882618cf2 0x155c2fd86011456 0x2fcc1c3838f13de 0x50c22581e7128a))) (q (q (w 0x20ac20080410596 0xbb40d38067078e 0x894073836d07c2 0x2f5c0b2818881cf) (w 0x79e45f80a28287 0x1ba2112c2b71171 0x19cc35942b780d6 0x2c4430042cb82d2)) (q (w 0xcee1c3838f0aae 0x2b240d383911055 0x6c07383c707ca 0xd7616783e681cf) (w 0x6c1ae80dd0e4d 0xf1c2008041026a 0x37607381a71056 0x1dc44a2833b17e5))))) (q (q (q (q (w 0x112c3ba862f0332 0x2941f3872706da 0x3743af813d01ee 0x1d840338449085e) (w 0xf1c20080411776 0x19e0d380e71056 0x6c03382cf07c9 0xf1c2008041026a)) (q (w 0x6e0d380e71056 0x19e11e81b3029d 0x59c0ba84d31001 0x17f206ec4f509e6) (w 0x13dc30488191362 0x20543b680dd09e6 0x16bc566401b8036 0x3de4b784dc81cf))) (q (q (w 0x4d639f80b30e3d 0x6662d7859b12d5 0xd20d3c5af12d5 0xc440ad84c3039a) (w 0xcee15e8254859f 0x25ba1aec0db0c89 0x2da441a825303da 0x2592051c1750146)) (q (w 0xdb43484387973e 0x212c28e88228723 0x30821f0c01b044e 0x1a5a25cc15111aa) (w 0x12e40ee42438486 0x164454817304b2 0x89c06380c10f8e 0x1c408944b98036)))) (q (q (q (w 0x23042364071889a 0x54404e81dd12ee 0x874492891701a2 0x212c25c822707be) (w 0x6641f0801b1046 0x66615388c08227 0x25ba1c3c227070d 0x23cc2e381ed0126)) (q (w 0x9642c78253106a 0x22243c640938b5e 0x69c3c643e18036 0x44e08983e10036) (w 0x1fea1f0c3350685 0x24aa190c8230642 0x14dc26e446d82aa 0x1a609780688973))) (q (q (w 0x1a42097c47d0f85 0x11f40dd44cd85fe 0x80c29e856088fb 0xf9227ec8f90bc6) (w 0x18ac5554509826a 0x14a629289788a3b 0x2bcc4c9892b0351 0x6340c881df11f2)) (q (w 0x17ce0ac806d03bf 0x1b62314c0590db5 0x2cfa316c06100b2 0x18ee4da85e506f2) (w 0x6a20efc15903bd 0x92c123822902a2 0x1304184851e8453 0x267c2c08c21098a)))))))))) (q (q (q (q (w 0x147e0ac859b12d6 0xaea327c13b0dcd 0xecc27e42bb93aa 0x14fc2d88b2289fb) (w 0x115c22f8b968ca7 0x198e00d88228cb3 0x3da337c1f50475 0x5d4339c8f31312)) (q (w 0x24e0ba80928cf7 0x964292816712d1 0x25ac051857d1012 0x18c440f88270b5e) (w 0x1cd230dc6630c36 0x2ecc0494689817a 0x186e30d87fc8127 0x1a360c783251705))) (q (q (w 0x1a4e5e7802113ed 0x39e30d80e70cc5 0x186e2ba85810989 0x2da412986051069) (w 0x25b417b460582ea 0x12ce25983e68d2b 0xef44e288db16c5 0x5d419d80908d2f)) (q (w 0x198c07389d28677 0x1f6401083e681cf 0x197c3334021847e 0x301438f40ff81fe) (w 0x9f40a7465f8036 0xf92331c23d047e 0x133657b83e7099a 0x1e92332c2ff0cc9)))) (q (w 0x19941f3469d8c5e 0xf1c266c4cd0446 0x1a42332c1130172 0xf9c1f282ff052e) (w 0x1f141e3866501b6 0x44c32f869d0172 0x185c412846708d2 0x332c01b01ce))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(4,116560313385109),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,119860593524764),(13,66527433515093),(14,247607957346947703477347958790),(15,761192455504306244),(16,2028451434957260068077355105665030),(17,62871669684270893737582734),(20,118760477499525),(21,66800826099900788803485832),(22,98967322140813),(24,9334917295791729352768),(25,73753182891143742128226472),(31,468430992672219143),(36,113260906021007),(51,88255274419400942188396548),(52,10268868753),(55,2072825),(56,25692514735631793008050193),(59,891803995416363143),(62,891808944829300871),(64,1144045712428351662),(67,125906699329705),(69,1153043564894740640),(72,9372026980363983503529),(73,139654688727209),(75,490925348289396781),(81,139654084747433),(83,14942159953224739758086),(87,981897982156251301),(105,130857387475110),(106,116560313360519),(107,1031423831812808851),(110,92919940604008),(115,1135000021809946709),(123,628947897750357090495676924070),(126,10738671751),(127,1319604172735348763),(128,1153061705292939433),(133,1153060605781155993),(135,752161617890566214),(137,761165517469425716),(150,77380661380311127124451497),(151,1117015317765783672),(154,1116976278525354005),(159,1153054010523689120),(160,860283747437953188),(161,8412526042313049579686),(162,12953444521),(167,1315106069726666756),(177,9335079442971306139816),(180,161631296610310),(181,119860593524904),(184,1040433780048076967),(192,103908211294240),(193,1153043565162791057),(204,106114617540777),(205,32038895677780574146494492),(207,9003038032051945513128),(208,554003234286264358),(209,105565801316527),(210,90713736257556),(211,2040052),(212,12483674284),(218,15503630505),(221,9335137990867785736352),(230,138554573168781),(236,508963937866604583),(238,1564844),(239,1139536611954204808),(242,16510263471),(243,15503532164),(249,2028411816040262799992341643018246),(251,1135013220311760960),(258,132504104681649),(267,127008492937429),(268,2292182188181463838263381710028846),(269,116004651442196),(270,139100905971881),(274,12819243173),(276,9002857884217687482516),(285,4685981960860726591535),(289,626455393059973521956687487112),(290,130857387729071),(291,103366241058964),(296,139100369002644),(297,1556646),(301,12080627764),(304,3910998008641085620268),(306,4169256923773343604753),(311,572017632124526614),(321,572024230469156911),(322,9445872508951536042180),(331,292749920375586836),(332,138551150149807),(339,12953575596),(340,140200686117036),(344,495453140528439366),(345,14905541226988472623148),(347,864784046382120976),(348,17114325164),(349,9445881518900375175340),(357,262470492037476332792386478086),(359,76171182104294251924881541),(372,14899929301),(376,6308945987),(377,572019282063188035),(378,108311694327940),(379,109411205955716),(380,116008275722372),(381,124804368744580),(385,1459212463857246212),(386,1459221259950268420),(395,1153054008711389344),(399,1468220762757849094),(400,1116992224732577892),(405,981902929958592644),(409,1040455773166313607),(410,1035945575865442438),(413,76775866424604137224552617),(424,15053020595190753755202),(426,112709740839044),(428,454892702778204165),(429,113809252466820),(430,122406949266701350246432772),(431,120406322233476),(432,30830486412040401280090116),(433,1433766),(436,4685981958661636603942),(441,12885934144),(443,9445872495206566863053),(448,1035950524204638342),(449,1148557008569901229),(451,1107991623890280617),(453,468430992672694351),(456,32039965719552235154194460),(457,140754468479145),(459,1153042465383112864),(480,67103352950386161726840870),(484,262473817100029646078455365636),(494,981902380739747986),(496,69521130771166710578872454),(497,3837386693624248025165),(502,990910679573102740),(506,77380587588826833606058132),(517,122060287959238),(520,140202229817479),(537,119307280253014),(538,127006345150633),(541,633901773564567414845756317716),(552,38387564232378275183771710),(566,1139536614974136489),(574,1139543211641528480),(595,1409190),(598,15436906723),(600,4501496501875354517541),(601,3726688205987186515988),(604,9076883578784056729766),(609,129757741613220),(612,12953395353),(614,144296506903552031992552388365901090684934),(623,16980123817),(625,1153061707843117231),(631,468430992672546863),(636,972894627769155717),(637,118208842694809),(638,633901773564531378901443059881),(639,92364681191445),(644,9150269673680170295378),(645,1031430429688012936),(646,1639370194458083372),(648,1099010815599329485),(654,1139548160853319900),(655,1135044010664435881),(656,1135037413527748780),(660,4686026999605779816518),(674,1144046262788341934),(675,1080995317645164718),(676,1144046262788145326),(677,123315119551120691188826178),(699,139104395952281),(724,140204444229813),(725,136905574113496),(726,16711983319),(735,1139531666433941652),(736,140754200477909),(737,17181909236),(738,140754200477940),(740,17181909208),(741,12950091770787864870978),(745,9445872513898734067886),(750,1148555906575147156),(752,508963938873499696),(755,508942496181723153),(757,1153060608667254972),(759,382838957635182617),(761,1139536611954204825),(770,141304358822057),(772,2089213),(775,1153061708313116862),(776,83568588398613),(777,1148557009710989502),(781,135805055565988),(782,127008022667411),(786,139104932995285),(788,76773025234156882953797758),(790,1135000025098764425),(793,2040001),(795,1000293939196121152205449863212),(796,1751936540138848260),(797,5192923331761572848961158626607257),(798,1769950938648330244),(799,1787965337157812228),(800,1153027620096827559),(801,1751958533056086060),(802,1823994134176776196),(803,3318039),(804,1842008532686258180),(805,136348636741648),(806,2435051291319650533380),(807,810736453880807440),(808,3318025),(809,1148557008704356559),(810,2028451434957370807081445693210630),(811,3318029),(812,1139532215585505332),(813,17181909205),(814,139104663568468),(815,9150346226077407027224),(816,454899300049502253),(817,88255274473445787856699396),(818,5213193337478991904462395562188885),(820,3252517),(822,3350821),(823,4685981960860726730799),(825,628947897750357090494267596966),(826,3285287),(828,1769972931565568044),(829,76775866424604137023226025),(830,1783483730447679532),(831,441403896880578610),(832,1819512527466643500),(833,1842030525603495980),(836,1026875696326549525),(837,9335151484621620101289),(838,628946084324734165559075455112),(839,14499618272979467206722),(841,1182062011298844235698891324454499631205859334),(842,1107994921686679684),(843,9445818452008085225625),(846,1157564209099112512),(849,3318085),(852,3252551),(853,3318087),(855,14942340130748496445506),(856,3318109),(857,14610298737421724516418),(858,9408979019154983493822),(859,80273342496875),(860,92368775725188),(866,1026900988382969956),(870,954843394345042004),(873,32946918338680239438708780),(875,864771401797632064),(876,138548264091780),(877,1143994578694602878),(878,1080944183911415920),(879,963850593599782998),(886,981897982155816976),(890,8486529173794392449040),(892,382843355748802585),(902,548888),(903,684627416702812184),(909,2687506594748149530085765368383098745428017156),(914,1153054011597365424),(919,1153060604975915181),(925,1139514621720789020),(930,1139536614974202029),(931,1153060609002676400),(932,139102651064468),(933,1035908187637710950),(934,1148557009375518910),(935,1433769),(936,125908511531156),(937,815235655193903188),(938,125908377297060),(939,125908847091925),(940,125908376821907),(941,9335178535359059173437),(945,810728206269186100),(951,139101106847808),(958,15503704236),(970,54429382639636),(982,9408979020803244466324),(984,139102516314246),(985,138542827675701),(987,2150098844208105591415719610859524),(990,132506520821896),(991,1108016365720871127),(993,1117012568181407864),(995,1116972980930379896),(997,292763116058705949),(999,127008761233574),(1004,247613700556306142509884555268),(1019,92363339079705),(1026,1080990362527146085),(1031,262473514684107295087332081684),(1035,310765968152494085),(1044,1116958682648125493),(1045,51682885672982),(1046,1761487),(1047,9408812373322977894598),(1048,382835107532316694),(1049,69826370871355),(1050,130857387319462),(1051,572024230469492798),(1052,1153061708313116883),(1053,122609238179892),(1054,51682885394454),(1055,9445881522748330311893),(1057,1148539965267435730),(1058,14497276111),(1059,972894631594729605),(1060,14631198875),(1062,16912752704),(1063,14496768136),(1064,977380083239649332),(1065,119307280253012),(1066,14563606552),(1067,9408979022452780179644),(1068,990909030104211609),(1069,136350247354432),(1070,1148557009576755388),(1071,139104933036248),(1072,4464621033075656753200),(1073,2089138),(1074,1017919075747807296),(1075,1108012517094514854),(1076,14429962418),(1077,127008090284242),(1078,16711868626),(1079,1040429932092973222),(1080,1098997070630109389),(1081,47834460618772),(1082,633902378470266619079974944941),(1083,2089141),(1084,454899300049461268),(1085,122060287959175),(1086,135802303979668),(1087,106115355779241),(1088,1153027620096778400),(1089,1153054010523254937),(1090,105007722922016),(1091,756688860037677108),(1092,16712114228),(1093,120960709165216),(1094,16711876660),(1095,9445872508951536042172),(1096,139104663273524),(1097,262470492037476332793191841836),(1098,139104663568436),(1099,118209446748295),(1100,140754200461528),(1101,1098995419684708499),(1102,118210855846020),(1103,139104932790465),(1104,16510238783),(1105,2089128),(1106,9445872513898734166197),(1107,17114316978),(1108,12752068743),(1111,77380587606836832189685934),(1112,572019281996005438),(1113,16510787750),(1114,134153036538004),(1115,118761014739080),(1116,105015844151461),(1117,118761685926023),(1118,8855464059666629992472),(1120,12752117929),(1121,132505648283844),(1122,1108004270018969779),(1123,92369782513728),(1124,14497276102),(1125,1728678),(1126,139102919516314),(1127,9445872498505303064781),(1128,17114218662),(1129,46733808001044),(1131,1153061706836607129),(1132,127005405552775),(1134,1153060608667254963),(1135,9445872508950126370985),(1136,572008835561537558),(1137,14429864102),(1138,16711876821),(1139,125909249728676),(1140,684582881582293016),(1141,16712122581),(1142,45633759518740),(1143,9445881522749001547998),(1145,127008761233577),(1147,9298240007366002417800),(1148,139100905971886),(1149,1153054008711487648),(1150,9335151505515361181892),(1151,1139536614974398628),(1152,76473634987712128721838227),(1153,135256306262164),(1154,9224471042172615540923),(1155,73753182891143736221933650),(1156,5192923329947298464132500059840606),(1158,135254830145715),(1159,140754200461543),(1160,140204578291884),(1161,98961750958101),(1162,5192923329040936262423042153939113),(1163,134153036538020),(1164,972894629648466067),(1165,131404458352762),(1166,67623992074260),(1167,554002134774620228),(1168,1031430430090764457),(1169,1080947480969519125),(1170,1098981675319574661),(1172,382835108740366361),(1173,1139536614974136484),(1174,108307600261140),(1175,69825297104947),(1177,127006479278144),(1178,9445881522749001547966),(1179,69826371108915),(1180,1031448573777313925),(1181,140204511707358),(1182,238708374114467845),(1184,9224480056518695886995),(1185,999887088206897294),(1186,572019282063188062),(1187,11342651540),(1188,508942496047562769),(1189,4685981953163004616783),(1190,9003051565391419973801),(1191,990910679572062229),(1192,75566940623001156840734867),(1193,4058752127208035762198),(1195,572024230469492830),(1196,9076770979996205965510),(1197,77380587633871627382128813),(1198,127008291619031),(1199,1108004270018969747),(1200,118761685827731),(1201,140204511518913),(1202,106115557138606),(1203,140204712812734),(1204,495453140528439334),(1207,1144046262788087982),(1208,314470321470415540720478142508),(1209,15089828501747556081668),(1210,130618134431408136),(1211,139105066721452),(1213,1153042465383096480),(1214,1153060607324954784),(1215,626468994951359375908892221589),(1216,1139547611097399511),(1217,1153040266292756640),(1218,118757994471557),(1219,16711983320),(1220,15503605935),(1221,140200686010534),(1222,135254830145749),(1223,9445872513900143747260),(1224,1108012517093875847),(1226,1148544913941799047),(1227,124806717800596),(1228,140753663541424),(1229,140202229817542),(1230,103914922221588),(1231,2040049),(1232,140753663525040),(1233,9445881521099733713007),(1234,135255970693295),(1235,1108012517094375559),(1236,127006345150639),(1237,15503704245),(1238,1040450275138142343),(1239,140202229817554),(1240,1359935),(1242,633901773896676373164203933900),(1243,4685981960860727042096),(1244,135251876954175),(1245,140750441799840),(1246,544992186539229222),(1247,1148550411634352305),(1248,8117526753722108256404),(1250,132504440086681),(1251,105007723020320),(1252,15235457229),(1253,139101174472878),(1254,9445881518900173586611),(1255,1108016365720871110),(1259,9408965512754617893036),(1261,17282012711237326575327518455906025508),(1262,8855473082259450224692),(1263,508942496181780497),(1264,959366238378991749),(1265,135252883685548),(1266,8855464075059792781364),(1267,9372026978707803414633),(1268,1135039062794510441),(1269,9445818455310043119823),(1270,77078356133923176312381650),(1272,1153060605781156000),(1273,9261305965378909757502),(1274,1080994217999302821),(1275,382843355748802580),(1276,9445881522749001416894),(1277,1010193228233142062752431980610),(1278,3173137230899041058820),(1279,14429986997),(1280,633902378470248625024578281678),(1281,9445872510600199241915),(1283,7969930302377627287687),(1284,1148536666665402575),(1285,1139529467276443853),(1286,1117015317564457080),(1287,1139547059596730488),(1288,141304223744064),(1289,572019281996062790),(1290,981897982156210240),(1291,1144034165945630846),(1292,1157564204535644212),(1293,121501739794452),(1295,62129588469840),(1296,2040021),(1297,118761685901510),(1298,9408965508355497582782),(1299,69827176046639),(1303,1040450275608494216),(1304,33853944681723146380099628),(1305,9408979023553701462238),(1307,58830852235300),(1308,1139542110049312935),(1309,486445941273698372),(1310,468430992873758767),(1311,544994935452770340),(1314,139101174407332),(1315,1153061705292939440),(1316,96114288681857373589422126),(1317,1117025213370474616),(1318,8523702366),(1319,69825297129531),(1320,572019281391763503),(1321,16443154516),(1322,544996034964398118),(1323,468430992873545735),(1324,108312969494662),(1325,68916630846242718391238756),(1326,1026940575633997924),(1327,15503909077),(1328,14429962421),(1329,9298118379386046660742),(1330,139103522766948),(1331,1108007568621101235),(1332,69826370846779),(1333,140199679328422),(1334,1080983771162443888),(1335,1108018014988288175),(1336,981902380337037398),(1337,140750441906352),(1338,9445872508951535780027),(1339,77380587633869974691815598),(1340,454892702778163205),(1341,1108018014988132518),(1342,9076838537839242690726),(1343,3984965149814424215629),(1344,959376134184804486),(1345,118211795656837),(1346,972891882479747205),(1347,118761216065669),(1348,8412688191693260423366),(1349,73752444949314404689027219),(1350,1080995317645164735),(1351,9445881522748665798861),(1352,1144046262788169902),(1353,31435871794158843363450912),(1354,1468220762757849127),(1355,792726454291169289),(1356,7674638256168252850309),(1357,9408947460968484798633),(1358,454914145603756037),(1359,140751985565856),(1361,544992186538844167),(1362,1153061709319880876),(1363,9335178535360469500124),(1364,1139529467276329108),(1365,9445872513900143747292),(1366,1139543212245418148),(1368,9076770959651415163015),(1369,1080989266169765993),(1370,896324638145159302),(1371,1319609671501783044),(1372,950343643813716100),(1373,30225949706249592599789572),(1374,1080956277666685031),(1375,1080990365681393769),(1377,1099008066954502308),(1378,959366237707739270),(1379,1116972981131706488),(1380,414377900465627161),(1381,139102516822164),(1383,125908847075538),(1384,136905708437719),(1385,1085493418707820751),(1386,1153060608667197628),(1387,508966138433806372),(1388,1153054010657923232),(1389,52232909922324),(1390,1777731),(1391,9003002018649834406021),(1392,238708374383042582),(1393,5704802357),(1394,1153054010657964247),(1395,999920078052524177),(1396,9335137990867785351313),(1397,1108016365720846543),(1398,140203236540623),(1399,9445881521099398504670),(1400,130857387704535),(1402,292763116192899092),(1403,382841706011574301),(1404,1031443076219551892),(1405,8449559153044570308740),(1406,118758598451348),(1407,1130537662728151236),(1408,76473450448207750073204912),(1409,1139516820744937641),(1410,1148557008704356527),(1411,382851052866871321),(1412,127008962683044),(1413,1139529467276443796),(1414,292768064196575261),(1417,1153061706836607121),(1418,16712106199),(1419,9335151512112632447140),(1420,1153042465383120991),(1421,1153042465383121103),(1422,76473302878739515617616004),(1423,139102651064525),(1424,118761685901447),(1425,1148557009711120606),(1426,9335052421375085519001),(1427,292768064666312729),(1428,1761415),(1429,9445818463005818888367),(1430,1031445275444158612),(1431,1031445275242569881),(1432,9445881504605046235344),(1433,1031443076219043987),(1434,1099005318040944804),(1435,990910679237648544),(1436,633901773675279404486748709060),(1437,633901773896676370955582980116),(1438,130857387614374),(1440,1153061708514320560),(1441,1153054011597381808),(1442,1031443076219535558),(1443,75566940623003356736667826),(1444,9445818463005751771311),(1445,1040424433662099591),(1446,544994935452770371),(1447,135254628827351),(1448,1108007568822436055),(1449,132505648267400),(1450,127004935749768),(1451,1153060606586691772),(1452,118757994471559),(1453,1139543212245614780),(1454,118210252128422),(1455,1148557009375502556),(1456,972891881876037785),(1457,132504305868953),(1458,1139529467276443844),(1459,140204713017557),(1460,15503605929),(1461,14496768148),(1462,98410317651988),(1463,77380587633871626241040558),(1464,125906229428372),(1465,1153054010657964192),(1466,14631444615),(1468,77078356160951919358492861),(1469,16510263462),(1470,125906229469332),(1471,981901280825409620),(1473,1144046262788145329),(1475,127006345150630),(1476,47834460635158),(1477,10847153946333888954374),(1478,127008962560169),(1479,262463237744553761983627837444),(1480,981897982155882520),(1482,1108012517094137991),(1483,981897982156111924),(1484,9445872508950931742893),(1487,1107991623152033961),(1489,792728653515522181),(1490,135252682432678),(1491,1153054010657964245),(1492,4169432590551519699012),(1493,73752592523266994566766726),(1495,1148539965468762310),(1496,972877036053012627),(1498,139102651064516),(1499,153825244228829027910474014717492913881124),(1500,69826371084375),(1502,2576128491667288936085707345477676),(1503,633901773896676373163666931885),(1504,1022438075987951764),(1505,2435177404754204606468),(1508,3910970977696532979718),(1509,572017631654699070),(1510,1153060609002946765),(1512,122060287959250),(1513,122060287959187),(1514,1153060609002873008),(1516,954809304047886357),(1517,116551789518869),(1518,1728702),(1520,120960574496901),(1521,8117540287063663362181),(1523,1639370194458124332),(1524,1135006067848323093),(1525,98966247743509),(1526,130857387729065),(1527,17114169513),(1528,1139529467410686085),(1531,1108007568621101222),(1533,382835107062530056),(1534,14905446628856040955950),(1536,972886384317898905),(1538,1384601),(1540,9298194932881251147846),(1541,468430992873914404),(1542,8412526029114077519893),(1543,121501739794500),(1544,135252682260531),(1548,743153319124181090),(1549,135256373444774),(1551,132503634845865),(1552,135802303979684),(1553,8892168405978568753288),(1554,88255754246424288265805828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721055,get4 s2721055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x904111844d0d25 0x1f1413f8af70a12 0xf92348c0b901c2 0x1cfa349c3e70722) (w 0x197c34e83c70d22 0x209423384690226 0x1a4600d80e70c2e 0x24a234fc6450565)) (q (w 0x7ce05c823d03e6 0xb6219dc5b90675 0x49c3368241184a 0xdb41c8835104fe) (w 0x1a4400083e707ca 0x207423484670cca 0xf1c30b862b104a 0x39c34e80b90f8a))) (q (q (w 0x1996089865f0036 0x114c29586b10c6d 0x2bdc22946378722 0xf9418089730d8e) (w 0xd2c05c83c707ce 0x2e441580db099a 0x14ac49b83c70226 0x44c05c83c7099a)) (q (w 0x17fa266c82b01b6 0xc0432288790566 0x36405c83c707ce 0x20ac26685cf01b6) (w 0x7cc1f344cd8226 0x133408980b9078e 0x18bc3d2862b103a 0x19940738617104a)))) (q (q (q (w 0x197c06d80d90f8a 0x255c403466d8036 0x19b410f856b0676 0x207426687fb1056) (w 0x209431787a50c56 0x197c33280e70c2e 0x1f0a332c01b0f8a 0x25f424f8a9f08ae)) (q (w 0x25f2336c13310aa 0x11cc3e1469190aa 0x19b438f469d953e 0x14742c38b168cdb) (w 0x1a4434e46a18b3a 0x1c7c09988550cda 0x3bc02989728cdb 0x1c4348c35101d2))) (q (q (w 0x11a4093827f0172 0x1124284469d88ce 0x1a7437e81370306 0x3843e283c708ca) (w 0x77421a41838e7e 0x68c5e688df0102 0xeec28985eb11ba 0x2dcc23e84730f86)) (q (w 0x14261e38a1b0c12 0xd444b980531279 0x2e4093827f00e2 0x160c024825c80e3) (w 0x8b413684470242 0x4140d44049852a 0x15f412e844702da 0x1242f485750af6))))) (q (q (q (q (w 0x202024c1dd0bae 0x1d1c46e8203086a 0x1221a8c513179a 0x18241a887c308e6) (w 0x1261de88df03ba 0x112c024838500e1 0x4dc37e8ac90892 0x3a4266881d0a12)) (q (w 0xf1c30488250306 0x19943e280e70466 0x49c08982c50172 0x12632f801b0e7e) (w 0x163c11684b90351 0xd462dc81dd04ba 0xe1639f81271061 0x175c1d983bb015d))) (q (q (w 0x14743508915050a 0x27dc32a82408973 0xc2457f85e4899b 0x90232ac59d0a32) (w 0xf1c2664665802e 0x36c06c827f0f8a 0x2e439f812701d2 0x197c00d81130092)) (q (w 0x1e9426f80e68093 0x66a089c01b0092 0xa9c171465f8366 0x39a34ec2130a2a) (w 0x170a356c1130c4e 0x39c08986b18b2a 0xc744a940e78d5a 0x7e45e446ad81b6)))) (q (q (q (w 0xb9615382e48d77 0xaa2360c1391101 0xe8c4fc43838706 0x1d72305c5d50c16) (w 0x7a412946c3851e 0x26d42eb8a148d93 0x1c0609c82e48dd3 0xaa2382c53501a5)) (q (w 0x42c3b5477b8a2a 0x1dca3d0c7170f13 0x44e037801b0226 0x167425f8b1d0989) (w 0x1bc317866c8f77 0x1d343bd855c8fd3 0x13123bdc9bf0a66 0x1c1a401c31102be))) (q (q (w 0x2d0c05748138726 0x12fc2eb82050612 0x83c38040af8982 0xbae09e82ea8e03) (w 0xbaa40dc59d162d 0x2662380c8130e02 0x272c418c2050a6e 0x17a2380c7010512)) (q (w 0x2a7c0b585d708ae 0x2acc2ce842f12fa 0x1fa438088130272 0x69426248418226) (w 0x2206439884b85fa 0x210413a8727017a 0x1c04559859d0956 0x2e1a380c7e90226)))))) (q (q (q (q (q (w 0x42c3804841845a 0x21fc0c747019026 0x29d42c380ae9157 0x2be287859d131e) (w 0x1c0640987010f11 0x137235ac5410d69 0x81417545418a82 0x2bc3ae85a1033e)) (q (w 0xb92175c7010e0e 0x2acc09884ab0e8a 0x44c17587070eba 0x1c0436187010fd2) (w 0xb9608587088263 0x2e442ec84571149 0x237c29a85370352 0x84c1de87471332))) (q (q (w 0x4c438082e50216 0x21fc0b8818885d7 0x12ac490815908da 0x1b0c08588bc8d87) (w 0x1c043f482eb05ca 0x44e3d081130262 0x4c6188815b1669 0x1db2089c62f0225)) (q (w 0x18bc08987190216 0x1c7405787148227 0x1dc4057876885cb 0x13a431782e50216) (w 0x44c3f4801b09d6 0x1c5443f8bd4815f 0x1da2172c7070e3a 0x81408582eb97aa)))) (q (q (q (w 0x1b0c08587708d87 0x2bc14482e50512 0x1fa400d84e909d6 0x241a057c62f0226) (w 0x223c4c784490b0e 0x912085c59d0a1e 0x3dc270411383c6 0x1bc42d89f085cb)) (q (w 0x2e1a361c06f0ee6 0x89c0ba8b03054e 0x46423988488e03 0xaa435a4119823e) (w 0xa9a08fc9cb0522 0xb8e10982e31606 0x1b0a35ac56712ad 0x88c3ec46c38c5e))) (q (q (w 0xf1c50d478995c6 0x11f4289816a8f43 0x9cc08287a10bd6 0xb9c10285d9045a) (w 0x1e8605c8139055a 0x1e863d0821314e5 0x1e863d084df0ee1 0x1e2c109869d1341)) (q (w 0x23ea34ec7a10eba 0x1dc234ec69d0272 0x1a7634e86c18d82 0x36c06c80151575) (w 0xf9441587bb06da 0x2e4255887305fa 0x1d843ae87690ed6 0x205c55d4015878e))))) (q (q (q (q (w 0x11341f247a190e6 0x523ecc3c70f42 0x6c27684eb0726 0x89c3a289e2802b) (w 0x1da43b584ab0b72 0x21c38087f28fd3 0x13b427580150fd2 0x1daa00ac69d0036)) (q (w 0x286c250469d89d2 0x11941e383bd0272 0x204e00a89130e03 0x204c17184ff0e01) (w 0x22ba00ac6c1002a 0xab417381131436 0x1da43b5859d0272 0x36c06c87d88227))) (q (q (w 0xb8e43982ed01d2 0xf1c48983930225 0x5400d84ed09d6 0x44c26f87e88227) (w 0x6c00a84eb09da 0x1daa00ac0af0d86 0x13a42578ab31062 0xe4e25a82408227)) (q (w 0x5b40a146c190e6 0x6c257811310fe 0x50e10282ea8227 0x21cc102c4ab1095) (w 0x50c3b884eb0ed6 0x6c3ae87690b3a 0xbf450d82848287 0x50a175c3c710e6)))) (q (q (q (w 0x9d44e581130332 0xa3c48982890522 0x5605786c3002a 0x2be156817504a5) (w 0x52089c22f04a9 0x13ac3f940158c5e 0x112421d41438ff2 0x10bc09986968333)) (q (w 0x63c10684a68513 0x6c274879d02ea 0x2f5221dc7a300da 0x10ec3cd8a75183e) (w 0x1e94385875f0f46 0x2fb221dc01500de 0x1e740ba8b8d0d1a 0x153427684eb0f36))) (q (q (w 0x1d7c385806d0876 0x17c403787a50036 0xd443ce443b802a 0x543d2801b09d2) (w 0xc9438244a780de 0xef446f84a6864b 0x13a4253c79d1266 0x1bc3d2801b0ebe)) (q (w 0xbac3cd468d802a 0x1de421d80b90d1a 0x7b4089443b802a 0x4c42dc832d05ee) (w 0x24cc5c68bed0122 0x13ac3cd879d0b3a 0x1d7c21d87a309da 0x5403787a50036))))))) (q (q (q (q (q (q (w 0x237c1a8443b8be2 0x129c3d14697877a 0x6c3af84ed09d2 0x129e00a806f0f4a) (w 0x5438582890ebd 0x13ac051879c8d87 0x6c3af86c30f46 0x542f8806f0f4a)) (q (w 0x21cc102879c8e03 0x2e417587a309d6 0x129c3cd859d0e02 0x1bc3d2801b0ef2) (w 0x81621d8275002a 0x14cc55285150259 0x1ea43af84e90f3a 0x1bc3d2801b040a))) (q (q (w 0x143c59d412d802a 0x2e4096879b0b3a 0x17543bc83c70d86 0x4b600a82050f52) (w 0x16c40d481710a81 0x10ee18488fc85d7 0x8c42c983db142a 0x11b457682eb0463)) (q (w 0x16c425581310dae 0x1e6c3ce859d132a 0x4b43d184ed09d6 0x1d7c10287a90baa) (w 0x1bc00a87a50036 0x28e419e8c22825b 0xa2c101855d0aca 0x13042c3898f11f2)))) (q (q (q (w 0x143c3af8159155a 0x168400a868d0f36 0x150c26e4205825a 0x176450a81a902e2) (w 0x1c2a19ec57f0bae 0x17a21edc75f0be6 0x16844a682fd181e 0x56447f892b067a)) (q (w 0x2c1c39d433d8956 0x253417e83db067a 0x13ac3af879b0f3a 0x168410287a309da) (w 0x1e9400d83c7025a 0x1e8a096c06f002a 0x1e9400d84ed0c56 0x81600a812d00de))) (q (q (w 0x1b5a096c62b0259 0x16e419681ed0226 0x24cc5c68bed0122 0x13ac3ce81310be2) (w 0x1e9400d87a30ebe 0xbac11886d68227 0x17542d8899515da 0x4c423681130f52)) (q (w 0x13ac3af879d0956 0x1e6c2ce812d0f46 0x543d2801b040a 0x14540d4401580de) (w 0x161c2ec8a6f0bd6 0x6fc2ae41138bd2 0x14d4575412d8a2a 0x176453781a8840b))))) (q (q (q (q (w 0x48c4e342318b0e 0xf6e2a38934867b 0x2c6a253c47302d5 0x7743be4541875e) (w 0x17ce111823c8abb 0x26d2346c36b0da5 0x182c1ed46c386f2 0x1c06135829487b7)) (q (w 0x2ff2361c6c30bc9 0x1bc3b9470583ea 0x28422283dc8e77 0x286116890504e6) (w 0x2eba1eec41912b9 0x89c4f044458902 0x1efe2db87be8fb3 0x1d1a3f4c41517e1))) (q (q (w 0x165c2e247478c56 0x200e2d288028b8b 0x28c2409c62b17a9 0x13ac4db48178362) (w 0x20c61768aba9057 0x29f2424c5b513ad 0x16ec5fb484b8b6e 0xbbe177836090ff)) (q (w 0xb3a1b0c06f0a3d 0x18843bd42cf80ca 0x1dee2d38baa8a3f 0xe420fbc2c503ed) (w 0x13c410c439185da 0x223e4098b008433 0x13f2080c6190201 0xe244a544fd8c56)))) (q (q (q (w 0x22fe51b8bb6915b 0x243a32dc6270cb5 0x2dba46ac5950c4e 0x126a46dc9f9160a) (w 0x1a4a478c47308ae 0x4cc54f469388ce 0x42608483e891eb 0x170a1f4c68d0aad)) (q (w 0x115c31d468d8c4e 0x20a400a48fb8bae 0x1a5a47fc06f11fb 0x241e315869782ea) (w 0x1bf4564844b00e1 0x100418d8509026e 0x1f141e3818301d2 0x49c4038811058a))) (q (q (w 0x5439d862b0e7e 0x1c6037878d0e3e 0x241c03886091049 0x1e32038c06f0e76) (w 0x18020c1c06f11fa 0xf9a284c25d0536 0x1241e381830726 0x1e3400a873b1022)) (q (w 0x8bc17b418380de 0x4c4048832d1312 0x1cec0c187fb171a 0x60e304807100de) (w 0xe4e2bf858b04b9 0x1332097c473025d 0x1bc3e283c701b6 0x139c47f85f3070a)))))) (q (q (q (q (q (w 0x207440880150092 0x1cec0c1880700de 0x1bc038878d0e3e 0x201c304867a8307) (w 0x204400a804909ce 0x16743fd806f103a 0x60c2ba85790afa 0x3014037873b00e2)) (q (w 0xe6c2a440718e76 0x13403e834701a6 0x17b203ec32d02ee 0x60e22482fd15fe) (w 0x1c7c1c2c1270e7d 0x2741398a768737 0x249406889771182 0x237c0ee821d116a))) (q (q (w 0x89c2d083df0e76 0x8761de862b00e2 0x1bc10e80e10cd9 0x6d4403421d8c56) (w 0x204439d804909ce 0x87440e8071002a 0x1764050404980de 0x28647c81dd0352)) (q (w 0x1dca0dcc1b90aa9 0x1bc02480710642 0xed41d7800a8093 0x1684145819e80e3) (w 0x87627f8706833f 0x9ce3c280bd0e6d 0x1cda145c6890f05 0x8a2190c7170166)))) (q (q (q (w 0x301439d44ff91f2 0x1260378049026a 0xf9209ac69d0ed1 0x60e1e388730306) (w 0x14dc2b181e104b9 0x24722bec5b902f2 0x11242bb45f38592 0xa2e1e3828b07ca)) (q (w 0x19b605e827f0d81 0x220233dc8f114b9 0x1a2639380bd04fe 0x1a7622b8473093d) (w 0x1c9a360c3af166d 0x12d4120873b84fe 0x1c1c3b480b910e6 0x12400a801b0eba))) (q (q (w 0xa2c33687269103 0x6c00a875d1102 0x1cbc2b2428b8092 0x89c2be81a90a2a) (w 0x18ac09a828b033e 0x4d6024801b077a 0x115c22f853902d5 0x1ddc1de8b5f0ab6)) (q (w 0x67e09a862b0a1e 0x12ac56181c50065 0x48c136811c8067 0xb640d483a30536) (w 0x78c04083a505a2 0x204c2ad81f1037e 0x143c2ce8033077a 0xce13a85f10c56))))) (q (q (q (q (w 0x23e41de8b2b1025 0x18ac0cf810b0066 0x541e381350a1e 0x167434480148067) (w 0x2af43b58ab30956 0x1d7402480330036 0x9140f6877c8217 0x4d619682f6823b)) (q (w 0xf7c1fb811d0141 0x12ac08587450b3a 0xcc5598abd0ed6 0x1a5c019c0490036) (w 0x13a440540a18c56 0x13a43c2410b8ffe 0x1824085419f8f06 0x78e024801b0142))) (q (q (w 0x2e2420089730a95 0xbf41b683010e36 0xf1c05c887307ca 0x301438b424595c6) (w 0x13a440082450517 0x67c00a81e30066 0x916024801b0142 0xb245b98465125d)) (q (w 0x1e840f984cd0246 0xdb422480db01b2 0x1c5443983e5101e 0x9143fa8289181a) (w 0x67c5718033078e 0x540f1801b0142 0xb8a0f1c62b0092 0x7ce394870917d6)))) (q (q (q (w 0xbf412081471559 0xf1c0c183e704ea 0x1c0a0c1c50f0b3a 0x2f405c80a5128e) (w 0x60e0f180330306 0x4a41cf89c503e5 0x1b9c25c87290cb2 0xef4409855b042a)) (q (w 0x12bc287862b0306 0xcc00a82c503c6 0x78e2d084fe8307 0x7ce38a84e90e2d) (w 0xc8405984e90e69 0x280c0d4421583e6 0x8a122c5a111f2 0x1bd412983c303d6))) (q (q (w 0x13c07781230256 0x5b41018747031e 0x11243158b99048a 0x2840f9821507ca) (w 0xcc0c1801b078e 0xcc6028049002a 0x4400582fa8143 0x161c4c784fd001e)) (q (w 0x1a8440d845708be 0x60c31580a102b2 0x13b439a40a18066 0x50a0c1c0b31246) (w 0x18244f34143900a 0x7ae02480a10036 0x8562c385790bd1 0x18dc144c467125d)))))))) (q (q (q (q (q (q (q (w 0x9f413f82c905c7 0x36426687a10042 0x1fd43fc880f01b6 0xf9c1f2836d05da) (w 0xa242294321878e 0x25cc12e86c70536 0x11a41774289843e 0x3ac2018b89007a)) (q (w 0x904111827f0512 0xc8425a83011252 0x5d42dc84cb03d6 0xdb417680330286) (w 0x6c45e83e707ca 0x1241e380150142 0x7ac0da89e483d7 0x6c05081430066))) (q (q (w 0x60c45e41eb8092 0x12400d80a103d6 0x163c11682ea8307 0x7ae0ba82b9170e) (w 0x6340c781bd0146 0x6c036814302ea 0x60c02480a10066 0x1e2c27587848307)) (q (w 0x4740f58090837b 0x60c05084ab08da 0x9dc00e411d8066 0x11a43494195832a) (w 0x208409382c9125e 0x182401087a1099a 0x12bc40780db01b2 0xf941b68ae30306)))) (q (q (q (w 0x203400a8873078e 0x301438e41eb8142 0x4740de803303d6 0x7ae024801b0142) (w 0x49c164827d05c5 0x843d084cd1016 0x203c06d80d90c12 0xdb45718183095e)) (q (w 0x5443983c707ca 0x12400d84eb1002 0xcd406a8946802b 0x1b41a48345075e) (w 0x13ac00a8717085e 0xfdc43982fd03d6 0x4740de803307be 0x56024801b0142))) (q (q (w 0x2f439e84eb04e5 0x6c08e81bd002a 0x95200ac0a10092 0x178c122816d0282) (w 0x564261861b0bbe 0x24b40438293044e 0x540c18033078e 0x1240528b7c8093)) (q (w 0x560198183002a 0x88c11f40338eca 0x9040a687b68093 0x189c2e040a190f2) (w 0x16e400a87730eca 0x1eec0178aa881ab 0x12ac18688e70846 0x1164230816a823b))))) (q (q (q (q (w 0x1de02b80768283 0x158a0c1c11f10ad 0xbc1f641eb8a6e 0x7aa139c3151272) (w 0x4fc08989cb05ba 0x18bc22e85b9077a 0x25f4097849e83d7 0x108c3d2862f10b6)) (q (w 0x16e4089428988ba 0x17544ad883e85bb 0xcb403b42e38b3e 0x5e4608407782fa) (w 0xa444e5823d054e 0x282175c5b904ea 0x1da4559866f0e76 0x140428a851b0ee2))) (q (q (w 0x1ddc3b6876115aa 0x237445042ed8c12 0xbb413a81cb05a6 0x1d943af855d08ba) (w 0xbb62dc80db002a 0xacc169870505ad 0x1da455984bc85df 0x6400b8795023a)) (q (w 0x1ddc3b882ef0c8a 0x1574451862b0356 0x1d843b687650ebe 0x36400a80ef05da) (w 0x3a43ae80d501b6 0xbb614f828281ab 0x35606a87f70ebd 0x250456f80cf07dd)))) (q (q (q (w 0xc862cf85d707a6 0x17a445781790725 0x18bc15682eb05ce 0x1d742cf845d05cf) (w 0x1c1c06a80330272 0x116423087c281ab 0xe965c1818a85d7 0x2820f0c1e10351)) (q (w 0x282c3e143c383ea 0x19ca25ac5890bae 0x16e42f482150b16 0x1a3441444b982ea) (w 0x23cc56f8134899b 0x13fe2c78591045e 0x97414d8b270e7d 0x13fc0ba85b9099a))) (q (q (w 0x1a343ee845d0846 0x1a343c680150cba 0x1372266c0150cba 0x13343d245379522) (w 0x35400a865d0d1a 0x4a057c0d5015e 0xb74192845908c2 0x49c4dc82d28027)) (q (w 0x3bc0f88a9685bb 0x6960d2832585b2 0x133613f8b6d05b9 0x152e255815b1271) (w 0x4e0ba80130e61 0x25ba2adc45d0e61 0x137447981ed0026 0x16e42f482150726)))))) (q (q (q (q (q (w 0xe92009c55b02ea 0x8fc4798147073e 0x5d410f858f106a 0x643ca84bc842b) (w 0x13b41778645002e 0x1ce439687430e7a 0x13c10a833b0e6a 0x9d413e80130c56)) (q (w 0x3bc06c80db034a 0x5d4266801501d2 0x5400941a58b72 0xbbe2c38b6e8027) (w 0x25bc2fe813f0fc1 0xbbc26e88f30a46 0x16e412e89890536 0x8f410f856b02ea))) (q (q (w 0x13342ad801304ea 0x4e00a85b902ea 0x12f425d836f1779 0x15bc11a892f0506) (w 0x2ee44fd42ef8ad6 0x19f4296866f1796 0xbbc53c89730c7e 0x36c06c887904ee)) (q (w 0xe4c1e182d08727 0x1334398439381b6 0x1bac2768392874b 0xf0e37986fb0dee) (w 0x17b404785870a6d 0x16e40c581c9038e 0x1ac047c20b02ea 0xa6c4c483c303ba)))) (q (q (q (w 0x133412e833b0e86 0x1b8a0e3c1750b72 0x3ac02781dd011e 0x156c12e8989038e) (w 0x542dc8175099a 0x264403282f6838f 0x163c117821511e6 0x15441c9420b8b72)) (q (w 0x1d0c39e87350bfa 0x13c07587390e5a 0x15ac0a381f10316 0x9d411e824105a2) (w 0x97419d81c70536 0x82c2dc8175099a 0xbec17b88f2838f 0x4c31581c6842b))) (q (q (w 0x18240d281230256 0x8b40e281a88027 0x68c09382dd064a 0x16e425c82750e52) (w 0x696304845d02ea 0x179c3738137011d 0x9744c4829b03ba 0x1e2c30481750b72)) (q (w 0x4841908106811f 0x7bc08c84930932 0x20d4479896f057a 0x16e42c7822d045e) (w 0x41e304845d02ea 0x41c16e8275011d 0x1ca409380ef009e 0x5d42dc8907034a))))) (q (q (q (q (w 0x54009877f08ba 0x97448d812c8027 0x87c2b585b906a2 0x18ac0898275047a) (w 0x41e0ba85b9011f 0xbba07bc0f713e5 0x466120823f0442 0xada07bc58701ed)) (q (w 0x13c077872b024a 0x5d42f681c30316 0x48600a879708ba 0xa0c07580db0f6d) (w 0x8f40c5856b009e 0x3dc0908275037e 0x6ac08c8147029a 0x1e6c14d81dd09da))) (q (q (w 0x16e419d825d1312 0x1e8c3cf879302ea 0x1e5c22e81070416 0x1de43b78609002a) (w 0x4e06a80af0026 0x167c44883a50f2d 0x5d42dc80150026 0x2ff4050401381aa)) (q (w 0x3de16480a0815f 0x3641ae4107853e 0x8f453c82c901d2 0x9e414086808233) (w 0x40608f81008243 0x4e06a84df0025 0x2a9a08fc0190979 0x4b62898a0b0b12)))) (q (q (q (w 0x16c430b847f11b5 0x17403e41a58baa 0x2ad4239844680fb 0x16344e48b651722) (w 0x1ec406984dd0b0e 0x2624360807d0a92 0x16e4091842309fe 0x1c4422e859f02ea)) (q (w 0xb4a0e2c5f1002a 0x13fc12e829b11d2 0x5d42dc81c50846 0x1174384859f01aa) (w 0x23c00a80130e22 0x167c06a81750b72 0x4c388845d0e12 0xae45d2408f802a))) (q (q (w 0x185c42e82e3052a 0x16e422e808f0e46 0x1c442cf80d502ea 0x23e009870b002a) (w 0x9520e2c2210479 0x12e44f884ff05b6 0x18bc22e81eb0846 0x1c442cf81750b72)) (q (w 0x4c0478101002a 0xf54067401381aa 0x108c22e8acf07da 0x6b416c408f861a) (w 0x2e4206ac27d0482 0x4e454f869d12fa 0x108c59641018c5e 0x23cc19c83f2838f))))))) (q (q (q (q (q (q (w 0x7be2c48aca83d7 0xc4c007801105e9 0x1f43d8420b862a 0x1f62f880a50846) (w 0x1ec213cc17d1195 0x2c2c13c8281814a 0x9e600980a50846 0x9e4009801517b1)) (q (w 0x5403e877e856f 0x1f615b80130eba 0x44c55381cb06a1 0x11742dc817503de) (w 0x4c052807d0eba 0x5415b877f1122 0x1f42a68a188227 0x1d7203ec2b70226))) (q (q (w 0x2144446411389be 0xb26304874283df 0x13fa0d2c45d0349 0x23442c7859103d6) (w 0x123449d41eb82ea 0x7ac3ae42db8a7e 0x1dfc4488013014a 0xadc03e8791002a)) (q (w 0x118416d8b968027 0x543bf801308b2 0x1f415b87910baa 0x11642308b968027) (w 0x7ae13286e080fb 0x5400982790e21 0x6962cf81a48027 0x99611e821f16d1)))) (q (q (q (w 0x1c9a13cc56b05d9 0x1dc37242b78146 0x1dc37d42db83f6 0xb4416982db0252) (w 0x1ae40be825d0536 0x9fc2dc823d043e 0x32415b827f04ca 0x1de00980a50186)) (q (w 0x1dc415bc1fb0dc9 0x4ee091813b0f96 0x10bc03b8b6b0025 0x272c48440778026) (w 0x2c9431784651376 0xb4636d86d7027a 0x11742cf82e70ebd 0x4c05280a3118e))) (q (q (w 0x16e455842dd80ee 0xa416842e7884e 0x164422e859f05ce 0x109c5548b0b07aa) (w 0xa603b801305ba 0xa403bc0a30eb9 0x18ac22e88828053 0xa4168c1330147)) (q (w 0x2ec53c40298026 0x11641e983ea8177 0x111c3e142dd8b3e 0x160c2c8825485cf) (w 0xbbe0a8824885db 0xaa614882a916f1 0x3c17c80cf07e5 0x146410580110016))))) (q (q (q (q (w 0xb0c5b743138b3e 0x2c407742c38baa 0xa142eb820a862b 0xdf41f642859556) (w 0x17542cf883f136a 0x2c00880ce8643 0xce62c483ea864b 0x6a21aec47115dd)) (q (w 0x17642368c1f1692 0xc921c9c50f0b0e 0xc9654787ad08e2 0x14ec1d2c8f1142d) (w 0x108c1de89990e8e 0x11745cc82450406 0x117421185408787 0x9b428a829487e7))) (q (q (w 0xf4c2238aa70bd2 0x9b622e859f0bae 0x282a142c3930509 0x32c19044738856) (w 0xfaa190c45d084e 0x30c1bb800f05ea 0x129447d85890192 0x109c09e863b07ea)) (q (w 0xe5a1bbc45d0b3e 0x13921cbc427027a 0x5ee2a1817b0662 0x922198c6a50605) (w 0xa3c45281590b16 0x1b0c21388d687eb 0x123622e859f0baa 0x126a249c5f10edd)))) (q (q (q (w 0x12e62118499875e 0x68c38085470c1d 0x108c1da849a89bb 0x13fe1d98b1a89cb) (w 0x167c10583131671 0x68c1ed431388ba 0x167c42e82e30e02 0x11ec329451588ba)) (q (w 0x150e3308bc88a6f 0x81c01145518ae2 0xf5455c4023833a 0x10ac5f083ef01ea) (w 0x205c11b8a3e81eb 0xa82103c2d90142 0x8de458895704d2 0xfbe186842b07d5))) (q (q (w 0xce62cf83390bd1 0x155a0bdc17b001d 0x1576292882b17ce 0x8dc0b486750d35) (w 0x2954458831d03ae 0xac211bc5251426 0x2062293c5270636 0x1e4011457d949a)) (q (w 0x1e62c684c68047 0x2ee22e0c00f05f1 0x10ac57e45df8a4a 0xc3421583488bc7) (w 0xc342158b608c6f 0x194e2c6843a8c77 0x23e2336c30d0685 0x16d411382931536)))))) (q (q (q (q (q (w 0x78c062870e8ce7 0x1f6412988c102e6 0x15b41fc84d08ceb 0x170600585c08d13) (w 0x1a3602e80650db9 0x47e49e814d023d 0xd12349c1dd1151 0x1b43ac830d026a)) (q (w 0x12fa09ac54b0856 0x11ca1bac37906ea 0xe5419a800f0ca6 0x1b431d82dd068a) (w 0x152e186859f0856 0x133231dc00b05f1 0x296c0f144cd8162 0x194e3ec816d02e6))) (q (q (w 0x199c31c87b90c85 0x88411180db029e 0x3a406a824103a6 0x2c416c82d3047a) (w 0x1994077469784fe 0x9fc05886970ccb 0x22ac15288408d2f 0x4d40ac8012854b)) (q (w 0x4e43af41359612 0x11742cf812c8d3b 0x23c40b5412d8846 0x2e4227fc62b09fe) (w 0x4b427f46a191e2 0x13fe22e8423077a 0x1dc43b48a130eed 0x1bae05381208dc7)))) (q (q (q (w 0x5ac1bb830d05b9 0x18bc09e839712fa 0x145209ec42308ba 0x185c4f683210b06) (w 0x28413c823c8643 0x1c9c052888704fe 0x1b8c18e813301ea 0x543b483210eee)) (q (w 0x1dc43b687610b3e 0x4f43af842308ba 0xa6c45840f589fe 0x119430b825d0eee) (w 0xd0424e84a50096 0x2dd4393805b0276 0x1d742c1859105f2 0x2cbc567875905ba))) (q (q (w 0x4f43af80f5061a 0x117427f877117c2 0x1a7424f404b8846 0x1da43bb823708ca) (w 0x18bc22e87711146 0x150418940f58ebe 0xc3416e8339051e 0x11743af862f01ea)) (q (w 0x179c1d640f58846 0x1abc34782b30d7a 0x15542ab85050a06 0x1b0418384a68277) (w 0xefc09b833f093a 0xc645dc813b056e 0x228c3bb86e30a4a 0x1db43b087690a4e))))) (q (q (q (q (w 0x1c1c211845d0ee2 0x13fc02580f5157a 0x185c1618966827b 0x17b44ce875c84f3) (w 0x16342c4897f098e 0x4dc360428f814a 0x1464415816b056e 0x9e43bb828f0a02)) (q (w 0xc3456781c705ba 0x108c02580f5027a 0x13fc2cf877108ba 0xd24023833e8097) (w 0x12e025876a808f 0x12a07ac139027d 0x108c080413d980a 0x3d2080c13d0e16))) (q (q (w 0x285209ec45d0c56 0xef421188f10a82 0x4f4315845d025a 0x19c4111863c827b) (w 0x13bc2fb81690ae6 0xa3e26f804a84f3 0x119425c84e50dd1 0x167c24987a9046e)) (q (w 0xb0e3cd845d0f46 0x154c0ec85030595 0x22a412180308597 0x94406286d700ba) (w 0x48c3958ae10ef2 0xb2c1d3849d17c6 0xc6418e81670846 0x25a45dc846507fe)))) (q (q (q (w 0x284429282371426 0x1e6c22e85270586 0xa3c3c9879f0f46 0x12c080813d0286) (w 0xef42a086a08063 0x18ac22e812d0846 0x18ac1f983c28203 0x26d41a984dc827b)) (q (w 0x185c42e82e308fe 0x8de22e859f0baa 0x402121c62b04d9 0x30c314410185a2) (w 0x4cc5b5898501f6 0x12c2138321084e 0x9460808031058a 0xae41ed86730345))) (q (q (w 0x185c2da885d05c6 0x12c2cf82510e46 0x40422e8031058a 0x22fc0a5870884a3) (w 0xa7414f86751792 0x9b638c870d0536 0x7ec16a875b1055 0x127409181370dc2)) (q (w 0x20dc45885cd08ca 0xc7416583a704da 0x284c29389691772 0x1c6422e870d0b3e) (w 0x20aa136c5250952 0x2f2410c82c383f2 0x149c4b48bb9063a 0xa7c14e85251426))))))))) (q (q (q (q (q (q (q (q (w 0x1c74211826c8597 0x4041288c050e2a 0x7ca080c0310096 0x406080814305a2) (w 0x17ec18e856b0a85 0xa7c14e89690562 0x1004551855083e7 0x21e2128c4cf080e)) (q (w 0xc7413c8bc9016a 0x17e44b482b10d12 0x9b614f829d0952 0xb5646080c503c5) (w 0x198455180d9171d 0x293c49788e10a62 0x49c58642e38c02 0x24bc1ac82e28627))) (q (q (w 0xc8615e868a85c7 0xef45d383250749 0x3841198423025a 0xce631583f308ba) (w 0x1e442118325174d 0x11740708339027a 0x12c080862b07e6 0xf3c330869e827b)) (q (w 0x81a192c403107a 0x38c25e8a3f06de 0xacc5fe80af0296 0x3641fe86450ae6) (w 0x94426a831d064a 0x12a452681f30bea 0x41a071c29f053a 0xbc2083c11f016a)))) (q (q (q (w 0x7ce1de8add1632 0x48c178811f01c5 0x15345d3813f08ca 0x293417142078952) (w 0x15cc1fd80e884a3 0x276c2e682350472 0x28f413a82770bd2 0x8e625482d705a6)) (q (w 0x12841dd82430dd9 0x48c0958ae90376 0x119423484670472 0x1174162859f04a2) (w 0x7cc10382330c56 0x9120ddc45d0c56 0x2e9c46f883b1182 0x18ac22e812d077a))) (q (q (w 0x7c44cc41f38536 0x48c30082d70a46 0x7cc5d3813f08ca 0x12c315845d0376) (w 0x4f60188101027a 0x4b41de85410cf5 0x4fe315845d0846 0x13a409f413d827a)) (q (w 0xc745e1413d827a 0x15ca09fc9690562 0xa8c1e6826904ce 0x1431f869b0d66) (w 0x36c18e8406800b 0x47c05a80f68377 0x88c054811881ef 0x46407b813e8233))))) (q (q (q (q (w 0xac418e81690cee 0x47e25484ef12d2 0x47c2da86171345 0x47e14d880d1042) (w 0xc409fc2c5046d 0x28ea0f9c233027a 0x191428180af129e 0x2ba002c4a9000a)) (q (w 0x108c00280a90232 0x206429384a909de 0xec14080ea800b 0xdc06d831d137a) (w 0x2bc07b8004815f 0x13bc22e81f31032 0xc409e81430952 0x175408f40058202))) (q (q (w 0x4f40a180051042 0x2d9a002c0310202 0x2be3e68b4d0a02 0x167c42e867304b5) (w 0xb5436d40f788ba 0x3dc3c887d91152 0x12c057829b000a 0xc4c09f8742800b)) (q (w 0xc4080813d0466 0x49c16440af800a 0x167c42e827505a6 0x1a4c36d40f788ba) (w 0x22d448b80c502a2 0x1d0c09382d304ea 0x2bc07b87910fb2 0x404025859f000a)))) (q (q (q (w 0x41a002ca650062 0x203413680e30376 0xfe413c40af8952 0x28dc526831d029a) (w 0x14941658a1312d2 0x1f02057c4a9015e 0xc4c39e40e385e6 0x2f2207bc0e3015e)) (q (w 0x13dc330813b147a 0x25a4534831d0ad6 0x3dc2928a13106e 0x2bc128846908ce) (w 0x3143d840af81c6 0x1e2c3ec88a90dba 0xb2c06e825281ef 0x376071829b01ee))) (q (q (w 0x3140a886930db9 0xb4c13a88b5122e 0x1e2c3ec873d024e 0x28f435d40f78b3e) (w 0x29a418e84f70276 0x284c41b8bb912d2 0x37407b85250a4e 0x1a5a057c0e3015e)) (q (w 0x2bc39a80dd824e 0x50c01880050096 0x94a083c101027a 0x41c3c186530642) (w 0x4f40a18005015e 0x12c2cf80310202 0x1174142851c800b 0x141fb854a8063)))))) (q (q (q (q (q (w 0x18ac01840af8096 0x1a3c283882a8063 0x5a45e4867103f2 0xf5413980ce8203) (w 0x108c56781c70b1a 0x8cc00280af08ba 0x46631783f4820f 0x56408fc755159d)) (q (w 0x117405787090277 0x2be002804b020e 0x23e047815b023d 0x41e119845d01c2) (w 0x23a09ec13b0ef1 0x167c083813d0232 0x14057845d01c2 0x8840ca408f8096))) (q (q (w 0x12bc06e82c881c3 0x41e04780af000a 0x7436882c70ab9 0x20aa00ec0e10c86) (w 0x25e0fc827d012e 0x15bc2b38837003a 0x1494070810109a6 0x198c13180fe803b)) (q (w 0x88c054809b047a 0xfa4337409b8006 0x2d1207fc19303ea 0x7450f83a70846) (w 0xc6c1fc809b01fe 0x3744a9826f0632 0x14945dc86ad095e 0x3fc526801c8137)))) (q (q (q (w 0x14945dc831b07fe 0x46614f8100803b 0x13d435a883708d2 0x7426b84d10ace) (w 0x2ee404d80d901c2 0x38c39e85250d5a 0xc425780dd020e 0x2bc047804b000a)) (q (w 0x117409d825a803b 0x31445486dc8137 0x1e2c14d87d916fa 0xefc33640e181ee) (w 0x13c095813b0dce 0x254c07580e90632 0x293c08040f7814a 0xffc07f8369149a))) (q (q (w 0x3fe2928bb90636 0x20dc234829d0231 0x13442b384f50d6a 0x71c07b80ff09ae) (w 0x38429286ad1772 0x12bc00e809b01c6 0x12c002803108ba 0xd2200ec0af011e)) (q (w 0x56c34686dd16ea 0x2b3c08f82dd07aa 0x742758423061a 0x12c002845d0062) (w 0x7630b848c800b 0x23e002828b0095 0x26e00286091015 0x2b8414f80db0141))))) (q (q (q (q (w 0x49c18980b104fe 0x1fcc40087b50e6e 0x23c147879d0136 0x1a4c3a5409b800a) (w 0x78c48b80c502a2 0x167c3ec874f11f2 0x14025809b0f0a 0x12bc06e87368137)) (q (w 0x23c147879d0136 0x4ec3c2408f800a 0x1174025809b011e 0x74014404b800a) (w 0x76025801305a2 0xa62c685831729 0x23e2f689f5049d 0x23c3d8817b11f1))) (q (q (w 0xf4c18382d1011f 0x160c2c485910b1a 0x109c06588591552 0x7422e804b0b3e) (w 0x2860b1875e8137 0x23a057c37d0bd9 0x16442c683d3060e 0x2c2c55485830b12)) (q (w 0x23e211845d0b3e 0x28600e845d0141 0x89c12e82db1109 0x1c9c0be81270b72) (w 0x1c1c0478ac50ee2 0x26c00e804b09fe 0x12c00e81b50142 0x12c09a811c803b)))) (q (q (q (w 0xcb419f408f803a 0xb7406282f916ea 0x117421189c1159e 0x4d428d808f02be) (w 0x12ac584830d097e 0x762cf804b003a 0x12e0ff86430d09 0x1022047c39f0a8d)) (q (w 0x258c2c484770832 0x181c069409b8b76 0x22cc2e140a19096 0x13e2070c1750c0a) (w 0x164443140e380c6 0x206407bc419135e 0x119430040ff8fce 0x94c43f81018536))) (q (q (w 0x46629a89ce820f 0x17f208ec59b1131 0x16ec27984f71142 0x200418c84d8823f) (w 0x16440b381750826 0x13d43b6811f04a6 0x13dc2fe829b0b76 0x17c42be846509e6)) (q (w 0xf9208fc7e701fe 0xca43c2413591da 0x4f6318881e8277 0x280209fc635062d) (w 0x200c3e341638c2e 0x5a61de8b290d86 0x175c1de8acf0d85 0x5a414a417b88ae))))))) (q (q (q (q (q (q (w 0x15d42c085e9177e 0x2334081810516a2 0x127c09c85d706ae 0x5a622b849b077a) (w 0x1f7432e83d302f5 0x540b487ec82f7 0x5a622b849b02f6 0xef436185af0b89)) (q (w 0x5a42eb84570b2a 0x17a20b4c4570936 0x1f2c448417b8302 0xef43ed81fb02f6) (w 0x7439887970dde 0x5ee22b85d7002a 0xd7a0bec9490fd5 0xcdc5a8861b02be))) (q (q (w 0x1bc20cacb290816 0x1b0c0ca879902fa 0x48c0b4817b077a 0x40c13a849b026e) (w 0x127c09c8105052a 0x115c2f485e50396 0xef40be41038bae 0x23343cc86f1020b)) (q (w 0x175c2f482750206 0x48c09c816902f6 0x115c24d849f026e 0x1e0413f81048207) (w 0x10343cc87330de2 0x40c2ba857b0b42 0x4e409b816902f6 0x115c24f81230936)))) (q (q (q (w 0x1e5c00e87988207 0x18bc20c8102820b 0x543c0416988de 0x15d460d417b8efe) (w 0x65600e876482fb 0x5436641bb802a 0x27c43b341c7803a 0x78e09c81690c5e)) (q (w 0x1d920f9c9f10ee5 0x217c21281f993e2 0x7ce31781f30b5e 0x81e0f180150272) (w 0x78c10389f10375 0x7e20ddc62f0272 0x740f941e38c5e 0x10220f1c13903c6))) (q (q (w 0x258417a41f38646 0x1fa458f88bb0656 0x6ec1e88415176a 0x78e0f187650ece) (w 0x78a0fcc4750931 0x543b341e389be 0x78e26f81e3040f 0x7ce23a841903e5)) (q (w 0x8de26f82c50d39 0x22e20c84750115 0x18bc11b897d02d6 0x6ee20c84df0376) (w 0xcac46141e383c6 0x440058a6d05ea 0x1d9211bc419001e 0x16ec2074207840e))))) (q (q (q (q (w 0x29c400a8b7e8473 0x9162d98b228487 0xcaa128c46f0205 0x96e4af898d0886) (w 0x98e2dd81dd04ad 0x99e2d984770c25 0x3a407780390791 0xab44344269953a)) (q (w 0x82c22d83ea84db 0xec01e84d48417 0x1432076caa301da 0x472137c6830daa) (w 0x4fa08ec4310c62 0x384049413f8272 0x259411440938b72 0x121c2408b9681c3))) (q (q (w 0x1e0400e817a84f3 0xa162e5846a8503 0xf92122c4770489 0x2b6056828b8796) (w 0x25ea147c57b10d9 0x1a1c0fe429588b6 0x2a5426842a38cf2 0x4e44c142c989a6)) (q (w 0x7ec09582d88597 0xb5601d80ea85a3 0x232216dc3bf1115 0x11e420942dd883a) (w 0xb8e2dd82f905ee 0x2ae05580b70c89 0x138426d81e90a91 0xbc635482c883d3)))) (q (q (q (w 0x1b62179c5a707d5 0x10a40e3c7c7038e 0xd6c1af82e314e2 0x167c36c431386aa) (w 0xfc460080ce862f 0x8cc17c82f705ea 0xc4e18983170d72 0xc4c18bc2430db1)) (q (w 0xd541ad835f05c6 0x1b3427380e68627 0x1d2c1b082f30d8a 0x17242d5833f092a) (w 0xbe417b82f50d6e 0xd6c1af82e314e2 0xc4c3b1859b06aa 0xbcc214831685e7))) (q (q (w 0xd541ad835f05c6 0xd7c1718a71038e 0x71e35c835506b6 0x2ba081c6170205) (w 0x2be2bc858706f6 0x1b7a064c0c907e1 0x2a4a179c0c1018e 0x71a189c4a909de)) (q (w 0x4418bca6d0016 0x8a218ec3b516ea 0x1f82114c24b10de 0x462125c8251442) (w 0x4e454f4119865e 0x2be41868afa8643 0x278c11681a8864b 0x96c2308826866f)))))) (q (q (q (q (q (w 0xf442dd88bb0db6 0xbc3ab825b882e 0x256219cc7e10ea2 0x302a197c5b7065e) (w 0x51c435880b0216 0x105c17e87ff07a2 0xce612587e10672 0x209a1a0c5a71515)) (q (w 0xf4401783f10b3e 0x167c12d83ea805f 0xce41e8802f104e 0xbe3f084170fc2) (w 0x10d212dc4ab0f9d 0xce60ba88ab045a 0x209a1a0c3d50681 0x1f8401787f1003a))) (q (q (w 0xbf40cc402f8496 0x230a0ccc3e707ca 0xc3c064424b8652 0xd5e20f89808193) (w 0xd660d781ad0481 0x1c921b0c62d0ee9 0xc8c00543778a2e 0x24040b8432b8656)) (q (w 0x16dc23688670ec6 0x167425581310666 0x4c64f2875d037a 0x4c43c688951629) (w 0x6f20b8c54d02f6 0x2e5a199c54d042e 0x7b40d4437d88aa 0xc64462825c872f)))) (q (q (q (w 0xe9626984d102ce 0x2c52178c2f10cf9 0x1e3c1ef817b1112 0x120c195840e82f7) (w 0xf0e1e88b1f131a 0x5ee2de817b03dd 0xe5a0f7c007019d 0x9ac2b285630396)) (q (w 0x20ac0d68ad6872f 0x284c3c243c98a0a 0x2e5a1e5c3190652 0xcbc12583dd060e) (w 0x21c41be430787a2 0x67c2d1875715a6 0xc1e20a83d1060e 0x82e2d1820b172d))) (q (q (w 0x82a08cc5b70231 0x2794199832f08de 0x1054183878b037a 0x16ec20941bd87a2) (w 0xc1e1d786588417 0x20ba197c42117a1 0xc1c3c743339072 0xe641ca8332860f)) (q (w 0xdf629284508667 0xc8c5cb86590ca9 0x92c19f8251033e 0x4c41de84190c56) (w 0xf360bd878d0502 0x9d416c81f1111d 0xca43948127037a 0x1e341408131033e))))) (q (q (q (q (w 0x271438443cf82f6 0x4c4194875d079e 0x5ec3c6819f0502 0xf345ab8a88879f) (w 0xf3c50c83bd0832 0xca409881bd02e2 0x5ec3c68281033e 0x1de4109888e82e3)) (q (w 0x1d740de813102e2 0x1e340cf82810652 0x204c098417182f6 0x5ec3c6828102e2) (w 0x286420c825082e3 0x67e0bd878d0502 0x83460f822d04c5 0x4c40b8875d037b))) (q (q (w 0x4c60bd878d0502 0x5ec3c681bd0501 0x17920b8c8130eba 0xc1c3bc85d70c5e) (w 0x98e1d78b96837b 0x6f62ce81bd076a 0xc1e29187bf13b9 0x6f41bc816904c5)) (q (w 0x1de40bd878d0502 0x6f61c1860a82d3 0x5ec3c6840b0501 0x106431782ca84c7) (w 0x5ec3c6828102d2 0x11145cb41698ef2 0x1efc255853f0876 0x1e34140859d0652)))) (q (q (q (w 0x1644209438382f6 0x1e3420c8280879b 0x9143c843cf82f6 0x5c41408523060e) (w 0x1f2183c17b0f1a 0xa041e887571412 0x1f61e7817b0f1a 0x15b4204831909a1)) (q (w 0x193c5f543e9878a 0x112409183e513be 0x2a340fc83e90116 0x99c30b84770536) (w 0x16cc18383cf048a 0x5a403e877f0502 0xe0c3c281710f16 0x1f6098817b0f1a))) (q (q (w 0x16ec1d2813b0815 0x17ec14d856708f2 0x299c12e413b8c02 0x135c14d81670b76) (w 0xc64194878506fa 0x1e4409d84650816 0x1e2c1e7830700fa 0x5ec3c6828102e2)) (q (w 0x1064131407d8262 0x11940bd878d0502 0x1f43c182810796 0xa0209dc17b0f1a) (w 0x1e3403e87830796 0x16340f4416982f6 0x16ec131840f0912 0xa042a685f102d2)))))))) (q (q (q (q (q (q (w 0xa0420c817b0f1a 0x2f220b4c17b0f1a 0x13441e481718086 0x159c0b4878514aa) (w 0x18042fd8a4f053e 0x1f43c181310f0e 0x4ee09d817b0f1a 0x17c409d807713b9)) (q (w 0xefc58940778a9a 0x4ac37384190c2e 0x4ee0bd878d0502 0xb5c0b4c29b04cd) (w 0x1e3403b87910502 0x30640c541e982f6 0x135415881670a9e 0xc6419487850952))) (q (q (w 0x1e0c09882790826 0x1dc3c885b300fa 0x7c40bd878d0502 0x7ec373875d00d6) (w 0x2d5c3018af08263 0xca41a18413015e 0x11dc0b140af8b66 0xd4c1dc80af0317)) (q (w 0x1dc3c882810262 0x1ac0bd878d0a9a 0x7a40fd86e70eba 0x132c0c540af84ea) (w 0x15340bd878d0502 0x4c61a980770f22 0xa41a1830b05f1 0xee409887850652)))) (q (q (q (w 0x7ec373875d00d6 0xa0405783d903d2 0x2e5a014c17b0f1a 0x2bc1eb8029105a) (w 0xa60bd878d0502 0xa04014816905a5 0x1dc3c8817b0f1a 0x18e0318ab88053)) (q (w 0x102c191832902c5 0x4ec38484210916 0xa0403b87910052 0xa62a6817b0f1a) (w 0xa601481130ef1 0x126a035c5b31465 0x28641de84190cb2 0x1e2c0bd878d0502))) (q (q (w 0xa0419180778052 0xa0423c817b0f1a 0x1da057c17b0f1a 0x1e34140835308f2) (w 0x1174544407782f6 0x1f403b8b9703f2 0x28641de819f015e 0xa0420c80290f16)) (q (w 0x17fa014c17b0f1a 0x121c0354077923e 0x8bc12c406b8a72 0xa43c7407d8b76) (w 0x2be00681ee8053 0x23ba089c615151d 0x17543068b6f03da 0x4ee0f685488263))))) (q (q (q (q (w 0x58e13581bf03c1 0x164418c810f04b9 0xc0a087c40d0816 0x743d541698032) (w 0xcb44d3417b8f92 0x9ac45a419f8b72 0x27e2d2809f1356 0x27c2c982711355)) (q (w 0x169411384ab0b72 0x13040e58916813f 0x12ac0bc81a902ba 0x16e45bd809f0b4a) (w 0x576255819e813f 0x27c0ae82150d71 0xbd204fc4ab1006 0x1b720aec4c51272))) (q (q (w 0x5740af8179838e 0x54389415d8b4a 0x543f641bf8e22 0x8b445c41e18fba) (w 0x38e21580e283d3 0x3ea0f6c0b112e9 0x1f0a0f7c1330862 0x120fcc45508b6)) (q (w 0x169c44d40058996 0x98e23c82e8842b 0x23d2081c4710205 0xa34177426b885e) (w 0x9e62d183ee84e3 0xb6a140c42310e1 0x1064125428d826e 0xb5e24383328497)))) (q (q (q (w 0x9ba0fbc1e303ed 0x58c1cb426f89e2 0x8c62bf823085b7 0x3b2024c0a90091) (w 0x13a43fe40ed89d2 0x13243ba42e99012 0xf7c06842ef802a 0x15e427040d185de)) (q (w 0xa1c068822910fa 0xcb40bb88d91156 0x5e402e850b0286 0x544f440d18036) (w 0x13ac40441778036 0x9c40a281a88453 0x8ac0bb85a51242 0x142c0bb40d181a2))) (q (q (w 0x22068c0d100ca 0x2606882ef07be 0x207a068cbe90e41 0x5400d81778452) (w 0xa9a177c1e70453 0x50c5aa833902a6 0x541778065059e 0x1dd2004c0090036)) (q (w 0x260048143802a 0x35c4018b4b038d 0x543c7881f02b2 0x8a4255814300da) (w 0x1ecc05e826481af 0x2406b87a70e82 0x27a41148143002a 0x5da004c0150036)))))) (q (q (q (q (q (w 0x6c00a89e9013e 0x87c468833a813f 0x101406d80d90042 0x3445c681750632) (w 0x5dc257809f0f1e 0x6c39087c913d2 0x50c0048015078e 0x2d8c17e801e8013)) (q (w 0x176c1ae401f8012 0x5439040218c3e 0x27c00f8774813f 0x7dc3d3401f802a) (w 0x20c204fc0150a9a 0x36406d836d0032 0xa5c1f283e701de 0x1d041e380b3024e))) (q (q (w 0x2400a8775013e 0x6a068c01f095e 0x346068801505d2 0x1dd4162809f0011) (w 0x6d43c74009802a 0x5d42dc8015099a 0x34400a87a70e82 0x260a18009003e)) (q (w 0x4641ee8309046d 0x8e200fc54d0496 0x1f4a04fc2f705f2 0x35e3f180d1802a) (w 0x95206dc1ad0975 0x12ac4334119854e 0x743ea41438b6e 0x9bc2a941ad802a)))) (q (q (q (w 0x71e56d8284836b 0x1639880050e81 0x128a0cac1950ee9 0x4f42e4421f85ae) (w 0x1ff440a80e709ce 0x10b42cc87df0b2e 0x39e14787ef0eea 0x1dd407380931011)) (q (w 0xdec5444093834e 0x115456740e7867e 0x1945d1413d87a6 0x24c0048822834f) (w 0x8e60ad81908453 0x1832125c2990c81 0xd82132c5db090a 0x32c07c85e31232))) (q (q (w 0x48c16c40cb8856 0x1fbc09984fa851f 0x32e06587df0452 0x26ba14bc22711c5) (w 0x1dd214cc41d07b2 0x20cc17840cb8196 0xa461488874859f 0x2b9a152c1750549)) (q (w 0x19454242d7877e 0x2bec01388e685df 0x18d407a42f18b1a 0x28619480a081eb) (w 0xc1e0d489111209 0x8e2196cbdd065d 0x6c4151423980ca 0x1582151c5530aae))))) (q (q (q (q (w 0xcce28985eb02c6 0xcca19cc9650051 0x2bbc5388491091e 0x1d3401085330a6e) (w 0x117c53840218baa 0x11ec538433388ae 0x854531433b88e2 0x3862d3896501c2)) (q (w 0x89c13882a704a5 0x5cc07042718b4e 0x38600e827102da 0x233a138c0c514c5) (w 0x74068435d8c56 0xd86294895681a3 0x1f7a1c1c5dd0051 0x8a21cbc7ef0452))) (q (q (w 0xe963ed8229802a 0xee600e80150fb5 0xf1e2d9848116a1 0xee640e83b9103d) (w 0x5e21e5c327067d 0x105c1e143cf845e 0xfa60f1881e8787 0x2984129824b066d)) (q (w 0xb2a125c2a70b76 0xcde20c83bd0c6a 0x1d92107c20f06ed 0xf821f7c7670012) (w 0xd4c0038065054a 0xcdc1de83ef0616 0xf8622d80f4854b 0x945a942a5854a)))) (q (q (q (w 0x108c005845507da 0x18d42118321061e 0x69c11c8520861f 0x18d40f182131342) (w 0xcdc152830f07de 0x78c1cb41a787d2 0x1ccc00487308473 0xc3e17b88c2854b)) (q (w 0x108c007801105ea 0x108c31a8a9e8643 0xfce0228252866f 0x8e41908139066d) (w 0xc8422a80f48643 0x3d60d383e90472 0x3c00882f5067d 0x10644168b4f0656))) (q (q (w 0x2d3c19543218b76 0xcde2dd841912c2 0xfa407a83bd0641 0x83c12540f5834e) (w 0x202125c63503c6 0x5144cc820f17de 0xd4c31a821303ce 0x3d412583e107de)) (w 0x7ac3e9034e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,544992185599819804),(4,8120885333),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,1139537711398584407),(10,16979255381),(13,66527433515093),(14,139102516093015),(15,132506655170775),(16,633902378470253129173424152662),(17,8892267504412428337297),(20,1474612),(21,66800826099900788803485832),(22,98967322140813),(23,139649050722388),(24,1139543212245557417),(25,139102449369175),(31,468430992672219143),(35,118761216049287),(36,29139474259987),(37,33853833920188962826453008),(49,116008745582729),(51,88255274419400942188396548),(52,10268868753),(53,1148557009375387855),(55,2072825),(56,14631444613),(59,38387379737914290452594750),(60,9003074083390563582116),(62,14429765779),(64,1144045712428351662),(67,125906699329705),(69,140751918456992),(71,1080995317645107374),(72,9372026980363983503529),(73,2064633),(75,314473344153957999514575323181),(77,140202162569409),(79,972895726811005060),(80,1148544913002455206),(81,1139543211171381401),(83,14942159953224739758086),(85,14942245541958624911366),(86,50583239565331),(87,98966248267911),(93,454892702778236933),(100,9002984002601855688837),(101,16912916633),(104,1139536058171293783),(105,130857387475110),(106,292763115857379348),(107,1139536064413335652),(109,3984965149814423953453),(110,3689740663647176466457),(112,7859182269645496197207),(113,14295441541),(115,8412710711890688999622),(118,36573806527539157284364295),(122,12953002096),(123,2089175),(126,10738671751),(127,8456593494),(128,122608365330542),(129,140204712878296),(130,9335016377178527531072),(131,972895728153124974),(132,3136252770842604445716),(133,9371981942711529709673),(135,609133602681357525392963731559),(137,1148557009375371469),(140,1107991623152009382),(142,136905372377241),(143,876630),(144,14905446628856040898589),(150,139104395894989),(151,136354408792184),(152,77380661434359821083853020),(154,414377898989232148),(157,1144046262788145343),(158,15369724117),(159,16174817449),(160,1139532216055480488),(161,127008962699430),(167,1315106069726666756),(174,72543998803594135379001478),(177,12819341489),(180,1459212463857246217),(181,119860593524904),(184,3911029531088892821543),(187,1135039062928728169),(188,131951194325124),(189,66526292639811),(190,16443228326),(192,103908211294240),(193,9408979022453518598337),(197,9408979020254428192974),(202,92367097618516),(204,633901773564567340621071032340),(205,32038895677780574146494492),(207,15503999111),(208,554003234286264358),(209,105565801316527),(210,140204712976597),(212,12483674284),(214,1139537157682937943),(218,2292184663457042560691373179519020),(220,4169459613796068098093),(221,16980304065),(222,77380661434359820077097153),(223,1139528367697231896),(226,32989308690452),(227,262472003489939295253937274900),(230,138554573168781),(236,508963937866604583),(238,1564844),(239,1139536611954204808),(240,1139547059529613432),(241,2072769),(242,16510263471),(244,105015374389413),(245,376377297441518653992966791192),(246,238706724847099912),(247,16711360648),(249,135254360342735),(251,12953395312),(252,1117014217918627960),(258,1108018014988288207),(259,139102583947432),(261,122060220809414),(266,117110606307475),(267,127008492937429),(268,279807395833728110513388732462),(269,116004651442196),(270,92369177976853),(271,77380661294731738014671008),(274,12819243173),(276,712789),(280,1139548710609150124),(283,981902930092851312),(284,14363033793),(285,4685981960860726591535),(289,9335034403677772824780),(290,140204713033943),(291,103366241058964),(296,1153060607526371543),(297,1556646),(301,127008962560166),(304,3910998008641085620268),(305,1761493),(306,1153061708849963198),(307,140204712845502),(308,262473817100029646079260827668),(309,17181565081),(310,14429986994),(311,4021840609816753848364),(312,1135024216233648262),(313,8449626720235536687237),(316,1031445275242807449),(320,134154714497229),(321,572024230469156911),(322,32040039506532928642973762),(324,1139547059461750848),(325,50583239294995),(326,14765711505),(327,88515048603696),(328,77380661434358718149410989),(330,1153040266158514336),(331,14429888678),(332,140202162200723),(337,2292184664061653044444680373518352),(338,117661972242460),(339,12953575596),(340,9408979023553701093565),(344,495453140528439366),(345,14905541226988472623148),(347,756683909819277361),(348,17114325164),(349,9445881518900375175340),(353,38387859393796452441923629),(356,98531513050719486512644174),(357,1153040266292756673),(359,172881721430971722681350956225606350913580),(360,508942496047505425),(362,175654130839355399),(363,122060556402833),(365,1153054009718202557),(366,14430027929),(369,118207298977924),(370,76775866424604137023193254),(371,5071216486275903656476699322957944),(372,1135033565236371561),(373,9335169515514951745656),(374,14161526950),(375,972891882480017541),(376,69218862436280206116585609),(377,7896021699202881994838),(378,108311694327940),(379,109411205955716),(380,116008275722372),(381,124804368744580),(385,1459212463857246212),(386,1459221259950268420),(387,77078024051996352979517612),(391,8892303528809454420100),(393,3837386693622905561120),(394,238708374383042568),(395,8855419053362740609158),(398,131956026777806),(399,1468220762757849094),(402,69218973125743050730143876),(405,119861197504711),(406,122060220645529),(407,122060220809369),(408,1837514832556367876),(409,1139532216122589270),(410,1035945575865442438),(411,14430077075),(412,106115557081140),(413,1148540514888941654),(414,105014165512252),(416,972894630655205523),(424,132506654703782),(426,112709740839044),(427,139104932995287),(428,29140346839060),(429,113809252466820),(430,9335137990867517309133),(431,120406322233476),(432,4685981958661636603974),(433,1433766),(436,4685981958661636603942),(441,12885934144),(442,1099004218328096973),(443,1153054009516753069),(446,4685981958661636407358),(448,1035950524204638342),(449,1148555906574876724),(450,1116958682647896089),(451,1107991623890280617),(453,468430992672694351),(456,3911128627875028705308),(457,77380587638373577205080233),(459,16913187028),(461,1116976278525190177),(466,131955623329879),(476,136355548889175),(480,67103352950386161726840870),(481,139104731455701),(483,140202431152343),(484,4686017992406457950253),(485,972891882614456455),(486,1108007568553853107),(487,131953408917636),(493,633902378470275652120437309614),(494,15503941847),(497,3837386693624248025165),(500,16107708528),(502,990910679573102740),(505,12751806599),(517,122060287959238),(520,140202229817479),(537,119307280253014),(538,127006345150633),(569,1139527817807634585),(574,1139543211641528480),(598,15436906723),(600,4501496501875354517541),(601,3726688205987186515988),(602,76473819473161766634635384),(609,129757741613220),(614,9076545717540927807513),(625,1153061707843117231),(638,76473450416678153091457193),(644,9076599816266760175710),(645,1031430429688012936),(648,1099010815599329485),(655,1148557009375518913),(674,1144046262788341934),(675,1080995317645164718),(676,1144046262788145326),(685,139103052660764),(699,139104395952281),(724,140204444229813),(726,16711983319),(735,1139531666433941652),(736,981900731069595794),(740,17181909208),(745,9445872513898734067886),(751,572019281995980887),(752,508963938873499696),(757,1153060608667254972),(759,382838957635182617),(761,4538191810746502094868),(772,2089213),(775,1153061708313116862),(776,83568588398613),(781,135805055565988),(782,127008022667411),(786,139104932995285),(793,2040001),(795,1031441426616098952),(796,1751936540138848260),(797,8043730788922128744582),(799,1787965337157812228),(801,1751958533056086060),(802,1823994134176776196),(803,3318039),(804,1842008532686258180),(805,136348636741648),(806,2435051291319650533380),(808,3318025),(811,3318029),(813,16980582613),(815,32038895677780574146437148),(817,88255274473445787856699396),(818,2213847997219260760069),(820,3252517),(823,4685981960860726730799),(828,1769972931565568044),(830,1783483730447679532),(831,441403896880578610),(832,1819512527466643500),(833,1842030525603495980),(840,17614096576439607659654606275806920721),(842,1107994921686679684),(846,11275608128),(849,3318085),(852,3252551),(853,3318087),(855,14942340130748496445506),(856,17181942009),(860,92368775725188),(868,16040575151),(873,32946918338680239438708780),(876,138548264091780),(877,1143994578694602878),(879,963850593599782998),(885,2150098845719558013830939430526982),(892,382843355748802585),(896,864796144500637868),(903,684627416702812184),(931,139104395829424),(932,139102651064468),(936,125908511531156),(937,815235655193903188),(940,125908376821907),(957,8117526774614909689990),(964,247613700556247612757293187076),(984,139102516314246),(985,138542827675701),(987,2150098844208105591415719610859524),(990,132506520821896),(993,1117012568181407864),(995,1116972980930379896),(997,292763116058705949),(1025,125909249466501),(1044,1116958682648125493),(1045,4686017992406793510960),(1046,1761487),(1049,69826370871355),(1057,1148539965267435730),(1058,14497276111),(1059,972894631594729605),(1060,1148555359906676908),(1061,1040453574143295654),(1062,16912752704),(1063,14496768136),(1065,119307280253012),(1066,14563606552),(1070,1148557009576755388),(1072,4464621033075656753200),(1074,1017919075747807296),(1077,127008090284242),(1083,2089141),(1084,454899300049461268),(1085,122060287959175),(1092,16712114228),(1093,120960709165216),(1095,9335137987018958094512),(1097,262470492037476332793191841836),(1099,118209446748295),(1102,118210855846020),(1103,139104932790465),(1104,16510238783),(1107,17114316978),(1108,12752068743),(1110,572019280922157135),(1112,572019281996005438),(1115,118761014739080),(1117,118761685926023),(1121,132505648283844),(1125,1728678),(1129,46733808001044),(1130,16980582631),(1138,16711876821),(1141,16712122581),(1147,9298240007366002417800),(1148,139100905971886),(1153,135256306262164),(1158,135254830145715),(1163,134153036538020),(1170,1098981675319574661),(1172,382835108740366361),(1184,9224480056518695886995),(1185,999887088206897294),(1186,572019282063188062),(1192,75566940623001156840734867),(1195,572024230469492830),(1200,118761685827731),(1201,140204511518913),(1204,495453140528439334),(1207,1144046262788087982),(1208,314470321470415540720478142508),(1211,139105066721452),(1214,1153060607324954784),(1218,118757994471557),(1219,16711983320),(1221,140200686010534),(1223,9445872513900143747260),(1224,1108012517093875847),(1227,124806717800596),(1229,140202229817542),(1231,2040049),(1234,135255970693295),(1236,127006345150639),(1238,1040450275138142343),(1240,1359935),(1244,135251876954175),(1246,544992186539229222),(1253,139101174472878),(1254,9445881518900173586611),(1268,1135039062794510441),(1269,9445818455310043119823),(1278,3173137230899041058820),(1279,14429986997),(1283,7969930302377627287687),(1286,1117015317564457080),(1287,1139547059596730488),(1289,572019281996062790),(1290,981897982156210240),(1291,1144034165945630846),(1297,118761685901510),(1298,9408965508355497582782),(1299,69827176046639),(1303,1040450275608494216),(1311,544994935452770340),(1314,139101174407332),(1315,1153061705292939440),(1316,96114288681857373589422126),(1317,1117025213370474616),(1319,69825297129531),(1320,572019281391763503),(1321,16443154516),(1322,544996034964398118),(1323,468430992873545735),(1324,108312969494662),(1327,15503909077),(1328,14429962421),(1332,69826370846779),(1333,140199679328422),(1336,981902380337037398),(1340,454892702778163205),(1341,1108018014988132518),(1343,3984965149814424215629),(1344,959376134184804486),(1345,118211795656837),(1346,972891882479747205),(1347,118761216065669),(1348,8412688191693260423366),(1354,1468220762757849127),(1356,7674638256168252850309),(1361,544992186538844167),(1365,9445872513900143747292),(1369,1080989266169765993),(1371,1319609671501783044),(1375,1080990365681393769),(1379,1116972981131706488),(1383,125908847075538),(1384,136905708437719),(1387,508966138433806372),(1388,1153054010657923232),(1389,52232909922324),(1391,9003002018649834406021),(1392,238708374383042582),(1393,5704802357),(1394,1153054010657964247),(1395,999920078052524177),(1402,292763116192899092),(1403,382841706011574301),(1404,1031443076219551892),(1412,127008962683044),(1423,139102651064525),(1424,118761685901447),(1428,1761415),(1432,9445881504605046235344),(1433,1031443076219043987),(1438,130857387614374),(1440,1153061708514320560),(1443,75566940623003356736667826),(1447,135254628827351),(1448,1108007568822436055),(1449,132505648267400),(1452,118757994471559),(1453,1139543212245614780),(1454,118210252128422),(1460,15503605929),(1461,14496768148),(1464,125906229428372),(1466,14631444615),(1475,127006345150630),(1477,10847153946333888954374),(1487,1107991623152033961),(1491,1153054010657964245),(1492,4169432590551519699012),(1496,972877036053012627),(1498,139102651064516),(1500,69826371084375),(1504,1022438075987951764),(1508,3910970977696532979718),(1513,122060287959187),(1517,116551789518869),(1526,130857387729065),(1533,382835107062530056),(1540,9298194932881251147846),(1541,468430992873914404),(1551,132503634845865),(1552,135802303979684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd20a2c9ff0051 0x3863f7839701c2 0x1f92065c0cb0e41 0x37c07541a7835a) (w 0x79e2dd83c2835b 0x5a2068c0d10fc5 0x5a651f8c0b06de 0x261a107c2770bdd)) (q (w 0x106c128424b8852 0x235404943218c4e 0xa46157829086df 0x1fc21e1c2070ee9) (w 0x31412743e18452 0xb8c121424f8456 0x2c00780110487 0x26b2171c45f08ba))) (q (q (w 0x1c454343ef9322 0xed41d78a1480e3 0xebc5ba863a87eb 0x70403a43f9876a) (w 0xc5a03ac08d0112 0xa12046c011001e 0x543cc41c18b9e 0x107c3b343178f2e)) (q (w 0x1164230808c87f7 0x111c04e82f487fb 0x1f8a1ffc3eb15be 0x1bc049440188f2) (w 0x100e1ec840c80df 0x2b5a1fcc3d507f1 0xca202c5050296 0x227c3ba83fb0852)))) (q (q (q (w 0xf7c1e140338eea 0x101e492802887f7 0x103e19184211445 0x175c241887b07fd) (w 0x105c58f85bf02d6 0x5042cf876707a2 0xffe3b28775032a 0x108c56783f90939)) (q (w 0xf7c1ff43f9827a 0x2c821ffc0330ee6 0x1dcc0ca8767082e 0x1ae220dc3df0066) (w 0xffc191841b12c2 0xf443ba859f15be 0x1dcc0ca8767082e 0x21121ffc3df0066))) (q (q (w 0x1dcc0ca8767082e 0xffc0a083df0066 0x12cc49440338eea 0x50605c856f0ada) (w 0xffe3b5836f0ee5 0xaea1ddc3bb06b9 0x8ac01442bb8916 0x14b451385568457)) (q (w 0x205400e87d68837 0x6de0db882a884b 0x10b609380b101a9 0xa20a8c1510051) (w 0x93401442498492 0xa1e1438028849b 0x33a123c2470051 0x30401440cf8466))))) (q (q (q (q (w 0x31606280288183 0xa2063c0c70051 0x168401440cd819a 0x110e2d380288877) (w 0xa20abc1570051 0x5640144227844e 0x57e0af802882b3 0x5920b0c23302c1)) (q (w 0xa4c01441658466 0x111648b80288527 0xa2223c9030051 0x23e4014445190ee) (w 0x7960f2802888b3 0xa2230c9970051 0x2984014446794a6 0x11be522802888db))) (q (q (w 0xa223fc8470051 0x2a0c01444838ea6 0x121e5b88028890b 0xa2246c77b0051) (w 0x2a04014448f9762 0x124e2d480288923 0x68a24acc210051 0x25dc01441a38466)) (q (w 0xe1e1c380288933 0xa2250c50b0051 0x77c0144087810e 0x129e27e802883bf) (w 0x1c02259c8030051 0x174c01444b98466 0x47608e8028898f 0xa2009c2330025)))) (q (q (q (w 0x85401443418682 0xb6119802c842b 0x2ba0aec15d0051 0xa5c01440af8466) (w 0xbc611982f0852f 0xa2065c0cb0051 0x38401442f385e6 0x93e127802881c3)) (q (w 0xc92014c2710051 0x234c53c42338466 0x15c449442718602 0x6400b830187ce) (w 0x1f741b787d4864b 0x13260ba82e486df 0xdbe1b780150fc9 0x151a18ec3af0639))) (q (q (w 0x106451743af934a 0x1e60e68078899f 0x57c066803507e2 0x131201ac3410f8e) (w 0x1534046415f88c2 0xfa43d141cd846e 0x115c22f832a846f 0x36e0d880da87d3)) (q (w 0xfc61fb81e30209 0x11863ef82630fdd 0x78c3cb82630209 0x135e0ca810588c2) (w 0x16e421a858f0991 0xdac3698a551012 0x2ee42aa8557115a 0x5ec2f8854d09ae)))))) (q (q (q (q (q (w 0x65221ac10507e2 0xfc43d3843503ee 0x2444f44195820a 0x6543ba813f02ee) (w 0x17c408283f10f4e 0x16ec486826c8123 0xe5c3d3810588f2 0x2440f1813f87be)) (q (w 0x2d74177817e832b 0xfd431d83290b22 0x2d44205840d05f2 0x1064594882d17a6) (w 0x65418b84790b76 0x76c04883df027e 0x64c14f81d303ae 0x2192048c29b039e))) (q (q (w 0xca420c84090b1a 0x11e42db84cb07ee 0x15d42c2824c82ff 0x65623b821e8327) (w 0xa420edc2a50e7d 0x188452341f78c32 0x564261421f8426 0xa464e587ee84db)) (q (w 0xa4429d89cd173d 0xabc2da8767043e 0x87e3f587990c42 0xa463ac80630c6d) (w 0xd141bc83950b81 0x10ac18685a3097e 0x1d6403183d30b1a 0x281c04642918522)))) (q (q (q (w 0xc3409e845b16ea 0x1d640bc805b04f2 0x168c21582910192 0xcfc02d82f6811b) (w 0x32404683bd0692 0x168c3ac842b0522 0xc34461405b861a 0x32624b811a811b)) (q (w 0xe741d0839f0ac6 0x58404e8011030a 0x2be401381c9019e 0x16042c1861b097e) (w 0xef402d830d0b46 0x46e3de845b027a 0x814013801105ed 0x3ba0b0c4ab1612))) (q (q (w 0x32425181858246 0x274052804f077a 0xe841c082f71666 0x116c08d8161066a) (w 0x23604687bd027a 0x19401282f115f1 0x2343904025861a 0x16c22e87bd004a)) (q (w 0x1743de402584c6 0x9400380af0466 0x9cc067402580b6 0xfac1f6858d07aa) (w 0x16c18685a3004a 0x3c1d883ca804b 0x941a0830e811b 0xedc023409d861a))))) (q (q (q (q (w 0x163423f4047811a 0x11c04e408d8966 0x4f4012808d061a 0x743ba40258846) (w 0x23602e84a0808f 0x314126409d8ee6 0x3260ac8772815f 0x16c38f83850f49)) (q (w 0x33c04e87c68237 0x16341ea827300b6 0xc342d183eb07da 0x1e204ec11b0846) (w 0x2241088af9005a 0x17c54c80350056 0x48c18685a3000e 0x108c08d82c50512))) (q (q (w 0x1ec012813d063a 0x49437e809d03f2 0xae02d871f0e7e 0x15c0bc89431665) (w 0x4bc03d802b00ea 0x1bf404e845b03f2 0x4f418e873f024a 0x16c38f80250846)) (q (w 0x13c18a802b8246 0xb602d871f0e7e 0x7ec5638181049d 0x1dcc325806502b2) (w 0xac012881d0b46 0x57a015c02d0f4a 0x1940ac87c7018a 0xb40158033011a)))) (q (q (q (w 0x5e2015c30d0b46 0x943a88485018a 0x1a54064861a805b 0xc340068007044e) (w 0x2f041ea815c800f 0xc340038491091a 0xde447b4007804a 0x94186826d03be)) (q (w 0xac18683430ee6 0xdfc47b4007800e 0x1c3b9826d03be 0x1e0158025061a) (w 0x108c09e831d0691 0x360158025061a 0x11c3b381e70ee9 0xce18e849a8057))) (q (q (w 0x239401584290ee5 0x89a015c02b0ee6 0x10c5ae8bc9012e 0x59c0eb856b0536) (w 0x293c4ab860106c2 0x14943b684eb06d2 0x10e13b81c4806b 0xd4023c5ad0ee5)) (q (w 0x1dd43b381e30ebe 0x15e01587650452 0x2b9202dc02b0785 0x16c3ba862b08f2) (w 0x4c202bc0570ee2 0x167430b85b308ee 0x1ddc3ba802b040e 0xa7c528405780ae))))))) (q (q (q (q (q (q (w 0x1d623c876680bf 0xcfc35c8309066d 0x7c18e807107de 0x16dc25583dd0832) (w 0x1dac02d801f8652 0x51c180405780ae 0x2e425f84c105fa 0xdf414d810e80b7)) (q (w 0x7640d040718a4a 0x66203cc5250836 0x1ee05e8af70ae2 0x175c288832b0415) (w 0x143c2f685870b12 0x1dd42ce805708ca 0x102418c80708113 0x17b42bf85890832))) (q (q (w 0x2a540d040718ee2 0x19e42fe837d0d4e 0x19bc16182c70712 0x1c4280882b0aa6) (w 0xfdc232876d1066 0x1c63b8852504ea 0x19e42b386a70591 0x982046ca690bfa)) (q (w 0x68204bc08d04be 0x25c04eca2703a2 0x20ac2a981af0712 0x25e29283f70eda) (w 0x25c280862f0bd5 0x2243b880710ebe 0x7c3b5805704ea 0x1c1a038c7750b3a)))) (q (q (q (w 0x1d940a2832d0bde 0x1a7444540898056 0x43a064c3a7012f 0x23414d85bb0832) (w 0x14941fb84650eda 0x1d7c14d8088811b 0x159c13782b70bfa 0x17842688553051a)) (q (w 0x2341a5838d0712 0x25a044c52508ca 0x21841d3888b051e 0x322046c5250362) (w 0x149404685530586 0x10fc04885fc811b 0xe24415836b0da6 0x2340448079013a))) (q (q (w 0x2b92044c7610a4a 0x2243b8808d8c56 0x15c23284af00e2 0x1c63ba801f0ed6) (w 0x1c455f808d0ee9 0x11c00f805708ca 0xd241ba832a803f 0x15ec2628027068a)) (q (w 0x9e18883d70b1a 0xf64013887b05f1 0x1194421805708ca 0x106400f877700ae) (w 0x7e015876507f6 0x9e2dd83d90825 0x1d92023c07f0099 0x5aa026c02b0452))))) (q (q (q (q (w 0x1dd422f8457105a 0x7e0268767003e 0x2a2202bc3570ee9 0xc8c1a9801f0056) (w 0x2acc27383fe80e3 0x1fe3b8801f0ed2 0x1d2044c0bf04e1 0xfa42054075809a)) (q (w 0xc8418e80750936 0x1d9c20f87750c4e 0x1343b38057009a 0x5ac23c835c80af) (w 0x1064416877504a2 0x1d61de804d0ece 0x1d603a862b0ee9 0xb3a046c3290815))) (q (q (w 0xc4c5098525071a 0x1db425480350792 0x1343b3801f0ed2 0x1dcc03a807f0ee2) (w 0xca416e401f80ae 0x1343b3801f0ed6 0xb741f4828c806b 0x1d9c01a81290dca)) (q (w 0xd63938775009a 0x7c1e2886b0ed5 0x1c1c10e812707ca 0x1c9c0158765006a) (w 0xae02687670832 0x1343b3839900e1 0xc74171849a806b 0x91430b8103006a)))) (q (q (q (w 0xac3bb84770eea 0x1d402687670832 0x185c08180328057 0x1daa019c41908ee) (w 0x1b941ee8129003e 0xcc3bb83bf063a 0xac22487270eea 0xd6026876700ea)) (q (w 0x48c00f808d0ed5 0xcc3bb8419093a 0x1d401584490eea 0x11e401a804d0ece) (w 0xb2a00fc04d0ece 0x18bc20c8251063a 0x1d400f875f0eea 0x285a00fc04d0ece))) (q (q (w 0x1064128808b12fa 0x7431988248057 0x6ec3f880150fc2 0x136100801e806b) (w 0x15e5ed86110e21 0x17a2038c0f50fd9 0x1d62ea83db0346 0x6428186490661)) (q (w 0xaea00cc4bd0976 0x12644a8407f8b66 0x101c25681510e1e 0x10ec22c8087088a) (w 0x794113889716d2 0x740df408b8b76 0x25e1fb808d8e42 0x7a05fc155003d)))))) (q (q (q (q (q (w 0x5d400f4087810e 0x23604687128193 0x563f080150fe1 0x152067c51114e1) (w 0x7a02ac0df0006 0x185c2f2410f97da 0x49c399411b8baa 0x78c3cc80a30e26)) (q (w 0x1ec29e84588147 0xecc16c81f10ac2 0x78c3cc83330e66 0x1ee13a862b0a1e) (w 0x161c2eb847d019d 0x16743e8807b1556 0xc400f407b8c56 0x1674288403180f6))) (q (q (w 0x1ee3158aab0b0e 0x175c03d847d14e1 0x4d203dc62b1556 0x1bc40118459017a) (w 0xccc39983b30252 0x1f4403d844908be 0x78c3cc80310146 0x4d4253402384ea)) (q (w 0x4cc38980b30ece 0x1ccc199844904ea 0x8e011845d0fa2 0xe4c60f874714e1) (w 0x2aac2eb85d90ece 0x7a011c62b0046 0x2d6c4c783330726 0x15da011c62b0046)))) (q (q (q (w 0x18ac13540318666 0x55c00f40318062 0x28e0c8801e80f7 0x7a05ec151003d) (w 0x56400f405980b2 0x4c60c3801e819f 0x7a09ec387003d 0x97c5344145831a)) (q (w 0x556048828282a3 0x1eda0abc36b0381 0xe4169842d03a6 0x9fc07780e905b2) (w 0x2437741598162 0x3f20aec6f10dfa 0x2417940fd8246 0x304241841d0f8e))) (q (q (w 0x3cc07d81ef018e 0xbcc00487c281e7 0xd6c04f835f023a 0x3c4241835502f2) (w 0x57204fc0c70182 0x10740ed812900d2 0x27c5b584270862 0x1a609180fd01e6)) (q (w 0x7a04fc173003d 0x7415240c19152 0x49c3a0846d0e66 0x3c605e8444818f) (w 0xaf43a0843b08b2 0x31e09380c703ba 0x234065808b0e0d 0xe6a045c069018e))))) (q (q (q (q (w 0x1a6034808b00de 0x1f0a045c61f1661 0xd6c0bc801d0c4a 0x23636c835506be) (w 0x1b7c36c82f51769 0xd541af8243011a 0x5ea046c6d906b6 0x8a421240c78452)) (q (w 0x3f61de831c81e7 0xdba08ec4770675 0x16141e64129834e 0x16114800482bb) (w 0x223a0afc4230529 0x185c010416184c6 0x2760ea809c8043 0xc920b5c4eb1289))) (q (q (w 0x12a407640b7816e 0x5ce104801e81db 0x7a0bac20d003d 0x84400f415382a6) (w 0x606109801e82f7 0x7a0c3c203003d 0x18400f406d80da 0x17602e801e80c3)) (q (w 0x7a0b6c16d003d 0x56c00f416f82de 0x196032801e82b7 0x7a0c4c189003d) (w 0x324270401f831e 0xbdc26d418d8b72 0x1b6c17d81790a66 0x63e064825282f3)))) (q (q (q (w 0x12a0bcc5b102f1 0x5e436d404b944e 0x3ac00b823e82f3 0x7745ae4017816a) (w 0x5d40d4822d0323 0x1e220ccc01f030e 0xdb418241a18ae2 0x16e412c41a387ce)) (q (w 0x6ee1de84ce8363 0x148c5ae81010415 0x2cf429988270b1e 0x16e419484e10b1a) (w 0x28409d8101872e 0x234013825d0746 0xca4270858f01a6 0x4ea013c3970b76))) (q (q (w 0xe5c5ae820b0912 0xae40a981448143 0x34c050825500ca 0xca4270858d0b1e) (w 0x2861cb81010b76 0x5145c38153054d 0x9e050802681a7 0x286551803b17f5)) (q (w 0x2c413f866502b1 0x1f2440a8101824e 0x2ac14586448277 0x54e219840a8157) (w 0xd1a0acc52f0561 0x3244c541bf80da 0x4c00e81288383 0x104075412987ee)))))))) (q (q (q (q (q (q (q (w 0x59c1e0403d807a 0x14944a2810708ca 0x6a411680d28083 0x5140b9804d02ca) (w 0x7a069c0c9003e 0x41e129825903d2 0x96a0b2c0cf090d 0x41c0a241738192)) (q (w 0x9540b18188820f 0x7160c08a4682c7 0x74e24083d7065d 0x1140d480bd0145) (w 0x94174404582de 0x117c22b81cc804b 0x73623a89ea82df 0x266a0eac1e30f2d))) (q (q (w 0x75e01983e90832 0x2d4c18581d308c5 0x10640df806d113a 0x6220ecc299077a) (w 0x2c0464045808a 0x4c2005c011001e 0x112409a400f87e6 0x115407e401184ea)) (q (w 0x4c621184a3093e 0x4c423d84710015 0x162c1d7413182be 0x26c4b1860f0652) (w 0x57e2d98477055e 0x16602c80610119 0x1860e181c90145 0x3c20c4c8a105a5)))) (q (q (q (w 0x19fa078c43b0526 0x1ecc16941c38872 0x3ec45381230536 0x107423b832f0b22) (w 0x1d0202cc29900b2 0x65209dc7210276 0x185c0c58267067a 0x7260f18720832b)) (q (w 0x108420783c70015 0x1660eb805883b7 0x6fc1bd81d30655 0xef430f8b5315ca) (w 0x1b420c847700b2 0x6fc1f481d880b3 0x6fe1de861f15ca 0x7cc22486110435))) (q (q (w 0x62e2d9818b0066 0x3f444541d38276 0x1ae035816e83b3 0x11dc30f8ae50276) (w 0x1e9a02cc05903a6 0x106423b81bf03ae 0x62c3d3413b80b2 0x2b9403587a68317)) (q (w 0x16409d818b0c3e 0x6543ef405988ee 0x4ee02c87970832 0x9fc3ef855b0065) (w 0xce02c87970276 0xef4045806b0fbd 0xce02c84190066 0xcc02cc609072d))))) (q (q (q (q (w 0xbfc5d4403388a2 0x26c191815e80d7 0xcc11c80330c46 0x26e0ea87de8117) (w 0x2a09dc229043d 0xad403f826506ee 0x6042d986211682 0xb1409d80330116)) (q (w 0x1fe045854d0066 0x16d40e282a90fbd 0xcc045862100fe 0x1064194899a8067) (w 0xc1a019c03300b2 0x5f4176858f03ee 0xabc06481c109c6 0x1940bc40598c32))) (q (q (w 0x1b24424407f80ba 0x572045c19d057e 0x22c4538a25011e 0x22e2d982570b16) (w 0x23e032815b0145 0x4ee2fd85f30c01 0x2b420adc1510335 0x37a0aec5bb0b2a)) (q (w 0x8b412b415f807e 0x24a0bcc1dd0352 0x734005415d82ba 0x5f631583bb04a2) (w 0x11240ae84791046 0xb4437e41818832 0x16ec5a781d9026e 0x112439f871f04fe)))) (q (q (q (w 0x10640ae8181103a 0x2d3c09981d8826f 0x4dc224841d0b76 0x1e940f18822826f) (w 0x4de0ae81370303 0x208a0c5c1350fb9 0x9fc09b818b141e 0x1c7c39f80b10f4a)) (q (w 0x2d3c0054137820a 0x2d4a005c419105a 0x23403280a314b2 0x1d1c19581608147) (w 0x58620c862b04a2 0x130a073c3e901cd 0xc240bc8061017e 0x139c08387fb02da))) (q (q (w 0x103c5a787c30082 0x4dc03685bb0842 0x122c160808a8083 0x201c40e8041104a) (w 0x22dc50681528083 0x4dc21083f700da 0x157a020c0410652 0x5e4040851702ea)) (q (w 0x103c036819902da 0x2d3c52587c30b76 0x1084020840f0b76 0x2a143e34061826e) (w 0x10440ed8403076e 0x1b42d984210916 0x18603081370082 0x21ac5258063145d)))))) (q (q (q (q (q (w 0x18742db8421169e 0x57409b804100c2 0x18618d8a128083 0x1344d4808f079d) (w 0x12ac0cf82e50556 0xb5a031c5b90192 0x22c4232845d0846 0x1abc15982d10dfa)) (q (w 0x1fec20288110f8a 0x10441281e1001a 0x343fd80611052 0x1043f6882503c2) (w 0xefc0978ae6801b 0x117421182d10dfa 0x3441483650e3e 0x4c40381e10e3e))) (q (q (w 0x207441180410fda 0x4c40385df0302 0x1fb4412881d1046 0x1fc069400d8082) (w 0x188c09c813080c3 0x208c304800c80ff 0x11743158ba6801b 0x3241a8408183c2)) (q (w 0x204096812e8117 0x34020808183c2 0x14c322400d9046 0xacc2988600811f) (w 0x14c31f86450cfa 0x11e1938046817f 0xb9a05fc051017d 0x12d408b811508e6)))) (q (q (q (w 0x11c17582531196 0x30c3e38823013e 0x214c07180fb01f2 0x1043f682290fba) (w 0x213a006c00d00da 0x11e217804180da 0x1aba006c06f0019 0x174046406d8b9e)) (q (w 0x6bc0dc405d80ca 0x2c408486f880cb 0x38e0d388088187 0x3e63a0801d0e65) (w 0x1e6207dc17f0f39 0xe340e3410783c6 0xd640db82408213 0x9842fe4115801a))) (q (q (w 0x56c11e856b0442 0x13440b884d2822f 0x8f42b78221025b 0x41c3f7412f82b6) (w 0x1960328114820f 0x29405c87490fc1 0x1962928064822b 0x4de08387490135)) (q (w 0x15ac2b781550259 0x3dc3f241398a4a 0x87c3f841539016 0x209c07b87ee82b7) (w 0x1ea407b879882e3 0x105422e817c82ff 0x15e13180568317 0x4560b880f70229))))) (q (q (q (q (w 0x29220cac1e30ff9 0x7f41d488930b9e 0x1a1c13785530aaa 0x18020ccc6790d32) (w 0x20220cdc2a108d6 0x654087819d83c6 0xd2c1a6819a821f 0x1a6408785230332)) (q (w 0x66e34186790d9e 0x8f423080a5026d 0x43c29181510bde 0x65209bc19b0442) (w 0x43c2a2896f02e6 0x17c42a68137039e 0x88413d823c821f 0x15bc00c81ac826f))) (q (q (w 0x453c814d0112 0x25431f40198006 0x4940288ae1021a 0xd9c2ac81fd03da) (w 0x1dc058836d06e2 0x1b3c449821908d6 0x19f433c86870d06 0x3ba03bc0b1026e)) (q (w 0x12c411f40898072 0x15bc11a84bc829b 0x1cc2ac8111029a 0x1562039c3ad03fa) (w 0x20c0428223029a 0x494028810d0c7e 0x1104181807303da 0x17fc56d843d086e)))) (q (q (q (w 0x6403b834d0b9e 0x1a0c35f86a50cfa 0x1a1c34086470cae 0x98405881370cf2) (w 0x3a200cc0b1026e 0x78c3a040738112 0x1de087852b0032 0x18fc22780950219)) (q (w 0x1440418ae107ce 0x154c0f68125096e 0xe2405d823f03fa 0x18042b585690bc2) (w 0x9841a7834b0bfa 0x19e433e86c70d0e 0x45c00c81370d06 0x146131809a8033))) (q (q (w 0x41c03b80190172 0xf9c0284077821e 0x41c1c48553096e 0x140c53f855280a3) (w 0x8fc02882848107 0x85c39b4051821e 0x14405c80b10136 0x173c30084650106)) (q (w 0x41c2b585670ad2 0x1dc29681550122 0x1ffa028c00d021e 0x16406487f10286) (w 0x18203bc17102a6 0x16406487f100fa 0x5c40a98077095e 0x41c07b803480c3))))))) (q (q (q (q (q (q (w 0x144030403582e2 0xd1c1ec805c80a3 0xf7407e84790812 0x18619485b70832) (w 0x146028879d0f32 0x3a4077807300a9 0x32459e873280ab 0x148c041c73700ef)) (q (w 0xea403640858202 0x155c3318503029a 0x14c11180990aaa 0x194402a80df03f6) (w 0x1cc07780e90c8e 0x11741fc40538cd2 0x118439882170fc6 0xd2c1c481b480ab))) (q (q (w 0x119402a8adb08d6 0x1cc410b873280ab 0x1784166813480db 0x1ac56d86af08a6) (w 0x119402a806d0282 0x21402981230276 0x1a0433e86c70d9e 0x40439b80430d06)) (q (w 0x156080808280a7 0xdc23087b10e61 0x148c41986810c8a 0x2e405a80a900aa) (w 0xde0808053014a 0x14e3ff80f70fc5 0x5c439881e70e65 0x15606485b9099a)))) (q (q (q (w 0x1ae1ef80330e85 0x3242dc84cd00aa 0xa0a01bc03702a6 0xa7c2ab85e102ae) (w 0x7d4337852d00be 0xe8c0d2854880ab 0x1ac03b806d0e62 0x13340b881cf0a9a)) (q (w 0x1540a980c90b72 0x1e7201bc051006e 0x3d43cc405181ea 0x41c030805080ab) (w 0x1cda028c037001a 0x11e456c405f8202 0x148c232850880db 0x63459e884b0b1e))) (q (q (w 0x1ccc19485b70192 0x14602881010e6e 0x1de3f580f71041 0x6ec015804f0309) (w 0x5c431580f7022a 0xcc01081308057 0x1dc315802b0fe2 0xdc028815302e2)) (q (w 0x297c3d54021823e 0xae3da87af15c6 0xde40481e30f39 0x2ada028c02b00be) (w 0x2b40a783e7089a 0x2dc4fe80490132 0x2e407480ef0072 0x47c030805080bf))))) (q (q (q (q (w 0x13b403187e280a3 0x843cc80550a9a 0x17c402887e50056 0x4043994061801a) (w 0x1f9c015806100ef 0x6f4029406180a2 0x18640c184ed07fa 0x16c40bf815b0a3e)) (q (w 0x14e3f880330b3e 0x3402987e700ed 0x1443f287ef00c2 0x63a010c02b0042) (w 0xfdc07187a7055a 0x40407c4051801a 0xe5c06380f300a2 0x4a4028c00d07ee))) (q (q (w 0x1cda010c00d0042 0x1e6a01bc037085a 0x163c0c84053832a 0x6ac19480c9031a) (w 0x34a01bc021006e 0x1534031822f00ba 0x343cc80550232 0x1da02ac5b90192)) (q (w 0x6ac2f88055032e 0x133439940558026 0x1fc402c87990b72 0x4c01580c900aa) (w 0x3401b80e30042 0x4c02887ee8027 0x3d43cd4013806e 0x13ac032812e8043)))) (q (q (q (w 0x47a015c525001a 0x3cc3f3403781e6 0x56019801480a3 0x2f2404881090c01) (w 0x25c402f89690562 0x8f4225844d0366 0x27f41118049015a 0x2dc0398ae1026e)) (q (w 0x15600680b901de 0x2e40d080671251 0x6641b382a280b3 0x17605c852500ca) (w 0x17e11b862b00d9 0x173c1c583670da5 0x55403c823b0ace 0x2e4032805d013a))) (q (q (w 0x74411d405d801a 0x1744b48019096e 0x149403281391252 0x48c061812500be) (w 0x2e409b83f700aa 0x6600681e70136 0x161c4c780111555 0x18ac2ce850f00b6)) (q (w 0x13a427582370042 0x68a008c00d0172 0x18e435180ab0132 0x2e402c86670cd6) (w 0x197c04886008043 0x17444b88159071a 0x15cc0a581c30722 0x2b411e83e707c6)))))) (q (q (q (q (q (w 0x2e411180990092 0x844fe84a9001a 0x3a40778073016e 0xdac0e340498172) (w 0x8ec30085670716 0x274048815500f2 0x3402f85250056 0x2844de402b87ee)) (q (w 0x15600680b9007a 0x6402481230055 0x26c05c83f70022 0x461fb811f03ce) (w 0x66083800907e1 0x79c0088ae30135 0x5fa008c00d0032 0x641fb8011006a))) (q (q (w 0x57c0724011801a 0x4b432385f9017e 0x4e404e82b30096 0xb4c2b5856f0446) (w 0x10b457a81370f96 0x47c058827f024e 0x14bc18f402b801a 0x15bc01ac12d1716)) (q (w 0xc00080df002e 0x19c434086ab0c8e 0x608f80430cf2 0xf401f82d509a9) (w 0x15bc11186450007 0x190c33380010cc6 0x6021811f0d02 0xc4fe864d01d5)))) (q (q (q (w 0x9042b782230292 0x35413e812b047a 0x1aac01a40018002 0xe33c86710d02) (w 0x5e00883f70001 0x5c05287490e61 0x5e00883f70056 0xf4075803b1379)) (q (w 0x10c43c800314ae 0x3400883f7023e 0x4c00b80570952 0x11ac35486ca802f) (w 0x173c268838d0592 0xa7c2fe86010ace 0x21e400140358a62 0x83c00084a900aa))) (q (q (w 0xd400b80b90003 0x4c00883f7023e 0x4401587328007 0x1cc06c808e802f) (w 0x1cc2015c0e901de 0x4400b801d0202 0x200bc00d00a2 0x5c00480b9006a)) (q (w 0x44006800300a2 0xdc08040018026 0xe009800d0022 0xe00182630e61) (w 0x3bc05b80390041 0x129200bc0b901d2 0x18ac1de882d02de 0x5c09184190e7a))))) (q (q (q (q (w 0xfdc001811f0202 0x427584e90022 0x1faa001c013001a 0x37415240178046) (w 0xc0688017003a 0x3400084e909d6 0x1eaa000c0130022 0x31c57187af04c6)) (q (w 0x60008003801a 0x5e07b82630fc1 0xa042c184b900e9 0x3f424d811d0226) (w 0x217408186170396 0x117421187f10236 0x5c00a801d0b3e 0x4040354015801a))) (q (q (w 0x5411480ff0006 0x42658011058a 0x4043a040018026 0xeac09286908007) (w 0x7c40bd88610dfe 0x4e411e827505c2 0x177c0b5806508d2 0x1f2407a82ad0a4a)) (q (w 0x340588137102a 0x5601281768023 0x98c3f7884d0021 0x1e9c00684cb002a) (w 0x20543e480030e82 0x4600080130fbe 0x20543e48003027d 0x4c2008c0010022)))) (q (q (q (w 0xcc3d38623109a 0x209c40a87c90006 0x1f82000c0010022 0x20b40b740038066) (w 0x4620c847902fa 0x1c4c38e80010e42 0x48c0f540138002 0x117c1da888b051a)) (q (w 0x1c2c00085bb0016 0x438187210392 0x25c00080130e26 0x1fba000c00d0002) (w 0x743d3400b8062 0x514112801e801b 0x11c000401384a6 0x5621080408003))) (q (q (w 0xf4401684171175 0x26c200bc0010fde 0x9d401482d3013e 0x4034808702ca) (w 0x5c1fb80e0803f 0x5e000801f0f4e 0x33c186861b02c5 0x7e0008087044e)) (q (w 0x7a010c9b105a5 0x5c043845902da 0x92c00080070002 0x411580ae800f) (w 0xb7c1438044802f 0x42e385c9092a 0x8e0008248803f 0x91a012c0010499))))))))) (q (q (q (q (q (q (w 0x4062402d8002 0xd600080cc8063 0x10ea01bc0011111 0x422140398002) (w 0xf600082268077 0x111a01fc0010889 0x419c40418002 0x11600084588087)) (q (w 0xe0a024c00103c9 0x4233404b8002 0x156000846e80a3 0x114202bc001080d) (w 0x424740598002 0x176000849280b7 0x131a02fc0010931 0x410a40618002))) (q (q (w 0x196000829680c7 0x382033c0010195 0x4014406b8002 0x1b600081928053) (w 0x1ea039c001019d 0x403440758002 0x1de00080bc80d3 0x3c203cc001010d)) (q (w 0x409e407b8002 0x261402d808c8003 0x24c411405b96b2 0x21601987f08107) (w 0x1e413a803d0311 0x82043c5bb00d2 0x1c1cb804502da 0x21c034807904ea)))) (q (q (q (w 0x1262dd80488043 0x402480450f4d 0x601080790b76 0x1cc0038055062d) (w 0x41cb80010042 0x15c0464001800e 0x232003c03b00c6 0x92010c031006a)) (q (w 0x9601d803500ea 0x5b404f8045000d 0xf403d81dd04a6 0xd403a802c800f) (w 0x6c2016c063011a 0x5b41b140318192 0x27c022802c806b 0x343d2402d82da))) (q (q (w 0x1260358822801b 0x43fd80d10ff9 0x18e276801a80ab 0x10641de80e715c9) (w 0x1004000818b0c56 0x1fe43fe80010fc6 0x196c06b406b8002 0x1ff403583f700aa)) (q (w 0x2c389406b8002 0x54008871c8017 0x2c3f5401580ce 0xc64604400b802a) (w 0xf644b0807d10d6 0x10640b08b290146 0x61c2dd8178802b 0x2d1a00ac01502ea))))) (q (q (q (q (w 0xf6403e805f0192 0x2ca403d8057011a 0x401c803d0b76 0x6440b6804480af) (w 0x19e01e807b00ae 0x1ec200ac01500d5 0xe3c13440738042 0x1f944de844912d2)) (q (w 0x22c01a816700c2 0x3bc027801300be 0x30403987d10166 0x1f9c03d873303ba) (w 0x4e3f7862b00d2 0x29ec16d83330bd1 0x16e40648231170e 0x4c27480e300f6))) (q (q (w 0x18ac01c803d077a 0x1ac00a800b0fde 0xc2005c0150f32 0x1c40054013807a) (w 0x1faa005c5bd002a 0x2c00ac81f00ce 0x2c00880828017 0x4435887ec8023)) (q (w 0x5400580830c56 0x2c02380968017 0x1c7c42a805a8023 0x46008871f0266) (w 0x1a8c077814702d1 0x9d409086eb007e 0x7fa00ac4e900d2 0x1a0434380a70056)))) (q (q (q (w 0xb6414e80db0cf2 0x54035800b05a6 0xc4c07684a90012 0x1ac00584e900d2) (w 0x14400980e3000a 0x241fb80f3018e 0x12400640058016 0x241fb809b0032)) (q (w 0x440058005002b 0xfdc0408082800b 0x164cf800b000a 0x4600283b90015) (w 0xe9400880930cb6 0x9a002c00b000a 0x20cc096400b8192 0x149425483130792))) (q (q (w 0x2c4044011800a 0x19c3fe89e90022 0x142a68b2904c6 0x2e000811f00d2) (w 0x2e00580670105 0x13b400880310fc9 0x1f8c002806f0fda 0x1a401e800b0fce)) (q (w 0x4029400b8002 0x142928a548033 0x9c0ce80fa804f 0x60403281670192) (w 0x57400581070032 0x42005c00b020e 0x15427680f300d2 0x2c1fb80050b7a)))))) (q (q (q (q (w 0x162de800b002a 0x9d4011807703b9 0x2e1c034829b05a6 0x2402880c9002a) (w 0x14071803d0b7a 0x20a002c00b07ee 0x1411487dd000e 0x2502002c06f0016)) (q (w 0x29aa003c08d0096 0x5c43f8807b005a 0xa2004c005007a 0xf412c8041013e) (w 0x1441385b50076 0x261318009003a 0x16d401d8021000d 0xb4c0b689b8800f))) (q (q (w 0xf402b8275008a 0x1fc441385bb00d2 0xc019810b0036 0x400284cb0012) (w 0x1c04f82588013 0x1e2da803d004a 0x1400480591049 0x202c00380328013)) (q (w 0x4c0008005095a 0x1e03782c50012 0x27c02682ab001d 0xfc00b808d0086) (w 0xc017803b004a 0x1401e80070f52 0x18c08280848013 0x209400483df0ffe)))) (q (q (w 0x400280070f52 0x1c3d4882501ea 0x343cc4001800a 0x407b8003000e) (w 0x4001807f000a 0xf7c0194003800a 0xdca000c0010006 0x82001c005000e)) (q (w 0x23ac214806d003e 0x17401b87e1005e 0x1e00280010006 0x574003805d07c1) (w 0x280010006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h62 h64 h75 h78 h79 h81 h91 h92 h100 h112 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2721055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4148,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1213,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z349 u69 69),Z1514,Z2420,Z3524⟩,⟨(R (R Z644 u5 5) u15 15),Z1732,Z2753,Z3917⟩,⟨Z1016,(R u101 Z1940 101),(R u121 Z2936 121),Z4040⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4164,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1242 57),(R u100 Z2258 100),Z3299⟩,⟨(R u65 Z450 65),(R (R Z1574 u15 15) u27 27),(R u112 Z2485 112),Z3635⟩,⟨(R u79 (R Z776 u75 75) 79),(R Z1788 u36 36),Z2804,(R Z3938 u62 62)⟩,⟨(R u85 Z1064 85),(R u101 Z1997 101),(R u121 Z2979 121),Z4074⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3322⟩,⟨Z488,(R u91 (R u79 Z1598 79) 91),(R Z2589 u116 116),Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1866 100),Z2850,(R (R Z3959 u62 62) u78 78)⟩,⟨(R u85 Z1105 85),(R u100 Z2056 100),(R Z3099 u116 116),Z4095⟩⟩,⟨⟨Z181,(R u21 Z1452 21),Z2372,Z3445⟩,⟨Z565,(R Z1653 u92 92),(R Z2644 u116 116),Z3895⟩,⟨(R Z930 u81 81),(R u101 Z1901 101),Z2909,(R Z4020 u20 20)⟩,⟨(R u85 Z1157 85),Z2135,Z3203,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1219,Z2217,Z3258⟩,⟨Z401,Z1530,(R u79 Z2426 79),Z3553⟩,⟨Z687,(R u100 Z1750 100),(R Z2774 u62 62),Z3923⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1960 37),(R u121 Z2940 121),Z4045⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R u100 Z2263 100),Z3303⟩,⟨Z462,Z1583,(R u57 Z2490 57),Z3645⟩,⟨Z791,(R u100 Z1799 100),Z2813,(R Z3944 u78 78)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2021,(R u121 Z3026 121),Z4078⟩⟩,⟨⟨(R u65 Z126 65),(R Z1336 u92 92),Z2329,Z3327⟩,⟨Z500,Z1609,(R Z2593 u116 116),Z3752⟩,⟨Z900,(R (R u100 Z1870 100) u116 116),Z2856,Z3987⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R (R Z3103 u92 92) u116 116),(R Z4099 u62 62)⟩⟩,⟨⟨(R u100 Z185 100),(R u21 Z1462 21),Z2399,Z3491⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1657 u92 92),Z2649,Z3903⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1907 37),(R u57 Z2924 57),(R Z4026 u20 20)⟩,⟨(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3207,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1225,(R Z2221 u75 75),Z3262⟩,⟨Z406,Z1541,(R u112 Z2470 112),Z3560⟩,⟨(R Z696 u142 142),(R u100 Z1754 100),Z2791,Z3929⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1972 37),(R u121 Z2944 121),Z4049⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1280 121),(R u112 Z2268 112),(R u112 Z3307 112)⟩,⟨Z471,(R u79 Z1587 79),Z2548,Z3663⟩,⟨(R u79 Z809 79),Z1810,Z2824,(R Z3950 u78 78)⟩,⟨(R u21 Z1080 21),(R u100 Z2043 100),(R u121 Z3036 121),Z4084⟩⟩,⟨⟨Z146,(R Z1340 u92 92),(R Z2351 u48 48),Z3357⟩,⟨(R Z507 u78 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3810⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),Z2866,Z4003⟩,⟨(R u21 Z1130 21),(R u121 Z2093 121),(R u57 Z3118 57),Z4114⟩⟩,⟨⟨Z262,(R u85 Z1488 85),(R u112 Z2411 112),Z3500⟩,⟨Z606,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3908⟩,⟨Z969,(R u37 Z1912 37),(R u57 Z2928 57),(R Z4030 u20 20)⟩,⟨Z1182,Z2167,Z3211,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1229,(R u112 (R u100 Z2254 100) 112),Z3294⟩,⟨(R u1 Z421 1),(R Z1551 u78 78),(R u112 Z2480 112),Z3608⟩,⟨(R u79 (R Z771 u75 75) 79),Z1765,Z2796,Z3934⟩,⟨(R u21 Z1057 21),(R u101 Z1987 101),(R u121 Z2975 121),Z4069⟩⟩,⟨⟨(R u1 Z90 1),Z1305,(R u37 Z2281 37),Z3317⟩,⟨Z475,(R u91 Z1592 91),(R (R Z2562 u58 58) u178 178),Z3670⟩,⟨(R u112 (R u79 Z813 79) 112),(R u100 Z1846 100),Z2840,(R Z3955 u78 78)⟩,⟨(R u21 Z1085 21),(R u100 Z2050 100),(R u121 (R u91 Z3040 91) 121),Z4091⟩⟩,⟨⟨Z175,(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2361,Z3424⟩,⟨Z516,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2620 u59 59) u179 179),Z3854⟩,⟨Z924,(R u101 Z1892 101),(R (R Z2885 u64 64) u184 184),(R Z4013 u62 62)⟩,⟨(R u21 Z1142 21),(R u121 Z2106 121),(R u121 Z3138 121),Z4119⟩⟩,⟨⟨(R u79 Z334 79),Z1503,(R u112 (R u79 Z2415 79) 112),Z3517⟩,⟨(R (R Z615 u75 75) u92 92),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3913⟩,⟨(R u91 Z980 91),(R u101 Z1934 101),(R u121 Z2932 121),Z4035⟩,⟨Z1197,Z2181,Z3231,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4149,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1215,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3245⟩,⟨Z365,(R Z1524 u62 62),(R u79 Z2421 79),Z3525⟩,⟨(R u79 Z657 79),(R Z1734 u36 36),Z2765,(R Z3918 u78 78)⟩,⟨Z1021,(R u101 Z1941 101),(R u121 Z2937 121),Z4042⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4165 u62 62),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1245 57),(R u112 (R u100 Z2260 100) 112),(R u112 Z3300 112)⟩,⟨(R Z455 u75 75),(R (R Z1579 u15 15) u27 27),(R u112 Z2486 112),Z3639⟩,⟨Z777,(R u100 Z1796 100),Z2806,Z3939⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R u121 Z2980 121),Z4075⟩⟩,⟨⟨(R u1 Z104 1),Z1331,(R u101 Z2304 101),Z3323⟩,⟨Z489,(R u79 Z1599 79),(R Z2590 u116 116),Z3746⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u100 Z1867 100) u116 116),Z2851,(R Z3960 u78 78)⟩,⟨(R u85 Z1106 85),(R u112 Z2057 112),(R (R Z3100 u92 92) u116 116),Z4096⟩⟩,⟨⟨(R u100 Z182 100),(R u21 Z1455 21),(R Z2380 u78 78),Z3447⟩,⟨Z566,(R Z1654 u92 92),(R Z2645 u116 116),(R Z3896 u78 78)⟩,⟨(R Z932 u81 81),(R u101 (R Z1904 u69 69) 101),(R Z2910 u116 116),(R Z4021 u20 20)⟩,⟨(R u85 Z1159 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3204,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4153,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1220,(R Z2218 u75 75),Z3259⟩,⟨Z403,Z1533,(R u79 Z2427 79),Z3555⟩,⟨(R Z692 u142 142),(R u100 Z1751 100),(R Z2777 u62 62),Z3925⟩,⟨(R Z1038 u116 116),(R u37 Z1961 37),(R u121 Z2941 121),Z4046⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1271 121),(R u100 Z2264 100),(R u112 Z3304 112)⟩,⟨Z463,(R u91 Z1584 91),(R u121 Z2516 121),Z3649⟩,⟨Z794,(R u100 Z1800 100),Z2814,(R Z3946 u78 78)⟩,⟨Z1076,Z2027,(R u121 Z3027 121),Z4081⟩⟩,⟨⟨(R u65 Z130 65),(R Z1337 u92 92),Z2336,Z3328⟩,⟨Z501,Z1614,Z2594,Z3753⟩,⟨Z901,(R u37 Z1873 37),Z2858,Z3990⟩,⟨(R u85 Z1111 85),(R u57 Z2074 57),(R (R Z3104 u92 92) u116 116),(R Z4100 u62 62)⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1475 85),(R (R Z2404 u15 15) u48 48),Z3495⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1658 u92 92),Z2652,Z3904⟩,⟨(R (R Z960 u20 20) u27 27),(R u37 Z1908 37),(R u57 Z2925 57),(R Z4027 u20 20)⟩,⟨(R u85 Z1169 85),Z2164,Z3208,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4157,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1226,(R Z2222 u75 75),Z3263⟩,⟨(R u1 Z408 1),Z1544,(R u112 Z2471 112),Z3602⟩,⟨(R Z697 u142 142),Z1755,Z2793,Z3930⟩,⟨(R u21 Z1044 21),(R u37 Z1973 37),(R u121 Z2945 121),Z4065⟩⟩,⟨⟨(R u65 Z71 65),Z1288,(R u100 Z2269 100),(R u112 Z3309 112)⟩,⟨Z472,Z1588,Z2551,Z3665⟩,⟨(R u112 (R u79 Z810 79) 112),Z1811,Z2837,(R Z3951 u78 78)⟩,⟨(R u21 Z1081 21),(R u112 Z2045 112),(R u121 Z3037 121),Z4088⟩⟩,⟨⟨Z152,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R (R Z2353 u48 48) u62 62),Z3359⟩,⟨(R Z508 u78 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3816⟩,⟨Z921,(R u101 Z1889 101),(R (R Z2880 u64 64) u184 184),Z4006⟩,⟨(R u21 Z1131 21),(R u121 Z2096 121),(R Z3129 u62 62),Z4116⟩⟩,⟨⟨(R Z270 u5 5),Z1496,(R u112 (R u79 Z2412 79) 112),Z3501⟩,⟨(R (R Z612 u75 75) u92 92),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3910⟩,⟨(R u91 Z970 91),(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4031 u20 20)⟩,⟨Z1190,Z2168,Z3225,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4161,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1230,(R u112 Z2255 112),(R u112 Z3296 112)⟩,⟨(R Z429 u137 137),Z1553,(R u112 Z2482 112),Z3610⟩,⟨(R u79 (R Z772 u75 75) 79),Z1782,Z2797,Z3935⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R u121 Z2976 121),Z4071⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3318⟩,⟨Z476,(R u79 Z1595 79),(R (R Z2563 u58 58) u178 178),Z3689⟩,⟨(R u112 Z821 112),(R u100 Z1853 100),Z2841,(R Z3956 u78 78)⟩,⟨(R Z1102 u150 150),(R u112 Z2051 112),(R u121 (R u91 Z3041 91) 121),Z4092⟩⟩,⟨⟨(R u100 Z176 100),(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u112 Z2366 112),Z3427⟩,⟨Z521,Z1635,(R Z2641 u116 116),Z3866⟩,⟨Z925,(R u101 Z1894 101),(R Z2906 u116 116),Z4015⟩,⟨(R u21 Z1144 21),(R u121 Z2109 121),(R u121 Z3143 121),Z4120⟩⟩,⟨⟨(R u79 Z335 79),Z1506,(R u112 Z2416 112),Z3519⟩,⟨(R (R Z616 u75 75) u92 92),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3914⟩,⟨Z981,(R u101 Z1936 101),(R u121 Z2933 121),Z4036⟩,⟨Z1202,Z2183,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4150,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1217,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3246⟩,⟨Z366,(R Z1525 u62 62),(R u79 Z2424 79),Z3545⟩,⟨(R u79 Z660 79),(R Z1735 u36 36),Z2766,Z3920⟩,⟨Z1027,Z1958,(R u121 Z2938 121),Z4043⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4166,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1256 u27 27),(R u112 Z2261 112),Z3301⟩,⟨Z459,(R u91 Z1580 91),(R u112 Z2487 112),Z3641⟩,⟨Z788,(R u100 Z1797 100),Z2811,(R Z3941 u78 78)⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),(R u121 Z2981 121),Z4076⟩⟩,⟨⟨(R u65 Z117 65),Z1334,(R u101 Z2320 101),Z3325⟩,⟨Z495,Z1606,(R Z2591 u116 116),Z3747⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u100 Z1868 100) u116 116),Z2854,(R Z3981 u20 20)⟩,⟨(R u85 Z1107 85),Z2064,(R Z3101 u92 92),Z4097⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1456 21),Z2382,Z3475⟩,⟨(R (R Z586 u28 28) u140 140),(R Z1655 u92 92),Z2646,(R Z3900 u20 20)⟩,⟨(R Z934 u81 81),Z1905,(R Z2911 u116 116),(R Z4023 u20 20)⟩,⟨(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3205,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1221,(R Z2219 u75 75),Z3260⟩,⟨Z404,Z1537,(R u79 Z2428 79),Z3557⟩,⟨(R Z693 u142 142),(R u100 Z1752 100),(R Z2778 u62 62),Z3926⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1969 37),(R u121 Z2942 121),Z4047⟩⟩,⟨⟨(R u65 Z67 65),(R u121 (R u91 Z1274 91) 121),(R u112 (R u100 Z2266 100) 112),Z3305⟩,⟨Z469,(R u91 (R u79 Z1585 79) 91),(R Z2537 u81 81),Z3651⟩,⟨(R (R Z801 u15 15) u48 48),(R u100 Z1801 100),Z2815,(R Z3947 u78 78)⟩,⟨(R u21 Z1077 21),(R (R Z2033 u36 36) u48 48),(R u121 Z3028 121),Z4082⟩⟩,⟨⟨(R Z139 u75 75),(R Z1338 u92 92),Z2347,Z3351⟩,⟨Z505,Z1620,Z2606,Z3756⟩,⟨Z903,(R u37 Z1875 37),Z2859,Z3995⟩,⟨(R u85 Z1112 85),(R u57 Z2076 57),Z3105,Z4101⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1481 85),(R (R Z2406 u15 15) u48 48),Z3496⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2658,Z3905⟩,⟨(R u91 Z967 91),(R u37 Z1910 37),(R u57 Z2926 57),(R Z4028 u20 20)⟩,⟨(R u85 Z1170 85),Z2165,Z3209,Z4130⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4158 u62 62),Z35,Z35⟩,Z1227,(R u112 Z2250 112),Z3292⟩,⟨(R u1 Z417 1),(R Z1547 u78 78),(R u112 Z2475 112),Z3603⟩,⟨(R u79 Z753 79),Z1758,Z2794,Z3932⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u121 Z2973 121),Z4066⟩⟩,⟨⟨Z87,Z1293,Z2276,(R u112 Z3310 112)⟩,⟨Z473,(R u79 Z1589 79),Z2557,Z3666⟩,⟨(R u79 Z811 79),Z1817,Z2838,(R Z3953 u78 78)⟩,⟨(R u21 Z1082 21),(R u112 (R u100 Z2048 100) 112),(R u121 (R u91 Z3038 91) 121),Z4089⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R u91 Z1389 91) u92 92),(R u112 Z2356 112),Z3375⟩,⟨(R Z510 u78 78),(R (R Z1630 u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3817⟩,⟨Z922,(R u101 Z1890 101),(R (R Z2881 u64 64) u184 184),Z4009⟩,⟨(R u21 Z1133 21),(R u121 Z2100 121),(R u121 Z3132 121),Z4117⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1500,(R u112 Z2413 112),Z3503⟩,⟨(R Z613 u75 75),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3911⟩,⟨(R u91 Z971 91),(R u101 Z1932 101),(R u121 Z2930 121),(R (R Z4032 u20 20) u62 62)⟩,⟨Z1191,Z2169,Z3226,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1232,(R u112 Z2256 112),Z3297⟩,⟨(R u65 Z437 65),Z1557,(R u112 Z2483 112),Z3613⟩,⟨(R u79 Z774 79),Z1785,Z2802,Z3936⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R u121 Z2977 121),Z4072⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3319⟩,⟨Z478,(R u91 (R u79 Z1596 79) 91),(R (R Z2565 u58 58) u178 178),Z3690⟩,⟨(R u112 Z822 112),(R u100 Z1857 100),Z2842,(R Z3957 u78 78)⟩,⟨(R u85 Z1103 85),(R u112 (R u100 Z2054 100) 112),Z3052,Z4093⟩⟩,⟨⟨(R u100 Z177 100),(R u91 (R Z1393 u75 75) 91),(R u112 Z2367 112),Z3428⟩,⟨(R (R Z533 u15 15) u27 27),Z1646,(R Z2642 u116 116),Z3868⟩,⟨Z927,(R u101 Z1896 101),(R Z2907 u116 116),(R Z4017 u20 20)⟩,⟨(R Z1154 u151 151),Z2112,(R u121 Z3144 121),Z4121⟩⟩,⟨⟨(R u79 Z343 79),Z1511,(R u112 (R u79 Z2417 79) 112),Z3521⟩,⟨(R Z617 u92 92),Z1712,(R u101 (R u85 Z2745 85) 101),Z3915⟩,⟨(R u91 Z982 91),(R u101 Z1937 101),(R u121 Z2934 121),Z4037⟩,⟨(R Z1203 u20 20),Z2185,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4146 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4151,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1218,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3257⟩,⟨(R Z376 u136 136),Z1527,Z2425,Z3546⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1749 100),Z2769,(R Z3922 u20 20)⟩,⟨(R Z1036 u92 92),(R u37 Z1959 37),(R u121 Z2939 121),Z4044⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4167 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u112 Z2262 112),(R u112 Z3302 112)⟩,⟨Z460,(R u79 Z1582 79),Z2488,Z3644⟩,⟨Z789,(R u100 Z1798 100),Z2812,(R (R Z3943 u20 20) u78 78)⟩,⟨(R u85 Z1073 85),Z2011,(R u121 Z2982 121),(R Z4077 u62 62)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1335 u92 92),Z2325,Z3326⟩,⟨Z499,Z1608,Z2592,Z3749⟩,⟨Z883,(R (R u100 Z1869 100) u116 116),Z2855,Z3983⟩,⟨(R u85 Z1108 85),(R u57 Z2067 57),(R (R Z3102 u92 92) u116 116),Z4098⟩⟩,⟨⟨Z184,(R u21 Z1458 21),Z2394,Z3488⟩,⟨(R (R Z587 u44 44) u140 140),Z1656,Z2648,Z3901⟩,⟨Z936,(R u37 Z1906 37),(R u57 Z2923 57),(R Z4024 u20 20)⟩,⟨(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3206,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4155,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1223,(R Z2220 u75 75),Z3261⟩,⟨Z405,Z1539,(R u112 Z2465 112),Z3559⟩,⟨(R Z694 u142 142),(R u100 Z1753 100),Z2790,Z3927⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1970 37),(R u121 Z2943 121),(R Z4048 u62 62)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u91 Z1277 91) 121),(R u112 (R u100 Z2267 100) 112),(R u112 Z3306 112)⟩,⟨Z470,(R u91 Z1586 91),Z2541,Z3661⟩,⟨(R u79 Z808 79),Z1808,Z2823,(R Z3948 u78 78)⟩,⟨(R u21 Z1078 21),(R u112 (R u100 Z2042 100) 112),(R u121 (R u91 Z3029 91) 121),Z4083⟩⟩,⟨⟨Z141,Z1339,(R (R Z2350 u48 48) u62 62),Z3352⟩,⟨(R Z506 u78 78),(R (R Z1627 u28 28) u160 160),Z2613,Z3757⟩,⟨(R Z906 u20 20),(R u37 Z1879 37),Z2863,Z4001⟩,⟨Z1129,(R u57 Z2080 57),(R u57 Z3117 57),Z4102⟩⟩,⟨⟨Z258,(R u85 Z1487 85),(R u112 Z2409 112),Z3498⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2700,Z3907⟩,⟨Z968,(R u37 Z1911 37),(R u57 Z2927 57),(R Z4029 u20 20)⟩,⟨(R u85 Z1171 85),Z2166,Z3210,(R Z4131 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4159 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1228,(R u100 Z2251 100),(R u112 Z3293 112)⟩,⟨(R u1 Z420 1),(R Z1550 u78 78),(R u112 Z2477 112),Z3604⟩,⟨(R u79 Z760 79),Z1763,Z2795,Z3933⟩,⟨(R u21 Z1048 21),(R u101 Z1986 101),(R u121 Z2974 121),Z4068⟩⟩,⟨⟨Z88,Z1296,(R u37 Z2278 37),Z3312⟩,⟨Z474,(R u91 (R u79 Z1591 79) 91),Z2560,Z3668⟩,⟨(R u112 (R u79 Z812 79) 112),(R u100 Z1845 100),Z2839,(R Z3954 u78 78)⟩,⟨(R u21 Z1083 21),(R u100 Z2049 100),(R u121 Z3039 121),Z4090⟩⟩,⟨⟨(R u100 Z174 100),(R (R u91 (R Z1390 u75 75) 91) u92 92),(R u112 Z2358 112),Z3378⟩,⟨(R Z511 u78 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3823⟩,⟨Z923,(R u101 Z1891 101),(R (R Z2884 u64 64) u184 184),Z4011⟩,⟨(R u21 Z1140 21),(R u121 Z2102 121),(R u121 Z3137 121),Z4118⟩⟩,⟨⟨(R u79 Z331 79),Z1501,(R u112 Z2414 112),Z3505⟩,⟨(R (R Z614 u75 75) u92 92),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3912⟩,⟨Z972,(R u101 Z1933 101),(R u121 Z2931 121),(R Z4033 u20 20)⟩,⟨Z1196,Z2170,Z3227,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4163 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,(R u100 Z2257 100),(R u112 Z3298 112)⟩,⟨(R u65 Z441 65),Z1562,(R u112 Z2484 112),Z3632⟩,⟨(R u79 (R Z775 u75 75) 79),(R Z1787 u36 36),Z2803,Z3937⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R u121 Z2978 121),Z4073⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3321⟩,⟨Z479,(R u91 Z1597 91),(R Z2588 u116 116),Z3696⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1865 100) u116 116),Z2849,(R Z3958 u78 78)⟩,⟨(R u85 Z1104 85),(R u112 (R u100 Z2055 100) 112),Z3090,Z4094⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1449 21),(R u112 Z2369 112),Z3441⟩,⟨(R (R Z538 u15 15) u27 27),Z1647,(R Z2643 u116 116),Z3872⟩,⟨Z929,(R u101 Z1898 101),(R Z2908 u116 116),(R Z4019 u20 20)⟩,⟨(R u85 Z1156 85),Z2117,Z3199,(R Z4122 u62 62)⟩⟩,⟨⟨(R u79 Z344 79),Z1512,(R u112 (R u79 Z2418 79) 112),Z3522⟩,⟨(R (R Z642 u5 5) u15 15),Z1729,(R u101 (R u85 Z2746 85) 101),(R Z3916 u62 62)⟩,⟨(R Z985 u81 81),(R u101 Z1939 101),(R u121 Z2935 121),Z4039⟩,⟨(R Z1205 u20 20),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
