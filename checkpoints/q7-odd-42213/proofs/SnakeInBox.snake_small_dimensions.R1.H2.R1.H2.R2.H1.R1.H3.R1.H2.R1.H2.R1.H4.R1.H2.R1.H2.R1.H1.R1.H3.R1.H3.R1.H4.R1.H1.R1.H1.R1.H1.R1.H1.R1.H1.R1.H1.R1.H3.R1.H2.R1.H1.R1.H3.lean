import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (lf 8486285992611741450374) (lf 6912860231) (lf 1076488969238724782)) (node (node (lf 92919001325701) (lf 16644276252) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 16040714439) (lf 141304224768189)) (node (node (lf 10537312403) (lf 13087703092) (lf 10537312403) (lf 10537312403)) (lf 105015642841239) (lf 14967070875) (lf 3358995)) (node (node (lf 123705863938193) (lf 15301697636) (lf 123705863938193) (lf 123705863938193)) (lf 35738356211743) (lf 1044961022799544484) (lf 3342661))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 180325276237892) (lf 811059)) (node (node (lf 918828891648401540) (lf 17046683678) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362477609) (lf 6510223377) (lf 1720444884832075838)) (node (node (lf 118209782145171) (lf 12214689846) (lf 118209782145171) (lf 118209782145171)) (lf 12819325083) (lf 14832853149) (lf 3178789)) (node (node (lf 1859747) (lf 16913465468) (lf 1859747) (lf 1859747)) (lf 140200686117047) (lf 9076843046387410583718) (lf 3359055))) (node (node (node (lf 1105927) (lf 10200793112) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 1794243) (lf 16712130775)) (node (node (lf 97316510998665) (lf 15033720928) (lf 97316510998665) (lf 97316510998665)) (lf 3959857203) (lf 14161584277) (lf 141304359002305)) (node (node (lf 17044376608787) (lf 14362001475) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311917) (lf 1144037465621479630) (lf 3309867)) (node (lf 125906229469349) (lf 141300197744817) (lf 1941739) (lf 3408225))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 15906611405) (lf 8523833403)) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (lf 1387137825643986964) (lf 1843415) (lf 3252619)) (node (node (lf 51131384569877) (lf 123159664394326) (lf 51131384569877) (lf 51131384569877)) (lf 139101174472885) (lf 6913040483) (lf 3506487)) (node (lf 56628540203047) (lf 1614019) (lf 130307497500845) (lf 3457383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 56630687948871) (lf 7449747505)) (node (node (lf 756688309476966532) (lf 1335326) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819226767) (lf 16040714383) (lf 141304224522429)) (node (node (lf 10537345173) (lf 126455917625396) (lf 10537345173) (lf 10537345173)) (lf 1107989974220161190) (lf 68725987057755) (lf 3277077)) (node (node (lf 123708011454609) (lf 139653278580836) (lf 123708011454609) (lf 123708011454609)) (lf 69823350956063) (lf 61029808136231) (lf 3424585))) (node (node (node (lf 2483200005) (lf 83572547584016) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957384) (lf 647245) (lf 2023651)) (node (node (lf 25840603766799) (lf 12080930868) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783081) (lf 114912791199888) (lf 141304358887647)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 15101304989) (lf 3227943)) (node (lf 29139809902597) (lf 864796144299327662) (lf 128108608659625) (lf 3473751))) (node (node (node (lf 4765048839) (lf 98966247473176) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 5436448837) (lf 17114783927)) (node (node (lf 7674638247921714299016) (lf 15436374118) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 120960373522580) (lf 141304224751841)) (node (node (lf 50029859659795) (lf 15301640259) (lf 50029859659795) (lf 50029859659795)) (lf 68723570810909) (lf 23623114844) (lf 3211569)) (node (lf 125906229436549) (lf 141300197630113) (lf 1941613) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 10940022812) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 1695823) (lf 17114816731)) (node (node (lf 15944596496403) (lf 117659019165736) (lf 15944596496403) (lf 15944596496403)) (lf 103915996881045) (lf 1843353) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 15772336214) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103915996946589) (lf 1876069) (lf 3277119)) (node (lf 88859811120685952352403462) (lf 1613893) (lf 1957999) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 1333088032240467976) (lf 127007486173319) (lf 1657385143260282928)) (node (node (lf 95117487743109) (lf 12885426206) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 6510223439) (lf 1139548160517701820)) (node (node (lf 99516339626117) (lf 138550545711156) (lf 99516339626117) (lf 99516339626117)) (lf 9076653868811560468630) (lf 53332555702301) (lf 3473689)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 34638307647519) (lf 128108608643271) (lf 3162443))) (node (node (node (lf 10000343173) (lf 100065222246416) (lf 10000343173) (lf 10000343173)) (lf 385059) (lf 12175328519692063703106) (lf 2056403)) (node (node (lf 113809185431687) (lf 12886237248) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 1761491) (lf 9445881521099734106334)) (node (node (lf 153933305774088) (lf 123158187999296) (lf 153933305774088) (lf 153933305774088)) (lf 68723839311931) (lf 16980353181) (lf 3424553)) (node (lf 55528894275589) (lf 1441187619047702576) (lf 128108541542568) (lf 3391835))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 7315628109) (lf 16712130793)) (node (node (lf 1204243) (lf 1925283) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 188022327492678) (lf 1157564759124410592)) (node (node (lf 119859250954395) (lf 1925187) (lf 119859250954395) (lf 119859250954395)) (lf 106115557187765) (lf 15101321437) (lf 3424565)) (node (lf 8412526037914533249156) (lf 9445602264933595480224) (lf 8389501005) (lf 3375461))) (node (node (node (lf 1677860873) (lf 105563585773596) (lf 1677860873) (lf 1677860873)) (lf 4228243495) (lf 7449731143) (lf 68727732019261)) (node (node (lf 29139004497941) (lf 11275165736) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 1794139) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 125359358771296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084401006900703232156) (lf 1603336999258325028) (lf 3440961)) (node (lf 100616656707719) (lf 11953940561512599404548) (lf 8523735119) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (lf 128104447402149) (lf 5436399685) (lf 1007715)) (node (node (lf 112711552868493) (lf 876574) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605737) (lf 6510223437) (lf 210015244730478)) (node (node (lf 6641530511650192507012) (lf 117659958689846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819341499) (lf 12839492372788972978204) (lf 3391773)) (node (node (lf 811043) (lf 16912449643) (lf 811043) (lf 811043)) (lf 96114251522628260181950494) (lf 131407143297191) (lf 3293515))) (node (node (node (lf 13221601413) (lf 16644177936) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 1925325) (lf 1728691)) (node (node (lf 26939175854089) (lf 1597603) (lf 26939175854089) (lf 26939175854089)) (lf 797232803100295312) (lf 14698569875) (lf 9445881518900173848766)) (node (node (lf 10805780631) (lf 15772155968) (lf 10805780631) (lf 10805780631)) (lf 35738221977645) (lf 140202833862863) (lf 3162411)) (node (lf 99517413531813) (lf 175926223011888) (lf 893035) (lf 3293533))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 15906513101) (lf 8523849851)) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (lf 33538661834789) (lf 16577650887) (lf 3162371)) (node (node (lf 51129237069845) (lf 16912449603) (lf 51129237069845) (lf 51129237069845)) (lf 139100906021045) (lf 15101206689) (lf 3359031)) (node (lf 30239321546759) (lf 565315) (lf 68726792429613) (lf 3539301))) (node (node (node (lf 92918464454791) (lf 125354795368476) (lf 92918464454791) (lf 92918464454791)) (lf 7449468943) (lf 14027448519) (lf 1711436586065690684)) (node (node (lf 10182836931262867980292) (lf 139649252048936) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 170428463505458) (lf 12765696388745191374874) (lf 3293453)) (node (node (lf 157234323775502) (lf 16644833376) (lf 157234323775502) (lf 157234323775502)) (lf 35738356244535) (lf 128108474179749) (lf 3547567)) (node (lf 127005875364007) (lf 15369543813) (lf 140203773452495) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 155655) (lf 155655)) (lf 8486322024707295297670) (lf 6912925767) (lf 1144045712696787118)) (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 13893165199) (lf 139105067180221)) (node (node (lf 12147925139) (lf 117659824472116) (lf 12147925139) (lf 12147925139)) (lf 100617327796375) (lf 16846119067) (lf 3522835)) (node (node (lf 123708011454621) (lf 15772450916) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956087) (lf 1062975421309026468) (lf 3293511))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957412) (lf 180324605132808) (lf 679987)) (node (node (lf 918828892453732493) (lf 11274616867) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288670225) (lf 123709085573265) (lf 141304358985967)) (node (node (lf 118209782145159) (lf 15772074038) (lf 118209782145159) (lf 118209782145159)) (lf 16845889723) (lf 139103053766813) (lf 3227941)) (node (node (lf 1351717) (lf 17047683198) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 9076870068535266164902) (lf 3359063))) (node (node (node (lf 1006706695) (lf 10200834072) (lf 1006706695) (lf 1006706695)) (lf 1925295) (lf 1925339) (lf 16712130743)) (node (node (lf 97317584773257) (lf 15301640227) (lf 97317584773257) (lf 97317584773257)) (lf 3557187603) (lf 1810629) (lf 141304358969569)) (node (node (lf 32437673631771) (lf 14362894422) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311901) (lf 1144036915530088654) (lf 3326251)) (node (lf 125905424130181) (lf 141300197744801) (lf 1958123) (lf 3440993))) (node (node (node (lf 22541666164743) (lf 139648178307096) (lf 22541666164743) (lf 22541666164743)) (lf 15906218149) (lf 14832738445) (lf 17114833147)) (node (node (lf 12013756563) (lf 105564391079976) (lf 12013756563) (lf 12013756563)) (lf 1387141674136010772) (lf 2040023) (lf 3260675)) (node (node (lf 10478164980977407000588) (lf 125358687682646) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115557073053) (lf 106993846205060452603936802) (lf 3522871)) (node (lf 56628540137479) (lf 1630403) (lf 139104127393965) (lf 3506535)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 10920688686960707141640) (lf 56630687883271) (lf 7315529777)) (node (node (lf 42333143965709) (lf 11274616862) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 1712209) (lf 1153060609606910172)) (node (node (lf 99516071190661) (lf 12080472116) (lf 99516071190661) (lf 99516071190661)) (lf 1107989974220161174) (lf 53332555816989) (lf 3375385)) (node (node (lf 1008894837687255184) (lf 15435915366) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 34638576148511) (lf 1612349146651181126) (lf 3457353))) (node (node (node (lf 4630683653) (lf 9663922192) (lf 4630683653) (lf 4630683653)) (lf 1044931881915941000) (lf 630851) (lf 2023635)) (node (node (lf 43432789811215) (lf 12214255651) (lf 43432789811215) (lf 43432789811215)) (lf 97318524493969) (lf 1728595) (lf 141304358887615)) (node (node (lf 153933305774088) (lf 12885450816) (lf 153933305774088) (lf 153933305774088)) (lf 1548349) (lf 139103322218653) (lf 3309863)) (node (lf 55528894308389) (lf 1144019871287689390) (lf 136904835915945) (lf 3490135))) (node (node (node (lf 9597689991) (lf 100065759117336) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 6241787981) (lf 16577781975)) (node (node (lf 7674638256168252850316) (lf 876579) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 1761367) (lf 141304224751809)) (node (node (lf 10404369013426366930962) (lf 15302418532) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570745373) (lf 193520556802128) (lf 3326257)) (node (lf 6641602578041397330052) (lf 869299194305052832) (lf 8389501029) (lf 3539297))) (node (node (node (lf 1677795333) (lf 92369446043676) (lf 1677795333) (lf 1677795333)) (lf 3288719399) (lf 5436465223) (lf 17114816699)) (node (node (lf 29138736029715) (lf 123156577386536) (lf 29138736029715) (lf 29138736029715)) (lf 103366241173668) (lf 2039961) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 16644751446) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905971885) (lf 59930162274341) (lf 3350935)) (node (lf 100617059377319) (lf 6778626117) (lf 8523735143) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 1333091880732508168) (lf 127008023044231) (lf 1657385143260282928)) (node (node (lf 112709673787525) (lf 14362001438) (lf 112709673787525) (lf 112709673787525)) (lf 35737416622121) (lf 6510223437) (lf 1153060608667254972)) (node (node (lf 10537312389) (lf 139650057355316) (lf 10537312389) (lf 10537312389)) (lf 1531963) (lf 68725987057693) (lf 3490073)) (node (node (lf 303139) (lf 139653412798566) (lf 303139) (lf 303139)) (lf 69823216672815) (lf 131407277777063) (lf 3195211))) (node (node (node (lf 11074084997) (lf 117657408552976) (lf 11074084997) (lf 11074084997)) (lf 876591) (lf 1695949) (lf 2056371)) (node (node (lf 113811198713999) (lf 548899) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766673) (lf 1794259) (lf 9445881521099734106302)) (node (node (lf 18790686728) (lf 125357211287616) (lf 18790686728) (lf 18790686728)) (lf 33539064504349) (lf 139103053652125) (lf 3457321)) (node (lf 88253503491431971867082756) (lf 175926223028284) (lf 136355080093864) (lf 3178845))) (node (node (node (lf 10134610055) (lf 117657945423896) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 100344827939109294114897932) (lf 17249018089)) (node (node (lf 1812111379) (lf 2031651) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 22951944262) (lf 1157564759124213952)) (node (node (lf 119859250946194) (lf 1597547) (lf 119859250946194) (lf 119859250946194)) (lf 106115557187741) (lf 15101321425) (lf 3473717)) (node (lf 8412526040113556504708) (lf 1153027620231053472) (lf 8389500973) (lf 3391845))) (node (node (node (lf 2751602697) (lf 13087506460) (lf 2751602697) (lf 2751602697)) (lf 3154436111) (lf 5302181903) (lf 68727731888189)) (node (node (lf 29138736029701) (lf 15771959336) (lf 29138736029701) (lf 29138736029701)) (lf 103366241058964) (lf 6241869907) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 126458870415456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298023808194401632412) (lf 1603340847750348836) (lf 3473729)) (node (lf 127005875314855) (lf 15369609413) (lf 8523735087) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (lf 128104984289447) (lf 4765294601) (lf 1007699)) (node (node (lf 95118293049477) (lf 1925150) (lf 95118293049477) (lf 95118293049477)) (lf 3288703017) (lf 794705) (lf 1720444884832075838)) (node (node (lf 100615582834835) (lf 123157516910646) (lf 100615582834835) (lf 100615582834835)) (lf 12685107379) (lf 15101305051) (lf 3359007)) (node (node (lf 1351843) (lf 16913358972) (lf 1351843) (lf 1351843)) (lf 106115691405495) (lf 9076870068535266394310) (lf 3342667))) (node (node (node (lf 11074183301) (lf 138548129792016) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 1695939) (lf 1126035161941164210)) (node (node (lf 44533509398543) (lf 14362001443) (lf 44533509398543) (lf 44533509398543)) (lf 864788446912544912) (lf 1810643) (lf 9408965512754617893054)) (node (node (lf 10268893321) (lf 16644571200) (lf 10268893321) (lf 10268893321)) (lf 35738221977629) (lf 140202699612375) (lf 3195179)) (node (lf 95119098552453) (lf 106115691421873) (lf 909419) (lf 3342685))) (node (node (node (lf 13355901063) (lf 10201423896) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 14027432077) (lf 8389615707)) (node (node (lf 14161191059) (lf 17046683683) (lf 14161191059) (lf 14161191059)) (lf 33538661720085) (lf 14430036119) (lf 3187075)) (node (node (lf 51131384569883) (lf 16913031292) (lf 51131384569883) (lf 51131384569883)) (lf 139100906021021) (lf 17248821409) (lf 3408183)) (node (lf 56628540153895) (lf 581699) (lf 110016824868412175078228012) (lf 3359079))) (node (node (node (lf 92919001325703) (lf 126454307012636) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 14966989007) (lf 1711436586065559612)) (node (node (lf 86321931657363) (lf 100067638165556) (lf 86321931657363) (lf 86321931657363)) (lf 170427993702438) (lf 14967087323) (lf 3326223)) (node (node (lf 88521223381137) (lf 138553498501216) (lf 88521223381137) (lf 88521223381137)) (lf 35738356244511) (lf 130307497435301) (lf 3178821)) (node (lf 127005338427527) (lf 1026932878448541828) (lf 140203773452463) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (lf 1384489) (lf 5839052807) (lf 7449976913)) (node (node (lf 684626317392527492) (lf 139648446742556) (lf 684626317392527492) (lf 684626317392527492)) (lf 11745419407) (lf 16040845519) (lf 141304224653533)) (node (node (lf 86321931657349) (lf 123157382692916) (lf 86321931657349) (lf 86321931657349)) (lf 105015642742935) (lf 9224371956933029675162) (lf 3178773)) (node (node (lf 106113677861009) (lf 16644866148) (lf 106113677861009) (lf 106113677861009)) (lf 35738356146207) (lf 1062977070777794724) (lf 3375433))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 180325276237832) (lf 1666398938913718322)) (node (node (lf 918828892453707908) (lf 11275624488) (lf 918828892453707908) (lf 918828892453707908)) (lf 4362477585) (lf 123709085556881) (lf 141304358985919)) (node (node (lf 963853893275631750) (lf 16644489270) (lf 963853893275631750) (lf 963853893275631750)) (lf 12550824091) (lf 15101305037) (lf 3309861)) (node (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866551) (lf 9076870067985174806694) (lf 3408215))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 1053962173398220994) (lf 17114783975)) (node (node (lf 6493974569610265067656) (lf 15302156388) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 1810581) (lf 141304358969537)) (node (node (lf 50029859676187) (lf 15033172035) (lf 50029859676187) (lf 50029859676187)) (lf 33538661785629) (lf 1843297) (lf 3391789)) (node (lf 125906229502117) (lf 106115557105825) (lf 1925347) (lf 3473761))) (node (node (node (lf 1677795335) (lf 10469228572) (lf 1677795335) (lf 1677795335)) (lf 15906349229) (lf 15906480269) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 11274838056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996995749) (lf 1761433) (lf 3293443)) (node (node (lf 88521223348365) (lf 126458199326806) (lf 88521223348365) (lf 88521223348365)) (lf 139101174472877) (lf 15504023779) (lf 3178813)) (node (lf 88858040197222780681601030) (lf 1728707) (lf 1067481769849749676) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 1333091880732508196) (lf 98531217821735768159698950) (lf 202317522370640)) (node (node (lf 9887652997286160605188) (lf 12080021534) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 16040452239) (lf 6510223439) (lf 1153060609606910140)) (node (node (lf 10268876933) (lf 15772057652) (lf 10268876933) (lf 10268876933)) (lf 1107986125593821334) (lf 68725718605853) (lf 3408153)) (node (node (lf 1008911880453062808) (lf 15772467302) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 69823216705591) (lf 1612349146651181094) (lf 3490121))) (node (node (node (lf 4630814725) (lf 9663963152) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 745551) (lf 2023603)) (node (node (lf 9961593105863934074886) (lf 12215148598) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751783057) (lf 6107619411) (lf 141304358756543)) (node (node (lf 153933305774088) (lf 13087801408) (lf 153933305774088) (lf 153933305774088)) (lf 35738222026805) (lf 16980353229) (lf 3375401)) (node (lf 55528088969221) (lf 1581121) (lf 136904835899561) (lf 3539287))) (node (node (node (lf 10134560903) (lf 105563317338136) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 6241755205) (lf 16577781943)) (node (node (lf 7674638256168252850312) (lf 1925155) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 188022327492678) (lf 141304224555201)) (node (node (lf 120407060603027) (lf 15435874371) (lf 120407060603027) (lf 120407060603027)) (lf 95507501207548606221221916) (lf 23623114832) (lf 3375413)) (node (lf 8412526040113757855906) (lf 1153027620231151792) (lf 7315693645) (lf 3228003))) (node (node (node (lf 2751537157) (lf 98966515908636) (lf 2751537157) (lf 2751537157)) (lf 4228259887) (lf 7449747535) (lf 9372081034554964132026)) (node (node (lf 29139004465171) (lf 125355600674856) (lf 29139004465171) (lf 29139004465171)) (lf 103366241173652) (lf 16711950489) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 138552827412566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971869) (lf 1603340847750594628) (lf 3375425)) (node (lf 96218610196615) (lf 5167947781) (lf 7449927759) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 1333091880732491784) (lf 963883583311200390) (lf 202317522141232)) (node (node (lf 95118293082253) (lf 15033171998) (lf 95118293082253) (lf 95118293082253)) (lf 3288719401) (lf 663629) (lf 2089087)) (node (node (lf 12147990677) (lf 105565330604086) (lf 12147990677) (lf 12147990677)) (lf 4228358203) (lf 68725718491165) (lf 3522841)) (node (node (lf 319523) (lf 2031723) (lf 319523) (lf 319523)) (lf 69823216672799) (lf 128108608413863) (lf 3244363))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (lf 483363) (lf 1679555) (lf 1859795)) (node (node (lf 113261375774854) (lf 1597475) (lf 113261375774854) (lf 113261375774854)) (lf 106114751733905) (lf 1728659) (lf 9445881521099733975230)) (node (node (lf 153933305774088) (lf 126456722931776) (lf 153933305774088) (lf 153933305774088)) (lf 68723570860085) (lf 9298167940976811278492) (lf 3506473)) (node (lf 88255274378863047984037892) (lf 1441187619047702576) (lf 136355080077480) (lf 3244381))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 14027432133) (lf 140754200477928)) (node (node (lf 10109185075051814354963) (lf 2031779) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 6863008549520194945170) (lf 14967038151) (lf 1157564758855778496)) (node (node (lf 1286173) (lf 2031683) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 15101321377) (lf 3506485)) (node (lf 1368103) (lf 1153027620096835744) (lf 7315497005) (lf 3424613))) (node (node (node (lf 2751668233) (lf 117658213859356) (lf 2751668233) (lf 2751668233)) (lf 7449468967) (lf 7449731087) (lf 68726792364093)) (node (node (lf 29139004465157) (lf 16644374568) (lf 29139004465157) (lf 29139004465157)) (lf 1499191) (lf 8255152219) (lf 3547567)) (node (node (lf 157232243359758) (lf 15033262176) (lf 157232243359758) (lf 157232243359758)) (lf 9298010295745849426076) (lf 130307766132933) (lf 3506497)) (node (lf 127004935774343) (lf 13758931077) (lf 69826438291503) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 5436399625) (lf 1007667)) (node (node (lf 112711552966797) (lf 2031646) (lf 112711552966797) (lf 112711552966797)) (lf 4362477613) (lf 6510223377) (lf 210015244730430)) (node (node (lf 100615582834823) (lf 125356540198966) (lf 100615582834823) (lf 100615582834823)) (lf 12685107355) (lf 139103322218715) (lf 3490079)) (node (node (lf 1368227) (lf 17046683755) (lf 1368227) (lf 1368227)) (lf 140200686117051) (lf 9076870068535266394278) (lf 3391821))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 1794255) (lf 17114800375)) (node (node (lf 10035389090457605750792) (lf 14362632278) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1466419) (lf 1728709) (lf 141304359002361)) (node (node (lf 720660063086346376) (lf 138551351017536) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723839311925) (lf 140202699579599) (lf 3244331)) (node (lf 125905692598437) (lf 106115691421857) (lf 876643) (lf 3318163))) (node (node (node (lf 13356032135) (lf 15771828248) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 15906480325) (lf 8389615675)) (node (node (lf 10403111059) (lf 17046986878) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125476) (lf 122609976533143) (lf 3195139)) (node (node (lf 33537050976269) (lf 17046683715) (lf 33537050976269) (lf 33537050976269)) (lf 106115557138605) (lf 9445746397716005126304) (lf 3424567)) (node (lf 56627600613383) (lf 680003) (lf 139104127590605) (lf 3408231))) (node (node (node (lf 84122371432581) (lf 10469859356) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 16040730831) (lf 14020088513050138345532)) (node (node (lf 99516071190675) (lf 105565196386356) (lf 99516071190675) (lf 99516071190675)) (lf 170428463505446) (lf 16846135515) (lf 3375377)) (node (node (lf 106113677893785) (lf 139653010145376) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956091) (lf 1062977070778040516) (lf 3227973)) (node (lf 127005875298439) (lf 1630279) (lf 131407143362735) (lf 3506545))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 6912794631) (lf 7449976881)) (node (node (lf 756683911430455428) (lf 286750) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452263) (lf 14966972559) (lf 141304224653501)) (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 855784546461073558) (lf 1810525) (lf 3227925)) (node (node (lf 123708011454617) (lf 138553766936676) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956079) (lf 1892455) (lf 3408201))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (lf 1044928033423917192) (lf 180325276221448) (lf 2056439)) (node (node (lf 1171471) (lf 12080021539) (lf 1171471) (lf 1171471)) (lf 91880723694654925561987088) (lf 123159329751244) (lf 141304358953199)) (node (node (lf 963870385950048390) (lf 138550679928886) (lf 963870385950048390) (lf 963870385950048390)) (lf 16845856923) (lf 16980386013) (lf 3211559)) (node (lf 55528357437477) (lf 140200551833775) (lf 136904835916005) (lf 3424599))) (node (node (node (lf 4764803079) (lf 92369177608216) (lf 4764803079) (lf 4764803079)) (lf 1053944579064430754) (lf 1679437) (lf 17114783959)) (node (node (lf 7674566190327676371080) (lf 15435874339) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 1613973) (lf 141304358772929)) (node (node (lf 50029725442067) (lf 15033983072) (lf 50029725442067) (lf 50029725442067)) (lf 68723570810925) (lf 193520556802128) (lf 3178801)) (node (lf 125905692565637) (lf 141300197728433) (lf 2056427) (lf 3490145))) (node (node (node (lf 2751537159) (lf 10469269532) (lf 2751537159) (lf 2751537159)) (lf 15906218125) (lf 8707854109071898083468) (lf 16980598971)) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (lf 103915996995733) (lf 2040033) (lf 3318163)) (node (node (lf 103914654638229) (lf 14362173526) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472861) (lf 8634112179769926238370) (lf 3277117)) (node (lf 88859811084653856798556166) (lf 1859779) (lf 1135037413930401964) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 127008023109831) (lf 202317522370608)) (node (node (lf 86321394720901) (lf 12214255646) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 663631) (lf 1153060609606779068)) (node (node (lf 12147957909) (lf 16644472884) (lf 12147957909) (lf 12147957909)) (lf 1107989974220062870) (lf 68725987057741) (lf 3424537)) (node (node (lf 1008911880453030032) (lf 16644882534) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 69823216705567) (lf 1612345298024710182) (lf 3539273))) (node (node (node (lf 9463472261) (lf 92368640737296) (lf 9463472261) (lf 9463472261)) (lf 876589) (lf 745539) (lf 2056419)) (node (node (lf 96216999387271) (lf 12885426211) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766697) (lf 5839151123) (lf 140204578824383)) (node (node (lf 18790686740) (lf 117660629778496) (lf 18790686740) (lf 18790686740)) (lf 35738222026781) (lf 14832738461) (lf 3408169)) (node (lf 55528894341157) (lf 35738356260913) (lf 136355080093924) (lf 3359067))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 7315497029) (lf 16577650871)) (node (node (lf 7674638256168252833928) (lf 1335403) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 22951944274) (lf 141303956119745)) (node (node (lf 120409073885339) (lf 15436636262) (lf 120409073885339) (lf 120409073885339)) (lf 95509714830349899919622172) (lf 193520556802128) (lf 3391797)) (node (lf 8412490009117514285188) (lf 1153027620231151776) (lf 7315693613) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 100066027552796) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 5436465167) (lf 2072701)) (node (node (lf 15944596496389) (lf 126455112319016) (lf 15944596496389) (lf 15944596496389)) (lf 99517749035156) (lf 136354475983000) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 139652339056726) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905906333) (lf 1603340847750594596) (lf 3408193)) (node (lf 127005338443943) (lf 6778560517) (lf 7449927727) (lf 3309935)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 1035941177349128326) (lf 202317387923504)) (node (node (lf 112710479126669) (lf 15435874334) (lf 112710479126669) (lf 112710479126669)) (lf 4362477615) (lf 5436448785) (lf 69827243663423)) (node (node (lf 12147925125) (lf 13087719478) (lf 12147925125) (lf 12147925125)) (lf 4094124083) (lf 12839366271999406604316) (lf 3277083)) (node (node (lf 417827) (lf 2031851) (lf 417827) (lf 417827)) (lf 96114251527134608856825886) (lf 127008828350631) (lf 3260747))) (node (node (node (lf 11074117765) (lf 126453501706256) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 1794253) (lf 1859763)) (node (node (lf 1187857) (lf 1335363) (lf 1187857) (lf 1187857)) (lf 864788446912544936) (lf 14430134419) (lf 9445881521099197104318)) (node (node (lf 10268893333) (lf 12885778496) (lf 10268893333) (lf 10268893333)) (lf 68723570860061) (lf 140202833862875) (lf 3522857)) (node (lf 88255274414891845003001860) (lf 175926223028272) (lf 1925227) (lf 3277149))) (node (node (node (lf 13355835527) (lf 125354526933016) (lf 13355835527) (lf 13355835527)) (lf 90673421238059478307602444) (lf 14832771277) (lf 2056315)) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 14967038103) (lf 1157563659344150720)) (node (node (lf 15944730714125) (lf 2031811) (lf 15944730714125) (lf 15944730714125)) (lf 103916399665309) (lf 17248821457) (lf 3522869)) (node (lf 30239724216359) (lf 1597507) (lf 68726792429645) (lf 3457381))) (node (node (node (lf 84122371432583) (lf 123155772080156) (lf 84122371432583) (lf 84122371432583)) (lf 7449600047) (lf 12322920481182758518798) (lf 1711436586065690716)) (node (node (lf 10182728842672787832836) (lf 138549740404776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1396149973036711974) (lf 6241869851) (lf 3383707)) (node (node (lf 157234323775514) (lf 15772418144) (lf 157234323775514) (lf 157234323775514)) (lf 1564735) (lf 130307766132901) (lf 3522881)) (node (lf 100617059360903) (lf 125907840311429) (lf 110621361574202983892762670) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 128104447385737) (lf 5436383241) (lf 811091)) (node (node (lf 774704907479523460) (lf 16912449566) (lf 774704907479523460) (lf 774704907479523460)) (lf 35737416572945) (lf 663569) (lf 210015244632126)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 16845873339) (lf 16980353243) (lf 3522847)) (node (node (lf 1466531) (lf 17047576702) (lf 1466531) (lf 1466531)) (lf 106115691372719) (lf 8781695141208057757862) (lf 3457357))) (node (node (node (lf 7231862348606289805445) (lf 85772107743256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433763) (lf 1925327) (lf 16712130791)) (node (node (lf 10035389090457605734408) (lf 15033172003) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3691421747) (lf 1728661) (lf 141304359002337)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 35738221912093) (lf 1008928926708973774) (lf 3260715)) (node (lf 99517145063557) (lf 141300197744829) (lf 1007723) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 16644243480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 13758931085) (lf 8523833435)) (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (lf 1387141674136125460) (lf 9076798001593970114710) (lf 3227907)) (node (node (lf 51129237020685) (lf 17047249022) (lf 51129237020685) (lf 51129237020685)) (lf 106115557138589) (lf 1859683) (lf 3473719)) (node (lf 30239724199943) (lf 811075) (lf 139104127590573) (lf 3424615))) (node (node (node (lf 92918464454789) (lf 15771861020) (lf 92918464454789) (lf 92918464454789)) (lf 11879702671) (lf 14966972615) (lf 1711436585126035516)) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036711974) (lf 14832853147) (lf 3522833)) (node (node (lf 106113677893777) (lf 126459138850916) (lf 106113677893777) (lf 106113677893777)) (lf 35738356211759) (lf 1062977070778040484) (lf 3293509)) (node (lf 6715398561535624495238) (lf 5839118407) (lf 140203773255855) (lf 3539313))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13324d3c3810765 0x102426649a98806 0x1a4429888809357 0xc3a4d6c32b0676) (w 0x1f0a183c3070c5a 0x26be387830f900e 0xb2418549b18a92 0x4440df82f29367)) (q (w 0x26de32c869c936b 0xe8c12349b9872a 0x186c34e49bb873a 0x1f4e40887d2937b) (w 0x1e8c26949bf8fea 0x270e38589c18dee 0x117c05049c58266 0x271e1af82ec8143))) (q (q (w 0x1e144e4c81d0f45 0xbea4e6c4d31397 0x1f843b0858f0c42 0x1ea43d586f10de6) (w 0x273e0ed86f189a6 0x20743ac49d18806 0xbe44eac70b13a7 0x203a4ebc2bf025e)) (q (w 0x276e3e089d99022 0x277e2a489dd8cee 0xbda4f0c5d70a1e 0x6d411b839303ae) (w 0x1b6c37087210e7a 0x1c8600486d90dbe 0x278e31686370b39 0x5ac0b9831d02a5)))) (q (q (q (w 0x27964e4870a863b 0x1c409989e7899e 0x1a7430e82f893d3 0x1bcc410876113d7) (w 0x27b63d387ab0dde 0xbe24f7c623099d 0x198c34549f1857e 0x27d640e881a93e7)) (q (w 0x19ec34e89f7901a 0x27643fa49f98cb2 0x27f6306867713f7 0xcec4ffc0f105bd) (w 0x1af44f94a018c46 0x1b2c36489309407 0x25ec367893c940b 0x15842c54a07940a))) (q (q (w 0x1f0440887189413 0x198c360868e8e33 0x2836408876e9417 0x283e36286bd1279) (w 0x283c4d286cb127d 0x284e331868e9423 0x1efa50ac3611415 0x286640d8a17903a)) (q (w 0x20043124a1b8a9a 0x201c3a848018dee 0x268c360893a8ea3 0x1ea250eca111342) (w 0x1d3250fc7e10ff6 0x285c3d14a2193a6 0x1f1a512c4cd1447 0x289e3ba87c78f92))))) (q (q (q (q (w 0x28ae1da8a298a9a 0x1a62516ca0d0e9d 0x28c62668a2f8c36 0x1a72519c6630d19) (w 0x20743b64a358706 0x28e635f8a12946f 0x91a51dc9d30ed9 0x43c4364a3d8372)) (q (w 0x290631682ec947f 0x153a521c2af048d 0xe620b1c1630e32 0xe6630e82c10d32) (w 0x1c6631e864112dd 0x1f6c522c81d0fe5 0x2926087890e948f 0x185a525ca3b076d))) (q (q (w 0x1efc2a64a4d937e 0x1d043de8798949f 0xbb2528c2370862 0x29560818a53859a) (w 0x28c252bc1030039 0x1a3a23ac47308ea 0x1bac3a14a3186c2 0x19241854743846e)) (q (w 0x296e4de84cc94b3 0x15c252ec2d10615 0xdb43474a5f8c42 0x298e333824694c3) (w 0x28fa532c377076d 0x289c1db4a3f8212 0x9641234a678a9a 0x29ae408874e94d3)))) (q (q (q (w 0x255e46a89570039 0x168a536c7c90ea9 0xc1a537c1f30c9a 0xe941234a7183d6) (w 0x28de51b881a874b 0x28b41dc4a73876e 0x18f435e865494eb 0x66c0ce822694ef)) (q (w 0x29ee2e4869294f3 0x1f4453ec81d0fb5 0x2a0632f869c94ff 0x2a0e31586390619) (w 0xc32542c6650a09 0x1d0411b4a878c92 0x1b9e12486e70e83 0x206a544c5271471))) (q (q (w 0x2a2e30a8a45948a 0x2982546c1f50451 0x4541764a8f8a56 0x12e40a685049523) (w 0xabc0dc822a829b 0x2a4e4de84ce8973 0x2a5637b87a31036 0x193c1864a978f7e)) (q (w 0x2a6e51d83b29533 0x2a7637b875905f5 0x204a3a8c7511025 0x1d4433d4a9f900e) (w 0x295e08b8a569543 0x6ac1508a7505c5 0x2a8e4fb867894eb 0xeca552c38305ed)))))) (q (q (q (q (q (w 0x28344074aa78eda 0x1d3c408872e941b 0x1cc440387709553 0x2ab622e85e69557) (w 0x1bcc41087ab14b5 0xbdc3ae87610dde 0x201c3d34a5b8706 0x1334558c821155f)) (q (w 0x18743118a351567 0xe241db4a5b94b6 0x2ade4038788956b 0x15342128ab98f86) (w 0x2af633186b09577 0x1d7641088070eb9 0x293a55fc69d05ee 0x26e44204ac1953a))) (q (q (w 0x2b0e52786f71036 0x1cf4562c8050dbd 0x126c5274ac78012 0xff4565c9c11593) (w 0x160413185e6959b 0x2b344294acf8afa 0x131c1794ad189c6 0x7042bf85810d0e)) (q (w 0x2b561b5824695a7 0xbcc31c86890991 0x201c3984ad785de 0x132256dc7f715b3) (w 0xd6456a4add8a0e 0x1e5256fc2ed15ab 0x2b162188009158a 0x151a570c7c70a99)))) (q (q (q (w 0x203c33d49dd93ba 0x276c33d4ae38dda 0x1d62573c54f15cb 0x2bae2a68ae9942e) (w 0xbba576c38105fe 0xfe45674a3d947a 0x2bc615f82dc95df 0xbba579c6190add)) (q (w 0xb2c1234af58592 0x2be61c183b695ef 0xbda57dc32b05d9 0xdbc1234afd857e) (w 0x286434e4aff86b6 0x2c0e1c4854d1603 0x392374c6eb0dd1 0x97455640e5859a))) (q (q (w 0x7042bf822b0b02 0x2ab607f801c8dd7 0x151a582c2cf0c75 0x2c1e4dc88250f8e) (w 0x1eaa584c9c91019 0x2c363b08b0b8f92 0x1a72529c0ff14a5 0x832587c3770cae)) (q (w 0xb3c1234b118356 0x19641ca8abe9627 0x2c5e24d854c962b 0xeca58cc9db0a9d) (w 0x2c762a48b1b944e 0xeca512ca250a91 0x2c8616f8b1f945a 0x1522591c49b0a9d))))) (q (q (q (q (w 0x288c2a44ae595ca 0x134a593c4d3164b 0x18fc32a4b29961a 0x91a596c5951657) (w 0x283433c4b2f8cd6 0x2cce19e83b91663 0x1d44e6c9cd0849 0x2cde1fe849b166b)) (q (w 0x134c59ccb0d05f5 0x1d44e24b3b857e 0x2cfe14883b8967b 0x1e325a0cb3d11bd) (w 0x1cd639a8b438f92 0xa8424d8213084a 0x2d1e3038678968b 0x4d438ac6f50e29))) (q (q (w 0xa842e58b329693 0x2d36250854c9697 0x1b7e37086df0011 0x1b86141827b0799) (w 0x2d125a7c9b10269 0x23b44998b4580ea 0x2d4e037813296a3 0x15225aac0750845)) (q (w 0x19da5abc6ef0f86 0x39c57d4b59889e 0x7e4589830a95f7 0xb241754b5b833a) (w 0xc3e187873096bb 0x1d8a39bc6f50e6d 0xb3400e4b5f8dea 0x2d8e17689b516c3)))) (q (q (q (w 0x23b25b2c1ef048d 0x126c2124b678b96 0x1d5a5b5c07516d3 0x2b1c11b47578dea) (w 0x2db655c854e958f 0x8da5b7c49b0841 0x188417b473d8e7a 0x2dce30d867696e3)) (q (w 0x10c25bac6190ad9 0xd4412347958f2a 0xda41ab824696ef 0x2d825b1cb6316f3) (w 0x2d8617982ed037e 0x28f25bdca0d0cfd 0x28f62e38633063e 0x1f143fcc7fb0ff1))) (q (q (w 0x153c5bfc61716fb 0x126c5b68b689703 0x1d3c408870c9707 0x2e1e3e98786970b) (w 0x1ffa5c4c2a11621 0x1bd63bb86170dea 0x2225c5c03b05d9 0x97c1764b8d8066)) (q (w 0x2e465258aa4971f 0x1c443c5c7fb0f15 0x38e07182d49727 0x28d25cacb930269) (w 0x206c5528b978c3a 0x15343df86f70eb2 0x2e6e04781729733 0x2e7603a8071105d))))))) (q (q (q (q (q (q (w 0x2e7e03a8b9516d1 0x1a725d0c5df0afd 0x27540994ba38c3a 0x1b6c36c8008974b) (w 0xbb401d8aac8db3 0x1b6e1648b7916ba 0x1cca556c0e10c75 0x2ea63888ba78ff6)) (q (w 0xafc5d5cb3909a1 0x2cbe2e38b2e975b 0x1b6e0ce81f90db5 0x2d8e0ce8b6303fd) (w 0xa7c1058b570e61 0x2c54449420b80de 0x24bc362896f053f 0xdc06488330416))) (q (q (w 0xaf416681a3003a 0x7540ce82ed05e6 0x24ca105c27b050a 0x1cc60d181ab0b02) (w 0x1dc4387c8070e1d 0xedc5abc12f162b 0x2ec61c082fc975f 0x10525d9c6630d65)) (q (w 0x2d144744bb587c6 0x2ee62718bb4976f 0xb825a2cb4511f1 0x2ef609a8bbb970a) (w 0x3cc5dfc06b0269 0x2f0e24d8aba9783 0x2f162a689c10f7d 0x2b345dbcbb7125d)))) (q (q (q (w 0x1b2c0ea83fd09c6 0x2f1e0f98ad1165a 0x248c49c8a5b12d1 0x1826304854c9793) (w 0x2462447c389111d 0x2f361fe8bcb9596 0x2f3e5e6849b1731 0x245447e8b3b125d)) (q (w 0xff45e384e3179e 0x2f1e59686cb03aa 0x2cec5e7c4e312dd 0x244c49481d507fa) (w 0x2f465968bc70d7a 0x28445e881f31689 0x2b440ea83fd178e 0x2f1e59686bd0cde))) (q (q (w 0x6740f78ad516c1 0x28444cf8b4517a3 0x1af433781d507fa 0xf8c0ce805d14ae) (w 0x7fc1648ade968b 0x2f145db4adf833a 0xff45dc849b081e 0x2f225e9c05d03aa)) (q (w 0x2f4c0f98bd109c6 0x1b2c5e38a57168a 0x6741fe83e3165a 0x2d16568805d03aa) (w 0xb3426480350039 0x96c177822b0c72 0x2f1e52b8b610372 0x18ec0df84b50039))))) (q (q (q (q (w 0x2f1c57b8a5705de 0x10f421f8b630a6a 0x28f427184150866 0x18fc0f981ef16c2) (w 0x17452b85970b2a 0x289257bc3e3033a 0x91c18f863b0956 0xbb4435825f0a26)) (q (w 0x7fc16486db15ea 0x67431f83fd07c6 0x1b6e479859700ba 0x1bdc4068b670cf1) (w 0x7432c87a30392 0x12ac25a88f9099a 0xff41f1863b0d76 0x1d845d8888a96c3))) (q (q (w 0x238c26987ab0de6 0xbbc5b0866d0d8a 0x23dc1f18a5707fa 0x1bce19588e111e6) (w 0x1bbc41089b91115 0x1aec47c84d30f4e 0x23dc1fe86f30c66 0xf8c20a847f087a)) (q (w 0x1522377c8e911c2 0x141c59246f38f7e 0x7401e84c909a6 0xbb41798639059a) (w 0x90414181f90dde 0xff427188e90db6 0x165c2cc81d50c7e 0xf8c0ce805d14ae)))) (q (q (q (w 0x151457b88f7165a 0x188c17d46db968a 0xfe42c046ef89a2 0x1eae59b896c8f4f) (w 0x224c24d8513160d 0x25ba592cb3710ea 0xff403a8b25138a 0x1aec369835f0f56)) (q (w 0x19541f1841508fe 0x2d142a286db0506 0x1742ca859915a2 0x188c2684b258c7e) (w 0x1d643d186ee966f 0x2d8603a81328eb3 0x1d6437b8b638e16 0x2c9433686c5176e))) (q (q (w 0x75431f83fd0caa 0x2d1457b8ad10b2a 0x10f412086db0a8a 0x17412183e3082a) (w 0x2c9459e8918964b 0x7e436d8ad107fa 0x1aec3694b2589c6 0x1954176863316cf)) (q (w 0x295c2cc85950c7e 0xa0c2a28b45033a 0x138c20a847f164a 0x2c9a5e3c05d07c6) (w 0x82c48c4bc987fa 0xf426485071792 0xb345c687ab003a 0x1b8417682f30c72)))))) (q (q (q (q (q (w 0x138c20a8479178e 0x295c56881f9164a 0x2bdc1f1819d00ba 0x82e36d8545168a) (w 0xee436dcb150265 0x2d9a592c0750f57 0x91c1a8831f0632 0x138c20a843f08fe)) (q (w 0x2bd432a82ed04be 0x2bdc10581ff0592 0x151431f83e314ae 0x16642ca805d033a) (w 0x3cc09a420b968a 0x2d9e0d58210882b 0x249a5c6ca9b15f9 0x2ed25e3c96d1676))) (q (q (w 0x2cec14f4bc980ba 0x2d142718bc7057e 0x33214fc3fd03aa 0xa7c5e64bc780c2) (w 0xff4269429f89c6 0xb7c30e867a97a3 0x1bb6376874f101e 0x2d23a7c40f1799)) (q (w 0x138c5e4480f850a 0x2e323a7c74f179b 0x172c5a84b8d867a 0xa442e4822b0afe) (w 0xee433c80610346 0x1db4406813305ba 0x1d6437b870b0e9a 0x2cba5a8c33d057e)))) (q (q (q (w 0x10c40f787990dce 0x250445d8967176e 0x2b94287850916a2 0xdfc1bc86bb0cae) (w 0x18fc1fe8b8d06ee 0x16642ca81d5033a 0x11a419e8ad10b2e 0x2f34369847f081e)) (q (w 0x16663a78b450a8a 0x1b9e3898a6d05bd 0x16642718b3b12d9 0x1d3c5a281d507fa) (w 0x1942878ac48b33 0x4bc099854f01e6 0x7541fe8b3a94db 0x2d16271892e958b))) (q (q (w 0x16663a78599158a 0x126c3ac8a170a9d 0xff45e6840f12de 0x1efc5364a1783aa) (w 0x12bc3ac86f70e16 0x103c4b78bad0936 0x285c2848bcd08d2 0x267456881d507fa)) (q (w 0x1b14508895d11b6 0xa7c3a78599075a 0x16665c98132853f 0x23a237bc07516d6) (w 0xff424d86f7178a 0xa7c0f98ad109c6 0x1d3e1c489b68def 0x2d9a50bc0750269))))) (q (q (q (q (w 0xb4431d4a6d80ea 0x2d044814ac5896a 0x82c56883fd0dee 0x2b2c48146f7881e) (w 0x1bdc0f9829f15a3 0x1954207820b07fa 0x1f2a105c5950c7e 0x2ee214fc0e71692)) (q (w 0x82e275805d0416 0x31a37bc9cb16d1 0x116c2534b4180fa 0x1cb25a4c0cd018a) (w 0x2c7c16e4b51903a 0x2e361a48ae4963f 0x18ea5dbc5cb0ced 0x19e25dcc327064a))) (q (q (w 0x151a5e6c5d3068e 0xa941da4bd39446 0x2dde1ae8b7697ab 0x183a5ebc25f06e5) (w 0xa545ecc699148a 0x15fc4b84bdb8be6 0x203433c85c90b96 0x24c419e8759103a)) (q (w 0x2f7648d8961120a 0xb7a5efc4e712f5 0x28ec17e4a219442 0x139c4be4a3b876e) (w 0x2f8e22e857e97c3 0x2f825f2c5c90c1d 0x1c440994be78416 0x1cce39987fb17d3)))) (q (q (q (w 0xa8403a8beb8426 0x13ac42a86c51262 0x2f9c361820b03aa 0x2d5c1dc4bed965a) (w 0x2fc61a183b897df 0xb7430d81a317b9 0x241419e82bf175a 0x1d6440e874d1262)) (q (w 0x75457b891b12c2 0x1b142cb859507fa 0x23ac0f986bd12f6 0x2cb45f386c317da) (w 0x1f422cbc4e30416 0xe2434e4759903a 0x2cb6310856e95ef 0x2e9417e4bad85c2))) (q (q (w 0x84c5d4813497bb 0x1d41094be780ea 0x6400a812497db 0x2fd620184d297e7) (w 0x2fde268861f0b15 0xf4c1e782ad16ed 0xf5415989ba97f3 0x9641754bfb879e)) (q (w 0x2ff612e868d0c66 0x4b25ffc49f0849 0x17ac34c4c0181ce 0x50c0a28a509807) (w 0x206e3ac881a980b 0x2082545ca8b0d31 0x8f41d54c07900e 0x15942d04c098472)))))))) (q (q (q (q (q (q (q (w 0x492605c63f0b4e 0x5ca606c00d0016 0x17ec1234c0f812a 0xa0412d82b89823) (w 0x1f52609c3d3079e 0x2e2c5ae4a9f953e 0x4844ab4b8b8592 0xf5412c82f2982b)) (q (w 0xd844cd8b76982f 0xd4c1b182469833 0x30761f485829837 0x8f416581cf05d5) (w 0x2e565ca8424983f 0x308602d805d0619 0x2d7406b803b12ad 0x180a611c2c905da))) (q (q (w 0x2e1c2114c258902 0x30a61308172984f 0x295a615c61f0b1d 0x15942ce4a5787c6) (w 0x30be40387f6985b 0x1852618c7df0c1e 0x30c42c64c338fe6 0x30d630e82fe9863)) (q (w 0x1fec410875f0d42 0x30de3ef87e1100e 0x306a61cc9bf0c1d 0x30ee1e983d5073e) (w 0xbba61ec6190b15 0x1d8c17f4c3f821e 0x209c2c687790c42 0x1d8e1ca89b9186e)))) (q (q (q (w 0x1a323eac8070fa9 0x301c3ef4c378b92 0x2a2a350c6a1180f 0x1ea42664a8b8cb2) (w 0x1f863fd87e09883 0x30123edcb510fb5 0x172c33c4b518152 0x31161fe85a49887)) (q (w 0xe8435985930611 0x312620f8572988f 0x2f5a3ebc7fb0fad 0x2f5e17782ed0632) (w 0x1692625c10f05d9 0x30bc3c44c4d80b6 0x127c21386170f13 0x9ec1e94c2f80e6))) (q (q (w 0x31460fc8308989f 0x1a4a629c39b048d 0xe841844c558a4e 0xfa42b84c578c92) (w 0x1d663ac87a298b3 0x16823d1c27d14d1 0xb2c3d14a6980a2 0x316e1ea82ed05e6)) (q (w 0x1e363e4878d0849 0x317633b89fb0c2d 0xbaa62fc0350b01 0xfa42134c618c6e) (w 0x319624f842698c7 0x1aca633c63705dd 0x1ba40044c698502 0x317632c8c5c8dd3))))) (q (q (q (q (w 0xc22635c073084d 0xc32627c39f189e 0x17ac3b14c6d83fa 0x31be18c83aa8ec7) (w 0xe924fcc38913f1 0x9041b943a5874e 0x31ce0e482ee98e3 0x1acc63ac2870611)) (q (w 0x31de3248663074e 0xb244d982830619 0x31ee51b869e98f3 0x109263ec5eb076a) (w 0x127c2f586150f12 0x32062b0858c98ff 0x26ca628c64d18a1 0x31e46374c838c9a))) (q (q (w 0x2e3c1774c6f9366 0x340058126971f 0x321e1c48c7c990b 0x32260ea8377060d) (w 0xed43bbc7790eed 0x32361bb83089917 0x185a647c27b060d 0xe944d94c91893e)) (q (w 0x325601b81729927 0x325e20185610b1d 0x2ac657b8ab1099d 0xbb215bc259056d) (w 0x324a637c2c918de 0x98c3494c938c92 0x326e15188289933 0x32761d086491365)))) (q (q (q (w 0x327e1648c7715a9 0x18ea650c2a3106d 0x16418440db81b6 0x3296603869e9947) (w 0x20a23efc8070fbd 0x67c61f4807893e 0xd5412348298336 0x9041ba4ca786ca)) (q (w 0xa045d94ca98472 0x18cc3594cab994e 0xe7c64783d2995b 0x32be4e58424991f) (w 0x1c7a658c25d0afd 0x2a8c4db471f8ef2 0x1d3c1c48a729547 0x32d631785829967))) (q (q (w 0x17043464cb78d16 0xf3c1768c5b0c66 0x189c35c4c5b86c2 0x9840e746b78d6e) (w 0xe405046b9806e 0x15602a880e8143 0xb5235cc19b0d71 0x171c33642d5833e)) (q (w 0x18062e186008cdb 0x159a20bc3e3082d 0xf841fd456787ce 0x7fe0ce81fe87f7) (w 0x802101c19d0405 0x170c3014201833a 0x17962e085e48c07 0x73a2f3c5c10bcd)))))) (q (q (q (q (q (w 0x66c0e541cf8336 0x7460cd81d08397 0x7320e9c19b03a5 0x190c4d941cd8336) (w 0x38e19280e2901f 0x1e8a192c6430ca9 0x170c61247a38336 0x271e08389c6984b)) (q (w 0x7922edc5b90bb5 0x6540f441e5832a 0x79e0ca81e683d3 0x10321f8c3d907e1) (w 0x64c0d9440d87b6 0x17de2dd85f68367 0x6d22b1c5bd0ac5 0x64c0db41b58326))) (q (q (w 0x2ff61b58bfc836f 0x307a5adc64d16b5 0x144c5c64245848a 0x307e1518c2e971b) (w 0x311a1e3c3c71955 0xafc1cc4c2f8c92 0x1c860c987208733 0x22372c6e50011)) (q (w 0x1b8c00446dd8dba 0x1b8e38080d48013 0x8da06ac70301a9 0x1cec11b47018e72) (w 0x8de39f82368e07 0x10c212bc74504ad 0x1e4c21847398f22 0x1cfe3cb84308e77)))) (q (q (q (w 0x10c23a2c7990861 0x1e7422944318f36 0x114e3cf84528f23 0x13e223bc7a108ed) (w 0x1ec427c47938f5e 0x1e5e3e6856289f3 0x18922b1c7cf0ac5 0x207438d46259006)) (q (w 0x1b8e40e86e28e37 0x1e4a23bc81d08ed 0x204412b4793903a 0x1e46408879084af) (w 0x189227cc81109f1 0x1fec22946259022 0x1c4e3e4871288a7 0x1bfa38ec7c90e39))) (q (q (w 0x1de406a46ff8ef2 0x1c06404870081ab 0x1b7239cc8090e71 0x202c38146dd9016) (w 0x1cee405873a8e07 0x1c8a383c8050e0d 0x20143944723900a 0x1de6402877c8e53)) (q (w 0x223bec8050f2d 0x1fb411b40098fda 0x1cfe3f6873e846f 0x1dfa37cc7bd0df1) (w 0x1ef43c1477f8f7a 0x1e5e3de87b88f07 0x1d12372c7bd0dc9 0x1dac37d47458f7a))))) (q (q (q (q (w 0x1d2e3b5874a8df7 0x7221dc43b0039 0xf8400e43e587ca 0x1dae45a801c87c3) (w 0x723ccc9530039 0xf8c00e43d787ae 0xf9e1f3801c87c7 0x7221ac4350039)) (q (w 0x239c00e44418882 0x1e764a5801c8f37 0x723cfc92d0039 0x257c00e47a192b6) (w 0x1ec64a1801c8f5f 0x723dcc9170039 0x214400e47bd929e 0x1f364a3801c8f93))) (q (q (w 0x723e7c9010039 0x6c222401d90e6 0x1fb645c84448037 0x1112008c0110889) (w 0x23443f64017802e 0x159e0d08566888b 0x1daa071c19f01c5 0x233c3cc476b8322)) (q (w 0xf5e45b83d68f33 0x158a1f3c1a107cd 0x6643be45638332 0x1e6e452879a8efb) (w 0x1e7a3cec8c50f39 0x23643d0479f9162 0x1ebe46e87ae8f43 0x1ee23d8c8bd0f61)))) (q (q (q (w 0x23243de47b9915a 0x1f2642287c88f7b 0x1f3a3e6c8c10f99 0x21a400e47cf9152) (w 0x1fb65ad8306803b 0x1baa1e3c3bb078d 0x6ac5d646eb8b5a 0x200e0d585728ff7)) (q (w 0x6a416182c1158d 0x255a402c2e305be 0x265c00880170036 0x1dbc3e9856e9013) (w 0x172c5a583b90c32 0x46c4ab480b8356 0x2cb416e4811823a 0x206440987570faa))) (q (q (w 0x20760d585cb0cf2 0x1682428c38105f1 0x22d60f988738c9a 0x209c45ccb5f05f1) (w 0x239e132868e91a3 0x9f415d49018bca 0x2e3c1b982ec8577 0xbba48bc6330cd6)) (q (w 0x250e0e0892d859a 0x32424a3c3a514b1 0xea24a5c2a50b96 0x198c55e86b50516) (w 0x12bc20286de929f 0x1e424a9c4cf09a6 0x14541f5808b092e 0x6fc177408b8bae))))))) (q (q (q (q (q (q (w 0x1a2a4adc2c9092f 0x50437149019202 0x5dc5a881788dc7 0x27c2055c1790156) (w 0x185a4afc2bf1442 0x1bc250821515b6 0x1f5c2b74a218546 0x207416e86190ea6)) (q (w 0xf4a563c5cb0356 0x329c1e38b4b8746 0x2d462e489ac878f 0xf3c15682b318a5) (w 0xe7c1e94b5b87aa 0x2d6c65382ad175b 0x314e298868e988f 0x202a1e3c3c7079d))) (q (q (w 0x2b1a405c2a1067a 0xbaa40ec81d0c3a 0x9141658ac78076 0x2ff413e8247048b) (w 0x2ff662d83d5079e 0x1dcc3fc849b0c2d 0x316e15085cb0772 0x324617986b902e5)) (q (w 0x27642b786190ced 0x126c2134cab8fa6 0x2db65b684269973 0x118465dc2630bc9) (w 0x1a3434782eb197b 0x298a65fc6270c5a 0x298e349868f04ba 0x183a660c6630d69)))) (q (q (q (w 0xd845fe4cc38bd2 0xec13181ce97fb 0x1a3c31982eb05da 0x9141764cc58d26) (w 0xab412342458596 0xddc1e54cc78566 0x124424c84309993 0x333632f86989997)) (q (w 0x1832667c6330d21 0x3bc09a4cd18b9a 0x335615083b899a7 0x335e2dc85bb0c1d) (w 0x33660ca81930419 0x20e266dc7150ffd 0x337646a8997198e 0x153266fc7150265))) (q (q (w 0x1f9c2ed4ce18f96 0x28642a447e78e8a 0x339616382f899c7 0x1792673c50714f5) (w 0x14ec4044ce988c2 0x33b631182f899d7 0x1c22677c6670d1d 0x142c2a447098012)) (q (w 0x33ce073812e99e3 0x227267ac3950d3d 0x1d466f4cf7872a 0x33ee57087fc99f3) (w 0x202267ec4610d1d 0x28cc34784610a3e 0xe2444e4cff8cc6 0x340e07486e49a03))))) (q (q (q (q (w 0x34162b085eb0b15 0x4400b801b0f3d 0x34260ec82fa9a0f 0x1a72685c6c11981) (w 0x15bc461438f871e 0x20aa686c1930332 0x1c7c0bb482b82fe 0x2d7c4fa89ea9a1f)) (q (w 0x15b24f5c7cb0f7e 0xf7c4a489590b96 0x19e44cc494987b2 0x310a688c5b90b7e) (w 0x1d941a64d138cb2 0xe5c11b8768869b 0xe41fd4397862a 0x5cc3b2c4c908be))) (q (q (w 0x197433d4d15822a 0x1aea68cc3371a2f 0x48c60a4d1b8c8e 0x9b4137869a982b) (w 0x347e3608a329a3b 0x9b41358c351a39 0x348616482ec986b 0xbf2691c5bd0add)) (q (w 0x842692c26d04d6 0x345a693c1950326 0x1c2407c4d298662 0x34ae1b08d208e13) (w 0x2d72696c0750421 0x3a428c4d2f86c2 0x1e5439f86df0f6e 0xbc4319868e9a63)))) (q (q (q (w 0x16fc2dd86989a67 0xdf4330869c9a6b 0x34e6228856c9a6f 0x109269dc4b10991) (w 0x11b434c4d3d80ea 0x16e46914d3f8a9a 0x176412686789a47 0x350e5ba86789a83)) (q (w 0xf826a2c48d0849 0x2bcc6a04d47807a 0x18c0994d418bb2 0x352e01482109a93) (w 0x4400d80170f39 0x26ce32789b29a9b 0x8526a7c1170f41 0x30625d4c1351752))) (q (q (w 0x132260cc36111b2 0x351a6a8c4b1022a 0x24e46834d478336 0x354e330869a9a0f) (w 0x1d026aac9af0265 0x1ec26abc2930532 0x25a400d8011002e 0x356e1cf83cc9ab3)) (q (w 0x2ae62a68ab9084d 0x35763b689f50d39 0x152467cccf90f95 0xedc55582129abf) (w 0xe045af82fc9ac3 0x1ddc1d94d638f96 0x359e25884de9acb 0xcbc6aecd5d0765)))))) (q (q (q (q (q (w 0x1c546008d3a9ad3 0x153455c87cb07d2 0x34de69b8a509803 0x35ae38787710765) (w 0xeda58acb150269 0x148c4044c7b98f6 0x199c3484d6d8a66 0x27d45cb82f89adf)) (q (w 0x1f6c1094b9793a6 0x1c443c584269ae3 0x35d6099849d1ae7 0x9342b786190cf9) (w 0x27643e9824f0496 0x35e620785a49aef 0x35ee1af81151a41 0x8526bec52d1011))) (q (q (w 0x17a434c4d7f974e 0xcac1bb83cc9b03 0x36163ae89b89b07 0x73a671cce3136d) (w 0x108a6c3cb5d1716 0x441fd4d8987d2 0x36365af87e49b17 0x1a7a598cb310765)) (q (w 0xe045ee4d8f904e 0x3646513854897bb 0x15840ed8d710b1d 0x364e35e8a329ae3) (w 0x183a6cac6db076d 0x172c30b4d978bee 0x366e6aa854c9b33 0x15226cec4810d75)))) (q (q (q (w 0x1ac44cf4d9f8a26 0x66c1754da18b8e 0x170c6d04da3833e 0x369631982ee9b43) (w 0x15326d3c3fd09bd 0x36a609a89af935e 0x36ae08a81170039 0xbe26d6c35f05e5)) (q (w 0x18746d7c76d13a6 0x2df42a54db18766 0x36ce32d867696fb 0xee25bdcb7b0771) (w 0x40c6d54a0d941a 0x2e5e1c18b969b57 0x16842cd828703fd 0x159e2e2856683ff))) (q (q (w 0xe0c5cb876d076d 0x2b1e56382ec9b6b 0x364a6dbc28b0c01 0xcac61b4db999fa) (w 0x152450c8698986f 0x196434c4dbb8bd6 0x36fe04b81729b7b 0x224a6e0c49b1b35)) (q (w 0x327c6c34bdd97ba 0x4545bc82ec9b0f 0x370603a8dc09b87 0x2d72548c32b1521) (w 0x327c6c3868d04c6 0x17da6c3c6bd0cc6 0x11f43014dc583b6 0x372626282f29b8f))))) (q (q (q (q (w 0x4ca6e5c5071abd 0xe0444e4dcd80ca 0xfac2eb856c9b9f 0x374622e83fa8baf) (w 0x109c21080650819 0x37561c081789ba7 0x375e1bf81e105ed 0x1d0437281e305f5)) (q (w 0x376e0f583089bb3 0x166c6eec5970b39 0x19e26efc63d0d2a 0x13745da4de1867a) (w 0x54a26ec05b08fe 0x144c4ef4de381ba 0x379e2bd84c89bcb 0x32c066802f0149))) (q (q (w 0x17ac32c89fc9bd3 0x17ac32c8bd89bd7 0x26ec1ae8c1697b3 0x19245d94c178d8e) (w 0xe8432483c69bdb 0x31b63268c6c878f 0x31fa6f7c5cb1a85 0x13c5344c7f8806)) (q (w 0x37c62018aba94d3 0x133a6f7c33d1bdd 0x288c2674df38c36 0x2f126fac5491447) (w 0x19645c64df787fe 0xf1e36083c6971b 0x185a6fcc6c11765 0x10042c54dfb8942)))) (q (q (q (w 0x17ac34f4dfd8bda 0x1852700c3891bff 0x15e40e74b7d96fa 0x186c6fa4e03807a) (w 0x2c6433f4e0595ca 0x381e5c781ce9633 0x177c3484e0985de 0x17cc3308a509c17)) (q (w 0x133434f869d08e2 0x26a2706c9c913ea 0x82c2ce4c2b9856 0x27242674e0f8b36) (w 0x169c2b2857c9c23 0x31d270ac5c91c27 0x40c3cd4c758516 0x7f46054e17822e))) (q (q (w 0x190c651880e9c33 0x327c3474ca38592 0x384270dc6630d7a 0x2c0c3df8e1d8c36) (w 0x138c4744b038a9a 0x17ec6568c569c3f 0x1641004e2183f2 0xd9c2988a0a9c47)) (q (w 0x389e148860e9c4b 0x383a580cb010a91 0x38a631f85a70aca 0x38ae31f85a70ca9) (w 0xf32716c9530f29 0x11d423b4e2f84ba 0x27d44e485f107fe 0x11de50f858a88eb))))))))) (q (q (q (q (q (q (q (q (w 0x331c1ea4e3189a6 0x287c2c74e3382fe 0x38d618481d509a6 0x300c522ca450c19) (w 0x18f46604e378bd6 0x1ad463a8b2e9c73 0x1ad271dc3a50d6e 0x1c463f4e3d8d8a)) (q (w 0x39060388c649c7f 0x2fde4e48a7d17ed 0x390e5ae839b0f45 0x5da722c7850849) (w 0x1c45ff4e4782b6 0x311e0c48c469c93 0x37d2725c5610add 0x393e2848e4d895a))) (q (q (w 0x394659189db0cfd 0xbda729c50f0ba2 0x18ea72ac195032e 0xe540bb4e578aca) (w 0x39664dc88270e3e 0xbcc17682cd1a8d 0x396e078812e9a8f 0x27b26a3cd470991)) (q (w 0xf6c5b74e5d8706 0x38a272fc78b07b2 0xf6c2684e618bd2 0x14e435b4e6387ba) (w 0x399e13181ca9ccb 0x1a3a734c3670d25 0x7041794e6b86ce 0x39be29886909cdb)))) (q (q (q (w 0x177c33183650d19 0x39ce27189409ce3 0x279626889e5025d 0x39d61c089eb0a91) (w 0x255271cc6bd1c71 0x1f5c2b84e7789d6 0x36bc1d94e798ea6 0x39ee32c8a349b5f)) (q (w 0x27c273ec78b0845 0x60c2ae4e7f872a 0x3a0e28081529d03 0xeda742c45d0bc9) (w 0x1c743b04e878702 0x21441c081771d13 0x3a360fa85a09d17 0x1832747c0751575))) (q (q (w 0x72a748c56d137e 0x397c6204e938bc2 0x139c4a283dd07b6 0x2e1c4a44c419282) (w 0xf661ec83db0842 0x25263d4878b16dd 0x4ca620c4e31881 0x36dc35a4e5f80e2)) (q (w 0x3a5631e8db78d62 0x8a274bc2bf05bd 0x2d7c4284e9980f6 0x5dc74482f89d37) (w 0x310662089549d3b 0x160274fc2670bcd 0x1b345184ea18aca 0xafc1c182f89d47))))) (q (q (q (q (w 0xa9424f86149d4b 0x3aa613285e69d4f 0x1852755cab70ee1 0x1fe43094ead8542) (w 0x3ac619e82dc9d5f 0x163a759cab70841 0x2d7c6c74eb594fa 0x3ade50d869e9b1f)) (q (w 0xbba52dc1db14b5 0x15f275cc581098e 0x3aee31a85811cce 0x89a75ec5291471) (w 0x193c1884ebf83e6 0x3b0e1d083069d83 0x149c762c6bf13e5 0x3b260f9830c9d8f))) (q (q (w 0x28ca765c10f1a55 0x3f41774e2f9c5e 0x1ca40f44ecd8382 0x3b4613081ca9d9f) (w 0x1602769c1c115e9 0xcf41d94ed5898e 0x3b664f782fa9daf 0x290a76dc2810c05)) (q (w 0x19341844a438552 0x3b7e322859a9dbb 0x2942582c64d1609 0x72a770c38d0726) (w 0x9d40f24ee3807a 0x22d2772c58b0b1e 0x4541774ee78aca 0x15dc5ae4ee98592)))) (q (q (q (w 0xc943318c9f0d1a 0x5c00d87c89dd7 0x392776c85d0022 0x37b2072c4b50206) (w 0x27bc17c4ded874a 0x91a777c9c913a6 0x1a3c34582650632 0xec01882209de3)) (q (w 0x3bd60858b8e9de7 0x3b9a77bc5e10b05 0x34240da4ee78b52 0x1d0439e86e50e46) (w 0x3bee129867e9df3 0xa3614684890c01 0x29ac1a38efb05b9 0x18cc6274efb93b2))) (q (q (w 0x3bfe1c18a929dfb 0x22fa780c5cb0add 0x65c7584f0389ce 0x2aac66c4eb18326) (w 0x134a555c2a1076e 0x3c162018c97143e 0x199c1318d5b048d 0x1a3c3498cc5043a)) (q (w 0xd8432a8d2f098a 0x23340c88d2b0d96 0x2e9c6934f078c86 0x349e03a81330e22) (w 0x3c26289834315c9 0xddc46381f30611 0x1efc4fa869d1806 0x349c451849b0a9a)))))) (q (q (q (q (q (w 0x1532785c6430592 0x3c2c30d849b1446 0x186c57b88869447 0x3c2e4e489f5099e) (w 0x2e2c17680d70ed5 0x328c18481eb15aa 0xb244668191101e 0x2ec1da4f0d8c86)) (q (w 0x2b6056814b02b6 0x1c7c443817902ee 0x10c43d687170df6 0x2a0423684cf0e7e) (w 0x1c002869f137a 0x232c45982350462 0x112c3b68f0d06ee 0x3c2c3df85490a9a))) (q (q (w 0x1c5c37d80ac8177 0x11bc27b873f0862 0x142a685490896 0x22cc11a8231000e) (w 0x1f1c0bc81771196 0x209c41287770e3e 0x1e779895a800b 0x230c056cf05118d)) (q (w 0x8a445d85ad0b56 0x8c60ca804d0246 0x8d60ca85ab0159 0x1b2445f80050175) (w 0x1632182350caa 0x35c4a188bb1186 0x1c118876b0242 0x1c55588a2800f)))) (q (q (q (w 0xe9c457888711b6 0xe7c63c828304fa 0x912003c3770c86 0xddc1d683ab000a) (w 0x48c45d88871186 0xb2417680d70ed6 0x23340038ad51716 0x22ba002c6950322)) (q (w 0x361a002c0051e0e 0x2b5417583a50372 0xb240c888cd000e 0x159c19180da8177) (w 0x7c40f982470ed6 0xb2446681910372 0x370478140db8c86 0x36c451810f1086))) (q (q (w 0x190c46d8005061a 0x2b541768b8b05d6 0xb240c888cd000e 0x2aac45740058176) (w 0x70412388a30736 0x2b541758005038a 0x23340c88377000e 0x45c3b540058592)) (q (w 0x203c65180d7000f 0x321c44340bb800a 0x22bc0fc82a1118e 0xbb46958adf0656) (w 0xc2465188cd0176 0x190c78688a30592 0x1af477540bb800a 0x23340c880bb11b6))))) (q (q (q (q (w 0xeae69388a28177 0x22ea237c0051e1a 0x1bee0ca811f1e0a 0x1bec237c46f1085) (w 0x203c56f81f9118e 0x230c16483091946 0x1478688cd0176 0x4dc23740bb8c86)) (q (w 0x16002880f0176 0x8c205dcd6b025d 0x2ea118c059043a 0x454433834301ce) (w 0x328c1bb800511ae 0x38d2003c0d7000e 0x288c20188db074a 0x23340c884e31176))) (q (q (w 0x22fc5c786430332 0x11be00382c909ce 0x169c4618c5b1145 0xc9423788c70b56) (w 0xbb419584e7117e 0x1c00288d70592 0xc241d286d288df 0x190c46681910432)) (q (w 0x4ca1d5c3ad0756 0x1dc4114870f00c2 0xddc18c83b30f46 0x190c16488cd0612) (w 0x159c55646fb8656 0x7ac0f9876b147a 0x3b4c0df86fb00b2 0x190c0c88d271146)))) (q (q (q (w 0xbb4273846f0756 0x140038af5171e 0x100c4e240078592 0x8a2237c0750757) (w 0x13402c82311c86 0xbac06b876b1946 0xb244668b8b05da 0x2ddc1cf8dda8463)) (q (w 0x22bc69388a30462 0xb244668191000e 0x3ad43b640078c86 0x138c45d83b30806) (w 0x7f44638199032a 0x2f5c08181170ed6 0xcac5bb8b79115e 0x31e400288cd0322))) (q (q (w 0xddc32182c9061a 0x36a118c007101e 0xddc55540db8382 0xbac18680db1146) (w 0xb2411882ed1716 0x1c407864318f2 0x1bee27188ba81b7 0x34343e889f5136d)) (q (w 0x71464e88db06ee 0x36c457839b048e 0x1c63c8191101e 0x8c417588cd0c86) (w 0x172c00288d70592 0xe6c12381c51186 0xb241758c790322 0x203c321800511ae))))))) (q (q (q (q (q (q (w 0x22bc4668231000e 0x13ac421400581b6 0x163a002c005000f 0x36e0cc81950806) (w 0x231c2d38f011185 0x2a7c33b419181b6 0x8c646185cb1a1a 0x1dae0c981951a59)) (q (w 0x234a24bc117092d 0x31642644005800a 0x7c406e81249167 0x26f2194c3090652) (w 0x7e461648cb93ea 0x256e51784ce9287 0xbba511c2a119b1 0x139c4694a2f8c72))) (q (q (w 0x65431f80ac947b 0x2b411a8654815b 0x18a43168eb8815b 0x230c2d681c10caa) (w 0x34b2056c6fb015a 0x65417d875f174e 0x2b44518193032e 0x5e211ac0051156)) (q (w 0x614443882d0172 0xd841e683d506ee 0xa8445740b98522 0x1c741088cd90172) (w 0x6543af8761174e 0x210c05688a30326 0x65c0ca82fb046a 0x2b646980051156)))) (q (q (q (w 0x2e605686bd11a5 0x234a11ac76b1145 0x17ac2c6471d8d96 0x654552875f0fc2) (w 0x1c744578199032e 0x6546c78aa48e3b 0x1b2c4578383032e 0x221e00288ab015a)) (q (w 0xe0c0cb81951721 0x343430380051156 0x38a405686cb115e 0x28f445f88870bd2) (w 0x1f645af8e54910f 0x1b2c4578383110e 0x234c05680051156 0x2e446d871d118e))) (q (q (w 0x2b605680051156 0x195205ccca50b19 0x64238ec63d0d86 0x1d6c3af87d30fc2) (w 0xbea0c8c1990326 0x22ac443c197032a 0x235c0c88a3d800a 0x64627188bb015a)) (q (w 0x15bc3ec8b5f1479 0x235c0c981990b96 0x19646014a3d815a 0x18fc46d88c7153f) (w 0x319c3754aa58c7a 0x4bc09980e700c2 0x233444387610e26 0x1445581c1015a))))) (q (q (q (q (w 0x300c73088c68dd7 0x1bac42148878d32 0x1bae51e88c309d6 0x209c466cb5f05f5) (w 0x144558197032a 0x2aae3628654800b 0x1ffc556c49b0c29 0x22bc1508a230e6e)) (q (w 0x6446de88db1556 0x1455286eb1146 0x2b446b84e7117e 0x1cb453e80da9723) (w 0x236c55588af1446 0x1bac45181910bd6 0x138c45d8005154a 0x165c880ad11ae))) (q (q (w 0x231c7148a3d1185 0x22fc5c885e9000a 0x144c2a7400589ce 0x1600288d2815b) (w 0x2ed20c8c49d1575 0x22ee2ce86eb8902 0x221a511c4eb11a5 0x8c611885471432)) (q (w 0x1fe451ec5e90c19 0x221c46388231c52 0x8c433a8d0d1c6e 0x1b14118c8db0936) (w 0x1c46aa8b4c954b 0x20b60bf882d1723 0x20b41e783a10461 0x139c45f8aa50656)))) (q (q (q (w 0xb8416e80f110ce 0x229c3e98a6b0326 0x3432416c197000a 0x2a962d688c30b96) (w 0x30b60028eb1114d 0x29ac616882d115d 0x316e45d88b4905b 0x288c421882d11a5)) (q (w 0x1b1411888be905b 0x228c552865509ce 0x36c463863f0ed6 0x1d7c3f08ba711a6) (w 0xb740cb819505f6 0x30b4457882d1156 0x64c0cb8a231086 0x1f4c5358005114e))) (q (q (w 0x20b65358c2c8463 0x34344d485a7118d 0xb7439686711392 0x65c27588430ed6) (w 0x186c00288a70326 0x1cb2338caa51146 0x19c432a476b953a 0x18f441688af0d8a)) (q (w 0x29ac3e9865911b6 0x1532118c23111a6 0x139c45f849b0f82 0xc22118c8d30462) (w 0xcac53d4671859e 0x119413385e4905b 0x231c2018b3a9447 0x1954321863f1156)))))) (q (q (q (q (q (w 0x29ee00288a7032a 0x2a9611888d70d96 0x39bc59dc6310991 0x39c433c8670a62) (w 0xfa42e4832b0676 0x15c42b782dd05c2 0x229c0cc8193032e 0x1f4c3e58757000a)) (q (w 0xff42664c2d8f82 0x230c4438ee70c36 0x22bc06d88c7185a 0x29ec35e88db154a) (w 0x139c45f823111ae 0x1efc4fa8a7d1392 0x22ac3e58737046a 0x65424d8b990a9a))) (q (q (w 0x235c53d86bd11b6 0x22fc55288af0462 0x210a003c00709ce 0x219a06dc4eb1a4e) (w 0x3c419585c907d2 0xb74686857101ce 0x1f743ab87d305c2 0x230c4638c970fca)) (q (w 0x65c0ca85ad0b56 0x1445381990326 0x16003823111ae 0x210c00280db1145) (w 0xe241d9400589d6 0x36e2258518800f 0x11ac0c9c61b0999 0x19344a141959a7e)))) (q (q (q (w 0x1600288d2832f 0x66632483a11bf1 0x1ad2002c0050df5 0x117c1fd42318cae) (w 0x1bee6038c02846b 0x213a002c00511a5 0xf7c2b148439cee 0xf7e1ef877c8ac7)) (q (w 0x39c23bec4651d3d 0x18f4555484f8d82 0x221e31f8e0e90cf 0x395a451c63d1c79) (w 0x198c48b48a78c7e 0x22be3318db89157 0x38823f3c5b90fcd 0x1b3462348bf8c9a))) (q (q (w 0x231e1258d409187 0x168a469c6491c75 0x3b322cfc59f0c52 0x1af445745a3859a) (w 0x22fe1d388be915f 0x340a23ac48f08e9 0x379a46bc00501de 0x1a3c3498d330c62)) (q (w 0x236e08a836d0a62 0x18c4264803d1ba1 0xdb45308d330d26 0x5ca48bc531022a) (w 0x298634989439446 0x23360ed82bf1199 0x29ee0ed82bf0ed5 0x23343ec841b0ae1))))) (q (q (q (q (w 0x76c2c78a7b0422 0xb822c7c1ab0ac2 0x1afc55e48cd8362 0x274c4e48ed894f7) (w 0x2aae25784d0954b 0x39e41704b998806 0xc5418b82f6985b 0x2dc65b8858c85ef)) (q (w 0x311e24d85cb1631 0x15842c5c4030b15 0x33664c18d4c994b 0x340e33186490c75) (w 0x343603d81f1044d 0x349e5918cab0f81 0x17342b64d2d8b96 0xbea69fc61f07d6))) (q (q (w 0xb1c17d4d419b1a 0x43c7038c3e9a9b 0xfc23180a29aab 0x7bc2d740a38986) (w 0x36e64cb8b769ad7 0x28c26483f91ad6 0x6141e282210456 0xd7c1ae8081001e)) (q (w 0x18e408781bf05e6 0x3212051c4eb092e 0x28c09e84970592 0x28e087808109ca) (w 0x11041f085350991 0xfec2644d6b886a 0x379e4cb8a429bb7 0x126c2e585131631)))) (q (q (q (w 0x268444089851c0f 0xd7c1b0832b09d6 0x1646f382209c1f 0xbbc0cf86391ad6) (w 0x4ec70785a30382 0xd8427580a3021e 0x36e2710c35f06a2 0x4f41e2822103da)) (q (w 0x67c31c8d6b00f6 0x43c2d181c105de 0xd7c1b084eb0146 0x13ec6ed45a39c42) (w 0x383a6b5c53f086e 0x17ec2cf45a38b46 0x1a9c351863a9b73 0x13ac74c89568d4f))) (q (q (w 0xaa408782ed059a 0x13ac0f689569c1f 0x388608782ed059a 0x1ba271ac5fb0d75) (w 0x34fc218857107de 0x37dc30f84ad095e 0x25ac24d8041099e 0x210c4ca8957130a)) (q (w 0x27243e087d30252 0x37de00285490f7e 0xf2c093828b1899 0x38d43684127827a) (w 0x117421986911ad6 0x37dc28384c907f6 0x87c2d781270786 0x28c1548e211c1e)))))))) (q (q (q (q (q (q (q (w 0x348473684eb09ca 0x18e431b86330c5a 0xbcc0d182ed059a 0x91a093c10f0b46) (w 0xb2c6d18127132e 0x168c17981b905da 0xf52093c4eb021e 0x144c4d04c4d9bce)) (q (w 0x37dc2838a311102 0x39b40518c4d02fa 0xb2c16686331b46 0x168c17981a305da) (w 0x49c27284eb021e 0x49e1ca8a928147 0x310a2d1c1c112e1 0x28c4bc4af395e6))) (q (q (w 0x170c60840a389d6 0x2af2608c6450b4a 0x9d430a4c4d8d7a 0x1f4c3fd4d6b84d6) (w 0x185412787e69bcf 0x286c60147e78c1a 0x113c2e78a509bef 0x113e00285710ade)) (q (w 0x1322645cc8b1031 0x112c2a44e0f8c6a 0x146024e218a9a 0x20160028804980b) (w 0x2236cc0050db1 0x1436e4009800a 0x1ba600286e88dbb 0x1b9236fc0050dbd)))) (q (q (q (w 0x143a046e5800a 0x2ae00280aa8e83 0x1cf23a1c0050e85 0x14380473d800a) (w 0x1c0e00287028e03 0x254a11bc005046d 0x1469b4953800a 0x29460028a509a6f)) (q (w 0x34c26abc0051aad 0x143844d31800a 0xe5e00283968e13 0x38326ecc0051bb1) (w 0x147164e0d800a 0x38d60028ee09c5b 0x14fa002c0051df1 0x12345284e3b89f6))) (q (q (w 0x217c272896a9c7b 0x138c27588529cab 0x247a738ce551cdb 0xfac2b64e778c7e) (w 0x3ec08289569cf3 0xe245d18b2081f7 0x1b9439581e69d33 0x1cfe39f87b69d3f)) (q (w 0x28b416e47b781b6 0x36c0ac8176945b 0x388423687390f66 0x1c6c2dd85490a9a) (w 0x36e3ba87c70eda 0x26dc34f83b312aa 0x56674c83891502 0x36c4e48e631ce5))))) (q (q (q (q (w 0x3a640ac83b30eda 0xe2434f89b71502 0x5664f1830c81b7 0x15940f985a90b39) (w 0x1c6e6b2882688db 0x5c206dc38901b6 0x17ac05c4d6582a6 0x1b9439240b98ac2)) (q (w 0x18f449441b5836a 0x792739c3250caa 0x313274cc73d0e52 0x18fc4c94c4d8c7a) (w 0x5c3e64eb18c7a 0x1f364bb801b0022 0x355a75ac6e90861 0x3ae61d983b906f2))) (q (q (w 0x3b3627d84851dd9 0x3302769c63d10bd 0x11843608df91d9a 0x3b4c1b08d1f142a) (w 0x98c6e48a149d9b 0x21744228ecd1376 0x212a6e4c3611a3e 0x3b361bb83a113e2)) (q (w 0x88a769c1ab05c1 0x5ca770c2290066 0x2d92775c26704ca 0x3bce2cf8b65833a) (w 0x145a613cc270ad9 0x6d277cc7390f66 0x6d616e82df0052 0x2c4a0e3c1c70b09)))) (q (q (q (w 0xc1c1858b1383d6 0x2c4c4a34f038c86 0x42c6394b13860e 0x3c2e1d286ba9e0f) (w 0x1322764c64d1d91 0x7546224f0d822e 0x3c46273853e9e1f 0x3c4e2e085c70d19)) (q (w 0x2ed278ac64d08d9 0x12fc31d4f1780a2 0x167402e859a9e33 0x10fc29f8da080bb) (w 0x76c57e4da18886 0x3c6e2718d5895fb 0x2fb439689d305f9 0x30760d18c1c9e3b))) (q (q (w 0x25da78fc5d314a1 0x18842c54f2189ce 0x3c9631e86b29e47 0x1b147924f27933e) (w 0xc24711830a9e4b 0x10fc2218f1a9c47 0x306478944398872 0x2172121c2431336)) (q (w 0x1c4c72d444389d6 0x3ca62d886549e37 0x1082795c52712ed 0x2aa416e4f2d8806) (w 0x2aa60d582bf042a 0x318a797c6450d65 0x2f442d24c6380ea 0x3b8c2be4f318c9a)))))) (q (q (q (q (q (w 0xf7c3124f338afe 0x3cde1fc85829e6b 0x226a79cc6451bf1 0x39742694f3b8712) (w 0x3cfe1648c3e9e7b 0x13426aac2c91aa9 0x3cec49c4ced99da 0xcb419c87429e77)) (q (w 0x27d44de89a89e83 0x1d46b04f439392 0x3d161a08a509ac3 0x2e02615c4031855) (w 0x1c8c39e4f478a26 0x47c18341b38366 0x3d2631682ea8e47 0x30aa7a5c0750429))) (q (q (w 0x1fc2615c9c914fa 0x17bc5284f4d8e86 0x3d4616d83b89e9f 0x6ac7258a7f0b1d) (w 0x2a6e54d89f08b1f 0x171c1bb83831e4d 0x1c2c0974f278b86 0x25a420185eb17ee)) (q (w 0x18f432080f1133e 0x2cac32a887f131a 0x90c7898367121a 0x2abc5fa42439336) (w 0x25a42f58dbd1042 0x195431e8641133e 0x1714443898d1ea7 0x13ac42e82430b86)))) (q (q (q (w 0x141c58e42439e42 0x3c4c345832b1eab 0x24e479385c10b8e 0x3d4c4cd42438486) (w 0x1714443898d0486 0x248a121cf210b86 0x2c5a121c243064a 0x3c9e6de88250f8e)) (q (w 0x1b2c4cd8f538bd6 0x221c4c686c5133e 0x1b3c4bb85c50b86 0x29f42c54f578486) (w 0x15346fb87bf0c32 0x1a7a7acc5eb0936 0x39744f78f5b91a2 0x3d644c64f5d8706))) (q (q (w 0x267c2e285c3110e 0x90c36489770d7a 0x27244d44f5f8872 0x126c2018bc49ec3) (w 0x263427189691ec7 0x25dc2e285c31bbe 0x1caa361c2430d86 0x1b4a772cee50dca)) (q (w 0x3d5c1218f6589ce 0x2afa121c6c31ebe 0x397479e89ef0b12 0x110a361c3831eba) (w 0x1c4c097444381e2 0x3cf616f8abf8eaa 0x171c25d863b057a 0x217443f84430b8a))))) (q (q (q (q (w 0xd84486832b09d6 0x17043458f1306ce 0x90c32886cb0b8e 0x16ac6e088f28887) (w 0x1716275885d0486 0x19642e5849b1c6d 0x10e42a284cb1b42 0x17144c684431336)) (q (w 0x171679082430ca6 0x226a3c6c78d0fc5 0x19442e247638ec6 0x2dac42e45c58486) (w 0x36f44108ab709d6 0x132c2018da10bd6 0x169c4c685ad11e6 0x90c2e289830a8a))) (q (q (w 0x3c8421c84431336 0x248c0ed87628ca3 0x194431e8643133e 0x16b447984431336) (w 0x17144c185a7131a 0x187c2c544438486 0x194c22145c59352 0x2c744bb44438486)) (q (w 0x3a5435983770aa2 0x24e421f85c30c7a 0xcac12185ab0886 0x170434585071e26) (w 0x2c8c795443f8b8e 0x141c65287e30f8e 0x10fc4cf84390bd6 0x26342e085c70d16)))) (q (q (q (w 0x90c2d689830b56 0x26a42568e2c8873 0xfbc2f684e312d2 0x1fe42eb856d0c1a) (w 0x1efc3e287d31392 0x16dc24d854d0f82 0x172c4c6856112a2 0x16b44c184391336)) (q (w 0x10e679082430b56 0x108221fca470b15 0x10e22a8c56d170e 0x10e612188f30ca6) (w 0xee22dbc4190c19 0x14fc74a45c19b22 0xddc32986b28ca3 0x90c2e185c714ce))) (q (q (w 0x126c31e84390542 0x3cea121c4431272 0x299c121899f0886 0x24e421c82a10936) (w 0x173452842438886 0x2c541dc44398b9e 0x90e1218f208887 0x27b42e1c9ef11a1)) (q (w 0x1d8e1c18e7b0b8f 0x185a42ecab31805 0x1f7c2c5487f892a 0x300c42e88210c3e) (w 0xb7242ec4030bd6 0x6ac780489b8356 0x3ac6ec48d18ac2 0x243601d81ca91e7))))))) (q (q (q (q (q (q (w 0xb72491c0eb1d69 0x11342a749398582 0x153a4a8c493084e 0x25a624983eb1a72) (w 0x109a4bbc37d1aa5 0x76436f498380ea 0x1424665498d8e7a 0x19e24cdc5490a9a)) (q (w 0x29444cfc65d066a 0x2ace2f9873c94cf 0xd0458ac29d0761 0x1854127860c9a73) (w 0x3686228860c9b23 0x1bbe02380450ddd 0x3c4e0f387030e4d 0x3c861c3837d0e81))) (q (q (w 0x5ca121c243132d 0x18642c649978072 0x3cee2f58c031e57 0x21427abc1db1855) (w 0x9dc30a4f5f93de 0x1b6438280f69ecf 0x95612a861681ef 0x19e2382c5070a9d)) (q (w 0x9ac0f44f698bb2 0x8527b5c211042a 0x124108406f80de 0xd843668cc49edb) (w 0x3dc60ea85a09edf 0x185a7b9c65d0cf1 0x19244c94f75854a 0x1d9a7bbc30d0c9a)))) (q (q (q (w 0xb8a1a7c34f046e 0x3da23b3c339035e 0xb143a04f698682 0x41c1af8c909ef3) (w 0x32461988f72820f 0x21244308dc910c5 0x41e0be81069b93 0x37fa7bdc3a10615)) (q (w 0x185a644cf3b1912 0x7f42d04c9b9936 0x1a3c58783ce9bff 0xe7c0ce8246961f) (w 0x90c185830d0736 0x352e0108d4a9efb 0x3dfe01080290429 0x3e0623584710c19))) (q (q (w 0x1c821c7c661071d 0x1c860d582bf034a 0x3e0e33083150d39 0xa5410982750c21) (w 0x3dee3248f7a8c23 0xe927c2c6490621 0x3e1e12183a11162 0x3e2614d82950e79)) (q (w 0x24e27c5cf871f09 0xe1439e4939866a 0x11c7b64f8d86f6 0xdc7684f6d89a2) (w 0x19241d08d0a9da3 0x67c0ce83089a17 0x19241d086b49f1f 0x101403384229f23))))) (q (q (q (q (w 0x19142fd8a7a9f27 0x61c60b83ce94f7 0x177c0e54c178486 0x3e5e0b083b29f2b) (w 0x91a4ddc2431375 0x90c57742478486 0x1fb612187ec95df 0x2de257fc24315fd)) (q (w 0x90c5674b798486 0x2dde1218b76959f 0x2b7a60dc2431835 0x90c61d4adf8486) (w 0x1e8e12187a29877 0x329a1d2c2430749 0x90c56a4ca78486 0x327e1218c9e95ab))) (q (q (w 0x2fe2649c2431925 0x90c4a34bf98486 0x461218010928f 0x2d6a5fec24317f9) (w 0x90c5fd4b5b8486 0x298e1218a6297f7 0x5a663c243198d 0x90c00d40178486)) (q (w 0x362e1218d8a8037 0x361a6e1c2431b85 0x90c70d4d878486 0xf1e12183c69c37) (w 0x230a469c24311a5 0x90c72148c38486 0x38ce1218e329c87 0x37b2778c2431de1)))) (q (q (q (w 0x90c5214ded8486 0x3c0e1218f029487 0x3bca785c2431e15 0x90c5b24ef38486) (w 0x90e1218b1296cb 0x185a400c2c51001 0x2c4e30685f7052a 0x388a400c65d1001)) (q (w 0xb2432483a1189e 0x3e6e00887ce9f33 0x1d027cec2a10c2d 0x1c041a64f9f86fe) (w 0x119477585e4869b 0x1ac27d0c1730d22 0x50406a46b18c5e 0x3e8e1ae89ba8283))) (q (q (w 0xf3a7d2c3d307aa 0xaa41578b771376 0x19741a64fa59f4a 0x6c00b8f9a869b) (w 0xf5415789ba9f37 0x290c1e94fa7879e 0xe6c5214fa99376 0x2eb27d5c3d5079e)) (q (w 0x3eac1aa8ca71486 0x91c1678328975b 0xfa121c6490486 0xcf433f4329811e) (w 0x3eb630e82dc9f57 0x1d02750c5a91d41 0x19ea7d7c32d0672 0x66c1774fb19f5a)))))) (q (q (q (q (q (w 0x17a435b4fb3833e 0x3ede3f885f69f6b 0x3a827dcc5cb0ae5 0x2fcc1864fbb8382) (w 0xd8c7d44fbd833a 0x3ea63638fa706a6 0x3efe35f8aff1425 0x21327e0c1c116b9)) (q (w 0xabc1214dc99b92 0x90e1d083cd0552 0x33045d984850a7d 0x6c00b801c9f87) (w 0x97c349401d8022 0x3f1e0d1856e9f8b 0x22b27e4cad50d1d 0x2a1e0cf819d150e))) (q (q (w 0xb7227cc65b09f1 0x3b227e5c339035e 0xe6c1234fcd85a2 0x79e13881e69f9f) (w 0x3b727e8cd4d19ca 0xe7c7e74fd383e6 0x3b9c612846c9f9f 0x17cc307446d8c9a)) (q (w 0x3b840e982229fab 0x3f6613182469faf 0x22a27edc44b0841 0x325a7eec19b15ea) (w 0x168250fc9a9143e 0x3f7e2d588bb9176 0x3bc27f0cc250b39 0xac65c4fe3874e)))) (q (q (q (w 0x20446494fe58042 0x2e3c7be8c6e9fcf 0x1af45094fe98592 0x1f844128f3a9427) (w 0x8a27f5c7a91616 0xa2c6124fed9e2e 0xc1c2d589e3116a 0x3fbe321830d0c6e)) (q (w 0x24227f8c5ab1655 0x398660186991cc2 0x20e27f9c1bd1741 0x12944044ff580e2) (w 0x33441c4ff78946 0x11d41ff8e449ff3 0x3fee2f58c3c9c8b 0x2eda7fec17f0795))) (q (q (w 0x17ec6ef4b7596ea 0x11742f34fff8b56 0x1ddc3ff50018afe 0x22bc2f28d92a007) (w 0x7bc1558222a00b 0x126c2e58550a00f 0x3f5668e8fd4a013 0x91a805c7d11c95)) (q (w 0xbb417982cb0372 0x1b92807cb79201b 0x1b144c950118082 0x7842c65013926a) (w 0x174478f458d8bde 0x1ee407f886e9e3f 0x40565348fde81ff 0x113a80bd003076d))))) (q (q (q (q (w 0xa946ca50198c32 0xa5c1db501b80e2 0x407e5748b22a03b 0x10926b9cd730265) (w 0x19465750218f16 0x14dc29c8808995f 0x40961658246a047 0x3412813c5e90b3d)) (q (w 0x17e45da50298806 0x6f46588224a057 0x3ad62028eb49963 0x1602816c1f31fbd) (w 0x1f547e3502f8c52 0xc1c35589e29f8f 0xee2818c1f31d92 0x3202513c54f144e))) (q (q (w 0x68c72546a18d42 0x40ce61083e29903 0xbea81ac5ab2061 0x16a475f503783aa) (w 0xbec1388396a073 0xb444ab439793e2 0x126c5e989a8a077 0x18341f48e1497a7)) (q (w 0x26a430c84769c2b 0x11de2f5885d0806 0x19c281ec4a10a9d 0x110a1e0ca430782) (w 0x40b281fc071054a 0x16b4192502d8c86 0x410e08d830ca083 0x3ea2822c5ad0ca9)))) (q (q (q (w 0x306c1ea4fa98306 0x18fc7ef504782fa 0x409e1fe90269fbf 0x185a1d8c6f50761) (w 0xaac12350498ff2 0x157c2ce504b8562 0xa741dc504d8bd2 0x37ee1528dfaa09f)) (q (w 0x3efa7cfc3791f3d 0xa9463e452b8a56 0x3efe195817298fb 0x38a2121c6630485) (w 0x2ba42a35051984a 0x11d43f9860c95d3 0x415657f868ea0a7 0x221a82bccfb0c19))) (q (q (w 0x6a439050599b02 0x2ce659c84ce8e43 0x25c282dc27d14c5 0x85282ec9731c56) (w 0x15c5da430f861e 0x2cac321891ea0bf 0x1cc63250618caa 0x41262e49048a0c7)) (q (w 0x1ad4427c84f1375 0x419e1b38a0aa0cb 0x3302834c07316d1 0x41ae33186b3090a) (w 0x2ab2375c6eb03fd 0x754605506d8ff2 0x1ca47c4506f87fa 0x388a838cf6b042a)))))))))) (q (q (q (q (q (q (w 0xc1a370c3090dc2 0x20b43fd5073850e 0x1c8417047fb85c6 0x41d65c28130905b) (w 0x202283bc25f0395 0x28cc505846109f6 0x3ce483585fb194e 0x17cc5284cc19982)) (q (w 0x17cc2f89018a0f3 0x40661c7869f0d3a 0x3e562be8f950b01 0x8a283dc2cf1db9) (w 0x3ce253cca791486 0x17ec2ce4f398bf6 0x41fe1408600a0fb 0x420653e89f51e75))) (q (q (w 0x1682841c281032d 0x26ec79c4fe19fc2 0x1a4279ccca706ca 0x7ac7eb50858bca) (w 0x421e5c282e29faf 0x19141238b6520f9 0x5663268158a0fb 0x409a5d1cba305c1)) (q (w 0x100c52d502783aa 0x18bc32b905894b7 0x42262fd8deca0b3 0x392a845c6011765) (w 0x206c6914c399872 0x18bc799481b9a6a 0x38a448f508d8d16 0x241a847c5e90bd6)))) (q (q (q (w 0x36a2848c5e91c52 0x41ac845509380ea 0x425624d9092a117 0x110a84bc5c91f39) (w 0x3f145d0444380ea 0x10fc4c54fc58bbe 0x10fe2dd85bd19ae 0x3e722dec25f0b05)) (q (w 0x17c461949bf937e 0x3e52619c48f08ea 0xa5c7d74cd787d2 0x426e777870aa133) (w 0x32e284eca291569 0x1cd60108f7f0e6a 0x3e327bfc5fb032d 0x3d3a767c3851d9e))) (q (q (w 0x1147674f4f8bda 0xedc5c482150672 0xa843bb87370772 0x28a41dc4ecf8356) (w 0x427e0d282dc9453 0x3e725cdc1051735 0xb2478350a18ff2 0xeee1dd8e429e0f)) (q (w 0x3c2a721c4ad099d 0x67c7de4f0b8c92 0x403e7d9900e9f7b 0x4032851c6c50649) (w 0x1b1c60b4da39b46 0x3c7e2dc8f1e982f 0x3d3a21cc5b90871 0xc7e84f4f8b76))))) (q (q (q (q (w 0x39162478e449fa3 0x113a121c6c10485 0xdb4529444f9a46 0x351c0058dd0a01b) (w 0x1a4431c84c90af6 0xbcc29882ed0c66 0x245a2bdc36d022a 0x4dc7de48db91b6)) (q (w 0x4de17a8fdd150e 0x327c1d285df1b25 0x31dc71181371b0e 0xb2432182d70d7a) (w 0x245e5bf854c826f 0x114a543c0710269 0x285c47a408d811a 0x2dfe67e8a3288a7))) (q (q (w 0xbac51982451fb1 0x1c2a519cc77193e 0x3d342fb4c77953a 0x2e8e5358ba299fb) (w 0xedc767876f104e 0x351e0d583890542 0x2e8a7a6c1a905c1 0x2e8e3b6876f13ea)) (q (w 0x3f9a519c2c91465 0x23541648f07171e 0x169c2fc8dde9fb3 0x17cc63d4fdd8aca) (w 0x3f9e3fc875e98f7 0x4ca852ceef0ed9 0x274c4e4870f0dde 0x42a63b68771214f)))) (q (q (q (w 0xe0c2fa8d8f1bad 0x42ae14b87429b1f 0x2b546d150ad853a 0x2b546778246a15f) (w 0x42c6317868e99df 0x3b7431b82cf20f9 0x11b2859c1f3074a 0x279c097446d8516)) (q (w 0x42d6385813493cf 0x243c85bc4e71209 0x42ee273889ca173 0x1d45dec1ab1779) (w 0x23ac4b88905217b 0x29ac3e987faa17f 0x2e8c1db47fb8356 0x430655f82e09747))) (q (q (w 0x3c845d150c38586 0x6ac19683391aae 0x289419d8518a18b 0xf6c1ee842b085e) (w 0x18c03487970dca 0x29d440d8ba9218a 0x19bc0d590c30542 0x3c8463d874087bb)) (q (w 0x10be25789e68857 0x10ae19683390855 0x10aa40dc9c3025d 0x29ac6f3442ba132) (w 0x1d40d58ba89387 0x1c540974a258542 0x379e2a68c7b8f96 0x139c4b850c58936)))))) (q (q (q (q (q (w 0x2894864c985218f 0x432e27388ea944b 0x289485c50cd91ea 0x2252512d0c5219a) (w 0x1140f450cf89ce 0xb84302839883d3 0x29ac4e189f519c2 0x6ac397872d0e6e)) (q (w 0x2e240f482148733 0x1c0c3b487270732 0xce45d18387046e 0x6ac53a8d47065a) (w 0x284c43141e98542 0xcec41f853103d2 0x161c42d8a750656 0xe663328900846f))) (q (q (w 0x215c11b84e710a9 0x289442f8849108e 0x2e7c8378be6846f 0xff46c447698542) (w 0x1e2c6058581144b 0x2ea438881d50346 0x169c2b2813517ce 0x29d611b82a100ea)) (q (w 0x9c45d1c9530e79 0x1dd41dc83b7065a 0x1c4c0d281a91392 0x114c5f38ba90e16) (w 0xa8403a8955132a 0x4314866445394ea 0x1da4482445388a6 0x114c48788df09ce)))) (q (q (q (w 0x33ec30a4453846e 0xa8424d85e90ed3 0x139c42a8a759c52 0x8dc229885f108e) (w 0x114e3658654846f 0x2caa6a3c3a120d5 0x24c2503c66f140e 0x3db48384d8989ce)) (q (w 0x1c2c38889c9174e 0x42fc09a86230582 0x25c44ba81ab00ea 0x139c48d4f6d89ce) (w 0x42547b690b6a0df 0x43144754f6d8b0e 0x431450350bf89ce 0x8dc85f8f6d0b4e))) (q (q (w 0x27244f782e09edb 0x15343e587bf0eae 0x14c473450bf8356 0x43360bf8c3a9cd3) (w 0x215a868cf391415 0x215424d85a7217e 0x213436584e70caa 0x18fc7b68849108e)) (q (w 0x132c2774f6d846e 0x3db4869c545217f 0x1fee3fd8984a1ab 0x435e1e882ad14c5) (w 0xfa40d185c9196d 0x127c8318ba90c2e 0x435a65bc0750546 0x26f416f83770656))))) (q (q (q (q (w 0x20e40c489ef099e 0x235486889a3196e 0x1c2c4fa89c914d6 0x1fec38887f90f16) (w 0x149c49d86cd0e1a 0x23d4487812f12f2 0x8dc7b6885f21aa 0x198c47389f2846f)) (q (w 0x67c0ce830c91cf 0x6560ca854c996f 0x91a629cc53107d 0x14b47764f6d83f2) (w 0x43566a390638a3e 0x42661d99099076d 0x6a47b550d99e42 0x23c08981729ed7))) (q (q (w 0x437623d80cca1b7 0x437e2ee83f30b05 0x94e129824b0c2d 0x416e1e7905b07a9) (w 0xc92870cdf315ed 0x40d47f750e38b56 0x26c409750e583e6 0x22d2874c50721cf)) (q (w 0x40b62d5902d00b6 0x88c770826303a5 0x43b654989a2a1d7 0x279a6bec51f1af9) (w 0x91a877c2df0c46 0x3b7418c90f184fa 0x40b412d86370342 0x7cc2d590e50446)))) (q (q (q (w 0x39bc14890eaa1e7 0xcec3ba8877076e 0x43cc09780bb0e26 0xddc6068c0903a6) (w 0x18bc31b85650612 0x438c53b8fef205a 0x43144bc89310b56 0x8dc0f9864d0996)) (q (w 0x43ae86289049fdf 0x17a44ad4fef9fde 0x1efc2cf89c913ea 0x43d65e2854d07fa) (w 0x3fbc87bd0c51235 0x43e636490e29fdf 0x4bc3868a6b21dd 0x7cc3268c5aa1df))) (w 0x195c57b89a298b7 0x2bde293868f1472 0x27d457b832b21dd 0x57bc12f0e16))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(3,1441221704109490207),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982155915292),(42,13825794191),(46,9076870068535266394247),(55,10920688686960572833809),(69,15385147562957692182545),(70,578524555094182224912445523076310490021892),(80,108313439240333),(81,1008912431551160473),(85,5801031612904732064010244695760913),(86,1585335794821365789),(92,572013784303386662),(93,292768064666279956),(106,15975249690491451768851),(109,4685909879624235917343),(113,100067639189659),(114,99516138307731),(123,19948309149407446254534660),(125,1116979029519540358),(127,55012803184930330922893340),(131,68916889154720540321357977),(147,14094852773211485429791),(155,631425893781149059775532015784),(160,130869245464508722273484819),(166,9224371956933029240979),(172,8781695141205171814550),(177,29319845686868234897358860),(200,53331011706888),(201,188024743452742),(202,115465403821325875768123471),(203,8781695141208258961583),(204,1148557009173881015),(217,262460819671553603842240454660),(218,51177306242105847302383458256748167174),(219,10773348927599102173188),(227,8707908163811694452869),(229,810742502202318980),(230,1026919682631073957),(231,1026915284316102788),(232,1026919682362613892),(233,1026919682631049348),(242,10846928735012546469894),(243,10847144917140509089798),(244,21103644621073823529536834922472611860),(255,609136625549358428175966994566),(256,1035923583082487942),(257,1035927981531652230),(261,1121523314164293729),(280,9445881518899099844731),(282,125357547167876),(283,626467481986069718775355588628),(289,5172640911275706999898107370815640),(290,1026924081684324520),(291,102266259734690),(297,202315508588581),(298,1657368647431487533),(299,126034501461787381667758092),(326,16040902799),(335,194073801728008),(347,864788446912512165),(349,864796143695265936),(362,837769598330101906),(379,1396149423549374502),(387,104465886920854),(391,1589797059492610056),(398,66498963579883003948712076),(402,140754200363191),(404,59243416400319521383055493),(422,2535605765745018684318307206922268),(423,307041168638452088749129302044),(455,210015244214303),(459,51510140682738183577860897397419638814),(460,9445872501804106473676),(466,1148522920622260386),(469,56630687506440),(472,3984857043629741932592),(477,869299743725363377),(480,636375536251859229494211821730),(483,9408978994412750389408),(491,80273342496835),(492,138553766576195),(494,42039411482810835839525441810439806996),(495,218259904036963),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,124804368744580),(504,1459221259950268420),(509,125358017388676),(518,12027736550504854511622),(522,1261037034399662085),(523,126457663250566),(533,14905541226988472606773),(535,47830433693715),(536,15053020595190753755202),(538,923326993851793540),(540,32946955232168386186657838),(541,932334193106534532),(543,126451018555440),(544,986377388634980484),(545,2398346971950914674708),(546,119860593524899),(551,7220787912409933663549492291813412),(553,1139547611433074881),(566,76775608129653606582771881),(567,56630687637529),(570,227057674674255),(571,69825901289554),(587,99517749076101),(604,8560158544446727987336),(622,14966907031),(636,15385147558010829815834),(661,9408979012004332454045),(680,3984951637365066612804),(689,222108194734179),(691,15436906723),(701,16980025501),(709,1612349146651181143),(710,1612345298024587311),(711,3984960646211910934569),(715,1121523314164293758),(716,22079021064),(719,1071984270166769830),(721,8264956589474239512672),(731,1657385143260209221),(734,8707894651363545030829),(736,436899745752383536),(737,1725066679610228791),(738,1612476690469806167),(739,1724948482110242871),(747,1603350193599430733),(749,13429788191944442740780),(754,130307430383788),(755,138554371571884),(763,13503584176538181550126),(768,131407076245678),(769,139654017433774),(772,193521496367153),(776,111232096363470263503101960),(786,1878068121400131634),(808,5192928283521914412884799887425742),(822,1144052860663316666),(824,1107989974488637606),(848,38387896273771052065603622),(851,9482775003198496850098),(856,9445881518900173889758),(859,1153061708313116862),(860,125355601207437),(865,4686022490507453145143),(876,1751936540138848260),(877,21542150152),(878,1769950938648330244),(879,1787965337157812228),(880,5192905994554511962466671706652840),(881,124824616366435576399953939),(882,1823994134176776196),(883,1265544484197122068),(884,1842008532686258180),(885,4990064567963310287404147288637574),(886,15385147558008749203476),(887,12618969110134265028615),(888,463918595073040422),(889,27649646684),(890,176478864670768),(891,188572754296840),(892,3318029),(893,197370861011047),(895,3547409),(896,1751958533056086060),(897,1769972931565568044),(898,193528878342224),(899,3252501),(900,19949194611137382822494212),(903,3449113),(905,3514649),(906,3547417),(908,136905774579798),(909,210560839303228),(910,140204444549345),(911,3547423),(912,421971238626495623837783361260723659489286),(913,968378385771577497),(916,3252519),(920,574472489769213077312093102117),(921,19931537416),(922,3578974621465344909317),(923,3547433),(924,14352044320389790793794),(925,14499618272979467206722),(926,1783483730447679532),(927,12876304794493026664514),(928,1819512527466643500),(929,1842030525603495980),(930,14942340130748496445506),(933,3350833),(935,1720444885033033759),(936,3121461),(939,3547445),(940,2924887),(942,3137847),(945,572025877991792695),(946,1026941675413602445),(947,11363649248705133256724),(948,60479649742896),(949,163281168121894),(955,3547457),(956,3252549),(958,16913375373),(959,3318085),(961,3318087),(964,3023177),(965,3481929),(966,197367706468360),(968,126034501605920164077404172),(969,15237560094622271291418),(970,14610298737421724516418),(971,3318109),(972,80273342496875),(973,756685010740740136),(974,1026900988382969956),(975,864771401797632064),(976,1134987379439861884),(977,105015844151461),(979,1044961022799282309),(981,292766964349345800),(983,1143994578694602878),(984,963850593599782998),(987,2515281262251981717995589676318748),(988,819735405523927094),(990,1035908187637710950),(995,3514721),(996,684627416702812184),(998,1008926177124515936),(999,810728206269186100),(1001,3416421),(1002,3449189),(1003,3481957),(1005,2941225),(1007,3449191),(1008,3481959),(1011,7464233776522707283905759834374210),(1014,1040435979809554582),(1020,3481969),(1021,8458398706496569384114272252272660),(1024,15237573608719084118071),(1025,13134568224770857803817),(1026,51177427936563469212387987541813526534),(1027,83572548050968),(1028,136354073264332),(1029,563005483121025065),(1031,1121500773102297238),(1032,1116993323170717828),(1037,47833453633556),(1038,563005482785480745),(1044,12148039833),(1045,869283249304879120),(1046,28320028710927873761723731219455199240286527176710),(1057,548888),(1063,9408979014204631015586),(1064,1396151622304153631),(1070,69827176489047),(1075,140204444549313),(1081,8560329705973257527462),(1087,202317387898928),(1091,9187550532977523703905),(1095,819724955532386358),(1101,11363649245956354228265),(1105,9408965514402811355326),(1107,9224493560170953719986),(1109,9408969986663605567636),(1111,1148557009912176828),(1113,107602515458931721138618404),(1114,8560329705973257527465),(1116,238048428613682),(1117,74357498236005668575559814),(1119,9445881510650816422063),(1121,9335065917328345809041),(1123,14021128846212858257453),(1125,227057674641470),(1126,11363649242107861958661),(1128,13134644787066249322537),(1129,77380661294713593589498018),(1131,14942159953224739758086),(1133,140754468380829),(1139,1153061709319733421),(1145,28317776302989068642130713966038496449290116964356),(1152,9445872513899271258316),(1158,810742502202318997),(1163,59380138115120),(1169,17614096554156082120614521895129235460),(1174,99516809379987),(1180,1387177408666705956),(1185,71637267518359673010102420),(1187,9408663734191759048854),(1188,188572754296900),(1189,1657393389127606289),(1191,633902378470275642222282490038),(1192,1585447395251560456),(1193,1788117074393448452),(1195,136349240836228),(1197,1720563082667606103),(1199,279256165937225748),(1204,13135667103081949831245),(1211,1720444884026400827),(1217,1477224662806372377),(1222,17613609726801645310645872814238875652),(1227,66498188942734347585355909),(1229,15054128499942419603522),(1231,1711436585125765173),(1235,1441187618913443871),(1236,188023401275474),(1237,1540287703248683087),(1238,76473782579684604398510133),(1239,18858385488),(1240,18858385500),(1241,968378385771700374),(1242,846776247090651269),(1243,210015244755006),(1244,1720444885032951839),(1245,1148524020670759074),(1246,210015244410942),(1247,1607844445968408617),(1248,27716673606),(1249,15385071001762416369684),(1250,47833453633544),(1251,869294245831483545),(1252,3383639),(1253,2810185),(1254,47834125090824),(1255,463918595073040425),(1256,56630687752233),(1257,3383607),(1258,2547993),(1259,279253417023709204),(1260,3416445),(1261,3121505),(1262,4612235516962065317968),(1263,563017030879158364),(1264,563017030409396301),(1265,1071984270166614182),(1266,391858252255797268),(1267,47834258939924),(1268,47834258939921),(1269,194072325636151),(1270,188574767497271),(1271,22951944243),(1272,170428463505461),(1273,1153061709319864540),(1274,3383679),(1275,3137917),(1276,4686035995257544867871),(1277,3121521),(1278,4612235518062315143248),(1279,11363464594523139842073),(1280,11363568183911840456729),(1281,1148557009912430812),(1282,1157564209166024768),(1283,9335174025163100127296),(1284,1612349146651205702),(1285,1148557007965921468),(1286,209461327659056),(1287,1157565308677881920),(1288,1157562001888608320),(1289,1148557009912299708),(1290,1148557007965921461),(1291,153934379556884),(1292,3137889),(1293,25703489616),(1294,141295700901952),(1295,463926292795506726),(1296,3984933591627522580497),(1297,15906668685),(1298,180333263233032),(1299,3579082725450198777904),(1300,436893148682616880),(1301,3579028674008131797040),(1302,1445688469291941924),(1303,116010624778388),(1304,9445872513898734166197),(1305,633902378470194555987774734498),(1306,1720444884831707191),(1307,3137857),(1308,1148557008301686972),(1309,292768064330924070),(1310,202326179414096),(1311,84122639171612),(1312,135802303979668),(1313,869296994543542434),(1314,210563859578960),(1315,3023207),(1316,136349710721076),(1317,170978420703280),(1318,196270073970736),(1319,27649646672),(1320,262470492037476332793191841836),(1321,103366241001619),(1322,12617949331),(1323,896315842521899142),(1324,1148522370866495638),(1325,4685936913316963606569),(1326,1107989974219931795),(1327,1603336997244919844),(1328,633901773084911518938060529812),(1329,77380587498732848208527522),(1330,175934678769712),(1331,517249969098023311461261407400700556984364),(1332,9076843046387410083975),(1333,3416373),(1334,10920927384338228887577),(1335,8781695141206178586793),(1336,855784546259771542),(1337,210560839303216),(1338,9187519006121870762025),(1339,140204713124072),(1340,8560158547195238596744),(1341,9408979015306290380975),(1342,3383655),(1343,2941285),(1344,210015244476478),(1345,116010759012502),(1346,9335052421375286984858),(1347,153933305774097),(1348,140204712927420),(1349,572025879535419440),(1350,8560329678483520290951),(1351,9445872513899069612189),(1352,99517748977725),(1353,1720563082667417662),(1354,227057674674238),(1355,194072325840958),(1356,968374537145335958),(1357,292768064666525749),(1358,227052842532902),(1359,210015244755047),(1360,1391681012522254396),(1361,4686036011753104982076),(1362,227054990057510),(1363,226503757905980),(1364,30527590802285351592599560),(1365,188022327394323),(1366,202317522280496),(1367,3449175),(1368,4686022481711024578591),(1369,14610393324560650289196),(1370,1441221704109391903),(1371,3449161),(1372,53331683213320),(1373,53331683229704),(1374,9445881522749001547998),(1375,20736843796),(1376,436893148011446310),(1377,45943867181353915969363992),(1378,1126035161940942995),(1379,103366241173637),(1380,3375201),(1381,6510272582),(1382,13355458647),(1383,9298203974172413624516),(1384,963869282813919284),(1385,77682819007702244307411113),(1386,1139514621721690274),(1387,9482765972356721836180),(1388,3449129),(1389,3023145),(1390,115461875466333),(1391,76471236595698683505442950),(1392,28790497360),(1393,1878069772278267964),(1394,563017030140919868),(1395,4612235510914415722556),(1396,170980568432720),(1397,20871651408),(1398,29319402897470766719483935),(1399,9298203974172413624453),(1400,1387141674270367780),(1401,114861087508179586625536036),(1402,100617461989524),(1403,42540427928833296578467255764969005076),(1404,1441221704109449264),(1405,99517748191253),(1406,11437445230550093045801),(1407,1139514621251829917),(1408,572024229395660862),(1409,4685909891720206098463),(1410,9224412492627606724791),(1411,38388006895682650443800607),(1412,3121495),(1413,3514711),(1414,2810167),(1415,945863570601529265620656586879),(1416,10920927384338698674214),(1417,911234490275600572310266429481),(1418,1441187619047702573),(1419,2883681),(1420,4612172460519632535612),(1421,194068164886588),(1422,436899745752399932),(1423,2398355985748044693540),(1424,2398355985748044693524),(1425,23623114844),(1426,292766964349476889),(1427,53332488675398),(1428,20871569478),(1429,140754200363239),(1430,1603340847750209572),(1431,1148555905367113890),(1432,4612235516959917588540),(1433,4612235516959917514800),(1434,391857152744300569),(1435,188022327394355),(1436,391858251249369126),(1437,138003474841748),(1438,47833453764633),(1439,175933739245628),(1440,62870046267194771252543621),(1441,3514697),(1442,136902083264576),(1443,14020088513050339409969),(1444,67707446749699107198189704),(1445,9445881489758954578080),(1446,23623114769),(1447,436899743067701256),(1448,76473782579614785410146357),(1449,153934379556881),(1450,1477219165248233497),(1451,21542150164),(1452,14020088513049064480837),(1453,77378373745326065200660625),(1454,103366375415972),(1455,3547447),(1456,18790817817),(1457,27649187865),(1458,1040433780048076967),(1459,10920927384338228887560),(1460,180326417088520),(1461,1477234008789426201),(1462,436899746759081992),(1463,180326417088580),(1464,108210298332287599078989862),(1465,1711436585126035539),(1466,114861087508179586625798212),(1467,869298644079460514),(1468,851279847053607069),(1469,4612172457769041362992),(1470,495449291499372592),(1471,9445881522749269713084),(1472,486442092244631600),(1473,53332488536072),(1474,2531609),(1475,2924873),(1476,10920927390936103985190),(1477,103366375415941),(1478,572025878662783005),(1479,99517749108884),(1480,6509764625),(1481,2695449),(1482,360326454774497288),(1483,227057674494007),(1484,188023401275411),(1485,66497856775238581711151237),(1486,92368640614409),(1487,436887649513578516),(1488,9335097462319832473764),(1489,846783026615450633993923690500),(1490,20871061512),(1491,3481897),(1492,1771072098453726330888),(1493,3210102802481504731174),(1494,77380587377132908953485472),(1495,292768063860973588),(1496,1396151622304055327),(1497,9445881522749001547966),(1498,117661570228358),(1499,1711436586065633372),(1500,1108009767241474203),(1501,1265540635704983572),(1502,30527332525343722908581896),(1503,153933305774085),(1504,153935184863237),(1505,6510133256),(1506,53332153073734),(1507,7674638256168252850185),(1508,117661570228391),(1509,963870382325547062),(1510,1711436586065240109),(1511,139654687866966),(1512,22952861783),(1513,463924094107836498),(1514,1441187619047702545),(1515,76169411045732989051043988),(1516,572025879401390128),(1517,572024230133489705),(1518,64680704482127553788846088),(1519,138555176222816),(1520,139654687866976),(1521,8560320698774472663204),(1522,202326045212720),(1523,216195324652494868),(1524,28454363144),(1525,216195324652494856),(1526,1333091880732508185),(1527,292766964349345812),(1528,1441220604597764125),(1529,117658684162199),(1530,22952075351),(1531,1860047126156468294),(1532,77378373754332164943773841),(1533,77380661164111952100982929),(1534,633901773084789917900367741088),(1535,180324604715016),(1536,8117535719683770228744),(1537,210015244730471),(1538,2150128559605231334346751075393563),(1539,3137895),(1540,139650863194285),(1541,1121523316177813670),(1542,117657945956485),(1543,66497856833787026402869393),(1544,631419243840446821342454792354),(1545,77380070868302693309612176),(1546,1117010917370028164),(1547,631417429234187251788138356884),(1548,869298644079460476),(1549,869298643609600157),(1550,1062975421307985957),(1551,59378191638545),(1552,1107994922022486151),(1553,9150431837907345137798),(1554,139654017376430),(1555,3984951637364395507720),(1556,66497856833789775383339156),(1557,227056064061478),(1558,30528992813381748808515604),(1559,633902378359536635932738773170),(1560,4058770141607283261478),(1561,69824827482160),(1562,14094708658021262041135),(1563,1153060609605869629),(1564,4058770141607484588068),(1565,77378373722804218773110941),(1566,1612356293946564678),(1567,99517749035161),(1568,67),(1569,1711436586065633340),(1570,9076870067985174544455),(1571,563005485268828220),(1572,13134568224771730079753),(1573,103366241173657),(1574,1148557009912447198),(1575,77380329122715877623849120),(1576,1040435979809603759),(1577,77380587633840835350724632),(1578,1153060608667295932),(1579,1148524020133937318),(1580,1603389776018030628),(1581,70126220951341721758015622),(1582,4686036004055449993264),(1583,8560320698771720708229),(1584,124807187701924),(1585,1477288985041903641),(1586,180324470497288),(1587,124806717800596),(1588,77380661420849018577494191),(1589,1477224662806372369),(1590,1040432131183132807),(1591,76775866208404963610247316),(1592,9298023808193663434908),(1593,1031423832416747653),(1594,1108016912255041711),(1595,154485075099686),(1596,1107986125795221654),(1597,23689633812),(1598,4685936901222134415377),(1599,4685936913315822444552),(1600,1603372184301789285),(1601,1040435979809628310),(1602,117659959222405),(1603,4685936901222000099359),(1604,14094924861596077383783),(1605,1715907196317302832),(1606,1107986125593821247),(1607,9445602261084432236694),(1608,1711436585125814331),(1609,9408663735841026490518),(1610,66497856797758229383905413),(1611,1612345298226176038),(1612,9445872497403912102053),(1613,111226783863322017114955800),(1614,1148524020133961878),(1615,77380661434328480908484770),(1616,1035907085977919529),(1617,1121500773102297223),(1618,1612349146651205719),(1619,1139516821281816738),(1620,1135011022027219100),(1621,15385147566807594008612),(1622,9445881518900173586611),(1623,1544778657351016455),(1624,70126147164342885991891080),(1625,572025876515258399),(1626,1130533264211607716),(1627,135252212474006),(1628,180326417072136),(1629,130307430383781),(1630,130307430523045),(1631,9445872512250003554485),(1632,5192928284428571956169065000059042),(1633,202326179414064),(1634,77380587534779238151790760),(1635,869296994543485073),(1636,869298093987987519),(1637,15053020599039849799746),(1638,210015244632155),(1639,1139540462862303411),(1640,1657385142790520909),(1641,1261023840260128773),(1642,175926223011881),(1643,626467786025566765833172058181),(1644,1026940575633997924),(1645,3023129),(1646,1116998822943662096),(1647,29058342920),(1648,28991823952),(1649,572025878663102526),(1650,170428463505427),(1651,1153060605445120093),(1652,130307430523052),(1653,9408956492909435797708),(1654,12618969110135272095799),(1655,77380587498728999716487330),(1656,193520556793885),(1657,18791702553),(1658,1720444884026318879),(1659,136347965186103),(1660,23689764889),(1661,24763965520),(1662,311994441502579288907440308268),(1663,9445881522749135503548),(1664,136347965202495),(1665,9408979012556504359090),(1666,1612358492500041798),(1667,981897982156210240),(1668,1396146124410396679),(1669,1148557008100139191),(1670,8560113501852780404871),(1671,238048428417050),(1672,208924121587772),(1673,1711437685778587708),(1674,68916889231285583149793437),(1675,1711436584052031547),(1676,1711436584052023325),(1677,9408965508355497582782),(1678,1720444884831576111),(1679,1148557009039663292),(1680,103366375415956),(1681,195720251220004),(1682,170427993694255),(1683,4612172462718991433764),(1684,1711436584052072507),(1685,1139516820879220884),(1686,563005485268828196),(1687,1139516820879220900),(1688,168797668150216573936684183442075429158916),(1689,77380587498732848476881044),(1690,25636626539),(1691,63473212927219888730776961222961381420),(1692,1441220604597878829),(1693,120960709066900),(1694,1477224662940590105),(1695,195719848419405),(1696,197366028582950),(1697,114861087508179586625601596),(1698,1477234009393643528),(1699,77380661434359818600587447),(1700,153934379556871),(1701,1333088032240345093),(1702,170427993604115),(1703,9297974246605583335548),(1704,990910128676315293),(1705,1720444884026376251),(1706,8412539555860442194052),(1707,14905446628855839596585),(1708,981902380337037398),(1709,9445602263833748308143),(1710,572024227247931452),(1711,53332488298521),(1712,2398355979150169522201),(1713,1589806406280986655),(1714,544759510679549845812714553484),(1715,1108007568553853078),(1716,4686022469615054446621),(1717,202315508604967),(1718,1139547059999326365),(1719,1139540462862303419),(1720,31133566412661804285370376),(1721,43985028718600),(1722,436886548928143368),(1723,15385147562958698979373),(1724,74357719596934553157623974),(1725,106115154485405),(1726,139104865722574),(1727,1914056232663285768),(1728,210022760964218),(1729,1153027619290603581),(1730,1400689311489646623),(1731,631425893781140035533712720034),(1732,136902083346496),(1733,1026940575633998021),(1734,2941239),(1735,4685936901221664571439),(1736,202317522141229),(1737,1148557009912430780),(1738,292768063860973576),(1739,911234490275600572310131965998),(1740,1657393389127729200),(1741,53331682861064),(1742,77078245480477032680317118),(1743,193522435891229),(1744,1657385142253649997),(1745,846776247426293908),(1746,138000857333908),(1747,9076798001593969721415),(1748,436893145997934600),(1749,99515802632220),(1750,869294244891959444),(1751,292768064666525746),(1752,553978492455714871),(1753,1711436585126035547),(1754,69823350890544),(1755,77380661420849021262217422),(1756,9408884439712303276198),(1757,572024229798355036),(1758,210015244755054),(1759,66498484090639526938181777),(1760,6509895705),(1761,815249400767201437),(1762,906210194015744717419274641447),(1763,139654017458350),(1764,5608377720134768689176),(1765,121502544764953),(1766,18790686727),(1767,136343804436535),(1768,130307430326404),(1769,812187196989031197201966596121),(1770,1288065231247106062),(1771,11437445232199360462895),(1772,421967749342159459622661963987299036446724),(1773,8412706204991989383300),(1774,616568497283720817802066059390),(1775,9408961004756541432034),(1776,14020088513050138124341),(1777,119859250946199),(1778,563017030879158301),(1779,53331682861076),(1780,515044718053547161499015979150),(1781,4686036004056188289104),(1782,77380661434355418943291554),(1783,114861087508175736120287285),(1784,463924093772234760),(1785,22952239191),(1786,53332488675410),(1787,572024229798355024),(1788,9408979023553499766974),(1789,1657384043010334737),(1790,196819494387791),(1791,74357498236005667501957255),(1792,1720444883556638751),(1793,1049447026616762533),(1794,563003285909987388),(1795,563005485268566045),(1796,8412530547011919970436),(1797,9335178527112722612397),(1798,68623971410886438070347634003709247532),(1799,124809335308436),(1800,27716673618),(1801,1121526065091354820),(1802,111230362923552006816268357),(1803,815243901531111464),(1804,9187519006128649724039),(1805,77078356174451172697350306),(1806,27716968535),(1807,136900472651816),(1808,23623114829),(1809,74357424264358147099312296),(1810,140204712665245),(1811,202322018680940),(1812,1121527164602982497),(1813,140754200355045),(1814,846783026726225685025485504516),(1815,77380661434330680401559725),(1816,495452590436966470),(1817,77378373745327714468077713),(1818,2576128490155799620174094440783916),(1819,572024230133948496),(1820,1148557009912316094),(1821,1008928926910300366),(1822,2150175605558518084890695901233196),(1823,4685936913315822510097),(1824,180324470562833),(1825,22951977047),(1826,69824827482120),(1827,10551956479016163336221),(1828,180324604780561),(1829,1603340847884836900),(1830,53332488708183),(1831,68725987041367),(1832,563009333559525436),(1833,68725986926652),(1834,16643702808),(1835,9224480049372071608498),(1836,572025875844030490),(1837,153935184896025),(1838,188574767521847),(1839,18790686737),(1840,945861454095721044208134135860),(1841,22951944259),(1842,9445881514501254799550),(1843,1067452079008948356),(1844,1153060608667033757),(1845,9445872513898734166173),(1846,16710811672),(1847,1139548160517439645),(1848,704536),(1849,1153058409374793782),(1850,4685909894467978453023),(1851,1121532109115932726),(1852,1603340847750594637),(1853,1720444885033033783),(1854,233650919079944),(1855,1396185707164639263),(1856,77379554490089513994952861),(1857,122608030015634),(1858,130307430326444),(1859,1441187618577842207),(1860,2547999),(1861,292764215704543258),(1862,74357498236005667501842567),(1863,436893149018005529),(1864,4058770140507771895876),(1865,71637304344289428509073540),(1866,77380661420850670529659086),(1867,1387141674270367764),(1868,262460819745340580137078677510),(1869,1950094376470724639),(1870,279253416822431770),(1871,252559716987521837668862312452),(1872,1040457421158686884),(1873,9335178524913699397813),(1874,1396185707835744309),(1875,202317522018321),(1876,138554371571901),(1877,2695489),(1878,1657385141381111849),(1879,1914090322020401200),(1880,136905774579814),(1881,231452566929476),(1882,2150158273491163044394182490865668),(1883,572017632325795902),(1884,122113314174702019414515753),(1885,70126147096801536703266948),(1886,1148557008301424797),(1887,8560329682331811217544),(1888,7932955736241568268438),(1889,1148524020133838998),(1890,1148557009039925468),(1891,140204713017569),(1892,1040432131183288470),(1893,1139516820879220889),(1894,93701159728911094554992664),(1895,8782545832500836729427037855752223),(1896,98967322140813),(1897,11363649242107862130708),(1898,1044961022799282325),(1899,1441220604597878837),(1900,1540401502701936678),(1901,139654017433777),(1902,1040435979809603750),(1903,9408911461862038323398),(1904,1044931881915957381),(1905,887308094182588581),(1906,59485042142221567771490256506192969732),(1907,1040457421293019305),(1908,100617461989533),(1909,8744747577974843482260),(1910,981897982155882520),(1911,227054990114871),(1912,77380587633858430155210914),(1913,71939646596761015184359593),(1914,815249400700018821),(1915,8449626711987856973988),(1916,262472305979671133941301526556),(1917,15385147558008279416877),(1918,77380513828852892863684768),(1919,14094852773211485511735),(1920,1603350193599430692),(1921,75262642858011976906588310),(1922,56631627538470),(1923,1031424932129742981),(1924,563017030140698653),(1925,77078245444448234050519202),(1926,990907379897245829),(1927,9076870067985173766183),(1928,1121518917393236174),(1929,262474118076930293647676858374),(1930,1071983720276615337),(1931,117661570228361),(1932,1126035161940902037),(1933,235848801165337),(1934,2287643989510520619033),(1935,37782953658532082238308398),(1936,14905541226988472623148),(1937,1612349146651090995),(1938,9408965514403885097150),(1939,69827377872993),(1940,9445854497301872804008),(1941,1612356293946564646),(1942,1477237308465479748),(1943,9445881521099197178046),(1944,103371939267685651202752599),(1945,71335183677961894102401192),(1946,126045163959114853190877234),(1947,1062975421308764293),(1948,9408979015304142626978),(1949,1720571878760570918),(1950,270245118056013844),(1951,100617461989529),(1952,15089914069593136472110),(1953,1860056472005304382),(1954,20771337592410081520240230993746149422),(1955,4612172460518826967069),(1956,135802303979684),(1957,1333091880732491801),(1958,11363433067675876753413),(1959,33551491928950896100589612),(1960,11806208970290171781141),(1961,69827377815649),(1962,995348848325410876),(1963,1860043276791767081),(1964,69825901371479),(1965,572017629976780850),(1966,572017631654584375),(1967,12618969110134936494111),(1968,227056064061522),(1969,6913007703),(1970,1157564759124418752),(1971,1657368647565705263),(1972,14020088513049668362285),(1973,6004321182253595136336352428212229),(1974,8523233532201361793186),(1975,76472970819353782246613160),(1976,9076843046387410583591),(1977,1711436585125773371),(1978,1657384041869484049),(1979,6752310062980900307046),(1980,14905446623357811671084),(1981,1148524020133937302),(1982,9076667379610442629270),(1983,9408884439714383716527),(1984,202317387915335),(1985,210015244230715),(1986,9408695262138332397718),(1987,1148522920622260288),(1988,1783483730447704105),(1989,77075773310498890396647488),(1990,14610298723676822274079),(1991,135252682399907),(1992,9445881521098123124919),(1993,1477228511097069575),(1994,626467786025566774630070681732),(1995,11806335077677747380245),(1996,633902377621486702610177392800),(1997,981897982156111924),(1998,1657384041869484073),(1999,14905446628856175190060),(2000,626473226154834526316784754836),(2001,9408708777335999340706),(2002,77380661164108104280064160),(2003,77380661164111952570761376),(2004,9408852893622244491421),(2005,14020088505352482988085),(2006,1387176309222187044),(2007,14905446628856040955950),(2008,114859316620739711664037924),(2009,12148039828),(2010,1153061707239112815),(2011,15053110678729783885870),(2012,1603350193599184932),(2013,1040457421158785193),(2014,1108003168359571608),(2015,8117288054694178029629),(2016,1031427681043259561),(2017,633902378470275643323539177662),(2018,77380587552798587014054061),(2019,1896106160080855138),(2020,77380587633858429484122274),(2021,11363649248705133297709),(2022,1040432130579153043),(2023,869299743725289634),(2024,11438305440069153259539),(2025,1040435979809603753),(2026,14094969866804146307119),(2027,574473093752453557095543177385),(2028,77078171616918101954863252),(2029,1477231810236170308),(2030,1148554809681158351),(2031,75264155684703894810968198),(2032,76775866388575340004229286),(2033,633902378470293655521213210786),(2034,180326416687109),(2035,3023159),(2036,9372053975570247237780),(2037,188574767833126),(2038,70125593671962976278880422),(2039,42041521157971580697155156962785304596),(2040,140754200354985),(2041,9335097462319832473769),(2042,136349105725449),(2043,1117016417277452433),(2044,74961075454363176883257360),(2045,1612358493842235462),(2046,7121298999746992775313),(2047,9408961000907847622825),(2048,76170886956420411942076580),(2049,3023169),(2050,9408979025202096079020),(2051,8560329677933764706449),(2052,4612140935872332218436),(2053,1855542427017584676),(2054,139100368904339),(2055,815247201408360596),(2056,1824032070549258244),(2057,9482747976646218530880),(2058,5050929127934815293999836757803145),(2059,202864257908784),(2060,63477857651017443165181752991189073951),(2061,35738288857105),(2062,175926223028271),(2063,20871651420),(2064,233651590184968),(2065,1148554259522642124),(2066,815249950523097250),(2067,1044962114592628775),(2068,1612358492500041815),(2069,9408915964910768808070),(2070,75264155684703895750516887),(2071,1112516666678870180),(2072,77682892794679635771465878),(2073,74356280534697629862477956),(2074,77682892871240829436764310),(2075,170435509936178),(2076,8523427186985137373320),(2077,1116993324915409028),(2078,193520556802065),(2079,292766962805800977),(2080,1153058409173934249),(2081,9076622340864584392851),(2082,1153058410315161769),(2083,77378373691277921869865113),(2084,233662126358576),(2085,837766848812695697),(2086,9076843046383383339107),(2087,175926223011885),(2088,76775977064535081310601313),(2089,4685968450060703891535),(2090,77380587633858429014261917),(2091,60480388079696),(2092,115461677160245954446614625),(2093,77380587498735597725696160),(2094,9445854485198653915232),(2095,117661570228367),(2096,1153058409374597174),(2097,1139532215585275928),(2098,5192928284428645743144262272819362),(2099,1148557007965921437),(2100,1477234008789426193),(2101,9445881522749001294014),(2102,233653603672112),(2103,136901412257846),(2104,6003855716798971411809181540352006),(2105,1076464776828543126),(2106,169876224376840),(2107,851279296895164548),(2108,2576140874392338483305826174320684),(2109,1040435980078080166),(2110,631419546256495266526410383522),(2111,131407076245681),(2112,227057674805286),(2113,8560329707621518287023),(2114,76473782489603825087250604),(2115,1265544484197007380),(2116,633902378470208066786254225570),(2117,77380661434359820144066734),(2118,5192923327529889708908190853595304),(2119,75264081699521383719772214),(2120,75264155477481682472017972),(2121,436893147071717396),(2122,53329065615380),(2123,1657454960369475625),(2124,14906410421716555120693),(2125,154487222681655),(2126,4685909887870908629023),(2127,11363464594523139973161),(2128,1914089220629602345),(2129,1148554809747972279),(2130,176477455237175),(2131,15534018544541993476103),(2132,1445703312832929799),(2133,15089914069592935112748),(2134,1842030526073356337),(2135,9334867748498441519252),(2136,1153060608063275196),(2137,77077581330114941900103842),(2138,226501073207304),(2139,136901278040116),(2140,12080382004),(2141,1843230),(2142,3726481021160122425364),(2143,136354475475031),(2144,238718270457454612),(2145,238710573137821715),(2146,6509764628),(2147,136904499298400),(2148,15301640288),(2149,136900472733736),(2150,77378373722804218773086353),(2151,16710893598),(2152,9408979015305954599074),(2153,136349643186263),(2154,5192928284428498056581888085262360),(2155,5192923322692747408753945948192913),(2156,122113314269300151913193516),(2157,8117414157133615865989),(2158,67405252188283597323616392),(2159,1139536614974398628),(2160,14094852773211485511711),(2161,1153058409308151977),(2162,9482747977199800098966),(2163,53332488167444),(2164,121502544633876),(2165,1008905276067356692),(2166,14094852843041278582846),(2167,391846156487041044),(2168,860289795288826018),(2169,636376444348316108254476574884),(2170,70126220681077909587943504),(2171,1008906375713202196),(2172,9335174024612942373033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227287dc4950c19 0x43e4487893b15ee 0x127c810871095ef 0x1c2a543ca8700e2) (w 0xe2409789e71196 0x2bdc35f89a3113a 0x2492465d0f91276 0x8dc7f788cb09ce)) (q (w 0x279e36590e29197 0x268c57bc49b21e9 0x23540f984cb0486 0x159462d424393ce) (w 0x62c53c8fd700f2 0xd941aa8ca7078a 0x7cc5d6824306ce 0x132c4f3897911aa))) (q (q (w 0x90c57b8a1c8487 0x25e40f983ad0cde 0x390c716424393ce 0x8840d185730b9a) (w 0x1ac20d8839056a 0x2724096806100e2 0x1efc1ff87150fa6 0x15345e287cb0f82)) (q (w 0x90c2d489850936 0x25544ca81f312f2 0x31d4612424393ce 0x42c4319859d116a) (w 0x316e0f9864d0d1e 0xc24770804d2075 0xef41e28a7914e2 0x193462d8355194e)))) (q (q (q (w 0x2eb429390d103e6 0x29c64f388d50d9a 0x319469f83ef1c59 0x27243c58e43099e) (w 0x1c3438587110fa6 0x2614038812d1c8a 0x20e44d18a710b52 0x90c29388c321a2)) (q (w 0x279c4ca895511aa 0x29c63658ff08487 0x8dc4658243124a 0x232e14e8f208487) (w 0x316e2b281c30f4d 0x1a642f48bd10b3d 0x27d44e48e110c36 0xf9c1f188b48d33))) (q (q (w 0x11b62368f1498cb 0x1afc29588e72111 0xcfc3a04f158a4e 0x232c1dc4fd7865e) (w 0x173487d48cb8766 0x1d027f7cccd0862 0x297a810c333068a 0x297e0d888cd07de)) (q (w 0x254c2568d3f0f29 0x272423a903b899e 0x43f622a83faa1f7 0x4364465822d1f5d) (w 0xc4287fc6e521b3 0x3b72880c3a5059e 0x17a41bb85a50c6e 0x134c4ad89bd07fa))))) (q (q (q (q (w 0x19344e489f5099e 0x126c5818840a207 0x279c42a8863109a 0x217c2d590f914ee) (w 0x8de11b82431096 0x256a121c4af1d3d 0x279e2698aa5204e 0x90a813c4e71275)) (q (w 0x3bbc55284cf0726 0x42ea121cc411392 0x4bc38589d310a2 0x225285dc2bf204e) (w 0x1f2c15f8851162e 0x4bc385871513a6 0x24c287cc2372176 0x8dc85d90f9218a))) (q (q (w 0xafc428889ca177 0x27244fa89e6a1f3 0x2d7c413869c93cf 0x27d4093889ca20b) (w 0x233412151079392 0x134c2d48049130a 0x29ac4e489e7154a 0x161c097870d0e16)) (q (w 0x275a884c2bf040a 0x35f4835910b86ee 0x28744d1864521a2 0xeb453888d52212) (w 0x442611b866f2176 0x43aa886c3811535 0x43ae884890f09ce 0xe3426784af1059)))) (q (q (q (w 0xafc17d81d91882 0x268c3228cc0905b 0x27c41bb882d143a 0x1c2c53589d31392) (w 0x26541d6866f0e1a 0x43ac47a812f11aa 0x139c416d0bb046e 0x442629390d09983)) (q (w 0x1244768a5f0485 0x279c55284d30b4e 0x1c2c53587d31392 0x443e2c3812f0e1a) (w 0x443c47c90e921a1 0x335a874c8a511d6 0x12045da84230016 0x169c605859d07fa))) (q (q (w 0x335e31f89710aca 0x6940d489811745 0xb7c1708c0b062a 0x75413884d307fa) (w 0x272476989f105f6 0x1c343858a6b13a6 0x43ac62090e9142e 0x20b485d8237057e)) (q (w 0x4254482482d9982 0x20b448788df09ce 0x2144420482da1d6 0x418a85dcb5f1983) (w 0x3b3676690d120d6 0x1cf437287291fa1 0x43a6416885ea0c7 0x314e195833b18a5)))))) (q (q (q (q (q (w 0x3a943b08b0b1dfd 0x3bfc85d88269dff 0x8dc424884d057e 0x130c2c04eff905a) (w 0xb8419581a30d1e 0x15942d3905905be 0x30b282cced310ae 0x133c87d861f07de)) (q (w 0x1d4c3eb874d1392 0x216c0d582bf1882 0x1b2c538884720b2 0x36843f34c2d857e) (w 0x333424d84751646 0x19bc42b8e290bd2 0x1d4c3fc874d1882 0x211c82c87550f8e))) (q (q (w 0x215477f86cb14e2 0x212415f90e909ce 0x21546168237105a 0x3bfc424823709ce) (w 0x42323f3c82d21d2 0x183428385c91f8a 0x38a42f4849b1646 0x3b4c42b85650b4e)) (q (w 0x20943ab87f90f8e 0x211c3f388271046 0xafc77f8a710d96 0x43a427388551092) (w 0x41523f3c82d046e 0x274c6604c2d8a62 0x213462982df0e9a 0x1af43318849057e)))) (q (q (q (w 0x43a411b87e710c6 0x270c3e04237905a 0x126c7ee854710ae 0x14b43468eed0b92) (w 0x3ce442385070a3e 0x1af411b8a7121a2 0x21543f388630cc6 0x212442290e909ce)) (q (w 0x36047984237905a 0x27244fa862f0cae 0x20b67fa81328fcf 0x852660c0f11101) (w 0x6c1f04ccd8e66 0xfe41f98445002e 0x3686881870a9b03 0x362c00d83e50991))) (q (q (w 0x362e22280170022 0x3ac079806321fd 0x1a660f9869880c7 0x109c21283eb1d69) (w 0x3bfe02d83069d6b 0x3cc64e487d32075 0x27127e2c76d0ede 0x438282ac065080a)) (q (w 0x1db482cc9c913ea 0x227482a86e521b2 0x3cc4ca89551276 0x318a846c23701d6) (w 0x12b43ca84c9092a 0x318e26789530956 0x435a85dc18320b5 0x5cc77580a11f9e))))) (q (q (q (q (w 0x60c27750e986ce 0x1a3c31884c921d2 0x22041b385311cd2 0x39c265892511aa) (w 0x43a6846823701e2 0x13ba875c77b07e1 0x132c84690e90d9a 0x232c2f98fd6a11b)) (q (w 0x7e43f350e99fde 0x4236846890e8fcf 0x12887d0e11139 0x134a002c1ab034a) (w 0x272455282430092 0x2d7c41390ec8487 0x33dc34a89f113da 0xd9c36690ba99ef))) (q (q (w 0x243c67b908ca177 0x423634c886e99ef 0x281c870d0e11129 0x27d44e485ab09ce) (w 0x3f1420290fe940f 0x423c238891d21db 0x134c4ad8c41122a 0x16ac50386991a6a)) (q (w 0x281e4fa89c914e2 0x423e2d590e50649 0x281e07580f3140d 0x17240d190f31cdd) (w 0x43241f4856d0ae2 0x18bc2af85651c1e 0x21dc192908f205a 0x2c5c2d584e71236)))) (q (q (q (w 0x132c50387bf0fa2 0x33dc11b80f101ce 0x21dc84686f2940f 0x139c50385070a62) (w 0x33dc2d5823701e2 0x3d467a88214940f 0x1c443898ba70eea 0x139c870508d8266)) (q (w 0x335a870c9f51392 0x2fb410a81d50356 0x1cb43c2806311d6 0x23ac15090e10eda) (w 0x139c4a289751262 0x281c67b82370996 0x238c87688ec99af 0xa8484650e187b6))) (q (q (w 0x2d84389877500c6 0x134c1ed89f51a6a 0x2e1c81d40639392 0x21c4499853118c6) (w 0x3c407390e100c6 0xf6c69a80eb01e6 0x134c4fa895b08e2 0x256c2f48e291392)) (q (w 0x2b24031c9f51392 0x335c5038cf7046e 0x20d41f48c1e87b7 0x1724318817f0992) (w 0x14c4734868f20b6 0x21dc46088eb06ce 0x21aa66bc4e70d96 0x3384298871516c2))))))) (q (q (q (q (q (q (w 0x7e465383cd14c6 0x18fc2658fbd2206 0x133c4de83770d96 0x43ea7dec9f51392) (w 0x24742988c63170e 0x126c7de886f11c2 0x134c2388d351cc6 0x27244ad85e91c52)) (q (w 0x3c40798cd713ea 0x39c66b8ac901ce 0x8dc67b83db01e2 0x49c44a43db940e) (w 0x1d845af8b0b104e 0x281e53889311d4a 0x3bbc4f6878518c5 0x1d47228895072a))) (q (q (w 0x25d462080f301ce 0x23ac07888770a62 0x8dc67b83db140e 0x2b22503ccf709ce) (w 0x3cc2c382050486 0x39743ae8a92970f 0x8523aec3831d4a 0x2d7c1c687211f12)) (q (w 0x318c36f87ad13da 0x2dac7228cd7880a 0x14c4396878500ea 0x24dc438806311c6) (w 0x3ac07980f101ce 0x18e5c3875d1882 0x1cb43c28cd716d5 0x335e03a8e451882)))) (q (q (q (w 0x27246318b9316c1 0x391443e8c4119ae 0x21e25c9c86b00ea 0x1f4c4f390fb0b4e) (w 0x141c59187c10f7e 0x2e4e620887d1726 0x307c2d3882b14c1 0x27d412189e7024e)) (q (w 0xd9c36585871392 0x18c426483e9149e 0xd9c734868f0b92 0x39c24d8b930a62) (w 0x2e1c07580f301e2 0x4ca031c0630d96 0x18c503482b8e16 0x18e1ed823719ee))) (q (q (w 0x10142578fe50e11 0x272447f8bc5099e 0x15343e18ab70f7e 0xf6e27389050936) (w 0x242c87d909112b5 0x1f4c4fa89c911fe 0x126c2a687c10f7e 0x139c48283db01de)) (q (w 0x18e0318cf7046e 0xf6e46a8f151345 0x25e2503c29d1f19 0x3c4031888107b6) (w 0x21da1edc925046e 0x298644288692212 0x1662082bf0009 0x14aa5c3c37713e1))))) (q (q (q (q (w 0xe045d988890bf6 0xcac49d8a9b06ee 0x268c3228ebd0d7e 0x3c4031888112f2) (w 0x237485d452b846e 0x2984712853112fa 0x3c403183db0a56 0x9dc5f243db846e)) (q (w 0x239c8448c2c8a57 0x6a530c6630a62 0x434c1ed414d829a 0x11c2358d3087b7) (w 0x1524099854d1c42 0x26744ae84d31c86 0x1ddc39b8f509727 0x1d424d82a119c2))) (q (q (w 0xac460681d297cb 0x7cc77382291d7e 0x23e441e85ab211e 0x4cc030807500e2) (w 0x2f143e583fd0e2a 0x25f424d84cb0a9a 0x307e03183db09ce 0x1c4c58587c71725)) (q (w 0x1b7c7c486169727 0x126c82a88f90b92 0x284449f8ff11cd2 0x1ff44f888510716) (w 0xafc4508b930ec2 0x25744428c1f1252 0x18c337897d133a 0x139c07580f301e2)))) (q (q (q (w 0x22c25c9c23707b6 0x389453088a517ca 0x21dc4608a609163 0x318e6e0886a983f) (w 0x438c60f80f11162 0x22c635e84e701e2 0x15344388e9b0f95 0x2194631849b14e2)) (q (w 0x219643b886f057e 0x307e21984370a7d 0x2404631c6bd1c55 0x1a3c1ad894f183e) (w 0x22c443285311c4a 0x139c5c986630d7a 0x18fc11b80f10996 0xf6e487835b87b6))) (q (q (w 0x237a432c5e920ad 0x269c47d90e316c2 0x434434788fd0656 0x1ddc35e86631152) (w 0x17343c848b18e2a 0x51475a87950836 0x1b7c0bb890702ae 0x3a407783771fba)) (q (w 0x14b44368fc31f36 0x22c428385310a3e 0x1f043e1871f156e 0x153420283ff0f96) (w 0x242c265849b178a 0x244c35e864511fe 0x139c4828063111a 0x18e1ad823707b6)))))) (q (q (q (q (q (w 0x2aca07bc84301ed 0x125430b86150baa 0x133a0abc7951f12 0x18c42f43db895e) (w 0x16ac34c8a4e8bab 0x1a6627388550936 0x3da3c8c40509a5 0xac39a486d87b6)) (q (w 0x21b419d8a288e6b 0x1cd424d89c90f22 0x126c527886d8542 0x17240bf8c9a911b) (w 0x14c41b38e69161e 0x20fc07a90fa9163 0x1f4c4fa87f91162 0x215c3e087bf0f8a))) (q (q (w 0x1b2c32a85a70a9a 0x1a64423888d109a 0x126c31f885b1086 0x218c42484e710aa) (w 0x1a6603182370baa 0x27244fa81271081 0x215424d8863149e 0x18c34c884b09ce)) (q (w 0x435486841278baa 0x1a6632288450d82 0x3b32446c51114a1 0x22c632288450d82) (w 0x2ace24d82a11451 0x211c4268b0f98a6 0x1af433190e30d32 0x2e4e60f894e8d33)))) (q (q (q (w 0x30b463182411202 0x1af432286630a62 0xdfc14e8ba2985b 0x27241d983b906f2) (w 0x15343e587bf0eee 0x314c616883f01ea 0x211442184cb075a 0x1a64425866310b6)) (q (w 0x139c42a849b1092 0x175409386bd046e 0x141c574423780c6 0x8dc42690d11162) (w 0x215442288490936 0x18c2ea812709ce 0x49e274897880c7 0xa94417423780c6))) (q (q (w 0x46c7e645d58542 0x1694244805e8d33 0xa8c109482f8822 0xaee60482ba9163) (w 0x1fb2574cb2d1135 0x3d43724ba39f9e 0x13ac11b40ed81da 0x3b4810423780c6)) (q (w 0x30b615f889a81db 0x3a5a629c6491a8d 0x3e2a631c12f170a 0x67c0ce88ad17e6) (w 0x3c479e423b8476 0xb7a5f9c2bf115b 0x1c2c53589c913de 0x326e0788e5b0e1a))))) (q (q (q (q (w 0x100c4e04cd790be 0x18ac31c830899ef 0x27c478d87609a6b 0x20de24e88369a8f) (w 0x22ce255861f1165 0x397615f8b2910a1 0x3a6e4e989c91ebd 0x18ea752ceef16c5)) (q (w 0x6842228ebd8966 0x3744264419f833e 0x3c560068dd09d9b 0x1d667258759099d) (w 0x34e16380d31d15 0x3a2e4358bf3108d 0x274443d8bf310b1 0x326c4374e8b9d16))) (q (q (w 0x322745ce8b1096 0x3034092804d014a 0x315c183818b05a2 0xf1e71c8c1f078e) (w 0x129c1e390451d15 0xa3419582870502 0x239c50589012116 0x307c28f819f21a2)) (q (w 0x38e47928fc320d6 0x389433185450996 0x21120cfc63d09d6 0x132c434823b1a8e) (w 0xf1e2d88a768477 0x141c1bb901f13e1 0x13ac1bb823b1de2 0xe8c33183ad1c4a)))) (q (q (q (w 0x270c3864845833e 0x21bc48e8e5b01e2 0x1724422884b11c2 0x329c1d0884f1b26) (w 0xddc1d183ad0476 0x67e71284eb033e 0x8ee11c823d0751 0x5c1f281190991)) (q (w 0x3604222801b0022 0x36416a43a98bba 0x3b4a06cc63b0992 0x21160788e5b170a) (w 0x21a618481d51e09 0x21164bf884510f5 0x226a6a3c6431ced 0x30de15f858f186e))) (q (q (w 0x2d9a73bc46f10c5 0x4d2745cc970fb6 0xcec0788f1ba10e 0x3d7e38681329ea3) (w 0x23ca735c5311cd5 0x27c40978fcb06f2 0x1ac5af87150eae 0xafc26989c50f5a)) (q (w 0x166421248f38806 0xafc19d88ac9f17 0x3e6e15a883c915b 0x24027dec4eb108d) (w 0x32ec3464fc3983e 0xbb47e5c2f30c66 0x3f36662852d098a 0x24342644fe586c2)))))))) (q (q (q (q (q (q (q (w 0x76c64b490d8b06 0x6b41f78570a10f 0x147c29687cca113 0x42462018e30a11b) (w 0x169285dc5e90b89 0x43562fe81fb0822 0x3ed65fb83771f69 0x41f2870c0d70231)) (q (w 0x3bbc415507d8b52 0x17ec60f8c4c9057 0x25cc554890519de 0x13ac42a807513a2) (w 0x239c4b888c10996 0x23ac15088af0656 0x29ac3e98ae89553 0x1d40d582150e5e))) (q (q (w 0x13ac70d8855120a 0x23ac1508aa91236 0x27cc2e489711182 0x285a554c8af0656) (w 0x6ac7a84bbb9776 0x361c415891a989b 0x23ac03a8c4d120a 0xbe2415c9711182)) (q (w 0x100c31d82bd1652 0x3fc425d89730ace 0x41ac1bb882b0cc6 0x14c443b89310c7a) (w 0x13ac426482ba11a 0x111622283e49653 0x386e1c0909b025d 0x38c27a8c7d31901)))) (q (q (q (w 0x3f5c75c508d8bd2 0x124c288854e9d73 0xa4e14983b6a137 0x2ba275cceb906fe) (w 0x1a3c4f9832b0b92 0x2a4a574c6630356 0x170e1ca89ed0b86 0xa4a4f6ce9b0de5)) (q (w 0x3a6c3df4293870e 0x43b670e8c02a1cb 0x217642e861b08ed 0x1322879c1fd1db9) (w 0xe2444a50ff821e 0x2e1e5c3906aa213 0x3f2e0878fcb1895 0x1d92888c5c31129))) (q (q (w 0x250c0b98e6f0c62 0xd9c298810902fa 0xecc14e8f9e8ecb 0x3a6c44549438772) (w 0x1cfe39f8518a227 0x445603683ef1971 0x43ea7d0c5311f41 0x1a46695117a22a)) (q (w 0x17b42048a0899a7 0x27d44e48194a233 0xcfc14c83b8832b 0x16142b285b2a237) (w 0xfa42e481a30b06 0x1cc6358617042a 0x1b643bd4c6b8546 0x15242858cca8db3))))) (q (q (q (q (w 0x3d452f477b8a9a 0x3f5c1bf901c94bf 0x40ea80ec7451286 0x16ec306503b87fe) (w 0x3f5c4a1511d8b72 0x108401283f0a23f 0x426c80e4025884a 0x3cc07586e8a243)) (q (w 0x107620e84d2a247 0x2162876c9f521d9 0x11542be512580c6 0x449e253845588b2) (w 0x41ea54bc377152d 0x215a83dca790736 0x211c4258859210e 0x2d562018b54a253))) (q (q (w 0x2432895c6e51fad 0x235c7eb45bd8b7a 0x44b608b87c8921b 0x447a015c02b0845) (w 0x3b9288fc12f11ae 0x183a772c4031732 0x235c5df512f853a 0x2efe393872b0dba)) (q (w 0x1672037c2a300dd 0x134a5e4c59b1792 0x3264677503ba076 0xfcc2644c9995aa) (w 0x3cde0e48f36a263 0x2fba899c2810449 0x163c48751358522 0x163e2758985131e)))) (q (q (q (w 0x163e2c784eb11e9 0x3b4c44d826d01d9 0x1d5c0338afd1622 0x3a2c4408b5f0e6e) (w 0x76c15f8e690fca 0x263c487893b210e 0x210c275898511ea 0x21744c740ed8252)) (q (w 0x2c463378a1d15fb 0x1b2c745c85d1269 0x2c463378a1d1622 0x163c2dc85c901d9) (w 0x27043e840ed9622 0x6ac2018e4b0b1f 0x261447a898f121e 0x314c6be51378b92))) (q (q (w 0x44dc42e89a313e6 0x13ac4c7893b124a 0x30da076cb1101da 0x1f944d187570cc6) (w 0x263c487908714b6 0x2e2261bc98511ea 0x76c5c4c7e50e6e 0x23d44c7890f210e)) (q (w 0x217447c5137930a 0x2e24843513991de 0x296e52d81db1312 0x1d7652d875d1325) (w 0x268a2c7c4030b1d 0x26fc7254a5b90ba 0x17244d68ab2937f 0x6ac331849b137e)))))) (q (q (q (q (q (w 0x243c4c288f5131e 0xcec06d889c9713 0xb0c0ee80f6a277 0x1f8444d82e3192e) (w 0x1eb43d489ad0eae 0x22cc26484cd0c62 0x44ec44085310212 0x422472583e90b92)) (q (w 0x2e244d1858f0ae2 0x243c2b081ab0806 0x25e44c288f5131e 0x3b607684eb0252) (w 0x21ac07bc0f11035 0x100c89c88e31c4a 0x133607688ef108e 0x24d442c8e251089))) (q (q (w 0x225a2b8c2bf13a2 0x27444c9858f8b86 0x133607684cd0ae2 0x15c648489d111bd) (w 0x190c79444cd899a 0x2c4447a88e11037 0x67c237884c908b 0x211458880ed217e)) (q (w 0x18f47944b89899a 0x67c49a4f2992f2 0x2c447948b89131e 0x2e26237885e833f) (w 0x16c41928f591251 0x211458880ed1712 0x246a0cfc19f099a 0x2c440cf89791036)))) (q (q (q (w 0x16c4830419f899a 0x1334588819f131e 0x212423788de833f 0x3b40cf84cd9212) (w 0x152477787be833f 0x67c1e38c369037 0x23e46c788f2878f 0x23bc47888ed108e)) (q (w 0x1d763ae82bf1882 0xf1e076819f078e 0xf1c89b86bd0eb9 0xf1e2b880ed033e) (w 0x15c64e48a7d1dc9 0x1534032806b0f7e 0x126c3aec4031576 0x23b447288470ac2))) (q (q (w 0x23ce3318b0e908b 0x23ca587cbe5173d 0x4252422c84508de 0x23bc42c88f397ca) (w 0xf1c076819f108a 0x14c45548900908b 0x215403a8c4d10ee 0x21144b888eb12f2)) (q (w 0x21160cf80ed0cc6 0x218a554c7010e8d 0x31362378c379eb2 0x264c42c8be507b9) (w 0xf7689c8c4d12fe 0x1f4c4e488b31351 0x40a43ed8214989b 0x21526c7c2a10fb7))))) (q (q (q (q (w 0xf744b988eb08de 0xf76076819f108a 0x211642f86bd186d 0x44e261bcb0f11e9) (w 0x211461b86bd161e 0xf74076819f0806 0x264c5f281e8986f 0x25fc47788590d7a)) (q (w 0x67c61b898f1316 0x7a61ee83c701da 0x1d435e8d8f12f9 0x23ac4bc88550356) (w 0xf740f4897312e2 0x3b426680ed033e 0x67e27388f481db 0x13a40f4c4e710bd))) (q (q (w 0x22021eec0ed078f 0x28e4712832b19ae 0x13360948a5b0a4e 0x29f45748d051345) (w 0x1cbc3968a6b0fa6 0x133449d82a1042a 0x100c29389850356 0x67e0cf84e700ea)) (q (w 0xa840d580750fb5 0x2c444c288f51346 0xf740cf86c90d7e 0x139c4c7419f81da) (w 0x243a0cfc0ed033e 0x3b40cf83dd89ce 0x67e7de88f481db 0x21a467b8377154d)))) (q (q (q (w 0x1f6e59e88f4899b 0xd847e5852d1989 0x3ae46a686e49473 0x1b4033877716be) (w 0x76c8438d710fca 0x3d644d18a33124a 0x100c51c893b0542 0x261446a899512aa)) (q (w 0x19e46d888111ea 0x126c0338e8f10bd 0x19e201897911ea 0x44a424d8ae10fc5) (w 0x16c419284eb10aa 0x100c56588ea9467 0x273c5e1891a9597 0xc945198acb00ea))) (q (q (w 0x100c07685b100ce 0x132431584cc80cf 0xbb401e832b0d12 0x26140878d55187e) (w 0x3e72266cb890592 0x1fcc10684210ad6 0x1f8c53e87371686 0x100c0ed90870fca)) (q (w 0x126c26689250542 0x3b44bc898511ea 0x2152076c0671622 0x21744be420d908a) (w 0x13ac237820c899b 0x19c07686bd2272 0x13ac6e0885880cf 0x19c4778973131e))))))) (q (q (q (q (q (q (w 0x1db4385911e80cf 0x836274885e81db 0x100c2748b3d10bd 0x19c47a8845931e) (w 0x2272033c06709ce 0x142c3c94a338b86 0x1a5c21c84af028e 0x1e4488a8f9d0dbe)) (q (w 0x2adc3fc873d076e 0xcfc19787771392 0x1efc3e187c50be6 0x15343b48ab30f96) (w 0x51e1508c330936 0x1f043df886d0ff5 0x243c298849b0a9a 0x26140a3888111b6))) (q (q (w 0x1a5e0948955132a 0x17a43bb8a651e5d 0x198c2a687690f96 0x220446d80628f27) (w 0x1e4c4d181470d2e 0x26144ca89550542 0x1d9403146978936 0x1f4c87d476591b6)) (q (w 0x24923fdc7c10f7e 0x1efc695886d93ce 0x1d46d4854d01ce 0x24ec24d8a3910be) (w 0x43ea51cc8f50d2e 0x1efc3ab87d314be 0x26544aa87cb0f82 0x261451c890f0a9a)))) (q (q (q (w 0x24ec3b288810936 0x206a3b2c8f50d2e 0x314c835892506ee 0x3ce48688cff0a0e) (w 0x24ec3b289a30c8a 0x25e403385b50d2e 0x17da34bc8f511aa 0x1a443f88d7d08d2)) (q (w 0xcbc2e482770e86 0x3e74756832b067e 0x1ddc3fc83b70772 0xa844ca87cb0f8a) (w 0x161c2a689a30cc6 0x33ec7ce47658936 0x126c1b68e6f0b92 0x220251cc66312f2))) (q (q (w 0x28744d18a390eca 0x1d9647a89790cde 0x3b2c51cca331249 0x15341f787fa94bf) (w 0x217c3fdc0751572 0x1d9434a86d514be 0x23d44c2899512aa 0x445a3b2c9790936)) (q (w 0x1efc3e187d3156e 0x15344ca89550f82 0x297e4c289790936 0x2274532d0e50a99) (w 0x3b3c3e54acb924a 0x2b2c17a889d0a9a 0x1d944878a5f143a 0x19c2c3866f0936))))) (q (q (q (q (w 0x23d44c2899512f2 0x34044d146978d2e 0x3e742b582148ecb 0x15ae24d82a11972) (w 0x1fe43c58ba71312 0x1e2c5d3856a94bf 0xa843c9456b8ff2 0x1e4e6e088630936)) (q (w 0x141c59191130f7d 0x1a3c1ac8b929597 0x23845658ae99202 0x229447c8d870cc6) (w 0xeb431f84cb0f26 0x198c574479380c6 0x19c3c98696914b 0x2294415891a8f27))) (q (q (w 0x230442a897d1b0e 0x18fc26580630f26 0x13ac1d680670d2e 0x13ac03147938d2e) (w 0x1a5a452c8db1057 0x43a2565c0671056 0x19403586e50dd2 0x11d43fc83db1b36)) (q (w 0x1f143bb89c913ea 0x126c2a687cb0f7e 0x23b4472819f10d6 0xcac559419f91e2) (w 0xcac559819e95d3 0x67e03388a51f9a 0x20fa588c3771db9 0x370442b885b028e)))) (q (q (q (w 0x67c56541479882 0x3f120cfc6970f26 0xcac1dc844301de 0x18c42a8c331f9a) (w 0x25d44a288a510ee 0x13ac47582a112e2 0x19c34b8793033e 0x1e4e5409018833f)) (q (w 0x3652452c4eb0d2d 0x229442a80752212 0x1af4475897d0542 0x1f22565c697033e) (w 0x2e2c0818e171b82 0xc240fc8ad515be 0x18fc1648ca31f1e 0x297c5f44adf80c6))) (q (q (w 0xe0c4704a5f828e 0x1d452f4b3d91f2 0x2b7c59e814710c6 0x365252fc06706ee) (w 0x218c56fc2a100ea 0xa5c8954147828e 0x27241db83b307b6 0x1ac3e587bf0eee)) (q (w 0x126c6cd854d00ca 0x23c4472886b108e 0x18c2bd8a5f028e 0x2b2c27586bd00ce) (w 0x21320a3c697033e 0x24dc24d88a50ff6 0x2844471892b1266 0x51c34b866f0d96)))))) (q (q (q (q (q (w 0x1c34798870a8ff7 0x3e2c09983ef07fe 0x213424d80751ae6 0x238c4958933126e) (w 0x1fec0a380631fca 0x1fee34b84eb00ce 0x28144988fe51055 0x19c34b81470ff6)) (q (w 0x2c9234bc4e7028f 0x24ec19587fb8542 0x18c42f8f6f198a 0x23d40a3852700ce) (w 0x22960a384e90d2e 0x43cc0fc8ad51845 0x36541bb8c831dba 0x443a502c2c911aa))) (q (q (w 0x4cc38589c913ea 0x217c03a885f1276 0x1b3435f89a311ea 0x13a40a38697114a) (w 0xe3434e4147828e 0xfac52846978cc2 0x229624086008d3b 0x39ca52fc49b2239)) (q (w 0x259a565c5ab206a 0x45c6394b3d89c6 0x2cf659e89949713 0x364c45785771975) (w 0x2e4e1928c9f16ba 0x19e25e1c7d31a45 0x75c4c64b099612 0x308e271896c931b)))) (q (q (q (w 0x3d3a61bc4e31231 0x1f847258ca5035e 0x13443d287a90fa6 0x19e47b9861b0cb6) (w 0x1f442eb84030b96 0xe046ca44d1901a 0x3cc4c682fa987f 0x1a82641c2bf01d6)) (q (w 0x184a350c39303c2 0xd943494613a006 0x8842bb81d29977 0x14dc7c845778452) (w 0x335e273896a998b 0x139c4404cfb89c2 0x7a464d90b89a9b 0x1514347832b1a9a))) (q (q (w 0x1b34332851d1462 0x31fa0c3ccfb030e 0x230c1e988390522 0x263c4d180751f9e) (w 0x331436684e711aa 0x18c3478365030e 0x199428e8a310252 0x23d228eccfb0d9a)) (q (w 0x1b3427388d5175a 0x39ac1e381870a3a 0x2ff20c3c6cd0cca 0x18c033451d975a) (w 0x1b345d680678a3a 0x7147e783ce8a3b 0x263a461cd2f06c2 0xea462984e714b6))))) (q (q (q (q (w 0x18c2938e6b0d16 0x1b340c3851d1186 0x189c6278ca6830f 0x38fa1d4c6cd0c66) (w 0x435c1e888390522 0x217c4c789a31f9e 0xea434984e70bbe 0x230c03186630a4e)) (q (w 0x2eb403381870d9a 0x139c46a40678d9a 0x34bc3f38c98830f 0x100c4c782371d46) (w 0x1c472f89c50e16 0x1b342aa8d0b1346 0x217c0c488390a4e 0x61c03384e70a8a))) (q (q (w 0x214114406799f6 0x6747b641879dc2 0x83211bc5650b4a 0x19e03384ed0252) (w 0x2fca1d4c5f10d3d 0x103c76f44ed8692 0x4841f0451d8bf2 0x172c0da469f8246)) (q (w 0x8409746cd8ba6 0x102c37847e78266 0x1f9c374440b83c6 0x1dc44e9870f19ca) (w 0x3a245d848c38eda 0x10e02180451baa 0x34c3f381330e12 0x2eb674d8e1b0e16)))) (q (q (q (w 0x1a4c34886630da9 0x31fe0c480cc97fb 0x18fc2b285a70b35 0x35561a3909e99f7) (w 0x35c60e48c670f4d 0x31aa6c7c5090861 0x1fa42ed4c6b893e 0x126466845db8e86)) (q (w 0xd0c51f82ec8fd3 0x1602668c2d70656 0xc6c6174d938b4e 0xf3c12d8247165e) (w 0x30be1d088bf07a6 0x7e43f6828b02b1 0xcf406d4d958472 0x19ec32d8f1e9b53))) (q (q (w 0x18326eac5131a32 0x15842684e179e9e 0x38fe60d83ce89a3 0x35c0924e738306) (w 0x3a3e2d58ebe9d13 0x89c686808118c9 0x26a2686c69903e6 0x1c2c53589c91402)) (q (w 0x2806078812f0e1a 0x1b4a751cb771b45 0x134c48182ed0d12 0x141c2a487bf1392) (w 0xe945c78ad09d73 0x237a568cedd1d72 0xe9c6e1884915be 0x164456283230cda))))))))) (q (q (q (q (q (q (q (q (w 0x37c00c863f0caa 0x67c29a830921c6 0x82c06f843d0c7e 0x120471483fb0992) (w 0x16c5da8433001a 0x67e87180e101ae 0x214c191cdc111d1 0x1644646819e8b23)) (q (w 0x18fc1fe8ad121c6 0x82c06f801909ce 0x120471483fb0992 0x16c5da8433001a) (w 0x13ac1d680e101ae 0x82e0148e9e833f 0x8fc0ce90511815 0x18f435e908a847f))) (q (q (w 0x67400a88ba8b23 0x11347ed48bb8342 0x172c305802495a3 0x1e3624f878c8c17) (w 0x22a220bc41709bd 0x405c55648299052 0x2b7e27187b09153 0x2fa603a856b17d1)) (q (w 0x134a646c0751b35 0x28f42d24eb987fe 0x6840ce863f147b 0x17344ab8ebf8936) (w 0xffc3fa87951192 0x1f4c25683fd0806 0x40ec26784d312a6 0x22dc00a800f0032)))) (q (q (q (w 0x272456448b7919e 0x51c7ef88d4919f 0x132c0d0819d002a 0x1f4c3fa8ebe8343) (w 0x23642e5856d11aa 0x100c1f788c90342 0x134c45b861f07fa 0x6862b488cf099e)) (q (w 0x8fc6058fdd1769 0x1ef20cec19d002a 0x640ce823f9ec6 0x23142658015001e) (w 0x3c00c89570342 0xd2440e419d802a 0x22de55482a68343 0xcd430b860d04de))) (q (q (w 0x67456f48c58b96 0x235400a8019001e 0x1d2e3a582a6833b 0x255a464c26f0c19) (w 0xe346a948cf89c6 0x2b7e2848db29553 0x29ac3e98b2d1199 0xa845d441b18362)) (q (w 0x67427388c0965b 0x2ea615283b8833b 0x19e275fc0450261 0x3b2e2e4877d1f7e) (w 0x64007819d12ad 0xd047cf400f802a 0x4fc0b640159286 0x3b3e1648d02833b))))) (q (q (q (q (w 0x15b2772c5ab18c9 0xa1c30144198832 0xbb2794c5a10b36 0x2b3a797c2c916ee) (w 0x3cc682285ad0d96 0x2d7c3f088271e75 0x1e8c1ea4f398ebe 0x6bc7d64f3b879e)) (q (w 0x13227b6cbcd068e 0x3dbe28385131b56 0xaf47b7901f05f5 0x1c7435387a10f9a) (w 0x2cac3dc81d514ee 0x18fc2d5859b1e52 0xf841f38ee51fbe 0x10ec46783e507c6))) (q (q (w 0x3eb60078441086a 0x2b3a7dec4e70f99 0x3d647de4fbf8b5a 0x1f327e5c7af1f8b) (w 0x3eb43de84e71ec6 0x10d421d88cf1ab2 0x33ca7d6c00f0882 0x18441a64cf39362)) (q (w 0x15ac5db867f034e 0x27646558ba70ff2 0x172c24d870d0e22 0x362c29a81550266) (w 0x51c3d08f6f19e6 0xf9c0ff85a70f3a 0x1d416b83e30f32 0x13ac3e48fad0f36)))) (q (q (q (w 0x233c6ac83e107ca 0x10d421d84e70f9a 0xd3631f800f0882 0x90463a8237039d) (w 0x36ac7748dc3171e 0x15ae164863f003a 0x14d4591829f0991 0xa7e0aa866f1ede)) (q (w 0x51c76785a71e51 0xa7c3d04cf38c7e 0xf9c1a6856b19e6 0x3eb43cd807507c6) (w 0xf841f284eb0f92 0x139c3e688cf1ab2 0x3c22084350876 0x1e847b78b22853f))) (q (q (w 0x1ee43c581370f8a 0x3d644e784250f5e 0x126c14f87bd0806 0x1f2403a84e70f9a) (w 0x35641f283e109d6 0x110421a843b119e 0x4de7d6879b001e 0x17242e58e1319b1)) (q (w 0x72c2f38582853f 0x160c12f8c28869b 0x2d34462456b9dd6 0x1fe43df84d1068e) (w 0x126c4d487a91392 0x3fc43ce87cd0f7a 0x18f43628f3109ce 0xf841eb879907ce)))))) (q (q (q (q (q (w 0x10d421d88cf1ab2 0x1f3c102800f0882 0x3ca2462c3ad026e 0x3f143de863f0b56) (w 0xf8c1f388c50f5e 0x10d421d88cf1ab2 0x19e2462c00f0882 0x27643128e4b05b2)) (q (w 0x196481487dd0fa6 0x37ba16cc5610b96 0x1f4c4ec87f90b6e 0xbec5d5875b0ebe) (w 0x7542cd82bf0bd2 0x3b947ef85ab0f72 0x10ec4678d5907c6 0x172c09b87cf0882))) (q (q (w 0x10d43378fbf0f3a 0x1e7c1f3800f07c2 0x3d8426845b7918a 0xf5c31e85b70f7a) (w 0x110421d88cf1ab2 0x10d43378fbf0f3a 0xcf41f3800f07c2 0x4dc3e788c50f3e)) (q (w 0x1ef431f85b687af 0x1e741eb87af05b2 0xf841f3866f1f7e 0x10d421d88cf1ab2) (w 0x4dc3e7800f0882 0x24042838bd285b3 0x1ebc33186bd208a 0x1ef427387cd08ee)))) (q (q (q (w 0x233c6ac81371056 0x3c22084350876 0x3f2a1ebc2d90f42 0x20ac3de83d70c7a) (w 0x233c6ac82d90f42 0x3c22084350876 0x3d8c6ac42d9826e 0x10ec27387cd119e)) (q (w 0xf5e0078441086a 0x126c17d8fe70c19 0x166c2f484e70f9a 0x3f7c2d587b903aa) (w 0xf5c3de863f1dca 0x1e847df879d0b96 0x233c1f183e107ce 0x3c22084350876))) (q (q (w 0x8fa16cc2d90c46 0x356409b82d91056 0x110421a843b119e 0x10ec2208fbd001e) (w 0x1f2211fc00f086a 0x132427580e7212a 0x196414f89dd0a0e 0x3ca42d381470f42)) (q (w 0x1ebc7ac87bd0c7e 0xf941f183e107ce 0x233c6ac823f0f36 0x10ec27387cd0936) (w 0xa7e0078441086a 0x270c3e4870d142d 0x4dc3e780e70212 0x3eda16cc23f0f36))))) (q (q (q (q (w 0x18343a183ff0806 0x1e1c3fa861116d2 0x1f2465580750e5e 0xb6426484eb0a0e) (w 0xd241a38335003a 0xf941f08799103a 0x1f3424d88cf1ab2 0x110421a843b09ce)) (q (w 0x6ac14f8695001e 0x8fc3cd81370f9e 0x1b14656401d8b96 0x1ee468383a10612) (w 0x13ac3e489cf161e 0x1ef430082010806 0x2b3c1a685a70472 0xf9c337801d19b2))) (q (q (w 0x356427387cd07c2 0x1e6c14f863d119e 0x10d409b87cf047e 0x7600784410876) (w 0x1af47ca85a70ca1 0x743d081470cc6 0x4dc11f84e7053e 0x233c6ac83e107ce)) (q (w 0x3c22084350876 0x4de2f5858a803b 0x255a11fcfd514a1 0x7cc2da401d803a) (w 0x6a14fc5a50b36 0x1594207863b0a06 0xd361648c7285b3 0xf5e07284b51771)))) (q (q (q (w 0x1d438882a11afd 0x19a475e444196c2 0x1d473e871088ef 0x447a268cb6107d2) (w 0x36f22dbc7770e2a 0x12b440046518be2 0x327402c8c568f33 0x4743d8479b8592)) (q (w 0x3ac36e479d8236 0x33944f887088dbb 0x27647d847a19882 0x6ac86147b194d6) (w 0x1a0417647bd81d6 0x144c69647c98c66 0x1f767b1897c8f9b 0x138c4b7880189ce))) (q (q (w 0x1ac0328570918b 0x1a4482487108ae3 0x199c07384c5025e 0x1b4c24d90af06b2) (w 0xa4482582ab056a 0x139c4be88dd0452 0x3a8c85786d286b3 0x126c6cd897c919f)) (q (w 0x1e454649cf92fa 0xd6403089ce951b 0x237417488cf03de 0x16ac7f8886309ce) (w 0xd62467c83d1346 0x29543d7807903ea 0x218c0df883d119e 0x2e444d185ab1fe2))))))) (q (q (q (q (q (q (w 0x139c4be88c51326 0x268c27588631226 0x2f846e088f886b3 0x233e1ff89c4918b) (w 0x124e249850f0a9d 0x13ac1ac88c510c5 0x39dc4c943599346 0x2eea4e7c5a7118b)) (q (w 0x2f945964b69857e 0x98c70988c4965b 0xec26381d10396 0x23e4271896f05ae) (w 0x24fc596897c8077 0x68c273886300ea 0x12cc0a94b2d91f2 0x3c6a5c8c4c902e2))) (q (q (w 0x3c45a74bab8692 0x4ca5a7c86300ea 0x2b3a5ddcaf1170a 0x25f25f2c5a70aca) (w 0x23e443184e71b96 0x23e45f288c49853 0x20f25f2c4e312de 0x9840b9817f1aea)) (q (w 0x2f941f48ee304be 0x23e4431807512fa 0x31ce1568c1a97cb 0x20f40bf90db019e) (w 0xcc01b85c91442 0x237475d857d224e 0x273c47c897d0346 0x10cc1f984c91c1e)))) (q (q (q (w 0x25bc43188f917ca 0x144c5a748dd89c6 0x3401e8b90939f 0x7340e8823d04be) (w 0x273c44288dd0d72 0x25f447c82d7134a 0x30a4596803b09ce 0xec03188c48077)) (q (w 0xb5c4d184e312de 0xcf458f403b91f2 0x268c275803a807b 0x74627589a28077) (w 0x2f12462c2bf2181 0x31dc09948dd891a 0x2bc20f1c06503c6 0x187462149cf8eae))) (q (q (w 0x1f5c3ab881505ba 0x28862e58e4b0fb2 0x264a58fc0eb1d3d 0x20044c94b2d9ec6) (w 0xb5c271896f00c6 0x3a7a400c1d11346 0x2a943f383db0722 0x25744948b4f9dde)) (q (w 0x3c025c8c9c910c6 0x3b9c45a89890abe 0x101438a87d31722 0x1f2c3e087bf07fa) (w 0x264c2a68bc50b56 0x2f3c24d82051ec6 0x2f844d288a10346 0x74401d89a31002))))) (q (q (q (q (w 0xb3c123403b86b2 0x1ccc5b343599efa 0x1594439473380ea 0x35c06e81689003) (w 0x3c41a482e29723 0x13fe27f8152979f 0xcd44c64be182e6 0xd2c2e9867e97cb)) (q (w 0x112622483f09853 0xb8a63bc5651b25 0x33ea66cc24d0496 0x33ce2b28eb11bba) (w 0x2c8615f80f11641 0x1aca67dcdb11661 0x1ac42d24c139826 0x139c7b189048d63))) (q (q (w 0x341c41589089a0f 0x20ae27189031222 0x76c7f58f391db1 0x35d627189029223) (w 0x136c6ca8c2502b1 0x46600581189aff 0x1f7e5af87df16e1 0x28225b8c49f1ae5)) (q (w 0x204c53e87d50832 0x241a20cc561101a 0x27644fa8bb71cc2 0x196459187c10f7e) (w 0x1ac2134a099056 0x3984716890707de 0x27244fa8475156e 0x242c47f87bf0f86)))) (q (q (q (w 0x1424287849b0cb2 0xf32504c82b1412 0x237a6c5c6b320fe 0x3d8c64689091fe2) (w 0x241448786c50936 0x13ac42443dd87ba 0x240c48783dd1b27 0x3656162898c87bb)) (q (w 0xf7648784e307b9 0x2d2e0be8b4b208d 0x20826cdc4e3121d 0x1f7e34d88270fbe) (w 0x185a2e3c5c7136d 0x28242a64dab8536 0x244c24d890f1206 0x243c6cd8d9307ba))) (q (q (w 0x30ec6398b5a87bb 0x243c1ee90b696b7 0x28fe0aa8a3e87bb 0x1412639cc7b0a9d) (w 0x19436f4c7b81c6 0xe0c34d4d9380d6 0x36c6415890e9b37 0x372e323884f20d5)) (q (w 0x3776360864720c9 0x137a6e5c6c11b95 0x1032181c6390606 0x11e2108427008e) (w 0xc32206c3951d6d 0x108632782d10242 0x3e2a08cc0130231 0x19a46db4def80e2)))))) (q (q (q (q (q (w 0x39861fc8d3a9b6f 0x1ad4778828b1579 0x12342a64e778cc6 0x3aee6c987949cfb) (w 0x1aea75ec0df0d4d 0x350a26cc4d509b2 0x1fd46a1c7d313b2 0x180a767c5cb0c1a)) (q (w 0x16a47f94ed98516 0x301c6824ee38aca 0x3cc36e4c079c02 0xc6412d90f08dbb) (w 0x21d2780c2211dcb 0x240c798c85301e2 0x2ed423f8d9c9e73 0xfd4049846688ff))) (q (q (w 0xe141bd87008127 0x3dbe14583109b3b 0x65e32681f9032e 0x34827cac1211769) (w 0x12d431d831f0206 0x3eb616485650c9a 0x9947d8c10305e1 0x7e412381c50afe)) (q (w 0x3eb400c82c90aca 0xb2406b830c9f6f 0xbc27dec64d1f6e 0x3efe0e2857f04ca) (w 0x3efc1238f95032d 0x21cc2ce84811f7a 0x4c00c8fad1f6e 0x6616485650c9a)))) (q (q (q (w 0x3e562c087a707c1 0x166c0fe83e30392 0x22ec00c85650b3a 0x72400e4fad8c9a) (w 0x13042c04f959f2a 0xe9431d81c51f7e 0x65c1888c250d5e 0x3e540fe887300b6)) (q (w 0x22ec00c82c90aca 0x3e520cbcfad0c9a 0x6600785650032 0x130632684131bfd) (w 0x662b281970032 0x40ca0cbc6db19a9 0x1abe1648f072086 0x217c47a84411275))) (q (q (w 0x217a439c5a90b4e 0xff42d485a70fb6 0x3c2ca864d0d5e 0x68c43945958032) (w 0x169c2ca896a8d5f 0x118400845958032 0x11867308f3709fa 0xfcc264852f02a1)) (q (w 0x3941eb82d90a06 0x18ec23083e30242 0x104c20784b114ae 0xb242b2864d0b2a) (w 0x7e47b742d9801e 0xb243268247046e 0x542207c2d9001e 0x103c0e282f106d2))))) (q (q (q (q (w 0xb2407283d70a06 0x15943268ac50206 0x23d43fd893a81cb 0x31d411b415190be) (w 0x2e3c1a88b7707af 0x3c164864d1a42 0xf5c123440f85b2 0x54218fc31f07af)) (q (w 0x39408d8103081e 0x118600c85a70b52 0xcac27ec6af05e1 0x39408d82c908c2) (w 0x396081840f0032 0x1186336843d0c05 0x18ec5c7831f05d9 0x3c16485650c9a))) (q (q (w 0xcac0a8431f85b2 0x1656296869082a3 0x91a0a8c15109f9 0x19341eb44fd98ea) (w 0xf5e16c800f0592 0x16a42d382c902a1 0x71477b41518032 0x3e1408e81508d5f)) (q (w 0x7f42d28603074a 0xb6400782c90c9a 0x1abc1eb82410866 0xf5e207856507e6) (w 0xf5c1f28f0702a1 0x394007840f063e 0x180c1d2830882a3 0x3c164864d0482)))) (q (q (q (w 0x7f42d284fd03fa 0x19340a88117086a 0x39416c800f0592 0x15941f986af0866) (w 0x2ddc0e28b5c82a3 0x11dc76c431f9f9e 0x1d450243d7802e 0x169c2d488f50542)) (q (w 0x29cc34d440f8032 0xa8420789a10cb2 0xf5c2fc88f51346 0xddc145831f1276) (w 0x54400785a90592 0x19340fe85a50bd2 0x642d382d90aca 0x19340fe82c90612))) (q (q (w 0x17e423b801682a3 0x169c0a8885e85b3 0x47463640198032 0x66164801902a3) (w 0x6400e81170699 0x251c637401981ca 0x2ad2072c2c9171e 0x41dc2ca434d8db6)) (q (w 0xc441d28ee321be 0x7f400c85650c9a 0x437a188c5dd0cc6 0x198c2ca43d78aca) (w 0x41dc12f907c881f 0x642b283d7081e 0x5c18882cf0bba 0x302c76384ee8623)))))))) (q (q (q (q (q (q (w 0xc4402d811d0246 0xc4600b81fd0bba 0x13243188f9110e5 0x154c6f1816f21c2) (w 0x119c11e85590aae 0x68c83b8ed10396 0x13bc6c085250b06 0x5c00c811d0246)) (q (w 0x19342d08c0b1dce 0x26821ebc1fd0aca 0xe84487893b007a 0x31b418382bd06ee) (w 0xe841e5403d83fa 0x160c0d1803c881f 0x159460580191b02 0x3c18883d703fa))) (q (q (w 0xe9433843d7803a 0xf5c2f08247086b 0x159432685a50bf6 0x3c00e801703fa) (w 0x11de6c0857c87af 0x3dfc0de9101048d 0x13f632685a91d42 0x2740b7855908cd)) (q (w 0x54c2f081190b7a 0x2a0c16783a50992 0x149427e8c21060e 0x642b2864d1b02) (w 0x3c0fe801700b6 0x384a08cc01d07ae 0x423c6c08c771cce 0x104c00c811909de)))) (q (q (q (w 0x46600e83d700b6 0x640d184eb0079 0xf5c02d800f0622 0x1fb201ec119003a) (w 0xf42c185e1074a 0x3c00b85651b02 0xf600e83d700b6 0x360423b8e9318ed)) (q (w 0x384a0a9c5a70aca 0x1e8a188c46508be 0x40c89643d7859e 0x154e2f18cba89fb) (w 0x15666698d490dbd 0x722cac5a719e5 0xbcc0e482ed059a 0x3e475f82fc8393))) (q (q (w 0x38f207cc7070dbe 0x38842a4854d0a12 0xbe40f382fa8b7b 0x19c62af8c4483cf) (w 0x9de4db82771b79 0x146e28d85251011 0x316a34dc6c118a5 0x47c3ce47078b52)) (q (w 0x16562c385948f3b 0x2e6a27ec10f09f9 0x66c64c47db82f6 0x281608b8d7090e7) (w 0xc7a52bc6691989 0x1af45c9431f873e 0x176e2dc85da94e7 0x237211bc64d046d))))) (q (q (q (q (w 0x3ecc07248dd87fe 0x254e731895281cb 0xa7a3dbc44b0f6d 0x1c45b8429f8c9a) (w 0x15c603a8570956b 0x1e4a5b8ce632075 0x81463547939a46 0x31c13f80b49727)) (q (w 0x3f3c7e9427f819e 0x31163638e809737 0x31c2629c0110039 0x28dc0034c5b8472) (w 0x48420b40078e9e 0xc2220bc64f0026 0x19645db474f9f9e 0x27fe1a489fe98d7))) (q (q (w 0xc5618b831505f1 0x366a18bc09502dd 0x183238dc3830e36 0x383c2c045db8bb6) (w 0x31c657f8e6e98df 0x108e21284490845 0x30bc627820118ad 0xe0444f4449823a)) (q (w 0x1b6636c8422989f 0x256a64ccbb51e51 0x12e45b24cbb8b12 0x35fc78b44b98452) (w 0x278c45a8a790902 0x7cc8518637059e 0x1c543e5819494f3 0x2ed40ff4cc58e16)))) (q (q (q (w 0x304c77e82b883ff 0xe841e983cf04b6 0x33ce7ac89909827 0xeb431e8a0f2089) (w 0x35c62e1889e9a47 0x268260ccc1916b9 0x26826ffc97b09ce 0xb2454c4e3d89d6)) (q (w 0x398e2988d509533 0x4e41e9821b0891 0x1b141d086490caa 0x38ba10dcf7b18ae) (w 0x7cc83d436586ca 0x1f4c4fa87928893 0xd042ec8b7a8f27 0x322c7b94b7b8532))) (q (q (w 0x245a645c33106fa 0xa846d885cb0936 0x23f26d8c90f216e 0x332a6d8cdb107ba) (w 0x175a665c5cb15be 0x29362e58495149a 0x241a6a2c3ff1a89 0xb146d74e2f9b62)) (q (w 0x230c4cd4e678662 0x1dd40ef88c38f8e 0x77e14b83b71476 0x3e2461c8c30ee9) (w 0x2d7c38a8ce50fce 0x1d0c1a1899b0f96 0x399c69c83b30e7a 0xf7447e88fb03be)))))) (q (q (q (q (q (w 0x3e648588ff1056 0x1db43b890a71185 0x20ac47f890b01f2 0x272467640f991f6) (w 0x289463b4ced93a6 0x3d2c0ea81a31816 0x1d455b8ad90426 0x3a0663a8e22944b)) (q (w 0x2e02749c49f1f15 0x1f044ec867f075e 0x232750c49b1646 0x19fc37c87450682) (w 0x1ddc2db89d9002a 0x2c8c3e587c10f8a 0xdfc1bc8f1f0936 0x4cc03287e71cbe))) (q (q (w 0x144c1ed8708811b 0x4cc3f38065011a 0x242c557870f025e 0x20ac72788dd11fe) (w 0xf7447e84e7120a 0x2c8c2878744811b 0x563b887c3002a 0xd0414c8a0d1ed1)) (q (w 0x1dd43e381948b6f 0xd0c70341958eda 0xd0c2898a268df3 0x1f0430d8ae2941b) (w 0x23ec8168aca944f 0x2aac3844ae39226 0x3a8420d80650a26 0x23409787e70266)))) (q (q (q (w 0x5478f8aaf0e1e 0x2374727837906fe 0x23fc48582f501f2 0x23f427389051056) (w 0x28943fb408d87ba 0x126c71485e91d5a 0x237c71780f98542 0x241434a808d15c6)) (q (w 0x240c42483dd11fa 0x282458b441b89ce 0x244c47fc4e7120a 0x106e42489030836) (w 0xbd456584db1dcd 0x138c20d490b8d2a 0x30840cf87ce8837 0x3f4c3558a6f181a))) (q (q (w 0x23447d8acb21c6 0x138c48188ff1226 0x23f46d888df0b56 0x2124273890507ba) (w 0x106c2b289070c6e 0xffc55d408d89d6 0x15c43df419f891a 0x23468389088837)) (q (w 0x1964361408d9aea 0x23ec48989091206 0x190c31e863f0c82 0xf7447e882b011a) (w 0x16a40de8d0c811b 0x21401a81c687bb 0x88c81c82b104ba 0x16c85981bd07ba))))) (q (q (q (q (w 0x71e0f98ee70b52 0xee430b82511891 0x295a128c29d0b9e 0x2cbc58243dd8d8e) (w 0x198c36b448d848e 0x3ea45ad8c128ae3 0x174c6d546418d8e 0x1fbc6e282f68d87)) (q (w 0xbde52887451ee6 0x36da101c04f0405 0x93c45b47cf887a 0x243a127c60d0c2a) (w 0xc5439e408d811a 0x292415cce51b26 0x13ac4b5484988b6 0x23ee5bb808c91bf))) (q (q (w 0x2d6247ec3610119 0x29546a748ff889a 0x7bc46c8b771d46 0x40c1f3490383ea) (w 0x24160818d4e87cf 0x234c2648c1f0a69 0x3c9450785790cd2 0x35ec46c83ad10ce)) (q (w 0x15e616482ef09ce 0x15e4469cf591349 0x30340928e09096a 0x139c4bd84cb0592) (w 0x7dc4c889051c7a 0xe7c6288c7918ea 0x268432182c90472 0x2644782898683ef)))) (q (w 0x241465181fd063e 0x23640ea81f71e5e 0x128475b41f79342 0xf0c06285eb1076) (w 0x15e61bb84e712f6 0x1d4201848b1729 0x15e41ea818b0192 0x2bcc4e710c2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,51509734915701146394773334972493348868),(3,572025876515356703),(4,1805979735667294212),(7,163),(8,119860593524869),(10,69787005342381147886644387434130300983),(11,119860593524871),(12,127008962437301),(13,119860593524883),(14,9798992004),(18,12102523333613684621382),(21,1477219162093846533),(29,17047003262),(30,631419243951217368773113823364),(33,292764214429294599),(35,99143944944950097314693188),(42,13825794191),(46,9076870068535266394247),(49,1139537711398584407),(51,139103321989303),(55,1333088032106160145),(69,15385147562957692182545),(70,1474612),(73,8707854109071897665669),(80,108313439240333),(81,1008912431551160473),(85,5801031612904732064010244695760913),(86,1585335794821365789),(92,572013784303386662),(93,292768064666279956),(105,292764214429392915),(106,15975249690491451768851),(108,5071211535724672334564730135298228),(109,4685909879624235917343),(113,100067639189659),(114,9076662876011016405140),(118,8356615219942491063378779987714054),(123,391851654045212697),(124,75264155698150365282508825),(125,1116979029519540358),(127,55012803184930330922893340),(131,68916889154720540321357977),(140,5172586446448372684989348843765892),(147,16644251744),(155,1612358492500017239),(160,130869245464508722273484819),(163,139103523110999),(166,75566055071188231870718099),(168,1040432131183157383),(169,5050891988826462662457761843183748),(171,8032745365302281415640391833042985),(172,8781695141205171814550),(177,29319845686868234897358860),(195,70124191552762044587573382),(200,53331011706888),(201,188024743452742),(202,1445725305884565583),(203,292766963879583752),(204,1148557009173881015),(206,8117414157133615890459),(207,53332153065480),(208,563005482315620381),(216,15385071001762416197637),(217,262460819671553603842240454660),(218,51177306242105847302383458256748167174),(219,10773348927599102173188),(227,77077544427619595024875671),(228,1031427680908771462),(229,810742502202318980),(230,1026919682631073957),(231,1026915284316102788),(232,17046904958),(233,1026919682631049348),(239,2535563673063673692252236503441433),(241,463901001544572935),(242,10846928735012546469894),(243,93702598165046504173404166),(244,15100739608),(251,623980117222951639287273062487),(255,4990047236500344315688310736748678),(256,1035923583082487942),(257,1035927981531652233),(261,2068969201561778894193766430818310),(262,16644841496),(269,77078208348276662587375769),(280,9445881518899099844731),(282,125357547167876),(283,71939609694265668510605484),(285,105565935550637),(287,4259943249667425795935813604264818132923138092),(289,124826276807620178953437188),(290,1026924081684324520),(291,102266259734690),(295,7464199112991943486774798014808080),(296,111234310927533775731925001),(297,202315508588581),(298,1657368647431487533),(299,126034501461787381667758092),(315,210015244754991),(319,62871743399174749788635270),(326,16040902799),(329,1441221704109383721),(335,74962182506742967994728631),(347,864788446912512165),(349,1144019871287615632),(362,837769598330101906),(364,631423777792034362898391646343),(379,2329625203166747567274951055923527640602777892914060427305),(385,74357129229051205103542439),(387,104465886920854),(391,1589797059492610056),(392,1121523316177870989),(394,170428396429367),(395,66497856833787026402918545),(398,66498963579883003948712076),(399,8449478085502700003490),(401,963862685744283673),(402,140754200363191),(404,59243416400319521383055493),(422,4685765755088364838920),(423,307041168638452088749129302044),(428,74356059173766546995822742),(429,76473081297118850762317849),(434,9445881522745444384941),(455,210015244214303),(459,51510140682738183577860897397419638814),(460,9445872501804106473676),(466,1148522920622260386),(468,210015244378174),(469,56630687506440),(472,3984857043629741932592),(477,869299743725363377),(480,636375536251859229494211821730),(483,1843224),(491,860288146155643045),(492,138553766576195),(493,22951944211),(494,1148541614736023735),(495,218259904036963),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,1022416631215734916),(504,1459221259950268420),(509,125358017388676),(517,56630687752199),(518,4685968444012919971871),(519,9408708775686329204896),(522,1261037034399662085),(523,69521425950599287018021011),(524,14056914439506230026321),(525,874016801191287238682191536137),(526,188022327484425),(528,118209782268051),(529,12102523333613012975620),(533,14905541226988472606773),(535,47830433693715),(536,15053020595190753755202),(538,77078097640790622163222690),(540,32946955232168386186657838),(541,932334193106534532),(543,126451018555440),(544,35736879661081),(545,2398346971950914674708),(546,65894242622850078675615876),(548,8560329687830308921480),(551,7220787912409933663549492291813412),(553,1139547611433074881),(554,1044961022799651021),(560,9372081034555299414190),(566,9371986446865275478185),(567,56630687637529),(570,227057674674255),(571,8707908163813708087502),(575,77078245480472634096861318),(582,631419243840500862888850063522),(585,193522435891277),(587,99517749076101),(604,574474000815780173888225616008),(608,8560329705974398378119),(614,1144037457567416407),(616,108306593292313),(620,9408965508355027689662),(622,14966907031),(630,562980193548083225),(636,15385147558010829815834),(638,99515802632216),(639,121508518387858),(653,136354543149262),(654,9408884439714182652111),(661,1657454959228485679),(680,3984951637365066612804),(681,9445872497405053116589),(684,119996218070693340279676946),(689,222108194734179),(691,15436906723),(693,567044850418962585529831628948),(696,9482775009797043126464),(699,586837986777181534616590286980),(700,103679292281122368815035598281500145956707483985936679947204894740),(701,16980025501),(709,1612349146651181143),(710,1612345298024587311),(711,1035897740129394743),(712,9408979025202230313134),(714,1121527164602982526),(715,1121523314164293758),(716,22079021064),(719,1071984270166769830),(721,8264956589474239512672),(731,4612235513111626752041),(734,871547570499917299768749309996),(736,436899745752383536),(737,69824827285535),(738,1612476690469806167),(739,572025877991768119),(746,92368640942129),(747,1603350193599430733),(749,7464233776522707238867563194990636),(754,130307430383788),(755,138554371571884),(763,13503584176538181550126),(768,131407076245678),(769,139654017433774),(772,193521496367153),(773,99143871261569238021226545),(776,111232096363470263503101960),(777,1445715960773869616),(786,1878068121400131634),(800,631423777275354368406365405341),(808,210015244755023),(822,1144052860663316666),(824,9076870067981147463751),(843,210015244214327),(844,1040432130579177619),(845,1148557007093506231),(846,2150185509078721655943255445323820),(847,7932987261437885997188),(848,38387896273771052065546287),(851,9482775003198496850098),(855,8449626711987857039533),(856,633902378211985201343145492646),(859,1153061708313116862),(860,125355601207437),(865,1657393387718156329),(870,51177813408810595619684113652467777542),(876,812118891499541243854078394372),(877,21542150152),(878,14499438108649850052614),(879,1787965337157812228),(880,5192905994554511962466671706652840),(881,124824616366435576399953939),(882,1823994134176776196),(883,1265544484197122068),(884,1842008532686258180),(885,4990064567963310287404147288637574),(886,15385147558008749203476),(887,12618969110134265028615),(888,463918595073040422),(889,27649646684),(890,176478864670768),(891,188572754296840),(892,563005485268607005),(893,197370861011047),(895,3547409),(896,1751958533056086060),(897,1769972931565568044),(898,193528878342224),(899,127008962322565),(900,19949194611137382822494212),(903,3449113),(905,3514649),(906,3547417),(908,136905774579798),(909,4686022494354267406391),(910,140204444549345),(911,3547423),(912,421971238626495623837783361260723659489286),(913,968378385771577497),(916,3252519),(920,574472489769213077312093102117),(921,454892702174330905),(922,436875554885640197),(923,3547433),(924,14352044320389790793794),(925,14499618272979467206722),(926,1783483730447679532),(927,307041169708493860410606764060),(928,1819512527466643500),(929,1842030525603495980),(930,14942340130748496445506),(933,123615026459538941398024208),(935,74356059173768746019111074),(936,3121461),(939,3547445),(940,3984960646214058655780),(942,2089330854743483207648287756976153),(945,572025877991792695),(946,139654620258367),(947,11363649248705133256724),(948,60479649742896),(949,163281168121894),(955,3547457),(956,3252549),(957,15054128489496454905885),(958,16913375373),(959,3318085),(961,3318087),(964,3023177),(965,3481929),(966,197367034945544),(968,22951944199),(969,1032566819040810254300793307167),(970,14610298737421724516418),(971,3318109),(972,124826203002631686776643639),(973,1148524020133961863),(974,824242854582845526),(975,864771401797632064),(976,93694038664112275101630468),(977,105015844151461),(979,1044961022799282309),(981,292766964349345800),(983,1143994578694602878),(984,15385147558008749203492),(987,307041169708493862060008423452),(988,819735405523927094),(990,454892702174224403),(995,3514721),(996,1157564209300938900),(998,563005485268369437),(999,9445881518899636977883),(1001,3416421),(1002,3449189),(1003,3481957),(1005,8117414155484079988869),(1006,1144037459110977623),(1007,38387896273771049448300582),(1008,3481959),(1011,18790686725),(1012,1657385142790660173),(1014,1040435979809554582),(1020,3481969),(1021,35738154770457),(1024,8560329707622524969126),(1025,13134568224770857803817),(1026,51177427936563469212387987541813526534),(1027,83572548050968),(1028,136354073264332),(1029,563005483121025065),(1031,1121500773102297238),(1032,1116993323170717828),(1037,436899747228794935),(1038,563005482785480745),(1044,10939998260),(1045,51509734935510302938712185297183121417),(1046,153948272066585),(1047,609136323133350497794323972231),(1051,1035907085978312785),(1057,548888),(1058,1117019166525284393),(1060,941346890590560388),(1063,9408979014204631015586),(1064,1396151622304153631),(1070,8523669591),(1074,131398888071248),(1075,140204444549313),(1076,74355948493304299130757207),(1078,124830741505233141583831127),(1081,9445872497403442348197),(1087,202317387898928),(1091,9187550532977523703905),(1094,17614238568165740544017971682778382365),(1095,819724955532386358),(1101,11363649245956354228265),(1105,9408965514402811355326),(1106,131407076188334),(1107,9224493560170953719986),(1108,495449289687285808),(1109,9408969986663605567636),(1110,292764215905853465),(1111,1148557009912176828),(1112,1333088032240312328),(1113,13135072653769861390372),(1114,8560329705973257527465),(1115,262462633281657466569179332624),(1116,238048428613682),(1117,1108013067185864867),(1119,9445881510650816422063),(1121,6510962999822120736565429184700422),(1122,247727118979637268),(1123,14021128846212858257453),(1124,1657384041869353007),(1125,14906410433264178700348),(1126,11363649242107861958661),(1127,47834057613320),(1128,13134644787066249322537),(1129,9372080964727183515735),(1131,14942159953224739758086),(1133,140754468380829),(1134,6510272591),(1135,14362550358),(1139,1153061709319733421),(1145,436884901539946521),(1149,869298643609600052),(1150,139101174472756),(1151,1711436586065436741),(1152,9445872513899271258316),(1153,76170849900777937046921340),(1154,1135006621899997308),(1157,77078208519438739678093481),(1158,2150098845719558013830939430526982),(1160,572013783363805225),(1163,59380138115120),(1169,17614096554156082120614521895129235460),(1174,99516809379987),(1180,1387177408666705956),(1185,14906410421716555104311),(1187,9408663734191759048854),(1188,188572754296900),(1189,1657393389127606289),(1191,633902378470275642222282490038),(1192,1585447395251560456),(1193,218276010057732),(1195,136349240836228),(1197,1720563082667606103),(1199,279256165937225748),(1204,13135667103081949831245),(1211,1720444884026400827),(1217,1477224662806372377),(1222,2150098843603716459575852614696964),(1227,66498188942734347585355909),(1229,15054128499942419603522),(1231,1711436585125765173),(1235,1441187618913443871),(1236,188023401275474),(1237,1540287703248683087),(1238,76473782579684604398510133),(1239,18858385488),(1240,18858385500),(1241,968378385771700374),(1242,846776247090651269),(1243,210015244755006),(1244,1720444885032951839),(1245,1148524020670759074),(1246,210015244410942),(1247,32644797613781719076642852),(1248,27716673606),(1249,15385071001762416369684),(1250,47833453633544),(1251,869294245831483545),(1252,3383639),(1253,2810185),(1254,47834125090824),(1255,1950091627691679780),(1256,56630687752233),(1257,3383607),(1258,2547993),(1259,279253417023709204),(1260,3416445),(1261,3121505),(1262,4612235516962065317968),(1263,563017030879158364),(1264,563017030409396301),(1265,1071984270166614182),(1266,391858252255797268),(1267,15238055566999756136503),(1268,47834258939921),(1269,194072325636151),(1270,3579082729298489434143),(1271,22951944243),(1272,170428463505461),(1273,1153061709319864540),(1274,3383679),(1275,3137917),(1276,4686035995257544867871),(1277,3121521),(1278,4612235518062315143248),(1279,11363757328498918924313),(1280,3800421128089433776153),(1281,1148557009912430812),(1282,127558718234757),(1283,14610298723676822315039),(1285,1148557007965921468),(1286,4612122911576070422557),(1288,1157562001888608320),(1289,1148557009912299708),(1290,1148557007965921461),(1291,153934379556884),(1292,3137889),(1293,25703489616),(1294,141295700901952),(1295,463926292795506726),(1296,4612149944718371233828),(1297,15906668685),(1298,127248630033445839220056089),(1299,1589839394113216572),(1300,436893148682616880),(1301,3579028674008131797040),(1302,1445688469291941924),(1303,116010624778388),(1304,9445872513898734166197),(1305,136347965382711),(1306,1720444884831707191),(1307,3137857),(1308,136351656697943),(1309,292768064330924070),(1310,911198226375359866452390543440),(1311,86321931657268),(1312,135802303979668),(1313,869296994543542434),(1314,210563859578960),(1315,3023207),(1316,136349710721076),(1317,170978420703280),(1318,563005485335814192),(1319,27649646672),(1320,262470492037476332793191841836),(1321,103366241001619),(1322,12617949331),(1324,1148522370866495638),(1325,139654620569687),(1326,1107989974219931795),(1327,24696938593),(1328,77380661434351570652512413),(1329,77380587498732848208527522),(1330,3579060207452061884447),(1331,517249969098023311461261407400700556984364),(1332,9076843046387410083975),(1333,3416373),(1334,10920927384338228887577),(1335,8781695141206178586793),(1336,1139547610426122409),(1337,9408979025199076122786),(1338,9187519006121870762025),(1339,140204713124072),(1340,75264192600698496434462889),(1341,9408979015306290380975),(1342,3383655),(1343,2941285),(1344,210015244476478),(1345,116010759012502),(1346,9335052421375286984858),(1347,38484584857617),(1348,140204712927420),(1349,572025879535419440),(1350,8560329678483520364679),(1351,9445872513899069612189),(1352,99517748977725),(1353,1720563082667417662),(1354,227057674674238),(1355,194076621135959),(1356,968374537346662550),(1357,292768064666525749),(1358,227052842532902),(1359,210015244755047),(1360,1391681012522254396),(1361,4686036011753104982076),(1362,227054990057510),(1363,226503757905980),(1364,1720444884026351671),(1366,202317522280496),(1367,3449175),(1368,4686022481711024578591),(1369,53330676514857),(1370,4563607569),(1371,3449161),(1372,53331683213320),(1373,53331683229704),(1374,9445881522749001547998),(1375,20736843796),(1376,436893148011446310),(1377,45943867181353915969363992),(1378,1126035161940942995),(1379,103366241173637),(1380,3375201),(1382,13355458647),(1383,9298203974172413624516),(1384,180326148710470),(1385,77682819007702244307411113),(1386,1139514621721690274),(1387,9482765972356721836180),(1388,3449129),(1389,3023145),(1390,115461875466333),(1391,1711436585126076507),(1392,28790497360),(1394,563017030140919868),(1395,4612235510914415722556),(1396,103910358917161),(1397,20871651408),(1398,29319402897470766719483935),(1399,9298203974172413624453),(1400,1387141674270367780),(1401,114861087508179586625536036),(1402,100617461989524),(1403,8560329672983143260247),(1404,1441221704109449264),(1405,99517748191253),(1406,136354877923415),(1407,1139514621251829917),(1408,572024229395660862),(1409,4685909891720206098463),(1411,38388006895682650443800607),(1412,1544803399852982332),(1413,3514711),(1414,2810167),(1415,3578983638011253956633),(1416,1040432131183263807),(1417,911234490275600572310266429481),(1418,1441187619047702573),(1419,2883681),(1420,4612172460519632535612),(1421,194068164886588),(1422,436899745752399932),(1423,16948995716527066676862577939511820292),(1424,19647332235249081842376729),(1425,23623114844),(1426,292766964349476889),(1427,53332488675398),(1428,136902083084312),(1429,140754200363239),(1430,1144040757645811799),(1431,1148555905367113890),(1432,4612235516959917588540),(1433,4612235516959917514800),(1434,391857152744300569),(1435,188022327394355),(1436,391858251249369126),(1437,138003474841748),(1438,876630),(1439,175933739245628),(1440,62870046267194771252543621),(1441,3514697),(1442,136902083264576),(1443,14020088513050339409969),(1444,67707446749699107198189704),(1445,77380661164105355031191705),(1446,23623114769),(1447,562203300329537401882115220066303880667142),(1448,76473782579614785410146357),(1449,153934379556881),(1450,12101528030948404568089),(1451,21542150164),(1453,77378373722796522057474193),(1454,103366375415972),(1455,3547447),(1456,18790817817),(1457,27649187865),(1458,1040433780048076967),(1459,10920927384338228887560),(1460,2029380561430705807380),(1461,1477234008789426201),(1462,436899746759081992),(1463,180326417088580),(1464,13135622069834656440324),(1465,1711436585126035539),(1466,114861087508179586625798212),(1467,869298644079460514),(1468,851279847053607069),(1469,4612140932571649646633),(1470,495449291499372592),(1471,9445881522749269713084),(1472,486442092244631600),(1473,53332488536072),(1474,2531609),(1475,767600205018370130256056475701),(1476,125906229543045),(1477,103366375415941),(1478,572025878662783005),(1479,99517749108884),(1480,6936696433976968110220),(1481,111233277801860082050605073),(1482,360326454774497288),(1483,227057674494007),(1484,188023401275411),(1485,69822587350213886613987490),(1486,92368640614409),(1487,436887649513578516),(1488,9335097462319832473764),(1489,8523265057398753345686),(1490,20871061512),(1491,3481897),(1492,175926223011857),(1493,37780887379974506103865352),(1494,215421516510004265364960280601),(1495,292768063860973588),(1496,1396151622304055327),(1497,9445881522749001547966),(1498,117661570228358),(1499,1711436586065633372),(1500,1108009767241474203),(1501,2213857015964125831176),(1502,30527332525343722908581896),(1503,89168609670513698986409990),(1504,153935184863237),(1505,229255355867172),(1506,53332153073734),(1507,7674638256168252850185),(1508,74357719601440902302318798),(1509,963870382325547062),(1510,1711436586065240109),(1511,11363757328497979400217),(1512,22952861783),(1513,463924094107836498),(1514,1441187619047702545),(1515,76169411045732989051043988),(1516,572025879401390128),(1517,572024230133489705),(1518,64680704482127553788846088),(1519,138555176222816),(1520,465521675725580317569332691084),(1521,8560320698774472663204),(1522,170158797070203461017491916287379673071620),(1523,216195324652494868),(1524,454916893040779289),(1525,216195324652494856),(1526,1333091880732508185),(1527,292766964349345812),(1528,1441220604597764125),(1529,270246217769000985),(1530,22952075351),(1531,1860047126156468294),(1532,77378373754332164943773841),(1533,77380661164111952100982929),(1534,76473708738658527365038268),(1535,180324604715016),(1536,8117535719683770228744),(1537,210015244730471),(1538,2150128559605231334346751075393563),(1539,4685936921013880627231),(1540,139650863194285),(1541,1121523316177813670),(1542,117657945956485),(1543,66497856833787026402869393),(1544,631419243840446821342454792354),(1545,633902378211782512968010563728),(1546,1117010917370028164),(1547,631417429234187251788138356884),(1548,7121267470701176324220),(1549,869298643609600157),(1550,1062975421307985957),(1551,123160269340877),(1552,1107994922022486151),(1553,138555176222806),(1554,139654017376430),(1555,3984951637364395507720),(1556,1711436584051908637),(1557,227056064061478),(1558,11363649245956488470569),(1559,633902377732338309335967088800),(1560,4058770141607283261478),(1561,69824827482160),(1562,14094708658021262041135),(1563,136901412175926),(1564,4058770141607484588068),(1565,77378373722804218773110941),(1566,1612356293946564678),(1567,2398324453952106733576),(1568,67),(1569,1711436586065633340),(1570,77077323035185856701276317),(1571,563005485268828220),(1572,13134568224771730079753),(1573,103366241173657),(1574,1032566822472116341536839098404),(1575,1134975280180879415),(1576,1040435979809603759),(1577,981897982155833478),(1578,1153060608667295932),(1579,1148524020133937318),(1580,1603389776018030628),(1581,1135012671898640540),(1582,4686036004055449993264),(1583,8560320698771720708229),(1584,124807187701924),(1585,270246217768968212),(1586,574474000446768720772995268740),(1587,124806717800596),(1588,77380661420849018577494191),(1589,1711437685778587740),(1590,1040432131183132807),(1591,8560320695475333529748),(1592,9335178530957926088861),(1593,436899746758729748),(1594,1108016912255041711),(1595,1121523316177797284),(1596,1107986125795221654),(1597,619037123143232545580291358899),(1598,4685936901222134415377),(1599,68009752068149049088393352),(1600,1603372184301789285),(1601,51509734935509093791522633484526100501),(1602,117659959222405),(1603,4685936901222000099359),(1604,14094924861596077383783),(1605,4686036004053637881904),(1606,53331682992153),(1607,9445602261084432236694),(1608,1711436585125814331),(1609,9408663735841026490518),(1610,66497856797758229383905413),(1611,1612345298226176038),(1612,628947897455209185317330993286),(1613,391846156487073817),(1614,1148524020133961878),(1615,77380661434328480908484770),(1616,1035907085977919529),(1617,1121500773102297223),(1618,1612349146651205719),(1619,1139516821281816738),(1620,1135011022027219100),(1621,15385147566807594008612),(1622,9445881518900173586611),(1623,1544778657351016455),(1624,70126147164342885991891080),(1625,572025876515258399),(1626,1130533264211607716),(1627,135252212474006),(1628,180326417072136),(1629,115465033918157286881681447),(1630,130307430523045),(1631,9445872512250003554485),(1632,1116978473051824149),(1633,202326179414064),(1634,1265581320789745743),(1635,869296994543485073),(1636,869298093987987519),(1637,1010273924621897149609019056194),(1638,216195324518277128),(1639,1139540462862303411),(1640,6678523079537558298685),(1641,1261030437598470149),(1642,175926223011881),(1643,15101247574),(1644,1387137825576951828),(1645,3023129),(1646,1116998822943662096),(1647,29058342920),(1648,28991823952),(1649,572025878663102526),(1650,170428463505427),(1651,1153060605445120093),(1652,130307430523052),(1653,9408956492909435797708),(1654,1860034479557951543),(1655,77380587498728999716487330),(1656,193520556793885),(1657,9298194910891219886167),(1658,1720444884026318879),(1659,27716804695),(1660,23689764889),(1661,4612172442925433061431),(1662,311994441502579288907440308268),(1663,9445881522749135503548),(1664,136347965202495),(1665,9408979012556504359090),(1666,1612358492500041798),(1668,1396146124410396679),(1669,1148557008100139191),(1670,70126220757662197494333593),(1671,238048428417050),(1672,208924121587772),(1673,1711437685778587708),(1674,68916889231285583149793437),(1675,1711436584052031547),(1676,1711436584052023325),(1677,9408965508355497582782),(1678,1720444884831576111),(1679,1148557009039663292),(1680,103366375415956),(1681,9408960999806121353340),(1682,170427993694255),(1683,4612172462718991433764),(1684,1711436584052072507),(1685,1139516820879220884),(1686,563005485268828196),(1687,1139516820879220900),(1688,168797668150216573936684183442075429158916),(1689,77380587498732848476881044),(1690,116011228913830),(1691,63473212927219888730776961222961381420),(1692,1441220604597878829),(1693,120960709066900),(1694,1477224662940590105),(1695,195719848419405),(1696,197366028582950),(1697,15385147566807593812028),(1698,1477234009930588168),(1699,136905774383158),(1700,153934379556871),(1701,1333088032240345093),(1702,15100772380),(1704,990910128676315293),(1705,1720444884026376251),(1706,11363757328498919055401),(1707,14905446628855839596585),(1708,981902380337037398),(1709,9445602263833748308143),(1710,572024227247931452),(1711,53332488298521),(1712,2398355979150169522201),(1713,1589806406280986655),(1714,544759510679549845812714553484),(1715,1108007568553853078),(1716,4686022469615054446621),(1717,202315508604967),(1718,1139547059999326365),(1719,1139540462862303419),(1720,1134976933407940663),(1721,43985028718600),(1723,15385147562958698979373),(1724,74357719596934553157623974),(1725,106115154485405),(1726,139104865722574),(1727,76775349875228878604525734),(1728,125908712800453),(1729,1153027619290603581),(1730,1400689311489646623),(1731,631425893781140035533712720034),(1732,136902083346496),(1733,5192928283521803732410460347547836),(1734,2941239),(1735,1010196854899879905402200621122),(1736,202317522141229),(1737,1787965337627672585),(1738,2150098842696874520912291057254404),(1739,911234490275600572310131965998),(1740,1657393389127729200),(1741,14093884496544365289527),(1742,14352044306644888551455),(1743,193522435891229),(1744,10368110601555145646167),(1745,846776247426293908),(1746,138000857333908),(1747,9076798001593969721415),(1748,4686035998006323879967),(1749,1657384041869320233),(1750,869294244891959444),(1751,292768064666525746),(1753,1711436585126035547),(1754,69823350890544),(1756,9408884439712303276198),(1757,572024229798355036),(1758,210015244755054),(1759,66498484090639526938181777),(1760,6509895705),(1761,815249400767201437),(1763,139654017458350),(1764,5608377720134768689176),(1765,77078356084376432981581986),(1766,18790686727),(1767,136343804436535),(1768,130307430326404),(1769,812187196989031197201966596121),(1770,7707625167344263710334683779022877),(1771,11437445232199360462895),(1772,421967749342159459622661963987299036446724),(1773,8412706204991989383300),(1774,631425893818038048723517841570),(1775,9408961004756541432034),(1776,14020088513050138124341),(1777,119859250946199),(1778,563017030879158301),(1779,53331682861076),(1780,515044718053547161499015979150),(1781,4686036004056188289104),(1782,77380661434355418943291554),(1783,43985162936337),(1784,463924093772234760),(1785,22952239191),(1786,53332488675410),(1787,572024229798355024),(1788,9408979023553499766974),(1789,1657384043010334737),(1790,196819494387791),(1791,16912449632),(1792,1720444883556638751),(1793,1049447026616762533),(1794,563003285909987388),(1796,8412530547011919970436),(1797,9335178527112722612397),(1798,68623971410886438070347634003709247532),(1799,124809335308436),(1800,27716673618),(1801,1121526065091354820),(1802,111230362923552006816268357),(1803,7464194160325460987491691713216556),(1804,9187519006128649724039),(1805,3210026233039891406868),(1806,27716968535),(1807,136900472651816),(1808,23623114829),(1809,74357424264358147099312296),(1810,140204712665245),(1811,202322018680940),(1812,1121527164602982497),(1813,140754200355045),(1814,846783026726225685025485504516),(1816,495452590436966470),(1817,77378373745327714468077713),(1818,2576128490155799620174094440783916),(1819,572024230133948496),(1820,1148557009912316094),(1821,1008928926910300366),(1822,16912687228),(1823,77378373754328316653076637),(1824,180324470562833),(1825,22951977047),(1826,69824827482120),(1827,10551956479016163336221),(1828,180324604780561),(1829,1603340847884836900),(1830,53332488708183),(1831,68725987041367),(1832,563009333559525436),(1833,68725986926652),(1834,16643702808),(1835,9224480049372071608498),(1836,572025875844030490),(1837,153935184896025),(1838,3210048756537197240351),(1839,18790686737),(1840,1031445275376517253),(1841,1139528916379541661),(1842,9445881514501254799550),(1843,562985691710447671),(1844,1153060608667033757),(1845,1153060609606557853),(1846,16710811672),(1847,1139548160517439645),(1848,704536),(1849,77379554359468629844836509),(1850,4685909894467978453023),(1851,77380661434359819607441570),(1852,1603340847750594637),(1853,1720444885033033783),(1854,23623114831),(1855,1396185707164639263),(1856,74357756485899307592335528),(1857,122608030015634),(1858,130307430326444),(1859,1441187618577842207),(1860,963853893275656326),(1861,1035933475935019072),(1862,74357498236005667501842567),(1863,9187518980837935972488),(1864,4058770140507771895876),(1865,38484584833032),(1866,77380661420850670529659086),(1867,1387141674270367764),(1868,262460819745340580137078677510),(1869,1860034479222349855),(1870,279253416822431770),(1871,252559716987521837668862312452),(1873,7121258459653295325332),(1874,391847256133017625),(1875,202317522018321),(1876,138554371571901),(1877,2695489),(1878,1657385141381111849),(1879,1914090322020401200),(1880,136905774579814),(1881,231452566929476),(1882,446468079719961639672241948649216935002116),(1883,572017632325795902),(1884,22951944271),(1885,262470492037476332790977019913),(1886,77682892826202086195781779),(1888,7932955736241568268438),(1889,1148524020133838998),(1890,1148557009039925468),(1892,1040432131183288470),(1893,7707939642804406692979977426542714),(1894,8744783632613741068420),(1895,4612181469917105127484),(1897,11363649242107862130708),(1898,1044961022799282325),(1899,1441220604597878837),(1900,139654017433791),(1901,139654017433777),(1902,1040435979809603750),(1903,9408911461862038323398),(1904,1044931881915957381),(1905,1139537714687090857),(1906,105016045478050),(1907,1040457421293019305),(1908,100617461989533),(1909,8744747577974843482260),(1910,981897982155882520),(1911,227054990114871),(1912,77380587633858430155210914),(1913,71939646596761015184359593),(1914,815249400700018821),(1916,262472305979671133941301526556),(1917,15385147558008279416877),(1919,896320791733649543),(1920,57733181517058012800630920),(1921,75262642858011976906588310),(1922,56631627538470),(1924,563017030140698653),(1925,77078245444448234050519202),(1926,990907379897245829),(1927,9076870067985173766183),(1928,1121518917393236174),(1929,262474118076930293647676858374),(1930,130307430326419),(1931,117661570228361),(1932,1126035161940902037),(1933,2213847999418284015624),(1934,2287643989510520619033),(1935,37782953658532082238308398),(1936,14905541226988472623148),(1937,1612349146651090995),(1938,9408965514403885097150),(1939,69827377872993),(1940,76775866388575340004491462),(1941,1612356293946564646),(1942,1477237308465479748),(1943,7121267470701176307860),(1944,7895909108658213396501),(1945,71335183677961894102401192),(1946,126045163959114853190877234),(1948,7896017197252722999317),(1949,9445602263833949544608),(1950,270245118056013844),(1951,100617461989529),(1952,15089914069593136472110),(1953,1860056472005304382),(1954,20771337592410081520240230993746149422),(1955,4612172460518826967069),(1956,135802303979684),(1957,1333091880732491801),(1958,11363433067675876753413),(1959,33551491928950896100589612),(1960,1878091761571389541),(1961,69827377815649),(1962,995348848325410876),(1963,1860043276791767081),(1964,69825901371479),(1965,572017629976780850),(1966,572017631654584375),(1967,27917492232),(1968,227056064061522),(1969,6913007703),(1970,1157564759124418752),(1971,1657368647565705263),(1973,6004321182253595136336352428212229),(1974,14020912673430744506413),(1976,9076843046387410583591),(1978,1657384041869484049),(1979,6752310062980900307046),(1980,14905446623357811671084),(1981,1148524020133937302),(1982,9076667379610442629270),(1984,202317387915335),(1985,210015244230715),(1986,9408695262138332397718),(1987,1148522920622260288),(1988,1783483730447704105),(1989,43985162936328),(1990,14610298723676822274079),(1991,135252682399907),(1993,1477228511097069575),(1994,70126147164347283568476294),(1995,11806335077677747380245),(1996,633902377621486702610177392800),(1997,9371815281490656215056),(1998,1657384041869484073),(1999,14905446628856175190060),(2000,76473782489586229948162196),(2001,9408708777335999340706),(2002,77380661164108104280064160),(2003,77380661164111952570761376),(2005,14020088505352482988085),(2007,14905446628856040955950),(2008,846776247694688403),(2010,1022615853111018776673693253695),(2012,1603350193599184932),(2013,1040457421158785193),(2016,1031427681043259561),(2017,633901773896604306773737439446),(2019,1896106160080855138),(2020,77380587633858429484122274),(2023,869299743725289634),(2024,11438305440069153259539),(2026,14094969866804146307119),(2027,14905446628856040898589),(2028,77078171616918101954863252),(2030,1148554809681158351),(2031,75264155684703894810968198),(2032,76775866388575340004229286),(2033,633902378470293655521213210786),(2036,9372053975570247237780),(2038,70125593671962976278880422),(2039,8276169015705756936495347660341314),(2040,140754200354985),(2042,136349105725449),(2043,1117016417277452433),(2044,74961075454363176883257360),(2045,1612358493842235462),(2046,7121298999746992775313),(2047,9408961000907847622825),(2048,76170886956420411942076580),(2050,9408979025202096079020),(2051,8560329677933764706449),(2052,4612140935872332218436),(2053,1855542427017584676),(2054,139100368904339),(2055,815247201408360596),(2056,1824032070549258244),(2057,9482747976646218530880),(2058,5050929127934815293999836757803145),(2061,35738288857105),(2062,6490633543660572011995914073202717),(2064,14905446626656480772125),(2065,1148554259522642124),(2066,815249950523097250),(2067,15101067328),(2068,1612358492500041815),(2069,9408915964910768808070),(2070,75264155684703895750516887),(2071,1112516666678870180),(2072,77682892794679635771465878),(2073,74356280534697629862477956),(2075,170435509936178),(2078,193520556802065),(2079,292766962805800977),(2080,1153058409173934249),(2082,1153058410315161769),(2086,9076843046383383339107),(2087,175926223011885),(2089,4685968450060703891535),(2090,5838675975),(2091,60480388079696),(2092,1860056470931382303),(2093,77380587498735597725696160),(2094,9445854485198653915232),(2095,117661570228367),(2097,4516322870451773063211001960486841058456551428),(2099,1148557007965921437),(2100,1477234008789426193),(2101,9445881522749001294014),(2102,233653603672112),(2103,136901412257846),(2104,6003855716798971411809181540352006),(2105,1076464776828543126),(2106,169876224376840),(2108,2576140874392338483305826174320684),(2112,227057674805286),(2113,8560329707621518287023),(2114,76473782489603825087250604),(2116,1603336999258103813),(2118,1076416942367760454),(2119,1121523313090568342),(2120,60480052543575),(2121,436893147071717396),(2122,53329065615380),(2123,1657454960369475625),(2124,14906410421716555120693),(2125,193520556679197),(2126,4685909887870908629023),(2128,1914089220629602345),(2129,1148554809747972279),(2130,176477455237175),(2132,1445703312832929799),(2133,15089914069592935112748),(2134,1842030526073356337),(2135,9334867748498441519252),(2136,1153060608063275196),(2138,226501073207304),(2141,1612476699126849623),(2142,3726481021160122425364),(2146,6509764628),(2147,136904499298400),(2148,15301640288),(2149,136900472733736),(2150,77378373722804218773086353),(2151,16710893598),(2152,9408979015305954599074),(2153,136349643186263),(2154,9076838540037728886919),(2156,14906410433264178700341),(2157,8117414157133615865989),(2158,67405252188283597323616392),(2159,1139536614974398628),(2163,53332488167444),(2165,1747451636101980164),(2166,227057674805335),(2167,391846156487041044),(2169,1040435979809603719),(2170,70126220681077909587943504),(2171,1008906375713202196),(2172,1396252228289224757),(2174,125358352932996),(2175,990907379897245849),(2177,15238051037014467272791),(2178,170982581944382),(2179,1860122994069397559),(2181,860217768954503188),(2182,292766964819337247),(2184,1008876141962518583),(2186,1477236209624621061),(2188,1612345298226176079),(2189,1441187617906696221),(2191,53174799168548895386719700154031742982),(2192,58492522448082075042694697135748079645),(2193,15089733919008555704326),(2194,9334863232799689334808),(2195,8560320698775747829966),(2197,2150098845719558013830938960642052),(2199,1657385143260160045),(2200,1031445275041439892),(2201,72241877799447149084442760),(2202,797172872199217172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264403a8da10259 0x1ae4029804d0af2 0xeec60c80e7120a 0x8e41ae8b8f063e) (w 0x1d3c184830d134a 0x268432181f718ae 0x38f443088f711b2 0x7de4938d7b0592)) (q (w 0x25b46e084e112f5 0x38f443088f703ee 0x191433486b483ef 0x1fcc70a84268777) (w 0x28744f3849b0f0a 0x38a471585a70bd2 0x2684273897b075a 0x1f4c4e48b708af3))) (q (q (w 0x1c3438583ef11b3 0x261c24d8b611ae6 0x1d44e889910af2 0x38f443088f71332) (w 0x7dc4d084e712f6 0xbca0fbc9a11846 0x3222bccc611daa 0x14f46754907811e)) (q (w 0x3b240e3846c9213 0x300a0e3c1f31dba 0x22ac046446d9ff6 0x243e1638d949157) (w 0x8e412090cd06e9 0x1b84711827b1bf2 0xe847c783091d02 0x129c064427b8c92)))) (q (q (q (w 0x49460f80a5009a 0xa1c18384d7181a 0xa3430090cd0472 0x228c7928cc7090a) (w 0x9ec31982d1059e 0x1b1432483a11f1e 0x13241f48cb8814b 0x62c38881670f16)) (q (w 0xc1c26b81331c76 0x12143008d8b050e 0x18cc31c88a31e4a 0x1b1432483a10252) (w 0x20ca0b3c5870a8a 0x30ac5d388e91162 0x4cc385871109ae 0xc2c74081d50d6e))) (q (q (w 0x2e7460981670612 0xe840948587014a 0x2962a286c50c92 0x59e4778ca10425) (w 0x16546ed85071645 0x49460f80d702ce 0x1adc31884d7181a 0x15141d086951e4a)) (q (w 0x164c32a41678d8a 0x2e9c3e581671d02 0x16409987110e2a 0x4a4184830b03aa) (w 0x1b145ce80a50742 0x126c3b441678c92 0x62c60d83cd0522 0xe847c78129117e))))) (q (q (q (q (w 0x1b142f48c130a8a 0x32843b4418b8c92 0x17a40c588ef106e 0xe840b386331e4a) (w 0x3f400e40a5814a 0x14ec3e741679c12 0x44c080801c8317 0xdd632c8aa284f7)) (q (w 0x2c02242cd851cfd 0xbca2c9cdf50c36 0xd8468f8a15197a 0x48c090801c86c3) (w 0x13c02683068b2b 0xd8c5f081688dc3 0x20de6bd808c8f9f 0xc9c2648f151ac9))) (q (q (w 0xc9e0b886310a06 0x18ac25a81251fd1 0x228e71e88608a07 0x1cfa458c03b16b9) (w 0x43dc42549139c42 0x282607384eb09ce 0x180a507c9c10e99 0x400463b4a578d8a)) (q (w 0x2aae2d385651547 0x223c75b4acb8396 0x221c2f48a771252 0x223e2b285a70936) (w 0x18fc44784531229 0x3e448a488f8b4e 0x223e447906e95c7 0x41143628f271251)))) (q (q (q (w 0x17a444789270c7e 0x169c2b2906f110e 0x151444786d2960b 0xee25accb0520de) (w 0x44c40a646138c26 0x20c454687b9096a 0x21bc3098291054a 0x1c1c58c85070a26)) (q (w 0x12f463d86a6829b 0x17242be84770986 0x249c046833d029a 0x2c1448a85e9111e) (w 0x1a8c3548fdd1412 0x126c2d38565110e 0x2aaa0a6d06f16b2 0x7046d1857f04ca))) (q (q (w 0x28245ac8fff029a 0x53644785a70aca 0x237482a80f31245 0x2cdc16e42659bce) (w 0x209c4108757155e 0x53471547079b7a 0x169c4338ae2829b 0x212c0a688e120de)) (q (w 0x385465c47b989d6 0x159444385e90936 0x28263fc89238b4e 0x2aae4108823156e) (w 0x1d43dc89291b7a 0x223c49384eb1096 0x159483788870bd2 0x5360a688e10b4e)))))) (q (q (q (q (q (w 0x1ee60fe8eff1c31 0x13ac4318da91081 0x3e4474488f811a 0x169c2b284c115c7) (w 0xb7c07581b4960b 0x3e44728a0f166f 0x2c3a507c33d0ad2 0x640468e1907fa)) (q (w 0xfa47594b5991ee 0x10dc7568acf0fee 0x223c42381190936 0x221c2f4801909d6) (w 0x104400985a70aca 0x1b4a5f0ce1907fa 0x46c715830b0d56 0x159444385450c7e))) (q (q (w 0x3bb2185c2d10b4e 0x223c3348fdd02a6 0x2f8400e830b158a 0xeb42b280190c7e) (w 0x223e27588608617 0x223a5f0d02d211d 0xc2e2b28be10616 0x19a47ee81530035)) (q (w 0x159431f8ac508c2 0x64565823d0472 0xaf45078b5888c3 0x309408c843705b2) (w 0x38642088b0507fa 0x924230801d0082 0xc2c0948acb0472 0x64046863f17c2)))) (q (q (q (w 0x4662d38565110e 0x462185c5e71e65 0x3e447b411989c6 0xee430e8a2c8823) (w 0x1046208833d1666 0x223c403833d0c25 0x221c2f485d50822 0x31dc0e181a30b92)) (q (w 0x384c2758019011a 0x4642b285a707ee 0x104402a80c88823 0x2ed42d081f9056e) (w 0x31dc0e1803309c6 0x10cc18883f7224e 0x15142d385650c7e 0xade08c800b075a))) (q (q (w 0x2bba188c47d094d 0x4642d38565056e 0x2f844858d7e8233 0x169c2b281f31dce) (w 0x18c4298ae3056f 0x13ac27180190232 0x2b6c3064119829a 0x384c39885c90422)) (q (w 0x1e7c2d083f903aa 0x1a8c56287b9176a 0x169c2b2863f0d56 0x3f742f48019011a) (w 0xadc47180751c56 0x169c2b288870936 0x1e2c50442118996 0x36f4108893e87ef))))) (q (q (q (q (w 0xadc47180751556 0x169c2b288870bd2 0x640948063127a 0x4640a68b451652) (w 0x2bbc230843a8233 0x295c61284331c32 0x1b2c00785a70aca 0x2ed2108ce2b0d8a)) (q (w 0x17f41458c0b0f72 0x846271821103f2 0x3c2d38a79038d 0x10cc0058c98838f) (w 0x31dc56782630396 0x169c2b2863f1c26 0x4640e382108823 0x5342d38565110e))) (q (q (w 0x8f43368ac48233 0x2ed4185801d087a 0x166c1f983f903fa 0x18fc10884110b3a) (w 0x1b2c00c85a70aca 0x71e2718e2b0d8a 0x2584108c0630da5 0x139c369905c8617)) (q (w 0x10460e385690b0e 0xfcc57784610039 0x183a230c5a70aca 0x384c2e48a250fee) (w 0xa842f48e1908c2 0x71e0e3893111d6 0x98c0e5800b1769 0x3f7400c8e1318ee)))) (q (q (q (w 0x21540e383fd09a2 0x15942088ddf11d6 0x14dc1dd41c78b4e 0x138c27381c68823) (w 0x25820e3c14d0232 0x13ac0e3446189ce 0x13ac0318460838f 0x46400c84e3038e)) (q (w 0x4660a682b7029a 0x18dc45a84db17c1 0x40c43558309029b 0x16ac19281f30c7e) (w 0xc240a68306838f 0x5362d581f30c7e 0xc2c03188a9125d 0x96484242b78da6))) (q (q (w 0xadc85782eb098a 0x139c148800f0da6 0x3c31f83c11dca 0x17a41bb832503e6) (w 0x18dc3178ed90866 0x5341458c25116a 0x138c2d58119038e 0x9841e180ca856f)) (q (w 0xc646d1430b9812 0x35c185824703a6 0x8a4026808518ca 0x3c15b8ee10446) (w 0x12246e3832503e6 0x22d431b8ec91db2 0x71c0a6828b184a 0x2d0215bc5ab0232))))))) (q (q (q (q (q (q (w 0x8a463282bb006e 0x4e409d811d0892 0x3b2415b8d0d0d32 0x371c24488b50c6e) (w 0x71c1458ed9184a 0x5342d581f3001e 0xdc06382ba838f 0x4ec81984490452)) (q (w 0x3c68686990272 0x3ce45d7403783e6 0x139c369806310a6 0xf04148814d06ee) (w 0x7cc2d58325001e 0x18c7b241398c7e 0x3045c88139125e 0x34840e98e8f0186))) (q (q (w 0x49415d8c0901ae 0x16ac19283c1181a 0x3c772863f03e6 0x11e42418037029a) (w 0x53402d84db176a 0x3d92060c63f0b56 0x1b4a061cde9201a 0x30c2ad818d201a)) (q (w 0xf8c1858b9b03a6 0x3047708223030e 0x7cc007863f006e 0x11e4219814d064a) (w 0x16ac26d8bb50906 0x97c111403780b6 0xac404240c184b6 0x7cc2d58e8f0446)))) (q (q (q (w 0x30e5c18930810b 0xcf409987b10e19 0x2e0c0d1885517be 0x96411480610186) (w 0x1a642648507010a 0x7cc00783e307f6 0x2ed421983fd0b56 0x30340dd8d0c810b)) (q (w 0x2e3c042808c8187 0x1c7406183e301ae 0xdc8518f0b14ee 0x16c26d862f0c6a) (w 0x16740ac89e309ba 0x18fc0f981c714de 0xde2d5800f0232 0x246c1fe84e31795))) (q (q (w 0x7bc6dc4085806e 0x35e0078dc28187 0x26d407f86371d19 0x5545bc900f01ae) (w 0x21ba06bc0c3001e 0x46448e80d70df2 0x1b1448a891b124e 0xdc2d5863f0caa)) (q (w 0x3a8c0f790f481af 0x2774289886f022a 0x196427189190936 0x21406b89290da6) (w 0x16ac007863f0caa 0x249c08c891d0b96 0x1d02042c0371236 0x27d45e6899f04ee))))) (q (q (q (q (w 0x1d143e087bf13b2 0x126c32c88dd0a9a 0x126c4ee85090a1e 0x24742e589211882) (w 0x1964042808d0232 0xdc494891b124e 0x311a06bc037186e 0x1b147f840ff867a)) (q (w 0x247407f89150273 0x9920a6c08d0232 0x138c42589190936 0x534284850f09d6) (w 0x3104042808d01ae 0xdc48d89271242 0x6c43c38cb8810b 0x35e03583ef01e6))) (q (q (w 0x42ba0a6c4eb1095 0x5660f7849707ce 0x2a342cd859f0c6e 0x185c41885e90522) (w 0x1d0a0c3cdfb0c1a 0xa5c3038fef12ee 0x7d40ac41b18b9e 0x17a42cd859f0c6e)) (q (w 0x31040c381b10ed2 0x1efc23a89f51242 0x126c2a687c50ff2 0x15343df89c917a2) (w 0x18fc0318a771252 0x46448e85ab001e 0xdc53889150936 0x246c04284eb186e)))) (q (q (q (w 0x294201bc4e7006e 0xf6c2ac408597b6 0x61e32d89de82b3 0xd2c19b829514a1) (w 0x61c5c083eb07fe 0x144c5b68b831632 0x6c62e580750936 0x38b20e3c3e915b9)) (q (w 0x15341ff87bf1392 0x99603a849b1576 0x2b7a15bca451b79 0xfac3e0826513b2) (w 0x172c55c854d07de 0x138c48c8147124e 0x126c275884b00ea 0x23844908c411236))) (q (q (w 0x139c08c891d006e 0x1e74636801c8577 0x3f6164810b01fa 0x3cba185c1830c81) (w 0x1b143cd88bf1d12 0xe9c6284319993a 0xd2e1cf8c50866f 0xe7e62b81d50e65)) (q (w 0x3ad21e0c33d1565 0x1b9c09543e39a8a 0x16641f182c301d6 0x172c06b833d0936) (w 0x266a095c0ff0a12 0x1f2c4cf86172156 0x1c4438a89d90ff2 0x23743ca43e38e1a)))))) (q (q (q (q (q (w 0x1d9a1f3c0eb1b26 0x4bc38683e314d6 0x394c284812b07ce 0x3fe19e85cb01fe) (w 0x21aa095c4cb1ce1 0xe841b243e38df2 0x11262658e6c86cb 0xb245c5834b16ed)) (q (w 0x39a451183268907 0x1b2c1b385311cd6 0x39c497896d1e72 0x7406e8ba2864f) (w 0x5cc0b690db012a 0x36c44940dd82fe 0x13460a38e6c8913 0x1344594880b111d))) (q (q (w 0x13466e08119006e 0x134429bc4eb10ad 0x414a268c1191b82 0x143c28487450be2) (w 0x19645ed89dd0e82 0xa4448b45998936 0x218c36283a1079a 0xcd4275885b0b32)) (q (w 0x172c40e832b068e 0x223c24d8e6d1086 0x19522ccce6d028e 0x166e31f86c5185e) (w 0xdc15d8dc10b31 0x370429b84d10232 0x51c47444d18232 0x3fe24d80fe8b33)))) (q (q (q (w 0x23e42a689db1a25 0x5fc05245d58936 0x21ac2ea80a58b36 0x172c0078b190a26) (w 0x38b22cdc8470936 0x278428489c908ea 0x153432c87bf13ba 0x172c47288f111f2)) (q (w 0x21ac05288e90936 0x3fc471859b0692 0x3c275884701ae 0x23a447288f10576) (w 0xb5c2cc88f70b96 0x46426888ed09c6 0x2a4443540a5806e 0x51c47b86f90baa))) (q (q (w 0xf8a07fc8e911da 0x361c19b88f71b86 0x3fe47682c901fe 0x120c70480e72189) (w 0x13ac42380ff11c6 0x2dc207fc2c9001e 0x21e443e83e3a22a 0x144c3c287d1155e)) (q (w 0x26dc58091031042 0x19640fe8ca306ee 0x2ddc08188b1003a 0xd2c6bd81f71c12) (w 0x13460a382c90906 0x27841f7850904c9 0x172c32c8ab913be 0x24fc49e849b00ea))))) (q (q (q (q (w 0x9964958933126e 0x126c8498afb1565 0xb2400784d104ca 0x42844264265828e) (w 0x172c2a684d10f8a 0x99442b88a30936 0x3fc2758147001e 0x9946e08e7084cb)) (q (w 0xc62132c08d01fe 0x283210dc2c90436 0x24cc43c82a10936 0x134637c883e8633) (w 0x6c4438459997d2 0x1664426892b126e 0xcdc6e184eb0632 0x3fc007821b0592))) (q (q (w 0xc646e088a28633 0xc660078d8701fe 0x3e742898cab0fe9 0x68c5bc849b10ea) (w 0x214c07e8af505da 0x258c4b68dc10b96 0xcdc10d8319125e 0xb2407f82651b0e)) (q (w 0x46427180a5011a 0x29615d8037001e 0x172c3e989d915e5 0x83c20e8f9c81fb) (w 0x3f439787a50fea 0x2bd418481a303aa 0x3bd4085832b074a 0x18fc0a881671716)))) (q (q (q (w 0xb244b885cb001e 0x21da07fc8eb0542 0x1cbc07e83431b86 0x59e15082c91e96) (w 0x2bd419580e70885 0x21540b381a316ba 0xcdc4b8800f01fe 0x24c447582a10592)) (q (w 0x3fe4b0800f0436 0xa844be8cb31129 0x13ac42a416791d6 0x59e07f8166841f) (w 0x2dc210dc1030039 0x1f4c5578fb907de 0xddc4db881f1042 0x25d44b8821b1946))) (q (q (w 0x2d740d18f2f0906 0x3c164834b16ee 0x3fc4be81671262 0x51c4bd40ff92c2) (w 0x3fe271896101fe 0x1c343978d4920e1 0x20d20b3c0750356 0x1c540208b5301ba)) (q (w 0x2dc43a087ad0dca 0x25141cf897d17b6 0xcac405893112ea 0xd2443b8335068e) (w 0x132431c85cb103a 0x3c0d58fb907d2 0x39c47584e312c2 0x141c33980f301d6)))))))) (q (q (q (q (q (q (q (w 0x59c3e98cab1386 0x25d42c3881d066a 0x23ac27588550356 0xdc15d80ff011a) (w 0x46405289710b96 0x138c4b040dd89ce 0x3744bd806302cf 0x46415d80ff09d6)) (q (w 0xde01b84e7014a 0x1eba052c7d318b1 0xb347d840dd94d2 0x25f403a8cb881ff) (w 0x84616b82108233 0x2d9206ec03501b9 0x374113822b04b6 0xbbc17982cb059a))) (q (q (w 0xec108808d18ce 0x195431f85ab09d6 0x25bc31f88f90b56 0xbea06ec4c709c6) (w 0x2eec3d589d3040e 0x2694099833d0e16 0xafc431806300ea 0x1e2c08c4207811a)) (q (w 0x218c03a81330e22 0xfa406e811989d6 0x139c08c40dd89ce 0x3e6c115411987d2) (w 0x35ca10dc06100e2 0x1b3c4be849b07d2 0x374431821b1fe2 0x3762d584eb0076)))) (q (q (q (w 0x9960f782a90445 0x37608c80dd11f1 0x172c3e989d916e9 0xaee08a8dac8233) (w 0x37044314319811a 0x23e427384eb12fa 0x75c6b0439f9fe2 0x1d145288f9f1aae)) (q (w 0x2dec7278d2912a2 0x26944ec878b0f96 0x51c38687110e2a 0x3104102807516c2) (w 0x107646e8989133a 0xbda221c3430ff5 0x18343088adf07d6 0x126c2e58cb90d86))) (q (q (w 0x2e9c3c587f91a8a 0x1c2c38889d913a6 0x31040738a170e1a 0xdc273897d133a) (w 0x13ac43188f900ea 0x138c4b78147134a 0xec06e8c771312 0x26343b58b6685ef)) (q (w 0x2da41a3833501d6 0xafc0d580d7103a 0x6c444282bb011a 0x1d44ce8c410b96) (w 0x10745178adc8363 0xbdc0d8893f040e 0xdc47c8147134a 0xec06e8c771312))))) (q (q (q (q (w 0x139c4be84e312de 0x44820d8c4eb10c6 0x1dd43e58b230a16 0x39c09787130e2a) (w 0x1b4c2bd8ad7110a 0xeb410888dd011a 0xec06e899d1882 0x218c273897d073e)) (q (w 0xdc271896f09d6 0x4cc28989b0840f 0xbde15d88850423 0x27243c583db1d69) (w 0x393c099870b0e22 0x35c20ecc4111ba 0x25bc4ce82f7011a 0x13ac431821b09c6))) (q (q (w 0x25f424d81b10ca6 0x287449f85cb09ce 0x31dc4c4839f040e 0x3ffa06ec03b01ba) (w 0x6c608a900f18ce 0x31dc1f98ea90af1 0x38b2103c5650afe 0x27540f3421b9d72)) (q (w 0x1d141f3872b025e 0x19446e82bf1882 0x1c544e48b4e85ef 0x2c5c62087cb0f7e) (w 0xdc2c3889120aa 0x92c2de439f840a 0x1db416e8d110772 0x274c53589d90f8e)))) (q (q (q (w 0x92e19e875b0ec2 0x3a7c02280491389 0xde412582fb008b 0x310419e8a9b06fe) (w 0x92e07980eb057e 0x3cc0758c410089 0x11654d837f040a 0x4cc4a180650dc9)) (q (w 0x1d844e987130eda 0xafc620804505f6 0x92c4cc80f301d6 0xb5c1ad8587040a) (w 0x1161cf80370252 0xdc6278a4b13e1 0x120e09482d706b6 0x1534721846b0f6d))) (q (q (w 0x1f1c44f89ed1cba 0xebc4f887611616 0x266462080450906 0xdc102839f0496) (w 0xb5c1ad80f10b0e 0xd6c44f40458252 0x1c2c74d812905ae 0x3a5a125c037025e)) (q (w 0x1c34535824b067a 0xe7c01b8045025e 0x1f2c62085bc808b 0xecc1bc837f0e2a) (w 0x81a125c7130eea 0x310c4c082078382 0x16ac01b824b0b7e 0x4bc125c70d13b2)))))) (q (q (q (q (q (w 0x1d0c1bf81de875f 0x3ffa235cc411336 0x45480782ed0c6e 0x120c43e846a8907) (w 0xebc19583430662 0x1c543e585ab14ee 0x2fba1d7c037025e 0xebe1d78341053a)) (q (w 0x1f1c4cd83db0dd1 0x1dd485480211392 0xa741dc87ab0eda 0xdc620822f0682) (w 0x1f1c1bc846a8043 0x31043ba90a91186 0x16661bc8e66845f 0x31040ef882b0765))) (q (q (w 0x2d7c38a8133045e 0x77e2cc846b0f96 0x77c1bf90631f3d 0x272409987e70dde) (w 0x1f2c3df8b5f0e2a 0x77e2cc8c4108d6 0x21f48078acd0185 0x8be07385ab01d2)) (q (w 0x120c3f3832b0495 0x29dc620887d0e12 0x92e04680210b56 0x92c28983431ca1) (w 0x81401081df0b72 0x3e2a125c587006e 0x126c1258065080a 0x23401081df045e)))) (q (q (q (w 0x862c38037040a 0x3ffc62d863705d9 0xeba117c5ab14ee 0x2f12010c08d0042) (w 0x45480780c307fa 0x250a125c5ab0936 0x8bc46b8da30656 0x4bc09980e700ca)) (q (w 0xdc62087770e2a 0x126c125888319c2 0x23453b80211332 0x3742d5839f008a) (w 0x2102010c0dd0272 0x92e24d804594ca 0xe7e284865b15cd 0x4e44268045006d))) (q (q (w 0x1d8c42640458936 0x21021d7c0dd006e 0x2b0c01b459b872a 0x15e22eac49b01ba) (w 0x166c1ba460f8382 0x29c406e88a30b96 0xeba2cdc0370272 0x21542718853008a)) (q (w 0x39e470643af89ce 0x221c54089bd0abe 0x17a430387d313ea 0x3adc3e087bf053a) (w 0x3741c1854d1456 0x126c1d788a30d7a 0x214c42d80371882 0x21547f885ab09c6))))) (q (q (q (q (w 0x166e2cd884d09ce 0xfcc2bf86871d51 0x15947dd81c10c1e 0x3fc42d5859b10ae) (w 0x214c02285d48b37 0x2184273885509c6 0x138c429859b00c6 0x166e19e910c808b)) (q (w 0xebe1d684eb075d 0x184e54081a3089d 0x1f4c4fa855f18c2 0x17c43e087bf110e) (w 0x3adc2a685e90be6 0x215c24d883f065e 0x2154307857b0706 0x139c195806301ba))) (q (q (w 0x11443088530d7a 0x310427584e31fe2 0x1161d785ab006e 0x21821d7cbcd14cd) (w 0x1b1453888550baa 0x13ac7f8884d0d9e 0xe046d74045808a 0x1fcc4fa8d9a8bab)) (q (w 0x183e748860d0c32 0xb4e33382d3114d 0x2d9412391330b39 0x83e273820e8c83) (w 0xbf2336ce8302dd 0x19ce62082f9121e 0x51a34cc5f91cc9 0x11e435846a38b4e)))) (q (q (q (w 0xafc45c44798bf2 0x31041a38be48d57 0xe5458046b185ba 0x55c7c48c328dcf) (w 0x1e441ed86970dbe 0x1eb43ff8827222a 0x2fe2377cc410f1e 0x210238ecbfb1f46)) (q (w 0x1cae27580370b86 0x54e16c843702a5 0x2134395886701b9 0xf8a16cc5a709d6) (w 0x1f0c3e989c9156e 0x216c2a687c10f7e 0x211c16c88570936 0x39b410784eb008a))) (q (q (w 0x214c1258036808b 0x1a9a022c20f008a 0x31da107c5fb204a 0x13ac02242d997c6) (w 0x43e087808c808b 0x1121f1c49b14c9 0xf8c44f40458892 0x1a9e35e8e768893)) (q (w 0x1822395c53110e9 0x44222460993d6 0x11164f386f28023 0x1d41508c3f1129) (w 0x23a40ef88f68de7 0x444406e472f91e2 0x1d8e00b8c528e63 0x1c2a3b3c32312c1))))))) (q (q (q (q (q (q (w 0x1bcc498476b972e 0x6c3b146f391d6 0x1d8e2f88eb68037 0xb662d3856505b1) (w 0x1e762fc853d1579 0xbe433986212111 0x68c19585788ce7 0x1d41508ccd0f56)) (q (w 0x258447581470d46 0x139c498808d09c6 0x1594569479f808a 0x740fa8fe08f5f) (w 0x2b5408b810318c2 0x42ba3d8d007215e 0xa441558baf01ce 0x157c052876e8f6f))) (q (q (w 0x1a2431d83b31c1e 0x40c52a87c90656 0x2a3400e82cd096a 0x1ec40d181bf0f6e) (w 0x406c41a87af2192 0x195453b80dd0706 0x23431f879f0b56 0x11427389311182)) (q (w 0x42941d940a5806e 0x3f47af46898686 0x8a44b881a300c2 0x16ac0228c0b0446) (w 0xbbc62185a28f3f 0x274c17d82bd0c3a 0x168e386870b13b2 0x1dbc30ec0fd12e1)))) (q (q (q (w 0x8ac88f81a30382 0x168c099806100ca 0x234620879f03aa 0x1142d5803712ea) (w 0x2f7c27389310686 0x120c43b45a3814a 0x310a241c32b0686 0x1e943eb8193102a)) (q (w 0xff42e580fd0ade 0x3ffc06189710abe 0x6c480781a30382 0x1b4c24184e312c2) (w 0x2f7c2d5863f0caa 0x2342738931014a 0x1c346e6911e8187 0x18720d8cc410ede))) (q (q (w 0x168a30ec1a30382 0x83c060825b0b2e 0x18746338a2f1bbe 0x1a246d1837f0362) (w 0x23040618877045e 0x114271896112ea 0x1b4c2418695006e 0x2f7c2d5863f0caa)) (q (w 0x2342738931014a 0x20d489a8a8c8183 0x45c081903f003a 0x1b4c24180c101ce) (w 0x23431f85ab0caa 0x2f7c02284e71262 0x83c6ef40a5814a 0xbcc6338a2f06d2))))) (q (q (q (q (w 0x29437940c19656 0x2962738045006e 0x19ca061c8670e61 0x1f4c07e89d31b06) (w 0x1c3438582910536 0x194c4ba8133199a 0x1144758075006e 0x1a8c0fb85a712e2)) (q (w 0x83e052808d0b56 0x8be38688d90e15 0x6b402280750266 0x169c4758971041e) (w 0x29406189750b56 0x3f1c40940a5806e 0x6b6103808c8187 0x45c08181f50039))) (q (q (w 0x31840078ea31fc2 0x81e007826516ee 0x3d2a052c0a502cd 0x292107c29b034e) (w 0x370402240a589ce 0x99670f825b814a 0xaa431b8a690971 0x3a8c176801d0482)) (q (w 0x3c1af811514a6 0x16ac09c8207037e 0x1f3443a43698c7e 0x25b44b181a306d2) (w 0x29c427181ad040e 0x18fc13285ab0272 0x1f42241c08d014a 0x221c2af856f13ce)))) (q (q (q (w 0x126c2e582b70bd2 0x68c01080a5006e 0x120c2d58139040e 0x18fc04680a5008a) (w 0x12e64818af6840f 0xe4c1c68f1f13b9 0x144c72788dd0b26 0x196410388790936)) (q (w 0x840d683690972 0x23462085ab14e2 0x2940228483006e 0x1c2c5b0888a840f) (w 0x219c06e85c313ce 0xdc02282070906 0x297c5b888ec86d3 0x27243fc8b610fce))) (q (q (w 0x1efc3e287150fa6 0x169c59187cb0f82 0x294022848306d2 0x1fbc58944b9840e) (w 0x1c5437787450ff2 0x126c2e588cf0e22 0x21f443c807516c2 0x143c284851310d6)) (q (w 0xdc62085870972 0xda435181f70b4e 0x81c05280450906 0x2e9417c41f7811a) (w 0x380c56e448386ee 0x120c1e682590972 0xaf431c8e33173a 0x45415d82ed048a)))))) (q (q (q (q (q (w 0x169c32981f706be 0xdc007820706d2 0x133a0fbc08d008a 0x71c65c42078956) (w 0x1e2c3e582071646 0x1c2c38887151392 0x71e02280a50266 0x1f4c3fc825103bd)) (q (w 0x1f2c3e087c50eee 0x23dc476854d00ea 0x1d424d88e311e2 0x2942c38e2b038e) (w 0x71e01b804503ee 0x77e4718bad1115 0x23408a88db038d 0x294418a80fc838f))) (q (q (w 0x1f2c49189511266 0xa5414d878b0ff2 0x333438687110e2a 0x24dc471807516c2) (w 0x393c46e81f71882 0x91601b8045014a 0x310423580151a71 0x1f2c38987750e1e)) (q (w 0x1c443fc8a5f0e2a 0xd0414e8a28802b 0x126c00a8b610e5e 0x166472788dd0996) (w 0x15ec2c38245002b 0x37406081a313a6 0x11408a803713ce 0x71c32988bb014a)))) (q (q (q (w 0x91604684cb0c7e 0x91447b84411279 0x279c06e80c10346 0x22ec08a803703ee) (w 0x71c2bd863f0ca6 0x30602284cb011a 0x3043858b6103bd 0xdc0aa81f71882)) (q (w 0x2b6c6d540c1808a 0x196c4ee41c7841e 0x1a5436941df8a12 0x18fc2d586550042) (w 0x1514022857b03ee 0x304107c08d014a 0x9162bd808c8183 0x992128c1f71689))) (q (q (w 0x45480742658182 0xc561b686d28577 0x1b4c209900d0039 0x3b842d082291e2e) (w 0x7bc14085fd0bf6 0xc521b4c115201e 0x45480782ed0bf6 0x7dc2a283690c6e)) (q (w 0x16ac31f808d0caa 0x23218ac0a504ca 0x3f43e04115822a 0x258c24d854d0883) (w 0xdb436984d912da 0x9040d18ef30656 0x403c6338b8f05da 0x221c3178637022a))))) (q (q (q (q (w 0x7dc0528545062a 0x18fc04686550182 0x38a2060c2650b56 0x2942a2856506d2) (w 0x18fc046865503ee 0x30606082650b56 0xaea107c20f04a1 0x18436d42518516)) (q (w 0x9f419582290766 0x18dc80782ed03de 0x83c1288887022a 0x29404680450b56) (w 0x23da107c0c106ee 0xc8c75288e3002a 0x2342c384e30af6 0x83c0608377014a))) (q (q (w 0x5601b81f7008a 0x4482008c0170021 0x1dd447888e31882 0x4cc38a87cb0e26) (w 0x161c4e98fd11b26 0xdc02280a51882 0x1ca400a886b03ee 0x4cc0748d92802f)) (q (w 0x1e5400b870b025e 0x21ac47880451882 0x142c7264017802a 0x2efc4f781e68183) (w 0x4bc09980e900ca 0x1efc5af87151392 0x30400b909b0f96 0x161c12d886b11ba)))) (q (q (q (w 0x11400a80371882 0x2940228323014a 0x279c564401789c6 0x4ba128c92f041f) (w 0x11143b6870b1f2e 0x2db212dc38313ce 0x14441f5873d1b26 0x407414e8297065e)) (q (w 0x33946208af90766 0x27d454083a913a6 0x9961c1849b149e 0x1e54145cd930265) (w 0x1dd438787c72136 0xea454082650ee2 0x293c4e989f519ca 0x96c4b189670936))) (q (q (w 0x21d212dc3831882 0x138c128825b041e 0x7dc0528045006e 0x37400b85ab002a) (w 0x2942a286d30f5e 0x18fc046865503ee 0x6b2107c0170b56 0x1be44b141ad8b56)) (q (w 0x9464b68875125e 0x29dc01081ad09c6 0x5c2d5820f0d2a 0x540fb80a5008a) (w 0x5e2f88f1e802b 0x2aa412385fb01b9 0x2962f480370626 0x22bc34784fb0035))))))))) (q (q (q (q (q (q (q (q (w 0x224a0d6c6630d7a 0x3ce45de41f79cfe 0x96e19d8b20841f 0x99613582751151) (w 0xb5c1ad81f7006d 0x9ae0228129002a 0x5416b835b08c1 0x374a13ac0450252)) (q (w 0xea43c1873f089a 0x2a0424d90d91646 0x161c497838304b6 0xd6c4b3866f1882) (w 0x4a401b801505ae 0xc9c769425b808a 0x96c1d68a7111d2 0x1f1c3b6882704ea))) (q (q (w 0x274c5af8a6b0f16 0x9ac3ad875f0ec2 0x258c3378037057e 0x4a400a82d706b6) (w 0x1d4107425b808a 0x4e486888e90a62 0x258c45e8037057e 0x4a400a82d706b6)) (q (w 0x83e12d80dd008a 0x24bc01b88ad10e9 0x5416b835b041e 0x39da107c0450252) (w 0x139c10785311f86 0xb5c1ad88bd0c7e 0x1af40228129002a 0x83e12d80dd0cc6)))) (q (q (q (w 0x130c70986851c55 0x199472b425b841e 0xa1c7f6426b8966 0x9d63018edb1e52) (w 0x7d421d84b505a5 0x12042fe8c0b048e 0x23a477181c304ea 0x1b2c35e892f01f2)) (q (w 0x159445e863f1c56 0x139c4b08e290b4e 0x5416b835b041e 0x23a207cc0450252) (w 0x1d7c0fa878b1306 0x91c16981f707c2 0x12042fe80dd1816 0x38a445e80371fba))) (q (q (w 0xd6c27389610936 0x114094801505ae 0x15942d38ba10f4e 0x3e463b84bd07d2) (w 0xd5434741f7841e 0x4c49782d50d96 0x18fc47481ff14ea 0xb5c1ad803705ea)) (q (w 0x15940228129002a 0x6b430141ff8b4e 0x190213ac2410636 0x7fc13a8b65202a) (w 0x199413580e3150a 0x2e8425e81f71ab2 0x96c07c82d918ee 0x169c27389611c52))))) (q (q (q (q (w 0x18fc45e820f0aca 0xb5c1ad803705ea 0x3e60228129002a 0x7de29185330035) (w 0x1ac20a8b851199 0x3e627180f883ff 0x6a0ffc0f303fd 0x4344107c51f0a5a)) (q (w 0x9ae4f5854c84b7 0x2d7c73f4275872a 0x121444a42bb904e 0x3cc0348bbc85a7) (w 0x1d5c35882fa80d3 0x38d216cc2bf16be 0x3ac6c943158be2 0x1b147d343238266))) (q (q (w 0x542cd889286d3 0x138c07c896d006e 0x2d841fb871087c3 0x37409c88e900ea) (w 0xdc00a8893090a 0x139c4b080f912da 0x138c1f0892f008a 0x19e43a88e9687c3)) (q (w 0x1c2c0248a9c882b 0x10ee03281331f16 0xdc00a82bf1581 0x138c27389610936) (w 0x185c1378740888b 0x1fe47b6899f0c1a 0x1d6c3af8a6b13b2 0x9c4355446b8b96)))) (q (q (q (w 0x543ff8445006e 0x120c5b08f128907 0x1d5c4ec8f6d133e 0x161c3ff87f50e2a) (w 0x3e44b685cb12ce 0x126c1f089630876 0xafc27184e712c2 0x111401b8045002a)) (q (w 0x42f40e38c828907 0x33620e3c2bf1882 0x71c7898e9f01d6 0x12e615f843b1882) (w 0xcd46168b1f1d2d 0x10ec2e58c410972 0x71c78944b9857e 0x1f5c40c899f118e))) (q (q (w 0x172c25c87530eae 0x35ac57582bf0876 0x161c22284830c2e 0x172c06b849b12ce) (w 0xf844b180f912da 0x139c4b08015006e 0x107206bc4e3008a 0x393c15f81ff05ee)) (q (w 0x23c415b8020838f 0xade06b80450b76 0xfac59181190f81 0xadc0e342f78a1e) (w 0x35c00a80370b0e 0x11417b849b0b96 0x71e022849b191a 0xcd44c68bc30e19)))))) (q (q (q (q (q (w 0x1ccc3de8133068e 0x310403a81ab103a 0x226215bc2bf03fe 0x60c1b480dd0b86) (w 0xcf41a4893710fa 0x35c01b80150656 0xbec6e68e9e85ef 0x20640758b5f0e2a)) (q (w 0x23c417b8d11082a 0x161c2df823312ea 0xdc07c82bf1882 0x350a119c045002a) (w 0x79c3ad846b083e 0x19436e86e50e4e 0x172c6208133025e 0x310a1b4c2bf03fe))) (q (q (w 0x1c3438589d91c3a 0x4bc075836887c3 0x3c4a1b4c2b707c2 0x1c2c4e982fb04e2) (w 0xc07589d7025e 0x7fc1174003857e 0x1f4c624422f857e 0x1c9c0f3875b08d6)) (q (w 0x19416d86dd0dca 0xc1178133025e 0x8cc1b48347066a 0x161c0ff81c7056e) (w 0x11406b82bf1882 0x172c00a800f006e 0x3f8424081528007 0x8f416a82391816)))) (q (q (q (w 0xb5c07c800b1596 0x169c3758013002a 0x18fc2b280d70996 0x293a0a9c03705ea) (w 0xdc2d5802113ce 0xf9a0e3c0d7008a 0x4cc0978b230a1e 0xbec3b087130f8e)) (q (w 0x23c4714815303aa 0x126c72781c711da 0xdc00a82bf1882 0x71e02280d70006) (w 0x3a5c05283470e05 0x1c343858a6b13ea 0x32c439386dd025e 0x16740208a6903ce))) (q (q (w 0xbec0ea82711fbe 0x310431f858713e2 0x35c2658015057e 0x15942d58037008a) (w 0x4e416980dc814b 0x5419e80371262 0x68c55140dd89ce 0x3740da8af10492)) (q (w 0x4cc097806501d6 0x1d6c3b08a6b0e26 0x3e415f8c41014a 0x16ac022800f006e) (w 0x5400181c72196 0x3cc20a40a58aca 0x16fc4ba823305ee 0x11400a80370b72))))) (q (q (q (q (w 0x37405290c681bb 0xc00781c72196 0x2da40d48952814b 0x2724620873d1906) (w 0xafc4e982fb03ae 0x297c273897481bb 0x266c3cc85168273 0x1b9437487b50ac6)) (q (w 0x19ec2e880eb0dbe 0x19744cf8c630352 0x4e406e83351272 0x1f2c4ff8d551a12) (w 0x29ac4ec89d30ff2 0x1c3438587110e2a 0xc05280750266 0x35c15f8c410b0e))) (q (q (w 0xe00a8037008a 0x108a052c73921d5 0x41d44ff4139880a 0x443444a41b581e2) (w 0x3c41a48414838f 0x1eb43ec8b7083cf 0x1a40d580eb05b2 0x1d7a117c2bf217a)) (q (w 0x54c0ea82fb07ee 0x5415f820500ea 0x2f7c7148045006e 0x820a9c0f90006) (w 0x54c47b80219ae2 0x2f7c02280d7006e 0xda0a9c0f90006 0xc5ef80450042)))) (q (q (q (w 0x15ca010c0d701f2 0x17341f587870fa6 0x390c36f87951d6a 0x31044e989c91a12) (w 0x3ac5b1819f0936 0x1d485e80690356 0x54c4c3802111ee 0xafc0018bdf1332)) (q (w 0x11406b80f9002a 0x355406e4003806e 0x320c74b4015857e 0x8615f8c411aaa) (w 0xde54f89f71a25 0x24b2022c6591665 0xd7c04640698206 0x37638e808c81af))) (q (q (w 0xa9a07cc4370731 0x54e30686170bde 0x8ce0e2835d05d5 0x9260f08d410b19) (w 0x33d215bc51f01f1 0x17ac20642bb8576 0xb566928f6685a7 0x3aea16ccac70119)) (q (w 0x203c04642f79732 0xb36166808c86bf 0xda632d850915c9 0x2321cccf43154d) (w 0x271c04641b98372 0xbae175808c87c3 0x232177c2ef0119 0xd4404642ed85da))))))) (q (q (q (q (q (q (w 0xd761ae808c86a3 0x232178c2f10119 0x44404642f385e6 0x40e081808c8223) (w 0x232085c10b0119 0x6fc0464117822e 0xb26164808c837f 0x2321b8c2d706e1)) (q (w 0xb9c04642e585ca 0xb2e165808c85cf 0x2321abc3570119 0x71404641c18382) (w 0x72e16b81ca838b 0x7320e9c2d703a5 0xba404641cd85ae 0xdb61b6808c85d3))) (q (q (w 0x2321b5c36b0119 0x2bd404643e796ba 0x38e16b80e287ef 0x23220acb8f0119) (w 0x2b54046441d97ae 0x10ee64f808c883f 0x232222cc930119 0x3184046446b98f2)) (q (w 0x12e6633808c8907 0x23226cc2d71951 0x26cc046451f997e 0x14ce695808c8a47) (w 0x2322b1cd2f0119 0x345404645739aa2 0x165e50a808c8af7 0x2322cdcd330119)))) (q (q (q (w 0x2a3c04645a39b86 0x16ae651808c8b4f 0x2322dcca310119 0x29040464497892e) (w 0x1736774808c8b7f 0x232051c0a30119 0x3c34046460391b6 0x18fe7a4808c8c3b)) (q (w 0x232320cc170119 0x3fa40464107820e 0x19967cc808c8ca7 0x232339cfc10119) (w 0x3f6404646859f4a 0x1a8e625808c8d13 0x3621adc2d706b5 0x33bc04640d985ae))) (q (q (w 0x1ac6857808c8d57 0x23236dc2d72249 0x334404646eb90e6 0x1bce502808c8ddf) (w 0x232381ca730119 0xb5c2bb471d9f92 0x18e16b80628aef 0x232397d0ff0119)) (q (w 0x1e6c046473194aa 0x6600c808c8e67 0x23218fc31f0119 0x3e5404640e581ca) (w 0x1abe357808c8e73 0x23227ec4fd0119 0x2e2404641c98392 0x1e6654c808c8ea3))))) (q (q (q (q (w 0x2323cdcda50119 0x28bc046479f9cc6 0x1ec679f808c8f5f 0x23216bc2d7064d) (w 0x3fc04643278af2 0x15e6482808c81ff 0x232281c5030119 0x1a4046436186c2)) (q (w 0x236119808c80d3 0x1092119cc8f1c7d 0x6a3dac2131e1e 0x2582290c5210a5e) (w 0xe34390452f8a4e 0x1ede0798f4c8e43 0xb5c73586272089 0x25b436583ad1e62))) (q (q (w 0xaee15d88928c4f 0x15c635d85710d6d 0x3c44af47b98c8a 0x1f262f48f0a8f7b) (w 0x1f3633582cb0c75 0xbc205ec6ff0179 0x16021abc2cb06ae 0x12847fc46ff8972)) (q (w 0x191c6b347d78916 0xd1c0d78a20900f 0x13ec22b8808901f 0x2724387815889f7) (w 0x3c820acc76d0ee2 0x1e540ac83b32236 0x20ae288850b0e8a 0x352436f88d7085d)))) (q (q (q (w 0x334c1be8f210e7a 0x33141d9911b0526 0x34da415c82b032a 0x27d43e58cf11c42) (w 0x446c3858715198a 0x3a421748318526 0x1a442958742885f 0x1dec1db832b065e)) (q (w 0x152428382a119aa 0x367c4d086632236 0x20c43fc87cb1346 0x5642ac87110e2a) (w 0x5662178955132a 0x6ca295ce7f1139 0x32ac08c8d19005a 0x1f3a08cc5cb13b2))) (q (q (w 0x1b041b241b3847a 0xafc19d8dae847b 0x39c3b5812e86cb 0x1226244896e8d23) (w 0xcf419d872b12d9 0xab40c283ca8e57 0x1f7c1ca88928ed7 0x1f3e1c488928ef7)) (q (w 0x9fa3efc1291ce1 0xc7421e8437094e 0x340058105011e 0x107c1f3410582f6) (w 0xcf44fc889c894f 0x115e22b85349063 0x21061a485130dd9 0x42423c50b1119)))))) (q (q (q (q (q (w 0x90a008c4b50966 0x272455284d31976 0x28cc4d1424393ea 0x21ce4dd86b290d7) (w 0x220e4e489f512b5 0x3352443c5131c09 0x181461e488b8656 0x448a446c67f0cf6)) (q (w 0x2fda448c12f1a92 0x37d244cc5ed0812 0x276c28785d116e6 0x1ab47f148a79c42) (w 0x5fc86d46ad8cc6 0x3ada456c53106ce 0x138c47a48af8936 0xd961c083649163))) (q (q (w 0x432a353c63d0d4d 0x23d400188ef1ec6 0x3a62458c8b111d2 0x123c30648b58092) (w 0x22ee6b58f2a9173 0x137a461ccdb0269 0x233632784b70242 0x25aa467c86b12d5)) (q (w 0x139c46748d997ea 0x330479e48db9512 0x139c1b3832b057e 0x1384273885f11b6) (w 0x23f446d48e189d2 0x6a46dc4e111c2 0x349489548e18bba 0x255c5d780bb0082)))) (q (q (q (w 0x166c07f861d01ce 0x15b40d1802d07d2 0x339417c86210ade 0x265434786311882) (w 0x24322cdc6031102 0xecc57c8d1d00ca 0x1db4413812f0266 0x1d844e98b5f0e26)) (q (w 0x2432471c3831882 0x2be40978dcd186a 0x1ddc38a89f50766 0xe0c62087d90fa2) (w 0x22041c188e30b36 0x265449d89851346 0x172434786570c06 0x236c2938c551512))) (q (q (w 0x233a1e3c3c709ce 0xf1e1e386c90d7e 0x272438787e716e1 0x166e4ca876d0ee2) (w 0x1f4c2cd89a71139 0x139c4ca89850362 0x7a4007841f04d2 0xf1c1b6832b1a9a)) (q (w 0x13a466b88db204e 0xf1e886889c83d3 0x21ac2cdca890656 0x409c0f48cd709ce) (w 0x1bec68241e991b6 0x1f661c589f08df7 0x1a363468ce90d1d 0x22c2471cf010611))))) (q (q (q (q (w 0x40ac2d048e58ce6 0x1d442da48e98b3a 0xfd430e8639092e 0x10cc0058c990006) (w 0x187431a862b1a76 0xbb224bc11707ea 0x1d9c429461d91fa 0x1c423b3ccd711be)) (q (w 0x2f9c09a858920da 0x16261508075173e 0x335c69182b70a7d 0xade35e87670cde) (w 0x37c00e86e10aed 0x280c7818c75181a 0xdc41c081f71232 0x6b444982b7125e))) (q (q (w 0x8e41208281050e 0x164483586b31c72 0x237c00188bd06ee 0x1af431e86630ece) (w 0x411407c8f1081bf 0x18f471c906b0ece 0x6b41b881f70d7a 0x41ac71c82390482)) (q (w 0x1af431e80030b22 0xcac6d741f7875a 0x246415f80df035a 0x14e458b8960835b) (w 0x27c43b087c7035a 0x14ba0d6c91901be 0x6b435385071646 0x24644f887610f8e)))) (q (q (q (w 0x2c6a0d6c0df117a 0x141c4b08b230e56 0x6b41d38ef109ce 0x1af433188bd03ee) (w 0x275c48c41ad81be 0x189c06f88530d36 0x6b449788df0ece 0xadc74a40df8cde)) (q (w 0xc0d6892f01be 0x415a06fc6bd0cc6 0x17a450181ad8b92 0x198c83586b3041e) (w 0x41140f489610936 0x1c0c48c863d0d7a 0x7de3b380df117a 0xa1e38e84c50d61))) (q (q (w 0x307c1958f551201 0xe8c802894f125e 0xddc14382390482 0x24640f4896103ee) (w 0x1af406f8703208a 0x1d9c45e86630c7a 0x139c457896081bf 0x259406f896f0bd6)) (q (w 0xa1e1bb81f78006 0xc240f58219094d 0x86619286430592 0xade28f81c10c7d) (w 0x23f44978383115d 0xa1c10c89190bd6 0x259406f896f117a 0x1d9c27389610006)))))))) (q (q (q (q (q (w 0x290c333868c86e3 0xe0c49783cd055e 0xdc415b904503ee 0x22f414382191232) (w 0x7de3b380df12de 0x8662d58e8906bd 0x1c9c39d84f71645 0x5e4139847303ca)) (q (w 0x1fe43e387e902ee 0x208c41280490e3e 0x380460380b9104e 0x246433989631126) (w 0x17ac102894112ce 0x25bc3e7800312ca 0xbb415e8f5a83cb 0xc4b285eb0d22))) (q (q (w 0x25840f2896f0f9e 0x214c3b380df0d92 0x7dc365892f11be 0x1fd43f48a5083cb) (w 0x113c61c87d3053a 0x2a046a983a90872 0x1a72143c5610bd6 0x126c454860f053a)) (q (w 0x28dc14342b78872 0x312143c3830766 0x20cc02680cd1092 0x3b941448c7d024a) (w 0xc240c680e106ee 0x190c0f5846b0c76 0x258c2b382871232 0x259c0d181c105ca)))) (q (q (q (w 0xc4b288bd1282 0x258446f892f12de 0x15fa062c2690656 0xadc4b140e18b5a) (w 0x1db44fa83a901c2 0x1c6c1d9865f0cc2 0xfdc25c89190706 0x25942f5894112ce)) (q (w 0x6fc06240e18006 0x27d41d482b6818b 0xecc32f86610eda 0x6362f583830e36) (w 0x11ac471804d1d11 0xa1e173864303d6 0x258c2d684c70b09 0x25944a08967031a))) (q (q (w 0xdac06280e10006 0x107c134836d0d02 0x7941958687117a 0x1b2c49786c912c2) (w 0x1d9c06f896f03ee 0x6341438918831b 0xdb413480c501c2 0x1a1c340836b083e)) (q (w 0x24bc4b081e50656 0x22f40fb86cb0d92 0x37c4b7876711be 0x31406f8488818b) (w 0x3cc486240e18656 0x3844978367018a 0x38623088df10a6 0x2c8a0c6c3771d6d))))) (q (q (q (q (w 0x1fe43e5860d19ce 0x79624d87110e2a 0x20cc15a818d0799 0xb5c0f2812d00e2) (w 0x17ac3b3866f2082 0x38406280df12de 0xc4b286cb075a 0x258424d88df10a6)) (q (w 0xaec48c40e199ae 0x37c4b785eb01c2 0x316062800312ca 0x25bc4498389115d) (w 0x25bc2f580c5125e 0x118406f800312ca 0x37e24f8f74818b 0xbca070c22b1161))) (q (q (w 0x18dc176418d81ae 0x7060e088b083cb 0x148a0c6ca3f0319 0xb2c3d1422b9f9e) (w 0x6341f083d5079e 0x363417f428782fa 0x263c86a8520856f 0x1efc1f48f570992)) (q (w 0x1cba15dc54716da 0xaec28381730142 0x1dac66e84a100e6 0x91c3ef89790796) (w 0xaee0be8a3f11aa 0x91c15d83a310d5 0x79431c82cb038a 0x35c1f0818d0b7e)))) (q (q (q (w 0x1f7c524892511aa 0x40f4039830e831b 0x26ec3b588390546 0xaee28988d510d6) (w 0xbb20fdc1fb0b49 0x31a41e642d78c66 0x16c2172c9bb048e 0x1b1417281c50372)) (q (w 0xb2c0cd800310ce 0x38f42e58f4685cf 0xd844c284a10546 0x6140e288811072) (w 0xb2c79d82e502fa 0xb9c05188b112f2 0x66c32085bf05ae 0x144c693430f85e6))) (q (q (w 0xd7e4c285cb12f2 0x5f40b484ff020d 0x68c35c835f1102 0x2202083c0a305e6) (w 0x724123818d0576 0xc3c50e8107038a 0x25e449280a31162 0xb2c16482cd05ce)) (w 0xb5c2df87df075a 0x66c32086950346 0x83c6a305e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,51509734915701146394773334972493348868),(3,572025876515356703),(4,1805979735667294212),(7,163),(8,14161658060),(10,68627642574071256218709179482255990809),(11,314474553006017673191443873838),(12,127008962437172),(13,14631420108),(14,9798992004),(16,51513832128340463358948483600830767129),(18,12102523333613684621382),(21,1477219162093846533),(27,572025879065829436),(29,17047003262),(30,631419243951217368773113823364),(33,292764214429294599),(34,4686036004053637832752),(35,99143944944950097314693188),(42,13825794191),(46,9076870068535266394247),(49,1139537709519003701),(51,139103321989303),(52,11007057972),(55,1333088032106160145),(66,172883715313535167092873965752103857389609),(69,15385147562957692182545),(70,1031430429486719028),(73,8707854109071897665669),(80,108313439240333),(81,1008912430745722932),(82,262473514794756239832709087236),(85,5801031612904732064010244695760913),(86,1585335794821365789),(92,572013784303386662),(93,292768064666279956),(94,15975240682192081371144),(96,53332421566493),(97,1715962174986035298),(98,139104932773974),(105,292764214429392915),(106,15975249690491451768851),(107,106115556941876),(108,5071211535724672334564730135298101),(109,4685909879624235917343),(110,77380661164097658315481140),(111,202317387800593),(112,1044931881580167208),(113,100067571884085),(114,9076662876008936013876),(118,8356615219942491063378779987714054),(123,391851654045212697),(124,1153060608130384091),(125,1116979029519540358),(126,1878069770868719652),(127,103365100068916),(129,10000425012),(130,67707963172960929854849157),(131,9408708775684315709492),(133,84122639835188),(135,10268876852),(136,86321663090740),(138,10537312308),(139,10000310324),(140,69288544843963013433794946123700699165),(147,16644251744),(149,1761304),(155,1612358492500017239),(156,99143871148967148145139716),(160,130869245464508722273484819),(163,139103523110999),(166,136901411913752),(168,1040432131183157383),(169,7464679434332497746417056540327952),(171,8032745365302281415640391833042985),(172,982999348172468244482850267161),(177,29319845686868234897358860),(179,136904230830166),(195,563009333559525467),(197,9445881518899636953303),(200,53331011706888),(201,188024743452742),(202,1445725305884565583),(203,292766963879583752),(204,1148557009173881015),(206,8117414157133615890459),(207,53332153065480),(208,563005482315620381),(214,130299510661200),(216,125732196242429276030476313),(217,58337054090517623159799948),(218,4611924736697375596552),(219,10773348927599102173188),(220,95119098552372),(223,92919806599220),(224,125905154768936),(226,125905692565556),(227,8264573726324261576757),(228,1031427678694064180),(229,774711505958502453),(230,1026915284316102709),(231,1026915284316102788),(232,17046904958),(233,1026915284114505781),(239,563009333559517264),(241,463901001544572935),(242,124807187431476),(243,37783433354930146722947097),(244,1139536065151549495),(251,9445872513348574822452),(253,74357719596934552016511111),(255,454892702778204165),(256,1035923583082487942),(257,1035927981531652233),(259,22952960087),(261,2068969201561778894193766430818310),(262,16644841496),(263,16980353230),(264,563003281681621000),(268,75263528333258758529654836),(269,103367068692166221182287876),(277,64986884071752070709035060),(279,309517050082199002694948298777),(280,9445881518899099844731),(281,633883637795498102418650144918),(282,125357547167876),(283,71939609694265668510605484),(285,105565935550637),(286,1148557006153900205),(287,4259943249667425795935813604264818132923138092),(289,15237582609869212811268),(290,16979828788),(291,102266259734690),(292,463924641380319279),(293,5608247095404676964376),(295,7464199112991943486774798014808080),(296,76170739314895133405356118),(297,202315508588581),(298,1657368647431487533),(299,126034501461787381667758092),(301,9408979015305015074978),(306,436884902143975463),(309,572010484359217207),(314,572010484359159839),(315,210015244754991),(317,10537312390),(319,62871743399174749788635270),(323,9445602263832003289140),(325,1788082988123365394),(326,16040902799),(329,1441221704109383721),(335,74962182506742967994728631),(347,1616826354777866278),(356,12282388532),(357,12550823988),(358,12013690932),(361,4685936918815528378399),(362,13578199798119408263215),(363,138001326964788),(364,103366039478324),(370,5192928283521803565767378060279970),(372,103914923008052),(373,103366039732276),(374,103366039601204),(375,97867541938228),(376,846774597487591476),(377,103365100077108),(379,56826647010265992777517147403539652617),(385,74357129229051205103542439),(387,104465886920854),(389,77078097811932906299605149),(392,131406673617100),(394,2576140874392338474293129160089644),(395,66497856833787026402918545),(396,106113879220276),(398,66498963579883003948712076),(399,8449478085502699847732),(401,14647975838708488413205),(402,140754200363191),(403,1044961020249145396),(404,59243416400319521383055493),(411,1148544910854865071),(421,1040437629077045423),(422,4685765755088364838920),(423,307041168638452088749129302044),(424,106115557187636),(427,842263300809064500),(428,74356059173766546995822742),(429,9335092916379678318617),(430,106115557072948),(432,9408979013654874849332),(434,292764215905869853),(436,68725987041340),(437,139100905906228),(438,139100905775156),(442,572025879401054268),(455,210015244214303),(459,51510140682738183577860897397419638814),(460,4685936913316963663932),(463,563003285842821180),(466,1148522920622260386),(469,56630687506440),(471,517249969381982002508687944186045084901422),(472,3984857043629741932592),(477,9445881510652762874046),(480,563003284097769513),(483,1116928445742768181),(491,860288146155643045),(492,138553766576195),(493,22951944211),(494,1148541614736023735),(495,218259904036963),(497,436896996973273119),(498,950348591616016516),(499,103366375276596),(504,1459221259950268420),(507,100616321007668),(509,125358017388676),(517,56630687752199),(518,4685968444012919971871),(519,9408708775686329204896),(520,9445881510652964200638),(522,97868145918004),(523,69521425950599287018021011),(524,14056914439506230026321),(525,874016801191287238682191536137),(526,76169411045731338307141684),(527,1139514621251829812),(528,118209782268051),(529,12102523333613012975620),(533,14905541226988472606773),(535,47830702170131),(536,15053020595190753755202),(538,77078097640790622163222690),(540,32946955232168386186657838),(541,77380661434328480908329012),(543,126451018555440),(544,1589839394717007908),(545,562985690300915737),(546,9408663730892552978484),(548,9297717512835560906807),(551,7220787912409933663549492291813412),(553,1139547611433074881),(554,1044961022799651021),(555,9298167940976811319452),(566,1720571878760570950),(567,56630687637529),(570,227057674674255),(571,8707908163813708087502),(572,633902378211953671197079232678),(575,77078245480472634096861318),(577,124807187562548),(578,572025875844210719),(582,631419243840500862888850063522),(585,193522435891277),(587,9371986441918412267572),(604,124805576818740),(608,8560329705974398378119),(614,1144037457567416407),(616,47153715338174430785839128),(620,1135011021691519029),(622,14966907031),(630,562980193548083225),(636,15385147558010829815834),(637,1117015317967151310),(638,81922609283096),(641,628938225273672803719658389556),(653,136354543149262),(654,9408884439714182652111),(655,9445872512250003554356),(661,1396252232449974325),(665,1139516820878950452),(667,136904499298328),(680,3984951637365066612804),(681,9445872497405053116589),(684,119996218070693340279676946),(689,1139516820879081524),(691,15436906723),(693,567044850418962585529831628948),(696,631424382513230111344000762046),(697,990910128676118580),(700,1134989028707237940),(701,68916889231285581740482612),(708,3800466164084902141972),(709,1612349146651181143),(710,1612345298024587311),(711,1035897740129394743),(712,9408979025202230313134),(713,572010485164728382),(714,118209782145156),(715,1148557007965921332),(716,68723839295543),(717,77078356169950313929170997),(719,1071984270166769830),(721,801736402056486964),(723,9445872513899069415476),(725,1121500773101920308),(731,4612235513111626752041),(732,9445872513898734166068),(734,871547570499917299768749309996),(735,135802303709236),(736,436899745752383536),(737,69824827285535),(738,1612476690469806167),(739,572025877991768119),(742,100616321081396),(746,292766964819312671),(747,1603350193599430733),(749,7464233776522707238867563194990636),(754,130307430383788),(755,138554371571884),(763,13503584176538181550126),(768,131407076245678),(769,140754468184116),(772,4685972947611339382833),(773,99143871261569238021226545),(776,111232096363470263503101960),(777,520010610647918452829877584535937855471662),(782,1139516820543406132),(786,1878068121400131634),(799,135802303840308),(808,210015244755023),(809,9372053975568166846516),(818,633902377621486702609304911924),(822,552187755378171936426568073356),(824,9076870067981147463751),(834,77380661164101506740518964),(836,77078171616918100075774004),(838,9445872513899270996140),(843,210015244214327),(844,9445881510652964102334),(845,1148557007093506231),(847,7932987261437885997188),(848,38387896273771052065546287),(849,103366039642164),(851,9408979025201693687970),(853,77380587498725151291490356),(854,77078356057357582922604706),(855,8449626711987856973876),(859,1153061708313116862),(865,1657393387718156329),(870,51177813408810595619684113652467777542),(876,812118891499541243854078394372),(877,9334737104521325355032),(878,14499438108649850052614),(879,1787965337157812228),(880,104465886683271),(881,124824616366435576399953939),(882,1823994134176776196),(883,4686022487209253724191),(884,1842008532686258180),(885,9445872497402972512308),(886,15385147558008749203476),(887,6567730009707427373108),(888,463918595073040422),(889,127558717841460),(890,176478864670768),(891,188572754296840),(892,563005485268607005),(893,572024229798387782),(895,8560320682279046381620),(896,1751958533056086060),(897,9408979025199075967028),(898,193528878342224),(899,314474552969025094856703647780),(900,19949194611137382822494212),(903,3449113),(905,3514649),(906,3547417),(908,136905774579798),(911,3547423),(912,421971238626495625348940635779010127872006),(913,968378385771577497),(916,3252519),(920,12617670708),(921,1148524020133584948),(922,436875554885640197),(923,3547433),(924,70126147164336837134172212),(925,14499618272979467206722),(926,1783483730447679532),(927,307041169708493860410606764060),(928,1819512527466643500),(929,1842030525603495980),(930,14942340130748496445506),(933,123615026459538941398024208),(935,74356059173768746019111074),(936,125906027847732),(939,3547445),(940,3984960646214058655780),(942,2089330854743483207648287756976153),(945,572010484359356478),(946,139654620258367),(948,60479649742896),(949,7121298999746925633681),(955,3547457),(956,3252549),(957,529876724710416528707884081190),(958,16913375373),(959,3318085),(961,3318087),(964,3023177),(965,3481929),(966,197367034945544),(968,22951944199),(969,1032566819040810254300793307167),(970,14610298737421724516418),(971,3318109),(972,968374536339898420),(973,137999716352052),(974,77380661434359820211380431),(975,1139528916379344948),(976,93694038664112275101630468),(979,1044961022799282309),(981,292766964349345800),(983,116009483796532),(984,100616321048628),(986,54504352029562670621589363097424175112),(987,11363433067675876794373),(988,631424382218050680967256342718),(990,2287666511357753401369),(995,3514721),(996,77078245372369198797570159),(998,9408947487359112798260),(1001,3416421),(1002,3449189),(1003,74959894790674969426403409),(1004,1396148323769294879),(1005,8117414155484079988869),(1006,1144037459110977623),(1007,1253462),(1008,3481959),(1011,18790686725),(1012,1657385142790660173),(1014,1040435979809554582),(1020,3481969),(1021,35738154770457),(1024,8560329707622524969126),(1025,13134568224770857803817),(1026,51177427936563469212387987541813526534),(1027,1148539965200187542),(1028,136354073264332),(1029,563005483121025065),(1031,563006585048571949),(1032,1116993323170717828),(1037,436899747228794935),(1038,563005482785480745),(1044,10939998260),(1045,172881056634404904272801227475779668123673),(1046,153948272066585),(1047,609136323133350497794323972231),(1048,9150157086438264938549),(1051,106115154288692),(1056,15385147560757058314260),(1057,548888),(1058,1117019166525284393),(1059,2150175606465101724096830399414301),(1063,9408979014204631015586),(1064,1396151622304153631),(1070,8523669591),(1074,131398888071248),(1075,140204444549313),(1076,74355948493304299130757207),(1078,124830741505233141583831127),(1081,633902378359595186576185196706),(1087,202317387898928),(1089,227057674862679),(1091,563003285574221853),(1093,175934544551977),(1094,940942633329894458006448947260),(1095,138555176222744),(1096,15090697696477517783065),(1100,227056064061519),(1101,11363649245956354228265),(1105,16912449560),(1106,131407076188334),(1107,68725987008589),(1108,495449289687285808),(1109,9408969986661927780404),(1110,1139516819134095493),(1111,69826371133502),(1112,1376296),(1113,13135072653769861390372),(1114,262464748901864310168371920935),(1115,262462633281657466569179332624),(1116,202317522370639),(1117,111234383827305894330892335),(1119,9445881510650816422063),(1121,202861573210120),(1122,247727118979637268),(1123,14021128846212858257453),(1124,1657384041869353007),(1125,14906410433264178700348),(1126,999917328065290387),(1127,139654621478967),(1128,13134644787066249322537),(1129,9372080964727183515735),(1131,14942159953224739758086),(1132,188033133101159),(1133,139103321989175),(1134,6510272591),(1135,14362550358),(1136,1139541013222342862),(1138,1031427681042202664),(1139,1153061709319733421),(1140,631423777533779945867128914054),(1145,436884901539946521),(1149,869298643609600052),(1150,139101174472756),(1151,1711436586065436741),(1152,9445872513899271258316),(1155,62870636581019528467644549),(1156,1148554259388358860),(1158,2150098845719558013830939430526982),(1160,572013783363805225),(1161,7139715221655244070559828821950492),(1187,9408663734191759048854),(1188,188572754296900),(1189,1657393389127606289),(1193,218276010057732),(1195,136349240836228),(1199,279256165937225748),(1204,13135667103081949831245),(1217,1477224662806372377),(1227,66498188942734347585355909),(1231,1711436585125765173),(1235,1441187618913443871),(1236,188023401275474),(1237,1540287703248683087),(1238,76473782579684604398510133),(1239,18858385488),(1243,210015244755006),(1244,1720444885032951839),(1245,1148524020670759074),(1247,32644797613781719076642852),(1248,27716673606),(1250,47833453633544),(1252,3383639),(1253,2810185),(1254,47834125090824),(1255,1950091627691679780),(1256,56630687752233),(1257,3383607),(1259,279253417023709204),(1260,3416445),(1263,563017030879158364),(1264,563017030409396301),(1266,391858252255797268),(1268,47834258939921),(1271,22951944243),(1272,170428463505461),(1273,1153061709319864540),(1274,3383679),(1277,3121521),(1278,4612235518062315143248),(1279,11363757328498918924313),(1280,3800421128089433776153),(1281,1148557009912430812),(1283,14610298723676822315039),(1285,1148557007965921468),(1286,4612122911576070422557),(1288,1157562001888608320),(1289,1148557009912299708),(1291,153934379556884),(1292,3137889),(1293,25703489616),(1294,141295700901952),(1295,463926292795506726),(1297,15906668685),(1299,1589839394113216572),(1301,3579028674008131797040),(1305,136347965382711),(1306,1720444884831707191),(1308,136351656697943),(1309,292768064330924070),(1310,911198226375359866452390543440),(1313,869296994543542434),(1315,3023207),(1318,563005485335814192),(1319,27649646672),(1320,262470492037476332793191841836),(1324,1148522370866495638),(1325,139654620569687),(1326,1107989974219931795),(1328,77380661434351570652512413),(1329,77380587498732848208527522),(1332,9076843046387410083975),(1333,3416373),(1334,10920927384338228887577),(1339,140204713124072),(1341,9408979015306290380975),(1342,3383655),(1343,2941285),(1344,210015244476478),(1345,116010759012502),(1347,38484584857617),(1348,140204712927420),(1349,572025879535419440),(1353,1720563082667417662),(1354,227057674674238),(1355,194076621135959),(1360,1391681012522254396),(1362,227054990057510),(1363,226503757905980),(1366,202317522280496),(1367,3449175),(1368,4686022481711024578591),(1369,53330676514857),(1370,4563607569),(1371,3449161),(1372,53331683213320),(1375,20736843796),(1378,1126035161940942995),(1383,9298203974172413624516),(1384,180326148710470),(1388,3449129),(1391,1711436585126076507),(1392,28790497360),(1394,563017030140919868),(1395,4612235510914415722556),(1396,103910358917161),(1397,20871651408),(1398,29319402897470766719483935),(1406,136354877923415),(1407,1139514621251829917),(1408,572024229395660862),(1409,4685909891720206098463),(1411,38388006895682650443800607),(1412,1544803399852982332),(1413,3514711),(1414,2810167),(1415,3578983638011253956633),(1416,1040432131183263807),(1418,1441187619047702573),(1420,4612172460519632535612),(1422,436899745752399932),(1425,23623114844),(1426,292766964349476889),(1427,53332488675398),(1428,136902083084312),(1430,1144040757645811799),(1431,1148555905367113890),(1432,4612235516959917588540),(1433,4612235516959917514800),(1434,391857152744300569),(1435,51177306242105847302383458256748224518),(1436,391858251249369126),(1437,138003474841748),(1438,876630),(1439,175933739245628),(1441,3514697),(1443,14020088513050339409969),(1444,67707446749699107198189704),(1445,77380661164105355031191705),(1446,23623114769),(1448,76473782579614785410146357),(1450,12101528030948404568089),(1451,21542150164),(1453,77378373722796522057474193),(1455,3547447),(1461,1477234008789426201),(1462,436899746759081992),(1463,180326417088580),(1464,13135622069834656440324),(1470,495449291499372592),(1471,9445881522749269713084),(1472,486442092244631600),(1473,53332488536072),(1475,767600205018370130256056475701),(1478,572025878662783005),(1481,111233277801860082050605073),(1482,360326454774497288),(1483,227057674494007),(1484,188023401275411),(1488,9335097462319832473764),(1489,8523265057398753345686),(1491,3481897),(1492,175926223011857),(1493,37780887379974506103865352),(1495,292768063860973588),(1496,1396151622304055327),(1497,9445881522749001547966),(1498,117661570228358),(1499,1711436586065633372),(1500,1108009767241474203),(1504,153935184863237),(1506,53332153073734),(1507,7674638256168252850185),(1508,74357719601440902302318798),(1510,1711436586065240109),(1511,11363757328497979400217),(1513,463924094107836498),(1514,1441187619047702545),(1516,572025879401390128),(1517,572024230133489705),(1518,64680704482127553788846088),(1519,138555176222816),(1524,454916893040779289),(1525,216195324652494856),(1526,1333091880732508185),(1527,292766964349345812),(1528,1441220604597764125),(1529,270246217769000985),(1531,1860047126156468294),(1533,77380661164111952100982929),(1534,76473708738658527365038268),(1535,180324604715016),(1536,8117535719683770228744),(1537,210015244730471),(1538,2150128559605231334346751075393563),(1539,4685936921013880627231),(1542,117657945956485),(1543,66497856833787026402869393),(1544,631419243840446821342454792354),(1546,1117010917370028164),(1549,869298643609600157),(1550,1062975421307985957),(1551,123160269340877),(1552,1107994922022486151),(1555,3984951637364395507720),(1556,1711436584051908637),(1560,4058770141607283261478),(1561,69824827482160),(1565,77378373722804218773110941),(1567,2398324453952106733576),(1568,67),(1569,1711436586065633340),(1570,77077323035185856701276317),(1571,563005485268828220),(1574,1032566822472116341536839098404),(1579,1148524020133937318),(1581,1135012671898640540),(1582,4686036004055449993264),(1583,8560320698771720708229),(1585,270246217768968212),(1589,1711437685778587740),(1590,1040432131183132807),(1591,8560320695475333529748),(1592,9335178530957926088861),(1593,436899746758729748),(1594,1108016912255041711),(1599,68009752068149049088393352),(1600,1603372184301789285),(1602,117659959222405),(1603,4685936901222000099359),(1604,14094924861596077383783),(1605,4686036004053637881904),(1606,53331682992153),(1608,1711436585125814331),(1610,66497856797758229383905413),(1611,1612345298226176038),(1613,391846156487073817),(1618,1612349146651205719),(1619,1139516821281816738),(1621,15385147566807594008612),(1622,9445881518900173586611),(1623,1544778657351016455),(1625,572025876515258399),(1626,1130533264211607716),(1627,135252212474006),(1628,180326417072136),(1633,202326179414064),(1635,869296994543485073),(1636,869298093987987519),(1637,1010273924621897149609019056194),(1638,216195324518277128),(1639,1139540462862303411),(1642,175926223011881),(1643,15101247574),(1646,1116998822943662096),(1647,29058342920),(1649,572025878663102526),(1654,1860034479557951543),(1656,193520556793885),(1657,9298194910891219886167),(1659,27716804695),(1660,23689764889),(1661,4612172442925433061431),(1662,311994441502579288907440308268),(1663,9445881522749135503548),(1664,136347965202495),(1665,9408979012556504359090),(1669,1148557008100139191),(1671,238048428417050),(1673,1711437685778587708),(1675,1711436584052031547),(1676,1711436584052023325),(1677,9408965508355497582782),(1679,1148557009039663292),(1686,563005485268828196),(1688,168797668150216573936684183442075429158916),(1690,116011228913830),(1692,1441220604597878829),(1693,120960709066900),(1694,1477224662940590105),(1695,195719848419405),(1697,15385147566807593812028),(1699,136905774383158),(1701,1333088032240345093),(1709,9445602263833748308143),(1710,572024227247931452),(1711,53332488298521),(1713,1589806406280986655),(1714,544759510679549845812714553484),(1716,4686022469615054446621),(1717,202315508604967),(1718,1139547059999326365),(1719,1139540462862303419),(1721,43985028718600),(1723,15385147562958698979373),(1724,74357719596934553157623974),(1726,139104865722574),(1728,125908712800453),(1732,136902083346496),(1735,1010196854899879905402200621122),(1736,202317522141229),(1737,1787965337627672585),(1739,911234490275600572310131965998),(1740,1657393389127729200),(1742,14352044306644888551455),(1743,193522435891229),(1747,9076798001593969721415),(1753,1711436585126035547),(1754,69823350890544),(1757,572024229798355036),(1758,210015244755054),(1759,66498484090639526938181777),(1760,6509895705),(1764,5608377720134768689176),(1765,77078356084376432981581986),(1766,18790686727),(1767,136343804436535),(1768,130307430326404),(1770,7707625167344263710334683779022877),(1771,11437445232199360462895),(1772,421967749342159459622661963987299036446724),(1774,631425893818038048723517841570),(1776,14020088513050138124341),(1777,119859250946199),(1778,563017030879158301),(1781,4686036004056188289104),(1782,77380661434355418943291554),(1783,43985162936337),(1784,463924093772234760),(1785,22952239191),(1786,53332488675410),(1787,572024229798355024),(1789,1657384043010334737),(1790,196819494387791),(1791,16912449632),(1792,1720444883556638751),(1794,563003285909987388),(1797,9335178527112722612397),(1799,124809335308436),(1800,27716673618),(1803,7464194160325460987491691713216556),(1805,3210026233039891406868),(1808,23623114829),(1810,140204712665245),(1811,202322018680940),(1814,846783026726225685025485504516),(1816,495452590436966470),(1817,77378373745327714468077713),(1818,2576128490155799620174094440783916),(1819,572024230133948496),(1822,16912687228),(1824,180324470562833),(1825,22951977047),(1826,69824827482120),(1827,10551956479016163336221),(1828,180324604780561),(1829,1603340847884836900),(1831,68725987041367),(1833,68725986926652),(1834,16643702808),(1835,9224480049372071608498),(1836,572025875844030490),(1837,153935184896025),(1839,18790686737),(1840,1031445275376517253),(1846,16710811672),(1847,1139548160517439645),(1848,704536),(1849,77379554359468629844836509),(1850,4685909894467978453023),(1851,77380661434359819607441570),(1853,1720444885033033783),(1854,23623114831),(1855,1396185707164639263),(1857,122608030015634),(1858,130307430326444),(1859,1441187618577842207),(1861,1035933475935019072),(1864,4058770140507771895876),(1865,38484584833032),(1867,1387141674270367764),(1868,262460819745340580137078677510),(1869,1860034479222349855),(1870,279253416822431770),(1871,252559716987521837668862312452),(1875,202317522018321),(1876,138554371571901),(1877,2695489),(1878,1657385141381111849),(1879,1914090322020401200),(1880,136905774579814),(1882,446468079719961639672241948649216935002116),(1883,572017632325795902),(1886,77682892826202086195781779),(1888,7932955736241568268438),(1889,1148524020133838998),(1890,1148557009039925468),(1893,7707939642804406692979977426542714),(1894,8744783632613741068420),(1895,4612181469917105127484),(1899,1441220604597878837),(1901,139654017433777),(1902,1040435979809603750),(1903,9408911461862038323398),(1906,105016045478050),(1909,8744747577974843482260),(1911,227054990114871),(1916,262472305979671133941301526556),(1917,15385147558008279416877),(1922,56631627538470),(1924,563017030140698653),(1925,77078245444448234050519202),(1929,262474118076930293647676858374),(1931,117661570228361),(1932,1126035161940902037),(1933,2213847999418284015624),(1934,2287643989510520619033),(1935,37782953658532082238308398),(1937,1612349146651090995),(1938,9408965514403885097150),(1942,1477237308465479748),(1944,7895909108658213396501),(1946,126045163959114853190877234),(1950,270245118056013844),(1952,15089914069593136472110),(1954,20771337592410081520240230993746149422),(1959,33551491928950896100589612),(1960,1878091761571389541),(1961,69827377815649),(1964,69825901371479),(1966,572017631654584375),(1968,227056064061522),(1969,6913007703),(1973,6004321182253595136336352428212229),(1974,14020912673430744506413),(1976,9076843046387410583591),(1979,6752310062980900307046),(1980,14905446623357811671084),(1981,1148524020133937302),(1982,9076667379610442629270),(1984,202317387915335),(1985,210015244230715),(1986,9408695262138332397718),(1987,1148522920622260288),(1989,43985162936328),(1990,14610298723676822274079),(1993,1477228511097069575),(1995,11806335077677747380245),(1998,1657384041869484073),(2000,76473782489586229948162196),(2005,14020088505352482988085),(2007,14905446628856040955950),(2010,1022615853111018776673693253695),(2017,633901773896604306773737439446),(2023,869299743725289634),(2026,14094969866804146307119),(2027,14905446628856040898589),(2032,76775866388575340004229286),(2039,8276169015705756936495347660341314),(2042,136349105725449),(2043,1117016417277452433),(2046,7121298999746992775313),(2052,4612140935872332218436),(2053,1855542427017584676),(2056,1824032070549258244),(2057,9482747976646218530880),(2061,35738288857105),(2064,14905446626656480772125),(2065,1148554259522642124),(2068,1612358492500041815),(2071,1112516666678870180),(2075,170435509936178),(2078,193520556802065),(2086,9076843046383383339107),(2087,175926223011885),(2090,5838675975),(2091,60480388079696),(2092,1860056470931382303),(2093,77380587498735597725696160),(2095,117661570228367),(2099,1148557007965921437),(2100,1477234008789426193),(2101,9445881522749001294014),(2103,136901412257846),(2105,1076464776828543126),(2108,2576140874392338483305826174320684),(2112,227057674805286),(2113,8560329707621518287023),(2118,1076416942367760454),(2120,60480052543575),(2122,53329065615380),(2123,1657454960369475625),(2124,14906410421716555120693),(2126,4685909887870908629023),(2134,1842030526073356337),(2136,1153060608063275196),(2138,226501073207304),(2141,1612476699126849623),(2142,3726481021160122425364),(2151,16710893598),(2152,9408979015305954599074),(2153,136349643186263),(2154,9076838540037728886919),(2156,14906410433264178700341),(2157,8117414157133615865989),(2158,67405252188283597323616392),(2159,1139536614974398628),(2163,53332488167444),(2166,227057674805335),(2167,391846156487041044),(2169,1040435979809603719),(2172,1396252228289224757),(2174,125358352932996),(2177,15238051037014467272791),(2178,170982581944382),(2179,1860122994069397559),(2181,860217768954503188),(2188,1612345298226176079),(2193,15089733919008555704326),(2199,1657385143260160045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a41fe81fb048d 0x10345e281c50392 0x3d6424d8147131e 0x24940cd81e50b7e) (w 0x28c2758979113a 0x41c01d861d0596 0x38f43ef853305e6 0x22744dc8924828f)) (q (w 0x247c4dc889682d3 0x22020b4c1690006 0x2c8c0c6c51309d6 0x3d640b488250f8e) (w 0x21744b941698fbe 0x25e40e4c0030337 0xec3ef816903cb 0x51e0a3810705e6))) (q (q (w 0x51c0b4c2c90d45 0x7ee27586d0828f 0x9140a38287020e 0x246a083c4e9028e) (w 0x1b9a0a3c8950b86 0x249444e88810a26 0x51c4be42878cb2 0x23742fb41478fbe)) (q (w 0x1d0c3f88b7d11b2 0x30a42e880ab0716 0x1c7c4ec89c90cfe 0x40f43e587c10f7e) (w 0x20e428984a10546 0x26544928881113a 0x28c27588b112f2 0x4a442183d3030a)))) (q (q (q (w 0x35c19587df0996 0x1a5427488fd1c7a 0x23ec134835d1376 0x3752051c1071052) (w 0x19fc5be906908e2 0x1f043e189d9156e 0x20e428984a1207a 0x210c27589791102)) (q (w 0x38f406b832b0252 0xa4413484e911fa 0xd445218cc71162 0x41c41488fb0146) (w 0x25e414389a28147 0x41c47e8e3d01ae 0x28e27580a309d2 0x2ae2748695028d))) (q (q (w 0x2ac4be86c512f1 0x2202055c4e90146 0xcac3ef86c5110e 0x28c47e8e3d01ae) (w 0x7ea055c0ab020e 0x23f405580a309d2 0x287c4c240a3820e 0x268c62b868903aa)) (q (w 0x38f43ef861b0cb2 0x28c164810711fa 0x38f40c6832b15ca 0x263c08380d711fa) (w 0x20a447d834b09d6 0x25e405182c9020e 0x1a1433240a389d6 0x13a405140ab8d8e))))) (q (q (q (q (w 0x1ee03d88b08147 0x25f2051c10f0145 0x1f02083c6cf0d8a 0x89c45841479082) (w 0x7ee08f8444831b 0x2b9a113c8af1345 0x44144f842bb8a26 0xc3e001896485cf)) (q (w 0x5ca1afc4eb12f1 0x138c44e4371822a 0x22847ac88948753 0xc38184e7112e) (w 0x227c1d48893113a 0x157c60e43a99112 0x10363318b7e87c3 0x111629d853d0035))) (q (q (w 0x404a230c4eb12ad 0x4a41ad446b8006 0x11c623d84fa86b7 0xc0a239c0030b21) (w 0x191c0c543038c5a 0x1226322879c8317 0x3772253c17f16b5 0xb243a744fb8cc6)) (q (w 0x105e25b841689ff 0x11e21acccb706b1 0x16ec67e447988f6 0x14860018764896f) (w 0x1a82291c33d0ddd 0xc14f452f8bea 0x14ce0078738853f 0x5a29cc0030f71)))) (q (q (q (w 0x191447440178be6 0x61e28481868a7b 0x12132c27104c9 0x174430540058352) (w 0x140e25885028aef 0x22c22c8c66f1d95 0xac445842af855e 0x6ee0dd88b08563)) (q (w 0x22c20dcc1b91161 0xad445842a98552 0x16b62d688b0856b 0x22c22d4c5a91161) (w 0x87445842ab8556 0x20e04188b0843b 0x22c2040c0811161 0x1e4458407f80fe))) (q (q (w 0x6fe0df88b080f3 0x22c20f5c1eb1161 0x7bc45841ed83da 0x7d60fa88b083df) (w 0x22c20f9c1f31161 0x70c45841bd837a 0x87e10f88b08387 0x22c210bc2171161)) (q (w 0x88c45841f183e2 0x88611088b08447 0x22c2114c2291161 0x8141004225844a) (w 0x73e10281ce8403 0x7320e5c2050395 0x81415c41cd840a 0x16d610285b48573)))))) (q (q (q (q (q (w 0x16c22d9c2050b65 0x81404345b1840a 0x2261028088810f 0x1602102c5090a91) (w 0x98c0e545bb8382 0x16822bec57d0b02 0x32b418445bf83e6 0x19342df45c38c92)) (q (w 0x100c5e08e9e8b7f 0x8c17040498092 0x262a170c0f30262 0x21622fac9950006) (w 0x183e001860b89d6 0x25e45fe849b212d 0x57405f461d875a 0x20943f1846c817f))) (q (q (w 0xfd408984c882bb 0x10cc6b683f58962 0x189e0f98c5688db 0x3f3c5da805b0fd9) (w 0x2afc171462d8b7e 0x268c2f488728c83 0x4de46a81370b16 0x2204195816507a9)) (q (w 0x1d5c0738bcf05c6 0x1a2c4d081370fca 0x18bc314885f12d6 0x1b1c52d41658abe) (w 0x3fd45ff42e3931e 0xad45a186659072 0xb8c09b81650fc6 0x18bc2af8e0f037a)))) (q (q (q (w 0x10cc23b85850c52 0x100c274885f086e 0xfcc270896b131e 0x19ce27384650a4a) (w 0x4dc41c8ff50f19 0x18a420182af056a 0x2eaa340c55f0c5e 0x27404c88811fea)) (q (w 0x39c4d0868102ca 0x217c3178e0f0d16 0xfcc270896b09d2 0x27627384650a4a) (w 0x59641c8ff51d25 0x15741e989bb0a85 0x8740de81650312 0x10dc219809d0b06))) (q (q (w 0x100c274885f11aa 0xfcc270896b131e 0x139c232845b0a4a 0x2bf44b5409d8ce6) (w 0x1b1c4d184e102cb 0x2e5204ec4e7013a 0x26441c8ff5093e 0x23620dec0e710be)) (q (w 0xb8c09b87e31616 0x18a42af8e0f037a 0x2740d18583196a 0x263c20184e908ca) (w 0x14941f984e112d6 0xa241e5409d89ce 0x132408080b509b2 0x1e42ee801d096a))))) (q (q (q (q (w 0x33c065846700fe 0x10cc0c482b5094a 0x263a09bc52507e6 0x100c332878519ee) (w 0x1e463f41bd931e 0xaa404f801d015e 0x1d4447d80d70206 0x18dc24184b9011a)) (q (w 0x119c04e81c10b06 0x139c46a83f30a4a 0x2747fb81bc813b 0x25ac274885f086e) (w 0x1e1204ec4e709c2 0x132204fc66519ee 0x1e400e84b50206 0xad409b80cf00fe))) (q (q (w 0x17743be81bd0312 0x13844b5809d08b2 0x13a442f852507e6 0x2ac52d409d89ce) (w 0x263c4e8892511aa 0x42d2055c18909ce 0x15f470780e719ee 0x217c03a84e112d6)) (q (w 0xcc0188c6e826f 0x2ac09b800b04fe 0x25ac4c784e90312 0x16cc04f84e709c2) (w 0x100c21984590efa 0x2744e8892500ce 0x25ac4c784e910be 0x139c29283f309c2)))) (q (q (q (w 0x1cdc0d1806e8063 0x19942d9878f0b0a 0x217c04e84031072 0x13844b5898f09d2) (w 0xce01884e707e6 0x1be27385b30b09 0x26403781cb0155 0xcc252809308ce)) (q (w 0x13844b5809d0062 0xc6273852507e6 0x8540ee802d0db1 0x2abc56c8b9917da) (w 0x2adc5aa80750806 0x1384422896a8067 0x190442f406f89ce 0x19947558ba88127))) (q (q (w 0x220404b80999072 0x70419e809301e2 0x24e201885f0346 0x27245fb8193168d) (w 0x4bc386870b13b2 0x39c2018b570772 0x20e404b88810686 0x160c70780e7150e)) (q (w 0x100c274885f0126 0x1bc49d896b131e 0xc429283f309c2 0x3e2a049c4e71342) (w 0x2762458ff71fea 0x119c0498ec514b5 0x217c4c78403013a 0xfcc270896b09d2))))))) (q (q (q (q (q (q (w 0x24e21b84e70a4a 0x100c04ec9c11019 0xdcc4728924813f 0x24ec1898379133e) (w 0x1e2401240ab9342 0x3d3c247877f0c1a 0xa5c0558a510e82 0x15a45f883b3053a)) (q (w 0x22041a18955132a 0x22e2055c9a11276 0x3bc21141378bda 0x1e543bc8d93026a) (w 0x1c3c3fc8b99026e 0x1dc43b989c9156e 0x26542b480ab0eda 0x1434440840312aa))) (q (q (w 0x22041a1809f0cfe 0x33ea04fc9a11276 0x1ebc26440ab9b9e 0x37840e08115037b) (w 0x272472141dd8cb6 0x77413fc80d043b 0x77627384e112d6 0x364c09a802b0845)) (q (w 0x2e6409b87950ef2 0x1c544e48ab70ff2 0x20644068813102a 0x123c012402b8806) (w 0x364c37487950f02 0xdc2012c06b00ca 0xb8e33f8fab0656 0x94212848f1df2)))) (q (q (q (w 0x26542a286650302 0xb8a1b8c15512aa 0x4dc41c8ef90302 0x25544ca854501be) (w 0x2e641b840df82aa 0x1fcc3fb89c9156e 0x27c0ee802b01be 0x217c4aa89950ad2)) (q (w 0x13844b5840309d2 0x178427389a11276 0x24c2e485dd0efa 0x139c037898f088e) (w 0xae018852507e6 0xa444d18c871139 0x1b8418482210c92 0xa94022403183e2))) (q (q (w 0x32401e88391346 0x2ed402880570026 0x159421b84330b7e 0xcf41e3403d8b52) (w 0x2a0c24640459342 0x2ed402d90831db6 0x7cc2df803d1792 0x268402289250c9a)) (q (w 0x17743be85e10386 0x11542dd85810b92 0x235421985a908ee 0xac21b84e10aca) (w 0x65a01ec3f309ce 0x1d41ad89a1067a 0x110c440405790be 0xbcc4d0811500df))))) (q (q (q (q (w 0x1eac0d1832b21be 0x1d41508057199a 0x217c270896b007a 0x139c015856509d2) (w 0xbe46638cc8807b 0x227202bc2bd0596 0xf5436389a31372 0xbac0d18ccd0522)) (q (w 0x236c4d088d500ae 0x4cc38589f513a6 0x81c26440578312 0x4cc38589c905d2) (w 0x304424b80888127 0x32c78b80af050a 0x24c2c1877d019e 0x15c1a888fb198e))) (q (q (w 0x159435788d50866 0xf449d818911b6 0x1fe45c98839094a 0x4cc388878b174e) (w 0x25ac0158019124a 0x1d429283f309c2 0x15e27384e910be 0x12e067804b0195)) (q (w 0x22625687b71c59 0x271426789ef07fe 0x1c343858a6b1392 0x25544ca84470266) (w 0x15c4b5885f00ea 0x15e27384e109d2 0x220425a81830639 0x231407380f10992)))) (q (q (q (w 0x17840d1862d124a 0x16ec2c085dd0efa 0x24ec02b85a908ee 0x138446a8433007a) (w 0x13a442f852507e6 0xac2b2843709ce 0xa9c2e8887e807b 0x1c043dd87470a2e)) (q (w 0xb4400e40578e86 0x27e0f991028127 0x254c000806d1ed5 0x6ec11040018e52) (w 0x7c40918306815f 0x37e19c8b14819f 0x65e08e811b0039 0x47608e81f11d85))) (q (q (w 0x16a42b281c30f4d 0x42c0df82f283bb 0x81e0f682208217 0xc1c18683d70451) (w 0xc1c0f58246850b 0xb8e4a383a5059e 0x3dea18ec1c107ed 0x204057433985a2)) (q (w 0xb44246801d055e 0x4740f986370c72 0x12dc30640af8c4e 0x11fc608435b8d86) (w 0x8e412086330c6e 0x2bc313811d03e6 0xce2057c3a10c8a 0x192421a411b8236)))))) (q (q (q (q (q (w 0xce60d180fc823b 0x13321b8c1030039 0xc4b988c10e06 0x14c47e186a686e7) (w 0x1af42d68a0110ee 0x21544608a770cc6 0x132c001897306be 0xc4b984cd06e6)) (q (w 0xa16142818c86e7 0xf1e1848ee50445 0x15ba1ebcb991b25 0x13fa0d7c5d9035e) (w 0xd761ae88fb03d6 0x382211c3a1019d 0x7b402782470372 0x14ec47089f2809f))) (q (q (w 0x83e6e584fb041e 0x342c11e84d705c5 0x11741aa80d8847b 0x165c48089f30d1e) (w 0x122412d40d98cc6 0x17ec157824684b7 0x1ad435b83d10cd6 0x10d60c480dc86ab)) (q (w 0x110e4c889d1124d 0x1261ed804909a5 0x104634c84110035 0x1ad4157855507a5) (w 0x22fc31982cf048e 0xe84322800f0c4e 0x13e027822288ab 0x2264d486230111)))) (q (q (q (w 0x116603d80810039 0x882232c1b907cd 0x4262233c1f100f2 0x48c3cc44778dca) (w 0xdac232447f83e2 0xdac472868c86d7 0x119600786630876 0x952244d0ad0861)) (q (w 0x2c400d4255849a 0x12e02580cd012e 0x346a058cdfd1e3d 0x19d470b448b8bd2) (w 0xbda24bc5090a1e 0x2264796842511fe 0xbde4e484030936 0x882266c6630b4d))) (q (q (w 0x6a182c3051dca 0x3c3348b2f0166 0x62c206801a8167 0x62e00786c11b96) (w 0x39ca206c2b51ff9 0x13660c183d30552 0x183227dc35f10a9 0x17ec02e448b8916)) (q (w 0x25a42f4867080bb 0x2ba292c7e915a2 0x14ee1d081f30e46 0xe443c883db1d3d) (w 0x14402d82848a87 0x15942d488010a7a 0x3aa2142c1f30c8a 0x41cc785455588ba))))) (q (q (q (q (w 0xc0a2aec239074e 0xc1c52c8d1b114a 0x1f2430643038aba 0x157633185c90bbe) (w 0x36fa2becf4f0bb5 0x1774762458582f6 0x44464a82f08b4f 0x133635f84cc8223)) (q (w 0x212a2d9c1fd0039 0x345a2dfc9150146 0x1fc00e45d9866a 0x369c568407f80f2) (w 0x554089873f0b2a 0x176e2658b3d0962 0x241a2eec7f9092d 0x1fc2ca85c91c4e))) (q (q (w 0x17fc46684df18e2 0x3c25886470902 0x322240c5e90cc6 0x180403f80970502) (w 0xa3424084170036 0x3560a480d4812f 0x2d220a4c17f1691 0x96a140c053009a)) (q (w 0x34ea12dc00f0d82 0x2dbc00e83e90202 0x165426f83fd0826 0x104c04941018962) (w 0x191c2ca84df1f0a 0x184110409383e6 0x12060898e60882f 0x36226fc1090b09)))) (q (q (q (w 0x1b0412d820f0ace 0x3c25886470a5a 0x8f6007823c81b3 0x96e2ca8a5d0039) (w 0x2ab206cc23d01b1 0x294211ec5f3052a 0x2422296c38f0ca2 0x11cc5fe83030bc6)) (q (w 0x8e4331830703e6 0xb8c1b7800f05c6 0x17c44574303801e 0x3adc3b1907886df) (w 0x3fd424e8c0088e7 0x3d04827449d9072 0x1ddc84c83851b3a 0x1e5c44e8e7d0f96))) (q (q (w 0x14644ca87b30f76 0x26540aa866f0e7e 0x1db423b451992aa 0xbe44eb89d301d6) (w 0x1940358381057e 0x22744aa89951ae6 0x201a23bc4e510be 0xff469d8e610d3e)) (q (w 0x191c2838ad10bb6 0x26b22c2c00f0852 0x1ddc3fe83b30aba 0x19bc2c2878f1686) (w 0x111c484866312aa 0xc0435d455d801e 0x340c1fe85e9100e 0x159c2b085511d22)))))))) (q (q (q (q (q (q (q (w 0x198c32384b1130a 0x1ff42454301931e 0x16142ae8b4306ee 0x114433189550cde) (w 0x1492245c4471212 0x1f4c55b87f90f8e 0x1dbc3b887730eea 0x2d0c3fe87e88a4b)) (q (w 0xcb414b8047096e 0xecc1db80df0f06 0x1576214849b2132 0x2c05a8907031d) (w 0x3e842f2803504ba 0x44c57f8c711a76 0x24c2fc83110bf6 0x14942ae83771a36))) (q (q (w 0x2614180858703e6 0xeb428384cb0916 0x191c25889950a8a 0x11dc49289090cc6) (w 0x1464223844d08a2 0x3c27289a30936 0x2d687c8924806b 0xecc4d685e305c5)) (q (w 0xc0a0c7c00f0cc6 0x11b42ca818f06ee 0x25a0c7c545075a 0xddc0bb409788fa) (w 0x6c44e80970d76 0x191c05a818f1212 0x1c7c5af87770cc6 0x15343e287f90f96)))) (q (q (q (w 0x139442f849d0936 0xa5c25b81ac812f 0xedc06f832d135a 0x1ddc4d186630766) (w 0x169205ac54d0f96 0x1aa4760863709aa 0x7cc32380930b2a 0x6c2fc853881bf)) (q (w 0x298406f846d1212 0xddc44e8381124a 0xeb404b8587016a 0x268c24d84b10a8a) (w 0x10b427884f7001e 0x22ba01ac507006a 0x25e680898f0bd6 0x11a05ac38304d5))) (q (q (w 0x10ac3e18783156e 0x227424d80db0a9a 0x132c1b7873f089a 0x161c4aa899502aa) (w 0xd4680866f012e 0x17c2438540812f 0x48c20980790202 0xfa469d827b0226)) (q (w 0x1e0c492804703e6 0x2adc32590d9146a 0x1f0c4c7877713ea 0x12746fb87cb0f7e) (w 0x10b4278865f0a9a 0x141c265849b012e 0x139442f89950a8a 0xd627180350d2a))))) (q (q (q (q (w 0xcec16f8ae10ea9 0x1c5472d404781e2 0x39f42448bee80bf 0x11c160805f0f96) (w 0x126c19d8955132a 0x22042658e7101e2 0xd444085110a16 0xc8c05d403589c6)) (q (w 0x1c3c3e38e7d0f2a 0xcf476b87710eea 0x4dc3bc8576808f 0xa742448f8d0802) (w 0x1ddc55b87f90772 0xdec3e587c30f8a 0x25544ca898f012f 0xa407590108177))) (q (q (w 0xb7416f83f5003a 0x3e1206fc2bd05a2 0x255448480df09ae 0x24c1fa880881bf) (w 0x2ec0f980df0776 0xa74244874108d2 0x1f2c3bb87570772 0xe141bd89250a9a)) (q (w 0x11c4d183770702 0xcf44aa899501b6 0x24e095849b0962 0x227205dc5a90afd) (w 0x142444086d70126 0x141c4d085130a1e 0xd601a8545075a 0xcf402380970a99)))) (q (q (q (w 0x16b432a40478936 0x23cc27180348127 0xa8424d909c806b 0xd601a812a812f) (w 0xcac3e287f90c39 0x126c2a28ab30a9a 0x128c252801a81b7 0x37e27089788037)) (q (w 0x89201ac4e3006a 0x7484181c318be 0x16a42b284c11fc2 0x4aa0c7c1f30c9e) (w 0x22d40ae41ad8252 0x1c4127426ba102 0xb0614686b6849f 0x4bc19a85dd0e21))) (q (q (w 0xfa455c42e398c6 0x141c84a80e71a76 0x14aa180c49b00ea 0xc044bc430396be) (w 0x356a180c4e310be 0x9d444e43118552 0xc8e253849c84eb 0x63e0c781f30841)) (q (w 0xcb613d8e610039 0x9ec00e89971a75 0x5bc2108e8284f7 0x263c04a81f30202) (w 0x10346448fcf0736 0x39fc492864f0b2a 0x2d7c53e89f5156e 0x1efc3e188ad02fe)))))) (q (q (q (q (q (w 0x126c2a6849d0f96 0x141c007889d06ce 0x5be01a89791276 0x263c133866d0201) (w 0x3f3c1cd83c3199e 0x48c067830d1912 0xd9c009800b03e2 0xfc2005c00f0c9e)) (q (w 0x17c3e54013805a 0x220402fc49b0a9a 0x25e442f830102de 0x7cc6bc40cf89c6) (w 0x154c4c785e91012 0x17241238df70c1a 0x42c418886570cce 0x193c07c868f0d26))) (q (q (w 0x3c2a687c50ff2 0x136c2e48a3c81f3 0xc241838637199e 0x42f406c41018c9e) (w 0x24044c280f1057a 0x83c2b388810c76 0x191c86890670cc6 0x12c406789a3143a)) (q (w 0x217c01a893b0a0e 0x33e007866f09c6 0x19842e7826d04d5 0x1da475b87bf0f8e) (w 0x17ac2a68df720ae 0x5be1398f1281b3 0x2f346de8315136d 0x1f043df89d913ea)))) (q (q (q (w 0x121444e420f8cb2 0x99c191892484cf 0x220401a893b0a0e 0x1b444d0800f0a26) (w 0x25e442f80cf0d2a 0x3fd40c8426b89c6 0x5fc18b41919072 0x3a0c0b5426d86c6)) (q (w 0x5fc86d808f06a6 0x4372006c113001a 0x2cec35d408f890e 0x642089c5e907d2) (w 0x1d1c7c082a7016e 0x9bc463870114a2 0x27643fc899f1b32 0x15343e087c50fa6))) (q (q (w 0x25544ca803520ae 0x172c284850f10be 0x2204240849b130a 0x25e406789a10a26) (w 0x96a05bc50709c6 0x5ae32384230742 0x1414053813f02e9 0x242440481490cd2)) (q (w 0x34ec21883f308d2 0x19407382b52246 0x4cc097883900c2 0x1f2c38a871f1cbe) (w 0x22044aa89950a9a 0x25e424d889d0962 0x183413785bc8323 0x1f2c7b6899f1b32))))) (q (q (q (q (w 0x1c5453589d90ff2 0x172c24d870d0e22 0x5d44cf814a84b7 0x1f04053871f13b2) (w 0x11a473e81490f96 0x448c00484310e2e 0x18403280eb056a 0x397c099812f1072)) (q (w 0x26142e581ff04b6 0x22044aa89950322 0x227415f89791342 0x2494284850f0a0e) (w 0x268c05b885f02d6 0x33c4d0851304d6 0x138c01a893b12f2 0xcd41c88a508013))) (q (q (w 0x10c48918c6313ae 0x448c1a38c62806b 0x2201ac431006a 0x138c4bc885f1b82) (w 0x236c03389248013 0x26270800880cf 0x1852053c00f0615 0x1d4151849f1186)) (q (w 0x2e9c3c587b4816f 0x17a409a8711019f 0x1d4151849f016e 0x30ec1578fce816f) (w 0x6b40044135801e 0x220407890e70013 0x4020a5c97910be 0x3fd409641018786)))) (q (q (q (w 0x3d3c45d8a508323 0x174c53e87f91bfa 0x1f1430c865b0cba 0x394c5738b190f7e) (w 0x25544ca849b1646 0x2c8c18187ca83ff 0x25e471289a30012 0x101c6b58e9884d7)) (q (w 0x574840838f1b22 0x126c4ca898f0bd6 0x40413d430193ea 0x63c21080f90016) (w 0x2adc3fc830103e6 0x1f143e38a7d13ea 0x22742a487bf0f86 0x268c13589250936))) (q (q (w 0x25e40048e250a62 0x385a005c14b06ce 0x9cc0bc40f995be 0x364c39e839105fa) (w 0x276477d81330bb2 0x3ac5af87150e3e 0x2c8c63987cb0f82 0x2274080c2bf0936)) (q (w 0x217c4aa89950012 0x9ae4bc800b1342 0x20b213dc6591b75 0xcac3e5840d0e2a) (w 0x268c1d081ff1646 0x9ee004898f04f6 0x19644c285cb13bd 0x31ca0c7c9a3031e))))))) (q (q (q (q (q (q (w 0x126c6238d2d05b6 0x63216dc009130a 0xb6c2d481c318be 0x63c0b586270c6e) (w 0x249413d81f30012 0x52c00589a104d6 0x3a5a005c97910be 0xd1c39e414b9542)) (q (w 0x439c4bc416b866a 0x3ebc827418f8012 0x426444e83851f1a 0x3ac6e686e50dbe) (w 0x1ddc38a818f01e6 0x25e449d8b230f96 0x2c004899512aa 0x246af400b90be))) (q (q (w 0x1384005885f12f2 0x2e00789ba8013 0x2cba0c7c00f048d 0x3c47d41c3801e) (w 0x9ae0078c1a848f 0xe9213dc00f1875 0x3c65342db801e 0xc0e007841e8603)) (q (w 0x2fea185c00f0875 0x3c5314311801e 0xc5e0078cc6862b 0x168a191c00f07c9) (w 0x3c7194353801e 0xdee0078dec86df 0x3f3a1c2c00f1821 0x3c427439b801e)))) (q (q (q (w 0xede00790d0874b 0x416a1f2c00f0d55 0x3c5d143f5801e 0x10860078702883f) (w 0x129a211c00f1695 0x3c18f442b801e 0x10ee0078e76863f 0x13fa236c00f1dc9)) (q (w 0x3c2464477801e 0x12060078c7088fb 0x1ab206ec00f01b9 0x3c1194485801e) (w 0x8ae007822a8467 0x7ea172c00f05c9 0x3c05741fb801e 0x122e007862c815f))) (q (q (w 0xd52246c00f09b1 0x3c1824355801e 0x13e007804e860b 0xd7221ac00f0869) (w 0x3c1e3435d801e 0x476007811c878f 0x22007c00f0a75 0xad41104009835a)) (q (w 0x12762fd818e835b 0x33e3e285e9019d 0x24a251c3490575 0x138c00444a58d8a) (w 0x1fe42eb80f88013 0xcd41a387d313b2 0x2c8c62387c10f8a 0x3e62e585610936))))) (q (q (q (q (w 0x172c63584191bd5 0x80c07044198bd6 0x1efc5a642038446 0x10ac04f84a79072) (w 0x144c4408267124a 0x263c03189a10da2 0x25ac4d185451eb2 0x11d471a42678012)) (q (w 0x79c4af874d0ba6 0x3c4286851513fe 0x79e1a482bf0cb2 0x122a260c009119d) (w 0x3f842ce82390bfa 0x15942d4864d03e6 0x244b58afd0917 0x16c14f44d59346))) (q (q (w 0xc1c31b82d1024a 0x36f41bb85e90612 0x2dc45858825136e 0x27c38587d11782) (w 0x217c004896b132a 0x26144d180671342 0x21744c781f30c9a 0x25e4260892509aa)) (q (w 0x24ec4b589a304ce 0x3d644bc405b8012 0x25ac0318067131e 0x240b241258012) (w 0x13566e0885e84cf 0x1d5c4ec899f0029 0x260c3c787870f0a 0x135e228844d0896)))) (q (q (q (w 0x189401083df02d5 0xe4c1c68b5f0eae 0x390c2e387ad0f4a 0x79c26b8ef909e6) (w 0x1d47228659057e 0x20e407880b68043 0x24ec0c181891102 0x1e2c7c940b792f2)) (q (w 0x1c440d480130dbe 0x6d40988f1b0586 0x1de41a480f100ea 0x4e28685150f2a) (w 0x2f344cf80010e79 0x27644e487fd0c22 0x1e1c3c28b430e6e 0x113422584270f1e))) (q (q (w 0x244b5899508a2 0x1b92000c9a30cb2 0x3ac3a0877f0272 0x2f045e6838f04ee) (w 0x27643c588250262 0x1e943d48b0b0e2a 0x13cc44e84cf0f5a 0x196400980011df2)) (q (w 0x161c01080751c8a 0x2654004896b0ad2 0x99c26a89a312aa 0x268c49d81251342) (w 0x2342009c85f00b6 0x212010d02914fe 0x21632c85090a1e 0x15bc7f781d52099)))))) (q (q (q (q (q (w 0x1f4c3fc882514da 0x1e943d48b0b0e6e 0x2f6c3a184cf0f5a 0x2140008ef909e6) (w 0xd1c010898f0c9a 0x20740d08925066a 0x16d40d5822f0b96 0x19647228013130a)) (q (w 0x16c03a81251342 0x268c42f899512aa 0x649d800912d6 0x57430d8b0b1355) (w 0x25aa009c4090df6 0x18c0b2402190ba 0x268c004896b1342 0x1e003889c80b7))) (q (q (w 0x268c000805b067a 0x3ab401987f68003 0x2f0471641258542 0x25544e488190e2a) (w 0x19ec4068475132a 0x217c4d186590002 0x4e602d800912d6 0x39042d483e9159d)) (q (w 0x2adc40c87371726 0x159440a87f91026 0x16a4245886c82bb 0x24920b2c9a312d6) (w 0x15ac1898697046e 0x1b9444087410a52 0xfa41f680e701e2 0x260c1fe8405100a)))) (q (q (q (w 0x6240b28d3d0d86 0x17a41ed815d1072 0x26544aa8fd50c1a 0x20643ab893b0cde) (w 0x2adc40689f51392 0x25e440a87f91026 0x19ec40b87c71646 0x244b589a30cb2)) (q (w 0x159424a85d1088e 0x34fc267415d930a 0x217c4c7813902ba 0x204c3ea880d1392) (w 0x268c02d86590cf6 0x4e6004896b0002 0xa541c981d71e39 0x123c1278e4482bb))) (q (q (w 0x19dc71a8393002e 0x249440687f305ce 0x26544aa848b02ca 0x24ec4d1865912d6) (w 0x1c5444840178012 0x29442188277104e 0x255400b80751c8a 0x263c4d1896b132a)) (q (w 0xd1c19a89850012 0x4e402d800110be 0x11d43fc823e802f 0x2edc406881513ea) (w 0x26544aa80170b96 0x268c32c800112d6 0x4e41a383350012 0x240b2401780b6))))) (q (q (q (q (w 0x3442d94165931e 0x193436f90db0b4a 0x10141f688390bd2 0x2e4c4fe892507fa) (w 0x540ab8d3d1306 0xcac4ca895502ca 0x203424a8429066a 0x2adc40c87570e6e)) (q (w 0x60c40a87f91026 0x1f1c59189790a52 0x19642e88677102e 0x2204004896b1346) (w 0x217c4c785650692 0x22da0abc05b0002 0x31747ea8e411006 0x1fe40ab898507d6))) (q (q (w 0x20544fa8ab70faa 0x125433b880d1026 0x44ca80170ba2 0x217c49d89a30cb2) (w 0x16c09c8347066a 0x2413f896a802f 0x1e9479a816a8273 0xafc1738e430726)) (q (w 0x13e20abc4ad0cb2 0x4c43d280e7033a 0x1d425685291c86 0x1efc5918979016e) (w 0x1934245821d0e16 0x15944408157124a 0x19ec4c2832b0692 0x217c4ca813918d6)))) (q (q (q (w 0x24ec02d86590002 0x25ac00b89a3131e 0x2401040178012 0x16c41889a3002e) (w 0x662000c9a30002 0xcac5f9892510ca 0x141c4f98a0b0b92 0x25e424d8e251102)) (q (w 0x25e42018b2700ce 0x28740318067131e 0x434a896b1342 0x5e42f80091276) (w 0xd5435b85fb04d5 0x8632286c70306 0x5cc38980951059 0x257c1b1876101ce))) (q (q (w 0x16e1bb800b13e2 0x1fe438982d50091 0x1d544e989c9154a 0x3a5c4af874d0ea6) (w 0x10144a487908093 0x4c62a284ee816f 0x2fcc49241398012 0x124657912282af)) (q (w 0xffc24787bb09a6 0x25540ab8ef90a2e 0x244b58925132a 0x55e42f81390093) (w 0x3be41ff848f1399 0x55c03a81b50262 0xafc00b899512aa 0x244b5885f124a))))))))) (q (q (q (q (q (q (q (q (w 0x19e45858df282af 0x3bbc4f8880d0ec2 0x25e4363841106ee 0x55c22384510a1e) (w 0x263c00b893b0002 0x55e004896b124a 0x15a0b2c2bf072d 0x2ad4306861704de)) (q (w 0x2c2c170821a80af 0x1d6c3b08a6b0e26 0x41546468f1282d7 0xbec4f881650722) (w 0xafc24d850f02d6 0x1c020ccc347066a 0x1ecc4f881650722 0x5ae15f851702d6))) (q (q (w 0xddc77787f300ad 0x113422584d70822 0x25e4363816b088e 0xcd41a386750332) (w 0x255449281570692 0x434a896b132a 0x5c42f80091276 0xf44c24057931e)) (q (w 0x104422a881d02af 0x4e40b5c9790d8e 0x24ec00083a1002e 0x4e405389788333) (w 0x6640cec3491102 0x191400b893b00ae 0x55a02bc001131e 0x12dc71341579886)))) (q (q (q (w 0xcac19a867507a2 0xddc138841102ae 0x27643fc89f1179a 0x1eb43d287a916be) (w 0x249415f8b39099e 0x263c34a800912d6 0x220405381830d8e 0x143432d84f312f2)) (q (w 0x24ec02b842d0a12 0x44c78645002e 0xf4117898480af 0x60c02d84110042) (w 0x25ac4ca8bf31102 0x38144bc405b8012 0x244b58057002e 0x22041bb87bc82af))) (q (q (w 0x66628d85290d32 0x1bb40a587a51be5 0x27243ea8b708297 0x19fc0d0c80d1026) (w 0x3cc01e89850b96 0x66402d90230296 0x44ca81570d8e 0x15c4c780171276)) (q (w 0x244b5885f124a 0x2494885802080b7 0x1c2c53580148043 0x26540108a170e1a) (w 0x86492800912d6 0x5945e080150a85 0x1d5c4e48eef154a 0x1f2c3df8b5f0e2a))))) (q (q (q (q (w 0xd200ac347066a 0x41544e284ad07fe 0x255441c8ff513d2 0x244b58925132a) (w 0xc448118447113a 0x60c00086c710be 0xddc74e889c8297 0x5cc09f845b0822)) (q (w 0x8462280e702da 0x1b1c29481830296 0x255400a8b2312f2 0x24ec0008695132a) (w 0x249415f8057131e 0xcac004896b10be 0x16c1a48881066a 0x38144b54015802e))) (q (q (w 0x41d0816b0012 0x44c78645033a 0x15c00b893b002a 0x2b4427a8048802b) (w 0x3ac366867f0cf2 0x1b1c1e8832b1d2e 0xad40bf8f6312f2 0x27fc33283771102)) (q (w 0x1d5c4ec878b13e2 0x1eb43d287a916be 0x24ec000895511b2 0x274415f8403002e) (w 0x2494004896b0816 0x25e200bc01510be 0x244b580219ec6 0x6c18b8bc68093)))) (q (q (q (w 0x1c2c0c8812d0312 0x100c44080f117ee 0x19ac1ee800912d6 0x1adc2f486490d6a) (w 0x29c49d83a10d8e 0x161c42f86b7051a 0x12436386490742 0x5c49d8001002a)) (q (w 0x17a40ea85c28037 0xac4c28ca5192e 0x408c46c87a90fc2 0x161c02486c70036) (w 0xe8400a800912d6 0x5649d8001002e 0x43ba00bc2b50451 0x415446e84312246))) (q (q (w 0xae2b280ba8037 0x1260048f6312d5 0x54492859b0089 0x11609c89790002) (w 0x1584004909112d5 0x17a481185a7130a 0x263c473837b0876 0x25ac03186bf0a4e)) (q (w 0x192409c89790012 0x326a02bc001008a 0x337c40c405b867a 0x3be43ca867f1b26) (w 0xffc04e867e80c7 0x2763dd84310a2e 0x1dbc2fb82970771 0x12541f58d431d9e)))))) (q (q (q (q (q (w 0x2cc2053c5cb0852 0x27432d8b33140e 0x1fbc4c285cb014e 0x1b9489186df050a) (w 0x43bc82a80f301d6 0x255444e805b0ff6 0x434a896b132a 0x11409c800910be)) (q (w 0x5402b89a1067a 0x188c7b04001931e 0xcf40978f3d0e16 0xee2022c00912d6) (w 0x1974598409d8dea 0xa7414b8f8d0e7a 0x29e7c58d93013a 0x18c46c865b1611))) (q (q (w 0x100c19e80a7092a 0x2654004896b00b6 0x16e02280eb12aa 0x1b7c3bb8f8d0765) (w 0x174c46c90550f5a 0x25ac19e899512aa 0x11407580f30012 0x29c247805a80c7)) (q (w 0xcf44ca895500c6 0x3ac004896b0806 0x217c000889d008a 0x15c4d08139002a) (w 0x564e488d88003 0x2a92022c4dd0709 0xb7c16e84af0416 0x27bc26789250be6)))) (q (q (q (w 0x1d5c4e4809f1106 0x153420287cb0f7e 0x268c7ac898f178a 0x126c004896b12aa) (w 0x35f45c3892480af 0xedc007864516be 0x3d8c2a6898f0f96 0x24ec00080570d82)) (q (w 0x126c004896b1342 0x337418083ca80af 0x20e418981f9030a 0x24945c9873d2206) (w 0x261401481a50dbe 0xb7425783770e42 0x2a4c2f9889b05be 0x2adc3fc89ef099e))) (q (q (w 0x1d5c4e489f51106 0x1f0c3e28b5f0e6e 0x153420287cb0f7e 0x268c7ac898f178a) (w 0x2684000899512aa 0xa624d800912d6 0x41ac44d83a51309 0x1d5c4e48d7d13de)) (q (w 0x1f2c3df83b70c8a 0x1b047b1854d131e 0x268449d80570052 0xa624d800912d6) (w 0xc5202bc8110279 0x16e1e482a9078a 0x7744c281a11a25 0x5a031c995003e))))) (q (q (q (q (w 0x261441c81d50b52 0x2d7c2e58b4d05fe 0x143c4138375041e 0x227458389b9072a) (w 0x263c1cf899512aa 0x25ac15f849b1eb2 0xaa413540178012 0x26e450c8b4c8177)) (q (w 0x400b80831072 0x204409a8232802f 0x227400b817d124a 0x263c0318b8d1102) (w 0x434a8f590da2 0x1514004896b0cde 0x18e157818e802f 0xc8c35d85ff0501))) (q (q (w 0x12a079c62b096a 0x12d4191801108f6 0x303c005404b8966 0x3d8c4c74135877e) (w 0x52e004896b0273 0x3b7c0fa8ebd08c1 0x26142d485650b42 0x133c30d84ab1886)) (q (w 0x2f144ec89c907fa 0x126c5a687c10f7e 0x16a40e941578c8a 0xd8c0f782210452) (w 0x59615a840d04d6 0x55c1e980bb079d 0x42409e81651072 0x3814289888102fa)))) (q (q (q (w 0x2ee000800912d6 0x108c04a81571071 0x2c13582af02e6 0x4f464280bb0746) (w 0x22040be81090a0e 0x25ac0078e050a26 0x15fa007c0010012 0x16a42b2853d042e)) (q (w 0x186c6218591130a 0x1efc4ec89c9099e 0x20c41c8b4d0f82 0x4240be800f00f6) (w 0x381428385131102 0x244b580010296 0xa449d80171346 0x2f344fd86c2801f))) (q (q (w 0x30cc1048706802f 0x38d42f883ff1c8a 0x38141cf850f002e 0x1ee24d86590b8e) (w 0xa8c5a680cf0ed1 0xe1205dc49b00e6 0x395c136816d0636 0x19a4280805520be)) (q (w 0x12c047853f1692 0x3460f86450aca 0x255403d89248097 0x244b589a3132a) (w 0x1efc4fa852c80ab 0x20e45458b4d0be6 0x9ec215889d0522 0x2204287817d00aa))))))) (q (q (q (q (q (q (w 0x2e34702839f002e 0x25544d186d10cb2 0x25ac3378001132a 0x15624d85450012) (w 0x25ac20186f711b1 0x1b7c3968d4a80f7 0xe2c0688aa512be 0xa3c528801d03aa)) (q (w 0x9ac059826921aa 0xfa41e5826d016e 0x2cec00b8cdd1bc6 0x1e5435d86570cd6) (w 0x10cc21e84690bf2 0x126c1cf899512aa 0x5f4084850f0a0e 0x470285131102))) (q (q (w 0x2ec41c82f5190a 0x191440e89850aca 0x5e004896b113a 0x19a428280e30c75) (w 0x3ca008c8090022 0x9ac2648b3b055a 0x5c00884df07e6 0x2ec41c82f5190a)) (q (w 0x191440e89850aca 0x4f4024898f00aa 0x2204000817d0212 0x151470285070a26) (w 0xdba008c00912d6 0xe8c1ce813504d6 0x159405d88390022 0x263c322881d130a)))) (q (q (q (w 0x40be81090092 0x381428385131102 0x4602a800912d6 0xa8c55c81130ed1) (w 0x2044082883900e6 0x126c00889250742 0x4f4024898f0c8a 0x2204000817d0212)) (q (w 0x151470285070a26 0x4602a800912d6 0x5b42c184bd1771 0xc5c13581cb0bce) (w 0x20e402582ad0566 0x20744c285650176 0x42433782f5190a 0x307c322800102fa))) (q (q (w 0xfc200bc5450012 0x1e543fc87791b32 0x2d340cf8ab90f8a 0x3441c80730546) (w 0x5c4928811003e 0x4f4024898f0022 0xe7c02a899512aa 0x42428785070936)) (q (w 0x3814289888102fa 0x36000800912d6 0x1b7c3c781a9139d 0x13241f480b71972) (w 0x1f400e80d1096a 0x159405d883900ee 0x44aa881d130a 0x46030800912d6))))) (q (q (q (q (w 0xbc0d9813b083d 0x46c1d086e1003a 0x263c3228011124a 0x1840cf807b0f2a) (w 0x2204084817d001a 0x3814283850f0a26 0x255424d8055073e 0xa449d8001132a)) (q (w 0x36004896b001e 0x2f4a007c09f149d 0x4624d8547144e 0x1efa00bc6750109) (w 0x142c2a6874508ea 0x7e24d90210a22 0x1444285839308e5 0x126c1998345003e))) (q (q (w 0xa2421e81488053 0x4f4190818f1bc6 0x20c15a840d012a 0x2a54253402f82fa) (w 0x5b444e8395005e 0x22040be810902e6 0x26544aa85070052 0x34195893b0002)) (q (w 0x268c004896b0a8a 0x2c8c88387be8053 0x268c004896b0052 0x3d64007898e8053) (w 0x25ac4d180498936 0xa60048029124a 0x1efc00f85f31105 0x25540be854d1102)))) (q (q (q (w 0x3449d8001132a 0x12e24d800912d6 0x15342f988830f7d 0x54200fc49b003e) (w 0x26c04a8087199e 0x5cc20f813d1dd6 0x18e41a582b880ab 0xe41cd84c90796)) (q (w 0x15440887db0136 0x7c440810902e6 0x26544aa85070096 0x34195893b0002) (w 0x263c26089250052 0x25ac4d089a31eb2 0x30140b1401f8012 0x3d45b683ed004e))) (q (q (w 0xd3c44e895300da 0x3e0c11e82550e7a 0x27244fa84750ff2 0x7c59187bf0f8a) (w 0x126c006899512aa 0x268c004896b0052 0x391400b8b00803f 0x20e41e7807306ee)) (q (w 0x1b44440842b02fa 0x19641a48335068e 0x26544aa801f0cde 0x34195893b0002) (w 0x244b589a30a8a 0x5e26089250052 0x2e0482b8295096d 0x5bc0bc401f93a2)))))) (q (q (q (q (q (w 0x1c7c835837705fe 0x263c3e5864516be 0x2f147b1854b080a 0x1a6c4928995113a) (w 0x126c00f849b1342 0x347c2e48a0b0a0e 0xd14199846912d6 0x249415f8e251102)) (q (w 0x1a5450e8cff0d36 0x2684004800d0656 0x5d200fc0171276 0x1f2c528871f0152) (w 0xbc41c8b4d11ba 0x4240b68173027e 0x255428385090a1e 0x22740be8545132a))) (q (q (w 0x15947b882fe804f 0x3c7c4c283910b52 0xffc3228677176e 0x134c4c7861b07fa) (w 0x272446c8e43099e 0x1f043df8b5f13b2 0xafc0138b230f96 0xcac49d8955124a)) (q (w 0x22041a38335002e 0x4006801f0692 0x9e004896b113a 0x401380af0271) (w 0x244b580171276 0x84c0eb8004804f 0x1603982a3042a 0x294435d82690385)))) (q (q (q (w 0xa632284690bf2 0x19a40a7849d0d75 0x26544aa80291012 0x3c7c1ad40298c8a) (w 0x390c26981d707fe 0x1f144e48aa50ff2 0x12017cb230f7e 0x2d7c39b89c907b6)) (q (w 0x165a687cb0f7e 0x1fcc52881d71549 0x140429f861708d2 0x2541e580290522) (w 0x137c0b68173026a 0x142428786750212 0x15144ca89550a0e 0xcac0be831112d6))) (q (q (w 0x263c0028839005e 0x44ca895513a2 0xcd400b86951276 0x7c1a48881068e) (w 0x126c004896b001a 0x9e405e4005804e 0x37c43b487cb096e 0x1a540398b4d033e)) (q (w 0xca2014c49b12d6 0x12ec2618e57039a 0x3ec10087db00fa 0xb3c1ac80591022) (w 0x1dac159866b023a 0xa44014883919ba 0x249432483a1081e 0xcac0048027000a))))) (q (q (q (q (w 0x5f41a38335002e 0x3400f83491102 0x2272002c0011276 0x126c007400d87c6) (w 0x1244b5400f931e 0x268c04b889c802f 0x24944d18005002e 0x15c200bc0090982)) (q (w 0x3a9c5ea85e906ee 0x6ec23e401f875a 0x34d411086371022 0x7cc2fd8309060e) (w 0x17143b4898f0522 0x192433186bb0bd2 0x8c478440278936 0xeb401389a10dae))) (q (q (w 0x20c3df8a7d1392 0x1f143fc801f1072 0x126c2a687cb0eee 0x22741b289250c92) (w 0x5c004896b0676 0x9e0008545000a 0xfc0f983f90b5d 0x6ec048822101c2)) (q (w 0xa61588083021a 0x255c4178d7d199d 0x18dc168826304be 0xa44088f770442) (w 0x20c01382db0562 0xcec34a801f1072 0x1fe43e587770c92 0x1be44d081f30f8a)))) (q (q (q (w 0x544c78285130a 0x249424d854d0f7e 0x5c000889d06ca 0x9e2a28009000a) (w 0x8842f482910ed1 0xe1422c81bb0b4a 0xb3c168881109ba 0x192418483070c6e)) (q (w 0x400a898f03e6 0x126c2a687bf002e 0x1444e8365124a 0x882014c0270012) (w 0x121c04180c904c2 0x35f423882911072 0xb6c2428a2b17aa 0x2684013802906ee))) (q (q (w 0x7cc14289850df2 0x1efc3bb8015131e 0x5c24d854d0f96 0x22741b289250676) (w 0x2acc0008009000a 0x2492013c0050676 0x244b58029801a 0x2d446fd402f800a)) (q (w 0x198c0028545003e 0x41402b401f802e 0x11201cc17b0106 0xc1c11c82410c6e) (w 0x172424284810612 0xe441c8dfb003e 0x1fe400a898f03e6 0x1f2c3df87c50eee)))))))) (q (q (q (q (q (w 0x14c433181090a9a 0x9c4408545000a 0xbc00086490936 0xe200fc009002e) (w 0x311c41c85070212 0x263c14289851296 0x1efc3e287f9002a 0x7c4d0833d0a9a)) (q (w 0x1400b8001005e 0x9c44085450012 0x14c406d40178936 0x1400b80271102) (w 0x7c1e089a0803f 0x40938005002e 0x16157800a8003 0x24ea00bc14509f1))) (q (q (w 0x264200fc9a100ce 0x9e001896d11a6 0x3842bf82af0bcd 0xe672d860e805f) (w 0xfe43d8f591109 0x1164b78b8d10e9 0x264a024c19b12f9 0xd242898b8d0022)) (q (w 0xc0048045007e 0x1144b6404b8002 0xc0258cf2808b 0x12e00480450002) (w 0x1b6a02ac4eb0001 0x240628f5900be 0x24062803f0002 0xc59680010006)))) (q (q (q (w 0x1240008009018a 0x40018009018a 0x2e0c30c841a8093 0x126c15d8b2300af) (w 0xd2428984ed0806 0x9c431899312ba 0x124022803f0096 0x11600080030012)) (q (w 0x1144be81c912c1 0x24fa022c0010012 0x15402240499d16 0x3d8c4d78038808b) (w 0x2400080c50936 0xc7b1887a8073 0x400480c50097 0x100c07b40398072))) (q (q (w 0x15643b800312e6 0x24062803909f6 0x51c05640398002 0x3cc44b680598936) (w 0x264202fc00911be 0x42036c85909da 0x4643083490a26 0xc036840301ee)) (q (w 0xe402f800109d6 0x2b402b84a280db 0x15e28984030936 0x1b448f8927029a) (w 0x40018c4100be 0x3d3c45d405f8072 0x29f43fc8dfd1e3e 0x186432d865d0ba6))))) (q (q (q (w 0x2c6472987bf0f8a 0xd24289854f0946 0x25044b2896d0936 0x1b600080030012) (w 0x21644c880f100b1 0x15843ae40598006 0x129417a8959130e 0xf6402b40738c7a)) (q (w 0xbd431e84a500e6 0x1d45ca40738936 0x1ee8468f2480ef 0x1ca03ec8690c66) (w 0x126c20180f100ee 0x24f4495805680e7 0x4417a80731402 0x17c000804500b2))) (w 0x4275803900da 0x23 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031669),(1,2040039),(2,1148524020670799912),(3,1116962534965387324),(4,1761333),(5,140200686117036),(6,1116946039740833847),(7,74960152896451220807016488),(8,1008892084947951645),(9,572013784303591503),(10,227065795887207),(11,126035128795224717851353117),(12,127008962437172),(13,2150175605558739445819580550127641),(14,9798992004),(15,136354542354496),(16,136354475073623),(18,54500498010214749358358799479715545097),(19,9372081033454109556833),(20,1116992769656283201),(21,1062976521021718568),(23,5111741693517791383381535349604392),(24,41209921980296943505960699213428260904),(25,1042376646607885932362908114969),(26,170158797557023387813807927260372323737606),(27,572025879065829436),(29,17047003262),(30,15369773261),(31,9371981903127164674076),(33,292764214429294599),(35,170158797820741758614381840301003506966553),(36,1144040762074914880),(37,1121482075632492572),(39,70124560519167615516966952),(42,75263897114970012271419417),(45,9335043399329806295080),(46,77078097843478997297913991),(49,869296994543583272),(51,139104865755329),(52,11007057972),(55,9150287690825646546969),(60,79723788034088),(61,5172633494213572218207677279035462),(62,347129391470676703023389715604446707900486),(63,80274080735272),(64,84121834528808),(68,465557455375871997211187723817059923337241),(69,15385147562957692182545),(70,1031430429486719028),(73,1153058410315161640),(76,9150233617393548492825),(78,486432744583692336),(80,108313439240333),(81,12953264180),(82,262473514794756239832709087236),(83,170159130188545837647971337134293813239826),(85,9150148069891349381175),(86,1585335794821365789),(88,7261412156064148412021915855044654),(90,572010484359241783),(92,572013784303386662),(95,673463562138358127847624810504),(96,53332421566493),(97,1715962174986035298),(98,139104932773974),(105,292764214429392915),(106,130869577650027682615951379),(107,106115556941876),(108,314468810313190573575722418216),(110,9445881489757880590388),(111,16644759648),(114,9076662876008936013876),(118,8356615219942491063378779987714054),(124,37782732347153240730124341),(126,1878069770868719652),(127,103365100068916),(128,2535563673064632927443820602449945),(129,10000425012),(131,1157562006384918624),(133,846760851511083048),(135,10268876852),(136,66497856856305024539598900),(138,10537312308),(139,10000310324),(140,69288544843963013433794946123700699165),(146,2231320102276132119129640126455833),(147,16644251744),(149,1761304),(152,136353804386401),(155,202317388111951),(156,136354877677655),(160,130869245464508722273484819),(166,136901411913752),(169,7464679434332497746417056540327952),(172,982999348172468244482850267161),(174,571987392400269337),(179,136904230830166),(180,103366375186484),(195,68726725288027),(197,77078356088887729727217852),(198,1044926384022028328),(199,12483674284),(200,1261144244769464340),(201,188024743452742),(202,1445725305884565583),(203,100615582834820),(205,1035951068121137239),(214,7121190900159715803176),(215,13134644785966536368173),(216,125732196242429276030476313),(219,10773348927599102173188),(220,95118829191208),(222,990899681168097332),(223,90718635196456),(224,125905154768936),(226,125905692565556),(227,8264573726324261576757),(231,1026915284114505769),(232,17046904958),(238,127008962027560),(239,563009333559517264),(241,463901001544572935),(242,123153825923159),(244,1139536065151549495),(245,100617059360808),(246,96218475716648),(248,100616522227752),(249,127005875298344),(250,127004801294376),(251,9445872513348574822452),(253,9408807852128613900340),(255,9150148067144718057532),(256,1035923583015108649),(257,70126183859674299409661992),(258,193522435891291),(259,6494042134049633394728),(262,16644841496),(264,563003281681621000),(268,75263528333258758529654836),(271,128104178720808),(272,792724804889280552),(273,1044931881714614312),(274,8560081975006121230376),(275,1144050652176719934),(277,7932969247040047595572),(282,125357547167876),(285,105565935550637),(289,15237582609869212811268),(290,16979828788),(291,106115557081140),(292,463924641380319279),(293,5608247095404676964376),(296,76170739314895133405356118),(297,202315508588581),(299,126034501461787381667758092),(301,84931650991383219259588661),(306,53330676408359),(314,1116962533086462007),(315,210015244754991),(323,9150404801462549848161),(325,1788082988123365394),(329,1441221704109383721),(335,8781690635959162945719),(340,106114751782952),(341,97318524297256),(343,106114751766568),(344,97318390079528),(346,106114751537192),(347,1616826354777866278),(352,9445881510103006822543),(356,12282388532),(357,12550823988),(358,12013690932),(361,4685936918815528378399),(363,138001326964788),(364,103366039478324),(365,140200551833772),(368,11364455386441161318405),(369,170158299238538975106021662323232498458644),(370,633902378359595161836838142124),(372,103914923008052),(373,103366039732276),(374,103366039601204),(375,97867541938228),(376,846774597487591476),(377,103365100077108),(379,4605621167195176935663007320883018396972105753),(385,139100905914420),(386,57733181580107307199561768),(389,9445881522745175892020),(391,136903559790678),(396,106113879220276),(398,1031424929914322984),(399,1031430430359216180),(402,140754200363191),(403,1044961020249145396),(406,8449599695885033422982),(411,1148544910854865071),(412,1878091762712223804),(421,1040437629077045423),(422,4685765755088364838920),(424,106115557187636),(425,97868213100596),(427,842263300809064500),(429,61147043699233844846019327730840354857),(430,9076667382909312073768),(431,15033639008),(432,9408979013654874849332),(436,68725987041340),(437,1139511322648936488),(438,139100905775156),(440,81922609938484),(441,626472923775638986301167378472),(442,572025879401054268),(445,9445881522748464226476),(460,4685936913316963663932),(468,100613635866654),(469,56630687506440),(471,517249969381982002508687944186045084901422),(472,3984857043629741932592),(477,9445881510652762874046),(483,609136623999638260204197675048),(491,119998505633616957727252489),(493,22951944211),(496,1062975412785160229),(498,9445872497402972569652),(499,103366375276596),(506,9445872497404247769248),(507,100616321007668),(509,125358017388676),(517,56630687752199),(518,7121298999745717608488),(520,9445881510652964077758),(522,97868145918004),(523,792724804888494089),(524,572025879065829468),(526,76169411045731338307141684),(528,1148557009911996468),(533,1153027619761135761),(535,47830702170131),(536,15053020595190753755202),(538,9445881507352281227316),(540,32946955232168386186657838),(543,126451018555440),(544,1589839394717007908),(545,9298194941127789568041),(546,140202699579596),(548,9297717512835560906807),(551,7220787912409933663549492291813412),(553,1139547611433074881),(555,9298167940976811319452),(562,9445881522744772165672),(563,6752301054681798467624),(565,1157562001888428096),(566,12819341489),(567,56630687637529),(571,9076667379610039926836),(572,77380661402826375006118054),(575,968374534258720808),(577,124807187562548),(580,262470492037476332793661702193),(582,9445746381771072839720),(585,193522435891277),(587,61147023362351554587746831534156890156),(594,9408961009154386305064),(603,38085258954455229361668140),(604,124805576818740),(614,1148557008301170740),(616,47153715338174430785839128),(637,15033171992),(638,81922609283096),(641,76774574895770362650345524),(654,9408884439714182652111),(655,9445872512250003554356),(656,139653479407679),(657,801724854700613693),(662,63473212974266446369621727953581080607),(663,4686022490508392587311),(665,8560320698770512724020),(667,136904499298328),(680,3984951637365066612804),(682,138554371514557),(684,119996218070693340279676946),(689,1139516820879081524),(691,15436906723),(697,990910128676118580),(700,1134989028707237940),(701,68916889231285581740482612),(702,500916249230891888801879323561353275621420),(708,3800466164084902141972),(709,1612349146651181143),(710,1612345298024587311),(711,1035897740129394743),(713,572010485164728382),(715,1148557007965921332),(716,68723839295543),(719,1071984270166769830),(723,9408979014206778736845),(724,128108608659496),(725,1121500773101920308),(726,136904835899432),(728,128108541542441),(731,4612235513111626752041),(732,9445872513898734166068),(733,8560320698773867495464),(734,871547570499917299768749309996),(735,819690320177823768),(736,436899745752383536),(742,100616321081396),(746,292766964819312671),(747,1603350193599430733),(755,138554371571884),(762,876646),(769,140754468184116),(772,4685972947611339382833),(773,136904633532440),(775,16710942744),(777,520010610647918452829877584535937855471662),(799,135802303840308),(809,9372053975568166846516),(818,1477317026883616793),(836,77078171616918100075774004),(843,210015244214327),(865,1657393387718156329),(878,14499438108649850052614),(880,104465886683271),(881,124824616366435576399953939),(882,1823994134176776196),(884,1842008532686258180),(885,9445872497402972512308),(888,463918595073040422),(889,127558717841460),(895,8560320682279046381620),(898,193528878342224),(900,19949194611137382822494212),(903,3449113),(905,3514649),(906,3547417),(908,136905774579798),(911,3547423),(920,12617670708),(921,1148524020133584948),(922,436875554885640197),(923,3547433),(925,14499618272979467206722),(926,1783483730447679532),(928,1819512527466643500),(929,1842030525603495980),(930,14942340130748496445506),(933,123615026459538941398024208),(936,125906027847732),(939,3547445),(940,3984960646214058655780),(945,572010484359356478),(948,60479649742896),(955,3547457),(957,529876724710416528707884081190),(965,3481929),(968,22951944199),(969,1032566819040810254300793307167),(970,14610298737421724516418),(973,137999716352052),(975,1139528916379344948),(976,93694038664112275101630468),(981,292766964349345800),(984,100616321048628),(995,3514721),(998,9408947487359112798260),(1001,3416421),(1003,74959894790674969426403409),(1004,1396148323769294879),(1006,1144037459110977623),(1008,3481959),(1011,18790686725),(1020,3481969),(1029,563005483121025065),(1031,563006585048571949),(1037,436899747228794935),(1045,172881056634404904272801227475779668123673),(1051,106115154288692),(1057,548888),(1059,2150175606465101724096830399414301),(1064,1396151622304153631),(1070,8523669591),(1074,131398888071248),(1075,140204444549313),(1093,175934544551977),(1094,940942633329894458006448947260),(1095,138555176222744),(1105,16912449560),(1107,68725987008589),(1108,495449289687285808),(1109,9408969986661927780404),(1113,13135072653769861390372),(1114,262464748901864310168371920935),(1123,14021128846212858257453),(1124,1657384041869353007),(1125,14906410433264178700348),(1131,14942159953224739758086),(1134,6510272591),(1135,14362550358),(1138,1031427681042202664),(1139,1153061709319733421),(1150,139101174472756),(1158,2150098845719558013830939430526982),(1160,572013783363805225),(1161,7139715221655244070559828821950492),(1195,136349240836228),(1231,1711436585125765173),(1235,1441187618913443871),(1236,188023401275474),(1243,210015244755006),(1244,1720444885032951839),(1247,32644797613781719076642852),(1248,27716673606),(1250,47833453633544),(1252,3383639),(1253,2810185),(1256,56630687752233),(1257,3383607),(1260,3416445),(1264,563017030409396301),(1266,391858252255797268),(1271,22951944243),(1274,3383679),(1281,1148557009912430812),(1286,4612122911576070422557),(1288,1157562001888608320),(1289,1148557009912299708),(1292,3137889),(1293,25703489616),(1297,15906668685),(1305,136347965382711),(1306,1720444884831707191),(1308,136351656697943),(1309,292768064330924070),(1315,3023207),(1318,563005485335814192),(1320,262470492037476332793191841836),(1332,9076843046387410083975),(1339,140204713124072),(1341,9408979015306290380975),(1342,3383655),(1344,210015244476478),(1348,140204712927420),(1349,572025879535419440),(1354,227057674674238),(1355,194076621135959),(1363,226503757905980),(1367,3449175),(1368,4686022481711024578591),(1370,4563607569),(1371,3449161),(1378,1126035161940942995),(1391,1711436585126076507),(1396,103910358917161),(1397,20871651408),(1398,29319402897470766719483935),(1406,136354877923415),(1409,4685909891720206098463),(1413,3514711),(1414,2810167),(1415,3578983638011253956633),(1416,1040432131183263807),(1422,436899745752399932),(1425,23623114844),(1426,292766964349476889),(1428,136902083084312),(1434,391857152744300569),(1435,51177306242105847302383458256748224518),(1437,138003474841748),(1439,175933739245628),(1446,23623114769),(1450,12101528030948404568089),(1455,3547447),(1461,1477234008789426201),(1463,180326417088580),(1464,13135622069834656440324),(1472,486442092244631600),(1473,53332488536072),(1482,360326454774497288),(1483,227057674494007),(1488,9335097462319832473764),(1495,292768063860973588),(1496,1396151622304055327),(1497,9445881522749001547966),(1504,153935184863237),(1510,1711436586065240109),(1514,1441187619047702545),(1516,572025879401390128),(1517,572024230133489705),(1518,64680704482127553788846088),(1519,138555176222816),(1524,454916893040779289),(1525,216195324652494856),(1527,292766964349345812),(1537,210015244730471),(1539,4685936921013880627231),(1542,117657945956485),(1546,1117010917370028164),(1551,123160269340877),(1552,1107994922022486151),(1555,3984951637364395507720),(1556,1711436584051908637),(1560,4058770141607283261478),(1567,2398324453952106733576),(1568,67),(1569,1711436586065633340),(1570,77077323035185856701276317),(1571,563005485268828220),(1574,1032566822472116341536839098404),(1579,1148524020133937318),(1581,1135012671898640540),(1589,1711437685778587740),(1590,1040432131183132807),(1593,436899746758729748),(1594,1108016912255041711),(1600,1603372184301789285),(1605,4686036004053637881904),(1606,53331682992153),(1608,1711436585125814331),(1611,1612345298226176038),(1621,15385147566807594008612),(1625,572025876515258399),(1628,180326417072136),(1633,202326179414064),(1637,1010273924621897149609019056194),(1638,216195324518277128),(1642,175926223011881),(1643,15101247574),(1649,572025878663102526),(1654,1860034479557951543),(1656,193520556793885),(1660,23689764889),(1661,4612172442925433061431),(1664,136347965202495),(1671,238048428417050),(1673,1711437685778587708),(1676,1711436584052023325),(1686,563005485268828196),(1688,168797668150216573936684183442075429158916),(1692,1441220604597878829),(1694,1477224662940590105),(1695,195719848419405),(1697,15385147566807593812028),(1699,136905774383158),(1710,572024227247931452),(1711,53332488298521),(1713,1589806406280986655),(1714,544759510679549845812714553484),(1716,4686022469615054446621),(1717,202315508604967),(1719,1139540462862303419),(1721,43985028718600),(1723,15385147562958698979373),(1728,125908712800453),(1732,136902083346496),(1735,1010196854899879905402200621122),(1737,1787965337627672585),(1739,911234490275600572310131965998),(1740,1657393389127729200),(1743,193522435891229),(1753,1711436585126035547),(1754,69823350890544),(1760,6509895705),(1764,5608377720134768689176),(1766,18790686727),(1767,136343804436535),(1768,130307430326404),(1771,11437445232199360462895),(1772,421967749342159459622661963987299036446724),(1776,14020088513050138124341),(1778,563017030879158301),(1783,43985162936337),(1784,463924093772234760),(1786,53332488675410),(1787,572024229798355024),(1790,196819494387791),(1791,16912449632),(1792,1720444883556638751),(1797,9335178527112722612397),(1800,27716673618),(1805,3210026233039891406868),(1808,23623114829),(1810,140204712665245),(1816,495452590436966470),(1819,572024230133948496),(1824,180324470562833),(1825,22951977047),(1827,10551956479016163336221),(1828,180324604780561),(1829,1603340847884836900),(1831,68725987041367),(1833,68725986926652),(1834,16643702808),(1835,9224480049372071608498),(1836,572025875844030490),(1839,18790686737),(1846,16710811672),(1847,1139548160517439645),(1848,704536),(1850,4685909894467978453023),(1853,1720444885033033783),(1854,23623114831),(1858,130307430326444),(1859,1441187618577842207),(1861,1035933475935019072),(1869,1860034479222349855),(1871,252559716987521837668862312452),(1876,138554371571901),(1879,1914090322020401200),(1880,136905774579814),(1882,446468079719961639672241948649216935002116),(1894,8744783632613741068420),(1902,1040435979809603750),(1916,262472305979671133941301526556),(1922,56631627538470),(1924,563017030140698653),(1929,262474118076930293647676858374),(1932,1126035161940902037),(1934,2287643989510520619033),(1937,1612349146651090995),(1938,9408965514403885097150),(1954,20771337592410081520240230993746149422),(1959,33551491928950896100589612),(1960,1878091761571389541),(1961,69827377815649),(1964,69825901371479),(1966,572017631654584375),(1969,6913007703),(1979,6752310062980900307046),(1980,14905446623357811671084),(1982,9076667379610442629270),(1987,1148522920622260288),(1989,43985162936328),(1995,11806335077677747380245),(1998,1657384041869484073),(2010,1022615853111018776673693253695),(2027,14905446628856040898589),(2042,136349105725449),(2052,4612140935872332218436),(2053,1855542427017584676),(2061,35738288857105),(2065,1148554259522642124),(2071,1112516666678870180),(2075,170435509936178),(2090,5838675975),(2091,60480388079696),(2092,1860056470931382303),(2103,136901412257846),(2136,1153060608063275196),(2141,1612476699126849623),(2151,16710893598),(2153,136349643186263),(2156,14906410433264178700341),(2166,227057674805335),(2167,391846156487041044),(2169,1040435979809603719),(2174,125358352932996),(2177,15238051037014467272791),(2188,1612345298226176079),(2193,15089733919008555704326),(2199,1657385143260160045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4004804b10e9 0x158403e40118022 0xe61d084030c7a 0x2427d805512c1) (w 0x218a008c0110002 0x139c000404589d6 0x237c42940118022 0x156062896c8097)) (q (w 0x16c2a68a970799 0x3894365899307ea 0x24d424d83670a62 0x15400189731322) (w 0x1f7442e805480af 0x2f7a02cc05700aa 0x24c202dce251ec6 0x15c02c805b1ec6))) (q (q (w 0x2400080550022 0x25cc6e0860e80af 0x16600080570006 0x2402dc46f00a9) (w 0x17e02c800100ae 0x223c7ac8e250089 0x4402c805f09f6 0x166004800100aa)) (q (w 0xdec4e48a7d2175 0x274469e89150f0a 0x14c44738b290806 0x24f4024849b1422) (w 0x1644988e8b126a 0x402a80110006 0x1b9202bc0570012 0x272486c83db1782)))) (q (q (q (w 0x1f2c3df87770e2a 0x16624d90550a9a 0xecc1bb88651765 0x17242a687cb0eee) (w 0x1af45098a030656 0x126c02c8eb11326 0x182c001898b129a 0xc4b989910a62)) (q (w 0x892036c85d00bf 0x3d8c02f40738556 0x402a801100bf 0x15a03bc0570012) (w 0x44004805500be 0x246c19581c680bf 0x1dc4be83731426 0x4402b853100da))) (q (q (w 0x1b6004800100aa 0x4036805f17bd 0x264c5748a1280bf 0xc4c5894d00b2) (w 0x100c58740598a62 0x154008805900db 0x15c02f80010012 0xc036899080b3)) (q (w 0x164000800900aa 0x330a02cc05700be 0x27042e4837b0fe6 0x25f435e8a0311ce) (w 0x100c4e8891b10ba 0x154150800312e6 0x45ef85310012 0x15c02f801100b2))))) (q (q (q (q (w 0x1b6307800080b3 0x2eca03bc0450001 0xddc4e48a7d2176 0x172430b83b10fe6) (w 0x1af45098a030656 0x3d6424d80770c7a 0x154008853100da 0x13ec02f82a10002)) (q (w 0x223c02b800900b2 0x152202bc00100b2 0x139c02b40599226 0x19646fb40578002) (w 0x397c153876880bf 0xd412d87490bda 0x143c28482e30dba 0x203c124810103c6))) (q (q (w 0x12944b188930ac2 0xafc7a9896f0e32 0x24bc02b89671282 0x126c000800312ca) (w 0x17c02b40358012 0x24000800312ca 0x195c1d7405f8936 0x17b42f789d91e4a)) (q (w 0x2d3482b87c10bd2 0x172c07c850f0a12 0xe8421589631066 0x17c4b786c5094a) (w 0x126c01a89190c86 0x25944b389410022 0x2449780570006 0xd600489610002)))) (q (q (q (w 0x27d45e682770a59 0x393c3e087bf13b2 0x225c32c88a70a9a 0x25344c589730936) (w 0x15c01a80010006 0x12da02fc03510ba 0x267c30b826f118e 0x1f143e989d90ff2)) (q (w 0x153482b88dd0f82 0x12944bf85cb0936 0x25cc49a8eb11326 0x17c7b1806d8006) (w 0x1de0008057006a 0x3d3c25780eb01a9 0xb842eb81af1bb2 0x1c543ab87d30fb2))) (q (q (w 0x1eb43d282bf16be 0x134c718891b03c2 0x158420180391e0a 0x18f42528971112a) (w 0x25144ba893112fa 0xd402f806d00ee 0x224a01ac00100ae 0x25947298369008e)) (q (w 0x4001894112ce 0x2401a8057067a 0x25344c5801a8073 0x394c01c80010006) (w 0x15c01a833d06d2 0x4da00dc0391ec6 0x9201cd119148e 0x1e2c3f084312232)))))) (q (q (q (q (q (w 0x27143d480eb2246 0x15c19e84d321de 0x25cc2018975128a 0x258482a80010006) (w 0x9600d80350012 0x2f343038f23166d 0x1f841dc8de11886 0x1ea43bb875713b2)) (q (w 0x12b44d487ad0f4a 0x11e82a833d0cb6 0x225487780eb014d 0x11c01284950ba2) (w 0x100c4ba8945067a 0xd4000800312e6 0x6c004896100ae 0x2cd2012cdc10037))) (q (q (w 0x41c2158835093e 0x25cc4e8891b0806 0x272404440358006 0x1e142f685d10eae) (w 0x34f40928f9d0f1e 0xa8401987f70806 0xf842c540479016 0x1e2c3f0821516aa)) (q (w 0x18143d687a90e6e 0x12b46f089a90b92 0x17e15080750cb6 0x186c3f18b0b1351) (w 0x17c77c867b111a 0x204c023848f092a 0xa84405803312e2 0x217401a8931067a)))) (q (q (q (w 0x25d44a281550806 0x944b0800312e6 0x402b80110012 0x3d8c42c40118036) (w 0x13ec025801b8006 0x4400084eb0012 0x1292000c00109ce 0x139c4b940098c7a)) (q (w 0x967da8cec8023 0xb6035802d1971 0xd620380650849 0x18a023c1eb0611) (w 0xb447be40578552 0x113a02fc64f0242 0x143c6c740638c3e 0x1ae3a18a511b66))) (q (q (w 0x39ba036c11f0ca5 0xe6203bc00106da 0x400c898f1a02 0x28cc49281690656) (w 0x211a03ec00109d6 0x2745c0833f065e 0x268c34480288107 0x446f807d021e)) (q (w 0x13a41af407d89d6 0x13ac49d407d80fa 0x405184e500fa 0x3fc3418e5680fb) (w 0x7b420b4085859a 0x2160008084810f 0x16a40fa8a690319 0xc743a883708113))))) (q (q (q (q (w 0x23e00082c908fe 0x2682048cfd71195 0x2d4492409589c6 0x138c24d893b011e) (w 0x20e40308072812f 0x63c55a81ed1ae6 0xcb470583e90aea 0x4543cf835700ee)) (q (w 0x70407f84e30a62 0x3e5c59140738002 0x1c4c3e3876d025e 0xe04428876113a6) (w 0xbc415e889d0137 0x22040e0808f124a 0x24ec24d866300e6 0x15f204ec00109c6))) (q (q (w 0x144428587110ff2 0x4bc162829d052e 0xe0404d8baf18e6 0x39c44e809f8936) (w 0x15a40398881013a 0x24ec04789251882 0x25c4d186630936 0x138c04a812b131e)) (q (w 0x37f401a8d3080e7 0x14442858a7d156e 0x1884077876d0ee2 0x26c04f89a7163a) (w 0x220444e849b0702 0x263c039832b06da 0x24944ca8c410ad2 0x138c49d812b011e)))) (q (q (q (w 0x255a01ac001012a 0x2e84042818f00ba 0x16a401581dd0f9a 0x268c32380350aca) (w 0x70404a84b1012e 0x227201ac00109c6 0x263c0c589a305a6 0x138c24d808f124a)) (q (w 0x255c044800111fa 0x120c31f82f3022e 0x25401a88fd01fe 0x37c00084e30382) (w 0x37c0958dc109c6 0x126c13a403589c6 0x6451c405d92f2 0x401a896b15fa))) (q (q (w 0xd403e813080e7 0x102c01280ec810b 0x249453d898f0806 0x1194440902304d2) (w 0x1afc26685a70606 0x2144bc85271512 0x25544ca80731346 0xd44b5807d10be)) (q (w 0x96000893b1342 0x1ce03a849b1be1 0x226000801915f9 0x7645d7890d0f55) (w 0x5741228f1d1102 0x265404489250706 0x268401a896b12aa 0xa8403e885f00ea))))))) (q (q (q (q (q (q (w 0x226000893b004a 0x29ec3b88033131d 0xcac181902319aa 0x2244d18a890b4e) (w 0x2144bc85270542 0x25542b4893b004a 0xd44b5807d10be 0x13ba012c0011342)) (q (w 0x1f44d0802500ce 0x7c42bc4025806a 0xb24472831d078e 0x42d681c10c86) (w 0x754030818c8067 0x2163788f8b00cf 0xc4c8849b0806 0x42d681c117be))) (q (q (w 0xd402a8033124e 0xce012807d10c2 0x1f4430803500b5 0xcc01280031322) (w 0x16e7ac88588067 0x13ec03e80550006 0x22601a802509ce 0x3724210824b1095)) (q (w 0x1f427d808910c6 0x94273803500aa 0xf1a044c0010066 0xc7410c83030506) (w 0x70432182c911ca 0x90a04ac0010b5a 0x1f2c3df87150fce 0x217448f849b0a9a)))) (q (q (q (w 0x1f404a819b012f 0xd402a80890006 0x26e019802509ce 0xc04d8dc10335) (w 0x139c01a80550112 0x126c042409b804a 0x100c4e881c10b5a 0x25449440858002)) (q (w 0x21423785ad14ee 0xcc044809b00fa 0x1f6012803500aa 0x108448d89d10125) (w 0x1f44be863d0d7a 0x154019809b09ce 0xd60008025006a 0x1af424d8c8d0125))) (q (q (w 0xd44c98eb112e6 0xcc27380890136 0x1602012c0250006 0x19bc2d4802b0aaa) (w 0xce00081c1004a 0x237c1af800d1275 0x405184e509d2 0x185c14a835a801b)) (q (w 0x43638434806b 0x145468c803480fb 0x75c7bc40358ba2 0x1d0a042c2fd05f2) (w 0x1d14042838b0722 0x5a042cc410862 0x21200bc4ad0a1a 0x1b0c4e083ff006a))))) (q (q (q (q (w 0xa6c2e98d96806b 0x1cec04287eb045a 0x5c01a8495091e 0x217a01ac9d91882) (w 0x418c400d801a 0x2260c982f6810b 0x81473e81e11e89 0x124c6208bb1134e)) (q (w 0x274c3ba87cb113a 0x25638587130e2a 0x1fe43e384971645 0x17543af87610682) (w 0x26e24d8c4110a2 0x19438482c7113a 0x3104099812f0fce 0x944bc800d0b32))) (q (q (w 0x166404a8001131e 0x944bc8995131e 0x179c11d83ba812b 0x16ec22e8d81088a) (w 0x15942d4802b0a3a 0x40e080250cde 0x144c1a181fe813b 0x2744c78095013f)) (q (w 0xeb436b805d1346 0x25e401282f50cde 0x88415e9036812b 0x3fd407382b505de) (w 0x1c54099812f00c2 0x220405687cb16be 0x126c04a893b010a 0x704006802512f2)))) (q (q (q (w 0x2564b584e10002 0x2a9a034c00100d1 0x2c341eb409d99da 0x1f9c097873d0f42) (w 0x27438583410266 0x100c2cc8c4119da 0x26540128dcf014f 0x100c37881e10816)) (q (w 0x2a64c78095001a 0x12b453e80b10cf1 0x2794385861b0c3e 0x100c2cc8c41025e) (w 0x57c12b40ad8686 0x6dc14e8c290ba6 0x3bc46b87250e82 0xd0c0d889d9015a))) (q (q (w 0x100c37881e10152 0x31042b4898f0816 0x2540128599132a 0x3aba054c001001a) (w 0x1c4424f82a50bd2 0x14409988390b3e 0x7d4112806100fe 0x179c07f825d0a66)) (q (w 0xcc2dd85c908ba 0x2a42b285a90056 0x340e080250cde 0x1840d640518002) (w 0x1c2c3c281330cca 0x100c37881d5002a 0xba00ac4cb131e 0x14cc22e863f14d2)))))) (q (q (q (q (q (w 0x16a401580330b76 0x1a4012866f0aca 0x24ec00a80010382 0x340e0809500a2) (w 0x1c142b940158002 0x35cc38a83e90f96 0x126c015c0010266 0x1d444084e112f2)) (q (w 0xa1a017c00d002a 0x844012403385ea 0xbc006801500ea 0xbe4b580df12d6) (w 0x146006812921a6 0x2561508c3f1139 0x28cc01740a980ea 0xa8c0ea8f1c815b))) (q (q (w 0x20e4254847906ee 0x1b1c03e8c450822 0x2b44d186452046 0x14a401e80a91276) (w 0x27444c7805112f2 0xf600a800d005e 0x274c4ca80351139 0x1c3438587110ff2)) (q (w 0x944e880750266 0xbc01e8881002a 0x222006c0ad001a 0x1f0c4ec89c9156e) (w 0x3046cf87c10f7e 0x43c03640158806 0x1b82017c0010c9e 0x7c4111818d08da)))) (q (q (q (w 0x1d44091801c807b 0x21c4046822b00be 0x14600082c910ea 0x91c37082a90441) (w 0x7c447281c1063e 0x1c012405f8002 0x24ec4d181690656 0x249408786890146)) (q (w 0x1e000885f001a 0x264018846d08cd 0x255c201805f1276 0x1a43a8896b0656) (w 0xb240e0808f11ca 0x344928019131e 0x292018c001000e 0x35cc28785090802))) (q (q (w 0x126c39a8d5f1f16 0x942b482a10b12 0xc403a8955132a 0x13844bc8019131e) (w 0x1c006892512d6 0x1d4460a405f8002 0x17c49d808d1efa 0x2494164896b0c9e)) (q (w 0x263a02fc001001a 0xc403a80190756 0x34492805f000e 0x3673680078002) (w 0x15fa00cc4e3000d 0x1bfc25c83f31d52 0xc600080250cde 0x316c50682910405))))) (q (q (q (q (w 0xc408a887500bf 0x7042d683270936 0xeb400180250cde 0x6400384e712c2) (w 0x1d45ee406d8002 0x24644b2806d03b6 0x3400380030032 0x91c154804e80db)) (q (w 0x74193804f86a2 0x16b4034892f0de6 0x400381c109c6 0x76c2f5877a8113) (w 0xb2c172408d8cb2 0x35c0e282ed05ae 0x1c36281150632 0x33e46cf408f8002))) (q (q (w 0x1c6404788750133 0x139c4b0808d12de 0x6448c8965125e 0x94006806d0112) (w 0x20fa00cc0070006 0xc424d811500be 0xc012866f09f6 0x16b40e0832709d6)) (q (w 0x400383ad09ce 0x80c3ba8b3e80bf 0x4540978c5b0e26 0x94337803101ce) (w 0xc9c02f832b0006 0x1c2d683ad0382 0x274442c405f8002 0x1c001801909d6)))) (q (q (q (w 0x274402f406d80be 0x3a6c44b40898032 0x22403a81330e16 0x1b402f80070006) (w 0x534003406d8032 0x11bc00c408980da 0xc036891f00be 0x11202fc089000e)) (q (w 0x13ac42680091eb2 0x183c4e880070c1e 0x2602f80070032 0x126c37880671729) (w 0x39c00c80090806 0x7042d683270062 0x11aa033c001000e 0x40bc0498067012e))) (q (q (w 0x16b41938031098e 0x17c00380030382 0xc600080190012 0xc2033c9d10031) (w 0x24c2004c0091b82 0x1bcc273801d009e 0x7042d68069064e 0x240338001000e)) (q (w 0xc004801100be 0x1f146cf4009800e 0x23c5b5886f0f16 0x3d64494863d094a) (w 0x247c00c80250806 0x2448a85bf0006 0x41bc000800700be 0x72004c0070012)))))))) (q (q (q (q (q (q (q (w 0x7044728069007a 0x16b400082c90ea2 0x68c6664011800e 0x162407383f70033) (w 0xc27189650542 0x34008800700ea 0x142018c0010012 0x138c49788370132)) (q (w 0x44012800d0062 0x6c00080070012 0x1732006c00709d6 0x3200cc0010032) (w 0x3600480111b82 0x258427d846f12e5 0x1c00184e709c6 0x1e00680090022))) (q (q (w 0x260018f631269 0xbaa006cd6f031d 0x417740118002 0x9600082ec8037) (w 0xbca018c00105e1 0x408a403d8002 0x1460008102809f 0xb3202fc001022d)) (q (w 0x416440678002 0x22600082ca80db 0x23f2046c00105d1 0x41b6408f8002) (w 0x25e00083e68127 0x91a04cc00107ed 0x420a40a58002 0x2b6000841c8153)))) (q (q (q (w 0xc2a057c0010605 0x424140b18002 0x2d6000851e8167 0x158a05bc0011155) (w 0x42b940bb8002 0x316000857a817b 0x1c22067c0010b2d 0x41a940d18002)) (q (w 0x36e00085aa81ab 0x16e2070c00105b1 0x42e640e38002 0x3c6000860281d7) (w 0x3722079c0010ca5 0x41f240f58002 0x3e600086ea81ef 0x91207dc0010841))) (q (q (w 0x439840ff8002 0x40e00087328203 0x13f2072c00101c9 0x423b41058002) (w 0x426000879a820f 0x1ec2086c0010f3d 0x428141138002 0x45e0008360822b)) (q (w 0x43a08dc001106d 0x406b410f8002 0x37600080dc81af 0x1f3208cc0010231) (w 0x4051411d8002 0x47e00083a88147 0xb5a091c00103ed 0x40df41258002))))) (q (q (q (q (w 0x4c600081fa8257 0x5a209ac0010371 0x408541378002 0x4ee000836a8217) (w 0x11fa09ec0010379 0x41ae41478002 0x600081108293 0x92088c269031d)) (q (w 0xc3c4b5414b81ae 0x123400283d4829b 0x1636380d70306 0x3420a7cc5b0401) (w 0x4bc0b080d300ca 0x269c73a81330fce 0x22745cb876d0e16 0x395449d8c41124a))) (q (q (w 0x38400e415192f2 0x17c00e41558202 0x4ac00d415780a2 0x144072415d80be) (w 0x51c0ae8c15003a 0x193c017885f1b82 0x25ac34a815100da 0x14409080e4805f)) (q (w 0x1b40a3815d003a 0xbc4bc40518c9e 0x153450c8696805f 0xabc09a822081cb) (w 0x546095803c8243 0x4160808105003a 0x193c0a3814902a9 0x17c0a8414780da)))) (q (q (q (w 0x13c0a5405f803a 0x17e080805e8297 0x2f40b8812b0469 0x4fc283804f010a) (w 0x35c1ca8e5919c6 0x26844bc889d000e 0xce4d089790066 0x370401981471249)) (q (w 0x28c42f896b12f2 0x184c0594033805e 0x16943e989f50abe 0x1efc325841303ea) (w 0x17a42f9898f0f82 0xb4c2a6876301ca 0x24941ca849b044e 0x255434a814700be))) (q (q (w 0x25e444e808f130a 0xbc019896b000e 0x28c4bc885f1b82 0xce271802f805e) (w 0x9415e8dd70b79 0xcc41a08b5f0f8e 0x357441388250656 0x19644b389411cf6)) (q (w 0x13c1c1814d00aa 0xc340f881568167 0x2cc24d80d88203 0x24bc0a6896312ce) (w 0x1062059c00709c6 0x5344b188750a26 0xbc05984e300aa 0x2ce0178167000e)))))) (q (q (q (q (q (w 0x21d43e98c810109 0x106430685130fea 0x25842f585cb0936 0xcc02a814d12c6) (w 0xbe003802f0166 0xbc46f8dc110a5 0x2612017c03312c2 0x2bc02f4033800e)) (q (w 0x1e52059c1eb03e2 0x16671080590ab2 0xa6419f882b0b81 0xe1c1be873c827f) (w 0x5363308d68828f 0x1c3c3e38a8100b1 0x1dc43ba819513ea 0x53439e82930eda))) (q (q (w 0x4fc0a3813f085e 0x1664ca895502b2 0x122209fc0a310bd 0x10e430b856d07d6) (w 0x1fe451a8a810c32 0x1efc3e287d313ea 0x153407285f30f82 0x265424d82270ec6)) (q (w 0xe0c62086950066 0x18247ae41479276 0x5361c1802f1b6a 0x141c07b82690121) (w 0x1efc67885490e8a 0x43b400984990eda 0x2204007813b01b2 0x26840788955132a)))) (q (q (q (w 0x24ec01986950daa 0x3e0178147124a 0x22743b687930edd 0x3d644c78521076a) (w 0x4dc089832b0346 0xcc34a884310be 0x16444040138542 0x3c00989a101e2)) (q (w 0x249434a86d51276 0x263a007c02f028e 0xcac01b83751622 0x35402781eb004a) (w 0x2494784806d1102 0x51c01985cb1276 0x2a2a009c00f0cb2 0x322c52885f10922))) (q (q (w 0xa844f081870b6e 0x2f6c4aa89951276 0x196400980330b96 0x534745400f801e) (w 0x4e0078003005e 0x1c0018f5912fd 0xc275805a80b3 0xc745802e80b7)) (q (w 0x126c581811e8123 0x2447ac8003123e 0x246017800f0026 0x110206cc0db02ad) (w 0x940d1854d0656 0x247c03680eb0936 0x3c2401f804f1eb2 0xc34a80590092))))) (q (q (q (q (w 0x3c04880130cb2 0x2bc006400f805e 0x28c869802e801b 0x1a540134013801e) (w 0xb403140278996 0x2adc5b884cf0726 0x1f0c3e989c9152a 0x153407287c10f7e)) (q (w 0x21ec060849b11ba 0x26444bf898b01fe 0x16c0018c411eb2 0x4ec083402d800e) (w 0x351c4c8891f0166 0x4c001802d1eb2 0x1f5a016c00f005e 0x141c2a680f90786))) (q (q (w 0x14c88185930f7e 0x31b40fe8377009a 0x12605d806d21e6 0x9640248f59131d) (w 0x3840aa81cf0472 0x1b44d0808f0176 0x3c017805d124a 0x114a024c007005a)) (q (w 0x23c36580b50b62 0xb40248003004e 0x9e003800f005e 0x1284665824d0e95) (w 0x43b471b8bd9101a 0x21f443d80370a5e 0xb62e58c410cb2 0x26e2024d0ed2015)))) (q (q (q (w 0x12444b849b1436 0x379401680850346 0xc32c80590b96 0x24442c7402d875a) (w 0x247a016c003005a 0xfc001811b1eb2 0x1a5402c85cb1bca 0x4c01680030cb2)) (q (w 0x3e007802f004e 0x1c2c0f0890d025d 0x33b4378809d0816 0x79401740138806) (w 0x404079400f801e 0x139c007402780da 0xbe270800e805b 0x335a01fc12312d5))) (q (q (w 0x3a017c00f005e 0x28cc017404989d2 0x13c4404059924a 0x16e1958343004a) (w 0x17641f80a310e1 0x18e42d80a3126d 0x40188261039d 0x35c0b980c50c72)) (q (w 0x1c0c18529009e 0x24609f893a8003 0x36c184814f02a9 0x276321806d0006) (w 0x22d202cc02d00b1 0x50c1398439225e 0x1fe40bb8179028a 0x209c41184090e3e))))))) (q (q (q (q (q (q (w 0x17ac7008c070172 0x25544ca82f5131e 0xe2407f8881130a 0x37fc02c889d003e) (w 0x1c017800f0a8a 0x1a2c0468ecc816b 0x88431786352162 0x574610804d053e)) (q (w 0x193463a8695004e 0x149c09d80f704fa 0x2cc0368edd001e 0x2ac205cc00700b2) (w 0x68c34588b30cae 0x454264801b1ba2 0x12434a80b902ae 0x1b40ae800f0a4e))) (q (q (w 0xbc82c87d100b2 0x127c05f40b9800e 0x3fd40c882a517aa 0xe2407f88811072) (w 0x416438586fd0eda 0x2274024885f003e 0xbc00785451bfe 0x9f4511800c8177)) (q (w 0x155c2ad80cd018e 0x3c293804d00a6 0x2cc0368edd0276 0x1a5402c864d004e) (w 0x156c065400d800e 0xa2487e83fb08be 0x454057846d0992 0x2ec006805f02ae)))) (q (q (q (w 0x227405a8edd0172 0x1b434a815d0166 0x12400f898500b2 0x3c2a28dff0a4e) (w 0xd3408f400d800e 0x217c00682a100ea 0x164007801f0092 0x207c7a88096801b)) (q (w 0x16401b8c030656 0x261400685cb0cb2 0x52402f4037800e 0xffc69f8ef88093) (w 0x134c2678e431c8e 0x27645578d1318d6 0x207c410871f0fa6 0xddc44e89b7104e))) (q (q (w 0x263c32681f30612 0xbc0078545006e 0x26144aa899500da 0x3e0038059001a) (w 0x3c00682a11965 0x32ac72380fc801f 0x26dc413881f0e3e 0x5540d190f306ee)) (q (w 0xd2c44080a5012e 0x1b4007893b0236 0x3402c89850b96 0x22740038037131e) (w 0x8472a400d805a 0x2142007c85f09d2 0x126c492889d15d6 0x18ec4bc8021857a))))) (q (q (q (q (w 0x161c2b384b109c2 0x25ac32389a10cc6 0xb6003800d1346 0x3a6c70d876d1f2d) (w 0x342017c3811036 0x386c38580d30fce 0x2274017c02f1d36 0x132c0f4840b12f2)) (q (w 0x3c49289a1005a 0xeca007c0071882 0x1cf2016c33106f2 0xc46c981350222) (w 0xcac1a082bd058e 0xac2cc8cfb0136 0x2274027849b0702 0x159c2e584b1023a))) (q (q (w 0x26540078c410b0e 0x268c4b58647124a 0x1c0068e710066 0xdc04f8880806f) (w 0xde4b580df001e 0xda029c5cb19f5 0x16642f81271ec6 0x7842058013014d)) (q (w 0x17e1c084030de2 0x1644ca800f1882 0xeaa007c925006e 0x3c44e403780e2) (w 0x7405b8ac4801f 0x1b41d3804680b3 0x55c02c40478c92 0xc1404b40598c92)))) (q (q (q (w 0xc2402682db026a 0x35402c81f1061a 0x11c324806d02ba 0x159c00789a3008f) (w 0x1c00683ad0b0e 0x4d40108030801f 0x43403b80931d0a 0x13844bc804f0cc6)) (q (w 0x3400389a312d6 0x16f47898d628043 0xb47438d39052e 0x39f4244402d8702) (w 0x324456f8d990926 0x1dd44ec87f90f8e 0x194016876f0ee6 0x22742e5849b0056))) (q (q (w 0x13844bc80211342 0x24944c289951882 0x1c738896b001e 0x39f468787ca8043) (w 0xa2a015c84702b6 0x31cc3e580e90e2a 0xa5c39e802b1646 0x269c743833f065e)) (q (w 0x3a7a015c3810936 0x1f9c6e6826501d2 0x274c3878bb1025e 0x2274015876d0ee2) (w 0x265462084e112f2 0x84440800f124a 0x1222010c96b1ce2 0x32442678d991a7e)))))) (q (q (q (q (q (w 0x1f4c4ec89c90ff2 0x23743e087bf0f8a 0x126c2e581df0a9a 0x265462080ff1342) (w 0xae0038021130a 0x32e46b58023089d 0x50c1f78aed0c3e 0x5dc5b889ef099e)) (q (w 0x1f4c4e48ab70ff2 0x1efc3e187c50e3e 0x237406087cb0f82 0x227424d83810a9a) (w 0x26146208995124a 0x1c010802b1102 0x1c2c02181328047 0x25e2015c02f1d36))) (q (q (w 0x16a016c023041a 0x20e40c080c50c72 0x2614029901b0656 0x132c0f489a1005a) (w 0x25e429489250042 0x24946e780070046 0x22041a180aa805b 0x7a44d085cb005a)) (q (w 0x8c4bc80210996 0x860038985124a 0x65c04083050215 0x7402683048047) (w 0x7603680690022 0x4d40118051181a 0x7cc7bb8edd05b6 0x8403689a3131e)))) (q (q (q (w 0x3e00683ad001e 0x3d8c736402189d6 0x8442a800310b2 0x8600784e7001e) (w 0x264c2718f6312dd 0x8e006800f0006 0x44073832b17dd 0xac40c780890036)) (q (w 0x1fc11082910556 0xdc378883d03aa 0x25f4270896f0806 0x264c01d80690046) (w 0x8400780031252 0x112402a401b801a 0x8e007892709c6 0x3d8c48f802b112d))) (q (q (w 0x138c0918c410006 0x8400d80230d7a 0xdfc076401b801e 0x100c20580131382) (w 0x246c4b9897510ee 0x138c27380ff12c2 0x3104001801b17be 0x3a009c00f0042)) (q (w 0xaf4012401b89c6 0x166467d809b0656 0x172c02788930702 0xeb44b1896504a2) (w 0x3c00980030cde 0x225a00dc0070036 0xac00780031ec6 0x6e010801b1882))))) (q (q (q (q (w 0x247c2718f631231 0x6e00780030036 0x138c4b0805f219d 0x139c48d897312ea) (w 0x8462080030036 0x362009c013001e 0x9c0ae8099003a 0x4c321806d0076)) (q (w 0xeb4023800d001e 0x4c00780030ace 0x344d1400f800e 0x45c26280ce8027) (w 0xb92010c9a10037 0x2143198023826a 0x3592013c14b01ae 0x2f41fd80a1086e))) (q (q (w 0x34b40058507081a 0x2240d181350256 0x21402789a100ce 0x4c712814b01ae) (w 0x1c007893b130a 0x1c010893a8057 0x1fe446481188043 0x2e043e087c51aee)) (q (w 0x172c016cd9f0a26 0x4c01588810042 0x3c4c289950936 0x24409484ef000e) (w 0x462010c00f0a8a 0xf2015c9d91852 0x3842017c32b0346 0x39042b687850c3e)))) (q (q (q (w 0xb1c25786e28087 0x1c441ff878b1d6a 0x26540c88b950e16 0x1c41c8071130a) (w 0x58419c813c809b 0x19fa028c0e70a0e 0x172c0288cab005e 0x1e42017c0e713b2)) (q (w 0x10c43c286e91392 0x272c33240519d6a 0x3a402883ff16e2 0x5c02183ef009a) (w 0x1c424f85cb132a 0x22c3e9800f0122 0x5e0038839130a 0x3bc1f583ff00a1))) (q (q (w 0x39047248e4301d2 0x1c343c387a5025a 0x13844b5889d002e 0x20e4440849f00e2) (w 0x25e403e801f000a 0x2614048893b124a 0x3c6208021132a 0x72002c0070026)) (q (w 0x3b741868f87026a 0x574324800f03e6 0x40c024401780da 0x5c2b38047003b) (w 0x1c00980050c92 0x138c7b1803e800b 0xc49a8a11127a 0x4e006800f000a))))))))) (q (q (q (q (q (q (w 0x1200bc4e30009 0x68c3ac402189d6 0x24cc264813d0956 0x3c0028003126a) (w 0x1c45c1403f800e 0x392c12981528087 0x10c4e087d10fe6 0x84426803f0a0e)) (q (w 0xfa41f5873b0e92 0x100c01c81df2012 0x24ac0278017125e 0xc49a8561126e) (w 0x4c49985cb0936 0x1c00780051262 0x8400a884c807f 0xfc4388017125e))) (q (q (w 0x24d449b892b0026 0x3c49880050006 0x38a009c00509ce 0xf400884c50c66) (w 0x3c50889a5011e 0x3401d8013000a 0xac53e858c802f 0x144c6cf87c10f7e)) (q (w 0x267449480170043 0xc4c989890ac2 0x4c01d8085110a 0x5e003800d000a) (w 0x5c3218149012d 0x3400980050076 0x4a00bc00d12fa 0x9a00dc0070036)))) (q (q (q (w 0x1b1431e814b0112 0x8a013c0050026 0x9401e81250112 0x1400986c50c7a) (w 0x4c03d80048047 0x21e400a897e804b 0x14dc4c3897112c6 0x138c62080031302)) (q (w 0x5c013801b000a 0x12bc6fa4015800e 0x12c08280410dd2 0x174289800509c6) (w 0x28c00780f5004e 0x311a015c00d0026 0xfbc218802b0656 0xe40ef855107d6))) (q (q (w 0x172c20185610a26 0x12c031860f00ba 0x3104051800f01ea 0x9c002801309c6) (w 0x482007c00d0936 0xf34782800b03aa 0x2e5408e806100ae 0x159c01180e7097e)) (q (w 0x264420186c50c7a 0x4c271896d0006 0xae003801b000a 0x2dbc3c38c4d0f09) (w 0x132408483e90346 0x2e5201ec6310806 0x39c0ab808d010e 0xfe00980a50552))))) (q (q (q (q (w 0x106201849b1bdd 0x20ec0648c1f0581 0x14d422b84630082 0xfc084803d043e) (w 0xe8c15480250cd2 0x100c2b0802b014a 0x1b14001896d1322 0x1400984e310ce)) (q (w 0x3c24d80270036 0x21d2007c017002a 0x158448c89670042 0x9c00284e31ec6) (w 0x17d4016887a8043 0x126c00785cb0042 0x5c01380050006 0xbc3c3400f802a))) (q (q (w 0x860388e49172a 0x8c59d83bd0049 0x12bc0a0402b8026 0xf5c6c987ad058e) (w 0x225401580e7172a 0xfa4010883501ba 0x9c43b86c50aa2 0x100c2b080a310aa)) (q (w 0x25cc00984e312c2 0x146ff85cb0006 0xf5a010c0170036 0xfa46a18c270f4a) (w 0x1584011802b0656 0xadc64b402b8806 0x48400881d5057a 0xf341bb800b026a)))) (q (q (q (w 0x2e00280130d8a 0x2c052808d040d 0xac005c15700f2 0x127c41a82b501ba) (w 0x1b1401c87950042 0x2584001897312ea 0x4c051885509c6 0x145428685070b96)) (q (w 0x146ff802710ee 0x19f2008c0170036 0x9432b81090186 0x4c011832b077a) (w 0xad406e800b0ac2 0x172c0088037106a 0x21544b08dff0806 0x54007891b12e6))) (q (q (w 0x28c00184e30036 0x1400980170d8a 0x74009400b9882 0x5c00580050c7a) (w 0x3704002c00509ce 0x340e888628017 0x14006897d1b82 0xec0898862801f)) (q (w 0x10e40414011801a 0x1dd444580308027 0x4cc66687130346 0x1200ac0050542) (w 0x75c25b401793a2 0x1415088a91476 0xdfc009401b801a 0xcfc46e80c10036)))))) (q (q (q (q (q (w 0x5c24d82a1065e 0xa47384013800a 0x34022401792f2 0x5c00185b114ee) (w 0x5e00280071146 0x1400dcdc112f1 0x146e08166803b 0x2c94009887a8043)) (q (w 0x10fc4e8897312fe 0x4e00380050542 0x4c48d8073123d 0xc010844301fe) (w 0x146208017003a 0x43c05481308027 0x5e036885f12d6 0x4dc05783370271))) (q (q (w 0x3ec4bc801710be 0x4c03688a30022 0x25e45f480048023 0x3ec4bd40178066) (w 0x4400b800b12fa 0x2272008c00d0026 0x1ffc3bb89251d0e 0x126c15080331b32)) (q (w 0x4e008800512f2 0x68c29180fd0fe9 0x217c4c281131b32 0x25e424d801300da) (w 0x1400380110542 0x17bc648806a8027 0x30c40d389d90bda 0x76c4df87f5149a)))) (q (q (q (w 0x21642e58d990ac2 0xa8442b885b1096 0x1c002849b1086 0x68c07584d0803b) (w 0x742e5849b137e 0x13ac42b885510b2 0x1400880130006 0x5e00b8013800e)) (q (w 0x246c4b989d102cd 0x7600280030016 0x2743528f190159 0x190c19286d30032) (w 0x159c2d8801d00da 0x4c03a80170006 0xa841d680110cde 0x834008c007000a))) (q (q (w 0x1d404a89248027 0x2a2200bc0050026 0x268c4d086bf0162 0x13c00a4019801a) (w 0x1d400c806f00da 0x1400880170026 0x4c27380108027 0x6c009c0910023)) (q (w 0x1fe401a4015800a 0x1c34385871113a6 0x144e880750266 0x2654492889d001a) (w 0x25ac0008881003e 0x54008893b09c2 0x2faa000c0050026 0x315c41c81d50546))))) (q (q (q (w 0x1d4000806d00fa 0x4c00a893b1346 0x600680050022 0x4008800b1b11) (w 0x16c4433400b9ce2 0xc271896f0027 0x14003800b0002 0x24498400b801a)) (q (w 0x2600880010016 0x2600484e70001 0x400480030025 0x3a001c005000e) (w 0x800309ce 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h28 h36 h44 h47 h52 h56 h58 h59 h64 h79 h92 h106 h108 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,Z985,(R u36 Z1771 36),(R Z2855 u120 120)⟩,⟨⟨Z181,(R Z3958 u60 60),Z181,Z181⟩,(R u85 Z1159 85),(R u101 Z1996 101),Z3188⟩,⟨⟨(R u106 Z492 106),Z4037,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1379,(R u101 Z2317 101),Z3401⟩,⟨⟨Z818,Z4142,Z818,Z818⟩,Z1559,(R Z2591 u122 122),Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1036 u92 92),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2927 57)⟩,⟨⟨(R Z296 u69 69),(R Z3980 u79 79),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 Z1200 56),(R u56 Z2031 56),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z554,Z4059,Z554,Z554⟩,(R u85 Z1487 85),(R u106 Z2362 106),Z3488⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4165 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1586,Z2644,Z3680⟩⟩,⟨⟨⟨Z88,(R Z3919 u79 79),Z88,Z88⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R u121 Z3028 121)⟩,⟨⟨Z391,Z4000,Z391,Z391⟩,(R u57 Z1242 57),(R u106 Z2152 106),Z3294⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,Z1515,(R Z2432 u79 79),Z3524⟩,⟨Z924,Z1641,(R u101 (R u85 Z2736 85) 101),Z3759⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,(R u85 Z1108 85),(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z447 65),Z4018,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1312 u28 28) u58 58),(R u108 (R u106 Z2250 106) 108),Z3322⟩,⟨⟨Z690,Z4124,Z690,Z690⟩,Z1539,(R u57 Z2490 57),Z3578⟩,⟨Z954,(R u101 (R u65 Z1692 65) 101),Z2798,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,Z1782,(R u56 Z2869 56)⟩,⟨⟨(R Z191 u100 100),(R Z3962 u79 79),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1169 85),(R u101 Z2000 101),Z3200⟩,⟨⟨(R u106 Z498 106),Z4043,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1389 u92 92),Z2332,Z3417⟩,⟨⟨Z823,Z4147,Z823,Z823⟩,Z1563,Z2613,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1040 u92 92),(R u37 Z1873 37),(R u121 Z2936 121)⟩,⟨⟨Z308,Z3984,Z308,Z308⟩,Z1213,(R (R Z2060 u100 100) u120 120),Z3245⟩,⟨⟨Z565,Z4064,Z565,Z565⟩,Z1496,(R u106 Z2368 106),Z3501⟩,⟨Z897,(R Z1600 u79 79),Z2677,Z3721⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3923,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u37 Z1906 37),(R u121 Z3038 121)⟩,⟨⟨Z402,Z4004,Z402,Z402⟩,(R u121 Z1265 121),(R (R u106 Z2168 106) u122 122),Z3302⟩,⟨⟨Z631,Z4087,Z631,Z631⟩,Z1519,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3546⟩,⟨Z929,Z1652,Z2753,Z3763⟩⟩,⟨⟨⟨Z155,Z3942,Z155,Z155⟩,Z1129,Z1958,(R u121 Z3143 121)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,Z1331,(R u108 (R u106 Z2262 106) 108),Z3327⟩,⟨⟨Z718,Z4128,Z718,Z718⟩,Z1543,Z2541,Z3610⟩,⟨Z962,Z1712,Z2806,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1013 u28 28) u52 52),Z1810,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z285,(R Z3966 u79 79),Z285,Z285⟩,Z1182,(R u56 Z2019 56),(R Z3209 u122 122)⟩,⟨⟨Z502,Z4048,Z502,Z502⟩,Z1393,Z2344,Z3436⟩,⟨⟨Z830,Z4152,Z830,Z830⟩,Z1570,Z2623,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3902,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1049 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121)⟩,⟨⟨Z333,Z3988,Z333,Z333⟩,Z1220,(R u121 (R u106 Z2093 106) 121),Z3258⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4070,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,Z1504,(R u106 Z2374 106),Z3510⟩,⟨Z903,(R (R Z1628 u28 28) u64 64),(R (R Z2696 u100 100) u120 120),Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3927,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R u108 Z3086 108)⟩,⟨⟨Z406,Z4008,Z406,Z406⟩,(R u121 Z1277 121),(R (R (R Z2194 u11 11) u44 44) u59 59),(R Z3311 u120 120)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4092,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1527,(R u108 Z2462 108),Z3566⟩,⟨Z933,Z1656,(R u56 Z2767 56),Z3775⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3946,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1140 21),(R u37 Z1970 37),Z3167⟩,⟨⟨Z471,Z4028,Z471,Z471⟩,(R Z1339 u122 122),Z2276,Z3335⟩,⟨⟨Z722,Z4133,Z722,Z722⟩,Z1547,(R (R Z2565 u52 52) u58 58),Z3616⟩,⟨Z970,(R Z1737 u42 42),(R u56 Z2814 56),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1019,(R u36 Z1819 36),(R u57 Z2923 57)⟩,⟨⟨Z289,(R Z3975 u79 79),Z289,Z289⟩,Z1193,(R u56 Z2025 56),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,(R u85 Z1475 85),(R Z2354 u42 42),Z3452⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4158,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1579,Z2639,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3915 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u121 Z2944 121)⟩,⟨⟨Z359,Z3992,Z359,Z359⟩,(R Z1231 u120 120),(R u121 Z2109 121),Z3262⟩,⟨⟨(R u108 Z598 108),Z4074,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1511,Z2416,Z3517⟩,⟨Z920,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z440 65),Z4014,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1293,(R u108 Z2204 108),Z3317⟩,⟨⟨Z678,Z4099,Z678,Z678⟩,Z1533,(R u108 Z2479 108),Z3572⟩,⟨Z944,(R u37 (R u1 Z1666 1) 37),Z2771,Z3783⟩⟩,⟨⟨⟨Z173,Z3953,Z173,Z173⟩,(R u21 Z1145 21),(R u101 Z1985 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z484 u42 42),Z4033,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R Z2299 u47 47),Z3378⟩,⟨⟨(R (R (R Z749 u11 11) u16 16) u47 47),(R Z4138 u60 60),(R (R (R Z749 u11 11) u16 16) u47 47),(R (R (R Z749 u11 11) u16 16) u47 47)⟩,Z1554,Z2583,Z3620⟩,⟨Z980,(R u106 Z1758 106),Z2849,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R u1 Z9 1),(R u1 Z9 1)⟩,Z988,(R u36 Z1773 36),(R Z2856 u120 120)⟩,⟨⟨Z184,Z3959,Z184,Z184⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z3193⟩,⟨⟨(R u106 Z495 106),Z4040,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1381,(R u101 Z2322 101),Z3410⟩,⟨⟨Z819,Z4143,Z819,Z819⟩,Z1560,(R Z2592 u122 122),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1037 u92 92),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2928 57)⟩,⟨⟨(R Z297 u69 69),Z3981,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u56 Z1201 56),Z2046,Z3239⟩,⟨⟨Z558,Z4060,Z558,Z558⟩,(R u85 Z1488 85),Z2365,Z3491⟩,⟨⟨Z883,(R Z4166 u60 60),Z883,Z883⟩,Z1588,Z2645,Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3920,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R u121 Z3029 121)⟩,⟨⟨Z396,Z4001,Z396,Z396⟩,(R u57 Z1245 57),(R u108 (R u106 Z2154 106) 108),Z3296⟩,⟨⟨Z621,Z4084,Z621,Z621⟩,Z1516,(R Z2434 u79 79),Z3525⟩,⟨Z925,Z1642,(R u101 (R u85 Z2742 85) 101),Z3760⟩⟩,⟨⟨⟨Z149,Z3939,Z149,Z149⟩,(R u85 Z1109 85),(R u101 Z1940 101),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z449 65),Z4019,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1314 u28 28) u58 58),(R u108 (R u106 Z2252 106) 108),Z3323⟩,⟨⟨(R Z693 u16 16),Z4125,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1540,Z2511,Z3579⟩,⟨Z956,(R u101 (R u65 Z1698 65) 101),Z2799,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1010 u28 28),Z1785,(R u56 Z2875 56)⟩,⟨⟨Z262,(R Z3963 u79 79),Z262,Z262⟩,(R u85 Z1170 85),Z2011,(R Z3205 u122 122)⟩,⟨⟨Z499,Z4044,Z499,Z499⟩,(R Z1390 u92 92),Z2333,Z3432⟩,⟨⟨(R Z825 u79 79),Z4148,(R Z825 u79 79),(R Z825 u79 79)⟩,Z1565,(R (R Z2615 u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3897 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1041 u92 92),(R u37 Z1874 37),(R u121 Z2937 121)⟩,⟨⟨Z309,Z3985,Z309,Z309⟩,Z1214,Z2064,Z3246⟩,⟨⟨(R (R (R Z586 u11 11) u16 16) u28 28),Z4065,(R (R (R Z586 u11 11) u16 16) u28 28),(R (R (R Z586 u11 11) u16 16) u28 28)⟩,Z1500,Z2371,Z3505⟩,⟨Z898,(R Z1603 u79 79),Z2682,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3924,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R u121 Z3039 121)⟩,⟨⟨Z403,Z4005,Z403,Z403⟩,(R u121 Z1268 121),Z2170,Z3303⟩,⟨⟨(R Z643 u5 5),Z4088,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1520,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3551⟩,⟨Z930,(R Z1653 u92 92),(R u56 Z2764 56),Z3764⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3943,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u121 Z3144 121)⟩,⟨⟨Z462,Z4025,Z462,Z462⟩,(R (R Z1336 u92 92) u122 122),(R u108 (R u106 Z2265 106) 108),Z3328⟩,⟨⟨Z719,(R Z4130 u60 60),Z719,Z719⟩,Z1544,Z2560,Z3613⟩,⟨Z967,(R u36 Z1724 36),(R u56 Z2811 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1014 u28 28) u52 52),Z1811,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z286,(R Z3971 u79 79),Z286,Z286⟩,Z1187,(R u36 Z2022 36),(R Z3210 u122 122)⟩,⟨⟨(R u106 Z503 106),Z4049,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1447,Z2345,Z3437⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4153,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1571,Z2627,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3908,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1052 21),(R u101 Z1889 101),(R u121 Z2941 121)⟩,⟨⟨Z336,Z3989,Z336,Z336⟩,Z1222,(R u121 (R u106 Z2096 106) 121),Z3259⟩,⟨⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z4071,(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44)⟩,Z1506,Z2375,Z3512⟩,⟨Z904,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2698 u100 100) u120 120),Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3930,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),Z1931,(R u108 Z3095 108)⟩,⟨⟨(R u1 Z411 1),(R Z4011 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1280 121),(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),(R Z3314 u120 120)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4093,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1529,(R u108 Z2466 108),Z3568⟩,⟨Z934,(R Z1657 u92 92),(R u56 Z2768 56),Z3776⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3948,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1141 21),(R u37 Z1971 37),Z3168⟩,⟨⟨Z473,Z4029,Z473,Z473⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2281 37),Z3337⟩,⟨⟨Z723,Z4134,Z723,Z723⟩,Z1550,(R (R Z2567 u52 52) u58 58),Z3617⟩,⟨Z971,(R u106 Z1755 106),(R u56 Z2815 56),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R u36 Z1822 36),(R u57 Z2924 57)⟩,⟨⟨Z290,(R Z3976 u79 79),Z290,Z290⟩,(R u56 Z1195 56),(R u56 (R u36 Z2028 36) 56),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z541,Z4056,Z541,Z541⟩,(R u85 Z1478 85),(R u106 Z2356 106),Z3460⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4159,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1580,Z2641,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3916,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),(R u101 Z1894 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z363,Z3997,Z363,Z363⟩,(R Z1232 u120 120),(R u108 (R u106 Z2144 106) 108),Z3263⟩,⟨⟨(R u108 Z600 108),(R Z4076 u60 60),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1512,Z2420,Z3519⟩,⟨Z921,Z1634,(R u37 (R u21 Z2716 21) 37),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u101 Z1935 101),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z441 65),Z4015,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1305,(R u108 Z2205 108),Z3318⟩,⟨⟨Z681,Z4100,Z681,Z681⟩,Z1536,(R u108 Z2480 108),Z3574⟩,⟨Z945,(R u37 (R u1 Z1672 1) 37),Z2778,Z3784⟩⟩,⟨⟨⟨Z175,Z3954,Z175,Z175⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z486,Z4034,Z486,Z486⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u101 Z2304 101),Z3390⟩,⟨⟨Z814,Z4139,Z814,Z814⟩,Z1556,Z2586,Z3632⟩,⟨Z981,(R Z1761 u100 100),Z2850,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,(R u36 Z1774 36),(R u56 Z2862 56)⟩,⟨⟨(R Z189 u100 100),Z3960,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z3198⟩,⟨⟨Z496,Z4041,Z496,Z496⟩,Z1384,Z2325,Z3412⟩,⟨⟨Z820,(R Z4145 u60 60),Z820,Z820⟩,Z1561,(R Z2593 u122 122),Z3652⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z298 u69 69),Z3982,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1202 56),Z2052,Z3241⟩,⟨⟨(R Z560 u79 79),(R Z4062 u60 60),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u85 Z1490 85),(R u106 Z2366 106),Z3495⟩,⟨⟨Z894,Z4167,Z894,Z894⟩,Z1592,Z2646,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3921,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3036 121)⟩,⟨⟨Z400,Z4002,Z400,Z400⟩,(R u57 Z1248 57),(R u108 (R u106 Z2156 106) 108),Z3297⟩,⟨⟨Z622,Z4085,Z622,Z622⟩,Z1517,Z2435,Z3528⟩,⟨Z927,Z1646,(R u101 (R u85 Z2745 85) 101),Z3761⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z3940 u79 79),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u121 Z3137 121)⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,Z1319,(R u108 (R u106 Z2253 106) 108),Z3325⟩,⟨⟨Z708,Z4126,Z708,Z708⟩,Z1541,(R u121 Z2516 121),Z3598⟩,⟨Z957,(R u101 (R u65 Z1703 65) 101),(R Z2802 u120 120),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1011 u28 28) u52 52),Z1791,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R Z268 u5 5),(R Z3964 u79 79),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1171 85),(R u36 Z2016 36),(R Z3206 u122 122)⟩,⟨⟨(R u106 Z500 106),Z4045,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1391 u92 92),Z2339,Z3433⟩,⟨⟨(R Z826 u79 79),Z4149,(R Z826 u79 79),(R Z826 u79 79)⟩,Z1566,(R (R Z2616 u52 52) u59 59),Z3658⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3898,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u37 Z1879 37),(R u121 Z2938 121)⟩,⟨⟨(R Z323 u5 5),Z3986,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1216,(R u57 Z2076 57),Z3247⟩,⟨⟨(R (R (R Z587 u11 11) u16 16) u44 44),Z4066,(R (R (R Z587 u11 11) u16 16) u44 44),(R (R (R Z587 u11 11) u16 16) u44 44)⟩,Z1501,(R u106 Z2372 106),Z3508⟩,⟨Z899,Z1606,Z2688,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3925,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u37 Z1910 37),(R u121 Z3040 121)⟩,⟨⟨Z404,Z4006,Z404,Z404⟩,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3306⟩,⟨⟨Z651,Z4089,Z651,Z651⟩,Z1521,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3563⟩,⟨Z931,(R Z1654 u92 92),(R u56 Z2765 56),Z3769⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3944,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1131 21),(R u37 Z1961 37),Z3155⟩,⟨⟨Z465,Z4026,Z465,Z465⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2268 108),Z3331⟩,⟨⟨Z720,Z4131,Z720,Z720⟩,Z1545,(R (R Z2562 u52 52) u58 58),Z3614⟩,⟨Z968,(R u36 Z1725 36),(R u56 Z2812 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1015 u28 28) u52 52),(R Z1813 u100 100),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z287,(R Z3972 u79 79),Z287,Z287⟩,(R u56 Z1189 56),(R u56 (R u36 Z2023 36) 56),Z3211⟩,⟨⟨(R u106 Z504 106),Z4050,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u21 Z1449 21),Z2349,Z3439⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4156 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1572,Z2630,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3909,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1053 21),(R u101 Z1890 101),(R u121 Z2942 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3990,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1225,(R u121 (R u106 Z2100 106) 121),Z3260⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4072,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1507,Z2379,Z3514⟩,⟨Z906,(R (R Z1630 u16 16) u64 64),(R (R Z2699 u100 100) u120 120),Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3931,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R Z429 u11 11),(R Z4012 u60 60),(R Z429 u11 11),(R Z429 u11 11)⟩,Z1282,(R u108 Z2201 108),(R Z3315 u120 120)⟩,⟨⟨Z671,(R Z4097 u60 60),Z671,Z671⟩,Z1530,(R u108 Z2468 108),Z3569⟩,⟨Z936,(R Z1658 u92 92),(R u56 Z2769 56),Z3778⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3951,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1142 21),(R u37 Z1974 37),Z3178⟩,⟨⟨Z476,(R Z4031 u60 60),Z476,Z476⟩,Z1341,(R u37 Z2284 37),Z3339⟩,⟨⟨(R (R (R Z746 u11 11) u16 16) u47 47),Z4135,(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z746 u11 11) u16 16) u47 47)⟩,Z1551,Z2579,Z3618⟩,⟨Z972,(R u106 Z1756 106),Z2824,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1028,(R u36 Z1825 36),(R u57 Z2925 57)⟩,⟨⟨Z293,(R (R Z3978 u60 60) u79 79),Z293,Z293⟩,(R u56 Z1197 56),(R u36 Z2029 36),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R u85 Z1481 85),Z2358,Z3465⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4160,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1583,Z2642,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R u121 Z3026 121)⟩,⟨⟨(R Z378 u16 16),Z3998,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1235,(R u108 (R u106 Z2145 106) 108),Z3291⟩,⟨⟨(R Z612 u92 92),Z4077,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1513,Z2425,Z3521⟩,⟨Z922,Z1635,(R u37 (R u21 Z2719 21) 37),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z443 65),Z4016,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u58 58),Z2214,Z3319⟩,⟨⟨Z688,Z4101,Z688,Z688⟩,Z1537,Z2485,Z3575⟩,⟨Z946,(R u37 (R u1 Z1677 1) 37),Z2796,Z3786⟩⟩,⟨⟨⟨Z178,Z3955,Z178,Z178⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R Z3183 u58 58)⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u101 Z2310 101),Z3392⟩,⟨⟨Z815,Z4140,Z815,Z815⟩,Z1557,(R Z2588 u122 122),Z3635⟩,⟨Z982,Z1765,Z2851,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,(R u36 Z1775 36),(R u56 Z2863 56)⟩,⟨⟨(R Z190 u100 100),(R Z3961 u79 79),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1168 85),(R u101 Z1999 101),Z3199⟩,⟨⟨Z497,Z4042,Z497,Z497⟩,(R Z1388 u92 92),Z2329,Z3415⟩,⟨⟨Z822,Z4146,Z822,Z822⟩,Z1562,Z2594,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1039 u92 92),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2935 121)⟩,⟨⟨Z300,Z3983,Z300,Z300⟩,Z1203,(R (R Z2058 u100 100) u120 120),Z3242⟩,⟨⟨(R Z564 u79 79),Z4063,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u85 Z1493 85),(R u106 Z2367 106),Z3500⟩,⟨Z896,Z1597,Z2675,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3922,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1905,(R u121 Z3037 121)⟩,⟨⟨Z401,Z4003,Z401,Z401⟩,(R u57 Z1251 57),(R u108 (R u106 Z2158 106) 108),Z3300⟩,⟨⟨Z625,Z4086,Z625,Z625⟩,Z1518,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3545⟩,⟨Z928,Z1647,(R u101 (R u85 Z2746 85) 101),Z3762⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3941,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1112 85),Z1957,(R u121 Z3138 121)⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,Z1320,(R u108 (R u106 Z2261 106) 108),Z3326⟩,⟨⟨Z709,Z4127,Z709,Z709⟩,Z1542,Z2537,Z3602⟩,⟨Z959,(R u101 (R u65 Z1704 65) 101),(R Z2803 u120 120),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1012 u52 52),Z1808,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z284,(R Z3965 u79 79),Z284,Z284⟩,Z1180,(R u56 (R u36 Z2017 36) 56),(R Z3207 u122 122)⟩,⟨⟨(R u106 Z501 106),(R Z4047 u60 60),(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1392 u92 92),Z2343,Z3434⟩,⟨⟨(R Z828 u79 79),(R Z4151 u60 60),(R Z828 u79 79),(R Z828 u79 79)⟩,Z1569,(R (R Z2618 u52 52) u59 59),Z3660⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3900,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1048 21),(R u37 Z1882 37),(R u121 Z2939 121)⟩,⟨⟨Z332,Z3987,Z332,Z332⟩,Z1219,(R u57 Z2080 57),Z3252⟩,⟨⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),Z4069,(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44)⟩,Z1503,(R u106 Z2373 106),Z3509⟩,⟨Z901,Z1608,(R (R Z2694 u100 100) u120 120),Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3926,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R u121 Z3041 121)⟩,⟨⟨Z405,Z4007,Z405,Z405⟩,(R u121 Z1274 121),(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),Z3309⟩,⟨⟨Z654,Z4090,Z654,Z654⟩,Z1524,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3564⟩,⟨Z932,(R Z1655 u92 92),(R u56 Z2766 56),Z3773⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,(R u21 Z1133 21),(R u37 Z1962 37),Z3158⟩,⟨⟨Z470,Z4027,Z470,Z470⟩,(R (R Z1338 u92 92) u122 122),(R u108 (R Z2274 u100 100) 108),Z3333⟩,⟨⟨Z721,Z4132,Z721,Z721⟩,Z1546,(R (R Z2563 u52 52) u58 58),Z3615⟩,⟨Z969,(R u36 Z1728 36),(R u56 Z2813 56),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1018,(R Z1814 u100 100),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z288,(R Z3974 u79 79),Z288,Z288⟩,(R u56 Z1191 56),(R u36 Z2024 36),Z3226⟩,⟨⟨(R u106 Z505 106),Z4052,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u21 Z1452 21),(R Z2351 u42 42),Z3446⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4157 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1577,Z2636,Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3911,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u121 Z2943 121)⟩,⟨⟨Z353,Z3991,Z353,Z353⟩,(R Z1230 u120 120),(R u121 Z2106 121),Z3261⟩,⟨⟨(R u108 Z595 108),Z4073,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1510,Z2411,Z3515⟩,⟨Z907,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2700,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1102,(R u101 Z1933 101),Z3105⟩,⟨⟨(R u65 Z434 65),Z4013,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u108 Z2203 108),(R Z3316 u120 120)⟩,⟨⟨Z676,(R Z4098 u60 60),Z676,Z676⟩,Z1532,(R u108 Z2478 108),Z3570⟩,⟨Z941,Z1659,Z2770,Z3780⟩⟩,⟨⟨⟨Z172,Z3952,Z172,Z172⟩,(R u21 Z1144 21),(R Z1983 u47 47),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z481 u42 42),Z4032,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2285 37),Z3341⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z4136,(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,Z1553,Z2580,Z3619⟩,⟨Z979,Z1757,Z2832,Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,Z1031,(R u36 Z1831 36),(R u57 Z2926 57)⟩,⟨⟨(R Z294 u69 69),(R Z3979 u79 79),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1199,(R u56 (R u36 Z2030 36) 56),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z548,Z4058,Z548,Z548⟩,(R u85 Z1482 85),(R u106 Z2361 106),Z3467⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4161,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1584,Z2643,Z3675⟩⟩,⟨⟨⟨Z87,Z3918,Z87,Z87⟩,(R u85 Z1065 85),(R u101 Z1896 101),(R u121 Z3027 121)⟩,⟨⟨(R Z379 u16 16),Z3999,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u57 Z1239 57),(R u108 (R u106 Z2147 106) 108),Z3293⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,Z1514,(R Z2430 u79 79),Z3522⟩,⟨Z923,Z1636,(R u37 (R u21 Z2720 21) 37),Z3758⟩⟩,⟨⟨⟨Z139,(R Z3937 u60 60),Z139,Z139⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z446 65),Z4017,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1311 u28 28) u58 58),Z2222,Z3321⟩,⟨⟨Z689,Z4102,Z689,Z689⟩,Z1538,Z2488,Z3577⟩,⟨Z953,(R u37 (R u1 Z1678 1) 37),Z2797,Z3787⟩⟩,⟨⟨⟨Z179,Z3956,Z179,Z179⟩,(R u85 Z1158 85),(R u101 Z1995 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z491,Z4036,Z491,Z491⟩,(R (R Z1367 u11 11) u59 59),(R u101 Z2311 101),Z3399⟩,⟨⟨Z817,Z4141,Z817,Z817⟩,Z1558,(R Z2589 u122 122),Z3639⟩,⟨Z983,(R u36 Z1770 36),Z2852,Z3832⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
