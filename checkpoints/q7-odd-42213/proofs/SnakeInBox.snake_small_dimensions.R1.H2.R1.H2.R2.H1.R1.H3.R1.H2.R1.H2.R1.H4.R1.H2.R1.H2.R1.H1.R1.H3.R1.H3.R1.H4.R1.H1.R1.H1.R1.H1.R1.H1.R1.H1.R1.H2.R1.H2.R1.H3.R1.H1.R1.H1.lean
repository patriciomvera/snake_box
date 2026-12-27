import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2735292 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550840499) (lf 53332689936415) (lf 3178801)) (node (lf 9887797121270329483268) (lf 1135011022027194524) (lf 136904835915945) (lf 117657408552976)) (node (lf 1677901844) (lf 5436448837) (lf 141303419363565) (lf 1597603)) (node (lf 100616656707719) (lf 51682885648454) (lf 1153060609606910140) (lf 16913031292))) (node (node (lf 1089541) (lf 846777897163571348) (lf 53332622934096) (lf 3293511)) (node (lf 10403111059) (lf 13758963909) (lf 1925347) (lf 117657945423896)) (node (lf 8117414157133615939724) (lf 7449747535) (lf 67076786634802) (lf 16912449571)) (node (lf 101716168335497) (lf 16711868617) (lf 141304359002337) (lf 136353804124246))) (node (node (lf 1105927) (lf 101717107974313) (lf 130307497681093) (lf 3244381)) (node (lf 10537345173) (lf 113812943986823) (lf 139104396091597) (lf 13423050780)) (node (lf 29140078370853) (lf 62128917192721) (lf 17114783959) (lf 139649252048936)) (node (lf 1532079) (lf 6241869851) (lf 3260675) (lf 15772467302))) (node (node (lf 1122313) (lf 12685107379) (lf 128108608413863) (lf 3309935)) (node (lf 47832447000599) (lf 14027399305) (lf 140203907735783) (lf 14362001438)) (node (lf 125905692565637) (lf 1794259) (lf 17114833147) (lf 123157516910646)) (node (lf 368681) (lf 14832853149) (lf 3326231) (lf 368681)))) (node (node (node (lf 286727) (lf 6863008549520194945170) (lf 69825364418639) (lf 3277119)) (node (lf 720655664502898824) (lf 450591) (lf 132506789388457) (lf 136349106503696)) (node (lf 10268893321) (lf 7315497029) (lf 9445818464107210014928) (lf 14362632278)) (node (lf 127005875298439) (lf 14967038151) (lf 2089087) (lf 15302459492))) (node (node (lf 4630585349) (lf 1499191) (lf 15101305041) (lf 3244363)) (node (lf 15944596496403) (lf 125907571875973) (lf 62129722662989) (lf 15771828248)) (node (lf 88521223381137) (lf 7449862223) (lf 2023603) (lf 98967321215016)) (node (lf 1044936279962468516) (lf 2040009) (lf 141304224751857) (lf 126458870415456))) (node (node (lf 4764803079) (lf 136901614297257) (lf 1062977070778040516) (lf 3211615)) (node (lf 12147990677) (lf 127007486173319) (lf 130307497500845) (lf 126454307012636)) (node (lf 55528088969221) (lf 132505178595473) (lf 16577650871) (lf 117659824472116)) (node (lf 368677) (lf 14832853147) (lf 3350935) (lf 139653412798566))) (node (node (lf 22541666164741) (lf 16845856923) (lf 9076870068535266394278) (lf 3219847)) (node (lf 47832447049751) (lf 745549) (lf 140203907735727) (lf 1925150)) (node (lf 8412526040113556504708) (lf 1810643) (lf 17114816699) (lf 131953610063926)) (node (lf 335889) (lf 16980353229) (lf 3326245) (lf 335889)))) (node (node (node (lf 1335429) (lf 3557179412) (lf 105785658223678075989245982) (lf 3195205)) (node (lf 1204243) (lf 8523276319) (lf 136905372803241) (lf 10200793112)) (node (lf 119859250946194) (lf 15906480325) (lf 1153054011731804368) (lf 15302156388)) (node (lf 2751782949) (lf 122609976533143) (lf 9445881521099734106334) (lf 16644636792))) (node (node (lf 10000343173) (lf 101717107859607) (lf 15504023779) (lf 3178833)) (node (lf 29139004497941) (lf 15369543813) (lf 68726792429645) (lf 139648178307096)) (node (lf 319523) (lf 16040714439) (lf 1859795) (lf 117659019165736)) (node (lf 1044936279962452104) (lf 15101141145) (lf 1157564759124345056) (lf 138553498501216))) (node (node (lf 10134560903) (lf 833265998702641304) (lf 1062977070777794724) (lf 3195245)) (node (lf 17044108140563) (lf 8486466157489704943750) (lf 1957999) (lf 139648446742556)) (node (lf 88255274378863047984037892) (lf 132505178546321) (lf 1153058410315186360) (lf 15772057652)) (node (lf 11611185293) (lf 68725987057755) (lf 3260681) (lf 17047576702))) (node (node (lf 92919001325703) (lf 139100906021021) (lf 9076870067985174806694) (lf 85771570872336)) (node (lf 100615582834835) (lf 1679555) (lf 140203773255855) (lf 17046683678)) (node (lf 56627600613383) (lf 1810629) (lf 68727732019293) (lf 1638595)) (node (lf 1466419) (lf 1826911) (lf 3309863) (lf 1466419)))) (node (node (node (lf 1597575) (lf 103916265447573) (lf 140202699612375) (lf 3342661)) (node (lf 1812127763) (lf 1728707) (lf 9150634525732254580904) (lf 98966247473176)) (node (lf 50579481198604) (lf 8707854109071898083468) (lf 1007667) (lf 1925283)) (node (lf 22542538801160) (lf 2040023) (lf 1153061708850118878) (lf 125358687682646))) (node (node (lf 13221601413) (lf 1107986675685277846) (lf 59380406698052) (lf 3293521)) (node (lf 10182836931262867980292) (lf 56630687883271) (lf 13429788191944442740780) (lf 92369446043676)) (node (lf 1368227) (lf 62128917192783) (lf 17114800375) (lf 15771959336)) (node (lf 1433773) (lf 1794139) (lf 3187075) (lf 131956697071716))) (node (node (lf 13355835527) (lf 1531963) (lf 60480052543558) (lf 3162479)) (node (lf 30238650343447) (lf 14027399365) (lf 69826438291535) (lf 12080021534)) (node (lf 99517145063557) (lf 6107619411) (lf 8389615675) (lf 139650057355316)) (node (lf 11745419407) (lf 68725987057693) (lf 3277077) (lf 138555109113976))) (node (node (lf 110512261111941) (lf 139100905906333) (lf 128108608659625) (lf 92368640737296)) (node (lf 118209782145159) (lf 1925327) (lf 7584211025) (lf 12080930868)) (node (lf 10847144912192639614982) (lf 1761367) (lf 8389492828) (lf 15436636262)) (node (lf 3691405331) (lf 53332690001999) (lf 3244331) (lf 3691405331))))) (node (node (node (node (lf 155653) (lf 12148170899) (lf 69825498701855) (lf 3211569)) (node (lf 86321394720901) (lf 483383) (lf 128108608430249) (lf 123154966773776)) (node (lf 13745371906056) (lf 6241787981) (lf 132507192107217) (lf 1638435)) (node (lf 127005875314855) (lf 51682885648406) (lf 1153060609606779068) (lf 17047249022))) (node (node (lf 872488965) (lf 828761849185206420) (lf 6510329948) (lf 3342663)) (node (lf 14161207443) (lf 125907840344261) (lf 2056427) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 5436465167) (lf 2056439) (lf 16912769148)) (node (lf 101716168319113) (lf 1843401) (lf 141304358969585) (lf 138552827412566))) (node (node (lf 1006706695) (lf 101717107974297) (lf 130307497681061) (lf 3277149)) (node (lf 99516071190661) (lf 127008023060679) (lf 139104396091565) (lf 117658213859356)) (node (lf 55528357437477) (lf 12396716465226540220432) (lf 17114783927) (lf 100067638165556)) (node (lf 1532067) (lf 8255168603) (lf 3293443) (lf 131956831289446))) (node (node (lf 13745036271623) (lf 12685107355) (lf 127008828350631) (lf 3342703)) (node (lf 47830836371475) (lf 15638012041) (lf 132507192058063) (lf 15033171998)) (node (lf 125906229436549) (lf 1728659) (lf 16980599003) (lf 125356540198966)) (node (lf 368657) (lf 15101305037) (lf 3195173) (lf 368657)))) (node (node (node (lf 1161947396767268868) (lf 1482805) (lf 52232641437727) (lf 3326271)) (node (lf 936828446616682632) (lf 1040439) (lf 136904835899561) (lf 138548129792016)) (node (lf 6789122479188201341064) (lf 7315628109) (lf 1153054011731837160) (lf 15033172003)) (node (lf 6715398561535624495238) (lf 14967038103) (lf 8523735135) (lf 15436677222))) (node (node (lf 2483200005) (lf 3691307031) (lf 15101206689) (lf 3260747)) (node (lf 29138736029715) (lf 15369609413) (lf 62129722662957) (lf 131951596797976)) (node (lf 123156108116120) (lf 14027448519) (lf 2056419) (lf 100066832859176)) (node (lf 1044928033423917192) (lf 1646745) (lf 141304224686305) (lf 15772418144))) (node (node (lf 2617434119) (lf 136901614297241) (lf 1062977070778040484) (lf 3277151)) (node (lf 12147925125) (lf 127008023044231) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 55528894341157) (lf 132505178579145) (lf 2039929) (lf 123157382692916)) (node (lf 892973) (lf 16846119067) (lf 3178761) (lf 16108052592))) (node (node (lf 22541666230281) (lf 1126003273486450842) (lf 8781695141208057757862) (lf 3277179)) (node (lf 47832446984199) (lf 745551) (lf 132507191861423) (lf 16107044894)) (node (lf 1368103) (lf 1728709) (lf 16846119099) (lf 136351656640566)) (node (lf 925737) (lf 14832738461) (lf 3162407) (lf 925737)))) (node (node (node (lf 1597573) (lf 29140413874196) (lf 140202833862875) (lf 3227973)) (node (lf 1543675923) (lf 1432213954629124126) (lf 132506789159081) (lf 10200834072)) (node (lf 1286173) (lf 13758931085) (lf 1153054011597586640) (lf 15435874339)) (node (lf 22542605918217) (lf 9076798001593970114710) (lf 1153061709118619886) (lf 16913072252))) (node (node (lf 11074084997) (lf 100617327796375) (lf 8634112179769926238370) (lf 3211601)) (node (lf 29138736029701) (lf 8412634141899923931268) (lf 68726792429613) (lf 10469228572)) (node (lf 417827) (lf 16040845519) (lf 1859763) (lf 123156577386536)) (node (lf 368675) (lf 16711950489) (lf 1157564758855909600) (lf 139653010145376))) (node (node (lf 11208302727) (lf 1116994424628740248) (lf 1892455) (lf 3244397)) (node (lf 30238247673875) (lf 13490512069) (lf 69826572574823) (lf 286750)) (node (lf 99517413531813) (lf 132506252353681) (lf 2056315) (lf 131953475846196)) (node (lf 15906218149) (lf 53332555816989) (lf 3326217) (lf 136355548954736))) (node (node (lf 110512261111943) (lf 103915996946589) (lf 132506789404901) (lf 9663922192)) (node (lf 100615582834823) (lf 1794253) (lf 8855513644349823500462) (lf 11274616867)) (node (lf 56628540137479) (lf 1810581) (lf 68727664902236) (lf 14362894422)) (node (lf 3691421747) (lf 53332690034775) (lf 3326247) (lf 3691421747)))) (node (node (node (lf 1335443) (lf 101716973625493) (lf 140202699579599) (lf 3162439)) (node (lf 3422740499) (lf 1859779) (lf 9150666052578913616040) (lf 100065759117336)) (node (lf 88521223397517) (lf 1695823) (lf 811091) (lf 16107044899)) (node (lf 101716168335525) (lf 1761433) (lf 1148555360443678942) (lf 126458199326806))) (node (node (lf 11074183301) (lf 9076626847213796245654) (lf 59380406698020) (lf 3162451)) (node (lf 99516071190675) (lf 1468220762757849094) (lf 139104396091621) (lf 98966515908636)) (node (lf 1466531) (lf 53331750412305) (lf 16712130791) (lf 131952670539816)) (node (lf 1417379) (lf 6376104027) (lf 3195139) (lf 136354743648356))) (node (node (lf 11208417415) (lf 483379) (lf 60480052543526) (lf 3211631)) (node (lf 47830836387863) (lf 15638012101) (lf 1648379043718676558) (lf 12214255646)) (node (lf 125906229469349) (lf 5839151123) (lf 8523833435) (lf 13087719478)) (node (lf 16040452263) (lf 12839366271999406604316) (lf 3211543) (lf 139654620758136))) (node (node (lf 92919001391241) (lf 851282596235411612) (lf 136905372803303) (lf 98965710602256)) (node (lf 963853893275631750) (lf 1794243) (lf 7584194641) (lf 12214255651)) (node (lf 100617059377319) (lf 52232641470535) (lf 141304224522429) (lf 1925315)) (node (lf 3959840787) (lf 69825498701911) (lf 3260715) (lf 3959840787))))) (node (node (node (node (lf 286725) (lf 12550856883) (lf 69825364451415) (lf 3227955)) (node (lf 112710479126669) (lf 483359) (lf 136905372803301) (lf 15771762704)) (node (lf 1677901832) (lf 7315529805) (lf 141303419347177) (lf 1638563)) (node (lf 127004935774343) (lf 47834259308566) (lf 1139548160517701820) (lf 14362935382))) (node (node (lf 1409359877) (lf 846776247694688404) (lf 6510329936) (lf 3162443)) (node (lf 7748434236364146507923) (lf 15369576645) (lf 1941613) (lf 125354526933016)) (node (lf 2080595991) (lf 6375989319) (lf 2023651) (lf 17046683683)) (node (lf 128105521160357) (lf 2040033) (lf 141304358969569) (lf 139652339056726))) (node (node (lf 1543577607) (lf 136901614297269) (lf 130307766132901) (lf 3293533)) (node (lf 12147957909) (lf 127007083520135) (lf 139104127590605) (lf 123155772080156)) (node (lf 29139809902597) (lf 132505178595529) (lf 16577781975) (lf 13087703092)) (node (lf 1053944579064430754) (lf 14967087323) (lf 3318163) (lf 136354877866086))) (node (node (lf 22541666164743) (lf 16845873339) (lf 131407143297191) (lf 3252619)) (node (lf 47832446984211) (lf 8560226109437932765320) (lf 132507192058031) (lf 15301640222)) (node (lf 6641602578041397330052) (lf 14430134419) (lf 16980598971) (lf 126456051843126)) (node (lf 925741) (lf 16980386013) (lf 3227941) (lf 925741)))) (node (node (node (lf 1106053) (lf 29140480991253) (lf 69825364418591) (lf 3350935)) (node (lf 936836693155233928) (lf 1040415) (lf 128108474212521) (lf 139647641436176)) (node (lf 120407060603027) (lf 14027432133) (lf 1085498367919587536) (lf 15033720928)) (node (lf 8486285992611741450374) (lf 14430036119) (lf 69827176546398) (lf 1925320))) (node (node (lf 4630683653) (lf 30239925518358) (lf 1859683) (lf 3293515)) (node (lf 29139004465171) (lf 13758931077) (lf 68727060930637) (lf 136349643374616)) (node (lf 1335331) (lf 14966989007) (lf 2056403) (lf 13087604776)) (node (lf 8560118005452542083208) (lf 2039961) (lf 141303956250849) (lf 131956428636256))) (node (node (lf 4764917767) (lf 101716973658265) (lf 1044961022799544484) (lf 3318163)) (node (lf 6641530511650192507012) (lf 7896134315035445444742) (lf 9298240007368015970476) (lf 136349911810076)) (node (lf 55528894275589) (lf 114912724066449) (lf 17249018103) (lf 125356405981236)) (node (lf 7315234853) (lf 9224371956933029675162) (lf 3211529) (lf 16644923512))) (node (node (lf 9740061023700435124228) (lf 103916399665309) (lf 9076843046387410583718) (lf 3309947)) (node (lf 84022336846697872777953286) (lf 181425459019852) (lf 140203773452495) (lf 16643981342)) (node (lf 30239321546759) (lf 1728661) (lf 9372081034554964132026) (lf 138550679928886)) (node (lf 925713) (lf 16980353181) (lf 3211559) (lf 925713)))) (node (node (node (lf 1204359) (lf 3557064724) (lf 140202833862871) (lf 3260741)) (node (lf 1812111379) (lf 1614019) (lf 9150666052579048063144) (lf 10939990040)) (node (lf 15944663597068) (lf 15906611405) (lf 1007715) (lf 15436374118)) (node (lf 2751782921) (lf 1843415) (lf 1153061709118619870) (lf 17047289982))) (node (node (lf 13221568645) (lf 828762948696850582) (lf 1876069) (lf 3244369)) (node (lf 29139004465157) (lf 1630279) (lf 13429734148748914294828) (lf 10469269532)) (node (lf 811043) (lf 16040714383) (lf 1728691) (lf 125355600674856)) (node (lf 483373) (lf 16711753881) (lf 1157563659344281824) (lf 126459138850916))) (node (node (lf 13355786375) (lf 1116994424628641944) (lf 61029808365639) (lf 3309933)) (node (lf 47830433718291) (lf 14027399367) (lf 62129856897103) (lf 1335326)) (node (lf 95119098552453) (lf 8855446076609906966728) (lf 8523849851) (lf 136351522422836)) (node (lf 15906349229) (lf 68725987057741) (lf 3326221) (lf 138554572243056))) (node (node (lf 92918464454789) (lf 139100905971885) (lf 136904835916005) (lf 9663963152)) (node (lf 118209782161559) (lf 1695939) (lf 9372026984762365821102) (lf 11275624488)) (node (lf 10846928731713944436742) (lf 1613973) (lf 8389607532) (lf 15033983072)) (node (lf 3959857203) (lf 69825498701915) (lf 3162411) (lf 3959857203)))) (node (node (node (lf 1597587) (lf 103915996881045) (lf 1008928926708973774) (lf 3211591)) (node (lf 10134659219) (lf 1613893) (lf 1941739) (lf 13087473688)) (node (lf 103914654638235) (lf 5436465223) (lf 811059) (lf 16107462768)) (node (lf 92919941079177) (lf 15101255881) (lf 141304359002361) (lf 15772336214))) (node (node (lf 13221798021) (lf 1107986675685179542) (lf 55531914428452) (lf 3277139)) (node (lf 10537312403) (lf 1468229558850871302) (lf 132507057823949) (lf 100066027552796)) (node (lf 1859747) (lf 62128917192781) (lf 16712130743) (lf 136350717116456)) (node (lf 1532077) (lf 6241869907) (lf 3227907) (lf 138553766936676))) (node (node (lf 13355901063) (lf 483355) (lf 56631426072614) (lf 3244399)) (node (lf 30238247673863) (lf 13490495625) (lf 1648386740367253582) (lf 1597470)) (node (lf 125905424130181) (lf 1522266157846519826) (lf 8523833403) (lf 13423263798)) (node (lf 16040452239) (lf 12839492372788972978204) (lf 3277079) (lf 139654889193596))) (node (node (lf 110512261177481) (lf 1135011022429913244) (lf 132506789404873) (lf 13087408144)) (node (lf 1253401) (lf 1053962173398220994) (lf 62129789829200) (lf 12215148598)) (node (lf 96218610196615) (lf 47834326425623) (lf 139104127525053) (lf 16107724912)) (node (lf 92484965266054652776169490) (lf 53332690001951) (lf 3309867) (lf 92484965266054652776169490))))) (node (node (node (node (lf 155655) (lf 12282388627) (lf 52232909938719) (lf 3211583)) (node (lf 113261375774854) (lf 1040443) (lf 132506789388489) (lf 131951059927056)) (node (lf 1677885448) (lf 6241755205) (lf 141303419347153) (lf 14362001443)) (node (lf 127005875364007) (lf 51682885550102) (lf 1153060608667254972) (lf 15034024032))) (node (node (lf 2483101701) (lf 846777897163456660) (lf 6510313552) (lf 3195211)) (node (lf 1220629) (lf 13490495621) (lf 68727060930661) (lf 126454038577176)) (node (lf 423355409148067854) (lf 7449731143) (lf 2023635) (lf 17046986878)) (node (lf 828755251310133384) (lf 1843353) (lf 141304358904033) (lf 125359358771296))) (node (node (lf 2617319431) (lf 101717107875993) (lf 130307497435301) (lf 3342685)) (node (lf 10537312389) (lf 127008023109831) (lf 139104127590573) (lf 125354795368476)) (node (lf 55528894308389) (lf 114912858284177) (lf 16577781943) (lf 13423247412)) (node (lf 1417261) (lf 16846135515) (lf 3326211) (lf 138553901154406))) (node (node (lf 13745036271621) (lf 12550824091) (lf 9076870068535266394310) (lf 3187075)) (node (lf 47830836371463) (lf 647245) (lf 140203907735759) (lf 15435874334)) (node (lf 8412490009117514285188) (lf 14698569875) (lf 17114816731) (lf 15772074038)) (node (lf 7583670289) (lf 139103322218653) (lf 3309861) (lf 7583670289)))) (node (node (node (lf 1204357) (lf 3557179428) (lf 105785658228184424664121374) (lf 3178821)) (node (lf 936836693155217544) (lf 3959873567) (lf 136905372803273) (lf 85772107743256)) (node (lf 102265051635858) (lf 15906513101) (lf 1153054011731837136) (lf 15301640227)) (node (lf 1384489) (lf 118211661586583) (lf 141304358887647) (lf 16107765872))) (node (node (lf 4630814725) (lf 101717107957927) (lf 6913040483) (lf 3342667)) (node (lf 15944596496389) (lf 125907840311429) (lf 68727060930605) (lf 138548666662936)) (node (lf 303139) (lf 14966972615) (lf 2056371) (lf 13423149096)) (node (lf 1044936279962468488) (lf 16711950537) (lf 1157564759124410592) (lf 136354475212896))) (node (node (lf 4765048839) (lf 136901614280873) (lf 1062975421309026468) (lf 3178861)) (node (lf 1237015) (lf 8486430125394151096454) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 88253503491431971867082756) (lf 132506252353737) (lf 17249018041) (lf 126455917625396)) (node (lf 12684992677) (lf 1810525) (lf 3227913) (lf 16913358972))) (node (node (lf 92918464454791) (lf 139100906021045) (lf 9076870068535266164902) (lf 83572547584016)) (node (lf 84023517546408279781031942) (lf 1695949) (lf 140203773452463) (lf 16912449566)) (node (lf 56628540153895) (lf 14161584277) (lf 2072701) (lf 139650191573046)) (node (lf 1369155862324903952) (lf 9298167940976811278492) (lf 3227943) (lf 1369155862324903952)))) (node (node (node (lf 1335431) (lf 103916265447589) (lf 140202833862863) (lf 3293509)) (node (lf 3422724115) (lf 1630403) (lf 8855486620552901755048) (lf 92369177608216)) (node (lf 50579481247764) (lf 15906480269) (lf 1007699) (lf 1925155)) (node (lf 2751766537) (lf 1761481) (lf 1153061709118554334) (lf 123159664394326))) (node (node (lf 11074117765) (lf 1107986675685277862) (lf 59930162520101) (lf 3260753)) (node (lf 10182728842672787832836) (lf 56630687948871) (lf 13429788193594314162220) (lf 10940022812)) (node (lf 1351843) (lf 1712209) (lf 1126035161941164210) (lf 126455112319016)) (node (lf 163831125213218) (lf 1117015867253129368) (lf 3162371) (lf 15772450916))) (node (node (lf 11208351879) (lf 1116994424494424216) (lf 56631493189671) (lf 3342701)) (node (lf 17044108140551) (lf 13490512009) (lf 69826572574799) (lf 11274616862)) (node (lf 125905692598437) (lf 1728595) (lf 8389615707) (lf 138550545711156)) (node (lf 15906218125) (lf 53332555702301) (lf 3178773) (lf 139654083887216))) (node (node (lf 92919001325701) (lf 139100905971869) (lf 128108608659657) (lf 10939924496)) (node (lf 118209782145171) (lf 1794255) (lf 1974385) (lf 12080021539)) (node (lf 10847144904496058220550) (lf 120960373522580) (lf 8389607516) (lf 15302418532)) (node (lf 3557187603) (lf 53332690034719) (lf 3195179) (lf 3557187603)))) (node (node (node (lf 873787397950718084) (lf 846777897163571364) (lf 1843297) (lf 3227975)) (node (lf 12013707411) (lf 178125984538628) (lf 1958123) (lf 13423018008)) (node (lf 88521223348365) (lf 6376005711) (lf 679987) (lf 16644333688)) (node (lf 128104447402149) (lf 16711950551) (lf 141304359002353) (lf 131955757547606))) (node (node (lf 7231862348606289805445) (lf 1107986125593821334) (lf 59380406452260) (lf 3178845)) (node (lf 12147925139) (lf 127007486189767) (lf 132507057823917) (lf 13087506460)) (node (lf 1351717) (lf 53331750395921) (lf 17114783975) (lf 138549740404776)) (node (lf 1433763) (lf 8255152219) (lf 3252619) (lf 139653278580836))) (node (node (lf 13356032135) (lf 1007675) (lf 60480052314150) (lf 3285391)) (node (lf 47830433718279) (lf 15638077641) (lf 1648386740300070990) (lf 1638430)) (node (lf 125906229502117) (lf 1761491) (lf 13946306041455445753914) (lf 117659958689846)) (node (lf 130853629116558) (lf 16980353243) (lf 3293463) (lf 130853629116558))) (node (node (lf 110512261243017) (lf 1135011022429847708) (lf 132506789404841) (lf 13422952464)) (node (lf 13745439023113) (lf 1679437) (lf 132507192107241) (lf 1597475)) (node (lf 127005338443943) (lf 52232641372183) (lf 1153060609606910172) (lf 16644595832)) (node (lf 12282405043) (lf 69825498701903) (lf 3326251) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe023efc2df06a9 0x8f23f0c2b707f2 0x8e211ac2350a52 0x120c172423d83fe) (w 0x1f961fe83868fc7 0x1f9e22e851d0459 0x2a3f4c3d50845 0x11a23f5c06500d2)) (q (w 0x132a3f6c5290a66 0xc44112815b02a6 0x16421b7c53506de 0xe0a3f7c5270a5a) (w 0x15842bf47f18a3e 0x1fd62aa85768fe7 0x147c3fbc0b10421 0x1fee06d87e48ff3))) (q (q (w 0x15fa3fec59d0fe5 0x10bc22c47ff8a46 0x200e1d487469003 0xeac3c848058eaa) (w 0x1a7a404c3ad100f 0x2024356880b8752 0x203e1d58746901b 0x1cfc39a84bb0fe5)) (q (w 0x189a408c73b0e82 0x15842c148138cd2 0x205e1d58786902b 0x12ec2244819874e) (w 0x15140c1846c9037 0x145c2c6481d8586 0x20862b08580903f 0x2052411c3ab0eb9)))) (q (q (q (w 0x176c07648258b42 0x20a60a981c4904f 0x84a415c0c50d75 0x1634149482d83e6) (w 0x161a417c51903ea 0x17142ef48318976 0x17f4326862c8b8b 0x7122efc1b705da)) (q (w 0x8ea419c49f09d2 0x2fc00f48358302 0x6dc2e485fe906f 0x20e62a182388bff) (w 0x10f241dc1810469 0x9dc2c1483d8a3a 0x20ae060882a907f 0x210639482470e85))) (q (q (w 0x210412682430e55 0x3b42e485e09083 0x1c7c3bf801e8bc3 0x210e1fd84248eff) (w 0x21160c1854708dd 0xdda423c17b0469 0x1542424c2250a6a 0x1542425c5390b3a)) (q (w 0x4e40d6484d849e 0x14d411d484f826e 0x17f40db48518a4e 0x120c0c281ae8bfb) (w 0xd9c08683cc90a7 0x1b5436e801e821b 0x21562a4823a8dbb 0x85242bc1f30421))))) (q (q (q (q (w 0x32c41b4859828e 0x216e1ec8576906f 0x83a42ec2890d21 0xa94226485f828e) (w 0x218e2b5853690c3 0x29c10a486586c2 0x21a628c857690cf 0x1a42435c3fb0701)) (q (w 0x21be1c0886d87fa 0x1642438c1eb0d55 0x3a434848738ac2 0x17e433285bc90eb) (w 0x74c26648778016 0x71243cc449089a 0x88443dc26f04ea 0x21fe252857490fb))) (q (q (w 0x21e2414c8290445 0x7cc10748818562 0x221633286289107 0x88a443c5150875) (w 0x1314224488983fe 0x9c413c81c49117 0x223e0a3843c911b 0x2922e3c5c90b8d)) (q (w 0x81429b45c98406 0x224e10281c49123 0xea4166832f0b31 0x166244ac05f052e) (w 0xe6444a48978712 0x71244ac4650a76 0xea43c248998ad2 0x227607083869137)))) (q (q (q (w 0x8b244fc3a90eb9 0xfec44e48a183e6 0x2296145889e9147 0x7ac453c3a90e5d) (w 0x22ae25785749153 0x1e3a456c0db0209 0x118419582bf0a22 0xea416648af88ca)) (q (w 0x17c14b88af1163 0x22b437848a99152 0x22ce1d48794915f 0x1bc245ac28b0eb9) (w 0x22943b7889d07fa 0xad444d88a90306 0x225644a880b0732 0x22762df85bd0015))) (q (q (w 0x133a052c3cb0149 0xf2e2858511061e 0x22a63c484a70f1d 0x198a45bc06b0209) (w 0x33c08048b98bfe 0x22f618485729177 0x4e40c388930471 0x22fe0ff821e9127)) (q (w 0x712460c203003d 0x21dc0db48c382fe 0x2316252857290ef 0x6da463c2451111) (w 0x60c3ae48c98bf2 0x145421c48cb8e5e 0x18a631482ec919b 0x712467c2910dbd)))))) (q (q (q (q (q (w 0x2302136c27304da 0x2306113822102b2 0x128c29782651051 0x23461f8859a9053) (w 0x882469c03b0441 0x91445f48d5839e 0x2366122823c91af 0x2a46dc4c70895)) (q (w 0x14da2dbc5b90b6e 0x3841c245b98146 0x237e067838691bb 0x234244cc4a31131) (w 0x37408248e18aa6 0x9ae102826a91c7 0x164a472c0a70201 0x1fec37848e78ac2))) (q (q (w 0x1b6a475c7a511d3 0xa5c45848ed81b6 0x1e52478c39911df 0x61c47383a9114a) (w 0x22e2479c53b08ca 0x22e62c684db050e 0x41a47ac8ad0dd5 0x2c3f588f78166)) (q (w 0x6dc2fc85bf0b7a 0x1cbc2dec8050e06 0x7140e388ef057e 0x14dc14384a30aca) (w 0xe1c1ab835b01be 0xad42a583fb0702 0x8bc122837908c6 0x154402f81390316)))) (q (q (q (w 0x22cc40584610a76 0x14ec23288f311ce 0x17e614486f08b7f 0x1fec36d47eb8ede) (w 0x21cc45a87ea900b 0xde414b82cd065e 0x17c2df81830752 0x1e122dfc53b08ca)) (q (w 0x23e61d488f38732 0xfec37045bf8b7e 0x16f247dc3990806 0x16f606f80d5050e) (w 0xe1c2de81c71125 0x60c39782f9056a 0xa5c16682b511be 0xe641d4878500be))) (q (q (w 0x23ec29d854b0a9e 0x1d9a17cc80b0b7e 0xbe445245bd8516 0xbe62df859d1166) (w 0x5fc127887b1181 0x167445948c18272 0x23f61e7842291f7 0x4e40c581ff10f9)) (q (w 0x21f40c388b490fb 0x17c41b83a90a9e 0xbe447d82970272 0x1e3243ec18f0b7e) (w 0x21f643e88ff8752 0x229c0c185bd1181 0xbe441b88fb10fa 0x17c09c82970b7e))))) (q (q (q (q (w 0xe1428f822c85f3 0x11322dfc0e10b7b 0x7ac3c7487d8562 0xad42df87849183) (w 0x23ba47dc80b02d6 0xad440248ef80be 0xff436d48058ebe 0x240e43482109203)) (q (w 0x21a402c2c71009 0x21a43fb490583b2 0xe6447747f787b2 0x20164058805120f) (w 0x241c15f82c711f5 0xff43774805900a 0x24261fd842091f7 0x21aa485c0db0dbd))) (q (q (w 0xafc3c9490d8a3e 0x17c14b88b105f2 0x22c416389069163 0x243e29782389163) (w 0x201429d854f1176 0x48c35949119016 0x7440e780a10247 0x1f94158844b003e)) (q (w 0x22a406782b5052e 0x107c2d887851132 0x14342968377094a 0x15dc2ba83cf094a) (w 0x153c48747e58aa6 0xafc48880a70fca 0x4e429d88ef0656 0x118c232846100be)))) (q (q (q (w 0x22c4402818705f2 0x166c2d844638732 0x21fc28647e5883e 0xbe42d888eb0aaa) (w 0x202c19582c7083e 0x22c415a846108ca 0x154c42d8462858f 0x14ec16385a30fca)) (q (w 0x22c419782f908ca 0x1cc41fd8740858f 0xd8c103853685f3 0x23c4163889488c7) (w 0x1442163c3ad00be 0xed416645b18b52 0x9a41338536876b 0xbb4409864884cf))) (q (q (w 0x15a42cd42698822 0x1f9628b83808823 0xa021dac32f0769 0x166213ec27d037a) (w 0xa0614b8897076a 0x17c14083b30f65 0x1d842df87968503 0x5ac15a83a50d46)) (q (w 0x1eb21d9c399058e 0x201639983b583d6 0xb3416a83af0a22 0x60c44b8599065e) (w 0x17c14b853b0766 0xb56163846508c2 0xb541d7c3a50f65 0x14ec23282c70502))))))) (q (q (q (q (q (q (w 0xb5612285508503 0xece22683110895 0x1e1a1d7c2c7075d 0xebc2d282c7057e) (w 0x36c37142818502 0xa061408906875f 0x10ea230c2890dc5 0x202e10985a58a3a)) (q (w 0x204e00d801701f5 0xe1442dc51b08b1 0x225e269858c912b 0x14ec23a843108d9) (w 0x3c00680fa9163 0x23be27781c491d7 0x234e0ff88d311ad 0x1842483c42f08b5))) (q (q (w 0x243e31986118cd2 0x6f41008167043d 0x17402f823a9223 0x245619884f49227) (w 0x117248bc4d90bbd 0xa5c41b49198a36 0x246e2188468906f 0x116a48ec5350471)) (q (w 0x314111491f89a6 0x248e2aa858c9243 0x11c2492c4a70ae9 0x11b2493c4d1056a) (w 0x24641c24929856a 0x24ae14e843c9233 0x164a496c4bb0b01 0x14cc10f492f8a56)))) (q (q (q (w 0x24ce29f846c9263 0x2a49ac5330445 0x14fc23445c78b8e 0x24e62aa8572926f) (w 0x8ea49dc54508d9 0x13840c6493d8312 0x150c2c9823709d2 0x250609f8222927f)) (q (w 0x164a4a1c1630445 0x76c11b494589a2 0x150c2b08593128f 0x252e291823c9293) (w 0x8d246ac8d50445 0x7a4343494d82d6 0x11724a7c1eb0d0f 0x150c11e4951885e))) (q (q (w 0x7fc4a4887a92a7 0x255e02d823692ab 0x256625e82a30891 0x16642ca84e91131) (w 0x25762a9859492b7 0x221617688850c25 0x257e2bf852b089d 0x165e2cb85230b31)) (q (w 0x82202bc0571209 0x128c2b642098276 0xb4614b82d08adb 0xb3a279c49f09e5) (w 0xa6c21942cf852e 0xb3614b82cc8867 0x62a159c2950565 0x4e40c6418b8272))))) (q (q (q (q (w 0x13d624f84f4831b 0x1332265c49d0995 0x127426744cd893a 0x59e09b8166899f) (w 0x5a20b2c13702c9 0x14f446c4169826e 0xb5629e82d48b33 0x5d246cc49f1229)) (q (w 0x4c40bc41758262 0x5de098817682f3 0x53a0fec13303f9 0x4bc0a8414f825e) (w 0x214e039885282a3 0x224a469c24511a5 0x70c48848938a8e 0x2416293891c8387))) (q (q (w 0x20ba1b7c49d06dd 0x170c005482f83e6 0x16ee2dd800a8b87 0x6da005c5c10015) (w 0x17dc0db45c18bea 0x6de2fd81b68beb 0xbb20fec60503f9 0x189c17645f78c4a)) (q (w 0x181631582ec8bf7 0xbb2312c62d05d9 0x18f41ae42ed8c5e 0xd7631d835c8c4f) (w 0x157a315c66b0abd 0x199c2f5455f8cda 0x186e333861a8bd7 0x1702316c6670cb1)))) (q (q (q (w 0x199c2fb45c18cce 0xd76333835c8bef 0x19422f1c6690bc5 0x19a42dd462f8cd2) (w 0x17d633485f48b77 0x173a2fdc6690bf5 0x19942f245cf8cca 0x17be33285ee8bcb)) (q (w 0x187a309c6650c25 0x19940fe461f8cca 0x174632f85d083fb 0x18da30ac65f0c29) (w 0x197c00546378cbe 0x6de32f81b68017 0x185a302c65f0c09 0x193431046178c9a))) (q (q (w 0x18e632686388c43 0x170a31dc64d0c89 0x193431245c38c9a 0x182e306860a8c4b) (w 0x17ca2f4c60d0bd1 0x18342e945f38c1a 0x175630685d48ba7 0x7a306c77b003d)) (q (w 0xa6400f42f585ea 0xa5614a801e8533 0x7a31ec6ff003d 0xa6c00f4297852e) (w 0xbc6178801e8537 0x7a17dc2fb003d 0x1ddc00f46458e5a 0x19463b8801e8c9b)))))) (q (q (q (q (q (w 0x7a32cc781003d 0x1df400f465f8f06 0x199e3b9801e8ccb 0x7a334c75b003d) (w 0x1a7400f466b8ef2 0x1a763ba801e8cdb 0x7a37fc745003d 0x1afc00f467d8cfa)) (q (w 0x7600e82fc803f 0xbf235fc70105f9 0x6417e40138026 0xbf638c86be8033) (w 0x10ca306c7190c19 0x4b431e4433827a 0xa6e09e829a8c7b 0x1932322c6f50c89))) (q (q (w 0x1c14328464d8e22 0x196639186588ca3 0x199232fc7270cbd 0x1c2433346658e3a) (w 0x19a637e86688ccf 0x19b2335c7150cd5 0x1c3434e466d8d2a 0x1afe37c86fe8d3b)) (q (w 0x7a33bc6770cf9 0x1474109401f8d6e 0x1ade0a3880a8cfb 0x1bfe0a3883d041d) (w 0x1c060fb81f510ed 0x1c6610a8211028a 0x4c00c801d0efd 0x3c43bf472d8f9a)))) (q (q (q (w 0x151c236474581e6 0x160a3b8c1830eb7 0x1dd6265877383aa 0x15a446a827f0441) (w 0xc242ef427f8a5e 0x1dde21d843d0396 0x18923bcc5610b29 0x88a3bdc40b080e)) (q (w 0x60414c477d82b2 0x1dd42bf478190a2 0x1b7c144875c8eeb 0x1f3614e84388f07) (w 0x202e07980f10c89 0xdda41ec3ed0b0d 0xec10f4851853a 0x70e0e1820110ef))) (q (q (w 0x244621d85150ae5 0x87c18a81d30995 0x148c29485810b06 0x8040e18220922b) (w 0x2476069889c8387 0x258619c833d05d9 0x258e4b0855b0b19 0x41a4b2c4a909f9)) (q (w 0x5bc4834967815e 0x25ae1fb842292d3 0x25b6077800b0bb9 0x1de24b7c3f50845) (w 0x34408049718a82 0x25d62b2858292e7 0x25ba005c00b0bb1 0x52414f496f87a6))))) (q (q (q (q (w 0xaca4bbc4390876 0xe5c36f4979807a 0x25e6188897892f7 0x160a4bec16f08b9) (w 0xa34376497f862a 0x260e05485c29303 0x261621784d308b1 0x4120b6c16d0459)) (q (w 0x1c3a4c3c06501ae 0x262609781350876 0x41248ec0dd1239 0x129c21c498b832a) (w 0x263e1cb8792931b 0x166a4c8c5590aed 0xe5c3c449938a82 0x265e0538106932b))) (q (q (w 0x89c11281ff04a9 0x41402581989333 0x193c25b499b80ca 0x72c182899d8bee) (w 0x26860348198933f 0x10fa4cec1cb1339 0x17dc31849a3805a 0x72c25b49a58686)) (q (w 0xa7c2e38618934f 0x21ca4d5c02d1353 0x1dbc2a284e10b3e 0x8b24d6c7690eca) (w 0x41a4d7c105032a 0x1a421f89b1805a 0x34c06e85bb0292 0x26244bb851d135e)))) (q (q (q (w 0x18cc308862f134e 0x61c43d49b38686 0x26de20186de936b 0x26e612d81fd1191) (w 0x4e43e889b50f91 0x127c0ed887a936b 0x167c4b849bb8272 0x26dc3c78795137b)) (q (w 0x108c1f881eb072e 0x26fe28e845c936f 0x15e24c7c9b7131d 0x23342b949b78966) (w 0xd0a4e0c4b10602 0xc7c2fe89c38c72 0x27164c884271382 0x10f414f890f0685))) (q (q (w 0x2714002812f026a 0x109c4e0831f136e 0x10de21b8520921f 0x243a005c00b0171) (w 0x108c4c781eb03d2 0x263e4d6876c921f 0x10ea4d6c04d08b9 0xca422c49b7885e)) (q (w 0x186414f49c7864a 0x26c603489b09393 0x41c08280930b8d 0x26b24e5c1970292) (w 0xc0414f49ad8096 0x11f4161893a939b 0x24ee3eb87950f92 0x268a4e7c42f0871)))))))) (q (q (q (q (q (q (q (w 0x272c4d049a38292 0x268632786570b6e 0xba617582e90685 0x272e183830b087d) (w 0x190c4e8c0a907b9 0x274e3148605113a 0x2756112852f0b05 0x2e24ebc30b1339)) (q (w 0x177c0db83d70bb2 0x4140838093050e 0x78410581970292 0x177a4ecc3ff0776) (w 0x26244ec89cb050e 0x7ac1dd83ff13ae 0x195a4ebc1e1121e 0x2e24ecc9a70bfe))) (q (q (w 0x14542c649db87a6 0x276c2ef832112ee 0x6dc2ff85d90c32 0x41c049828713b2) (w 0x4bc0cb8149020a 0x109418181e10416 0x276e14389d892ef 0x10ec4db85151171)) (q (w 0x276421d49db93b6 0xc842c682870a2a 0xa7a4edc30313b6 0x269c32a89dd8c2e) (w 0x1409a8989087a 0x1094181897713b6 0x78448781eb13ae 0x10944bb89da93af)))) (q (q (q (w 0x274c4b985c692ef 0x9a61dd826905da 0x2a4309864107b9 0x10f2320c9ab053e) (w 0x40428e81f91356 0x25ce4e5899b135e 0x11f44d7c3510a19 0x1a2c3e3879309c2)) (q (w 0x119a4edc7d50fba 0x138423e89df8586 0x278e2cf86ea93c3 0x1da24f2c42f1359) (w 0x26d24f3c76f0b3e 0x15240ff823f13c6 0xdda4f3c99913ce 0x26ec47349e986be))) (q (q (w 0x7fc4ea823f136a 0x279436d85490dde 0x1bba4f5c0cf12da 0x33c4b689e513ce) (w 0x23224f3c093014e 0x261e4c3889d050a 0x3f44c389e713d5 0x243c1e781eb031e)) (q (w 0x52409f81e113ae 0x4140838093014e 0x272c13449e7832e 0xa7c4d3843e84d3) (w 0xd0c31986110c5e 0x266c13484250c23 0x18be08280691396 0x19544d0863b13a1))))) (q (q (q (q (w 0xbac320843f134e 0x40403481950c5e 0x18be4e5899b020a 0x5e2308c9cb0c21) (w 0x195c2f689a7136e 0x41c04985c70b76 0x184421246338332 0xd44172426984d2)) (q (w 0x1f24346847d0586 0xf72308c7d70f2a 0x175431d8081022a 0x2064d386570caa) (w 0x10fc14e89e30c21 0x17564e580818102 0x1294233842d0875 0x276c270847d0586))) (q (q (w 0x1f543ee87c70f26 0x17564c785490baa 0x14ac2b089b51275 0x1842320c5870afe) (w 0x129421f829d12e2 0x263c2ea86ef0c82 0xc944b6809912a2 0xbac1e783f10802)) (q (w 0x24ee4c3896c8bab 0x2064e580810ddd 0x160c47389bb047d 0x10fc14e86110ac2) (w 0x2043778641094a 0x26436d854903fe 0xc744a8893b01a2 0x9a417585d5084a)))) (q (q (q (w 0x18cc030819501fe 0x272c4cd81e1079e 0x2060f4862f019e 0x10bc32785eb02f1) (w 0x66421f843d134e 0x272c04080691362 0x243c0f589e71336 0xa0c464408193ae)) (q (w 0x34c06e8099913a 0x7840cb8149020a 0x269c4d4843e84d3 0x17564e585c70cae) (w 0xbac1dd89b30849 0x269c32a863b07ba 0x26c4083843f015e 0x18bc06985d500d2))) (q (q (w 0x204134899b1396 0x7a44eb890f03d6 0x1584252857e8103 0x1c9438d89890b3e) (w 0x7ac4eb80810e42 0x1632040c90f079e 0x9a61ff84250642 0x2142175c4b30ae9)) (q (w 0x1ad421e835f0192 0x10da2eac12f026a 0x23342ba44378ae2 0x18460c3826c8ae3) (w 0x17042b8825b086d 0xf642ea83d5053e 0x17641ae8615079e 0x41c04980b90bae)))))) (q (q (q (q (q (w 0x7240cb8149020a 0x2e61ec83d10416 0xa521aec0930015 0x3444bd45d9807a) (w 0xf3c1ec85d51276 0xa1407746159336 0x17b42f885f50b8a 0x66421e842f02f2)) (q (w 0x185400180691362 0x266c1e783d90baa 0x1094191812681df 0x25ec14285df0802) (w 0x404034800b012a 0xf5410580ef020a 0xf3c1ec85d507a2 0x78404c40959336))) (q (q (w 0x8ac0cc409981a6 0x2544b9809900d2 0xf642ea81e11336 0x243c04080b9079e) (w 0x12cc44382ea8103 0x2060408994812b 0x238a04cc4c302cd 0xac0cc40b980ca)) (q (w 0x7400c864c81df 0x72c2bc422b8026 0x166c27085b48647 0xe5c3ca45c58b2a) (w 0x185606586588bab 0x18be1af80c906ed 0x8b22ecc1370bb1 0x139c439463381b2)))) (q (q (q (w 0x9d426188208c83 0x23360e181c48d6b 0x12d2471c59f1029 0x136a487c6250caa) (w 0x3f41db493b8cc6 0xdda4b6c081083e 0x1f36298842d0f9a 0x10ec4b8c5150ae9)) (q (w 0x1d7a4c3c19712e7 0x4fc06e89990c22 0x41c0cc89a306ba 0x11a40b58987020a) (w 0x138428684a50f9a 0x63c10580fd08fa 0x32438387090f3a 0x7a434083510d86))) (q (q (w 0x26ac0a4843c8c23 0x41c4d6809306ba 0x22121aec42f020a 0x2544483829f064e) (w 0x1a40cb8195087a 0x18443cd842f06ba 0x11a20cac7070416 0x6521aec47d09c2)) (q (w 0x6561ec83d507a2 0x167c43d84e911cd 0x1e740ca87a311c6 0x197426e41958e12) (w 0x254419382bb0c3e 0x1d7c05c816f12d2 0x162429f85430f36 0x21cc274887a8c23))))) (q (q (q (q (w 0x271232ec8e30b3e 0x1f3621181e903c2 0x108c1f8865d0f46 0x1e743cf8611032a) (w 0x17f20cac7070e12 0x1894143865d83c2 0xf541e88269110b 0x7844bb49878aaa)) (q (w 0x32413b899892ef 0x272c361813f131f 0xffc442499587ae 0x26544c389770776) (w 0x63c07e89870f46 0x61c23448858e0e 0x266443d897789ca 0x29c3af854708fa))) (q (q (w 0x10bc083828b0f36 0x10e409f8197085a 0x267c4d28301087e 0xfd43fa87a303d2) (w 0x22142118427063e 0x63c07e81950f4a 0x1c243ce81eb0f3e 0x6564b680810f32)) (q (w 0x1de23e6c7070f99 0x1f343d186110b3e 0x108c1f881eb0f3e 0x2043cc8195079e) (w 0x15f42bd85128c23 0x1e6c053847d1332 0x4fc0cb842f020e 0x2694180843f0872)))) (q (q (q (w 0x3f40f4899f0f0a 0xcdc18f879f031e 0xf3c21183f5084e 0x18443d287f50f46) (w 0x1e640f58195079e 0x6433340818102 0x6563ce801d0026 0xa4a2bdc0870115)) (q (w 0x14ac2cd46098c12 0x1f3643d88cc8c23 0x10f2442c0d90201 0xfa439648cd885e) (w 0x25a4193845c92db 0x16324c3c16f085e 0x76c0e2499589a2 0x14ac2b2846d08ce))) (q (q (w 0x26662c385830986 0x59a4cdc3990101 0x234e12288bf11a6 0x108a4cfc4e508dd) (w 0x642ec49a18806 0x26a61ec8422934f 0x18924d9c0130565 0x20821ffc3ff07ea)) (q (w 0xcfc21349b58b3a 0x4ec09b821e9377 0x324065801e938b 0x7400c866493a3) (w 0xc0421c49d78f96 0x278e2ab857293b7 0x62a4e8c0bf13a1 0x62e236846703b6))))))) (q (q (q (q (q (q (w 0x882219c4a10865 0x25fc4da487790ee 0x279e1e3856c92ff 0x1fca4f5c191120d) (w 0x234a4f6c4c107d2 0x882469c24512aa 0x1e124f7c0c904da 0x266e04083a91336)) (q (w 0x234c2c081d311ad 0x9142ce856112aa 0x27c606c86e091a7 0x160443b8099043d) (w 0xaca04cc5230a52 0x271c21245818622 0x27ce02782ba938f 0x8b24fac0610355))) (q (q (w 0x23242e1891d02e6 0xc7422c49f78bfa 0x271e4e383218642 0x8da4fcc1f10a41) (w 0x100421249fb82f6 0x27f625285788803 0x27824ffc1cd029d 0x134422d49e18a82)) (q (w 0x119c14084689403 0x442140c5390b12 0xff421141118142 0x28161fe86d69407) (w 0xb42503c44706ed 0x150c4734a09865e 0x28362d5857e9417 0x15fa507c3f10701)))) (q (q (q (w 0x151c49e4a118976 0x284e2538570927b 0x245250ac341084d 0x23540b340998132) (w 0xd841bb49158446 0x28661f88594942f 0x154250dc53b0aa1 0x11a250ec53b08f6)) (q (w 0x1092163c467058e 0x10c42254a1f87fa 0x288e24285509443 0x10c42244a258b46) (w 0x6244584a2788ea 0x14f44ab85989453 0x16a4511495783fe 0x63602d818c9447))) (q (q (w 0x14ec23a8431058d 0x12ec3ff8a229457 0x28b6217898c8fff 0x2262517c5390ef1) (w 0x251e2cb8595128e 0x28c61e883f30845 0x1762519c4310a6d 0x28d611382210406)) (q (w 0xdda51bc0b10201 0xafc2334a35946a 0x28ee29f84ed1473 0x28f629f84e10b21) (w 0x233251fc54513bd 0x74c0b24a41828e 0x29161f685849487 0x28ba523c2a508a1))))) (q (q (q (q (w 0x134422c4a498b3a 0x293618884ca9497 0x592527c4bb0895 0x85c2254a518992) (w 0x2956152844894a7 0x24ca52bc0a70421 0x24ce1628431030a 0x11320ebc1d70999)) (q (w 0x159c1e64a598862 0xb0c2374a5b8826 0x7542664a5d8a8a 0x29861e7842694bf) (w 0x1122531c4eb0a15 0x14c4532c44d1486 0x29a62a4823e94cf 0x158425d859f0afd))) (q (q (w 0x29b62d4855094d7 0x29be1f285a10fe5 0x8ea538c1830475 0x11ec5364a738a66) (w 0x190620b864094eb 0x59253bc5ef02f1 0x9041104a7983a2 0x9040ad888894f7)) (q (w 0x29fe1ba844c94fb 0x2a0624180790359 0x142a541c7f10459 0x2a162c3888d09ca) (w 0x8da543c17f035d 0x14fc2334a898a8e 0x2a362a388909517 0x2a3e270853f08dd)))) (q (q (q (w 0x73c548c03d02c9 0x14ac2258a938892 0x16a425d88310afe 0x2a5e0ba845c952b) (w 0x88a54cc4310ee1 0x2a6e0ff82450192 0x4c00c801d0cd9 0x4c4eb4a9d8d52)) (q (w 0x1c0410849d78f96 0x2a6623c8a988e03 0x1794075816d02a1 0x2a7e2fe88c90b86) (w 0x13ca550c1cd0af1 0x83a0eec1dd066a 0x13c1c243359542 0xaf2550c0eb045a))) (q (q (w 0x4cc1074aa3863a 0x1c0a37bc6f7025e 0x30c4a14aa58752 0x7fc07980f10c7a) (w 0x16e621985b8954f 0x47e046811f0115 0x1c6c48fc91f0e25 0x4d4098848708ee)) (q (w 0xd6415d4aa98e06 0x116c22e84d90bee 0x183c23e861b0e26 0x12c4253829f0e36) (w 0x14843878989087a 0x1409981311552 0x155409a812f0012 0x1366065877c8013)))))) (q (q (q (q (q (w 0x1c0a30dc0f91069 0x67c11b40098012 0x9042a181ff0446 0x60445d823a833f) (w 0x31405f86930c7a 0x90441ac19f014e 0x24392854303fe 0x183c31684dc9557)) (q (w 0x2544483829f056e 0x2624389843d0962 0x1c6c243847d0e1e 0x14098870303d6) (w 0x1c0a002c135025e 0x14316c707072e 0x2aae0048aab0de6 0x1bcc1cb80050e0d))) (q (q (w 0x1c9455580cb033e 0x247a002c7030012 0x1c0a004c7030906 0x4c4004419f8926) (w 0x20d2004c71b026a 0x7fc12084d90a86 0x20d40048724906b 0xa343694009833e)) (q (w 0x1ad449687cc833f 0x4b42cf89551292 0x1ad62b081ff0e2e 0x2ec31e80f312a5) (w 0x90c0ff88770442 0x8dc0c384948177 0x2ec43d8953154e 0x67c39285430d6a)))) (q (q (q (w 0x1c5c09686930486 0x143908aa503fe 0x280438940bb8012 0x1c6c2cf847d1416) (w 0x4d4098870303d6 0x2437980050e42 0x18e44e38342892b 0x12dc23e86550e26)) (q (w 0x4d40f584250e36 0x66403587030366 0xfec184812f0262 0x1c3c040843d0876) (w 0x2ec24a87251552 0x4d409780090de6 0x143a040c005154a 0x11f425287131402))) (q (q (w 0x2aa438787030876 0x2ee09a812f0262 0x116c0d9c4d11415 0x16ac05d87130e4a) (w 0x1c0c38d834f08fa 0x1c8409a813103d6 0x16040870b000a 0x1600280090de5)) (q (w 0x2607980f10c79 0xec419b88430e15 0x1c0c15a807f05ca 0x4c421e845d053a) (w 0x1c940028135025e 0x1c4c2a487070a86 0x31453e870f0a8e 0x24061877c8103))))) (q (q (q (q (w 0x20411e824103fe 0x136431e40098482 0x8ec0c080bf0103 0x20205dc24103fe) (w 0x2ec04e823700b6 0x1c9205dc24103fe 0x2ec2a1819f833e 0x125649583768177)) (q (w 0x16c0c185b901f5 0x4b44148839046e 0x2ec53e824103fe 0xa34392854306f2) (w 0x7fc11080090da6 0x150c4fd80bb0482 0x7fc369828d0e4a 0x3dc04040098482))) (q (q (w 0x7fc2a482410c36 0x136202dc0090e0e 0x8f2040c24103fe 0x24383854900b6) (w 0xfc41c140098482 0x2ee0c3891a80b7 0x1c0a2dcc3570a41 0x129421d4639935e)) (q (w 0x2ec286870f0c7b 0x1c6c33a84e506a2 0x4bc0f581e90e06 0x19563898547026a) (w 0x12944db82a50e1d 0x19d41a8850d05ca 0x18415a84d10e36 0x117422d81eb03d2)))) (q (q (q (w 0x4d409781310332 0x1bcc00287030d6b 0x1bcc00286550012 0xf3c46246558012) (w 0xe8c385477d8892 0x1c942aa858d07f6 0x8f23e6c4d109c2 0x12ec38748298486)) (q (w 0x12941d889b70b5e 0x19d41a885110a1a 0x1344269871b03d2 0x1c94389845b0e06) (w 0x4d441485430a8e 0x4bc0988aa5000a 0x18e21d8c0090de6 0x4d4098845b09a2))) (q (q (w 0xcdc50f870a8c73 0x1384285850d0b4e 0x19d439286390e26 0x7ac0f4828d0e36) (w 0x1b4c383843b094a 0xec455380f50e1e 0x1409a812f0486 0xe0a1d8c0090de6)) (q (w 0x13840cf4639903e 0x1c6c38983510a1a 0x1c0c00281eb0d6a 0xec4349806b0cea) (w 0x1bcc09781310332 0x22642d7419f8012 0x4b41ab83a30a6e 0xfc420887248e0f))))))))) (q (q (q (q (q (q (q (q (w 0x1c1c29083810aaa 0x1f342888467056a 0x12ec21881c50e42 0xd442a38989097e) (w 0x7ac35a871b0e26 0x4b4099819f094a 0x140ff81350e2e 0x1ac33a87030caa)) (q (w 0x2a940cc83b10d26 0x24379812f0262 0x1ac08340058c5a 0x4b61f2857e8013) (w 0x4be270853f11cd 0x1437d82890da5 0x4c621889de800b 0x225a099c6050c4d))) (q (q (w 0x163209ac55507f6 0x267a0cfc55507f6 0xcc416643b182fe 0x1437b441188d2) (w 0x189e1528376800b 0x18b60c282c508d9 0x2a0a32ac30f0891 0x1384140467581c2)) (q (w 0x1ad61fd84228d27 0x21aa369c30307b9 0x1bce134831d0a2e 0x18e205dc5470175) (w 0x33c2998387124e 0x1bde2a38235046e 0x11ec34946fb87f6 0x1c0e218881c8d27)))) (q (q (q (w 0x255a0ebc31703ad 0x167c0974707848a 0xb1e29d82c6825f 0x186a385c5a90ffd) (w 0x11fc543461b8a92 0xec623f83b08e1f 0x9fa381c4790e05 0x15844bf427f8ac2)) (q (w 0x2560e480948e27 0x171238bc543128d 0x11fc54245c58a7e 0x11ac292846e8e37) (w 0x11be29c8a2488d7 0x2a52389c59d0e25 0xc0c4e04721890a 0x1cf403e86888e4b))) (q (q (w 0x1405789828f9b 0x27542968a068fff 0x9dc1f685830b0e 0x744d3481d8192) (w 0xb6428884eb103f 0x59c26582b3034a 0x8840e2803d0622 0x158c09b81d306ee)) (q (w 0x128c296852f0aca 0x9dc41f89d50b0e 0xa7a0d2c3ed0192 0x84a41ac6290c26) (w 0x1940cc483f829a 0x9242a8491b82e2 0x5bc541491f8a7a 0xd6c06a8384924f))))) (q (q (q (q (w 0x251e248891e9257 0x14da115c7b70455 0x25fe2b089578a86 0x260e26182750b0d) (w 0x26aa4c4c04702e9 0x1408381050126 0x269e06a8382933f 0x17dc2db83f306b2)) (q (w 0x26be002829f0c1e 0x27062fd8649081d 0x275641b82d306ed 0x277e07281f90459) (w 0x1e92500c2b306ed 0x1bc2503c40307fa 0x281e50386e107f6 0x11aa512c3d90af1))) (q (q (w 0x129c4db4a8589de 0x19c41ec868a950f 0x2a561fe86e88ce3 0x2492552ca070845) (w 0x10fa443c4a7110e 0x127c4774aa7894e 0x1e3a477c53f08e2 0x73425b4aa98682)) (q (w 0x12de28d843d0872 0x177a53dc1ff14f5 0x10f421d83090956 0x10142c64aab800a) (w 0x103431c4aad8ab6 0x101c1c14aaf81b6 0x188c15e440781b6 0x101420485de9563)))) (q (q (q (w 0x14c41bb4ab3800a 0x10941818422956b 0x22e600288b8956f 0x1c6248bc005122d) (w 0x143bb4719800a 0x16de00285b68eef 0x171a2ddc0050b75 0x1444e45c7800a)) (q (w 0x170e00285c2913b 0x17fa2fec0050bf9 0x1446445ff800a 0x170600285c09193) (w 0x6da2fac0050be9 0x142ef41b7800a 0x26e600289b88bbf 0x26aa32ec0050cb9))) (q (q (w 0x144e949ab800a 0x2e002800a93a7 0x24724ecc00513b1 0x144fb491d800a) (w 0x1c06002870093ef 0x251a002c005153d 0x17c40bb49478b52 0x18143214a9f8b86)) (q (w 0x4c2321c6d30c0b 0x170c2fe413188ee 0x170c2f881749573 0x2af60f185de9577) (w 0x74c2864abf934a 0x1b42db85ca9583 0x5442e185e69587 0x23242f78174958b)))))) (q (q (q (q (q (w 0x4c00c869c958f 0xbb2564c7ab003a 0xa0c32e4acb8b8e 0x8b428e845a959b) (w 0x6bc01981a8959f 0x230e09c88c295a3 0xac5624ad388d6 0x209a56ac20f0422)) (q (w 0x70413d48278b76 0x52c1074ad78372 0x2b6e12088be95b3 0x2b761fc83f30c51) (w 0x30e06182431285 0x1362538c54714e1 0x32c1bb44d98482 0x15602a82cc95bf))) (q (q (w 0xaf2570c47308d1 0x1ba2571c6290c3e 0x127452a44038806 0x2abc3744a558942) (w 0x12bc2ef4aaf89a6 0x2b960b788a0895f 0x12740964ae781c2 0x2ac4d5412d8946)) (q (w 0x8dc0c6823895d3 0x2bae2468a54831b 0x14fc2c94aed8f1a 0x2bc620686e895df) (w 0x237a558c5c71561 0x11c446fc23f056a 0x147c46e4af38a8e 0x16fc3b34af5845a)))) (q (q (q (w 0x119c0b58183056a 0x128451f879d08d2 0x128c2bf4a3f893e 0x2a442244af7893a) (w 0xac401f4a918896 0x3941c14af98106 0x2bee14686e881cb 0x24860ff82431241)) (q (w 0x166a57ec8ad0dd1 0x128c14587d10a7e 0xa243744aff893e 0x2bec3e84b018ece) (w 0x2c0e1ca879c95f7 0x2462582c0cf047d 0x1e7248cc2b901d6 0x17944644b07872e))) (q (q (w 0x16420a7c14f1613 0x17fc3314b0b8a86 0x2c3e09f820e961b 0x129c588c147136d) (w 0x2c562aa85749627 0x177a4d7c02f135d 0x2a542124b1783ca 0x245e1e889169633)) (q (w 0x177a58dc13f0429 0x27da58ec4ab0952 0x142a58fc0b30156 0x127424f850f05be) (w 0x247648e88c885bf 0x83a590c03b02c9 0x33c1c14b2383ea 0x2c9e1bc83b6964b))))) (q (q (q (q (w 0x2bf63a88afd1335 0x2a5a594c5c10c9d 0x10bc4f2837f01c2 0x10e405589fe9657) (w 0x18c14f85c7087a 0x2cac0828101004a 0x17c430983970f3a 0x189417686290bce)) (q (w 0x29543db842f138e 0x109c21283d107aa 0x14fc51f45e78f1a 0x16bc34285e70f82) (w 0xcdc1a783510f56 0x127c0c784930a1a 0x1e3447f856f093a 0xe5c58c879c869f))) (q (q (w 0x267c52045e78f1a 0x1edc57e810513ca 0x155c1e885768c27 0x184c03589a513ff) (w 0x1edc2178725138e 0x179c19b850d090e 0x1e343e5849d093e 0x1e7419b8b188bcf)) (q (w 0x1f0423e89e10a1a 0x127c20f85af0bce 0x23fc2b784a1093a 0x1f2c1a787390f1a) (w 0x5c415c8950869f 0x1eac2d38afa82e3 0xd3e35487cb069e 0x1e3216fc2df0f19)))) (q (q (q (w 0xd3c16f44a18926 0x167c57d42df8f96 0xd3e3e582df0f9e 0x1ce41a981e90d09) (w 0x127424f834f0a1e 0xf3c57b43538f96 0xcdc1a987ab084e 0x127424f834f0a1e)) (q (w 0xd3e16f87cf0f96 0x2c1a1a9c3970f19 0x143419b842507f6 0x127424f878d0926) (w 0x16ac3d5859f0fa2 0x142a2f3c7cb0f9e 0xb7c1a785e70942 0xb7e24e849f0f96))) (q (q (w 0x170a1a7c16b046d 0x258224ec10700d2 0xd6c44e44a18bfe 0x155c1dd85728bcf) (w 0x10941e889608c27 0xd4c3ce46858846 0x35406f85c686a7 0x27862ac85748f97)) (q (w 0x1ce616f81eb0e71 0x227252ac0250015 0x404024835b004a 0x36c46483870706) (w 0x1aa437488ad050a 0x28fa374c2df03ca 0xe543d54a3f8906 0x1ba6374879d15ef))))))) (q (q (q (q (q (q (w 0x151c57dca3f0f19 0x1f0257ec6a90e72 0xb7c3548afd155e 0x1aa457d8738955f) (w 0x25840e584fc95f7 0x13c56381750be6 0x156c2ae845b08b2 0x1f0444b84d30a2a)) (q (w 0x2abc3ce854915f6 0x1ba41148739031e 0x13c4d7455d85be 0x10bc483843908b2) (w 0x13ec57587b7136e 0xce455b879d09f2 0x1aa4212878d0e72 0x1f041cb86e905be))) (q (q (w 0x1f442a1878d147e 0x2c0435487390aba 0x1ba62da85928abb 0x127c25185a11615) (w 0xc0c18584fc935f 0x162c14381e51566 0x1f4251fc55d05be 0x15741f889af15e2)) (q (w 0x1f424d7c7ab0f9e 0x1d9c09685a10516 0x2c0c3d587cf135e 0x11c57a412d8f56) (w 0x15723d5c0e10092 0xd4c09687cf952a 0x1edc09f8886825b 0x9040ff8a7d0446)))) (q (q (q (w 0xd4e16f812d0e72 0x20ea4d7c5f50bd9 0x2fc080860d019e 0x7fc1a984d9014e) (w 0xd4e39c86a90482 0x184c2538aed0f6d 0xb7c096855d0e72 0xc94194889489b3)) (q (w 0xa2457f89c10f82 0x78c036432987e2 0x192432585f50ba2 0xa0c19482e7081e) (w 0x943d584d90512 0x3841458101020a 0x1ce40c783530ece 0x1e743a886a90aba))) (q (q (w 0x4b451f87f48653 0x13662a1859a86a7 0x127c25183530fa2 0xd4e3ce855d07e2) (w 0x1841298b0f034d 0x384116810502d6 0x82c1a9876703e6 0x1ce4354879d0652)) (q (w 0x5da194caf711fe 0x100c2ae4353935e 0x1f3c19444038652 0x15042da85908ba3) (w 0x100c3e885d10f3a 0xfc427b849f0946 0xca420f856f0aba 0x4b647f82df025a))))) (q (q (q (q (w 0x4b216fc2870bf9 0x116a096c78d0756 0xca626988970a2a 0x26ea201c3f30bbd) (w 0xa0c464449f87aa 0x16dc2eb80b68947 0x16460b989188abb 0x40e03280df0205)) (q (w 0xe122e8c0db0201 0x1f2c2e3860d8572 0x254419384dc8c27 0x1aa61df85208c97) (w 0x10241c083271245 0x5e60bc81988e73 0x14823a8c04f0331 0xa2c207476788ae))) (q (q (w 0x103e19285bb0c92 0x1e52324c14b0429 0x104c54e478d904a 0x1ede53b88c88f3b) (w 0x11b23e0c94d0651 0x148c11c47cf8312 0x3be01280ee8fa3 0x13f241dc47d151d)) (q (w 0x246618e88ff864e 0x2a2a4a6c1410429 0x254623984e10862 0x11424d7c543047d) (w 0x23224ddc4bb090e 0x15f42274a3f850a 0x2a5628c857294ef 0x1d343ab8a6b0ea5)))) (q (q (q (w 0x150c3bc4aaf8eb2 0x2ace2b08a110ed2 0x2bae2d0859f0f59 0x257a576c1f50cb9) (w 0x256a578c4bb1636 0x112409b81cf0a4a 0x24b425d84871376 0x1243a84af58ac2)) (q (w 0x12c02281988ea3 0x29e23a8c751070a 0x4e411b4a79806e 0x13845704af78276) (w 0x1122570c53f0862 0x11cc2244afb8a56 0x2bfe0b782bc95fb 0x71257ec43115f9))) (q (q (w 0x4b444041c5825a 0x224e09688929103 0x22321e5c12d0795 0x4b4136488d825a) (w 0x21e6096887884db 0x255243dc12d10f5 0x4b40094955825a 0x6609680188027)) (q (w 0x266200ec12d0039 0x4b44d94999825a 0x27be09689ee9367 0x1c6a469c12d11a5) (w 0x4b440f471b825a 0x2b4e0968ad2903f 0x19a2096c12d1185 0x1962461c013003a)))))) (q (q (q (q (q (w 0x643354b01803a 0x1442581c013003a 0x7cc5504b0789a2 0x55c25f844a9617) (w 0x12fc2284b0f8912 0x191258cc48902ae 0x29ea58dc013003a 0x20cc2cd4b2b92aa)) (q (w 0x2a5a596c52f0402 0x146410749ad935a 0x296623c8a58965f 0x2c0600980191601) (w 0x88a598cb2f0aed 0x2bd2599c13b026e 0x56c52c4af58b3e 0x16844468814966b))) (q (q (w 0x2cde0318104902b 0x2b6a59cc0db146d 0xccc20e4adb82b6 0x7a59dc77911ce) (w 0x2cf6009801d0032 0xb9259fc4ef11cd 0x2bac5084b41861e 0x2c6a5a1c5610f5a)) (q (w 0x644614b1b8032 0x2d160ff8a709187 0x2d1e53885330ee1 0x2d2633584830ee1) (w 0x20a25a5c1831511 0x2d2432848298a8e 0x29c438a4b498536 0x11fc5a34a718276)))) (q (q (q (w 0x122425d8afa968f 0x241c3534afb9422 0x7125a6c16b0306 0x10442364b4f83a6) (w 0xfa5a8c4810823 0x1bb201fc45103ae 0x37c2e141d787fa 0x1d163a2895296a7)) (q (w 0x11a246dc15711b5 0x5f40d74b5589ca 0x2d5e070810082fb 0x21ec2be84eb0a1d) (w 0x2d662d58a108afb 0x2d6e25d84890895 0x2d7622583110999 0x1de25afc89d15b9))) (q (q (w 0x6c25b0c2230a52 0x16744264b6382b6 0x54c0e2484d8a72 0x2d9611082270402) (w 0xfe45b3c2b7070d 0x12be25684ae96d3 0x11425b5c047153d 0x22b25b6c4bd0546)) (q (w 0xad41c04b6f80c2 0x2dce268846a96e3 0x2d425b3c40916cd 0x14942264b758306) (w 0x2de60c1823496ef 0x12d25bdc04708b9 0x227451f4b299652 0x2dd629e8b7496fb))))) (q (q (q (q (w 0x2dfe03082b505c9 0x2e0607880f30ca1 0x2e0e09b81390351 0x6ba5a8c53b16a1) (w 0xb5e0c1877105ae 0x2b2e15c82b71595 0x24ca5b9c2b516e5 0x2c240a84933891a)) (q (w 0x2e1614185fc9613 0x8521f3c3e71029 0x22344cc4815804e 0xae444a49998762) (w 0x22342c14b8781be 0x4dc5ad871c9713 0xe0c06787c09717 0x164c19987788f83))) (q (q (w 0x3a41c14b8d8ac2 0x25364a68718971f 0x11aa5c8c33913a5 0x73c0b24b9389c6) (w 0xaa40b1844c839f 0x2e5e2778468972b 0x2e66154815d14b1 0x1bb25cdc4bb0ec5)) (q (w 0x643284b9d81b6 0x23b25cfc01d0026 0xafc5c94ba181c2 0x7140968b969727) (w 0xa8c4454b978a7e 0x130e26181c49117 0x282a51cc4e31471 0x2e964468ba389d2)))) (q (q (q (w 0x282a0edc1db0a15 0x5ac5b944ff89fe 0x2dce12c865c8a17 0x282a510c4731441) (w 0x13cc4734ba789de 0x2eae1fe86ea9753 0x2ea25d6c0650209 0x2e343ce4ba9971a)) (q (w 0x42e094810a8f3b 0x83a5d7c4ef0175 0x15140984bb18282 0x30e0ff80c28263) (w 0x2db25a2c2411689 0x11f45c94b6d890e 0x19062d086409727 0x25da5c5c13d1715))) (q (q (w 0x11f451c49778a8e 0x27660e589d89473 0x2de2203c359080d 0x27145b24b798492) (w 0x2e962cf8ba496cb 0x2cb227fc50509fd 0x9045954b2d8a52 0xb5e24182d69657)) (q (w 0x26623e8c52f0fa1 0xb6c0be499988fe 0x71418882b305ba 0x74c0b389c50402) (w 0xddc2238a35001a 0x88429785850a6a 0x9dc064822707da 0x69640e81a482fb)))))))) (q (q (q (q (q (q (q (w 0x29d216dc13b1659 0x244c51444478a76 0x123e2478a6c903b 0x9142ce89490319) (w 0x21ea4e2c1ff0a7a 0x15942614a358272 0x130e44685830b0e 0x2d6a53ac2c105c9)) (q (w 0x14ac2c24b2d82b6 0x206e243881a96b7 0x2ece4128ba710f5 0x87c41081c3169d) (w 0x87e121894912aa 0x87a26fcb0d09bd 0x184172421f83fe 0x9bc0e14821820a))) (q (q (w 0x90c06187448387 0x11d427682808e8b 0x12c41342818862 0x412025c89508be) (w 0x212c3ca445f8f56 0x212e0f285fe904f 0x11b24a4c87b16c9 0x148c5aa4b0d96e2)) (q (w 0x149429982388a47 0x10c45498a20969f 0x11b4299823e9443 0x21ac1c182b5019e) (w 0x1b22549c3fb0a8e 0x7125b2c7c9174a 0x24da4bac87b12ea 0x4e409e872709c2)))) (q (q (q (w 0x1c3c02a8ad2926f 0xa6a02ac1c109ca 0x2b4e00c801d0026 0x2e5a5b8c52b0b05) (w 0x2a245dac533040a 0x6d456a4bb78306 0x2eee20989d69773 0x26925decaa30849)) (q (w 0x17443764bbf863a 0x2f0e0fb82129783 0x1ee25e2c0d50201 0x37c0804bc783d6) (w 0x2f2e2e886d69793 0x192410a814d0e01 0x2a8c1de83808c93 0xe0a5e6c6210c4a))) (q (q (w 0x2f341de8bcf81be 0x7ac3a94bd18c4a 0x2f5619c8bd097a7 0x1eba5ebcbd30e51) (w 0x7ac3e94bd98746 0x2f7650f869097b7 0x2f7e08381970429 0x2f7c5f0c5d10db1)) (q (w 0x15843b987f297bf 0x2f2e5ef8bca8ee7 0x10925efc35910d5 0xc9c5584be38de6) (w 0x2f9e146869097cb 0x4bc4384be98d62 0x177a438cbe90d2e 0xe1c31c8359064e))))) (q (q (q (q (w 0xfec1438ab70706 0x21c65e5887097d7 0x2f2e2d5859f0f65 0x1b025f6c3251561) (w 0xe8c36f4bef8746 0x2fce1d1875c97e3 0x2fd6218847710c1 0x1b5a5fbc0db0db1)) (q (w 0x75c2114bf981b6 0x247e240891e97f7 0x12045ba805d0ee1 0x2b440e9816896eb) (w 0x6dc3044ad18352 0x25b61ef896c8c13 0x4025fec8bb0469 0xfa459e48ed91da))) (q (q (w 0x4025ffc3ed07be 0x8440f88b05960a 0x4fc4fa81069803 0x27d65f08183042a) (w 0x6aa601c1e505bd 0x57443e4c0583a6 0x27d44384c078862 0x11ac3f688de93eb)) (q (w 0x2a4c28b858d09a2 0xf9a46fc54707f6 0x1b7a1f3c5a1174e 0x3545a94a938ba2) (w 0x2a4a41fc83f0202 0x27d64fa88710906 0x23b2604c0290879 0xe8c34f48ed93ea)))) (q (q (q (w 0x8fa605c8ed13eb 0x120c34f4c0d840a 0x842607c18311be 0x118c3364c1183ea) (w 0x151c2188c071266 0x1fc41084c138906 0x3056351869107fa 0x1a9434880e70c91)) (q (w 0x1ac42b0869f1826 0x302c3518c15181e 0x23b434c869b10e2 0x11c42998a8890e3) (w 0xe1c31c82b509a2 0x2a7a206c40d0a8e 0x142c31c48ed86b6 0x302e4518a830a17))) (q (q (w 0x2f86438885717c1 0xe0a607c5d10dc5 0x23b60708a8311da 0x302a60ac1c90429) (w 0x1e1a605c3fb01c2 0x21744384c178752 0x13c1c3487197c2 0x2e225f0c0eb045a)) (q (w 0x130c35e4b8987da 0x306609c818302fe 0x14bc2a9899515e5 0xd5c1c149958a56) (w 0x30761468bf09837 0x2ad424183571619 0x1dd418883b706ee 0x15fe1f6857f06f2)))))) (q (q (q (q (q (w 0x3074586c28d0dc5 0x6400e8294983f 0x308615882ab05fa 0xdda611c28d0dbd) (w 0x4c4d9801d0532 0x130a4d9c2fd0032 0x2f546014c25830e 0x1ad42128bd5956e)) (q (w 0x30a61fd86cb184f 0x265446f84790afd 0xfec20f85470306 0x15fc61387688aff) (w 0x15fe1fd84531852 0x2b424cac18311bd 0xfb438d8c190976 0x11fc37e86bd04a6))) (q (q (w 0x29c2bf847f132a 0x15fe60f88710162 0x109437583fb17a9 0xfec229828d0d6a) (w 0x2f561fd8c2695a3 0x78432e8b5317d5 0x30925a9c6b9050e 0x1bee37d8c198272)) (q (w 0xcdc1db847d0a21 0x1bf4261842509ca 0xde45a983ed0df6 0x95c56883fb083e) (w 0x2ac05980b10afe 0x26522bfcc1f10e2 0x1241c346fb88fe 0x162460e85b2932b)))) (q (q (q (w 0xac414a4ad18afe 0x2b442d58b0c8563 0x124558457f8afe 0xe1c31c832715a3) (w 0xfec05580b301fe 0x2a8c5ef86d281ff 0x37c3e586230c8e 0x2c9a07fc0ff020a)) (q (w 0x3fc35a4327883e 0x2c4229856f084a 0x21c42bf83fb0166 0x18e40328be481ff) (w 0x2eb22bfc105070e 0xa3436c4aa381be 0x3fe14580ff16a7 0x160a381410009))) (q (q (w 0x2a0c476804f1145 0x2c320a0c3fb01c2 0xea446548ed874a 0x18e415a84d108d6) (w 0x63c47683fb070e 0x2de436d46398902 0x3fc31c80cf01b6 0xacc00688f08c73)) (q (w 0x12ec2d88ab50656 0xe122d8cb550982 0x232e1ab85311252 0x15fa476c8ed01fd) (w 0x1cbc1fd80ab0166 0x242c478c4530752 0x18e407f88710752 0x63c0a0463991da))))) (q (q (q (q (w 0x23c20a0c0b308a6 0x3fc476814101c2 0x16c20a0c63910e2 0x14ec38d899902fe) (w 0x130c27283a908f6 0x130e12885a907da 0x3fe0a0880301fd 0x2bba0a0c2870cb9)) (q (w 0x7cc00245b189de 0x18e65f786c4800b 0x3fc38dc3a30f29 0x1d7438283e691db) (w 0x2e22476c8ed0746 0x2b0a478c561174e 0x43400e492983da 0xa842358b4909da))) (q (q (w 0xfc41bb82d3054e 0x1241c2838706ae 0x60c24189290082 0x15841f68453031e) (w 0xa9c0f58732854f 0x1d8405580b3020a 0x18e447687b30f0e 0x21c405380b101fe)) (q (w 0x2c431c88ed075e 0xe8c3c142a790e2 0xa9c23083af8452 0x18e61d1878e854f) (w 0xa9e15388ed8f5a 0x190426084131679 0x158429f8a6f147a 0x26665e586d10d8a)))) (q (q (q (w 0x23c4577c4610ec1 0x26ca59ec70d0f66 0x29ac26084130746 0x29bc260ca3d0c82) (w 0x2cf438d85610a7e 0x2c4053899907da 0x3fc1538bcb10e2 0x1f5c0f58740854f)) (q (w 0x28f602489289333 0x1bc459ec8ad0ff6 0x2ac0598999031e 0xa9c07f88710fae) (w 0x2d2619c8ab09333 0x2c436581eb0d71 0x63c59e86b296ab 0x1b2c05580b316aa))) (q (q (w 0xfe45684b558162 0x1b7a568c383070a 0x30142654ba7967a 0xa84542888d148a) (w 0x15841bb862705a6 0x232c446c48307da 0x4140308ba70906 0x2d22465c18f0a7e)) (q (w 0xb744464a458092 0x26ba16ec3ed06ee 0x36c36f82dd0a6a 0x306a446c183019e) (w 0x1e3c37582dd07fa 0x22360c1888d1196 0x223436a8b3d0e39 0x29143fd488d831e))))))) (q (q (q (q (q (q (w 0x7ac36b48cb943e 0x2cc08288cb148b 0x36c5224b3d8156 0x2adc5df4b3d967a) (w 0x101c3fd88b71693 0x1bac06d83fd143e 0x114c4468b3d0e76 0x2d5405580b3014e)) (q (w 0x22364cc8871054e 0x7ac39587ab1585 0x223c3dc4b3d83da 0xedc3138b3d0e76) (w 0xd5c28d8377053a 0x107c1bc810515a2 0x232c36d488f87da 0xb740b5822d0ed2))) (q (q (w 0x2b44427851f06ae 0x120c229810500c2 0x2e84193888f1742 0x29c229888d04a6) (w 0xa9c5aa80ab0166 0x26ba193c99910e2 0x1dc4162829711d6 0xb7429a853106c6)) (q (w 0x22b216ec1830906 0xa24376484f9196 0x2adc0248b90911b 0x101c5018105084a) (w 0x223e06d83fd0ff6 0x2adc024831d13a5 0x101c5018105084a 0x281c37880db0ff6)))) (q (q (q (w 0x15bc09788cb86f2 0xa9c43880b301fe 0x281c21242a7864e 0x111e2618446864f) (w 0x3fc2b788cb0f65 0x21c415383a50166 0x1b0438288f08987 0x23c62ce83a90162)) (q (w 0x107617782f30839 0x2e24096801716a1 0x28ac50d84ef04a2 0x1dcc1d4843108ea) (w 0x16741f6858304e2 0x24dc22342518ac2 0x1074128877508f6 0x1b041f6877915de))) (q (q (w 0x15842ce83a911e2 0x29c1bc83a50986 0x14ec43880b101fe 0x26543ff4251854e) (w 0x16542fe86bb07e2 0x1d0c14281e507ce 0x14fc2b08289115a 0xa9e37c85a101b6)) (q (w 0x168415384c10ea5 0x21c40538a6f07ca 0x3fc3ac853f0ac2 0x8fa153c2510db2) (w 0x2bc427444781f6 0x1d0c16e86bb0152 0xde43a38bd70512 0x1be443880a708a6))))) (q (q (q (q (w 0xa9c3a580ff0eb2 0x4bc12887530db2 0x3fe07f82510eb2 0x2fa2153c3590705) (w 0x2fd435244c181fe 0x392261c13f028e 0xa3435840e586b6 0x213e60c88de8d77)) (q (w 0xb72478c54b1019 0xc244ee42dd86f2 0x7d421e843b0bfa 0x6ac09f820f0a3a) (w 0xb7434780b503ca 0x1a940f6866f00fa 0x29c2418c130306 0x1a7c35585610d2a))) (q (q (w 0xb740f5869685bb 0x130434c88710d56 0xb76260812f01fe 0x3fc16e885d0d35) (w 0xb7652286ea81ff 0x13060f581ed0cf1 0x5b233cc3a701fd 0xa3436b40eb81d6)) (q (w 0x1bfc053885082db 0x206407f485190b2 0x24de2ff893a90e3 0x24ee10a81f71355) (w 0x2d5a4cac7fb0dd9 0x2f841a949998162 0x27762398a2086a7 0x253250dc51b0701)))) (q (q (q (w 0x143a4a6c0b101be 0x4021a4c68d0692 0x12524a6c0b1129a 0x144224ac3570a36) (w 0x22343b542d985b2 0xedc24982d8911b 0xd8429b42d986ee 0x4ec09e82fd1443)) (q (w 0x16062c083769457 0x10cc13d82610a6d 0xf7c1b08a6b0ee6 0x2e242b0812f1676) (w 0x239c1ef84e90b06 0x1a42130c5611676 0x822568c0e901c2 0x82629b8377013e))) (q (q (w 0x284457d85631841 0x2cf614486de95f7 0xdc42284b518752 0x12ec242892d042e) (w 0x1c5210bc56114d6 0x11ba5aac13d0d26 0x27143ae4217842e 0x234c3ae49c588a6)) (q (w 0x85c5a889c516aa 0x18f450642178752 0x214442f852d0a3a 0x2bc231ec14707ca) (w 0xdda428c377014e 0x982469c44f1642 0x283638689c58a86 0xde450688830ec1)))))) (q (q (q (q (q (w 0x282a578c74b028e 0x139c2cb4b5589ce 0xe9c3584b89882e 0xe8c53587949723) (w 0x282c5774ba787ca 0x1c3443d84e9175b 0x95404c88e6977f 0x2b242738a0b102e)) (q (w 0x27b45df88e307be 0x3c05f85808133 0xd8452d83a3021e 0x27b45378b89153a) (w 0xe9c12a86b10386 0x70e11483e5034a 0x1a6c2c0cba312e9 0x260c1d386b10d2a))) (q (q (w 0x25e45b04ba387ca 0x26cc1b0841306ee 0x27b41f28b890746 0x954472897994de) (w 0x38438d8b6181fa 0x9544bc4bbf8452 0x1904515858092f3 0x15841f289830a86)) (q (w 0x2e845b0458193da 0x36c37845818b02 0x16062c0871a8c83 0x1fba38dca0d15dd) (w 0x29c16c835700b6 0x1d8407083790202 0x1c6c4ba84e91416 0x1a8c38683790ee6)))) (q (q (q (w 0x1c6e2738bac85b3 0x1fbe1ef83e91591 0x159446d8a630389 0x283624484bb0a56) (w 0x1de2531c3a710b9 0x27b42a18a9d0826 0x298c1d386b10d36 0x714274859696c3)) (q (w 0xd842098a5b04c6 0x104c52b89b28827 0x20943b9874703e6 0x170a209c3e513da) (w 0x295e05580b30f56 0x98c13d8ba50eb9 0x1dcc412836114b6 0x2e94066426387ca))) (q (q (w 0x230c00989b3003a 0xf944f6882504c6 0x98e5b0879501fa 0x43c00780bf1401) (w 0x19b2007c36114b6 0x31405386dd0ba2 0x4c4d98019003a 0x7040d289ed001e)) (q (w 0x1e541f2898312ea 0x295c2fe400f8746 0x2b6408081050506 0x1e52087c1f301c2) (w 0x2bea13dc3a31712 0x16c3bc48c3941a 0x29c1bb852706ae 0x255202dc0e110ae))))) (q (q (q (q (w 0x38408247798482 0x1c842958a529367 0x12ec508870b1062 0xbf414c470b890a) (w 0x260e4c189748e43 0x217a500c0990e95 0x29044db83091276 0x1e24397814702e2)) (q (w 0x294e42f8736941b 0xa24372885f0dad 0x2d545814a5783e6 0x1d940f8897f06c2) (w 0x294e4f6843314a6 0xb432e87510b85 0x85428f81f503ee 0x296e0a3885f0dfe))) (q (q (w 0x283452b812f14a5 0x294c09787b494a7 0x4bc37347b5941a 0x294e14486e4941b) (w 0x26dc0c88b07120d 0xcdc1e787f3094a 0x1b7c1fe8a1f0846 0x280422984990e5e)) (q (w 0x25d257dc7b50a96 0x1c543a7851109d2 0xf3c3b9812f0932 0xff450f8423066e) (w 0x280457d8a0d0a96 0xeda24cc54b0f6a 0x1c443b1874d043e 0xde43da8b3d0932)))) (q (q (q (w 0x308c3ca421f8a96 0x109a10fc21f0933 0x189432e471587ae 0x109437987b592de) (w 0x269403385c692eb 0x2f145e48a0185da 0x2adc4b780b1020e 0x1bfa506c3fb084a)) (q (w 0xe0c3a880931356 0xf3c42c80a7092a 0x2bee0a38ab70846 0x1bd4581c37904c1) (w 0x2c1e3a0872b0a86 0x295e1058a5714b6 0x196c4b4898709b9 0x78409785f50dce))) (q (q (w 0xa2437884f70506 0x2cea4b4c2890dae 0x4bc21989879442 0x2cf62b0854303fe) (w 0xde43a0872b160e 0x1be44e28742960f 0x2d8621789c696ab 0x261a5c4c765134a)) (q (w 0x261e2b0854303fe 0x261c35e83d31711 0x2adc0f4812f0866 0xde41fe8a1f0846) (w 0x1b6a5c4c1a509ee 0xde45aa8b89167a 0x174405788ca967b 0x69436883ab0d62)))))))))) (q (q (q (q (q (w 0x15bc59e86f10eb2 0x295c10f8969160e 0x25a60f489a49197 0x295e1fd8afb02d9) (w 0x19244ec820d136d 0x213e23e884e95f7 0x109455b86f3157d 0x69435c8b0792de)) (q (w 0xfec14384f70e52 0x26c0f089b8967b 0x213c3a7842f0a42 0xa3435981a50e86) (w 0x190c1ac855b0706 0x2adc1e786f30f6a 0xa1c2b784250846 0xa2c52b8b3d07f6))) (q (q (w 0x1d8a10fc21f1196 0x1b9413082890a86 0x87c427c71106f2 0x294c3b148cb8416) (w 0x13a452bca0b14a7 0x295a59ec7111306 0x2cf41ef822b09ce 0x87c4f688cb0e9a)) (q (w 0x295e14686e49197 0x2c1e1fd8287160d 0x232c52bca570f7d 0x264578421f843e) (w 0x87c3d387330a96 0x1ffc5e2849c8133 0x5c406f857e893b 0x197424e80070002)))) (q (q (q (w 0x27ac3bb4001850e 0x102421782870b16 0x1eca000c001080a 0x87c04c8171961a) (w 0x109419b850e8133 0x87e1fd858d09a2 0x29ac42882a50f2a 0x28442a9852d0976)) (q (w 0x257c10e8376893b 0x13ac0f483488aff 0x1c9c4c1857f1842 0x13dc2b788110eb2) (w 0x14b453584bb086a 0x87c4188a110ac6 0x12ec5088553093a 0x2e7c27386f0843f))) (q (q (w 0xcdc2878513090e 0xf7c25d8a03084e 0x1ad410f83cf07d2 0x87e04c821f079e) (w 0x2d0c1a4c71b0fdd 0x5c410f809909ee 0x13c42cb4099843e 0x19245748438843f)) (q (w 0x1cdc40082b9085e 0x1cbc1d5869701fe 0x1cec39484fb09f2 0x12762128ab70e6a) (w 0x7ac3dc8a5b0ea5 0x18945c2872a89d7 0x1dd42ca82ff0a86 0x15841f883f907e6))))) (q (q (q (w 0x1cec3a0849d03ca 0xa1436b449d89d6 0x79419c83d30bbe 0x13c60d2873b0d72) (w 0x7ac27dc3ab0f1d 0x23c03088f48a1f 0xc5c28786ab0256 0x1f5c2b087f30eea)) (q (w 0xcdc27881eb129e 0x6942118425156e 0xb72095c099093a 0x4ae04c812b07fa) (w 0x3061d580c10d81 0x1f5c4eb821f10f5 0x1b5c0f584eb0e3a 0xfa4501842307e2))) (w 0x26409583cf07be 0x87e55686248257 0x16ecc0309f2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,38387195256955054336483353),(2,215419098289421141386253713412),(4,22541666254865),(5,1918587496001439842308),(7,42540427911503047814773085157094047831),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(31,5111761501465224958596606862622853),(37,2231320098346495898970204911321092),(42,40047699464041621140919992578110488745),(43,13825794191),(45,5192928284427538713241781797298201),(64,100617462030469),(74,8389435437),(76,77380587593328230988193879),(82,75868175800576053846638739),(92,30239321432071),(93,8781695141208258961583),(96,10268876828),(97,1031424932129742981),(114,51682885427219),(117,391843407506776071),(119,22542538678277),(127,1139537711398584407),(129,391835709247488007),(133,55616380669045303128760456),(134,9224371956933029240979),(135,454911394811650073),(136,119859250946199),(143,7674552681728018858120),(145,66497856748212035271245852),(149,42540427879315396539196843048292851799),(150,1040433780048076967),(151,140204713058535),(152,1071983720276877513),(153,3320801288470640820242),(154,4686036006804967399511),(160,27113021481),(167,2140056523922871721988),(168,10773348923201055662084),(178,810742502202318980),(179,1026915284316102788),(180,1026919682631049348),(182,11275329576),(184,17047486560),(186,1324087979945549830),(187,1324114368224616454),(188,88859811120683203371794438),(190,139100570427549),(197,609136625549358428175966994566),(198,74357424237336549335089320),(202,981902380337037398),(207,572025879535558743),(210,140754468380829),(217,1153061709319430255),(219,26911129644),(225,348491185593042022272599567450763954675736),(226,102266259734690),(231,851279296895164548),(235,1116958684795887703),(237,9445818463007429484711),(238,131957436235919),(254,14646976032994075500562),(260,5071211535724672334564730135298228),(267,77380661434361470149632168),(271,14942434717336391499852),(277,1026940575633997924),(282,101167352037526),(286,1107986675685302422),(296,76473081297118850762317849),(304,5192928284428498146670925143507106),(305,348491185451032967698621199185205380759606),(307,1108009767241474203),(308,69827176439887),(309,1126003273486491802),(310,851279847053607069),(317,1153054010859184254),(318,138551150149788),(319,9408969982265559056532),(320,1148554809681158351),(330,887298196832829572),(331,896305396087570564),(332,950348591616016516),(333,124804368744580),(339,51683154124822),(344,1031432627436011654),(345,1026932878649892996),(355,9187550532977523703905),(358,963883583378350214),(359,1035941177416278150),(360,1035945575865442438),(362,1153058409375260853),(363,8523413686082866700457),(364,348491518001470351609348336746448236052567),(365,9408924967160006467756),(366,4685981949314311241804),(367,27113021484),(372,1513271053555212304),(373,68727664844845),(374,224306412503116),(376,923326993851793540),(378,932334193106534532),(380,9371909852130196578344),(381,986377388634980484),(382,119860593524899),(400,56631426162767),(401,8389361709),(403,139652338819152),(404,572019281996005414),(410,563000534513369133),(420,77380661434357070962597984),(423,1107986675685277735),(425,2069038538596132681390505773563943),(430,77078097884011393944461478),(439,72544293883936524698296489),(471,1843255),(472,9076883578782177681577),(473,1044961022799618212),(474,131956428505129),(485,77380550699847784446329004),(499,77078356093389128183595165),(511,1824027674583752780),(512,53331683303455),(513,29319956398884815936897068),(515,50033617788953),(518,571983915489803958286098358294),(519,1947346557761475209653263532081156),(520,609136625549358436973267959942),(521,348491518001453016519826258129851776254007),(526,123160269340877),(537,15436906723),(539,37782953708079925550268453),(547,609131183612066540892250587270),(559,391843405828898823),(560,15033172023),(561,1126035161940942995),(565,1071984270166769830),(567,1148554810352246968),(583,9335174032860353470648),(586,990873288660639780),(588,2080968),(591,68725986926609),(592,4169401059305673146412),(593,26575560748),(599,4612194985114704920634),(603,110016824881920224040419396),(608,11275468913),(609,69822882358438749249249304),(613,1080994217999302828),(614,1135039063399170220),(615,1135037413527748780),(620,1148555359906676919),(623,4649079462213773115436),(629,1080989266974793769),(633,1080995317645164718),(634,1144046262788145326),(637,16107380848),(639,9408979020804653916343),(645,574473998380395573308752715798),(647,16107380777),(657,75868987556423631027691686),(686,1033125766064871882756),(687,14905536733288342437946),(694,1144052860663316666),(696,68726725320772),(701,62871743462225144571822214),(702,5192923329040641060474117315535010),(704,348491185593042022272599567450763954937881),(712,56630687752199),(715,140754603065566),(716,136901480063126),(722,59380406312996),(728,1153061709118496943),(731,213856219611140),(732,116006664814642),(733,216055242866692),(734,391851654179504150),(735,391851654179504153),(736,26105823276),(737,222652312633348),(738,77078319285482021289984222),(739,224851335888900),(740,7748447747163028619411),(743,3252489),(744,47830836387860),(745,3350793),(746,17047412862),(748,108312969494662),(751,405366852517576748),(752,123614657439076978249580550),(753,3219749),(754,3252517),(755,1787976886391980036),(756,3350821),(757,3186983),(759,3252519),(761,3350823),(762,26374258732),(763,213861052039244),(764,17046683703),(765,216060075294796),(766,27112456236),(767,27448000556),(770,191870819483724),(772,567485442510127134),(773,3350847),(774,463918595878076423),(776,1148553160883462366),(777,123616465476733266517180420),(778,9297974246605583335548),(779,3318085),(781,7932928714643804070023),(783,3252551),(784,3318087),(786,222657145061452),(787,1031445275041407124),(788,217709342736460),(789,14757962780698666025018),(790,74357498236005667703169159),(791,990910128676315293),(793,247725469846462489),(795,3285329),(796,16107970672),(797,3318109),(798,9335137992509065961513),(800,1143983580423331863),(801,37480131907819716311875612),(802,756685010740740136),(804,55528894136326),(805,110621361578709332366499878),(806,1026900988382969956),(808,109960961769604),(810,8560320698774741164228),(812,1134987379439861884),(814,27112456233),(815,1143994578694602878),(818,1080944183911415920),(819,963850593599782998),(820,819735405523927094),(821,1035908187637710950),(822,684627416702812184),(824,9297861653862831333392),(826,423386197419933721),(827,657604719426961424),(828,1139537714418712663),(830,54429382639636),(834,1837537375027994718),(835,131951059927081),(841,1148554810352263394),(846,1008886589873487968),(852,441403896880578610),(858,69825498677335),(859,486444288650321940),(861,139648177528856),(863,810728206269186100),(873,12839492372788973019164),(878,80273342496798),(884,631425591586668726654961828064),(889,572010484829134927),(891,69822255308813959751778391),(893,72846303851795110653861975),(895,55529901039657),(896,238714970848673796),(897,8523427204579471057065),(899,136901480063111),(901,77380587629366377950445736),(903,8892371076208741654664),(905,1148557009912176828),(906,53331683287069),(907,633902377326298265033976938658),(908,238714972258074630),(912,65894242622850078675615876),(914,68726255394893),(918,1117012568181407864),(924,572025877991931983),(930,77078171616918101954863224),(936,391858250309730311),(941,8560329705973257527462),(947,4501469469831491633191),(952,8560329705973257527465),(953,1153061709319733421),(954,77380587633869427754893516),(955,3726683705136069951524),(956,633902378470018915602307293346),(957,1824010081726464031),(958,70126147164369276082561146),(959,1116972980930379896),(960,522466313918402277334697787524),(961,1638582),(966,9335065932172893847678),(974,5192928284428498074612780678447128),(981,391843405828792327),(986,38386973792437332219338781),(987,3763397029504903077894),(992,455617247499249268558897274962),(997,1842020078028251140),(998,9150490359409638965264),(999,74357498236005667501957255),(1000,138001058816150),(1007,8855486617253091852492),(1008,463924093772251215),(1009,69823140833611887920095368),(1010,67626274054214),(1011,463909248217432086),(1012,68725987065933),(1013,17047142526),(1014,1071984270166614182),(1016,51682885394454),(1017,1153061709319864540),(1018,8523849820),(1019,563003283292266521),(1020,45633289560089),(1021,436896997308620825),(1022,1148557009912430812),(1023,1823973793681547270),(1024,60480052568134),(1025,16711581748),(1026,131956429095008),(1027,16644251768),(1028,1253496),(1029,6752265019837868179496),(1030,983064),(1031,12080848948),(1033,117658684162199),(1034,29138400387077),(1035,15033639008),(1036,1253472),(1037,9335137994716479037636),(1038,616568497025452864129841119367),(1039,981897982156251301),(1040,70125372288515545212592150),(1041,12215066678),(1042,1148557008301686972),(1043,9335174025161020473470),(1044,1040432131384483990),(1045,84122639171612),(1046,30240126828564),(1047,11732624678518889275422),(1049,9408924976506190790818),(1050,405366852517666820),(1051,896315842521899142),(1052,1148519072331612310),(1053,9408924972109151125670),(1054,1153060608666992797),(1055,122407465870126401263443988),(1056,833250047327371304),(1057,69825498636368),(1058,8781695141206178586793),(1059,828762948495548566),(1060,8117450201325408387220),(1061,27448451130),(1062,9408979025202364457129),(1063,5192928284428313620683390609817687),(1065,1040442027190591623),(1066,7932928714643804045462),(1067,3691421716),(1068,55528894308372),(1069,60480052420678),(1070,10200997912),(1071,55528894382121),(1072,1044961022799585444),(1073,9076816018191502762162),(1074,1108009767845454002),(1075,9999654948),(1076,8389361715),(1077,572010484829143110),(1078,684600476050317336),(1079,5608247095405817937944),(1080,1139537711398125655),(1081,9445881522749001547998),(1082,684594975807307799),(1083,846777897163571333),(1084,76171182117838041390874820),(1085,1139514621721690274),(1086,1044961022799282309),(1087,15905824890),(1088,76171182117838041390874757),(1089,3691421732),(1090,30238650343444),(1091,68727060865060),(1092,828762948898160788),(1093,9335097462319832735945),(1094,16644489336),(1095,307043285476238601960510627844),(1096,9224480046622017282231),(1097,8523224525002107052182),(1098,495452589698629654),(1099,572024230469492830),(1100,1148555905367113890),(1101,16711860310),(1102,218254266122244),(1103,16711598134),(1104,30240126844950),(1105,4685909891719534927897),(1106,16711598207),(1107,16711483432),(1108,1080989268317282413),(1109,68727664943149),(1110,47830836387848),(1111,1143983580423331848),(1112,1121523316177813670),(1113,17047691390),(1114,13423263871),(1115,22541666271249),(1116,38387896282777701094899756),(1117,10133643284),(1118,563017029805252677),(1119,846777897297813668),(1120,16107765801),(1121,633901773933556344464889684130),(1122,130300517498972),(1123,1121496924677243028),(1124,26575585324),(1126,56631627382820),(1127,13422813239),(1128,1148555360443678815),(1129,4787215711312213245700121644335272),(1130,828761849185280148),(1131,1121499673590669476),(1132,1144046262788087982),(1133,9335097462319832473769),(1134,391858252256043033),(1135,70126220757660545743331415),(1136,1148553160882610271),(1137,1148557009375428796),(1138,9999425558),(1139,1153061709319946478),(1140,9371513496329653895193),(1141,117657945956485),(1142,16107044960),(1143,631419243840446821342454792354),(1144,2039832),(1145,16711745622),(1147,29138735923205),(1148,2039894),(1149,1134975282328625239),(1150,14831853662),(1151,508966136890122311),(1152,819708464871432246),(1153,68725651185684),(1154,116010826260630),(1155,60480052568102),(1156,572010485164728400),(1157,109957001453591),(1158,572010484829044787),(1159,33853944789827131569438764),(1160,563009333827960868),(1161,9076694401758298259591),(1162,68915560935102388437680260),(1163,2576175538225075449395465706487852),(1164,62129655373895),(1165,463893304023654407),(1166,2140070034720747085828),(1167,1153058409308151977),(1168,100617461989529),(1169,69827377872990),(1170,68727664943205),(1171,3800452665381587591190),(1172,4169144314539662163972),(1173,47833453633555),(1174,9445872513900143747260),(1175,1153061708850118883),(1176,1022420481855627428),(1177,9408879935013365555335),(1178,1022418282630906004),(1179,4132570628149905670188),(1180,69827377856604),(1181,2804215876718621392902),(1182,8523224525002509566087),(1183,42540468498609103321427927060121403526),(1184,828761849185075237),(1185,8449437547608159715461),(1186,1153061709118619759),(1187,1139547611097129129),(1188,76471347307691621823561876),(1189,1130504673822154902),(1190,391842307391070233),(1192,1148550411634647238),(1193,1148519072331636886),(1194,633902378470018916152197423266),(1195,9408965501757622247602),(1196,8892375604550803497161),(1197,77380661402831873436385442),(1198,1153061708849987707),(1200,1837530776884428881),(1201,123315119582654135588864081),(1202,508967237811044429),(1203,15944596389893),(1204,4132476041012858945577),(1205,53332488708127),(1206,1139547059999326328),(1207,69825498669085),(1208,8389492835),(1209,68726725320740),(1210,314466089897991985392175620125),(1211,8892375605650314944687),(1212,2854842515468045120384990684972522058919641236),(1213,1761310),(1214,463924642386993193),(1215,9408979012556504359090),(1216,16644038776),(1217,77380587593326032837787810),(1218,572019281996062790),(1219,633902378470185571330723078325),(1220,1324087979945549833),(1221,22542605819926),(1222,563012082607079492),(1223,76473708490929757775700120),(1224,8389361723),(1225,1148555359906676951),(1226,9150125545847375052825),(1227,9999425544),(1228,391843407708004377),(1229,8412530502476195242009),(1230,4575296993367658446924),(1231,342311506509103110),(1232,69825498677279),(1233,486444287844851717),(1234,4132476041012858945552),(1235,423386199231766547),(1236,68725987065885),(1237,342311506240749574),(1238,88859848212345678522023959),(1239,1148518522240155798),(1240,37935902826501),(1241,47832447000584),(1242,1148557009912430780),(1243,59380540940324),(1244,243222970603241490),(1245,9335137994714801275044),(1246,1148557009375445207),(1247,56629546868774),(1248,38084705520614419095715870),(1249,14942367147398458343440),(1250,5192928284428313602663494744178850),(1251,56631426293839),(1252,224305472905220),(1253,55531578957860),(1254,178126320082948),(1255,59380540940356),(1256,99515802632220),(1257,2515249074903823188992562502352900),(1258,66498668616648501276983430),(1260,558507933760585786),(1261,486444291670548557),(1262,72846488535441619373424808),(1263,47832447107091),(1264,8389492795),(1265,68726725247067),(1266,56631627014151),(1267,1144052860663341242),(1268,120960709066900),(1270,1153061709319905485),(1271,6789217068525882196125),(1272,963817602948472855),(1273,1468220762757849127),(1274,15100739608),(1275,255033179546539801032605712388),(1276,98414478770258),(1277,9076626847213796319401),(1278,15905824860),(1279,8389402715),(1280,2271852729299684337490630247784454),(1281,53332488675359),(1282,756658070088245288),(1283,139652338819167),(1284,1035950524204638342),(1285,1153061709319880887),(1286,314470623480496005793014063129),(1287,122601385640006),(1288,9445872513900143747292),(1289,68727060865092),(1290,62128917282833),(1291,120960977502356),(1292,1153061709118619743),(1293,54432134520902),(1294,1153058409979633848),(1295,53332153073695),(1296,1126035161941237938),(1297,9335174032860353700024),(1298,68726725287965),(1299,1121526065091354820),(1300,9187519006128649724039),(1301,1126035160598937763),(1302,563012082741321796),(1303,1153061709319971038),(1304,68725987041367),(1305,9224480049372071608498),(1306,1139514621721690279),(1307,29139004497942),(1308,9076883578784056991945),(1309,9408884439714182586569),(1310,4169283938223342559236),(1311,26575470623),(1312,463926291520200745),(1313,1067452079008948356),(1314,11275214878),(1315,1062977070777835684),(1316,140204713124062),(1317,131398552535110),(1318,1080994217999245484),(1319,9335137996365948010660),(1320,71637304344289428509073540),(1321,15302312036),(1322,1918587496001439866886),(1323,17047519332),(1324,1040457421158686884),(1326,8781695141207319584934),(1327,1135039063399170237),(1328,14831853648),(1329,15099944984),(1330,70126147164355531113824388),(1331,70126147096801536703266948),(1332,968374537145335958),(1333,1148557009375502556),(1334,9335174032860353724600),(1335,140204713017569),(1336,6789226070776596316262),(1337,9076820502547864535190),(1338,70125372315538792245166215),(1339,76473007717346079250292900),(1340,98967322140813),(1341,846777347407683732),(1342,1031424932129874068),(1343,1044961022799282325),(1344,69822882502617717389164677),(1345,423386197419933718),(1346,9408884439712303276198),(1347,563012082741321764),(1348,1040432681274720422),(1349,9408911461862038323398),(1350,9224412492627606724791),(1351,9408924972660920205478),(1352,71335183677961894102401192),(1353,109957001453588),(1354,68726725247027),(1355,88859848212345678522023942),(1356,1040457421293019305),(1357,1121496924677243037),(1358,981897982155882520),(1359,3763315956463528099844),(1360,391858251249369095),(1361,47831507476487),(1362,139652338819164),(1363,563012082606833700),(1364,1080973868241920017),(1365,34155881087818410255400996),(1366,69826371084375),(1367,66497561474192870334038068),(1368,3763487110841554223108),(1369,633902378470199081030495633462),(1370,124809335308436),(1371,6510329933),(1372,261232968851308548),(1373,1992428525387411144708),(1374,405366852517576721),(1375,4132476041012858945594),(1376,8892402627796626940069),(1377,1475820599486753849348),(1378,30224768984008543076139012),(1379,2140065531122126479366),(1380,1008926177124515936),(1381,31133160660864922755940356),(1382,27112431657),(1383,495452587550883862),(1384,83568722632727),(1385,124809201172684),(1386,30225101070441715888963590),(1387,103915929854108),(1388,55528894382125),(1389,1031427681043259561),(1390,1783478785128718412),(1391,990907379897245829),(1392,1148550411634647206),(1393,3763541157889266212870),(1394,463901001746030614),(1395,3800421122591875735577),(1397,1157565308946219104),(1398,222104905998377),(1399,15033876576),(1401,589329282504676333603024257111),(1402,77078356138427326098120900),(1403,135252279746723),(1404,69217054412140212074381445),(1405,2515296120555173497436088215953414),(1406,1085497268072390852),(1407,98530332310453589293457414),(1408,1135026966690889852),(1409,5192928284428498146670922861658199),(1410,9076622340864583344148),(1411,572018731837480989),(1412,3689610047712238280708),(1413,391858251249393671),(1414,15033426016),(1415,1085493419445690537),(1416,486445391383273513),(1417,4612194981816908029993),(1418,8523849836),(1419,508956241151230010),(1420,1085493417432424617),(1421,981897982156013608),(1422,4169455108549119688762),(1423,255033179546553315131297832981),(1424,810742502202318997),(1425,3959857188),(1426,83019436843090),(1427,1117015866313211991),(1428,4132561619851005083692),(1429,633902378469991892904226078868),(1430,9335137994716478873769),(1431,8254824484),(1432,68725651185700),(1433,101167217795220),(1434,1040457421158785193),(1435,13745371881479),(1436,391842306719981593),(1437,77380661434359819741642966),(1439,9445881522749001490607),(1440,71637415024765417651994760),(1441,77078356084381381655658592),(1442,1040432131384615062),(1443,72846303919357355160314006),(1444,33853502040947764977262608),(1445,1040432681274720425),(1446,55314591999050906608640024),(1447,124806919282838),(1448,2039863),(1449,12080635956),(1450,5192928284428313602663494541819956),(1451,47832447000596),(1452,9335178533710396661980),(1453,1139540463332327612),(1454,623994323909329235073576566948),(1455,29319956398883712532529156),(1456,56631627620431),(1457,8560320675683117637768),(1458,5132046386343016491899996416557084),(1459,572013783364001814),(1460,463924093772226582),(1461,3763315956463528124420),(1462,1085493418036633764),(1463,75322385227801),(1464,1153060608063275196),(1465,27113513001),(1466,616563963369094323335022846103),(1467,1112516666678870180),(1468,1121523313090568342),(1469,463924642386616327),(1470,198175427242541060),(1471,8560226109437797523465),(1472,900820541056934020),(1473,127555698237603),(1474,27112431660),(1475,495452589698260999),(1477,1139536611148849264),(1478,1153061709319946447),(1479,423386199232012319),(1480,139653077254168),(1481,1085494517682479270),(1482,8560320698774204096645),(1483,631419546256495266526410383522),(1484,1040457421494231173),(1485,9335137999111571931190),(1486,1116958684124225559),(1487,119860593524936),(1488,100061396803607),(1489,633901773564549379002072481816),(1490,77078356138405333248000157),(1491,1139543212245655678),(1492,77380661434359820815483054),(1493,1080925489730412631),(1495,9408884439714383716527),(1496,29140413947945),(1497,5192928284427944672288918715408546),(1498,631419546256301607894142754978),(1499,631419546256306113692793381026),(1500,30225322444884697820577798),(1501,77077876451020516003250288),(1502,12027736556553242206214),(1503,2854839792378200246457135656556658318851366937),(1504,1116958684124225556),(1505,29139474219027),(1506,47830433693715),(1507,131956696973353),(1509,1157564208629399648),(1510,8214628457660128986473914811645958),(1511,423386199231766535),(1512,8214628457660128986473914811645977),(1513,131953475354665),(1514,4685981957561722265625),(1515,131953476304948),(1516,136352931709024),(1517,136355548954665),(1518,684600475513389080),(1521,572010485298946127),(1523,10201587736),(1524,17046896664),(1525,572010484828831766),(1526,3763563672035219521540),(1528,1843230),(1529,15100985398),(1530,127008962584740),(1531,810695765172363287),(1532,756652568838610967),(1533,1116958684795863127),(1534,828762947890389012),(1535,139103053660188),(1536,9076622334259930275860),(1537,27113021553),(1539,1044962122512277637),(1540,454917440850173957),(1541,70126220505421030774726681),(1542,1107988324952621206),(1543,1008859098927800340),(1544,3959857172),(1546,3557138452),(1547,16711942240),(1549,116004785676310),(1550,1843327),(1552,125908712800453),(1553,1638527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735292,get4 s2735292 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735292 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac3da81a50d95 0x2adc37982dd0e76 0x12761fd8287084a 0x1b5a095c0990256) (w 0x15842c183cf1406 0xd64026886a89d7 0x2fac16f85df179a 0x2bcc0c381c5038e)) (q (w 0xa2c26887370e56 0x154c2b2858d112e 0x1bcc2c18b710a5e 0x108c2128ab7079e) (w 0xbe4278c2870dea 0xde439d84eb0e82 0xf3c50186ea85f3 0x15963eb85610b06))) (q (q (w 0x189217cc2f903d6 0x15fe55b8c0312de 0x264095849d05f1 0x7414d8a768257) (w 0xf7c00c80131842 0x145c3e042f987d2 0x2bc447449d912e 0x26427d458b8ba2)) (q (w 0x1fec18e86428e37 0x150c59d86eb0772 0x25342118425156e 0x3fc3e18ae70ed2) (w 0x1cec1bc856f0ea6 0x262c54147b58d56 0x11041bb47c181c2 0x2cec10c898706c2)))) (q (q (q (w 0x1f043b4854312aa 0x1c741bc87f30f6a 0x1f5c38d86ab0e76 0x2eac47e80990256) (w 0x1bcc4e142198132 0x7a42128ab705be 0x1cec220c3fb03c2 0x1cba10cc0990432)) (q (w 0x44c321471b8756 0x2ea458d8ad70772 0x13143958543171a 0xf3c19c87f300b6) (w 0x3fc2118425156e 0xa9434b856f0e52 0x162c36b47b58e5e 0x1ed40d286b90b17))) (q (q (w 0x27da3dac6970ade 0x2cc055828303ca 0x3fc08081f30e6e 0x1f0634b80e10e52) (w 0x1d0438d8a050f69 0x4ae10c812b0132 0x2b1a3dac1eb0e35 0x2e1c0f28329050e)) (q (w 0xfec3e08bd509a6 0x1282194c1eb0d2e 0xa1c212896f03ca 0x1ed419481a50d72) (w 0x8640f5812b07f6 0x159414686ea8257 0x1d0210cc0990256 0x86409581eb09d6))))) (q (q (q (q (w 0x7ac1fd84f08653 0x4ae09582190652 0x26609580991009 0x1b5a095c1e51709) (w 0x2c1c3a042198512 0x452194c4f70b3e 0x45605781070046 0x1cea250c33d0e29)) (q (w 0x1c6c34b83290b16 0x13ae20f80990ade 0x167c278c16d0e81 0x162e20f80990acb) (w 0xce432184070dad 0x15bc55b8423084a 0x1a5c50287b58e76 0x13ae275858b0e36))) (q (q (w 0x272c1eec60507b9 0x217c49d86fe8b17 0x61c5424605828e 0x1c6e03487ca8dff) (w 0x404082806513a5 0x1a44b347c18f96 0x1fce03488f68fdf 0x204626a82b71001)) (q (w 0x1e52418c3dd0845 0xa1c4ba48518756 0x2142465cab7111f 0x15bc41848f58b3e) (w 0x26422088f491fb 0x143c27b84eb083e 0x7ac375450f89d6 0x1f063e082ec91eb)))) (q (q (q (w 0x186432b89cd096d 0xc741c083870f96 0xf4c3f787c1096f 0x2adc21184250d62) (w 0x22dc1a148cb9196 0x1f0431887cb084e 0x232a1a1c5f705da 0x15bc27b859f140e)) (q (w 0x13ac20f809906f2 0x12dc1a146318a1e 0x7ac55b86ab0fde 0x15bc211842507a6) (w 0x1aac3f78342896f 0xfcc1fc856f03d6 0x128437547c1896e 0x18c425b83fd0f82))) (q (q (w 0x23f425bc50f09d6 0x2642cf8be88c63 0x1bc23e0c50f083e 0x18c43e084070882) (w 0x13dc20f80990b3e 0x23a4358444189d6 0x143c21286f3063a 0x110420f80990b3e)) (q (w 0x26744d14441956e 0xd0e1a18069020e 0x4fc0a3898f0eb1 0xc14180843e8c63) (w 0x18c42c58301884e 0xfcc35886d10686 0x167c22083fb07f2 0x2642a5856f09ee)))))) (q (q (q (q (q (w 0x12dc28784eb083e 0x162e20386ea8883 0x143c2b786ab1062 0x13ac0f58441096e) (w 0xc743fd86ea8c63 0x1f0635584250de7 0x1f063e083390849 0x143c3e08ab70c61)) (q (w 0xd0c35546318882 0x11041fc850f03d6 0x15bc31883f309d6 0x51c4c787528687) (w 0x272c1804631827e 0xd0c0f586cb0c62 0x152c28784b70882 0xfec447430189d6))) (q (q (w 0x2642cf8a568687 0x2f8a220c301083e 0xc045e344b787f6 0x2ac2180c44109d6) (w 0x41405480650c26 0x1fbc3e583850202 0x3b2318c2ed0883 0x2bb410747c183ee)) (q (w 0xfcc1e984229063 0x22de2cf8794911f 0x2adc0f5878f0686 0x23a61fe86de9197) (w 0xca247ec1eb0e5d 0x2ac2465c78f1196 0x2a418e80491596 0x223c2e887fb115a)))) (q (q (q (w 0x1cec35587ef0dd6 0x25a249dcab7084a 0x10b421887c9138e 0x121c19484490686) (w 0xa9449d859f0976 0x2642128ab71196 0x223c2878301083e 0x1e3c1fd88b68687)) (q (w 0x18c42f38adc916f 0x13722f3c7ef07f2 0xdec2e384590cc6 0xdfc410463186b6) (w 0x137422c48cb856a 0x18c422086631196 0x179c1eb8427066e 0x10b421887c91236))) (q (q (w 0x1ac4224813f0fde 0x12ec24389bb0652 0xfe41fd888f0b3e 0x22dc15286eb116e) (w 0x107c04c834307fa 0x274a194c50f0602 0x40408283870092 0x177c12e81150f96)) (q (w 0x15bc34b896103ca 0xce421184a1111e 0x291208ac1eb084a 0x143c194811507fa) (w 0x2642b2873a822b 0x1a40bc4329883e 0x3843e5813f138e 0xa944dd851b01be))))) (q (q (q (q (w 0x1ac43ca8381070e 0x191c5f1831d0bd6 0x15bc36983dd0c7e 0x2c9a0bccab7084a) (w 0x1a621a1c41f0a96 0x29c10e8107042a 0x14ac55a80610b0a 0x26ec22482e5027e)) (q (w 0xad41a182a5090e 0x12ec0bc83590702 0xcdc21183cf0b3e 0x162c3214179884a) (w 0xca40bc86ab0de6 0xc0420f80990ade 0x108c55b81150a1e 0x1ed434b4179884a))) (q (q (w 0x5e427b81150a1e 0x2aba0bcc17903d6 0x2ad405380c9042a 0x121c4dd8449027e) (w 0x1b441f68343054a 0x10d42b7859f0976 0x7ac1fe86eb07f6 0x143c08a817909d6)) (q (w 0x456180841f0132 0x25820bcc3ab0dbd 0xc06212842307a6 0x5e2194c0b510ad) (w 0x150c3b243438512 0x107c1bc812f04c2 0x1bc44e286da87af 0x1bc4275c59f0daa)))) (q (q (q (w 0x1efc2cf884e8a1f 0x26ac21c4565883e 0x38c073851b0c92 0x2afc18e83870702) (w 0x15bc14289d90aca 0x2adc212820b09ee 0x107c1bc850f111e 0x17da2c5c20b0686)) (q (w 0x1b4c31f842f138e 0x91c41c88508bcf 0x148406781f11046 0x179c1ac83bf0706) (w 0x108c08a856f085e 0xf5a2f3c425156e 0xf5e37e876f0b3e 0x2b640a581cb0b49))) (q (q (w 0x1b4c31f82850b82 0x108c2b284250ade 0x238a2f5c58b0416 0x29c45a387c916ca) (w 0xe0c1c080cf056a 0xf5c12385eb06b2 0xd0c08a85650bce 0x162c21183cf0416)) (q (w 0xd0c20f83790a1e 0x167c5aa43d78416 0x124c3ae450f8eb2 0x167c2748b2b0a22) (w 0x314599894910a2 0xde421283370a1e 0xf5c0c78841083e 0x2afa1ebc343022a))))))) (q (q (q (q (q (q (w 0x78c174450f92de 0x17742fa863705d3 0x115445c45118bb6 0x24c04d8c150a42) (w 0xe04026851101da 0xd642ad8aad0706 0xa34143850f07ba 0x10945f184f701fa)) (q (w 0x143a04dcab70846 0x109455b8be309ee 0x211a076c3d7050e 0x25241c186bd019e) (w 0x1b641ac8b3302fa 0xa34076882b07ba 0x108c55b809b1082 0x4540c7856f17c6))) (q (q (w 0x4aa04dc3d70686 0x1bac19c80ed8c4a 0xf5e55b8425111e 0xa1427d8339162d) (w 0x109404d8ab7111e 0x91c03d810a8acb 0xeac3ae867f0d82 0xf741ac8383019e)) (q (w 0x13ec19c83410182 0x108c55b842500f7 0x3042b281788183 0x26c08a856f0686) (w 0x30614587948137 0xa241eb810b94d6 0x26c21183cf0756 0x42e1d5810a87af)))) (q (q (q (w 0x190c1ac8b8f0dbd 0xeac08584fb0672 0x10942118ab7079e 0x42e04d83d70ade) (w 0x29ac27d884b0601 0xf3c1468795050a 0xeac36f83ab0846 0xa3442843d78136)) (q (w 0x1b7c21183cf14d6 0x2adc1d583d700f6 0x4542b784250846 0x1d7203dc10b0136) (w 0xa0c2fa409b94fa 0xf5e1bc8a068217 0x1ee03d83fd02f1 0x13ee27e830b07b9))) (q (q (w 0x159605980ab0b8d 0xe1c18e83d313a5 0x162e2128423156e 0x162c56e833f0e29) (w 0x22742dd85cd00da 0x2ae219fc0250152 0x2b414181c90b22 0x266442b820f0d4e)) (q (w 0x2172194c1f30652 0xd64369458b80f6 0x176e21284230706 0x137444a837b0ecd) (w 0xfcc2af8ac303da 0x196c31f85db07f2 0x2a7c2dd85b70b86 0x2cc05582830f56))))) (q (q (q (q (w 0x3840808105045a 0x4540c7856f0b16 0x3fc19481f30b12 0xcfa194c07b0416) (w 0x41408a818f0ade 0x1acc2cf81a48abf 0xa242af86d90dd6 0x38408081050f56)) (q (w 0x17d2194c3290b16 0x63c03685cd03ca 0x13ee27d84268abf 0xca40f682830abd) (w 0x40408287ab004a 0xca608a858b01c2 0x1bc22afc6210be1 0xca619482890516))) (q (q (w 0x150c34a859f04c1 0x2d4565804a8b17 0xa140fa8211015a 0x189427c81e50bfa) (w 0x26ba025c339111e 0x17360b5845713f2 0x176e24682a505c9 0x7c427c8b4d135d)) (q (w 0x176c352842f0a42 0xe0c1c080cf056a 0x12c3218359077e 0xce4337869f00fa) (w 0x15bc2c586ab03da 0x1a6c08a841f06f2 0x82c07f86a70652 0x109419b8ab700f6)))) (q (q (q (w 0x1f04290404b8846 0xe0422a804d0a22 0xd641df8aad0706 0x1094146850f0c86) (w 0xa1c5f18ab70846 0x300c269821e8a1f 0x12c3588be30a1e 0x82c07f86a7156e)) (q (w 0x12e03d83290ade 0x1e0210fc48d16c5 0x118c4bf8357164a 0x158434a81150866) (w 0xca403d869b0a86 0x9044fd887a8a1f 0x143a288c54303fe 0x1a542888adb1696))) (q (q (w 0x7fc08a80810482 0x2fa4194807b0d36 0x12e03d804b0d32 0xdee28d837b08b1) (w 0x12e03d886d0095 0x2b0a287c24102f9 0x404082835b0166 0x162e1c382b90706)) (q (w 0x4041ac80b313a5 0x177655b84230706 0x101c3fd82b70c85 0x101c32145e79672) (w 0x1b6a2f5c6e71672 0x12c194856f0bce 0x2e3451582608bef 0x107c1bc859f13da)))))) (q (q (q (q (q (w 0x1772130c5430ac2 0x4141c3833b0092 0x2b2a2eec4250b16 0x223c08389a500ce) (w 0x190a033c2b70162 0x146c1ac87f9138e 0x9842f386ea8c63 0x10942118ab70bee)) (q (w 0x19222fbc56f0096 0x1fe432146378162 0x12a31fc38106b2 0x173422d46479742) (w 0x18dc32183bf09f2 0x1f42ed86e5085e 0xce419b86df0ce6 0x4542b7837d056a))) (q (q (w 0x36c06f80cf03da 0xce455b863f0096 0x108c0f6858b0c8e 0x4540c7804b084a) (w 0x2a2c5c5f70ade 0x94024833f06b6 0x4140808383070e 0x15bc0c78bf7067f)) (q (w 0x162e02581150b16 0x148457d8b9b0a19 0x2ab41c084d108aa 0x28343218359077e) (w 0x1d7425b82870926 0xcdc55b876f0ed2 0x109421185dd01be 0x14322e6c56f031e)))) (q (q (q (w 0x2bec3c484890976 0x2ab426884550a42 0x37c19b8795050e 0x19c32183bf06fa) (w 0x2adc0c785dd01aa 0x108c2b782b7084a 0x10bc57d85208bef 0x18de37886e5050e)) (q (w 0x18fe47b814d1811 0x108c1df8ab70c6d 0x6742928a728c6f 0x176c22884490346) (w 0x124c31b84bb054a 0x33c2f383370bee 0xdf415a80df0b9a 0x177406a80670c86))) (q (q (w 0x2adc08a818f0652 0xadc0258423084a 0x108c2f386eb0ade 0x15bc0258425156e) (w 0x844305882e80cf 0x1094058830109f2 0xefc44b86f0833b 0xe04033819d0c86)) (q (w 0x15bc2f386310fc2 0x12c2118425156e 0x26e431a82e880cf 0x1d620cec52103fa) (w 0x162c03381fd96a6 0x1f0c19c85ea80cf 0x109455b856f04c2 0xca43b2804b0846))))) (q (q (q (q (w 0x1ec07f80670e9e 0x190c26d8aac84c3 0x2f545e88a0d0cc2 0x1d3c13087c9096e) (w 0x10942118ab700ce 0x1ec07f804b0ade 0x9c33e89ac80cf 0x404083837f0f96)) (q (w 0xf742f780b104c3 0xfcc1fc8add05da 0xfe421384fb0942 0x17cc13042e987e6) (w 0x2cc055861284c3 0x2584174426184c2 0x9861bd826107e6 0x107c1bc84eb0dd5))) (q (q (w 0x19c1fe83fb0652 0xba60338379140e 0xfc42b084d90db5 0xba413084d107fa) (w 0x63c194804b00ce 0x19c1eb856f022a 0x1b9c03383fd0db2 0x1ec07f806707fa)) (q (w 0x82c5d0833e80cf 0x15bc08a818f00ce 0x9044a9407b8096 0x15bc19f80cf00f6) (w 0x454033820b031e 0x11540ce42618096 0xd641df8aad0702 0x12dc1438b070c86)))) (q (q (q (w 0x2adc21283290ede 0x98419f80d50846 0x4540c780670416 0x8d20cec04b0ade) (w 0xba61208847146a 0x6bc0c08adb0c99 0x16cc2528505136e 0x41c2c1858500c2)) (q (w 0x29c05f813f1296 0x2041748a7b117e 0xdee20f854b0482 0x1dbc0ce84b705b9) (w 0xcfc1e780cf06f6 0x9842128423156e 0xca408a818f0ade 0x676033820b0096))) (q (q (w 0x10e409f829d1091 0x10bc2c284a5136e 0xca4480819c84c3 0xdee246886085bb) (w 0x9042a18af70a21 0x29c45d883886fb 0x9040ff837d14f6 0x45403382dd06ff)) (q (w 0xde40ce8a070096 0x9c014843e833b 0xca4480807a85bb 0x2d14067833e80f7) (w 0xca6105818f0f86 0x1f221bec37d11c5 0x33c5a286c9160e 0x15bc194837d067e)))))))) (q (q (q (q (q (q (q (w 0x108c1e7820b031e 0xba43e885828653 0xdfc2d9833f019e 0x108c1e7832909ee) (w 0x63c20f854b0ade 0x9040ce820b0096 0x454033807b0a1e 0x6741bf8a06833b)) (q (w 0x12c08a837900f6 0xc34224404b80ce 0x21ca033c355061e 0x14942be84e7065a) (w 0x2e2c535892d05f2 0x158427b815b165a 0xdbc29b407b8b3e 0x14fc5cb826f0402))) (q (q (w 0x2c460041158ac2 0x2d3c0cd823e833b 0x2ad2174c5330a4a 0x37c56242f990ce) (w 0x40460a821503ee 0x41a187c0b10422 0x2c41878329902a 0x1cbc31e8788861f)) (q (w 0x12c3c3432d8e8e 0x2645868bca867f 0xcb6196836f8096 0xcb41becc23174d) (w 0xe9c34f432d86de 0x4360437f86de 0xdfc2c0878b0f12 0x16ac0d2854b0e5e)))) (q (q (q (w 0xdbc1be836f065a 0x1b8a000c36f0746 0x2304397432d915a 0x1cca1bec00106df) (w 0xdfe1be804b0746 0x41bf804b0769 0x2062000c37d0746 0xeac19f437d8096)) (q (w 0xed602586a306ff 0xed21dfc8190d45 0x9ec00743d7874e 0x32c336400f8b56) (w 0x27b42a18a2a887f 0x115637e87270ac2 0xed426dc3a713e9 0x13ee0f28ac689d7))) (q (q (w 0x134c4c289070572 0xd2416c4505850e 0x3f42a58bcb0f66 0x2ac5e242d98096) (w 0xd141a580128693 0x12c58682d88a1f 0x1e54382841285b3 0x16ac13d820b0b56)) (q (w 0x13ac00082d90746 0x1d1c382800e8827 0x416c83a30826 0x204c4d7441389d6) (w 0x4ec09c86fd0e4e 0x3c1d182628afb 0x16ac13d841308aa 0x308c00084eb05b2))))) (q (q (q (q (w 0x13ac00082d90746 0xe1c0558a3c801f 0x36c2e888ad0c7e 0x200415c8aba84c7) (w 0xae41c3427b920e 0xd6c4d342d981be 0x10bc13186e28827 0x7dc055883e88ab)) (q (w 0x160c31f827a8b07 0x200415c81750be2 0x11520bac42f120e 0x5d4268859b07e2) (w 0x158408787610a86 0x1ffc095427b8f66 0x32413044558202 0x1152130c3ed04ee))) (q (q (w 0x1a7213bc0e10b22 0x20423182370302 0x1d842a1824103fe 0x1d2c13086c504ee) (w 0x1ecc2b0818f04f6 0x20602587ad0096 0x1482087c10f09d5 0x3940fc89c10786)) (q (w 0xa7c30785b706b6 0x26dc4e782ff005e 0x29bc2d084a50eea 0x16441f2842f0096) (w 0x984368402f9022 0x18e4017875904ee 0x15841d180c0805f 0x204144810f005e)))) (q (q (q (w 0x3c27580010866 0x150c5758944805f 0x3063b487d702ea 0x282c1f882630db5) (w 0x10bc0ba84d10b2e 0x13ac000818f0b42 0x18ac2dc8376821f 0x8344e781b7053a)) (q (w 0x29c5558b1d0296 0x10bc2e88407050a 0x15bc408810f0de2 0x3c040802f07ca) (w 0x43e27580010866 0x43c3eb85610181 0x3c000818f0096 0x1d4a060c02f09d6))) (q (q (w 0x2c5a087c7690a22 0x1b6a0bac407050a 0xf9441286d90a22 0xbfc087881102ea) (w 0x15842d088250eea 0xde407e857d07ca 0x29c4a08aaa821f 0x1bc42e88407050a)) (q (w 0x1d64408824103fe 0x30408787d70ede 0x10cc040842f005e 0xbe275800f0002) (w 0x2cc2688acb1129 0x17442038a0b0156 0x16c372876301b6 0x1e9c1f287bf0b42)))))) (q (q (q (q (q (w 0x9dc3b1405b8096 0x1d340d287790d8e 0x132c17f831100b6 0x29bc2d0882503aa) (w 0x1c443dc87bf07ca 0x4025802f0f4e 0x1baa017c4eb001e 0xa2c146818f0a0a)) (q (w 0x3c017828d0dca 0x230c5ac400f8002 0xbe27b8b8b07ca 0x165202dc3a70d21) (w 0xe9c34d85430f3a 0x158453785a1098a 0xed40078a631722 0xbe2d5802e8103))) (q (q (w 0x20604083d717cd 0xddc49483570c19 0x22b405380ab0166 0x1b8c060c0db0ba2) (w 0xfb45a18787054a 0x63c21a830f0d8a 0x43e02581710096 0x2ad20bac51115b5)) (q (w 0x115436283ed0192 0x16443c382a506f6 0x1eb40ba876101c2 0x1d2c0ad870d00f6) (w 0x12c0b8804b021e 0x131420b8bba80f7 0x1f5c53785a11566 0x7d45dc410f87ca)))) (q (q (q (w 0x1e0c0d98b8682eb 0x2cc0f683a31586 0x16842e888ad0156 0xebc087818f17e2) (w 0x4040807b005e 0x30437841b3801e 0x43c0d98795054a 0x1ec01783e5075e)) (q (w 0x40c78081001e 0x14740f28ad48183 0x134c0ba84fb08b6 0x7dc0558210821f) (w 0xa2c0c78435021e 0xa3437584d3170e 0x3c03d802f0182 0x1ea060c0810002))) (q (q (w 0x26c3a3410f875e 0x17445f8409b8746 0x43c04d80a702eb 0x400780c100f6) (w 0xe8c3c540018102 0x602580010f52 0x2643d981eb15d5 0x21c2007c04b0e66)) (q (w 0x2c3203dc0010096 0x3fa007c00f0096 0x1182040c00106fe 0x7fc54440998096) (w 0x1d8412081830137 0x3c02580010132 0x19e4000400f8102 0x149c241862c8097))))) (q (q (q (q (w 0x2efc35840818a62 0xa2c00785ab0a96 0xdf42a5822912f2 0x26603d800f0b56) (w 0x16ac2a585811745 0x26461180c1801e 0x16040e1409980f6 0xa2c00785ab0a96)) (q (w 0x29c582410f80f6 0x260c0c381ff0a8e 0x3043ae8be70e0a 0x42d58099021e) (w 0x3c1be807b07ca 0x3061be885c8133 0x2bc05c85c31599 0x1b5c35981010152))) (q (q (w 0x304070817d0512 0xdf403d822904aa 0x16845d940af8a96 0x2e637a872b0e82) (w 0x2bc05c80991181 0x400783e500f6 0x2bc460816c815f 0x26600783a30132)) (q (w 0x217441285110d35 0xe9c1f286950d62 0x2be04c807b001e 0x2bc148805b001d) (w 0x1a44067840c80b7 0x1a6c1208183168a 0x1ec0078001074e 0x16e02d80af0132)))) (q (q (q (w 0x15842d085b110f5 0x1e3414486f10daa 0x1ec00783e50002 0x90404d40af8516) (w 0x14fc2d08b3e8137 0x15f443d809b0ede 0xde413a826f025a 0x29ec3b740b981fa)) (q (w 0x1d7205cc0b9104a 0x9d4137812d0136 0x26c53d86da8137 0x405780b9051a) (w 0x26403d800f07ca 0x2d143ae409b80b6 0x29c5ab8101019e 0x1ec000805b0136))) (q (q (w 0x16e00783a30132 0x148a03dc0930ab9 0x2d6423984bb03b6 0x21ec46085ab0862) (w 0x126204cc7050e5e 0x40258099104a 0x26619f83e500b6 0x1262025c04b067d)) (q (w 0x2cd42258705022a 0xbc46d804b02b6 0x10c419f809908f2 0x3a000c00100b6) (w 0x1e44000c0010746 0xbe29c8b02801f 0x12e0f085c305bd 0x43c8802f0931))))))) (q (q (q (q (q (q (w 0xbe39788c10e0a 0x1cbc01785a91181 0x1e42017c0010f22 0xbc02dc001074a) (w 0x2adc5b389a4805f 0x414035896f084a 0x91429e823d019e 0x1e541fd828b0eba)) (q (w 0x1b0439784f7042e 0x1e441d6869f034a 0x2a0a04cc7870002 0xa2c3ca8a4907e2) (w 0xb543ae816f01c2 0xeb434f8099092e 0x1e2c0008791005e 0x91424e40998e5e))) (q (q (w 0x1e3c1fd828b0eba 0x2642ce85a90f2a 0x43c8878b0f0e 0x1d72017c05b005e) (w 0x3fc16a869f1816 0x16a4017847b075a 0x1e5202dc00f182e 0xeb407f805b042e)) (q (w 0xdbc017800f0b52 0xbe46088a6801f 0x43c883a5001d 0xb0c241846c801f) (w 0x266065894280b7 0x11140e984ff0995 0x255446b89b50e26 0xc7c50d409b85aa)))) (q (q (q (w 0x244c16640af8642 0x11b411d84e3071a 0x17c11f40b988d2 0x43e00087088183) (w 0x45622581d11521 0x4b608280250201 0x5b60b982b90b7d 0x5ce19189911191)) (q (w 0x5f615284871195 0x161c2c285610b65 0x254402f8ae08367 0x1fec5a48a1e836f) (w 0xbb20e1c3fd080e 0x12422e41d187a2 0x76e4f28105008e 0x8362ff86570971))) (q (q (w 0x113210bc33d12c9 0xff44d4425588ea 0x3ee04e80fa84c3 0x4fc28c887f08a1) (w 0x1432131c2150422 0x43a4426f899e 0x9ee2428a6484eb 0x50e0a181cb136d)) (q (w 0x1042148c3d50ae5 0xc4609e8139002e 0x1942190c5671455 0xeac00b80110036) (w 0xdbe1d58650867f 0x113a19fc33f0d29 0xdf609e81370976 0x4f409b848710c1))))) (q (q (q (q (w 0xb3e167839286ff 0x133409e81370765 0x7ac32243b38896 0x4dc0dd83b2876b) (w 0xbcc19043b3827a 0xe5c382432185ee 0x443bf80010cce 0x11621ebc0170036)) (q (w 0x27221f2c45b13e6 0x15e44f083d50bfe 0x129c2b881e5005a 0x278a206c3d70e46) (w 0x149c374441187a2 0x155427986270e4e 0x15d417783150aa6 0xa9422784a5099a))) (q (q (w 0x107c0df813d0376 0x4dc1d984770e46 0x29c20687110377 0x6fe1eb870509ee) (w 0xce44b084410e11 0x109c28b8557072e 0x274425283d90ae6 0x191415281bb089e)) (q (w 0x4dc27b83b3091a 0xf5c3918705027a 0x6ee00b801b0022 0xece2ba85190421) (w 0x4dc152844f094a 0xf5c3918705027a 0x440dd86bf037e 0xcfc38880170036)))) (q (q (q (w 0x6c00883b4827b 0x29a433441bb802e 0x2b0c06a80d30cce 0x33c02282dd03da) (w 0x4e409d8101020e 0x6fc09e84a7067e 0x6c00883d70e46 0x4f60dd818f002e)) (q (w 0x4f609e83a90e09 0x199c09e83950e19 0x16e2a2805a827b 0x6c33482890da9) (w 0x111a0ddc0170022 0x4e40dd85430276 0xde419f80fd0036 0x10145e74139802e))) (q (q (w 0x2ac1ed85c306b2 0x4ee31d80b30162 0x4e4393828d0da9 0x6c0088017027a) (w 0x4f61cb86508273 0x1ada0ddc397173d 0x280c36e41bf894e 0x1d4455c42dd879e)) (q (w 0x84c28b80b30156 0xf3c54a8573066a 0x19644f083ab0cda 0xbd409e81950002) (w 0x1dfc09c82fb05e2 0x1d444d543598752 0x10ec18380ab0a36 0x193455381bf1222)))))) (q (q (q (q (q (w 0x196414c83590c4e 0x1dfc09e81950002 0x2e7c1d5866d0752 0x4e417882f505f6) (w 0x8ac16e862686b3 0x2b2414c814705bb 0xbd409e81950746 0xf5e09c82fb05e2)) (q (w 0xf5c1ac84a705b9 0x19641d18ac90532 0x1dfc09e81950002 0xbd417d8b9f0752) (w 0x47a16ec13905e2 0x234c043c1b9010e 0x47c04384cc823f 0x8ac43c87df05c6))) (q (q (w 0x33400481bf0cee 0x19b416e80a706e6 0x1dfc00086590756 0x13dc0c783a30752) (w 0x65414c82950536 0xbd417d8b9f027a 0x21e105813905e2 0x21e41d480010efd)) (q (w 0x2b0a066c29b091a 0x41c08081db01aa 0xfe42ef411f885e 0x10941e881e7037f) (w 0x79e1a08a15093e 0x10941ea83d1037d 0x2ac08f41bf884e 0x76c31f899f1586)))) (q (q (q (w 0x1f8c335842f139e 0xa5c14a8337067a 0x27840f3867700fa 0x6540008659094e) (w 0xbd417d8b9f027a 0x21c322813905e2 0x47c04a81be823f 0x432c84a713c2)) (q (w 0xbc417a813d032a 0x2cba08fc13905f6 0x19b20dfc8ab0296 0xeac3bf8ac9023e) (w 0xbec5cf83a90746 0x193409c82f105ea 0x65414a84f7019a 0xbd417d8b9f027a))) (q (q (w 0x21c322813905e2 0xbec1d48b9e810f 0x33609c82f105ea 0xf3c1ec89d106ed) (w 0x19342538578823f 0x47c27b887903cf 0x1afc1d18ac90532 0x196414d8295010e)) (q (w 0x1dfc09e81950002 0xbd417d8b9f019a 0x79a115c13905e2 0x2b2408f822b091a) (w 0x19645cf82990746 0xa54066877f0002 0xbc417a813d032a 0x21c35f813905f6))))) (q (q (q (q (w 0x7fc4ab4087876a 0x119c0c1849a819b 0x145c1c241e788e2 0xb762b38a208457) (w 0x199a171c65510f1 0x16ea1a0c0f101e6 0x7240a743598156 0xc12f8777032e)) (q (w 0x25c29083c3085e 0x10bc08281010156 0x53e434885e8007 0x109a0cbc8b30fb5) (w 0x12f4224425f87aa 0x221c3df4373890a 0x14221dac7dd0fae 0xf8400943c38b5e))) (q (q (w 0x10c43ad43d787d6 0x101656587fa87b7 0x1eca206c32515c5 0xcdc19344178746) (w 0xe8c3d985af0a26 0x1e94000854b0926 0x7ba220c795064f 0x170c30180df166e)) (q (w 0x1d02222c5fd0bea 0x16da220c7d70882 0xa7c30785c103f6 0x17543d287511362) (w 0x147421e851f027e 0x12cc2588441027e 0x1e9400087dd094e 0x7ee25281970baa)))) (q (q (q (w 0x12d4327825b0b81 0xc2c2bb425b83f6 0x43ee81eb04b6 0x65c28c85d50f4a) (w 0x10f620b879484b7 0x1fc212dc1cb04b5 0x181c06f82930ef6 0x72c2fe85f50b86)) (q (w 0x85459880b30616 0x56c3ac81f703ea 0x7ec3df825b0e82 0x1e9400087dd027e) (w 0x15d42fc81970baa 0x1e9400087dd0a32 0x1bc20fdc1970baa 0xc2588ae3080e))) (q (q (w 0xe140be83250f7e 0x404005841306b6 0x22bc03280690c82 0x7ac34687d706a2) (w 0x4fc0fd820f03d2 0x1e9400087dd0f2a 0xe08981970baa 0x1d040ad83270769)) (q (w 0x83c3ac87950006 0x1e94000813f03f6 0xe25281970baa 0x1bc43ca81c3082d) (w 0x1e943a081e903d6 0x184387417d8baa 0x26dc1da88ad0f92 0x9043df89ef0de2))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c001817d02b6 0x7ec107875903fe 0x17543d28001027e 0xe2fc876f032e) (w 0xed427b80950889 0x4fc0c7815b0f7e 0x1ffc32e40958fba 0x2a404a874100ca)) (q (w 0x22b414285d1025a 0xc36886f101b6 0x4fc0fd820f0eb2 0x65c2ea87a50002) (w 0x25642886b08007 0x10c412a40038006 0xec04f829682fb 0x65e1d18746813f))) (q (q (w 0x1d1a0e1c07d0cf5 0xea400741fb872e 0x14e449782c684ab 0xa4e25e8afc84b7) (w 0xb32193c15d06f5 0x166a1bdc951036e 0x109c3a543b59496 0x105e1e783370852)) (q (w 0x10a63a182890db1 0x9d2220c4bf15f9 0x111e4018755072e 0x8ea22ac59f13d9) (w 0x8ee2a4820701ee 0xb0603982c10bb5 0xa941b180bd06ed 0x125e52a810488b3)))) (q (q (q (w 0x20cc26c449b8202 0x22c08d808c8973 0x10bc0ed8ab8811b 0xd6605983588237) (w 0x2ec2057c31d015d 0x20b2262c8ab0a32 0x133e47b80b3004e 0x13ae35080b10d85)) (q (w 0x9ba279c0b10e8d 0xec402a82ef0656 0xe64163853313de 0x14ec12783a90922) (w 0xa6014829e80ab 0x9be06880d716f9 0xa7e06880d71139 0x1f3a195c2850b81))) (q (q (w 0x2c021d8c547058a 0xc5426683c71472 0x118c224815f06ee 0xa945fa8363017e) (w 0xec45ca86590a8e 0x218a266c4770862 0x8c42e4436786ce 0x8fa110c1ff0442)) (q (w 0xb32118c547030e 0x236407b801d12b2 0x1d6c234823f0662 0x14dc44c856b002a) (w 0x151c21881ff06c6 0x7060de81c10036 0x9940e080bf0441 0x151c1b1853704ce))))) (q (q (q (q (w 0x8920e0c1ff0862 0x57c22581d5017e 0x7fc2188187038a 0x8fa110c1c10036) (w 0x151c11081ff013a 0x112c0ea822484cb 0x158c00e41d582be 0x279c4ea42679116)) (q (w 0x28c166853704ce 0x7145d7823101ee 0x11a4198826503aa 0x6c0e082210eb6) (w 0x7fc2188547002a 0x1c741bf83108383 0x17411f41d58272 0x7fc23282cd0443))) (q (q (w 0x1942118c4e30a8e 0x99e0c4826582c6 0x1196226887d0529 0x8c4236818904ce) (w 0x151c0ea84310382 0xa5c0b184648463 0x10c423484670312 0x99e2a381d50382)) (q (w 0x58c043c0870cc9 0x8843ad446788ca 0x7fc21884670312 0x119e2a381d50382) (w 0x13341d1819f0d39 0xc33384490976 0xec45ca82a517ea 0x1344233823109c2)))) (q (q (q (w 0x8c60e0843104ce 0x9942324267872e 0x1c1413384310382 0xb2c3e741c184ce) (w 0x8c40e082658a8e 0x4e438e41c18862 0x11dc239878e8273 0x11dc47e42318382)) (q (w 0x70611881c108f2 0x13d2118c6870e75 0x1e12133c56d05ee 0x2f6c39e42f78002) (w 0x13b416e801888cb 0x119e079893c85bb 0x48408084f30d81 0x6f4215811109b6))) (q (q (w 0x73c53c81650632 0xedc61083e3089e 0x70406780f301f2 0x11dc4588a990032) (w 0x624218854708da 0x48612b82348223 0x8fc0f8820f17ad 0x704610844f027e)) (q (w 0x62421885471532 0x95a088c0870222 0x81411f823701e6 0x13bc08884c9038a) (w 0x151c54c88b108e2 0x640c481c10862 0x1122088c139010e 0x30340e241cf9842)))))) (q (q (q (q (q (w 0x11e452c8baf02ae 0x70461081210a8e 0x4e41d2818900ba 0x289a090c0870222) (w 0x2de4610817d1486 0xb2c0e08121076e 0x21c088805d058a 0x73c528817c8223)) (q (w 0x48623a84311842 0xc4e18b8313144d 0x110218bc0bf087d 0xc142ef4319854a) (w 0xf8e19189910af2 0x11e02480470b79 0x10ae15e855f02ed 0x1d343a9898d0ead))) (q (q (w 0x1fbc551889c887f 0x14ac2b48b968883 0x132626e880088e3 0xed20bbc1770459) (w 0x4e21dac5530a2a 0xdfc09c437d86fa 0x133623c8c0686ff 0x27a1a0c0f50681)) (q (w 0x31418b409f826e 0x26e2ce809a826f 0x10aa18bc0c715f1 0x2ac5e1404f809e) (w 0x13ce18186428857 0x2e20f3c54703cd 0x2e6404340b98a8e 0xa8c14944f5840e)))) (q (q (q (w 0x13ee2a1895a8527 0xb3a27fc013010d 0x562a4801501ee 0x38446e840d0705) (w 0x103655a844c859f 0x211c282cb0f0389 0x8142824511969e 0x81428845058a66)) (q (w 0x439f45118472 0x157614486ee8a47 0x1bba2afc0db0ddd 0x5bc3f345638ba2) (w 0x12561e784948ad3 0x2e22b6c28d0ddd 0x249a05cc18305ae 0x96a16bc0e107f6))) (q (q (w 0x11a12dc5a309c2 0x228c3ee4047808a 0xf1c1018a330a7e 0x20dc50b876d0cb2) (w 0x10c439181c1172a 0x15f61b082b5054a 0x8142b583611465 0x25dc51c81c51602)) (q (w 0xc6421887230a8e 0x302c3d8456b8526 0x1e8c1d586af0746 0x1f742b5876d072e) (w 0xf84313458192a2 0x59451b803b0d9e 0xd843d8857d0eae 0x1db458080e10746))))) (q (q (q (q (w 0xeac2b582930d5e 0xb143d18bf50632 0x15f62c082c3057e 0x160631389d51641) (w 0x160e1518b410891 0x1e4a180cadd0601 0x7fc42a45878756 0x40438d81068b17)) (q (w 0xbb44b0825e8b23 0x97e34283f907e6 0x108a259c4b31629 0x1324487459587e2) (w 0xe02264c6250cc2 0x185c4e645a19232 0x7ec3a445ab8bfa 0x299c01988608b63))) (q (q (w 0xf5431245b38a62 0x2de41c68a988b6f 0x16ee0aa8a808b73 0x2d2a2dec1cb1629) (w 0x2edc2dd86bf040e 0x1be43a3848310a6 0x8aa2ddc18303fa 0x1114492889d0092)) (q (w 0x6ac0ab874d147e 0x1840e38483031e 0x1d5c0968285020a 0x3dc36c8749088e) (w 0x210434c8183019e 0x2442dd818f0452 0x60c0fe8207135e 0xec429989ae8123)))) (q (q (q (w 0x16fe0fe81830906 0xa741bb84170fc5 0x1b642e8843f014e 0x10b42df80f90e92) (w 0xec403980811076 0x60c0fe8933058a 0x63c11488410d32 0x20622384830b76)) (q (w 0x1afc0aa80790355 0x120c0c180910102 0x2461c387488103 0x136415a82c307e2) (w 0x5560fe84ef0dfe 0xfc41c882b50121 0x33c23884d9108a 0x60c2418bb5135e))) (q (q (w 0x2460fe86f90102 0x13f421c81e50b55 0x1c0c216874d094e 0x13843a988eb00b6) (w 0x71412c809109a2 0x2104223875702aa 0x11c40c782290b76 0x120c5da89af019e)) (q (w 0x7f437c80810306 0x1384048405b8042 0x28c519409183fa 0x151c49984cd0d7e) (w 0x120c5da89af08e2 0x7f437c80810306 0x7b40e181aa8147 0x60c051805b02d2))))))) (q (q (q (q (q (q (w 0x2443a980810906 0x2a8c24d405b8e8e 0xfc43a584131352 0x24fc2cd8bf70b4e) (w 0x2a2c0c4852b0a66 0x95c27086f91076 0x1d2434c874708fa 0x200c3aa82750eae)) (q (w 0x7ac3a9854703fa 0x2782040c05b0e52 0x19741a8850d094a 0x13842e181e90cf6) (w 0x9d43ab874708fa 0x1d4c0fe88030eaa 0x24602d872903d6 0x1afc0cc8207069d))) (q (q (w 0x24401080690292 0xad4162892b1546 0x1a6412b87470102 0x200c3a487290a8e) (w 0x166a040c3ab00b6 0x2462968357141e 0x2a32040c0810e8d 0x1d1a051c1c51132)) (q (w 0xad404880a30632 0x138423989510176 0x10c40fe85470df2 0x2f4c040874d0e92) (w 0x16d202dc05b0e52 0x7ec02d40818ac2 0x2ee407869880b7 0xae420989a9092d)))) (q (q (q (w 0x1fec1fe80db0ba2 0x1d1c22387570b62 0xf8c21341558e9e 0x1b620e1c3d902d3) (w 0x1d2c05d805b02aa 0x4b4565405b832e 0x108418285728177 0x104c05d415587aa)) (q (w 0x2ee1fe87fb01b6 0x8f202dc05b0851 0x22f20cbc0c30682 0x2fc30a41fb860e) (w 0x96650186ee83fb 0x20d2077c0ef0015 0x29fc1134275805a 0x179425142279262))) (q (q (w 0x22a14ec02b02a2 0x9fc02d40838106 0xae626883ca84ff 0xc7402480bb1561) (w 0x28c43fd8425156e 0xc1e096810507fa 0x21a1a0c0010fa9 0x1bba1a7c0f901ee)) (q (w 0x73410a43919272 0x1aba1e5cb15039b 0xf3c31343e38b0e 0x10a655b83dc882f) (w 0x1e5a21cc0010f35 0xc24014443f8002 0x26aa014c9b7119a 0xf5448b43098612))))) (q (q (q (q (w 0x10c45ae817c888f 0x1e4a238c16508ea 0x2e2239c4750ad6 0x25dc1248b830a0a) (w 0x83a05cc43108ea 0x70402d849783e2 0x14ec40e449b827e 0x26a41b881228947)) (q (w 0x3dc04e80a1140e 0x128c14a8239013b 0xf4001828d0936 0x112422589dd022a) (w 0x1a4c29d85010a9e 0x11d421882c70172 0x29423140a18382 0x27440f837506d6))) (q (q (w 0xc2ec830d051a 0x112c28989dd022a 0x2e427186930a76 0x11d421882c70382) (w 0xac41b3801c813b 0x27425f84bd038a 0xb1c27189770a76 0x28a204ec4750862)) (q (w 0x14ec04e81890442 0x21940e2409d8142 0x9ec1b984bf0026 0x25dc29d809d144e) (w 0x10c416380b909c6 0x1b8204ec1c108ea 0x9940cf80a1851a 0x112422585d90006)))) (q (q (q (w 0x81c10281c5097e 0x25dc34984d1013a 0x27623a8431058e 0x14ec04e839903a9) (w 0x2b5204ec47308ea 0x10d40f582110156 0x2dd45bc40a58f1e 0xa04090801c822b)) (q (w 0x14ec23182670ace 0x11c40de81b90862 0x7c405241218382 0x236408882f305ba) (w 0x21c0208a290592 0x11c40dc81c70242 0x14ec08a88f101fa 0x10c416381c100b6))) (q (q (w 0xe641d4809d08ea 0x5f40ae84c0814b 0x57411880a5055e 0x29404e82af02fa) (w 0x44402b808a8223 0xcc1cc82cd08da 0xc4c157806702fa 0x11d4218853b05de)) (q (w 0x294006809d083e 0x27423a84311102 0x2ebc0514057814a 0x15e1d4805680cf) (w 0x27621885b90229 0x15c052c0ff0f09 0xeb41d483990382 0x14642ba4057913e)))))) (q (q (q (q (q (w 0x15c1d288048223 0x1a4c1d281708243 0x15e02b81210862 0x2745a583b109e9) (w 0x227c02b82490172 0x45202bc43108ea 0x8d42998771071a 0x60c124853b046e)) (q (w 0x27644f83a90902 0x15e205cc3ff1805 0xea43c74115879e 0x97a091c1eb0243) (w 0x274017417d8f96 0x171c12f402f8752 0x6264cd805a813b 0x305a0dec3a90f25))) (q (q (w 0x139402a41d5874a 0x88648f889e80ab 0xe64052c0a50f25 0x2874125847b05aa) (w 0x8c61d4889f005e 0xbac5918269126d 0x16c2aa8147033e 0x9961d487888497)) (q (w 0x13dc02b84530496 0x227c16a823111f2 0x8c6017847b03aa 0x22cc1188221114d) (w 0xbc0ea847b04b6 0x8f447589148443 0x23ca118c1ff0192 0x754017889f0df6)))) (q (q (q (w 0x8842d4879284b7 0x92c3974267805e 0x114c105878904b6 0xbc0ea84f700ae) (w 0x152125c26711e6 0x8c454d89ef02a6 0x8842d481d500ae 0x227c12281ff0622)) (q (w 0xeb4017847b0a76 0xfec1bc89a90d82 0x16c13388f303aa 0x168c45983a90496) (w 0xa9a017c02f0442 0x31402d405587e6 0x31607089f080af 0x13fa110c0130e41))) (q (q (w 0x12ac2d242318032 0x8c600e82308497 0x882064c0c900b5 0x135c25742218032) (w 0xbe5a8802e84b7 0x99e1ef83e90461 0x16a140cbed0705 0xa0c2e0424f849e)) (q (w 0x2b542588628854f 0x2b405a8aa1113a 0x215c2bc85170aae 0x2b60f983350aee) (w 0x2b42bb831d0fc9 0xabe2a988c4816b 0xc1a08fc11f00b5 0x104c36b82b181b6))))) (q (q (q (q (w 0xac620982b0858f 0x17f2164c87700b5 0x16f416f42cd8ffe 0xac61fe82b085bb) (w 0x16a175c3d91205 0x12b42bc42f38b32 0x80e101805a860f 0xe1a186c3d10845)) (q (w 0x2c460a43119596 0x15d40e48b2e8627 0x86c0d743678396 0x8c2e1436b8356) (w 0x41c08c80dd01a6 0x1822011c12b0202 0x8c080825d024a 0x16a011c11703ca))) (q (q (w 0x54c02d411784e6 0x496111805a8233 0x16a095c23d00b5 0x89402d4153848a) (w 0x2fe05f805a8447 0x16a065c0cb00b5 0x93402d421b8436 0x5660ac805a844b)) (q (w 0x16a11ec24100b5 0x7fc02d42418486 0x806100805a83ff 0x16a0adc15b00b5) (w 0x58c02d415f82be 0x90e105825682c7 0x592122c20b04a5 0x82c13e41658416)))) (q (q (q (w 0x87610e805a849b 0x16a129c26d00b5 0xb5402d4257918e 0x9b646a805a84bb) (w 0x16a139c87b00b5 0x18bc02d427d926a 0xdc64f7805a85ab 0x16a1b9c9d100b5)) (q (w 0x82c53343758e0e 0xffe444805a871b 0x16a236c9d500b5 0x2b7c02d41a5834a) (w 0x30e061805a88e3 0x16a16dc2db00b5 0x2b6c02d44739052 0x11ee426805a88eb))) (q (q (w 0x16a240c74500b5 0x82c128449b972a 0x826105820884a3 0x16a10fc21f00b5) (w 0x82c13d409b8136 0x3fe10580fe84f7 0x16a066c0cd00b5 0x4dc02d41c18382)) (q (w 0x26604c805a826f 0x16ca251c58b00b5 0x65c02d44ab8416 0x12b6490805a832f) (w 0x16a113c22700b5 0x82c05241fd83fa 0x16e1b5805a814b 0x82e1f083eb0461)))))))) (q (q (q (q (q (q (w 0x14fc2cd80810b2d 0x2b61ec80ac8103 0x2b41fc80b50841 0x284c35540ad87b2) (w 0x9f422640b58d4a 0xc1e1ea830686d7 0x2a8c44e87ff1789 0x1fbc14382df1192)) (q (w 0x78c5c244b183c2 0xe1a0f1c92b0b86 0x18a2260ca830a16 0x2cc266c89d156e) (w 0x139600086ee89c7 0x1122277c1c10311 0xa8e15184bd090e 0x12d227ac1d302c9))) (q (q (w 0x15dc2ba84b58616 0x140613485de89ff 0x1416246815b08a1 0x15e42ac84a71611) (w 0x65a19ac577066a 0xa243d2875f0a86 0x12d20cbc6e1051a 0x6d459189e1028e)) (q (w 0x2b4c25d81ce896b 0x1fdc35041cf87de 0x98a1f7c6c30f46 0xa4c168450b814e) (w 0xd1416042ef85de 0xd8c110838d0532 0xb0624382a506fe 0x1ab21c6cb570ed5)))) (q (q (q (w 0x1466344873d0012 0x1cfa29dcbdd0d41 0x98c345854f8012 0xa941b08627014e) (w 0x109c29d83cf090e 0xeac1cb833706a2 0x218427a84488ad7 0xa942b5850f15a6)) (q (w 0x13d61a2834b090e 0x745808299023d 0xd141a5850f0032 0x1a3c00486b88a1f) (w 0xf642a783e28013 0x29c06486710012 0xf3c27a850f142e 0xeac152837f084e))) (q (q (w 0x189a004c351066e 0x14c403583df132e 0x1a8439881950d02 0x2425d80010892) (w 0xe5c24383ab054a 0x261a2834b06a2 0x1ae59880a7082d 0xa94243819584c6)) (q (w 0x240ad813f082f 0x656152819489eb 0x1af2035c06b0429 0xf6429d86c316ae) (w 0x189c05380c9084e 0x8f453083970756 0x298428586268a1f 0x121c27a81b10a1e))))) (q (q (q (q (w 0xa9400482e1066e 0xfb41ef81ce89eb 0xbe609f82f88a17 0x12ec4dd85050892) (w 0x1e8a287c487054a 0x10941e7850f11f6 0x13d40048337084e 0xd841104009872e)) (q (w 0x121c13144f586c6 0x189c1f086c48a1f 0xeac35180a70162 0xa94287c50f0a77) (w 0x2421f87b11592 0xe5c1a5834509ea 0x103c0f1454f8746 0x384082812d008e))) (q (q (w 0x1d8414489df0cea 0x6c40d5823d02d6 0xb84243854f02b6 0xd4434183ab0d46) (w 0xe5c56483b90f2e 0xd2c1a284f50012 0x7a434141e38746 0x13d4004873306a2)) (q (w 0x261d1834b068a 0xb861f080bd0c4d 0x1ec2004c1e30011 0xa941cb843f0a1e) (w 0x17c02d41e38746 0x2fc34e807305ca 0x121c152862708e2 0x1ec400481150746)))) (q (q (q (w 0x12941d18397087e 0x78c02dc2a50a0a 0x78e0398a7480bf 0x1a8c21a830f0d89) (w 0xe8c1cb87970756 0x2f417a430f831e 0x78c1bf830f018e 0xc3e15284870012)) (q (w 0x129418781150c4d 0xa945b684511592 0xe5c21f87b1090e 0x17e1d1805b00be) (w 0xe5c21f84170f61 0x17c09f83a300b6 0x17e09f806a80b7 0xa8c19382c102b5))) (q (q (w 0x16c298836110c2 0x90c482405b890e 0x1d841c280cf061f 0x28e415a87a915ce) (w 0x12ac151822105ca 0xd5c298836306c2 0xea424382a50a4e 0x1ccc1cb87970012)) (q (w 0xeac1d186a300b6 0x10fc02f87b08443 0x17e11083a3072e 0x14ec37185d10f2d) (w 0xe5c1d586a30442 0x14411f42218746 0x2c52028c2e500a6 0xa942288053894a)))))) (q (q (q (q (q (w 0xe5c21f87b1090e 0xb921dcc05f0746 0x166c19786e316de 0x2b241dc87b309ce) (w 0x2db4430852b0442 0x121c152805f16ee 0x1a8c1cb87970012 0x2b2202fc3ab0746)) (q (w 0x88629585670546 0xeac35180610659 0xcb61d183970f2e 0x1df202ec05d0181) (w 0x2442cd846d0a56 0xb4450484e7076a 0xcb417282b500ba 0xdfc0e081ff0f52))) (q (q (w 0x1e5c0048487054a 0xe8c1cb843f0f62 0x15a43d4409180be 0xa9441082b5057e) (w 0x16c3998009090e 0x1e5c048876101c2 0xeac1d186a3072e 0x19d426888d08183)) (q (w 0x1ccc3d4816f159e 0x80c29b42bf81c2 0x254424d84f5052e 0xafc2188293036e) (w 0x2443b080c10442 0xeac351848706fe 0x16c1d183970f2e 0x2dfc0cc405f80be)))) (q (q (q (w 0x1ea4070816f0ad2 0x150c29f813f0ec2 0x1e5c004805f16ee 0x1a8c02d8733072e) (w 0xa9424383ab0746 0x1e8a02dc3a302e2 0xb14172405f962a 0x6645bf845c8123)) (q (w 0x1a5c35380c182de 0x1f1c15886e682e3 0x2424382a50182 0x24aa060c00100b6) (w 0x220c00584131196 0x271c096816d0386 0x30439b873f0202 0x384000805b00aa))) (q (q (w 0xeac243800902e2 0xa443e340c1854a 0x8b402a8457059e 0x145428e80e111ba) (w 0x15d435741718a36 0x2a8422484a502e2 0x147428a851b085a 0x16c24382a50182)) (q (w 0x17d2060c0010756 0x72426e865b13c2 0x5bc4be845b056e 0x13dc34b86a70d5e) (w 0x147c46588dc82e3 0x8860708675045a 0xac436b816f0dcd 0x12940b8855d0442))))) (w 0x4fc4308451085a 0x121c1d582a50182 0x4145805b0012 0x183)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(1,17047003262),(2,215419098289421141386253713412),(4,1085493418305069177),(5,1918587496001439842308),(7,1139536063473451095),(9,119860593524869),(10,569519521387309359252769267859),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,4649088463912181112852),(20,1459222910895161353),(23,2040039),(31,5111761501465224958596606862622853),(35,47832446869511),(37,571979693872431108),(39,459410047710330919),(40,4990047229548098443637415975731335),(41,15905841277),(42,53332421566486),(43,10268876852),(45,1085493417767542880),(46,1107994922022486151),(47,1135024762365247574),(51,5172588922933320084013672874475682),(53,8449554652190030077988),(61,1033125767164584837124),(64,77078171666487937781727454),(65,7674552679528794226821),(67,131951194325124),(70,7674552685026553741448),(72,70126220870269782511911047),(74,17046683672),(76,1031425481684066356),(77,77078356174431381487894580),(78,37783101264014813886988292),(79,896314743211597958),(80,14362337366),(81,631419243840500862888850063522),(82,8523359642335434473525),(86,37782510923150869070675997),(87,56630687965263),(90,8855464059666898124824),(92,572019281593360460),(93,31133418928798801221378073),(95,10000425012),(96,596756620619695235330097209399),(97,1031424930250530868),(98,117651435364375),(100,10537312308),(101,10000310324),(102,9408965501757622247476),(114,51682885427219),(117,391843407506776071),(118,508956241151230007),(119,15717548459156403866714118),(125,963853893275656326),(127,1139537709519003701),(129,391835709247488007),(133,26374234156),(134,9224371956933029240979),(135,139102583545977),(136,8389492787),(138,14832083052),(139,103915459944500),(140,95119098552372),(141,31133566358612559899279364),(143,63475837256996001871011892),(144,16712073328),(145,16712073257),(146,828760198978109492),(149,1107986675685048372),(150,1677901829),(151,140204713058535),(152,1071983720276877513),(153,3320801288470640820242),(154,4686036006804967399511),(155,81922609283096),(156,1966243),(157,8214690355266556165292223898001429),(158,118207298977924),(160,27113021481),(161,56631627194409),(167,563005484932964393),(168,10773348923201055662084),(169,136901614297140),(170,563017030140936269),(172,92919806599220),(173,125905424130100),(175,125905692565556),(177,125905155432500),(178,774711505958502453),(179,1026915284316102788),(180,563003285910011982),(182,463918594066161671),(185,26576134236),(186,123700896800788),(187,88859811125191751070040070),(188,1253406),(190,37783101264014814356889604),(196,8412152194057900466201),(197,609136625549358428175966994566),(198,74357424237336549335089320),(202,70126147092300682163036196),(203,8449572657244570042420),(206,9076622334259930308633),(207,572025879535558743),(210,140754468184116),(217,76473708756679523212951740),(219,1148550411634647175),(221,119861197521100),(222,16913473660),(223,563012082606710829),(224,127008962437172),(225,563003285775695901),(226,102266259734690),(230,59926940852244),(231,4888635187877549298316761127026844),(232,15053106167432971141196),(234,2039904),(235,1116958684795887703),(237,463926293533237255),(238,131957436235919),(241,70125372315538792245436551),(243,5030631864864080937448332884230327),(253,68727664648261),(254,1134989028707237940),(255,12282388532),(256,12550823988),(257,12013690932),(260,5071211535724672334564730135298101),(261,131956228079773),(262,4575283477620034322476),(267,508967237811183693),(268,11274739752),(269,101715899752500),(270,103914923008052),(271,8449514110450488377396),(272,574467049787510279260929835033),(273,846774597487591476),(274,101716168220724),(275,8560320677882342178868),(277,67625804152854),(280,131956026753228),(282,101167352037526),(285,968375087236694163),(286,101717107875892),(288,101717107744820),(289,1116994423688986677),(290,1116994424628510773),(293,508962286652989476),(294,138551149953077),(295,136901614182452),(296,9335092916379678318617),(297,851275997957562420),(298,1139547610224590935),(299,1121496923536261172),(300,1134975282328600663),(301,38388006967750691788636218),(302,1153058409375260724),(303,1837537375027994711),(304,563003285573984285),(305,8560320682276428357652),(306,16711975012),(307,139104328851662),(308,69827176439887),(309,1126003273486491802),(310,828760199582089268),(311,198175427712442372),(313,1139514621251829812),(314,405366852517666837),(315,4169428079252424859673),(317,616566985794377865345715175477),(318,1022418281489924148),(319,9408969982263881269300),(320,252566065176379990021716885508),(329,1085494519158907081),(330,887298196832829572),(331,896305396087570564),(332,950348591616016516),(333,124804368744580),(334,3689596536913356169237),(335,1787946096174227460),(337,1085493419445952713),(339,26105798700),(343,138004615110748),(344,563003285573984281),(345,1026932878649892996),(348,77380550699844485642551407),(352,596756317982457017844045479989),(355,50779496546733699465805849),(356,846777896961876020),(358,2140020486878508785670),(360,1035945575865442438),(362,990910128676118580),(363,38387195238940656766623769),(364,463922444504342535),(365,9408924967159872192564),(366,27113021565),(367,27113021484),(368,8449595189539579863187),(369,76171182117838041390915780),(372,1022417732069793942),(373,563003283292266516),(374,224306412503116),(375,72846230204450200440332422),(376,923326993851793540),(377,136901479809076),(378,932334193106534532),(379,139102583849081),(380,1022438074846847029),(381,986377388634980484),(382,119860593524899),(384,123325043930958643830816797),(387,68727060832333),(388,490930293943975942),(390,68725987065947),(391,74961186166357215249874997),(392,255044061170355068633044107268),(393,29140078272537),(395,8449347462419258081413),(396,1085494519158874285),(400,140204243116195),(401,8389361709),(403,1031448572972048517),(404,29138736021509),(405,26105708575),(410,309519165370188809832249991172),(415,1335320),(416,1080932088410931287),(417,1253431),(420,47832312782867),(423,1080982120351064196),(425,2069038538596132681390505773563943),(428,1769943792292634630),(430,77078097884011393944461478),(435,8389042221),(437,70126147029240944149037108),(439,84122438516868),(440,6789203555527171481652),(441,81922609283100),(442,136901479686196),(445,77077913371533560258347208),(446,139103590449315),(447,15369576611),(454,9150404781668655374356),(456,1134976932334239774),(471,1843255),(472,8560329705973458854023),(473,68726724927508),(479,15033171992),(481,5152356036069617338078157078266064),(485,572025875709927444),(491,121509860581509),(493,8560329707622524969126),(494,4575211414528572620828),(497,16912449560),(498,12027772588649064611918),(499,77078356093389128183595165),(503,76170222544830296958353461),(511,828762947757178932),(512,53331683303455),(513,29319956398884815936897068),(514,2089328376747784434528494993686532),(515,50033617788953),(518,8560320695475333529748),(520,68726725288027),(521,51682885181459),(526,123160269340877),(532,37480279499793302372859932),(533,29139474259987),(537,15436906723),(539,37782953708079925550268453),(540,1139537163924217958),(542,17046683744),(543,1139533865389334624),(544,14647106630234899947538),(546,277324865076522292687776399364),(547,314474553005990655443782287404),(554,140204713058509),(556,1031445274437066899),(559,391843405828898823),(560,15033172023),(561,1126035161940942995),(562,136355549347960),(563,8523224525002509590663),(565,1071984270166769830),(566,66498668616648500001685556),(567,1148554810352246968),(569,1040432129505411124),(570,1031427681043161140),(573,9408979025202364358708),(576,77078171616918100075544628),(583,9335174032860353470648),(586,666588276429840420),(587,12012920868),(588,2080968),(589,8560320698774203703348),(590,55617339782623201728381015),(591,68725986926609),(592,62128917159965),(593,7932928714642998607924),(598,100616321048628),(599,4612194985114704920634),(600,572004984183562265),(601,69827377799213),(602,110016861775403971802210345),(603,69825498636367),(604,631424986791600399434116333730),(608,70126220505419381507285014),(609,69822882358438749249249304),(610,563012079385419817),(612,2555860941575939417743612761915436),(613,1080994217999302828),(614,29319919518907463507165188),(615,30240126738437),(620,1148555359906676919),(621,1843224),(623,4649079462213773115436),(625,1967626491485306554723745086455814),(626,68177841807390),(629,7895909108658213396501),(631,69822218027972258880102425),(632,17047027752),(633,4575211414528773963804),(634,14161658060),(637,77380661380303427321823394),(639,13429792702691701194796),(640,38387896215217108406452268),(645,626470506219354898182767755468),(648,609139345558476425365212643478),(652,9150341748869884215316),(657,756672915240050728),(686,16912449591),(687,1134975281656963095),(689,1134975281656963092),(690,1842001386330562566),(694,16912474236),(696,68726725320772),(701,62871743462225144571822214),(702,623994626140793147579660828796),(703,4685981954812741795869),(704,38053614029451592594238948911829237894),(705,70126147164360480325681288),(707,16912687228),(712,1842020079102009364),(714,14966071388),(720,4169450601101000327247),(731,14942425702990713929806),(737,222652312633348),(738,77078319285482021289984222),(739,224851335888900),(743,3252489),(744,47830836387860),(745,3350793),(746,17047412862),(748,108312969494662),(751,405366852517576748),(752,123614657439076978249580550),(753,3219749),(754,3252517),(756,3350821),(759,3252519),(762,26374258732),(765,216060075294796),(766,27112456236),(767,27448000556),(770,454905347363381254),(772,567485442510127134),(776,1148553160883462366),(777,123616465476733266517180420),(781,7932928714643804070023),(783,3252551),(784,3318087),(786,222657145061452),(787,1031445275041407124),(788,217709342736460),(793,247725469846462489),(805,110621361578709332366499878),(806,1026900988382969956),(808,109960961769604),(812,1134987379439861884),(814,27112456233),(815,1143994578694602878),(819,963850593599782998),(820,819735405523927094),(821,1035908187637710950),(822,684627416702812184),(846,1008886589873487968),(852,441403896880578610),(858,69825498677335),(861,139648177528856),(878,80273342496798),(891,69822255308813959751778391),(896,238714970848673796),(901,77380587629366377950445736),(907,633902377326298265033976938658),(908,238714972258074630),(914,68726255394893),(918,1117012568181407864),(924,572025877991931983),(936,391858250309730311),(953,1153061709319733421),(959,1116972980930379896),(961,1638582),(981,391843405828792327),(987,3763397029504903077894),(997,1842020078028251140),(998,9150490359409638965264),(1012,68725987065933),(1013,17047142526),(1014,1071984270166614182),(1015,22541934731269),(1016,51682885394454),(1017,29139809804293),(1018,8523849820),(1019,563003283292266521),(1021,436896997308620825),(1022,1148557009912430812),(1027,16644251768),(1028,1253496),(1029,6752265019837868179496),(1030,983064),(1034,29138400387077),(1035,15033639008),(1036,1253472),(1037,9335137994716479037636),(1041,12215066678),(1043,9335174025161020473470),(1046,30240126828564),(1048,222104905916452),(1050,405366852517666820),(1052,1148519072331612310),(1053,9408924972109151125670),(1054,1153060608666992797),(1056,833250047327371304),(1057,69825498636368),(1064,17046904958),(1067,3691421716),(1068,55528894308372),(1069,60480052420678),(1070,10200997912),(1071,55528894382121),(1072,1044961022799585444),(1077,572010484829143110),(1079,5608247095405817937944),(1082,684594975807307799),(1084,76171182117838041390874820),(1086,1044961022799282309),(1089,3691421732),(1090,30238650343444),(1094,16644489336),(1096,9224480046622017282231),(1097,8523224525002107052182),(1101,16711860310),(1102,218254266122244),(1103,16711598134),(1104,30240126844950),(1106,16711598207),(1108,1080989268317282413),(1110,47830836387848),(1113,17047691390),(1114,13423263871),(1117,10133643284),(1120,16107765801),(1124,26575585324),(1125,574467049787510283661124100121),(1127,13422813239),(1134,391858252256043033),(1135,70126220757660545743331415),(1136,1148553160882610271),(1137,1148557009375428796),(1138,9999425558),(1139,1153061709319946478),(1140,109957673115735),(1141,117657945956485),(1142,16107044960),(1143,631419243840446821342454792354),(1144,2039832),(1146,16106463262),(1148,2039894),(1151,508966136890122311),(1155,60480052568102),(1156,572010485164728400),(1157,109957001453591),(1158,572010484829044787),(1159,33853944789827131569438764),(1165,463893304023654407),(1166,2140070034720747085828),(1169,69827377872990),(1170,68727664943205),(1173,47833453633555),(1179,4132570628149905670188),(1180,69827377856604),(1187,1139547611097129129),(1192,1148550411634647238),(1198,1153061708849987707),(1200,1837530776884428881),(1201,123315119582654135588864081),(1205,53332488708127),(1206,1139547059999326328),(1207,69825498669085),(1208,8389492835),(1209,68726725320740),(1213,1761310),(1216,16644038776),(1220,1324087979945549833),(1224,8389361723),(1225,1148555359906676951),(1226,9150125545847375052825),(1232,69825498677279),(1234,4132476041012858945552),(1236,68725987065885),(1239,1148518522240155798),(1241,47832447000584),(1244,243222970603241490),(1245,9335137994714801275044),(1246,1148557009375445207),(1247,56629546868774),(1251,56631426293839),(1261,486444291670548557),(1263,47832447107091),(1264,8389492795),(1268,120960709066900),(1274,15100739608),(1277,9076626847213796319401),(1278,15905824860),(1279,8389402715),(1280,2271852729299684337490630247784454),(1281,53332488675359),(1282,756658070088245288),(1283,139652338819167),(1284,1035950524204638342),(1288,9445872513900143747292),(1289,68727060865092),(1292,1153061709118619743),(1295,53332153073695),(1297,9335174032860353700024),(1298,68726725287965),(1302,563012082741321796),(1303,1153061709319971038),(1304,68725987041367),(1305,9224480049372071608498),(1307,29139004497942),(1308,9076883578784056991945),(1309,9408884439714182586569),(1311,26575470623),(1312,463926291520200745),(1315,1062977070777835684),(1316,140204713124062),(1318,1080994217999245484),(1319,9335137996365948010660),(1321,15302312036),(1326,8781695141207319584934),(1327,1135039063399170237),(1328,14831853648),(1332,968374537145335958),(1333,1148557009375502556),(1334,9335174032860353724600),(1345,423386197419933718),(1347,563012082741321764),(1348,1040432681274720422),(1351,9408924972660920205478),(1353,109957001453588),(1354,68726725247027),(1355,88859848212345678522023942),(1358,981897982155882520),(1359,3763315956463528099844),(1361,47831507476487),(1362,139652338819164),(1364,1080973868241920017),(1366,69826371084375),(1370,124809335308436),(1371,6510329933),(1374,405366852517576721),(1375,4132476041012858945594),(1376,8892402627796626940069),(1381,31133160660864922755940356),(1384,83568722632727),(1385,124809201172684),(1388,55528894382125),(1392,1148550411634647206),(1393,3763541157889266212870),(1394,463901001746030614),(1399,15033876576),(1402,77078356138427326098120900),(1403,135252279746723),(1406,1085497268072390852),(1407,98530332310453589293457414),(1413,391858251249393671),(1414,15033426016),(1416,486445391383273513),(1417,4612194981816908029993),(1418,8523849836),(1419,508956241151230010),(1420,1085493417432424617),(1423,255033179546553315131297832981),(1425,3959857188),(1428,4132561619851005083692),(1432,68725651185700),(1447,124806919282838),(1453,1139540463332327612),(1455,29319956398883712532529156),(1456,56631627620431),(1460,463924093772226582),(1461,3763315956463528124420),(1462,1085493418036633764),(1465,27113513001),(1467,1112516666678870180),(1469,463924642386616327),(1472,900820541056934020),(1478,1153061709319946447),(1481,1085494517682479270),(1486,1116958684124225559),(1490,77078356138405333248000157),(1495,9408884439714383716527),(1496,29140413947945),(1502,12027736556553242206214),(1504,1116958684124225556),(1516,136352931709024),(1524,17046896664),(1528,1843230),(1529,15100985398),(1530,127008962584740),(1532,756652568838610967),(1533,1116958684795863127),(1534,828762947890389012),(1535,139103053660188),(1540,454917440850173957),(1543,1008859098927800340),(1544,3959857172),(1546,3557138452),(1547,16711942240),(1549,116004785676310),(1550,1843327),(1552,125908712800453),(1553,1638527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735292 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c1e282db0a6d 0x2a542b98a9d041e 0x16040b583cf0442 0x254429f8ae109ea) (w 0xc2528a3b036e 0x2bf418c857d027e 0x3042188bf50526 0x2424382a506fe)) (q (w 0x30600083ab0516 0x29ac28483330a15 0x12ec22a8af50b3e 0x5be1d18487054a) (w 0x1b820b8c5250c21 0xe5c06081b78512 0x4fc441815a8183 0xa461cb81b68443))) (q (q (w 0x18414489b30d21 0xeac0b88a0905ca 0x78c2188291072e 0xa9424380090182) (w 0x31443a41e389ce 0xa4e1e78ab4818b 0x1cc17d42bf814e 0x2ad415a80c705ca)) (q (w 0x1a3c1f082e1070e 0xa941bf86af04c2 0x30400484870756 0xa441fe85310002) (w 0xafc080426180b6 0xa9406282610846 0xe5c5b681e315a6 0x16c14883fd0756)))) (q (q (q (w 0x239408a8ab483c7 0x3140f186910dde 0x42438451094a 0xa941d583970522) (w 0xe0a062c0c10442 0x15cc28b822b1196 0xeac35880e10012 0xa940018451094a)) (q (w 0x414587dd090e 0x215c06441e38522 0xf6455a86d1014e 0x3143ee81e3079e) (w 0x4145805b054a 0xd8416040c58522 0x121c110886083c7 0x9aa060c0c50182))) (q (q (w 0xf141e484b9049a 0x1142062c56707c2 0x1ac09f822193fa 0xda41e78487054a) (w 0xe5c35080010d5e 0xac4378424d8756 0x9ae275821484c3 0x26ec00083ed027e)) (q (w 0xa461cb83ab054a 0x1db215fc5af0a25 0x18c5af406b80d6 0x4b4211831f134a) (w 0x1542158427020a 0x2b4c17f83eb07de 0xba428680cf09ce 0x4fc15f806b018a))))) (q (q (q (q (w 0xeac1bf844908a2 0xe8c1cb848709ee 0xda41e780c10012 0xa4412682a51632) (w 0x1e8a031c3a900b6 0x154c2b9824d84b2 0x125c29b42bf879e 0xda409f82bf0886)) (q (w 0x16c1488063094a 0x1ad43d142bf872e 0x150c00189390583 0x3041cb806b057e) (w 0x16c1488369079e 0x1ae09f8063094a 0x2b4c273859509b1 0x2a9429583cf018a))) (q (q (w 0x1db215fc3cf072e 0x1ac43082bf0af2 0xa4403184a5097a 0x121c152837f1632) (w 0x18e1e780c100b6 0x1a6c035c2b10db5 0xe5c08a824c8523 0x26ec22884a5079e)) (q (w 0x93602d8487054a 0xcc41e184a50721 0xa940b2803305ca 0x18c4d08009090e) (w 0x93400183cf0752 0x224a15fc3a300b6 0x151c519822f0466 0xb441e383ef11be)))) (q (q (q (w 0xc15f801307ae 0xbbc1d5836900b6 0x121c152803305ca 0x59400683970012) (w 0x8e2117c063049a 0x166c121852f11d6 0x3140098331065e 0xb94177822f0a86)) (q (w 0xdfc0b2800d0066 0x241cb8487054a 0x18c12683a90756 0x14cc121818c818b) (w 0x12fc2248525031b 0xa9406281b90632 0x18c1d483ab090e 0x41f6826a80c7))) (q (q (w 0x4fc1cb83ab00c6 0x1ac3b64063849a 0x18c3af869b0002 0x30402d83970756) (w 0x1344503892280c7 0xf3c49c84a50a12 0x1f72062c3cf0582 0xf3c06280030442)) (q (w 0x28400140c58b5e 0xe5c06289bb0002 0x16c00483a30752 0x5ca062c2a5090e) (w 0x5c426883e50c3e 0xabc0664221885a 0xc7c1f882210892 0x1e8c3cd84270846)))))) (q (q (q (q (q (w 0x15e437740cd8382 0x240b780cd1406 0xf3c1b48063018a 0xa94243839700b6) (w 0x232c2644221894a 0xc8c4e3830507e6 0x1a4437384270846 0xf3c21685891406)) (q (w 0x112412c84f7022a 0xda41e780cd0442 0xe5c0e082a5090e 0x5bc02d80630756) (w 0x1db2031c009018a 0x1d7c004816f0522 0x16c0608063072e 0xa42031c0c50756))) (q (q (w 0x1d7c000876d0756 0x30602d80c1072e 0x31650484e702e1 0xc6425f818d0891) (w 0xeac15281b91632 0x3042a183a9090e 0x14602e8050819b 0x1cc0ef805905c9)) (q (w 0x7140b284e902f6 0x144299820510c2 0x150c0048487054a 0x166060837f019a) (w 0x66c172809f047d 0xa940b285110346 0x3342a18009090e 0x16407d80c106fe)))) (q (q (q (w 0xb4202ec3ab072e 0x684121409f818a 0x2d3c11f809f05ca 0x3ec02e88610a66) (w 0x121c1d582a500b2 0x150c00483a9072e 0x27c17240598182 0x3401d803110c2)) (q (w 0xe5c24382a500b2 0x10c403340598012 0x121c1bf80cd00b2 0x19b202cc36d0182) (w 0x26a4347405d820e 0x243410940678d5e 0x3161f782b5013f 0xb94030810700cd))) (q (q (w 0x2f41f783fb018a 0xe5c05380090756 0x16400184bb027e 0x2184152844900b6) (w 0x18402e4067890e 0xdfc033829705ca 0xa9405380090756 0x17624388610076)) (q (w 0xad404f81950f45 0x59402e807305ca 0xec00184bb097e 0xa944308449027e) (w 0x29c02d8009090e 0xee1cb805906da 0xec03182a505f1 0x19e028829a80bb))))) (q (q (q (q (w 0xbac347809f817a 0x121c2998525014e 0x1abc01d80c10012 0x16c152805d1376) (w 0xbac34740c58756 0xeac35780c5018e 0x1744dd80a700b6 0x111c0cf40c5854a)) (q (w 0x1b4436489390796 0x1332066c7f713c2 0x1b3c1fd896f05b2 0xc6c06687dd0f8e) (w 0xfbc15a82d11256 0x8401880c705ca 0x1092066c0a7001a 0x41c25b8ab71402))) (q (q (w 0x4561fd841312de 0xb6408a809f0d9d 0x1e8c3ee87c707f6 0x98c2998525014e) (w 0x114425280c5019a 0xec218805d1376 0xeac15280a700b2 0x241cb848709ee)) (q (w 0x17a01dc0c100b6 0xcc426c800310d6 0xcc17282b51412 0x129425d8a39001a) (w 0x14b41ab84f503c6 0x218422482a30a4e 0xa9401d8ab50c4e 0x16c0048397090e)))) (q (q (q (w 0xa6201dc0c100c6 0x126c293836300a2 0x241bf8ab50c4e 0x7fc152848700c6) (w 0x14202cc0c10076 0x1bbc14687dd0a86 0xa94243800903fa 0x164060803b03fe)) (q (w 0x112410e8b5a80b7 0x121c15284bb1376 0x17602c803b00c6 0x150c22480530005) (w 0x22ec09b40538a4a 0x86c02980510256 0x7fc15284870012 0x30401d8059014e))) (q (q (w 0x2182029c05d00b6 0x32c0298b7700ce 0xec0ff8059017e 0x121c15280090182) (w 0xa945bb80508013 0xee24388610a66 0x2232029c3a91119 0xee1d480090076)) (q (w 0x1294298811f0af1 0x243d7803b08a2 0x218415283a30752 0x1ad43ed403b890e) (w 0x164c42187da80b3 0xec19b85030a0e 0x2ddc43084510a56 0x243d083a30f5e))))))) (q (q (q (q (q (q (w 0xa9424383970752 0x16e05385188077 0x13d402d8a610c4d 0xcdc1a8834b068a) (w 0x241d187af0756 0x16e01d815b0752 0xe8c3d783cf17f5 0xea402fc7a100bb)) (q (w 0x2fec3d04063872e 0xea400487af072e 0x1443bf40678746 0x324313852706c6) (w 0x1ebc03383d90d9a 0x16c03181ff0746 0x2401d81630752 0x1e8201dc2a5090e))) (q (q (w 0x1ebc1cb805b83ae 0xea400480638746 0xf3c60d862680cf 0x1b3406480e10846) (w 0xec3b580671352 0xe8c3d783970f42 0xee1d48009101a 0x19e313821d0b09)) (q (w 0x25b41a2816f00b1 0x14ac2988067079e 0x1f6425d89bb0892 0x1ebc24382a50076) (w 0xea400487a10746 0x2402f403b872e 0x2f0202cc3970752 0x23ac187405f814e)))) (q (q (q (w 0x2ad415181e3064e 0xeac152805f0c4e 0x203402c83970f42 0x17e004803b0752) (w 0xec1d488830ed5 0x17e09f805f0012 0x26ec3ec83b30075 0x114425283a90012)) (q (w 0x17c4308ab5014e 0x2602c82a5090e 0x243e981ed0f99 0xee00487d303d6) (w 0xc0202cc3fb0939 0x87c232405f8942 0x1e82033c03b0012 0x17602e809f872e))) (q (q (w 0x17a060c38d0d59 0x4042c880d50882 0x1b34060823d0e7a 0x1ab403380a70192) (w 0x1f4c1cb87a10756 0x75c1c1405f8012 0x189c1cb87a106ae 0x1e845ce805d00be)) (q (w 0x2f641d586ad072e 0x1644551856480bb 0x19e20380ba80bf 0x21e42c182b51329) (w 0xec152843108ee 0x2f641cb87a10012 0xe0201dc3ab0d5a 0xfe426a82b710b6))))) (q (q (q (q (w 0xb64096809c8177 0x1bb406d83fd013b 0x1e8400487d30fb2 0xeac3568bd9072e) (w 0x1741a4803b0f8a 0xe5c3d083ab0d5a 0x17405981008077 0x1ab45ce83ab0d5a)) (q (w 0x1a408340c18756 0x306060809e818b 0x104c565833d143d 0x15437683fd0ff6) (w 0x243e98bd90182 0x1e8401d82510f8a 0xeac356805d072e 0x1ab41cb87a1173a))) (q (q (w 0x54c04d403b8756 0x3361d1872e8183 0x1ccc29183f9058d 0x1242e34115819a) (w 0x2fe41c3812d020a 0x108c55b83d105da 0x33439985230826 0x57c1114115822a)) (q (w 0x1ccc5028114823f 0x20e42784115819a 0x45434b884103fe 0x12541c1415f8e56) (w 0x1b5c39a83fd0846 0x57c067880b0186 0x1cac2568057027e 0x33439981150d2e)))) (q (q (q (w 0xce40f741158432 0xcac30085df0676 0x2adc186828502bf 0x1b5c1fe8a1f06ce) (w 0x45406687330a46 0x3341cb8730819b 0xa1c28040cd8e5e 0x15d41ea83d10396)) (q (w 0xc3208ac5550fea 0xc7c4d4416387ea 0x15dc2ab84270386 0xea439e416f87b2) (w 0x1c2a066c72f019a 0x1764225418d8b52 0xd9407b8392832b 0x42c2f6419b8a92))) (q (q (w 0x7cc003809302ee 0x12e3f9804a800f 0x1a84049c3970d3d 0x5de23a80cc8217) (w 0x12a0d0c38f135d 0x3ec17941a39236 0xe8c3c240fb86ea 0x65c120875e8387)) (q (w 0x58c31282dc832f 0x6c40664163893e 0x56e0ad80cc8363 0x119a038c0710199) (w 0x6b406641cb83fe 0x3a60748a82835b 0x25ca0ebc2831239 0xc4c38041df828e)))))) (q (q (q (q (q (w 0x2c40838101008a 0x1ee015807a808b 0x7fc16489fb04e5 0x90409541e3847a) (w 0x86e00086c28433 0x4aa10ec3950dc1 0x13dc36a81e3069e 0x7ac066421f8a92)) (q (w 0x88210fc21f0443 0x87e377821f047a 0x1bc43718a070939 0x54c04d83a50dce) (w 0x1b8400086ed005e 0x26e36a86ef043e 0x624370839f0dc5 0x251c51180cd001e))) (q (q (w 0x87e29e8153091e 0x1b8c0c480090dbd 0x33400086e1072a 0x26c375821f0dda) (w 0x3dc09542218dde 0x8f430d81e30dba 0x437085490442 0x26c375821f0dda)) (q (w 0x26e0ff86ef0daa 0x1d7a0f1c3970f0d 0x374184421f8002 0x2b94520882d01a6) (w 0x34e0c481471622 0x19ac069839d0d39 0x334326866d06f2 0x1514161818a81a7)))) (q (q (q (w 0xa6c11480d308fa 0x65440d40d3810e 0x21c06984bb090e 0xa8432840d38536) (w 0x3741d182b281bb 0x3741bf865081bb 0xc2c21340dd852a 0x65609e86668317)) (q (w 0x1b52110c33f0529 0x65400086590562 0x88414a80dd0d3a 0x6561d4871e81bb) (w 0x376328829501ba 0x1bf4121854915ed 0x62438280d30742 0x3f41bc83950d3a))) (q (q (w 0x3741be80cd067e 0x43c0ca800e81a7 0x34c06e837d0cce 0x2e3417e40d38cb2) (w 0x16a429c84550642 0x886145865e832b 0x1c7c4a38669032a 0x21c069813d021e)) (q (w 0xeb439640d38cb2 0xbd41cd86670002 0x196406982f105f6 0x11ec1108668821f) (w 0x6560438491128e 0x3c0c68485039d 0x6941d283a9032a 0xbec000872d0b52))))) (q (q (q (q (w 0x21c06982f105ea 0x9ec12a400f8cb2 0x238c1388208831b 0x7c5ff85610a72) (w 0x3841458a370cbe 0x3c0c689470cd2 0xa6c04380010e5a 0xbec17a829901ba)) (q (w 0x19b432c80d305e2 0x2ffc1bb400f821e 0x199a00fc0a70162 0xbec17a800f0376) (w 0x332007c0d305e2 0x9040e540d38926 0x561b2801481bb 0x79a087c02f0b89))) (q (q (w 0xbc040418d805e 0x6562cf88e68103 0x76a002c1450009 0x12440664145885e) (w 0x46608c80cc834b 0x3320ddc48b0199 0x11e406641cb8912 0x76e24680cc839f)) (q (w 0x3320f3c47f0199 0x92406642098906 0x1f603e80cc8443 0x33203fc07f0199) (w 0x1d4066407780ee 0x1be03780cc80eb 0x332039c0730199 0x91c066415982b2)))) (q (q (q (w 0x8ce11e80cc845f 0x3320bdc17b0199 0x614066417f82fe 0x60e0c180cc830b) (w 0x3320abc1570199 0x1e4066415d82ba 0x6060c080cc80f3 0x332112c2250199)) (q (w 0x6a4066423d849e 0x69e0d380cc8353 0x3320d7c1af0199 0x63c0b340cd8356) (w 0x5960c7816482cf 0x5920c7c3d112d5 0x6ae224844d03a6 0x83a0e9c5430005))) (q (q (w 0xe8c32841118222 0x181428f87508487 0xac436e4247841e 0x199c007836f0cda) (w 0x3e121869d027a 0x227432e84b502e5 0x195c38c80ab0b86 0x4f602f8aa30fe6)) (q (w 0x112121c07f035d 0x3a022c0b10652 0x2d3c11a84630302 0xfa124c2210a7a) (w 0x103201fc15d0552 0x113a018c0330062 0x242c34f4033956a 0x93e00086ae849b)))))))) (q (q (q (q (q (q (q (w 0x542128c1830ded 0x2c8c10882558056 0x8462f185f503ea 0x2f606380bd001d) (w 0x3ce07980f1001d 0x616162818508d5 0x21f212cc1590959 0x9ae0e7843102ba)) (q (w 0xffa138c17b0389 0xc941c1427b82b6 0x26fc1074291870a 0xa5e05f800e852b) (w 0x27a214cc1a514d9 0x13840c2429b9842 0xf40b2418581a6 0x64009800e807b))) (q (q (w 0x5c0074013803a 0x112a008c01b0022 0x3a00bc4c702ae 0x4aa00cc07100ee) (w 0x564092401b81e2 0x60407c84a2803b 0x271c2ef40718466 0x5442f2865280ef)) (q (w 0x5961de86a882af 0x180c2fd8b610421 0xa861b389ff03de 0xa8e35780450d9d) (w 0x10020abc15709fd 0x35c03642a98672 0x41c10a8101004e 0x26240248294855f)))) (q (q (q (w 0xa7c08d810502a2 0xabc05580b30b86 0x17f42e785e50bde 0x49a08dc285147e) (w 0x7b408d41278782 0x304459483b2852b 0x17940a88110855f 0xd9c1428a3f1652)) (q (w 0x15640ab8b228223 0xabc05981110c12 0x84430181ef093e 0xc0c033411186ce) (w 0xfa0a8ca1f1406 0xd9c14e403f83b6 0x2a5a0abc8571106 0x7be21781450576))) (q (q (w 0x8dc164817b04e5 0x7fc1198839069e 0x4640d842118a82 0xa761ea81688233) (w 0x682033cab700cd 0x10c400b80a30a6a 0x60c0e783db175e 0x1fb41178a88802f)) (q (w 0x68627081e70306 0x5fe0f3817f035d 0xac05b82a70bad 0x30442538254816f) (w 0x17a42ff89e11646 0x2da0d7c25f06ce 0x2de0a58007800e 0x4b408280ab16d5))))) (q (q (q (q (w 0x7cc44280d90c66 0x956209800a81b3 0x1a444e8c15147d 0x40408380d101ae) (w 0x45e08b811e81a3 0x220a032c0651139 0xff414780e5000a 0x28fc0328104800b)) (q (w 0x1a413740e584de 0x271a08fc1070202 0x97e2ef8b2912e2 0x10d412f82e70539) (w 0x63c14283790312 0x1fcc05580e484bf 0x78412f811f01cb 0x91e0a38246823f))) (q (q (w 0x21a09ec3670279 0x2c5a037c06f00ea 0x1e0a03ac285031e 0xe6c34f4087872e) (w 0x13f426884d884bf 0x109c1dd83dd0616 0xa3e2b0856f084a 0xd3a14ecc150235)) (q (w 0x66c1c9806f0106 0x20e1af85410662 0x8c403780850115 0x560ee8083002a) (w 0x232041c5611325 0x5408683cd00de 0xa3c19b808303ba 0x19fc02286c107da)))) (q (q (q (w 0x4e4108835f0552 0x1e3c36f856103da 0xa5200ac25f010e 0x1e2c36f879306ce) (w 0xf64011406f8452 0x9b4053837303fa 0x7fc11980710e2e 0x16d43c7858900de)) (q (w 0x21c09c854b002a 0x7c40b2401584be 0x10cc3c48537085e 0x2c400f84f31842) (w 0xce43c586df053a 0x106420d835f0a82 0x15bc1f88423084a 0x4e4108878f0ac2))) (q (q (w 0xfc42128aa90452 0x1b7c03a8792803f 0xfc42128ab70672 0x8cc1c5812a8047) (w 0x8c3e187d50542 0x2adc2128aa9003e 0x21c2a0801507e2 0x9bc080401584be)) (q (w 0x543c34023982a 0xf7c0094015872e 0x56c0e580cc80df 0x7fc119801c80eb) (w 0xe5400a4083869e 0x2160ae8316802b 0x114c3ae80d90dbd 0xe6c34f8015072e)))))) (q (q (q (q (q (w 0x81c007408b872e 0xd3c1c989af0596 0x24a046c1830a82 0xd7c04640cd8736) (w 0x6e42bd40d9802a 0x23c08e81b3149a 0x8c41aa83cd0cfe 0x27a41568039006a)) (q (w 0x5400b8397018e 0x364006856103da 0x152c133835f0116 0x15040ce86c10022) (w 0x22c0668183072e 0x1e3c1cb8793002a 0x22a42ba400d872e 0x43c046855304d6))) (q (q (w 0x15bc00a839706be 0x1840d340358116 0x3427680808073 0x361ca8015006a) (w 0x20a01ac16f0d81 0x8ec251800f0196 0x21c0c1823300e2 0x215a006c015001a)) (q (w 0x1e441816f000e 0x3400ac9bd0f25 0x10d4088869e8103 0x127c03b40838b12) (w 0x1e2408d8285085e 0x20c3c586df0d3e 0x3427b836713fe 0x21c040839b0452)))) (q (q (q (w 0x6d448789e080ef 0xe5c03b87868103 0x60c0b8846880ef 0x150403b84e103ce) (w 0x72006c087001a 0x3dc080800f014e 0x1c411981ff019e 0x3c065801c80ef)) (q (w 0x8cc038812b01ee 0x1504043800d03fe 0x1e3c0f5800d872a 0x1b7a00ac015072e) (w 0xe6c34f878b023e 0x3440f080e4803b 0xe6c34f86df0107 0x1a3a045c00d010f))) (q (q (w 0xe5c045408d82de 0x561cb80148117 0x1a7c27781eb0039 0x1e0c00683790736) (w 0x78c0458015072e 0x163c3b9400d872a 0x14cc102818d11de 0x11541c4838b14d2)) (q (w 0x106c20c801307d2 0x560c180170022 0x41405580d709c5 0xd9c0af4017820e) (w 0x7a00ec18f050a 0x743c98455002a 0xfc414484250eba 0x106c20c801305fe))))) (q (q (q (q (w 0x4400686df019a 0x760c18a8e802b 0x21a00ac3970029 0x4aa00ac015072e) (w 0x15043c1823300ee 0x1e3a00fc0cd002a 0x1e4c31484550672 0x26a43f783d3053e)) (q (w 0xb5405386c10202 0x108c21283cf0536 0x1b7c00982ff07e2 0xde400f81891842) (w 0x106c20c80cd002a 0x10540f18397001a 0x217c594400d801a 0x81413840159762))) (q (q (w 0x7e11c8235038e 0x1de1cc83970f21 0x1542043c1cf0895 0x7c16f408b8376) (w 0x194314401f8022 0x112200bc2a9002e 0x28442958a4f007a 0xf62d484850976)) (q (w 0x1961f583e10025 0x71201fc079007d 0x4412940798022 0x31e0088272811f) (w 0x11b2066c01106e1 0x445d240d18022 0x36600883e681af 0x13ea060c0110181)))) (q (q (q (w 0x4405140e58022 0x28e22086288023 0x43626b84091245 0x27208dc07700b5) (w 0xf7204ec1010156 0x10c4043411d80aa 0x129c13a8570810f 0xce447f8386823f)) (q (w 0x28c408084a7023e 0x1e843ec803b0f76 0x16c5ce87d300ee 0x3fc3ec86ad07aa) (w 0x1f143c880770f42 0xec3dd84a70af2 0x1f1407f87d90f22 0x16e03b87a10fa6))) (q (q (w 0x108c51b8b690239 0x1dc3d0811b156e 0x47603b87a1173a 0x1dc3d0811b0139) (w 0x474543814d02fa 0x1f4c3c8803b0f76 0x1ab402d80770f42 0x60c0e784688077)) (q (w 0xe8c3c8405b8862 0x1e8201dc03b0f5e 0x238a08dc0770ba2 0x46c376411d81ae) (w 0x2c635686cd0162 0x1ab2031c0630f21 0x46e03b87a11782 0x47e05581470345))))))) (q (q (q (q (q (q (w 0x223209cc9810fb5 0xec1f688e301ae 0x2ad2058c1390162 0x60c41d846905a6) (w 0x35e069854309c2 0x743e287e91595 0x34c1c3830d056a 0x18c09c80ab0166)) (q (w 0x36c01d87910236 0x1ab437682890ed6 0x1dc3d080b10fb2 0x109418e87fa803b) (w 0x108c1ea805f05da 0x1e8418686ed003a 0x1f64356806300ee 0x763c88bd90162))) (q (q (w 0x94201dc2510f89 0x60c11a405f845e 0x202400e4063845e 0x10cc4488078803b) (w 0x13d42748a6b0ee6 0x4bc5c688e712da 0x11542cf85610a86 0x46e1f6811c8163)) (q (w 0x1b0209cc49d0f1d 0x93451b415d9352 0x1dc44d869f0d82 0x57e00e83ad003a) (w 0x720b8c8e91351 0x1e2a0afc15f0752 0x636017817d8752 0x88414580590eb9)))) (q (q (q (w 0x6343c3828b0eba 0x22c20e84ca8337 0x167452487fd0ee6 0x1e0c29e82210f2a) (w 0x1dc44d819b07da 0x22e3c9801d02be 0x22a009c3470025 0x22e0f5801d0752)) (q (w 0x4820afc4290845 0x741d2801d0116 0x66e03b87848117 0xbc3c541a391d2) (w 0x93404e41a7803a 0x3f40cd81a3034e 0x1e1c00e83a90116 0xea43c7801d0752))) (q (q (w 0x1a6a045c80d003a 0xe94045409d9046 0x226c00e408b803a 0x8842a8407780ee) (w 0xea43c1419b8a7a 0x66c0d3c01d0347 0x66e00e808b034a 0x168c45988a50039)) (q (w 0x6ce045801d0336 0x22c0cd85a90379 0x8412441b5803a 0x7c11c85c30a5e) (w 0x2cc0558310803f 0x1ad41ea830d0202 0x37c00f402187f6 0x14f401080cf01aa))))) (q (q (q (q (w 0x740d9818d0442 0x16b460b8077036a 0x22cc045801d0336 0x22c00e819b0b46) (w 0x66e0c6801c803f 0x6ce3ca80090f7d 0x6ce0d9846f04c9 0xfb441e82790079)) (q (w 0x22c25d801d0b52 0x35406f804a807b 0x1e2401e86c08097 0xf600e801f0752) (w 0x2162010c04b0041 0x12c40cd803d023e 0x840de8077003e 0x1dc0cd801f003a))) (q (q (w 0xf60ea801c8043 0x8600e88b30042 0x1fcc51883d50809 0x1b0408d87930846) (w 0x9341fe8a370692 0x7c07e83a90dbe 0x8403b81a7031a 0x7601e801d0116)) (q (w 0x7e34f80090d49 0x1f1a00ec01d1019 0x86c36740218872 0x12e0bd8236807b) (w 0x129c09f80870d49 0x1de1d98215094a 0x1dba043c28d0db5 0x1e6a045c75f001a)))) (q (q (q (w 0x1e8a06fc7c9001a 0x237a08dc7dd001a 0x4cc21b411f8306 0x66e08a86e28267) (w 0x69e370800d0de1 0x6d63cb800d0f65 0x2020dcc1f3163d 0x27844c883d10266)) (q (w 0x72040c1f51646 0x43d84133834e 0x71e10f876c838b 0x2fa20e5c1cd0765) (w 0x1ba0e6c6a1001a 0x4c43b1406f87d2 0x4c63ae87650ebe 0x16e2a3805b0dc9))) (q (q (w 0x13f20e7c20914b9 0x1e920eac4a913b6 0xe5c01041dd8baa 0x1344098805b0f16) (w 0x4c62ad896080b7 0x83405c896309f9 0x13f20f1c2870bfe 0x16c0f1833d0316)) (q (w 0x60c36d405b803a 0x1b840e786de8317 0x62e26886e70316 0x2e42c681310849) (w 0x62c14382170bfe 0x16e145828d00b6 0x2e61cb83950f0d 0x16e02d828d0dc2)))))) (q (q (q (q (q (w 0x74098c289034d 0x1efc00687988317 0x84c0f8823e839f 0x33c3048023004e) (w 0x151c0c18101020e 0x62c00e8c110116 0x9e02d801d01be 0x78e1358459001d)) (q (w 0x18941fb81270845 0x10c0f18799042e 0x170c14f8041020a 0xaa42fe88c909be) (w 0x3643cb81a7050a 0x343c286c307da 0x9c05980ab03ba 0x22c0c18547033a))) (q (q (w 0x16c06f811b0316 0x25ec3704027803a 0x343eb4041851a 0x342ea40438f3e) (w 0x4bc3d2405b803a 0x10c00e80df00b6 0x9c00e80410236 0x10c41d881e2804f)) (q (w 0x3661d181c48087 0x2ac450845f153d 0x49e42b80e10166 0x10c40218a3b0415) (w 0x57a021c2090012 0x1bbc20383fd0552 0x35a0cec0450faa 0x2e4c0c28065017a)))) (q (q (q (w 0x67406c40bd8306 0xf409381c7017a 0x2942b687dd008a 0x9c1bc80010042) (w 0x3424c4027803a 0x2820c2c397003a 0x7943cf419d81fe 0x3fc0ce87a5025e)) (q (w 0x740c28021004e 0x49e09387a2838b 0x1f540a5824b15b1 0xa8c02180bd0f7a) (w 0x15b43ee8127038e 0x61401080a5038a 0x4a013c01d004e 0x6740104013869a))) (q (q (w 0x1e7a093c01d030a 0x1e94097814b83d6 0x84013812701fe 0x1e8a093c01d030a) (w 0x2adc00b412f8ac6 0x2ac377840707fa 0x1e8c013812f0166 0x20c200bc185024e)) (q (w 0x1ef40a3842b0b86 0x1fcc00b87d50012 0x8405280271546 0x740c281270f46) (w 0x29409387a301b2 0x5e00e81850042 0x7ba013c61d03dd 0x282052c42f138e))))) (q (q (q (q (w 0x3660c2801d0002 0x220c0e482830371 0x2054011412790ae 0x7400081070dc2) (w 0xd8400980508047 0x214313800f0a6a 0xfb40ed82a508b2 0x9a009c07d0a86)) (q (w 0x1e640a283590bda 0x29c0d382a90026 0x49c0f686810046 0x7400087a50f0a) (w 0x1e941f6811d0f3e 0x49c0e38001007a 0x61406c801d008a 0x4740a54013802e))) (q (q (w 0xf41f6808b0f4a 0x16c09380450002 0x5c00980d9003a 0x10fa011c0b90027) (w 0x400e80278386 0x4e0098023003a 0x19c37740238ada 0x116377803d87fa)) (q (w 0x5c00980230236 0xe8c3d84017803a 0x4e0098793002e 0x343ca4017822a) (w 0x3436140238f0a 0x5c0d3405b8da2 0x75c0824067803a 0x7240d88061099e)))) (q (q (q (w 0x8a44418245027e 0x9d203ec01d0a96 0x15c41d989ff0552 0x1e7c0e78307094e) (w 0xe5c3d280bd0086 0x16c03e808b00ce 0x1fdc06f80230412 0x10e00b801d0026)) (q (w 0xa0c05581af0889 0x16e1b38857099e 0x1b6c0d780d70dd5 0xf3c36f86e70de2) (w 0x18246088991014e 0x10c1b382b100b6 0x291a00bc013002e 0x271c040404383b6))) (q (q (w 0x10c0e7842f094e 0x2ac1ea813f094a 0x30444c88b2313c2 0x294088405b803a) (w 0x17d431085ed052a 0x8c02d86090bfa 0x4c1b38127022a 0x74202dc01d002e)) (q (w 0x4fc021406787aa 0xfe405784248087 0x146c5bd810480fb 0x2b2c2b286130f96) (w 0x2cc1ea83d100ce 0x30444c8807d0156 0xd9c15881270c12 0x4c00b805b022a))))))))) (q (q (q (q (q (q (q (q (w 0x3c1718050802f 0xddc22c8ab50a6a 0x12bc2ba4051854a 0x1241c3822b0816) (w 0xd9c19585cb00da 0x174406d8407004a 0x960f688ad050a 0x9601286e317e2)) (q (w 0x2cc14283670889 0x5d45f880498156 0x16c02486e280b7 0x303c0098017004a) (w 0x4c00b802500b6 0x126146821c804b 0xe8c011405b804a 0x16e012801d00b6))) (q (q (w 0x7402d8b0d0369 0x66a00bc025002e 0x12940194025851a 0x2c8c4f083cf027e) (w 0x12401240339322 0x72c38c40258026 0x4ec0a040498206 0x15543fa85750616)) (q (w 0x4c0128049022a 0x20c0994025802e 0x91a012c025002e 0x1260ef814f0616) (w 0x9400b813d0025 0x9615886de8027 0x4e00b81eb0025 0x4c00e800d0d75)))) (q (q (q (w 0x5e00986a10d22 0x4c34f83a30d45 0x1a6c56884c080b7 0x34c02d83fb023e) (w 0x20600980170d3e 0x1a8c35780bd0119 0x4c34f80ff0746 0x2b640034083802e)) (q (w 0x20c34d81f30026 0x1ac400f83a30d46 0x114c07f86af0102 0x1e009869f002e) (w 0x63c14283d5157d 0x1a445018a1f00fa 0x1c353805b09ee 0x5c00e8013049e))) (q (q (w 0x78c0398090800f 0x129418a8a250d1e 0xa94224887905c6 0x15bc02d80070862) (w 0x1ce009869f0412 0x43c13a83f10b41 0x284c2a9851707aa 0x1ac403b85750af2)) (q (w 0x8242b7841f023e 0x1aac25384110d3e 0x1cc3528017000e 0xa4203bc05b0026) (w 0xf5441a8b0b00f6 0x15e405a802d0a2e 0x289442b8883124a 0x1a9435584a70822))))) (q (q (q (q (w 0x4c348402d8026 0xff41a980e88103 0x1dc34d81f30102 0x1a9425381bf13c2) (w 0x4c00386ab00e6 0x1ce229801700b6 0x7ec21084d111c1 0x20d41ea833d03aa)) (q (w 0x28b421d8411029a 0x1de2a1842f094e 0x15e459884a50085 0x29c01f8051079e) (w 0x150c2b7808d04c6 0x1dc35282a503b6 0x16c05d81350d62 0x1aac00b80730d4e))) (q (q (w 0xfe009869f000e 0xcd2016c4350059 0x4fc01588610526 0x7cc42b8883014e) (w 0x1a9434f82a503b6 0x16c01f869b005a 0x4c00386ab002e 0x740098017049e)) (q (w 0x4c024824e800f 0xae00e8007002e 0xb600986ab003e 0x17fc03384f91211) (w 0x131402d810d033e 0xb434f84c31646 0x4c00b824f000e 0xad4437403f803a)))) (q (q (q (w 0xc400882e506ae 0x6ac1718161062a 0x2fd45d788790892 0x1a9423b8431054a) (w 0x1a7c01f86b10056 0xb42b7805b09ee 0x4c00b824f000e 0x29c0194011803a)) (q (w 0x5c152824f1822 0xae009869f003a 0x2042ff80671405 0x2c4c05d86a50056) (w 0x131402d80110d4e 0x4c00b824f005a 0x1a42008c01d000e 0x1c008869b000a))) (q (q (w 0x16009801700b6 0x12003c3ab0f09 0x20640024011874e 0x3c400c81ac8027) (w 0x60c0d080630006 0x5e0f38005045e 0x28200cc3ab0009 0x6401180050736)) (q (w 0x25843c7402b803a 0xa141b389ff0bfe 0x5c36f8a1f0f26 0xac00080130eba) (w 0x17c3ae4017803a 0x4c002801707f6 0x55a00bc0190056 0x220c0568857016e)))))) (q (q (q (q (q (w 0x1bbc009800501fa 0x7422980010512 0x7400b8131002e 0x4c14580168027) (w 0x2c5c55f40138f16 0xa1455b830d00fa 0x4c36f83fd143e 0x4c00888168027)) (q (w 0x740008793000a 0x1b02008c0050756 0x44011401382e2 0x308c00283ab003a) (w 0x1b82008c0050756 0xa240c2801d09ca 0x5e00e8185038e 0x5bc03d81911141))) (q (q (w 0x1407e8857041e 0x62c00881f301d6 0x19a00bc0170516 0x21ac39c804d0bc2) (w 0x5428f81f70fe2 0x55414383d104b6 0x67c1fd87f5162a 0x1407e828d0aaa)) (q (w 0x208c00240158022 0x5e0028819002e 0x1b7c373853f06b9 0x42c340198de2) (w 0x76002801d0056 0xc6c057837b0f15 0x280c1818a31134a 0x1e3c0f48185143e)))) (q (q (q (w 0x5c11480150f2a 0xeac0bc80110056 0x1440b801d000a 0x1241d58788802b) (w 0x54002802b0022 0xe9c00881eb003a 0x3d410c4005800a 0xeac17b85868023)) (q (w 0xeb44c040158736 0x1f6c240888c802f 0x540028017075a 0x5e145811a802b) (w 0x1db400ec28d0135 0x46c00a86af002e 0x15fc0af4017800a 0x1f5426980bb155a))) (q (q (w 0x70401087930012 0xde41fd828b038e 0x1e4a015c005002e 0x114010402d8012) (w 0x2862018c1c70382 0x21840af8b770a56 0x9dc02a82a503b6 0xac3ee8b690f26)) (q (w 0x152c01685b50faa 0x1abc00b80e1083e 0xae002815b002a 0xac0108bf5076d) (w 0xde420f854b02b6 0x7ac0028015002e 0xde4018802d0faa 0x1400a86af002e))))) (q (q (q (q (w 0x1ec41d18792802f 0x40854017802e 0x8a015c015002e 0x5c000802d8516) (w 0x26414b4031872e 0x7fc119807104f6 0xc43ae8033800a 0x40db403f872e)) (q (w 0x8da021c017007e 0x56c15281db16ee 0x116002823303fe 0x31c053817b17f9) (w 0x71c119817704f6 0x5c015803f0086 0x74011402b800a 0x24c1cb875d0002))) (q (q (w 0x1400b8031002a 0x7400483b6803b 0x52c20f80150a96 0x5c000801d0056) (w 0x5c000801d004e 0x7602e8790802f 0xe64013c005002e 0xc60de80268057)) (q (w 0x1ba00bc0171019 0x29ac51781950666 0x9ea01fc59d0a72 0x22d4002823d01f6) (w 0x9c01580150752 0x121412e88b4802b 0x10e00280090b52 0x227c0a983a90271)))) (q (q (q (w 0x5f400282d707f6 0x10c1d28c17005e 0xac44d8017002a 0x1e5200ac031004e) (w 0x209a00bc009007e 0x1411e81bb0752 0xac00b81228057 0x560138031002a)) (q (w 0xb200bc34310b9 0xe5c3c740278012 0x9e013802b8f3e 0x492016c28b0261) (w 0x1d2018c203017e 0x2ddc4ae403f800a 0x1f5c2da82a503b6 0x115c290803f0f1e))) (q (q (w 0xa440b583f1009e 0xd6c4ef84131256 0x1843d5800b03f2 0x5bc0808105025a) (w 0x38400a815b0ade 0x1400b802d0516 0x10e0048024807f 0xfc3d680090f0d)) (q (w 0xd6c14880ec807f 0x41409687ab0016 0x1540b78101060e 0xb400a800501c2) (w 0xebc230803f002e 0xc2016c005003a 0x7ac0134031800a 0xa4457f4027805a))))))) (q (q (q (q (q (q (w 0x22741ad89df1256 0x78446480e10c3e 0x384141812d1546 0xb400b8027007f) (w 0xb600280ee804f 0x9e00280270039 0x1a7c09b81810089 0x274256823304f6)) (q (w 0x1a82024c00502b6 0x22a026c005032e 0x9045f44051810e 0x14028804d001a) (w 0x142a4801080ab 0x3dc07c866c8023 0x15404c80110256 0x13402881ff0a92))) (q (q (w 0x272008c027000a 0x16dc0b4404d804e 0x1f44ff885105be 0x9043c5883903c2) (w 0x7041d580c31702 0x156002801503fe 0x7c35581eb0091 0xefc024843500aa)) (q (w 0x460088027009a 0x4200fc41f1031 0x9c028401189b6 0x12403580148093) (w 0x12601380110ec2 0x9e024802717e5 0x6a2024ca930f09 0x13600281810466)))) (q (q (q (w 0x141198039020d 0x9ec05380488073 0x3c0198181008a 0x7fc11980990062) (w 0x8a019c00502b6 0xaa022c0091846 0x9c019804503d6 0x10c00a402b8022)) (q (w 0x23d2021c0110056 0xac00a80430562 0x10e00880270066 0xfc42e8812d04a9) (w 0x169c07286df049a 0x243c38c230f2a 0x7fc08b811301fa 0x1160028aa30192))) (q (q (w 0x10c02281eb11d9 0xac00880270066 0x174414282cc8087 0x2436086df008b) (w 0x1baa024c1e11546 0x78455186cb008a 0x10c01981eb0092 0x740158011004e)) (q (w 0x297c2254011800a 0x15bc1b5827d0556 0x4200ac005002a 0x23c4008401d91f2) (w 0x8f421a81b2804f 0x52015c0050022 0x384145802b11ca 0x56c1138027003a))))) (q (q (q (q (w 0x14008823d0376 0x5600883a90eba 0x4200ec0090f05 0x5600e80150246) (w 0x3a00ec3a90021 0x2640ad8031009a 0x14008815303fe 0x10d461181b2804f)) (q (w 0x4400a81530012 0x6ec0134009800a 0x2400e88c10022 0x140924009802a) (w 0x5600282228023 0x2fa00ec0050191 0x140654027800a 0xc600281fe8057))) (q (q (w 0x23a019c0050401 0x1412b4043800a 0x136002826c8093 0x26e2028c00504fd) (w 0x140054055800a 0x16e00281888017 0xdd202ec0050199 0x14068405f800a)) (q (w 0x18e002812a80c3 0x302037c00508e5 0x1409b4071800a 0x1d600284ac80e7) (w 0x90202bc00500ad 0x140a94077800a 0x1f6002823c80f7 0x26a040c0050449)))) (q (q (q (w 0x1406e4083800a 0x21e0028158810b 0x6a046c0050465 0x1408c401b800a) (w 0x160028258811f 0x3a019c03300f1 0x42013c0270056 0x201a015c02b010e)) (q (w 0x435680410002 0x172043c04107c6 0x79c0bf808f0066 0x23e06982428067) (w 0xc402e878902f6 0x24600480810ec6 0xa1c25984470845 0x1a92049c3fb1246))) (q (q (w 0x24c3dc86c70122 0x24600483fb1352 0x151c002801b001d 0x1fc3ae401b810a) (w 0xce04087650066 0x1e2a03fc081011d 0x5ec03f8b8100de 0xcc018800500ba)) (q (w 0x60c54440058102 0x1af436480310067 0x1f0c00d876880df 0xfec4d4806f000a) (w 0x23411b40058102 0x1a6c0c185470062 0x21c04880050d4e 0x20a002c28b0082)))))) (q (q (q (q (q (w 0x26041bc81c7051a 0x1602080050516 0x10940b183d11349 0xfec0aa82690d6a) (w 0x1400dc5550082 0xa6429e88a4800b 0x14090807d037a 0x153415c819e80df)) (q (w 0x15bc03e8529009a 0x1fe004801d034a 0x20602e804b0eb9 0x1fc04080310eb9) (w 0xea40ae83a900fa 0x14090804107f6 0x152002c28b00de 0x15621781650286))) (q (q (w 0x1be55b80a302bd 0x2ab402a81e1126d 0xa1c25b86b500de 0x241fd87bd0826) (w 0x104000898080ab 0x21c145804100aa 0x59a00dc01b000a 0x23c400d4055809a)) (q (w 0x134475816680df 0x3f41bc804900c6 0x2403d853d0062 0x17e02f8026809b) (w 0xea4467875d009a 0x6c002804100de 0x6e12786ac800b 0x1f4a026c1c70ed5)))) (q (q (q (w 0x944010406f8682 0x2341bc87d9093a 0xec04680588043 0xfec04680210002) (w 0xde4145804d000a 0x45400281eb0082 0xea424e875c8043 0xa2c1fd807d031a)) (q (w 0x7ac02080050042 0xaf2002cb0d000a 0x3541ad892b0522 0xb406240219546) (w 0x1edc3118021113a 0x8655185ff1192 0x1edc0a48c090331 0x4201dc5fd0b86))) (q (q (w 0x12020c00900aa 0x245294005983a 0x14325890680ab 0x14098808a80b3) (w 0x42ae804c80fb 0x1fe446807d06f2 0x1e42040c07d013d 0x2af2040c08100fa)) (q (w 0xc8c201408587a2 0x271c24f80850846 0xd2042c42f0506 0x5c04e40358756) (w 0x173c0338172802f 0x4b4042806d0ba6 0x38421789c7020a 0xe8c577406d82da))))) (q (q (q (q (w 0x1b614486df00da 0x21603681510db5 0x1b40428bf30ec1 0x20402a807f002e) (w 0x3c028846280ab 0x60402e8073001f 0x1ac42a1823702f6 0x14018808d0056)) (q (w 0x3cc0e9806280a3 0xc4015805100ea 0x114c2198005011a 0x12a028c00900aa) (w 0x12e2a1808d0062 0xe2007c027001d 0x4405380270302 0x1404680310006))) (q (q (w 0x3e2a1800e8023 0x1740078181046d 0x442a1804b001f 0xc422984330056) (w 0x240288055011a 0xc4015800e8023 0x3e0258543011a 0x182013c0050fd5)) (q (w 0xae41d8b9300ca 0x24ac4ef8291009d 0x4b4023800b06b6 0xe60708101020a) (w 0x8b428f828111b9 0x4b40548047153e 0x38401c8101020a 0xe8c03587608073)))) (q (q (q (w 0x340088039009a 0x1e0c00b802700fa 0x3c3e44027911a 0xcc00480050866) (w 0x9c04680310022 0x122013c1a30023 0x44013800300be 0xbc219800f000a)) (q (w 0xe00480270022 0x1ab2007c0050129 0x7a40014011839a 0x63c55b89a4804f) (w 0x3d4003402f943e 0x442a1807700c6 0x19fc0948088800f 0xd402e81d90756))) (q (q (w 0x1dc020803703d2 0xc03a803100ae 0x1c1df800107c6 0x150c11b80630212) (w 0x5c03b8031001e 0x9c0174011901a 0x146c01d402f87fa 0xe1c1c080e701c6)) (q (w 0x287c0178b61063a 0xc11483fd050a 0x1a9400d81e10d22 0x5c1df80070022) (w 0x23c40048003001e 0x1c4fa801f000f 0xc01f805a800f 0x9843ee400f8012)))))))) (q (q (q (q (q (w 0xc002805b0002 0xea43ed40118012 0x143ca80070022 0x132008c005087a) (w 0x16c2a5800f00d6 0x3e0048003001a 0xff401e8bbd0ff5 0x1a00bc0031546)) (q (w 0x14c5778011001e 0x6e1d487ae801f 0x174409684130015 0x7e55180db07fa) (w 0x44c041802f8006 0xce004800300b6 0x33c018816b135d 0x1642c88662806b))) (q (q (w 0x3545518035005a 0xc02d802f0dca 0xb1401540358012 0x1b9c00c883b0a62) (w 0x2dcc03c4019800a 0x540348ac10b86 0x61c0168043020e 0x138423e801902d6)) (q (w 0x19cc1a880350dce 0x745518031004e 0x3540088113005e 0x24001800700b6) (w 0x663928426802b 0x15642ff85df00ce 0xc0f0842f0a42 0x2b8c1ea8018804f)))) (q (q (q (w 0x24ac14886e5004e 0x4b4005835b012e 0xcc00a8a310202 0x1c02d8aa3005e) (w 0x2e00180090226 0xc003855f00b5 0x64c01440158012 0x20a00cc00300b2)) (q (w 0x2a42e38623002e 0x1b3c3f780150202 0x2c02d80011546 0x24001800f000e) (w 0x2c01786b28003 0xc003805b02de 0x600780010012 0x403782b10dd5))) (q (q (w 0xc003854b00b6 0x186400c40018012 0x842fa85ff0cb6 0x1c0f088ad050a) (w 0x44c371800b8006 0x6d400787a70452 0x5600480050002 0x5436280450dc5)) (q (w 0x40da81e11546 0x60018005000e 0x561d480b10fb1 0x543e980710fa9) (w 0x1c00f805a802b 0x44c37680090006 0xf645fd40178752 0x16c1d480170d9a))))) (q (q (q (w 0xc0088015000e 0x23ac03140158012 0x5200bc01d0082 0x400d800f0002) (w 0x8c01287928003 0x44003800d05ee 0x3600280010f0e 0x5a007c0010f05)) (q (w 0xc03d80310a72 0x3c03887930026 0x343c8805b06f2 0x1c07e80010f0e) (w 0x600480030022 0x2c363400d8746 0x78455180450012 0x2a003c003000e))) (q (w 0x1e0a003c0070226 0x1c36f400b801a 0x8a41d287910046 0x400687890016) (w 0xc0f580050012 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h32 h33 h36 h44 h52 h53 h58 h59 h64 h79 h96 h106 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u31 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u23 := (R u31 (R u24 (R u21 Z1131 21) 24) 31)
  have u88 := (R u24 Z1182 24)
  have u95 := (R u31 Z1553 31)
  have good : Claims4 f s2735292 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1268 121),Z2391,Z3545⟩,⟨(R Z270 u5 5),(R Z1552 u96 96),Z2682,Z3908⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u37 Z1906 37),Z2887,Z3992⟩,⟨Z970,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3206 u122 122),Z4100⟩⟩,⟨⟨Z35,(R Z1337 u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3649⟩,⟨(R u65 Z443 65),(R u106 Z1749 106),(R u101 (R u85 Z2745 85) 101),Z3930⟩,⟨Z721,(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4013⟩,⟨Z1023,(R u108 Z2257 108),Z3293,Z4130⟩⟩,⟨⟨Z88,Z1422,Z2573,Z3745⟩,⟨(R u106 Z498 106),Z1798,Z2793,(R Z3949 u36 36)⟩,⟨Z894,Z2031,(R u121 Z3037 121),Z4033⟩,⟨(R u85 Z1066 85),(R u37 Z2285 37),Z3323,Z4149⟩⟩,⟨⟨Z141,(R u85 Z1478 85),Z2630,Z3824⟩,⟨Z522,(R u108 Z1862 108),Z2837,(R Z3971 u79 79)⟩,⟨Z928,(R u121 (R u106 Z2096 106) 121),(R u121 Z3132 121),Z4056⟩,⟨(R u32 (R u24 Z1193 24) 32),(R u106 Z2362 106),Z3430,(R u32 (R u24 Z1193 24) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1282,Z2399,Z3610⟩,⟨(R Z400 u88 88),(R u32 (R u31 Z1559 31) 32),Z2686,Z3915⟩,⟨(R u108 Z600 108),(R u37 Z1911 37),Z2906,Z3998⟩,⟨Z982,(R u108 Z2201 108),Z3211,(R Z4106 u36 36)⟩⟩,⟨⟨(R u1 Z39 1),Z1341,(R u108 Z2472 108),Z3665⟩,⟨Z460,Z1754,Z2765,Z3935⟩,⟨Z814,(R u37 Z1972 37),(R u121 Z2938 121),Z4017⟩,⟨(R Z1037 u88 88),(R u108 (R u106 Z2263 106) 108),Z3301,Z4134⟩⟩,⟨⟨(R u1 Z92 1),Z1429,(R Z2588 u122 122),Z3752⟩,⟨(R u106 Z504 106),Z1810,Z2798,Z3954⟩,⟨Z899,Z2047,(R u121 Z3041 121),Z4040⟩,⟨(R u24 (R u21 Z1077 21) 24),(R u101 Z2311 101),Z3328,Z4153⟩⟩,⟨⟨Z155,(R u85 Z1493 85),Z2642,Z3868⟩,⟨Z531,(R u37 Z1875 37),Z2841,(R Z3976 u79 79)⟩,⟨Z934,(R u108 (R u106 Z2144 106) 108),(R u121 Z3144 121),Z4061⟩,⟨(R u32 (R u24 Z1199 24) 32),(R u106 Z2372 106),Z3496,(R u32 (R u24 Z1199 24) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2408,Z3633⟩,⟨Z406,(R u31 Z1572 31),Z2691,(R Z3919 u79 79)⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1937 101),(R Z2910 u88 88),Z4002⟩,⟨(R u24 Z990 24),Z2214,Z3258,(R Z4111 u36 36)⟩⟩,⟨⟨(R u65 Z63 65),Z1375,(R u121 Z2516 121),Z3689⟩,⟨Z471,(R u106 Z1758 106),Z2770,Z3939⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1996 101),(R u121 Z2942 121),Z4024⟩,⟨(R Z1041 u88 88),(R u108 Z2267 108),(R Z3314 u96 96),Z4139⟩⟩,⟨⟨(R u65 Z116 65),(R Z1441 u96 96),(R Z2593 u122 122),Z3811⟩,⟨Z513,Z1817,Z2806,Z3960⟩,⟨Z906,Z2056,(R Z3100 u122 122),Z4045⟩,⟨(R u85 Z1108 85),Z2332,Z3355,Z4161⟩⟩,⟨⟨Z175,Z1536,Z2646,Z3896⟩,⟨Z541,(R u101 Z1890 101),Z2852,(R Z3980 u79 79)⟩,⟨Z946,(R u108 (R u106 Z2154 106) 108),Z3166,(R Z4080 u36 36)⟩,⟨Z1235,Z2382,Z3505,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1326,Z2420,Z3641⟩,⟨(R u1 Z417 1),(R u101 (R u65 Z1703 65) 101),Z2697,Z3923⟩,⟨(R (R (R Z697 u16 16) u30 30) u142 142),Z1957,(R u57 Z2925 57),Z4008⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u108 (R u106 Z2252 106) 108),(R Z3262 u95 95),Z4125⟩⟩,⟨⟨(R u65 Z68 65),(R Z1390 u95 95),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3694⟩,⟨(R Z484 u42 42),Z1785,(R Z2778 u53 53),Z3943⟩,⟨(R u85 (R u65 Z868 65) 85),Z2019,(R u121 Z3026 121),Z4029⟩,⟨(R u85 Z1060 85),Z2276,Z3318,Z4144⟩⟩,⟨⟨(R u65 Z127 65),Z1447,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3818⟩,⟨Z518,(R u108 Z1855 108),Z2823,(R Z3964 u79 79)⟩,⟨Z923,(R u57 Z2076 57),(R u57 Z3112 57),Z4049⟩,⟨(R u85 Z1167 85),Z2345,Z3417,Z4165⟩⟩,⟨⟨Z183,Z1546,Z2677,Z3900⟩,⟨Z558,(R u101 Z1896 101),(R u24 Z2869 24),Z3984⟩,⟨(R Z962 u23 23),Z2170,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4090⟩,⟨(R u57 Z1251 57),Z2387,Z3521,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1271 121),Z2392,Z3546⟩,⟨Z284,(R u32 (R u31 Z1554 31) 32),Z2683,Z3909⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1907 37),Z2888,(R Z3993 u36 36)⟩,⟨Z971,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3207 u122 122),Z4102⟩⟩,⟨⟨(R u1 Z36 1),(R Z1338 u122 122),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3651⟩,⟨(R u65 Z447 65),Z1750,(R u101 (R u85 Z2746 85) 101),Z3931⟩,⟨Z722,(R u37 Z1962 37),(R u121 Z2935 121),Z4014⟩,⟨Z1029,(R u108 (R u106 Z2260 106) 108),Z3295,Z4131⟩⟩,⟨⟨(R u1 Z89 1),Z1423,Z2574,Z3746⟩,⟨Z499,Z1799,Z2794,Z3951⟩,⟨Z896,(R Z2034 u36 36),(R u121 Z3038 121),Z4034⟩,⟨(R u85 Z1069 85),(R u37 Z2290 37),Z3325,Z4150⟩⟩,⟨⟨Z146,(R u85 Z1481 85),Z2636,Z3825⟩,⟨Z525,(R u108 Z1864 108),Z2838,(R Z3972 u79 79)⟩,⟨Z929,(R u121 (R u106 Z2100 106) 121),(R u121 Z3137 121),Z4057⟩,⟨(R u32 (R u24 Z1196 24) 32),(R u106 Z2366 106),Z3489,(R u32 (R u24 Z1196 24) 32)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1288,Z2400,Z3612⟩,⟨(R Z402 u88 88),(R u32 (R u31 Z1560 31) 32),Z2688,Z3916⟩,⟨Z612,(R u37 Z1913 37),(R Z2907 u88 88),Z3999⟩,⟨Z983,(R u108 Z2203 108),(R u31 Z3231 31),(R Z4107 u36 36)⟩⟩,⟨⟨(R u1 Z43 1),(R u31 Z1358 31),(R u108 Z2479 108),Z3666⟩,⟨Z462,(R u106 Z1755 106),Z2766,Z3936⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1985 101),(R u121 Z2939 121),Z4018⟩,⟨(R Z1038 u88 88),(R u108 (R u106 Z2264 106) 108),Z3304,Z4136⟩⟩,⟨⟨(R u1 Z102 1),Z1430,(R Z2589 u122 122),Z3754⟩,⟨(R u106 Z505 106),Z1811,Z2802,Z3957⟩,⟨Z901,Z2049,Z3052,Z4041⟩,⟨(R u24 (R u21 Z1080 21) 24),(R u101 Z2322 101),Z3351,Z4155⟩⟩,⟨⟨Z158,(R Z1496 u95 95),Z2643,Z3870⟩,⟨Z532,(R u37 Z1879 37),Z2842,(R Z3977 u79 79)⟩,⟨Z936,(R u108 (R u106 Z2145 106) 108),(R u121 Z3150 121),Z4062⟩,⟨(R u32 (R u24 Z1200 24) 32),(R u106 Z2373 106),Z3498,(R u32 (R u24 Z1200 24) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2411,Z3635⟩,⟨(R u1 Z408 1),(R u31 (R Z1579 u23 23) 31),Z2692,Z3920⟩,⟨Z671,(R u101 Z1938 101),(R Z2911 u88 88),Z4003⟩,⟨Z992,Z2222,(R Z3259 u95 95),(R Z4112 u36 36)⟩⟩,⟨⟨(R u65 Z64 65),Z1381,Z2537,Z3690⟩,⟨Z473,Z1761,Z2771,(R Z3940 u79 79)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1998 101),(R u121 Z2943 121),Z4025⟩,⟨(R u21 Z1045 21),(R u108 Z2268 108),(R Z3315 u96 96),Z4140⟩⟩,⟨⟨(R u65 Z117 65),(R Z1443 u96 96),Z2594,Z3813⟩,⟨Z515,(R u108 Z1846 108),Z2811,(R Z3961 u79 79)⟩,⟨Z920,Z2057,Z3105,Z4046⟩,⟨(R u85 Z1109 85),Z2333,Z3359,Z4162⟩⟩,⟨⟨Z177,Z1543,Z2674,(R Z3897 u79 79)⟩,⟨Z546,(R u101 Z1891 101),Z2855,Z3981⟩,⟨Z956,(R u108 (R u106 Z2156 106) 108),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4084⟩,⟨(R u57 Z1239 57),Z2383,Z3506,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1328,Z2425,Z3642⟩,⟨(R u1 Z420 1),(R u101 (R u65 Z1704 65) 101),Z2699,Z3924⟩,⟨Z699,Z1958,(R u57 Z2926 57),Z4009⟩,⟨Z1017,(R u108 (R u106 Z2253 106) 108),(R Z3263 u95 95),Z4126⟩⟩,⟨⟨(R u65 Z69 65),Z1391,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3697⟩,⟨Z488,(R (R Z1787 u33 33) u36 36),Z2790,Z3944⟩,⟨(R u85 (R u65 Z873 65) 85),Z2020,(R u121 Z3027 121),Z4030⟩,⟨(R u85 Z1061 85),(R u37 Z2278 37),Z3319,Z4145⟩⟩,⟨⟨(R u65 Z128 65),(R u31 (R u21 Z1458 21) 31),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩,⟨Z519,(R u108 Z1858 108),(R (R Z2829 u23 23) u53 53),(R Z3965 u79 79)⟩,⟨Z924,(R u57 Z2080 57),(R u57 Z3117 57),Z4052⟩,⟨(R u85 Z1168 85),(R Z2351 u42 42),Z3424,Z4166⟩⟩,⟨⟨Z184,(R Z1547 u96 96),Z2678,Z3901⟩,⟨(R Z560 u79 79),(R u101 Z1898 101),(R u24 Z2875 24),Z3985⟩,⟨Z967,Z2181,Z3200,Z4094⟩,⟨(R u57 Z1254 57),Z2388,Z3522,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z1274 121),Z2394,Z3557⟩,⟨Z288,(R u32 (R u31 Z1556 31) 32),Z2684,Z3913⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u37 Z1908 37),Z2896,(R Z3994 u36 36)⟩,⟨Z972,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3209 u122 122),(R Z4104 u36 36)⟩⟩,⟨⟨(R u1 Z37 1),(R Z1339 u122 122),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3661⟩,⟨Z455,(R u106 Z1752 106),Z2753,Z3932⟩,⟨(R u31 Z736 31),(R u37 Z1969 37),(R u121 Z2936 121),Z4015⟩,⟨Z1030,(R u108 (R u106 Z2261 106) 108),Z3296,Z4132⟩⟩,⟨⟨(R u1 Z90 1),Z1424,Z2580,Z3747⟩,⟨(R u106 Z501 106),Z1801,Z2796,Z3952⟩,⟨Z897,Z2043,(R u121 Z3039 121),Z4037⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2304 101),Z3326,Z4151⟩⟩,⟨⟨Z149,(R u85 Z1482 85),Z2639,Z3854⟩,⟨Z528,Z1867,Z2839,(R Z3973 u79 79)⟩,⟨Z930,(R u121 Z2106 121),(R u121 Z3138 121),Z4058⟩,⟨(R u32 (R u24 Z1197 24) 32),(R u106 Z2367 106),Z3491,(R u32 (R u24 Z1197 24) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1296,Z2401,Z3613⟩,⟨(R Z404 u88 88),(R u32 (R u31 Z1563 31) 32),Z2689,Z3917⟩,⟨Z651,(R u101 Z1932 101),(R Z2908 u88 88),Z4000⟩,⟨Z985,(R u108 Z2205 108),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4109 u36 36)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2488,Z3668⟩,⟨Z465,(R u106 Z1756 106),Z2767,Z3937⟩,⟨Z830,(R u101 Z1986 101),(R u121 Z2940 121),Z4021⟩,⟨Z1039,(R u108 (R u106 Z2265 106) 108),Z3307,Z4137⟩⟩,⟨⟨(R u1 Z103 1),Z1434,(R Z2591 u122 122),Z3756⟩,⟨Z506,Z1813,Z2803,Z3958⟩,⟨Z903,Z2050,(R u108 Z3084 108),Z4042⟩,⟨(R u21 Z1083 21),Z2325,Z3352,Z4157⟩⟩,⟨⟨(R Z164 u36 36),Z1532,Z2644,Z3871⟩,⟨Z533,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2849,(R Z3978 u79 79)⟩,⟨Z944,(R u108 (R u106 Z2147 106) 108),Z3155,Z4063⟩,⟨(R u32 (R u24 Z1202 24) 32),(R u106 Z2374 106),Z3500,(R u32 (R u24 Z1202 24) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2414,Z3637⟩,⟨(R u1 Z411 1),(R u101 (R u65 Z1692 65) 101),Z2695,Z3921⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),(R u101 Z1939 101),(R u57 Z2923 57),Z4004⟩,⟨(R u24 Z995 24),(R u108 (R u106 Z2250 106) 108),(R Z3260 u95 95),(R Z4113 u36 36)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1388 u95 95),Z2541,Z3691⟩,⟨Z476,Z1765,(R Z2776 u53 53),Z3941⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2000 101),(R u121 Z2944 121),Z4026⟩,⟨(R u21 Z1046 21),(R u108 Z2269 108),(R Z3316 u96 96),Z4141⟩⟩,⟨⟨(R u65 Z118 65),(R Z1445 u96 96),Z2606,Z3816⟩,⟨Z516,(R u108 Z1849 108),Z2812,(R Z3962 u79 79)⟩,⟨Z921,Z2058,(R u57 Z3106 57),Z4047⟩,⟨(R u85 Z1111 85),Z2343,Z3380,Z4163⟩⟩,⟨⟨Z179,Z1544,Z2675,Z3898⟩,⟨Z548,(R u101 Z1894 101),Z2856,Z3982⟩,⟨(R Z957 u23 23),(R u108 (R u106 Z2158 106) 108),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4086⟩,⟨(R u57 Z1242 57),Z2385,Z3517,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1331,(R Z2430 u79 79),Z3644⟩,⟨(R u65 Z434 65),Z1712,(R u101 (R u85 Z2736 85) 101),Z3927⟩,⟨Z700,(R u37 Z1959 37),(R u57 Z2927 57),Z4010⟩,⟨Z1018,(R u108 Z2254 108),Z3291,Z4128⟩⟩,⟨⟨(R u65 Z71 65),(R Z1392 u95 95),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3703⟩,⟨(R u106 Z492 106),(R (R Z1788 u33 33) u36 36),Z2791,Z3945⟩,⟨(R u85 (R u65 Z875 65) 85),Z2025,(R u121 Z3029 121),Z4031⟩,⟨(R u85 Z1062 85),(R u37 Z2281 37),Z3321,Z4146⟩⟩,⟨⟨(R u65 Z129 65),(R u31 (R u21 Z1461 21) 31),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩,⟨Z520,(R u108 Z1859 108),(R (R Z2830 u23 23) u53 53),(R Z3968 u79 79)⟩,⟨Z925,(R (R Z2086 u33 33) u42 42),(R u57 Z3118 57),(R Z4053 u36 36)⟩,⟨(R u85 Z1171 85),(R Z2354 u42 42),Z3427,Z4167⟩⟩,⟨⟨Z186,(R Z1549 u96 96),Z2679,Z3905⟩,⟨Z565,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z3986⟩,⟨Z968,Z2185,Z3204,Z4096⟩,⟨Z1256,Z2389,Z3524,Z1256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1277 121),Z2395,Z3608⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 (R u31 Z1557 31) 32),Z2685,Z3914⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u37 Z1910 37),Z2899,Z3997⟩,⟨Z980,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3210 u122 122),(R Z4105 u36 36)⟩⟩,⟨⟨(R u1 Z38 1),(R Z1340 u122 122),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3663⟩,⟨Z459,(R u106 Z1753 106),Z2764,Z3933⟩,⟨(R (R Z746 u16 16) u143 143),(R u37 Z1970 37),(R u121 Z2937 121),Z4016⟩,⟨(R Z1036 u88 88),(R u108 (R u106 Z2262 106) 108),Z3298,Z4133⟩⟩,⟨⟨(R u1 Z91 1),Z1428,Z2586,Z3749⟩,⟨(R u106 Z503 106),Z1808,Z2797,Z3953⟩,⟨Z898,Z2044,(R u121 Z3040 121),(R Z4038 u36 36)⟩,⟨Z1076,(R u101 Z2310 101),Z3327,Z4152⟩⟩,⟨⟨Z152,(R u85 Z1490 85),Z2641,Z3866⟩,⟨Z530,(R u37 Z1873 37),Z2840,(R Z3974 u79 79)⟩,⟨Z932,(R u121 Z2109 121),(R u121 Z3143 121),Z4060⟩,⟨(R u24 Z1198 24),Z2371,Z3495,(R u24 Z1198 24)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2406,Z3632⟩,⟨(R Z405 u88 88),(R u31 Z1565 31),Z2690,Z3918⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1934 101),(R Z2909 u88 88),Z4001⟩,⟨Z989,Z2211,Z3245,(R Z4110 u36 36)⟩⟩,⟨⟨(R u1 Z45 1),Z1369,(R u57 Z2490 57),Z3670⟩,⟨Z470,Z1757,Z2768,Z3938⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1995 101),(R u121 Z2941 121),(R Z4022 u36 36)⟩,⟨(R Z1040 u88 88),(R u108 Z2266 108),(R Z3313 u96 96),Z4138⟩⟩,⟨⟨(R u1 Z104 1),Z1435,(R Z2592 u122 122),Z3810⟩,⟨Z512,Z1814,Z2804,Z3959⟩,⟨Z904,Z2054,(R u108 Z3097 108),Z4043⟩,⟨(R u85 Z1107 85),Z2329,Z3353,Z4159⟩⟩,⟨⟨Z173,Z1533,Z2645,Z3895⟩,⟨Z538,(R u101 Z1889 101),Z2850,(R Z3979 u79 79)⟩,⟨Z945,(R u106 Z2152 106),Z3158,Z4064⟩,⟨(R u24 (R Z1205 u23 23) 24),Z2379,Z3501,(R u24 (R Z1205 u23 23) 24)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1325,Z2416,Z3639⟩,⟨(R u1 Z414 1),(R u101 (R u65 Z1698 65) 101),Z2696,Z3922⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),(R u101 Z1941 101),(R u57 Z2924 57),Z4006⟩,⟨(R u24 Z1001 24),(R u108 (R u106 Z2251 106) 108),(R Z3261 u95 95),Z4124⟩⟩,⟨⟨(R u65 Z67 65),(R Z1389 u95 95),Z2548,Z3692⟩,⟨(R Z481 u42 42),Z1782,(R Z2777 u53 53),Z3942⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,(R (R u121 Z2945 121) u122 122),Z4027⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u53 53),(R u108 Z2274 108),Z3317,Z4143⟩⟩,⟨⟨(R u65 Z126 65),(R Z1446 u96 96),Z2610,Z3817⟩,⟨Z517,(R u108 Z1853 108),Z2814,(R Z3963 u79 79)⟩,⟨Z922,Z2064,(R u57 Z3111 57),Z4048⟩,⟨(R u85 Z1112 85),Z2344,Z3412,Z4164⟩⟩,⟨⟨Z181,Z1545,Z2676,Z3899⟩,⟨Z554,(R u101 Z1895 101),Z2859,Z3983⟩,⟨(R Z959 u23 23),(R (R u106 Z2168 106) u122 122),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4088⟩,⟨(R u57 Z1245 57),Z2386,Z3519,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1336 u122 122),Z2435,Z3645⟩,⟨(R u65 Z440 65),(R (R (R Z1734 u33 33) u36 36) u42 42),(R u101 (R u85 Z2742 85) 101),(R Z3928 u36 36)⟩,⟨Z708,(R u37 Z1960 37),(R u57 Z2928 57),Z4012⟩,⟨Z1019,(R u108 Z2255 108),Z3292,Z4129⟩⟩,⟨⟨Z87,(R Z1393 u95 95),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3742⟩,⟨(R u106 Z495 106),Z1797,Z2792,Z3948⟩,⟨Z883,Z2026,(R u121 Z3036 121),Z4032⟩,⟨(R u85 Z1065 85),(R u37 Z2284 37),Z3322,Z4147⟩⟩,⟨⟨(R u65 Z130 65),(R u31 (R u21 Z1462 21) 31),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩,⟨Z521,(R u108 Z1861 108),(R (R Z2832 u23 23) u53 53),(R (R Z3969 u36 36) u79 79)⟩,⟨Z927,(R u121 (R u106 Z2093 106) 121),(R Z3129 u53 53),Z4055⟩,⟨(R (R Z1180 u88 88) u95 95),(R u106 Z2361 106),Z3428,(R (R Z1180 u88 88) u95 95)⟩⟩,⟨⟨Z187,(R Z1550 u96 96),Z2680,(R Z3906 u36 36)⟩,⟨Z567,Z1905,Z2886,Z3990⟩,⟨Z969,Z2188,(R Z3205 u122 122),Z4098⟩,⟨(R u121 Z1265 121),Z2390,Z3525,(R u121 Z1265 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
