import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2733717 : Store4 := (node (node (node (node (node (lf 155655) (lf 7315267629) (lf 16980386013) (lf 3326257)) (node (lf 95118293082253) (lf 1387141674136010772) (lf 1612345298024710182) (lf 3211631)) (node (lf 118209782161559) (lf 1613893) (lf 9445818464106941382832) (lf 98967321215016)) (node (lf 55528894308389) (lf 14966972559) (lf 17249050873) (lf 17047683198))) (node (node (lf 4630585349) (lf 3154436111) (lf 140202833862875) (lf 3309887)) (node (lf 936828446616682632) (lf 100617260679318) (lf 136904835899561) (lf 3539325)) (node (lf 84122707067016) (lf 127008023109831) (lf 17181909224) (lf 13087719478)) (node (lf 1368103) (lf 1080978823360118928) (lf 3326211) (lf 1368103))) (node (node (lf 4765048839) (lf 132503030849705) (lf 53332690051153) (lf 3244363)) (node (lf 29139004497941) (lf 68723570810909) (lf 139104396091621) (lf 100065759117336)) (node (lf 14698111123) (lf 1695939) (lf 16846119099) (lf 2031811)) (node (lf 127004935774343) (lf 47834326425623) (lf 3408153) (lf 127004935774343))) (node (node (lf 2751537157) (lf 3959857203) (lf 15504023779) (lf 3514795)) (node (lf 6641530511650192507012) (lf 1432179320012849198) (lf 13503584176538449985582) (lf 126454307012636)) (node (lf 14899396750) (lf 13758931085) (lf 1153061709118554334) (lf 16644866148)) (node (lf 128104984289417) (lf 16846135515) (lf 3375401) (lf 128104984289417)))) (node (node (node (lf 1335429) (lf 11879686309) (lf 14832738461) (lf 3473717)) (node (lf 918828891648401540) (lf 846776247694688404) (lf 1071984270166999206) (lf 3342703)) (node (lf 12282159239) (lf 15369609413) (lf 1007667) (lf 126455112319016)) (node (lf 88255274378863047984037892) (lf 6510223439) (lf 141303956250849) (lf 88255274378863047984037892))) (node (node (lf 10000343173) (lf 91277957943850287122137102) (lf 140202833862863) (lf 3178821)) (node (lf 936845489248239752) (lf 8254873627) (lf 893035) (lf 3441023)) (node (lf 10268885128) (lf 963883583311200390) (lf 17181909224) (lf 12214689846)) (node (lf 56628540153895) (lf 1761491) (lf 3482023) (lf 56628540153895))) (node (node (lf 11208351879) (lf 11879686313) (lf 12986944728738600452128) (lf 3408215)) (node (lf 10268876947) (lf 16980091067) (lf 139104396091565) (lf 10201423896)) (node (lf 121506572230797) (lf 1053962173398220994) (lf 1711436586065559612) (lf 16644751446)) (node (lf 127005875298439) (lf 1540282755446259734) (lf 3522841) (lf 127005875298439))) (node (node (lf 2751668233) (lf 12282405043) (lf 1603336999258325028) (lf 3391845)) (node (lf 30238247673863) (lf 17181409456) (lf 140203907735759) (lf 12080930868)) (node (lf 53328528744465) (lf 5436465223) (lf 140204511707358) (lf 16108011622)) (node (lf 1044931881915941000) (lf 1810525) (lf 3506473) (lf 1044931881915941000)))) (node (node (node (lf 1597575) (lf 15906218149) (lf 53332690034775) (lf 3408183)) (node (lf 11745239183) (lf 1396149973036711974) (lf 132506789404901) (lf 3449251)) (node (lf 1253401) (lf 1026932878448541828) (lf 1666398938913718322) (lf 138549740404776)) (node (lf 99517145063557) (lf 123709085573265) (lf 9482770506747171700960) (lf 99517145063557))) (node (node (lf 13221601413) (lf 16040452263) (lf 14967070935) (lf 3375433)) (node (lf 10134659219) (lf 12550824091) (lf 1941739) (lf 85771570872336)) (node (lf 1270064576834273307) (lf 1477224662940811272) (lf 8389615675) (lf 139650191573046)) (node (lf 88858040197222780681601030) (lf 14430134419) (lf 3178765) (lf 88858040197222780681601030))) (node (node (lf 13356032135) (lf 16174686381) (lf 141302345474257) (lf 3539287)) (node (lf 86321931657349) (lf 16980091061) (lf 130307497500845) (lf 139648178307096)) (node (lf 990895282651873428) (lf 7315529805) (lf 1153060609606779068) (lf 15033262176)) (node (lf 1384489) (lf 122060220711062) (lf 3391773) (lf 1384489))) (node (node (lf 84122371432581) (lf 12282388627) (lf 1044961022799544484) (lf 3359079)) (node (lf 47832446984199) (lf 17181409456) (lf 140203773452463) (lf 15302156388)) (node (lf 1351843) (lf 14027448519) (lf 141304358969585) (lf 1966187)) (node (lf 1532077) (lf 53332555702301) (lf 3244331) (lf 1532077)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 69825498701903) (lf 3522871)) (node (lf 13892968591) (lf 12282380454) (lf 132506789404841) (lf 3391869)) (node (lf 1261025489527685140) (lf 5839052807) (lf 1859795) (lf 15772057652)) (node (lf 125905692565637) (lf 132505178579089) (lf 3227907) (lf 125905692565637))) (node (node (lf 1105927) (lf 26941189333009) (lf 17114587351) (lf 3490121)) (node (lf 1220629) (lf 33539064504349) (lf 68726792429645) (lf 126453501706256)) (node (lf 14698127515) (lf 12175328519692063703106) (lf 16980599003) (lf 15436636262)) (node (lf 96218610196615) (lf 14094467220) (lf 3178773) (lf 96218610196615))) (node (node (lf 1677795335) (lf 132503030800529) (lf 140752589652176) (lf 3408225)) (node (lf 12147957909) (lf 139100905971869) (lf 1957999) (lf 13087506460)) (node (lf 10335993998) (lf 14832771277) (lf 1720444884832075870) (lf 126459138850916)) (node (lf 1333091880732491784) (lf 6376087579) (lf 3227941) (lf 1333091880732491784))) (node (node (lf 756683911430455428) (lf 1387141674136125476) (lf 61029808365607) (lf 3539303)) (node (lf 12282175639) (lf 811075) (lf 132507192107185) (lf 1966243)) (node (lf 1351717) (lf 14966972615) (lf 17249067249) (lf 2031856)) (node (lf 1053944579064430754) (lf 123709890977949) (lf 3457327) (lf 1053944579064430754))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315234853) (lf 15101304989) (lf 3375413)) (node (lf 112710479126669) (lf 103366241173668) (lf 131407277777063) (lf 3244399)) (node (lf 12282159251) (lf 6778626117) (lf 9445818463007429755056) (lf 13087604776)) (node (lf 55528088969221) (lf 16040714383) (lf 141304224686305) (lf 139654889193596))) (node (node (lf 2483200005) (lf 7449468967) (lf 15101321435) (lf 3326271)) (node (lf 7674638247921714299016) (lf 4228358203) (lf 136905372803241) (lf 3359103)) (node (lf 84122707067016) (lf 118211393151111) (lf 17181909224) (lf 123157516910646)) (node (lf 30239724216359) (lf 1728595) (lf 3350935) (lf 30239724216359))) (node (node (lf 10134560903) (lf 11879702673) (lf 53332690051105) (lf 3293515)) (node (lf 29138736029701) (lf 68723570745373) (lf 132507057823949) (lf 123155503644696)) (node (lf 85837127663781805736280084) (lf 1794255) (lf 2072701) (lf 16913031292)) (node (lf 100617059360903) (lf 1540282755446358086) (lf 3424537) (lf 100617059360903))) (node (node (lf 22541666230281) (lf 3557187603) (lf 1876069) (lf 3539297)) (node (lf 1237015) (lf 1432213954964701230) (lf 140203907735783) (lf 16107405340)) (node (lf 18143888220177) (lf 15906611405) (lf 140754603163886) (lf 138553766936676)) (node (lf 792726454291169416) (lf 16846151899) (lf 3408169) (lf 792726454291169416)))) (node (node (node (lf 1597573) (lf 12685025453) (lf 16980353181) (lf 3506485)) (node (lf 918828892453707908) (lf 103366241058964) (lf 1044962122311188646) (lf 3482023)) (node (lf 14429642887) (lf 13758931077) (lf 811091) (lf 11275165736)) (node (lf 88255274414894044026257412) (lf 6510223437) (lf 17249018097) (lf 88255274414894044026257412))) (node (node (lf 11074084997) (lf 11879702695) (lf 15101321423) (lf 3227973)) (node (lf 1543675923) (lf 94905178124558541550665754) (lf 909419) (lf 3506559)) (node (lf 10268868744) (lf 1035941177349128326) (lf 2056315) (lf 16107618358)) (node (lf 56627600613383) (lf 1794259) (lf 3514795) (lf 56627600613383))) (node (node (lf 13355835527) (lf 97318390276241) (lf 1585320401457348640) (lf 3424599)) (node (lf 99516339626131) (lf 139100906021021) (lf 132507057627309) (lf 16107372568)) (node (lf 121508719730843) (lf 1679437) (lf 14020088513050138345532) (lf 138552827412566)) (node (lf 6715398561535624495238) (lf 122060220809414) (lf 3277083) (lf 6715398561535624495238))) (node (node (lf 84122371432583) (lf 12550840499) (lf 128108474179749) (lf 3457381)) (node (lf 47830433718279) (lf 2097340) (lf 140203907735727) (lf 12215148598)) (node (lf 303139) (lf 6376005711) (lf 141304359002361) (lf 16644882534)) (node (lf 483375) (lf 68725987057755) (lf 3522857) (lf 483375)))) (node (node (node (lf 1335443) (lf 12684992653) (lf 69825498701915) (lf 3424567)) (node (lf 13892722831) (lf 1396149973036711958) (lf 136904835916005) (lf 3187075)) (node (lf 18143619768341) (lf 1630279) (lf 2056419) (lf 139649252048936)) (node (lf 125906229469349) (lf 132505178595473) (lf 3162371) (lf 125906229469349))) (node (node (lf 11074183301) (lf 16040452239) (lf 17114587355) (lf 3408201)) (node (lf 12013707411) (lf 16845856923) (lf 1958123) (lf 92368640737296)) (node (lf 1270064576834265106) (lf 180324605132808) (lf 8523833435) (lf 15301640259)) (node (lf 88859811084653856798556166) (lf 14832672917) (lf 3244301) (lf 88859811084653856798556166))) (node (node (lf 7305658333200028598407) (lf 132503030833297) (lf 140752589668572) (lf 3490139)) (node (lf 10537345173) (lf 12684992669) (lf 8855504637150434525356) (lf 10940022812)) (node (lf 990895282651873420) (lf 6241755205) (lf 1139548160517701820) (lf 16107962464)) (node (lf 1333091880732508196) (lf 999917328870719638) (lf 3490077) (lf 1333091880732508196))) (node (node (lf 92918464454789) (lf 12550824083) (lf 1062975421309026468) (lf 3424615)) (node (lf 10256777044238822162438) (lf 565315) (lf 8855513644349823500462) (lf 15436374118)) (node (lf 1368227) (lf 14966989007) (lf 141304358969569) (lf 1966315)) (node (lf 1925293) (lf 68725987057693) (lf 3260715) (lf 1925293)))) (node (node (node (lf 872488965) (lf 4228259887) (lf 69825364451415) (lf 3391803)) (node (lf 927837190414786694) (lf 12282380438) (lf 136904835915945) (lf 3416479)) (node (lf 1261021641035644936) (lf 56630687948871) (lf 1859763) (lf 16107601972)) (node (lf 125906229436549) (lf 132506252353681) (lf 3252619) (lf 125906229436549))) (node (node (lf 1543577607) (lf 26941055115281) (lf 17114587343) (lf 3539273)) (node (lf 15944596496403) (lf 68723570860085) (lf 68726792429613) (lf 16107307024)) (node (lf 120407060603027) (lf 1695949) (lf 16980598971) (lf 1966147)) (node (lf 127005338443943) (lf 120960373522580) (lf 3277077) (lf 127005338443943))) (node (node (lf 2751537159) (lf 16174686353) (lf 1859683) (lf 3440993)) (node (lf 10537312389) (lf 139100905906333) (lf 69826438291535) (lf 117658213859356)) (node (lf 122056126677134) (lf 15906513101) (lf 1720444884832075838) (lf 15301697636)) (node (lf 92919941079177) (lf 8255135771) (lf 3211559) (lf 92919941079177))) (node (node (lf 756688309476966532) (lf 1387141674136125460) (lf 61029808136231) (lf 3178861)) (node (lf 14429659287) (lf 1614019) (lf 132507192074417) (lf 2031651)) (node (lf 29140078370853) (lf 16040714439) (lf 17249067233) (lf 16913399932)) (node (lf 1417261) (lf 16980353243) (lf 3178801) (lf 1417261))))) (node (node (node (node (lf 1106053) (lf 7315365933) (lf 123709890863261) (lf 3391797)) (node (lf 112710479093893) (lf 103366241173652) (lf 128108608413863) (lf 3285391)) (node (lf 14429642899) (lf 6778560517) (lf 1007715) (lf 123156577386536)) (node (lf 55528894341157) (lf 8781650092566125265038) (lf 17249050865) (lf 55528894341157))) (node (node (lf 4630683653) (lf 4228243471) (lf 123710025162959) (lf 3350935)) (node (lf 936845489248256140) (lf 4094124083) (lf 1080992019110461608) (lf 3383707)) (node (lf 10268885140) (lf 127007486173319) (lf 2097401) (lf 125356540198966)) (node (lf 56628003282983) (lf 6107619411) (lf 3416479) (lf 56628003282983))) (node (node (lf 11208302727) (lf 16174686383) (lf 53332555735073) (lf 3342667)) (node (lf 10182728842672787832836) (lf 12685107381) (lf 132507057823917) (lf 125354526933016)) (node (lf 85837127663781805736230924) (lf 1794243) (lf 1711436586065690716) (lf 123159664394326)) (node (lf 127005875364007) (lf 1540282755446358038) (lf 3473689) (lf 127005875364007))) (node (node (lf 1677860873) (lf 3959873587) (lf 1603340847750594628) (lf 3309923)) (node (lf 30238247673875) (lf 17248526513) (lf 132507192058063) (lf 16644276252)) (node (lf 53328528777241) (lf 8707854109071898083468) (lf 140754603163870) (lf 139653278580836)) (node (lf 1044931881915957412) (lf 14967070875) (lf 3424553) (lf 1044931881915957412)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 9298167940976811278492) (lf 3522869)) (node (lf 9731956871) (lf 1499191) (lf 1071984270166769830) (lf 3391859)) (node (lf 14429905047) (lf 125907840311429) (lf 811059) (lf 16107503656)) (node (lf 99517413531813) (lf 6510223377) (lf 17249018081) (lf 99517413531813))) (node (node (lf 13221568645) (lf 16040468655) (lf 17114603743) (lf 3342661)) (node (lf 1812127763) (lf 12685107379) (lf 876643) (lf 3539327)) (node (lf 1269787) (lf 4765294601) (lf 8523849851) (lf 16644489270)) (node (lf 56628540203047) (lf 1728659) (lf 3547567) (lf 56628540203047))) (node (node (lf 11208417415) (lf 132503030833321) (lf 1585320401457250336) (lf 3473751)) (node (lf 10537312403) (lf 12685058221) (lf 139104127590605) (lf 16644243480)) (node (lf 846763051944411276) (lf 5436448837) (lf 1153060609606910172) (lf 125359358771296)) (node (lf 8486285992611741450374) (lf 122060220809366) (lf 3293467) (lf 8486285992611741450374))) (node (node (lf 92918464454791) (lf 12148170899) (lf 1062977070778040516) (lf 3506533)) (node (lf 47832447000599) (lf 17181409456) (lf 132507191861423) (lf 1597603)) (node (lf 319523) (lf 7449747535) (lf 141304359002353) (lf 138553901154406)) (node (lf 10994736881380318609442) (lf 53332555816989) (lf 3162411) (lf 10994736881380318609442)))) (node (node (node (lf 1597587) (lf 15906349229) (lf 53332690001999) (lf 3473719)) (node (lf 113811198713999) (lf 1396146124410372118) (lf 128108608659625) (lf 3219847)) (node (lf 13745439023113) (lf 5839118407) (lf 2056403) (lf 13087703092)) (node (lf 125905424130181) (lf 132506252353741) (lf 3187075) (lf 125905424130181))) (node (node (lf 13221666949) (lf 1071953480082833550) (lf 140202699579599) (lf 3424585)) (node (lf 12013723795) (lf 1126003273486450842) (lf 2056427) (lf 100065222246416)) (node (lf 10537361555) (lf 180325276237832) (lf 8523833403) (lf 15302418532)) (node (lf 88859811120685952352403462) (lf 14765670596) (lf 3358995) (lf 88859811120685952352403462))) (node (node (lf 1122313) (lf 11879653521) (lf 1153045214564942032) (lf 3318163)) (node (lf 99516071190661) (lf 16980091053) (lf 9298240007368015970476) (lf 92369446043676)) (node (lf 990895282651824268) (lf 7315496973) (lf 1153060608667254972) (lf 16644833376)) (node (lf 1333088032240467976) (lf 1794139) (lf 3522845) (lf 1333088032240467976))) (node (node (lf 92919001325701) (lf 6863008549520194945170) (lf 1062977070777794724) (lf 3457383)) (node (lf 10268893331) (lf 581699) (lf 9372026984762365821102) (lf 1925283)) (node (lf 1466531) (lf 16040730831) (lf 17249067257) (lf 2031723)) (node (lf 1532079) (lf 15101305051) (lf 3309867) (lf 1532079)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 69825364418639) (lf 3211583)) (node (lf 97316511015053) (lf 100617260679318) (lf 136905372803301) (lf 3441021)) (node (lf 1261025489527685128) (lf 56630687883271) (lf 1728691) (lf 16644472884)) (node (lf 6641602578041397330052) (lf 1080987069898670284) (lf 3260675) (lf 6641602578041397330052))) (node (node (lf 2617434119) (lf 1369121227842879504) (lf 9371954918371161194702) (lf 3162443)) (node (lf 29138736029715) (lf 33538661785629) (lf 13429720636300764741676) (lf 16644177936)) (node (lf 120409073885339) (lf 1679555) (lf 17114816731) (lf 1966275)) (node (lf 100616656707719) (lf 14765555860) (lf 3277079) (lf 100616656707719))) (node (node (lf 22541666164741) (lf 1466419) (lf 6913040483) (lf 3473761)) (node (lf 12147990677) (lf 69823216705591) (lf 69826438291503) (lf 123155772080156)) (node (lf 14899429526) (lf 14832738501) (lf 1720444884831944766) (lf 15772450916)) (node (lf 97318121808009) (lf 104576584825608357357961242) (lf 3309863) (lf 97318121808009))) (node (node (lf 9887797121270329483268) (lf 1387137825643986964) (lf 1612349146651181126) (lf 3309933)) (node (lf 100615582834823) (lf 1630403) (lf 9445818464107210014896) (lf 2031779)) (node (lf 55528357437477) (lf 13893165199) (lf 141304224751857) (lf 17047617662)) (node (lf 3288703013) (lf 14832853149) (lf 3211569) (lf 3288703013))))) (node (node (node (node (lf 1204357) (lf 7315234829) (lf 16980353229) (lf 3424565)) (node (lf 112711552966797) (lf 99517749035156) (lf 1071984270166999238) (lf 3309935)) (node (lf 118209782145171) (lf 11953940561512599404548) (lf 1007699) (lf 125355600674856)) (node (lf 55528894275589) (lf 1712209) (lf 17249050849) (lf 55528894275589))) (node (node (lf 9463472261) (lf 7449600047) (lf 15101321431) (lf 3547567)) (node (lf 936845489248256136) (lf 4228341787) (lf 1117020816129425576) (lf 3408255)) (node (lf 84122707067016) (lf 127008023044231) (lf 2040040) (lf 126456051843126)) (node (lf 30239321546759) (lf 5839151123) (lf 3449251) (lf 30239321546759))) (node (node (lf 13355786375) (lf 132503030849681) (lf 1585320401457348688) (lf 3359063)) (node (lf 10182836931262867980292) (lf 12685107357) (lf 139104396091597) (lf 126454038577176)) (node (lf 103914386186381) (lf 1925339) (lf 1711436586065690684) (lf 16107880534)) (node (lf 127005338427527) (lf 1540278906820018198) (lf 3490073) (lf 127005338427527))) (node (node (lf 2751602697) (lf 3691405331) (lf 1603340847750594596) (lf 3375461)) (node (lf 47830433718291) (lf 1540272) (lf 132507192058031) (lf 11275624488)) (node (lf 53328528777233) (lf 1695823) (lf 140754603065566) (lf 15435915366)) (node (lf 1044931881915957384) (lf 9224371956933029675162) (lf 3457321) (lf 1044931881915957384)))) (node (node (node (lf 1335431) (lf 12684992677) (lf 1826911) (lf 3359031)) (node (lf 96216999387271) (lf 34638307581975) (lf 1071983720075411622) (lf 3252619)) (node (lf 118209782145159) (lf 15369543813) (lf 679987) (lf 16644374568)) (node (lf 125905692598437) (lf 132506252353743) (lf 17248952545) (lf 125905692598437))) (node (node (lf 11074117765) (lf 11745419407) (lf 140202699612375) (lf 3227975)) (node (lf 82814444134824463330082835) (lf 12685107355) (lf 1007723) (lf 83572547584016)) (node (lf 1270064574820999186) (lf 180325276237892) (lf 8389615707) (lf 138550679928886)) (node (lf 56628540137479) (lf 14698602707) (lf 3383707) (lf 56628540137479))) (node (node (lf 13355901063) (lf 11879686289) (lf 1585320401323032608) (lf 3490135)) (node (lf 12147925139) (lf 12685058205) (lf 139104127590573) (lf 138548666662936)) (node (lf 990878240020267148) (lf 6241787981) (lf 1153060609606910140) (lf 126458870415456)) (node (lf 8486322024707295297670) (lf 118211594469526) (lf 3326235) (lf 8486322024707295297670))) (node (node (lf 92919001325703) (lf 12550856883) (lf 1062977070778040484) (lf 3539301)) (node (lf 47832446984211) (lf 2097328) (lf 140203773452495) (lf 14362632278)) (node (lf 811043) (lf 7449731143) (lf 17249067261) (lf 139653412798566)) (node (lf 1433773) (lf 68725987057741) (lf 3195179) (lf 1433773)))) (node (node (node (lf 873787397950718084) (lf 1433647) (lf 69825498701911) (lf 3506487)) (node (lf 11745222791) (lf 1396149973036613654) (lf 136905372803303) (lf 3375485)) (node (lf 10330320810210796666888) (lf 6912925767) (lf 2056371) (lf 123157382692916)) (node (lf 125906229502117) (lf 123709085556881) (lf 3195139) (lf 125906229502117))) (node (node (lf 13221798021) (lf 1450033) (lf 14967038159) (lf 3457353)) (node (lf 7748434236364146507923) (lf 1548349) (lf 1941613) (lf 125353990062096)) (node (lf 12550643867) (lf 180325276221448) (lf 17114833147) (lf 15435874371)) (node (lf 100617059377319) (lf 14765670548) (lf 3490067) (lf 100617059377319))) (node (node (lf 22541666164743) (lf 16174686377) (lf 140752589668560) (lf 3375457)) (node (lf 10268876933) (lf 16980091037) (lf 9298226494919463764140) (lf 100066027552796)) (node (lf 14966546583) (lf 14027432133) (lf 2089087) (lf 138553498501216)) (node (lf 1333091880732508168) (lf 6376087635) (lf 3178789) (lf 1333091880732508168))) (node (node (lf 92919001391241) (lf 1482805) (lf 1892455) (lf 3506535)) (node (lf 10268893319) (lf 680003) (lf 132507192107217) (lf 1966115)) (node (lf 1859747) (lf 14027448463) (lf 141304358904033) (lf 2031851)) (node (lf 1532067) (lf 139103322218715) (lf 3326251) (lf 1532067)))) (node (node (node (lf 2483101701) (lf 4228243495) (lf 123710025195735) (lf 3277119)) (node (lf 792713258540826760) (lf 12282282134) (lf 132506789388457) (lf 3506557)) (node (lf 1261025489527668744) (lf 98531217821735768159698950) (lf 137454121795762) (lf 139650057355316)) (node (lf 8412490009117514285188) (lf 1008921229322190992) (lf 3293443) (lf 8412490009117514285188))) (node (node (lf 4764917767) (lf 11879702697) (lf 1843297) (lf 3195211)) (node (lf 15944596496389) (lf 68723570810925) (lf 13429788191944845393964) (lf 85772107743256)) (node (lf 12550627475) (lf 1794253) (lf 17114816699) (lf 2031683)) (node (lf 127005875314855) (lf 1761367) (lf 3375385) (lf 127005875314855))) (node (node (lf 1677795333) (lf 3691421747) (lf 106993846205060452603936802) (lf 3490145)) (node (lf 12147925125) (lf 69823216672815) (lf 13503516619794991923246) (lf 125354795368476)) (node (lf 14899429518) (lf 15906480325) (lf 140204578824415) (lf 16107995236)) (node (lf 128104447385737) (lf 14967087323) (lf 3326247) (lf 128104447385737))) (node (node (lf 86321394720901) (lf 11363464594523139899412) (lf 1612349146651181094) (lf 3342701)) (node (lf 118207768879239) (lf 1728707) (lf 9445818464107209818288) (lf 16912769148)) (node (lf 29139809902597) (lf 16040845519) (lf 141304224751841) (lf 16913465468)) (node (lf 4094042157) (lf 15101305037) (lf 3309873) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x196a3c2c3170785 0x1e262e187878d22 0x9a414d478b8896 0x1e3e296855c8f1b) (w 0x19a23c8c5070ab9 0x191c1e446698d36 0x4743c9c5bf0b5e 0x1e5e1b080888f2b)) (q (w 0x18c43ccc6a50c8d 0x143414a479b8792 0x16ac33a86170902 0xf24326864f0b52) (w 0x183a2d4c3170352 0xa4c2df879d8d4a 0x1a623cfc25f0232 0x1e8e32c87a18d36))) (q (q (w 0x12e41f7844b0a8a 0x15c02e80028f4b 0xb7c0d182908f4f 0x175c2f8818903da) (w 0x164c2cc85950b36 0x14542b047a98006 0x130401a83108f57 0x14e42a683b5076e)) (q (w 0x1e642df47ad8756 0x142414947af878a 0x16ac35486170aba 0x169e325864f0b4e) (w 0x1ec621584230691 0xeda3d9c50f0789 0x14dc2a647b58a2a 0x1ee607d83cc8f6f)))) (q (q (q (w 0x9ea3ddc6a50d45 0x16343ab47bd8182 0x117423e47bf8b02 0x174634d85d08f83) (w 0x1f0e29b856f0aa1 0x1e0a3e2c0d9076d 0x18fa3c1c5750b02 0x1a9432b47c78d2a)) (q (w 0x1134351c6a30f93 0x181e34886068f97 0x1e023e6c4390ac9 0x1e0e3c1877f0ade) (w 0x1f3e33a868b0c99 0xf0c323c7c90c8d 0x197e330865e8f93 0x4ce1ed82a90265))) (q (q (w 0x153a154c5070ab1 0x9240fc43db8a6e 0x89411082908fa3 0x89612b82f08443) (w 0x15523e9c60f0521 0x145c2a747d58982 0x16ae2d585d28faf 0xce42fa86550c85)) (q (w 0x9b414245d383da 0x33c00b47d9819e 0x7b42d185f68fb7 0x1f761d483b68bef) (w 0x11a23efc1bd053d 0x14ec0fc47e18a1a 0x1ee621c87b88fc7 0x18123f2c40b076d))))) (q (q (q (q (w 0x1d0400b47e78d36 0x198430547418dfa 0x1fae25b85548fd3 0x199c3f6c6a50ce1) (w 0x17d62fa81ec8fdf 0x5123f8c7910789 0xa7437547f387e6 0xa523fac17302ea)) (q (w 0x1a72307c5af0c1e 0x152413d86078c0e 0x1fde06083f30582 0x1f6a3fcc6070a91) (w 0xfcc2a447db81be 0x1ff61d483cc8ff7 0x1ffe302869b0bc5 0xde4400c3e50879))) (q (q (w 0x147a401c16102b2 0x1fe413c48058a82 0x1482403c2c107e6 0x1f1c34048098b02) (w 0x192a3e3c4df0672 0x202e354864b8d22 0x196c31ac6910c69 0x1134407c335101b)) (q (w 0x204e29b85609023 0x184e35486910c25 0x1aba40ac55d0522 0x1a3c2cc481780ce) (w 0x135240cc0030be2 0x206e23684710422 0x152240ec6910bc9 0x207e22787a38f46)))) (q (q (q (w 0x9e240dc30f1035 0x1414233482184be 0x209620b83c29047 0x7e2413c25f0521) (w 0x11a2165c2cb05b6 0x1a8c2ae42db8302 0x16862d185a09053 0x185c2d1c6610c9d)) (q (w 0x20ae13781f88c9f 0xbb23e4c7c90895 0x132c1a4482d856e 0xbf428084fd06e2) (w 0x20be3d1844a8997 0x7e2418c6470895 0x193c14a48338a7e 0x3b412f83c9106b))) (q (q (w 0x18e63308638906f 0x47c2e4c5ad0b91 0x166c2cc80029073 0x16be2d787d29077) (w 0xba23e9c5c1023d 0x1e2c08f483d8456 0x14041ad84d68f17 0x4dc0ae44d789fa)) (q (w 0x2106031811c907f 0xcca402c3af1009 0x20ac14d484380d2 0x1792415c173038a) (w 0x16b42f545e58f0e 0x18662d686188bd7 0x18323c3c13702a5 0x20640f645ad8b5a)))))) (q (q (q (q (q (w 0x206625b85448c1b 0x7b2422c80d089d 0x190419c45f18be2 0x211e16281f88c83) (w 0x14f4219813907cd 0x181434d85c09093 0x213633485e29097 0x18da427c20f0509)) (q (w 0x21462e286378d16 0x214e08f8789089d 0x164e2ca85930005 0x179a2cac13502b9) (w 0x21562e285e78d16 0xf1a42bc1650895 0x12d44194859906a 0x20ce074811c896b))) (q (q (w 0x166c2cc87a70006 0x166e34885c28b33 0x158a15ac26f0569 0x212c13e45c38a6e) (w 0x47a42dc11f0f4f 0x97c14a485d80be 0x218632b844a90bf 0x472431c30f08e1)) (q (w 0x30c08f486580d2 0x21a60c081d490cf 0x1522435c13502a1 0x181434c827b0a12) (w 0x1fa413d45a58b4a 0x191c22646058b8e 0x17442e046998792 0x214408e45d18286)))) (q (q (q (w 0x214612980a48fd3 0x2da436c06910d1 0x198a437c0cd026a 0x20e622580b91072) (w 0x1782438c4850a4d 0x4e40a848738d4a 0xacc158851e90eb 0xace1c584468563)) (q (w 0x211a43bc22f0135 0xea41dc4847859a 0x21ee07c829a90f3 0x21f613e850d08cd) (w 0x21fe280835b09f9 0x11f2440c855023d 0x211a441c3c70a16 0x221617782eb0486))) (q (q (w 0x1492443c091014d 0x118424548898b1a 0x10941e5488b8926 0xebc20f83ca911b) (w 0x22461d483ce911f 0x224e16382d303f1 0x120244ac58d0a51 0xbf43ed48978a16)) (q (w 0x4ac01582868fb7 0x224c175489981aa 0xa1a44dc2ef048a 0x1984336489d81b2) (w 0x1c5438c87b08cdb 0x19d634586748e2b 0x115a38cc38f08ad 0x109422b47b1884e))))) (q (q (q (q (w 0x21cc3384425871e 0x158c24182988ce3 0xf3c242829c90e7 0x19ae345866a890b) (w 0x227e095802d0771 0x149a450c02d0779 0x125c29448a38926 0x229e0488234914b)) (q (w 0x11a2454c1c50531 0x4dc0a848ab8602 0x22be260854e915b 0xee2458c3170e8d) (w 0x144c2b148b381b2 0x22de28d8286916b 0xcda2d0c5a10005 0x91442348b980ce))) (q (q (w 0x22f60e4829c9177 0xa1a45fc09102c1 0x8c414c48c18336 0x231622e847e9187) (w 0xa7a427c84f050d 0xbc0aa48c78456 0xc5c22e8480805f 0x232e25a85629193)) (q (w 0xa62336c66d0b8d 0x1a4433948cd809a 0x5c40ba889c8ce7 0x8b611684b48d23) (w 0x233e16a82c903f1 0x121a468c5170ac5 0x231c17748d388c2 0x159427584b4918f)))) (q (q (q (w 0x9a443d48d58ace 0xbbc45d82ea91af 0x236612882f09177 0x153446dc51308e5) (w 0x237e25a856491bb 0x21da3cbc0310f2d 0x5d413a48778092 0x13ce25984f284eb)) (q (w 0xca2195c2fd0655 0xbec188432985fa 0x72e0b981ca8623 0x7320e7c173039d) (w 0x12cc27a41cd82e6 0x134e25884d28967 0x67a258c4b109a9 0x5c40ce419f82e2))) (q (q (w 0x12fe25484be833b 0x6c225ec4a90979 0x5b40da41b182da 0x5b60b681b2836b) (w 0xc7a0d9c2f3060d 0x12ac270430785ea 0x135625584de863f 0x62222fc4ad08bd)) (q (w 0x5ac0c5418982d6 0x137e08487de8317 0x132a270c57f0a49 0xd143d641f383e6) (w 0x5ae0b587a88997 0xa27ac59f0005 0x167400145978b2e 0x16762da80ae8007))))))) (q (q (q (q (q (q (w 0x7b2057c5b7015d 0x17bc0f6459f8bda 0x7b62f981ec8b6b 0xaaa114c5f90451) (w 0x18f419c42ab8c36 0x17b631f83388b6f 0xce22f7c6430671 0x194c1ee43398c8a)) (q (w 0x117e332845e87bb 0x1672288c68d0a21 0x1a6c155459d8d4a 0x144634d85108557) (w 0x171a114c68b0451 0x198405745c78cc2 0xf7633083dc815f 0x167a2eac6270ba9))) (q (q (w 0x1a4c2db459f8d26 0x165e34a85968b6f 0x17b22dac6950b69 0x1a3c2ec45ed8d2a) (w 0x17ce347862a8bb3 0xa2fcc68f0c5d 0x1a140f640038d0a 0x173632a85cc83db)) (q (w 0x17ba27ac65509e9 0x189431145ef8caa 0x173e31285ce8c37 0x18022efc6250bbd) (w 0xd0400b46018c4a 0xbfe17f80168683 0x5a17dc2fb002d 0xcf400b42fd85fa)))) (q (q (q (w 0xd161a28016867b 0x5a311c703002d 0x1d0c00b46258e6a 0x18ae39e80168c4f) (w 0x5a317c721002d 0x1b6400b463d8e72 0x5600a8348802f 0xd2231fc6ed0691)) (q (w 0x441a4400b8016 0xd2637a863e8023 0x188a0b7c16f08bd 0x1bc4312445f8dce) (w 0x189637f86268c47 0x18ba313c6f90c55 0x1bcc31e462b8dd6 0x5e36980168c5f))) (q (q (w 0x132a31ec82b053d 0x60443e44cb867e 0x6043f082788c7f 0x213c015819e8c87) (w 0x19a43214645850e 0x543a046438fce 0x194e3bb800b0022 0x195635686190525)) (q (w 0x198626982150aa1 0x19960c9826d050d 0xf241d383191075 0x19842a64685878a) (w 0x1f141d682fa8cc3 0x82c116468b877a 0x1a3607183ce845b 0xcda141c0330505))))) (q (q (q (q (w 0x844269468f908a 0x154410687e28d27 0x6ac30646958aaa 0x14dc2b2469b834a) (w 0x93c12181f88d4b 0x1b4e072883a849f 0x47a056c0ad025d 0x6a4462412f817e)) (q (w 0x47414781d68db3 0x136420785608dd7 0xec408280b68ddb 0x32c09a826d0de7) (w 0x17ac2e486ea8197 0x3cc00185bc8dd7 0x16f607485a081e7 0x1bd602e80570b41))) (q (q (w 0xa4a381c6a30895 0x17dc2d0826501ca 0x60c0be81a70346 0xa4a0bec1d903ae) (w 0x5f2390c0e504ce 0xa6a0bec7210dea 0x1cb413486f5821a 0x1ce6209844a8e6b)) (q (w 0x1ce22ddc0030b75 0x3741db473987da 0x4623a1c40b0e7b 0x12023d4c0e50176) (w 0xd8c2a847ad8352 0xd8c1fd86528fbf 0x1f8e29b83db0aa2 0x20ae21b84310ca5)))) (q (q (q (w 0xa42422c0bb09e9 0x69c14a45098a12 0x234040809e90fb 0x1b4e07486d291c3) (w 0x1ea408e80bf0b79 0x101c41545bd823e 0x2e407183bb07a6 0xcdc08f811d0602)) (q (w 0x187a3d4c3a900d2 0x7b615182e303da 0xeec1b080310621 0x1cf2171c0dd02aa) (w 0x10dc1e8461f8752 0x14c6298854891c7 0x1d02472c3fd0ca5 0x156a473c1050216))) (q (q (w 0xf6a474c21b043a 0x2e408f48eb8ade 0x86428488e891db 0x15e417645098436) (w 0x8f42cf85fa91df 0x12fe10084be8bf7 0x204a478c2690509 0x12b423348f38ada)) (q (w 0x43c083862491eb 0x86c10c829691ef 0x23e60c181d4852f 0x31a47dc21b0521) (w 0xfc24040c78b76 0x87410c88c4807f 0x231616888f08b77 0x140201fc03d007d)))))) (q (q (q (q (q (w 0xe2432048fd89c6 0x12fc2fb867e91ff 0x12ac2ac44bf8952 0x138c2b344af895e) (w 0x240e1d483ba9203 0x1562482c0690669 0x241e20c844d06da 0x151a47ac4a911e9)) (q (w 0xcd2484c4bb03fe 0x2ac063490b8712 0x243601b82fa818f 0x208e25d88231211) (w 0x752419c0571065 0x4431140238046 0x1892311c00b002a 0x21540ec490981be))) (q (q (w 0x2432488c11f121f 0x96c35a490d82e2 0x1a0c26a49138e56 0xee41ae840c8d07) (w 0x56c0a480a4922b 0x23400884370726 0xe4c052415b8216 0xc841c249178126)) (q (w 0x10dc049839309ca 0x15e446c88d4870b 0x17bc33e84bc91b3 0x246634484d48cfb) (w 0x246e27381c50911 0x2036226880d066d 0xa3c2f888f91075 0x203e407844e91f3)))) (q (q (q (w 0x240a48ec1a103a9 0x198c18085c911da 0x1662476c44d101a 0x18642e486410e42) (w 0x1a3c33183050606 0xf422ccc069089e 0x22ea390c8e71056 0x247e2bc87770dfa)) (q (w 0x2486167840905c5 0x7fc23385050a95 0x1e84334820103fa 0x94412288ca8a97) (w 0x247c3bc48cb8af2 0xb3c171491f8f02 0xfa41f986e50752 0xce42a585f69247))) (q (q (w 0xc0c32c82dd05be 0x1a4347844f0b32 0x1eec284823c8d1f 0x18cc31886190a96) (w 0xc1419949258c76 0x1e7414b823c924f 0x4742e085bf0a96 0x11a442681d4852f)) (q (w 0xccc183845d0352 0x3a441d8183060a 0x1804492829701ca 0xe2c32083390bf2) (w 0xa5e034868f071a 0x113c2cc86eb0cc5 0xb7c2fb430780d2 0x15140be84bb05ba))))) (q (q (q (q (w 0x17143d0879d0bce 0x5f629685c10b7e 0x643a083fd02b5 0xb3c065892105c6) (w 0x16f437280c70752 0x5f4419811f023a 0xe2c35e833904b6 0x248c14b8307071a)) (q (w 0x9dc20c84130e6a 0x1cfc3bb87750df6 0x1a43b087790e92 0x374478417d923e) (w 0xfcc3728297859e 0xa740bc891c8a97 0x47405c80e30516 0xadc2e485eb023e))) (q (q (w 0x152c225882f0cc6 0xb7447c454b84d2 0x1e3c07284bb044e 0x20cc08e85450ab2) (w 0x17242f587a10f76 0x112c33186590cae 0x5f42a5872d1246 0x1cfc3ba86fb0a5a)) (q (w 0x247c03487610e92 0x7e412282ec82fb 0x15542a884c90a76 0x16143bb86fd07d2) (w 0x166620386528a97 0x1614168823705d9 0x16f63bc817d0efe 0x1cfc3ba86fb060d)))) (q (q (q (w 0xc1e20984190ec2 0x1af42fcc25b05d9 0x16f41838601871a 0x247c3a487350a96) (w 0x5f43bf858505a2 0x6a40ea43078ef2 0xcd418987a88b7b 0x198c32d85c90c6a)) (q (w 0x152c30080690892 0x1dfc1688585060e 0x5f63bc874902fa 0x2392183c4e50ca5) (w 0xb3c1d482e31242 0xd0403f80a48893 0xff40ad80930726 0xea417184491242))) (q (q (w 0x32c16787770dfa 0x5a437286bd04b6 0x1d243bc817d02ca 0x5f624b852682b7) (w 0xedc1dc835d0621 0x112600380cf05c7 0x1e3a2a5c53b0a9d 0x19b408f46018e06)) (q (w 0xee418083328cdb 0xbf42e280df0c6e 0x38c0858313023a 0xea422483cd0796) (w 0x1bae296882e8d1f 0xed41dc83e91071 0x1cd600583108e07 0x1ea61db83b906ba)))))))) (q (q (q (q (q (q (q (w 0x17ba419c6190cf1 0x190241cc4190826 0x1782426c4190826 0xea438145af8b5e) (w 0x474189868c8e07 0x1be4347468d9086 0x215642a811c8d1f 0x7e2472c3710739)) (q (w 0x1492478c251048a 0x24760ad88f98b16 0xf4a347c0690d1d 0x1a3a48fc0e30626) (w 0x1e24226468f923a 0xf3a491c11f1243 0x24a60858925864e 0xfcc3ee80dd0dc5))) (q (q (w 0x18d4346492b87d2 0x112c331865b0b92 0x1c0c180877b1256 0x160420783a900d2) (w 0x56c48e868f0a4a 0x37406f80168d1b 0xb405486b0802f 0x239416782e50062)) (q (w 0x24341ae828b0622 0xc9c00b83b90fba 0x1a3e1d484490b16 0xa2a00bc10b002d) (w 0xc442068037059e 0xee43ee835d07be 0x1a3c1e583cf002e 0xea42938449094a)))) (q (q (q (w 0x74421f85810b16 0x1a340b4816502b6 0x189a00bc15b0a4a 0x56e3b980150022) (w 0x122c24382310395 0xa0e14182848397 0x15621d8c3b105fd 0x1562346c44b0d46)) (q (w 0x20c0aa468f8a5a 0x239627585628e07 0x24ae26384070f6d 0x24b612380910149) (w 0x27a497c57d0a49 0xecc1444931811a 0x24ce2be85208767 0x5e00b891d0e8d))) (q (q (w 0x1d2c48ec5810a49 0xc0c25c8464926b 0x12e61af831088cb 0x13d436981af0529) (w 0xc7a49bc5f50be2 0x9c05249398d02 0x21c4244493b814e 0xdec1954871890e)) (q (w 0x2c400582fc927b 0xed41dc83ff07ea 0x162c294493f809e 0x5a41c6844c8a53) (w 0x29c013808a9283 0x38c14f4027814a 0x15324a1c1a10117 0x23c417749458982))))) (q (q (q (q (w 0x22ca4a3c2eb0592 0x226401689498a3a 0x252e27188ca9133 0x140a4a6c0470655) (w 0x15d4292494f8986 0x254e18b881092a3 0x191e22586470789 0x233c17484f911d5)) (q (w 0x170a27cc5c309d6 0x16144a349558ade 0x255e038812a928f 0xcaa4acc09102b1) (w 0x256e1e783cd06f2 0x257603580f70251 0x257e09280430255 0x258641785070c8d))) (q (q (w 0x67a4b1c57905dd 0x213e143819f909e 0x11ba44bc8970f09 0x11ba4b2c4c5032e) (w 0x1274291496788c2 0x4824b5c57112d3 0x11b2068c0d100e2 0x1e324b6c49308c2)) (q (w 0xf22466c269119a 0x234414c496f862e 0x732468c1c509e2 0x93c1774971809a) (w 0x20a422542c7858e 0x124c23088709053 0x25d6249852292e7 0x1a1407380eb0b41)))) (q (q (q (w 0xba24bbc6410672 0x1f3c23e420d841a 0x1f3c24049798792 0x25f61d483b492f7) (w 0xb9a163c2c705d5 0x15d42b2497f849e 0x1e643f688829303 0x260e31883349107)) (q (w 0x119a4c2c10f1121 0x55c0a7498788ba 0x191e1d2864682af 0xf1a4c4c3eb0822) (w 0xd41db498b81da 0x594227498d876a 0xa14136890c931f 0x13ac2b349918516))) (q (q (w 0x159c11981609327 0x265e1cd8454932b 0x15822d8c5b100f9 0xea43dc499989c6) (w 0x266e21685668f73 0x2676274843b0acd 0x153a4cfc40b0aa5 0x2686267853705aa)) (q (w 0x268e1e68379079d 0xee22b5c56b0d49 0xeda1aec3b706ba 0x19ac2344915922a) (w 0x100c22949a58c12 0x26a61ff83bc934f 0xf2a4d5c5730a41 0x13c1e649ad8752)))))) (q (q (q (q (q (w 0xf424d8c3cb135f 0x26c2191c10b0646 0x42c1e949b38752 0x26de260846e936b) (w 0x6724dcc04d079d 0x19408e49bb89a2 0x26fe12f827a937b 0x26c24e0c06f03cd)) (q (w 0xb3c0a849c38a2a 0x271e2168454938b 0x152a4e4c3ad076d 0x14542a6454b8982) (w 0x15361ab835b076a 0x15324e5c49b0a4d 0x23e439d454d86b2 0x273e04180a8939b))) (q (q (w 0xdd427e49d18732 0x1fc0a649d38a06 0x27364e6873e93ab 0xf2a253c1d1094d) (w 0xebc1e649d78656 0x276e08087fc93b3 0x3f44c280470251 0x26162c187d481fb)) (q (w 0xed24eec5710a49 0xd409349df8802 0x12742934035805a 0x24ce24b8932824f) (w 0xec24f0c7b30529 0xec61e883cd064e 0x174a3e8c23f0fa1 0x6724f1c2dd05be)))) (q (q (q (w 0x11b410789e5806e 0x120411181b0841f 0x1ecc14941b188fa 0x279e3cc879d01da) (w 0x56e3b9800b02b5 0x78a4f4c40907fa 0x1fea014c0330052 0x15223fdc52d0582)) (q (w 0x134423949eb857e 0x3c443e818893db 0x17d42f884f50bb2 0x8cc1c184f28313) (w 0x17662c586f68707 0xc5c46487cf0791 0x1f3e08083ce8def 0xf12455c8ab0775))) (q (q (w 0x138c2e142a98552 0x27be309855a8b87 0x14924f8c4a10a4d 0x105c2ac45d98bb2) (w 0x176437d49f38a5a 0x1bee1c688108bb3 0xca24fac163023d 0x1faa4fbc48906f6)) (q (w 0x15fc29047eb856e 0x27e627588ce8aff 0x20924fdc37308b1 0xda648383690a0e) (w 0x5ba283c0750255 0x15bc4d0416f85f2 0x170e2b685c2920f 0x132a4d0c25b11dd))))) (q (q (q (q (w 0x36434544cb87f6 0x27f62bc88ba8d17 0x208a4ffc23f05dd 0x15bc27c482383fa) (w 0x11261d6844889f3 0x17ea16dc45d05b5 0x28062ec82bb057e 0x21162ec80bf1089)) (q (w 0x183240bc069102d 0x86c15180ab007e 0xa540e9827d04f2 0x18642f585ad104e) (w 0x86e2ec81a904be 0x86c0e981ff04f1 0x6a412f85eb0b5a 0x89c2d781d28437))) (q (q (w 0x16be36c81a90b76 0x9401f80ab09e9 0x1e7413e8469052a 0x178c2f087e70cd2) (w 0x60422e89cd04be 0x9f201fc5d90352 0x97c2d6821b003a 0xcb423440ab939a)) (q (w 0x754055c0ab0cde 0x6a424085f5007e 0x60412f85af08ba 0xfe2ec86d90956) (w 0x75436c84ab0155 0x2ae22e81a90902 0x265a10dc18704f9 0x1e644f0432d8aee)))) (q (q (q (w 0x39c1e345af8f3a 0x9f22ddc317074e 0xa94148460d934a 0x11ac18842a58546) (w 0x1bc17f446b806e 0x5c428e802b0c8a 0x11f618b847c8c8b 0x3b408d46d988ba)) (q (w 0x188e3ae8622934b 0x62a3aec317078d 0x3544ab418b83fa 0x3640cf889c81ab) (w 0x227607186f6833f 0x194a4abc0d90a0d 0xeea4f0c43b0866 0xcf41a282fb081a))) (q (q (w 0x5c406c8645067b 0x6e60dc81e2868b 0xd120efc1df0255 0xb444ab81e71382) (w 0x4aa1a2c193059e 0x11241a241dd83ba 0x77606c81dd0326 0x1bc3e881b903f1)) (q (w 0x9b448a833d068e 0xb1416781750a3a 0xa2c14382cd05a2 0x4aa0dcc95701b2) (w 0x76e0dc80d903b6 0x9b41dc895f05f5 0x255c06c82850a3a 0x77219ec1b902e2))))))) (q (q (q (q (q (q (w 0x6e40ed833d03be 0x27ec22941b981b2 0xe54202845483b7 0x77e334863e83bb) (w 0xcf606786650891 0x176420d841d0ba5 0xe5c1c8800a868b 0x11341a7844a868f)) (q (w 0xe462ec869a869f 0xa2c9c5d90b25 0x17642cb40038bb2 0x16862ec85a08b2f) (w 0x13d2322c5d91075 0x17642fa44f58bb2 0x17de2ec85f68beb 0x167a2f8c5d90be1))) (q (q (w 0x17642da459f8bb2 0x19962ec86848b6b 0x174a079c5d901e5 0x17642fd45d38bb2) (w 0x31e2ec80c68bf7 0x7b225fc5d9097d 0x176436941ed8bb2 0x1a6e2ec89368d0b)) (q (w 0x278a369c5d912ed 0x17640c4483b8bb2 0x17661c485d28313 0x5b249bc4db0ed1) (w 0x17d24abc4f50bba 0x168419c497789ea 0xb7c4f788269383 0x9f24f1c1ad09ba)))) (q (q (q (w 0x27e44aa49ef8302 0x83610a820c93f3 0x85620a84110c81 0x27ee12f80ed0525) (w 0x762501c4910911 0x26444a44a058302 0x252606c895f050a 0xa724c8c3271369)) (q (w 0x6a441349b58202 0x26cc1d489d6940f 0x28262ba856293af 0x9e416e8205007d) (w 0x1e743f3825f140e 0x19a423385e10fda 0xfe22e81810bc6 0x25c614c89710535))) (q (q (w 0x9e2505c03f03a5 0x97c0ec87ff8ffe 0x3b42d74a0d8302 0x284607683c8941f) (w 0x284e14a850f1315 0x279623789e508d9 0x57250ac3a70a21 0xc3c2394a17825a)) (q (w 0x286e07783c49433 0x1e1250ec2270ba5 0x287e3cc87bb0f22 0x282e0d481811415) (w 0x288613082630721 0xa7a44bc317112d 0x1a40ec4a238202 0x26e602889b8944b))))) (q (q (q (q (w 0x225e3cc87ed112d 0x1d72513c0510655 0x13d42ee4a298f32 0x5e414041b18362) (w 0x14942c587728bbb 0x1e14285847c8ee7 0x27cc354864b0ce6 0x105c2234673882e)) (q (w 0x28b606981249457 0x169e2d387b30ca9 0xcaa32ac18104f1 0x17c3424a2f8096) (w 0x28ce34285f09463 0x284251ac2b704f5 0x98413c4a11882e 0x280650085fb146f))) (q (q (w 0x28e620c84db0ab1 0xf0a411c82312ed 0x28ee18b83a50836 0x12022cfc59f0cf5) (w 0x40c437467b8722 0x113a437c3ad04e2 0xd4e1c5833706a6 0x28f62f881a70c89)) (q (w 0x28fe07380eb0b41 0xcba42bc3f310ad 0x16d42ed4a418606 0x1dcc3bb4a4382da) (w 0x11fe282847e8ee7 0x225a3bbc0670669 0x3c43224a458352 0x164c2dc80c4948f)))) (q (q (q (w 0x16e607885a0818b 0x28fc2d0831d078d 0xcb6216832c9493 0x62e0ea818b03ad) (w 0x2352216c13702b1 0x1caa46cc8d905a6 0x7401148d791ae 0x8e2998338803b)) (q (w 0x60412f817b02d5 0x14e046805282d7 0x14ce29a82a30ab9 0x292e24884e311a5) (w 0xc5418b85ef02dd 0x28de15d8a3682df 0xc5c19c85df0369 0xb5c17641b5862a))) (q (q (w 0xadc2ee88dc8bbf 0xa622eec4c10faa 0x2ba46ec17502e6 0x138c2b140af81de) (w 0x11842718a02949b 0xc6402d83329407 0x293e248846c80b7 0x293a528c4cf0339)) (q (w 0x1dcc0fc4a4f88c2 0x206e3b9881a83f3 0x135a31ec7730c79 0x1dcc16544d78ee6) (w 0x211e3b988468597 0x22ea449c7731125 0x1dcc46748bb8ee6 0x22163b98884919f)))))) (q (q (q (q (q (w 0x1a52005c7730015 0x1dcc12746958ee6 0x463b98010849f 0x1ea200ac7730029) (w 0x1dcc39a47a98ee6 0x13e63b984f88e6b 0x24fa478c77311e1 0x1dcc4fe493f8ee6)) (q (w 0x251e3b9894693fb 0x25fa44dc7731135 0x1dcc163497f8ee6 0x1f463b987d0858f) (w 0x27e21a3c773068d 0x3d431247738ee6 0x294e084829e93f3 0x2c00a80110c5d))) (q (q (w 0xee01d83348c5f 0x3e414d85170ac9 0x2c00a845e94ab 0xe0e1c1816088bf) (w 0xa6a46fc99511bd 0x24404f499581c6 0x296609b81f894af 0x5b222fc01108bd)) (q (w 0x146c14c416d843e 0x80e101827894b7 0x7e252ec58f1135 0xb5c175483f907e) (w 0x298647882ec94bf 0x298e08481030e81 0x148a4fbc9f70915 0x3dc3a04a658936)))) (q (q (q (w 0x139c2444a6781ea 0x25ee4bd898a94d3 0x13fa4c5c42b0ca5 0x5a435e4a6b89da) (w 0x29be022874094db 0x7e2470c06d11c1 0xd7c25844cf899e 0x92c47044b188de)) (q (w 0x23862ba876e8497 0x194a2adc2230ab5 0x12343b54a718272 0x29d631b833494e7) (w 0x224c16984eb09ad 0x29e607a862694ef 0x27e253dc0590235 0x136424649f981ee))) (q (q (w 0x107418d897894fb 0x107642581188637 0x189608181090c49 0x7b614a821f03d9) (w 0x11622cfc59f0979 0x4e40a74a7f872a 0xbc644982f09503 0x5c60b8817303c9)) (q (w 0x57253ec31314f9 0xdd43294a7194e2 0x123e194848e9507 0x1a52409c4ef1025) (w 0x1fb40554a85847e 0x5ae0bf816a950f 0x216241ac8350789 0xca2544c1a70632))))) (q (q (q (q (w 0xe3445c4a8b8096 0x125c24e87589173 0x1c9424e872a951b 0x199c2f58a86951f) (w 0x11740c084670cde 0x13ee27d88ca88cf 0x14dc2b1837f0d49 0x21060b488409197)) (q (w 0x1b7a543ca5f0dc5 0x1bc637886b7058e 0xbac17782c9049d 0x243e487811a9523) (w 0x2a4e14c883d12e1 0x18fe14087eb0c7d 0x9f23f5c23109e5 0x212c08d4a9582d6))) (q (q (w 0x2a6604b81f8952f 0x1f0c1b183df0ca5 0x232c27888cf07b6 0x194a278c6a512aa) (w 0x294423847c386ce 0x13424548cb88da 0x255654282ec809b 0x23c2528c84b0501)) (q (w 0x13240fc4a858a96 0x221e12388869537 0x55409c80870ca5 0x824237408782a2) (w 0x68453e420993ca 0x98c130867a88df 0x279629c845e8cf7 0x19824b3c49112cd)))) (q (q (q (w 0x14ec267466193ca 0x279602b811c899f 0x155253ec4330c5d 0xb2e1658551099e) (w 0x4c2267c1c50541 0xc04465413187b2 0x3e41c1856887b3 0xd9604183648707)) (q (w 0x1eaa2b4c17b04f1 0x3c454447ab89de 0x25c119848e9197 0x80425f42338132) (w 0x2be13380ae891f 0x8ca0b7c2f902dd 0x6040554233845e 0x6d618c81b48157))) (q (q (w 0x2ba133c57914ed 0x12b40b740af874e 0xbe62bc88d882df 0x99a0dac2f50369) (w 0x1a44d2426785ae 0x155429d8a9a895b 0x179c05544bf8aa2 0xa8246cc7ed0157)) (q (w 0x108c4c549a58a2e 0x20fe45f883e9317 0xf6a45fc8330901 0x183c2df43db8fbe) (w 0x1f7e0bf827c8c1f 0x3b44bd850d10b1 0x124c277887092f7 0x262c22a4a7788c2))))))))) (q (q (q (q (q (q (q (q (w 0xfdc21184529513 0x1184107896687ef 0x1a40c0885a841f 0x1f9c334863e90b7) (w 0x1ebc08c463f8302 0x39c20e827c8f5f 0x39c3d74a9b84c6 0x1e4c08c47af874e)) (q (w 0x77e3f381de8f27 0x15fe387857f0e09 0x76c2a683f70c45 0xfdc22f462388b2) (w 0xfde22c81db0a9a 0x1164229854d0e29 0x1304107898488bf 0x864247420f8922))) (q (q (w 0x9f4434835304c2 0x77c2f386370cc6 0x17042e285c90fce 0x604034811f1222) (w 0x77c0b28a8683bf 0x1c6c2a1875f0b02 0x14821a9c809092e 0x1d4a247c5430f7e)) (q (w 0x18fc3e9471589c2 0x125c38a498580d2 0x4621a9c353091e 0x24cc386448f8f12) (w 0xd4c24988088e2b 0x24cc36543538e2a 0x77a1a9c3530e2b 0xc2418341df8a86)))) (q (q (q (w 0x11b410484fd0996 0x82623084910982 0x1af4372825b0bbd 0x1d840ef816902ca) (w 0x1b3438e87790412 0xcc1de41df8e1e 0x1de2019c30f10c6 0xd4c0ef82098b0a)) (q (w 0xbb4121869483bf 0x139c1198234860f 0xa84176851b119e 0x76407181a1046e) (w 0x17042f1811b10d2 0x1d840c080690c7e 0x1c7437e83bf041e 0x1de42c384010e1e))) (q (q (w 0x1b3439681df0eaa 0x24446741df86a6 0x5cc14e420f82c2 0xda4226417582ea) (w 0xda61b78a1c86a7 0x177e03f80db02a9 0x1a56215809302c1 0x12322ccc3fb0b31)) (q (w 0x29d42e24a1d8652 0x2a762c08a6494eb 0xee4016890d03c5 0x147413787d10052) (w 0xa7c14c810314c6 0x2a7437e81bf09be 0xa454e872c8053 0x654431402983be))))) (q (q (q (q (w 0xaf42fa41df88c2 0xc143f041e38572 0xc420c3c1870436 0x98413d42bd86ae) (w 0x137e1d3895684c3 0x16bc237c46f0551 0x33443547d19422 0xf1416f84de8fc3)) (q (w 0x27343cc89e70b5e 0x1eec3e844df81da 0x1f4620b80ed0f32 0x100437e8587060d) (w 0x57c09680ae90d7 0xa54207809112ae 0x180c305879d09be 0x21ac4678a35042e))) (q (q (w 0x273423b86fd0d7a 0x194076825f03a2 0x3b408d805900be 0x2552057c58714ca) (w 0x2bc2e087e7146a 0x299420086fd04be 0x29640af40af8b0e 0xe741ba8373046a)) (q (w 0x29c4aa80830b0a 0x704125808d013e 0x177c3f082550e82 0x1b9435e82d70816) (w 0x46402a816502d2 0x1d5437e80ed0236 0x86c26f424b815e 0x284424a80410ec2)))) (q (q (q (w 0x1f9c3cc87d10b5e 0x105c12585c10b7e 0x74407684770eaa 0x1e02057c0af04be) (w 0x2bc125c78309e2 0xa42a18a9d0dfa 0x2bc54e871c815f 0xb244788778815f)) (q (w 0x1bf42c382eb05de 0xf141d38a9486eb 0x69c4e6841705ba 0x92c1cec25f052a) (w 0x1f9c3ce879913f6 0x3b42a185c10b7e 0x1d5425686fd0eea 0xa4057870f06ea))) (q (q (w 0x76c1cb86608497 0x1004249849708b2 0x12b4032857f0d66 0xe5e21f80ed0236) (w 0xfde2c0840107ed 0x10044ba863f0c45 0x170412583f70b02 0x2bc0148397015e)) (q (w 0xc1a1cbc24b0b02 0x1acc36a82d70816 0x46c08c806502ca 0x137a183c6e701da) (w 0x124c0208707030e 0x1e643e885af1422 0x17042df87e70cd2 0x3b423b8417060e)))))) (q (q (q (q (q (w 0x170c38643078b02 0xc1e38283070e26 0xca4199800507b1 0x222c244831306f6) (w 0xf663a684610926 0xfde20b84af0739 0x17c2278c9330ef9 0x5ec0bf875b0cca)) (q (w 0x9ec13e888b0546 0x15ac20783c90626 0x87c1ec83f709e2 0x27bc4fd82950342) (w 0x1e743cc87bb0c6e 0x17042df85c50fce 0xefc18384ad00d2 0x97c05780ed139a))) (q (q (w 0x92e1cb824b0052 0xc1e2c0840108bd 0xe5e3e884970e35 0xe5c38f85c30e35) (w 0x12b42df83070e2e 0x2bc125871d0e02 0x1041e440298052 0x1c5401486cc8083)) (q (w 0xd1c18840298052 0x5417d40af8742 0xc3c18483490022 0x5417f83ba8497) (w 0xd24008800b0e6a 0xbd417b83c2860f 0x19941b7868285eb 0x1f9217bc3c90552)))) (q (q (q (w 0xb5c20585510a2a 0xa406080b90dca 0x3ac4f243478412 0xf141138790872f) (w 0x1c7217bc2f70552 0x5ec0c44347868e 0x10426f41898302 0x1063cc80ed0b5e)) (q (w 0x2a1a1d0c41710c1 0xd1c49980c10b02 0x1eec17b40298052 0x24cc38d42f78f32) (w 0x622014c029068e 0x4720c4c9cd04be 0xb405043479242 0xf12016c3110062))) (q (q (w 0xf6620d8031874a 0x286a062c9cd0189 0x1ce447f43f7874e 0x1b3222fc34f089a) (w 0xa436544df8052 0xb7c0d188268053 0x137c499802889e3 0x28604680a08053)) (q (w 0x190a26fc0f110f9 0xbec4ef456b856e 0x2c00a834905fe 0x76c26583950022) (w 0x76e2c1840108b2 0x298217dc5f71231 0x1952200c5510a76 0x13343db453b84be))))) (q (q (q (q (w 0x133621d89e10b32 0x26fa2bfc0c90c4d 0x1b5a2c1c1191096 0x181408c45878182) (w 0x3b40b280c10b87 0x1bf44a3460584be 0x100620584008c47 0x22aa31fc38b1481)) (q (w 0x21021d1c3a30a16 0xecc239464381da 0x11ce03286bc8767 0x1e52330c3ab0a3d) (w 0x2cc13a4683862e 0x2092359c51f0776 0x68444e46d58a1e 0x1eca373c2990536))) (q (q (w 0x27ba380c5bf0f32 0x10760608165083a 0x1e743cc839d13cd 0xe762e085bf0fce) (w 0x21a2382ca75023d 0x47a338c8c90ce2 0x1fa419a470794a2 0xa5428588be8e27)) (q (w 0xe74256450b90b2 0x142a1cec0ed082e 0x29aa38ac97b0a1e 0xb2616488cf11e2) (w 0x2322210c4211331 0xc1423447178352 0x233c25f41838306 0x100616b840088d3)))) (q (q (q (w 0x26f225fc0ed0b05 0x13dc22a471f82c6 0x1c56076871489ef 0xc5c38a47918352) (w 0xe944e047158352 0x1f9605880e08f6f 0xa4a3d3c7a70959 0xd2417f47e99076)) (q (w 0x2096287875c8693 0x29f242cc04b02c1 0x59436348618876 0xfc4227486b8dc2) (w 0x84c013487d8716 0x91c0fc4213814a 0x83610684d2848f 0x134e35f81670d5d))) (q (q (w 0x28fa35fc06b0241 0xfdc2dc488b80ba 0x17409743f785ea 0x16e602e8866825f) (w 0xd4e3dd879906a5 0x135244ec8d70e35 0x9ea2acc559044e 0xe2c19c48ab83c6)) (q (w 0x15fe06b857e917f 0x1d9a46bc0ef148d 0x24e247fc4ab0db2 0x1b6446485ed0446) (w 0x840d9422391fe 0x1682010c335065e 0x11f236cc0c3017a 0xd5c236447d89b2))))))) (q (q (q (q (q (q (w 0xc5c421435b86b6 0x232606983b69087 0xa82424c3ab1091 0x17c49348ff8212) (w 0x3ac18e83c8921b 0xc5c2dd81b09233 0x248612a82e68363 0x154e2a986930511)) (q (w 0x1a4e422885d09e9 0x28620e4c1c911fd 0x188c3bc48458336 0x1e643f681b08c47) (w 0x15c18e87948363 0xe8c1e2405781d6 0x267c1af8552863b 0x1d0c1de85150a3a))) (q (q (w 0xd7e20580dd05b2 0x4ac092807114f1 0x188a2a9c95d0afe 0xb742ae4743923a) (w 0x7cc0fc485d8a6a 0x14f429f891b090e 0x138c4a585630a26 0x37c46041f38af2)) (q (w 0x2306513829e8a7f 0x23d2469c4e511a5 0x12ac0c087c10fde 0xfcc160882e8f83) (w 0x28f247ac1650fdf 0xd5403e48ff8346 0xf3c21b832a80fb 0x23fc342829486ab)))) (q (q (q (w 0x246e12f80bd0186 0xb5626482d50aa9 0x1a4434821903b1 0xdec27f44c98302) (w 0x21261fe8848924f 0x121a302c2c10c09 0x280a499c4ef0642 0xed2028ca4b00a2)) (q (w 0x15a249cc24b07fe 0x22dc4314569857e 0x162445248b78336 0x255e249847092ab) (w 0x7e425a82ad10e5 0x234417782eb0416 0xab613788f08417 0xf22439c97105de))) (q (q (w 0x1bb63cc88830dda 0x11943ae83d70445 0xdac33487990fda 0x47438985c10b7e) (w 0xc5c22e84770f2a 0xdae44982ea8447 0x1c5a0b8c25702e1 0x27da1ebca071066)) (q (w 0x5ce0bb8173001e 0xea4080835513b5 0xd561ae831082ef 0x1d7629b856d115d) (w 0x1fea457c3a912b5 0x1a4437448d18c0e 0x1ba6518811e8d23 0xc541e4495b8232))))) (q (q (q (q (w 0x180c46c860892f7 0x25de05e897691b3 0x114a4e0c35908a5 0x100c30f49db87ea) (w 0x15ee2bd89c68c3f 0x271e13488470509 0xbaa4efc0911125 0x8b62b382ef045a)) (q (w 0x198220fc41f1361 0xe6c22c46618a7a 0x2f42cb49b18b1e 0xd7423583b88b2f) (w 0xf124f2c28b08d7 0x31432280ed042a 0xd561aa88b2818b 0x6c602f80590361))) (q (q (w 0x113a459c85503b1 0xd1a4f3c38b07de 0xc84469434780d2 0x27ee47c877c93ef) (w 0x14744f24a038f02 0x217e0d4885e9433 0x27a3d3c25f0f4d 0x11b204fc0a906ee)) (q (w 0x2762054c49d0986 0xc5c28543778862 0x117430649d98352 0x10541c486988c1b) (w 0x6bc307811c9437 0x9bc0fc460f80b2 0xde41254a278536 0xea41d883cf07be)))) (q (q (q (w 0xdec1bf83d086f3 0xec603485bc86f7 0x16f602c803d0239 0x21a2026c04d0395) (w 0x2a42ac06910aa 0x28c620483fd013e 0x28f620483fd0015 0x29fa446c3211119)) (q (w 0xb041404a4187fe 0xaec47f4a478182 0x7b60f6829294a3 0x18320d9c34d0365) (w 0x11844ab434d8302 0x255e218824a8c1b 0x195252cc3fd076d 0x1eda46cc25f11b2))) (q (q (w 0x1efc29247b7874e 0xd0c20647bf887e 0x105c37543438676 0x1bae18489a8881b) (w 0x3823d5c5730f55 0x96c17740e1800a 0x111a530c5751353 0x22d443847a38f46)) (q (w 0x22d621c82f890e3 0x1c6a156c2ad05d1 0x103238dc71d11f2 0x169c3c7471d856e) (w 0x29ae09c815e8b4f 0x29d620b80ed0b4d 0x29f612288cf1509 0x147a0a6c1370299)))))) (q (q (q (q (q (w 0x2c405983cd07c6 0xde405a851e8167 0x2cc1db83b907c2 0x293a059c4610752) (w 0x113a05ac24b0986 0x1c0594379891e 0x2ce08683d2800f 0xf3602f80590c89)) (q (w 0x57a1f0c10d02b9 0xca20afc2e713be 0x2662028ca4b00a2 0xdc44d643e38af2) (w 0x862f98020891f 0x84a28fc58514f9 0x23ca109c2430122 0x27da274c4e9086a))) (q (q (w 0x15642ae45f38922 0x15b62b6892a8ab3 0x23ce20c8389088d 0xa7613881070539) (w 0x2282234c58508d1 0x2c417e48a181ae 0x2c64d689b30ffa 0xb8209fc13f0de5)) (q (w 0x157434782270a66 0x14ce2f786210a5a 0x3822aec58f1481 0xff454040e1801a) (w 0x24ae0b489bc8c43 0x1bca4ccc84d08bd 0xc2c48141418282 0x26ce04680a48de7)))) (q (q (q (w 0x90c12788930f0d 0x1e1e03287128487 0x24024dec30f1205 0x2c43ee49018af2) (w 0x1fba4efc3a9131a 0x30c2cb47ef8a5a 0x27de28b82988b2f 0xd4a525c0fb0251)) (q (w 0x25341e74353882e 0x10b412743cf9346 0x21de43b8158885b 0x293e13781370542) (w 0x424f6c19713d9 0x22f2330c4ef0cc2 0x92c2364a7d821e 0x29fc4dd860c94ff))) (q (q (w 0x26ee24984610496 0x29fe06480d70e81 0x10f24fac0c113e9 0x1912540c33b067e) (w 0x1afa542c12f072e 0xfac2ec46bf81ee 0xd3e1a7844b089a 0x5b6149816d0529)) (q (w 0xdb425e8305065d 0x1912149c4ab0bde 0x174c149836d0076 0xf241e183a5074e) (w 0x17c41a2867f0d1e 0x1eec3cc85f50bee 0x1e3c113868e8077 0xfd41ff86528527))))) (q (q (q (q (w 0xd162bc899c865f 0x1f20efc49503bd 0x5c437c407d840e 0x4fe139813e82e3) (w 0x234a103c0df116d 0xebc20f42738922 0xebe21487aa86db 0x123a1e1c5850801)) (q (w 0x12ac17d440186e6 0x107e37c88de85f7 0xb2218dc4db0635 0x163c45d42c98b0a) (w 0xd5606c83548853 0x1992225c3151435 0x2f454d42f585ea 0x12f6074860e891f))) (q (q (w 0x14ca0d8c0690361 0x4f415a4533895e 0x108209ec5411126 0x156215ac5770a7a) (w 0x8c34483390836 0xbfc3e7862a8047 0x23ec0e942fd85fa 0xbfe16087bc83a7)) (q (w 0x27220a9c08102a5 0x27043d8441b819a 0x6cc1994421884e 0x108c4ed41b3866a) (w 0x185433a80aa8667 0x4e41fc83e68157 0x11ee23d82a887f3 0x16fc2e4866306a5)))) (q (q (q (w 0x72e19481ca86a7 0xca62b884e310e1 0x10ce29e84330ac9 0x494095889913f1) (w 0x15de2bc88fc8ae3 0x228c1aa851d033d 0xeac1fa87c4833f 0x15c606c857086ab)) (q (w 0x47a2ecc0690f15 0xa4a307c1191116 0xc54485462b882e 0x19d618583bc8ccb) (w 0x91a33fc8c312e1 0xe943e4424784a6 0x6c432b42538822 0x20604088508363))) (q (q (w 0x263a3c5c80102b1 0xe2422647ab87e6 0x1dde1c687768f63 0xfbc22383510a89) (w 0x1461a2805086a3 0x1ef61a883eb0f8d 0x29ea0e7c045039d 0xdf451747c581d2)) (q (w 0x1f3e29688068f93 0x68c30c85eb03a5 0x2006423871a83a7 0x2422168c2d10e35) (w 0x105c3734807819e 0x211e3df875704d2 0x1d8c423878305dd 0x8ac3b686250a7e)))))))) (q (q (q (q (q (q (q (w 0x1dfc13488a90f1a 0x271c46688068457 0x9a414c86ff0456 0xdc43c422b8e5e) (w 0x43c47b8807050e 0x8ac3c6874b04d2 0x12444b2422b8e5e 0x139c453462588c2)) (q (w 0x99416e82aa8dff 0x49c3bd42658a6a 0x1dea29ac77f0557 0x201e3bf874b8b16) (w 0x201e40388a50ef5 0x1b3c38887150eda 0x8ae115877f0ae2 0x1d5c11582ab002d))) (q (q (w 0x1c44367877f0f7e 0x90c52b422b8ae2 0xff443a42ab9126 0x51c4ac88928e23) (w 0x28e03f80a28eaf 0x24923dfc9250c4d 0x5a434140ff81fe 0x1a0e35d876900ca)) (q (w 0x15d429188dd0415 0x107444986e0908f 0x2a34275871b05d2 0x974134826f11e2) (w 0x211c33f87090ed2 0x15d429188dd01c6 0x21a415b87fe908f 0x2a3403482e90302)))) (q (q (q (w 0x7e4279870904a2 0x8c4241825d04de 0xa7c14d871b0342 0xdfc46e88470f1a) (w 0x13ca128c5750a46 0x15d446e823110e6 0x298435b423188ee 0x93c1774483824e)) (q (w 0x24ac2418683049f 0x25e4376845d0b7e 0x9bc118829f01c6 0x94423b83170cfe) (w 0xdfc26c840f11ba 0x189a118c5750abe 0x1d4a128c0df0212 0x18c2fd44839112))) (q (q (w 0x36c066862689e7 0x7642b48a008abf 0x17242f585ad1082 0x13c415284f283b3) (w 0x23640ea84a90402 0x119c505803f0156 0x27d201fc1a90302 0x27aa055c2ff1096)) (q (w 0x291a0eac5690c0e 0x108c1fc420191a2 0xfe608287fc854b 0x13740d685090451) (w 0x5620d6c2df0442 0x2852110c15d0702 0x41c313422984c6 0xab45494107821e))))) (q (q (q (q (w 0xa5e14b871a855b 0x23e0e1808f0469 0x22b20e1c61d05c1 0x91612288f11126) (w 0x70a1c0c5710d9d 0x15d425941c38b6a 0x12c430644b38b16 0x12c60ce849308c2)) (q (w 0x9e2027c04f02c1 0x1aa42d6864b0daa 0x25b2279c9f30d5a 0xcc40d830f06c6) (w 0xf22019c49308c2 0x15d453243639062 0xb8c06482fc8a13 0x35c43c42fd8752))) (q (q (w 0x228c49282fd006a 0xd637c80fb0752 0x1cc217ec89f05c5 0x15c620784171302) (w 0x22f2306c5530d75 0x33c06f862704a2 0x9a437c88a9138e 0x15d4105852284a3)) (q (w 0x4dc06d89d48417 0x21bc0e4897f0c4e 0x1be444981690d76 0x8640da464b9152) (w 0x22cc3ca89890f4a 0x23d4371864b10aa 0x82c3be84170a5a 0x1d4c37c899500d2)))) (q (q (q (w 0x94438d81810ee2 0x1c343af872b1112 0x228c4e587430ef6 0x6d443d86ca836b) (w 0x26043be41b58e56 0x2822105c40f082e 0x1522118c9810462 0x27cc14986650f7a)) (q (w 0x1eec31b865f0d42 0x180c304860b0b5a 0x2892325c52d04f2 0x1aec11b89410bca) (w 0x192c15b897f05ce 0x1cec37c82310efa 0x1c34034820b0ee2 0xbf2118c70d0302))) (q (q (w 0x183211bc51d01a6 0x8dc37187ef02ce 0x8c436589510efa 0x1dec3af84770416) (w 0x9bc28b825d0e86 0x94438d8753036a 0x228c4e5872b1112 0x82e08387be836b)) (q (w 0x41c10582710909 0x27a447a86e2820f 0xea43fe89a3081e 0x14b4083898d021a) (w 0xd43be877b0d96 0x254429383a9123a 0x2224128871b0ea6 0xd60da87470e56)))))) (q (q (q (q (q (w 0x1fba083c0170e35 0x2140ab41b582ce 0xa9400581dd080a 0xd60be803482af) (w 0x2632105c58b14c9 0xc842464231947a 0x1044018423789ca 0x6ec11f81e48063)) (q (w 0x97c0e981d884a3 0xe8c1c580c483a7 0x1944337805b066e 0x2f406181d30c76) (w 0x27340c0841d0f4e 0x16e076806904be 0x76619084371359 0xe8c18188cb0189))) (q (q (w 0x97c20e89cd00b6 0x1e9c06180bd0172 0x6040e9866f0ca2 0x1b4a02dc0ed00d2) (w 0x8c417140c592f6 0x2c51e867483a7 0xbf628489fa854b 0x1e8a181ca790249)) (q (w 0x4aa19bc3eb0a5e 0x67e0cf80d91132 0xe8e29384970905 0x10164e682bf14a1) (w 0x24a42bf441d84f2 0x5f407d81250752 0xc8407d88e2890b 0x14be48e88068a13)))) (q (q (q (w 0xbdc1f486571455 0xe3403c80191142 0x1aec07180f70256 0x1b8c2a98a2d01a6) (w 0x1c6c12f81810f9e 0x1d7c3868417033e 0x228c4a889fb0e8e 0x11dc242852f02fa)) (q (w 0xe8c4e58035139a 0x37450c8284833f 0xcfc4dd4485859e 0x7c60f882750cc2) (w 0x1b2a116c22d1301 0x7bc258419f833e 0x67e0be819e84eb 0xc0a19fc3ab14b1))) (q (q (w 0x1c6a06ac95d01aa 0x2c1a440d981b2 0xd263e883a08607 0x1e9422587c70d19) (w 0x1b8c0b283f31312 0x105c29687710ebe 0xe8620b85a705be 0x1476171851d109d)) (q (w 0x3b44e684770741 0x8ac3a98035033e 0x5f4451891d1396 0x149c242895113f6) (w 0xe860be87528457 0x8ac1d180170e19 0x272c0cf817d1146 0xdea00bc71b1112))))) (q (q (q (q (w 0x1aea026c321009a 0x1e6c332422b871a 0x1c6a1bdc415062a 0x4418140dd81ba) (w 0x10441f686468607 0x140ef81ca8747 0x212c10d400588c2 0x46a0efc05f10ce)) (q (w 0x77a10dc6170b8e 0x69c42a41df8186 0x44c14a41a781d2 0x17843f3879d13de) (w 0x1a412f88690bc6 0x105654b89ee8823 0xa52242c0c300ba 0x97c30c85ad083a))) (q (q (w 0x172c09987f6883b 0x394074801b0006 0x47c08c87f30286 0xfcc30585c70b56) (w 0x97c4e682ff0582 0x59400b80c1006a 0x92c39a4003833e 0x277c49f83f507fe)) (q (w 0x255437c89ad0ffa 0x1d1c21383a9111a 0x201a00dc3a112aa 0x6e48e801b0006) (w 0x4ce1d481d90461 0x24920ecc58b1135 0x33420a862701c6 0x4cc03482e30172)))) (q (q (q (w 0x97c371875f0e1a 0xea40cf8035002e 0x1052099c9cb02fa 0x9d4259423180d2) (w 0x25cc4ba8033009a 0xd414684610926 0x5f448e801704ee 0xce00d81331396)) (q (w 0x13636d86ef03b1 0x26fa00dc0330036 0x1d1a099c5470c0e 0x290a00dc0330036) (w 0x16fc3ce8295043e 0x405e879f0232 0x4c42ce400184be 0x5fc0c482f5074e))) (q (q (w 0x17d448d85cd0f4e 0x68c3cc89cd0be2 0x97c076879d052a 0x30454b82fe8067) (w 0x30416081328263 0x12c400681f08267 0x3653b80050396 0x17c448d864f05e9)) (q (w 0x62606180ed139a 0x12b40c4817d0ee1 0x67c01a801b002e 0x97c2df86030ad2) (w 0x6262978035002e 0x124c3af848505ed 0x11dc0c487d1092e 0x105c076825f139a))))))) (q (q (q (q (q (q (w 0x6c53a82df05ba 0xd40cf852f002e 0x125c24d870c8313 0x9e40bc82508397) (w 0x1aec49082b71126 0x97c371870d1256 0xc00b803501da 0x72c0b9852f033e)) (q (w 0x5b20b9c01b077e 0x17c02c82f50c9e 0xd9c50e405981da 0x8c0d0816d89b2) (w 0xc64355883713e6 0xbd432285a30072 0x273423b85f70be2 0xb7c16e80ed077e))) (q (q (w 0x14b434b835114ea 0x2f43e88657082e 0x80c2a341f18186 0x16408d4203857e) (w 0x105c076847703e2 0x16d42ed85f10b7e 0x1f4434b86030406 0xb7416f825f0a5a)) (q (w 0x5cc105870b14ea 0x72c3e885bf0c06 0x67c01a80170312 0x1d4202cc52f0036) (w 0xca0b9c77112aa 0xce12f82ff0ad2 0x1640be88950ea5 0x103c18e418993f6)))) (q (q (q (w 0x194433789a70806 0x2f420e858d0dc6 0x12140c081310172 0x1d4c3af80690462) (w 0x62424b84930396 0x3b400b825f02e6 0x14bc01a819f0036 0x2ba02cc9fb00b2)) (q (w 0xedc22c83af06ae 0x15cc201833f077a 0x14bc09886e300b2 0xd412f801b01da) (w 0x159a057c19f002e 0x15d44f4843b09de 0x2bc3a9805b80b6 0x8c409880b90dc6))) (q (q (w 0x72c3b8875f00d2 0x5c12f84970926 0x164297803501da 0x16a057c19f0036) (w 0x1c3400186e30ee2 0x5c02c855705fa 0x14bc00d819f006a 0x118400689728007)) (q (w 0x9dc14680030ebe 0x5c05783bf123a 0x1642ab82fd006a 0x2bc02c83290036) (w 0x5f44d587528007 0xe02c80af0006 0x1c6a006c2471275 0x221438d4017859e))))) (q (q (q (q (w 0xd64a4871a8037 0x49202cc8f90e19 0x96c4e7405b81f6 0x4960828594815f) (w 0x1c6a0b9c0db0de5 0x164387417d8506 0x1e3c41d853280b3 0xc2c31083068313)) (q (w 0x28f403f8903137a 0x72e30f871a833f 0x94a0f8c43911a9 0x9b438d420b87d6) (w 0x91e2c282d4843f 0x1c6a0c6c18d0e35 0xa1438d4251850e 0x9b6162871a84a7))) (q (q (w 0x1c6a13ac2cd0e35 0xa2c38d42798512 0x33e067871a8507 0x1c6a06fc0df0e35) (w 0x9a438d41918322 0x9ae135871a84d3 0x1c6a0c9c1930e35 0x66c38d4197832e)) (q (w 0x67613b819c8337 0x1c6a142c2d90e35 0x32c38d42878f1a 0xa26345871a8197) (w 0x1c6a145c8c50e35 0x233438d42c58892 0xb3e4fe871a859b 0x1c6a16ac9c50e35)))) (q (q (q (w 0xcf438d41b98372 0xbf63ed871a85b3 0x1c6a183c2770d65 0x211438d430b8766) (w 0x81e103871a863b 0xa2194c4290e35 0x9dc3f2402984ee 0xd5e1af871a867b)) (q (w 0x1c6a1afc9e50e35 0x27b438d43a18fb2 0x38613b80e0874f 0x1c6a13bc53f0e35) (w 0x226438d435586aa 0xe061c0871a875f 0x1c6a1d9c6250e35 0x147438d40d581aa))) (q (q (w 0x105639e871a87ff 0xa02214c8c706d5 0x13242e9428182f6 0x1944fa443b8cfa) (w 0xa542788a328893 0x86c14a445984be 0x121606187de8437 0x5ec41382dd08b1)) (q (w 0x179c1d8845982fe 0x124e30186090f3a 0x200224bc52d0fed 0xd64329449b8426) (w 0x2ec3d7435987be 0x16bc23783c88177 0x15821efc7bb0f32 0x1d1a217c53d085e)))))) (q (q (q (q (q (w 0x1d2429287490b16 0x89611282ac88df 0xab636b82c10e5d 0x12b616083f30b49) (w 0xc0e1d683ab0605 0x1020e3c1c714d1 0x3b45078a1108f6 0x1063dd8799082e)) (q (w 0x29ca1d5c57911c9 0x1b6223dc1a10352 0xaa21cbc60f072e 0xaa63dd8799082e) (w 0x186c1e280ed05c1 0x8e3e38023074a 0x26fa1e2c4090e05 0x86423f44b1856e))) (q (q (w 0x16cc03e421991d2 0x11fe4b7874880fb 0x12ce32980030c5d 0xcec013809503f1) (w 0x2560768792804f 0x1e743dd855b104d 0x36c0cf44ef85be 0x3940748592833f)) (q (w 0x14be11088768a3b 0x176061805d0e0d 0x14ce03488810761 0x21f402f86851331) (w 0x171c32f811f0232 0x11bc06c805a80bf 0x7a60f480588a7b 0x189a0c9c19300b1)))) (q (q (q (w 0x20cc3d6453f80de 0x2a0453381608ab7 0x14f41df849b001a 0x2004048826d002e) (w 0xb4437e801b0b22 0x59c1f9871c8037 0x1dfc00b853d0dca 0x1e8a2b0c78105a2)) (q (w 0x158435e801b070e 0x1dfc372852d07e6 0x10fc15b82d1002e 0x6e3c0853d082e) (w 0x35229ec9f100b1 0x257c03c45619352 0x158403cc12b075e 0x1144013815a8ac3))) (q (q (w 0x1ac1ff82890dd6 0x1e4095835500e2 0x1584172858f0df2 0xd41368275002e) (w 0xb641d7853e804f 0x1ae013858f0256 0x1c60b889ff1001 0x4ac03881e105dd)) (q (w 0x9e01a802700d6 0xd413688f105dd 0x14943bc406b8d22 0x6c3aa406b80d6) (w 0x1c601381b88037 0x1ac2c580d500f1 0x6c2bc877880f3 0x1e40358035004e))))) (q (q (q (q (w 0x1bc02c401b80e2 0x6e06c801a804f 0x16201ac5750459 0x1d32035c25f13b2) (w 0x2224391406f824e 0x3ec1e78a4a80e3 0x149203cc3a90006 0x12ca06ac91d0e96)) (q (w 0x22243a740d99272 0xc47c87688257 0x5c607e817682b7 0x189c237850700d5) (w 0x3d407b80fb0e56 0x28b406980e301f2 0x1b8a035c15b0036 0x154c03586bb036a))) (q (q (w 0x11bc20b80d50036 0x23e424188f900f2 0x132a035c95113f6 0x144c1f140798b0a) (w 0x284a06ac4351266 0x121c24483130342 0x59440f40f581da 0x14dc1ed40f787e6)) (q (w 0x5de47c862682b7 0xc8a0dcc00311c1 0xdcc1ac41e1886e 0x9d600189d6845b) (w 0xa9209ec1f70279 0xcec05a41f781b6 0x2be1cc80ae816b 0x289a144c2690531)))) (q (q (q (w 0x24006417582ea 0xa96254859e801b 0x28c216cc4ab0f8d 0x87410c432380fe) (w 0x87600b849a8433 0x1621aac4a300b1 0x93402c42498492 0x6360c68058849b)) (q (w 0x16211fc23f00b1 0x95c02c425584aa 0xd66250805884af 0x1621b9c49f00b1) (w 0x126402c43af892a 0x96612c8058879f 0x162120c24100b1 0x1d402c407780ee))) (q (q (w 0x1ce039805880eb 0x162036c06d00b1 0x6dc02c41918322 0x6ee0dd8058836f) (w 0x1620e0c1c100b1 0x63c02c41bf837e 0x6560ca8058831f 0x1620dec1bd00b1)) (q (w 0x79c02c41e583ca 0x7360e881cc80b3 0x12920cec1d10339 0x74403d41e783a2) (w 0x6072800080f7 0x6720c4c4af0311 0x74623684710422 0x14a2108c1bf0915)))))))))) (q (q (q (q (q (q (w 0xf441143db86aa 0x21b42648a05146e 0xa7a01ec0690302 0x6dc44943e3837e) (w 0x4343fa829f05ce 0x5dc3a043ff851a 0x114612b82ee886b 0x30c08d801f04f9)) (q (w 0xac14e8434803f 0x11c626289668057 0x1b1a1f3c54107cd 0x7e2244c00300d6) (w 0x1f52126c24d0482 0x2c21a448b8b0a 0x11d2005c0150022 0x26ca008c4c30612))) (q (q (w 0x36c53140158486 0x36c066843488eb 0x12660138a4a892b 0x43e0de810f053d) (w 0xea444889a31181 0x127e06484348937 0x98e05e826304f9 0xef2058c0db0161)) (q (w 0x218a250c4090612 0x6561d78461032a 0x149a1d7c30f10f1 0x128e00188f903ce) (w 0xf461e887c902c1 0x932252c55b140d 0x9364da805904de 0x11e02180471121)))) (q (q (q (w 0x4d409b8a990869 0x1d52254c15d02c2 0x1dc09044ab80d6 0x6fc1e78058895f) (w 0x98615d82608967 0x2462262c06d1261 0xdc449344c9882e 0x20040db828886e3)) (q (w 0x158c27181cc8a0f 0x40414d85170756 0x38c2e143ab9446 0x14de168854e8a53) (w 0x236a01bc0370339 0x6662688199061a 0x6763b687150e5d 0x2a186c25505dd))) (q (q (w 0x95c2bb887f071e 0xad627182b5079e 0x4c004800f0869 0xe3c1fa800a8013) (w 0x3e22b8a4108a6 0x108419984250015 0xe9424286d28027 0x2a1fac7850a1e)) (q (w 0x11c2210c3330856 0x36c0ab418f831e 0x146c28c84350542 0x8cc04c80970a26) (w 0xbc427381c5046a 0x10d204bc00910de 0x12ba013c02700ea 0x24f41e540758172))))) (q (q (q (q (w 0x15942b385151386 0x55e049800a8133 0x10d2150c4390131 0x131415582f180e6) (w 0xb9c0af814b028e 0x954173414784aa 0xbbc11f836a8297 0xdae25586c282bf)) (q (w 0x15e421780d50015 0x6ec02c40d589c6 0x35202cc3cf0482 0x15e427183cf10fe) (w 0x42c02940d584ae 0x14e19381c100da 0x20120e0c22f0399 0x175c0c5422f84d6))) (q (q (w 0x7600e851d022a 0xe0c4d280490381 0x1b02024c0f902c2 0x97c2b441158036) (w 0x70600d86c48317 0xfd2120c2bb0a61 0x189a135c0690cca 0x2a193c06d00e6)) (q (w 0x4d421a438387f6 0x20c0368073029e 0xfd612c89d10812 0x2c21a80830989) (w 0x13c19543fb833e 0x36c4de404f8f92 0x98e131803c8657 0x2662bc89010131)))) (q (q (q (w 0x253a212c24b1205 0xa74013442f86e6 0x9361e781bf049a 0x29e4e88157014d) (w 0x2a0abc009128d 0x9644e880a70726 0xa761ea85ec84b3 0x14ba1eac1b7119d)) (q (w 0x10dc0b04453826e 0x11c608684578126 0xa92113c2270385 0x932255c5690caa) (w 0xd6c005424d8012 0x140c27e851309da 0x11cc1c688ec86b7 0x3fc21a44af8d7a))) (q (q (w 0x22ba262c3a90192 0x1b32070c33d01c2 0x194a19ec3a91192 0xd64291417382e6) (w 0x17cc05a865286b3 0x21b44de876089a3 0x3cc01c85bd086a 0x219408f80b9017a)) (q (w 0xefc40e859b0b72 0x255a079c0690e7e 0x97c1a64519886e 0x11b228ec7650e62) (w 0x251428989b7006e 0x277c28c897c806f 0x1f744c680e088db 0xda070c0030752)))))) (q (q (q (q (q (w 0xde2be849d0982 0xf224ec7b90f01 0x17ac2d686690f42 0x198c32c80c3017a) (w 0xe344a08923068e 0x2514260835a807b 0x124e0d4849286b7 0x174c22c86131471)) (q (w 0x6a412f826104fa 0x11660c5852d13c6 0xb2c2a8883d13ed 0x19440642cb85ae) (w 0x242c082ca80cb 0xb5e4dc8a528597 0xea41f487dd0abe 0x1d7c01f872a8a63))) (q (q (w 0xc29885190ed2 0xfa4070897d13be 0x14c647c86cb0012 0x8ac35d816900c9) (w 0xd8405087530d96 0x14c429e82bd0622 0x103c180855f008e 0x25f43ee898d01c2)) (q (w 0x23e41f483a913be 0xafc2e940478012 0xa02032c9bf04c2 0x1a433640a1857e) (w 0x14743b7428185b6 0x13ac44988ee85b7 0xaf416d84fb09fe 0x49c2c585210972)))) (q (q (q (w 0xb5c4be83010006 0x38420d898d02ee 0xea41f487dd0172 0x2423642bd8012) (w 0x11b60f385208623 0xaf418882db0aea 0xc0405c817705ae 0x1f744c680e10836)) (q (w 0xc1f483a912fa 0x145c3f5856281c3 0x1df20bbc29b053e 0x11c070895107b6) (w 0x38600483c2808f 0x26143b042bd8ef2 0x239c1b883d285af 0x14e4187824b0a32))) (q (q (w 0x130428f89450bba 0x1f9c3bc80090752 0x594034811f0b82 0x59406082d70182) (w 0x1d541f48a5f0dca 0x11c10480470d9a 0xb5e11f82e88413 0xd6a16dc169095d)) (q (w 0x95c4a283730a72 0xc3e004858508d2 0x248a188c0470ef1 0x174c41c84730712) (w 0xadc15c81e30bf2 0x182c13e827b030a 0x59439f877500be 0x22aa0c2c25f0182))))) (q (q (q (q (w 0xd9c2e085ef0fce 0x1af4239865313ea 0x15542fc8539098e 0x30439f87750aa2) (w 0x85e0048469042e 0x221c0b083991055 0x47c35e80550122 0x182c07185c70892)) (q (w 0x85c15b827b0b86 0x2423480c102ca 0xfb41f883e904be 0x97429442178b0a) (w 0x6dc15b8299053e 0x59410b872d05ae 0xaf437280c10eaa 0x11a42c286cd0412))) (q (q (w 0x2402383e90622 0x26440ca84348413 0x171c4ad42178752 0x278c36c80650c16) (w 0x14b410b876b097a 0x97c3ba873f0672 0x1e7c15f883a842f 0x80c3f442b98b06)) (q (w 0x16fc3f387a10f3a 0x2f41e6811d0b82 0x14b40ef86850572 0x85c3b082bd84be) (w 0x21341ff81250e5a 0x1dd420784430832 0x1b941f583ef0e7e 0x1f2c51c421787e6)))) (q (q (q (w 0x1ba415c42d78712 0x1b64032860b0b8e 0x278c16b83390c82 0x19612f852d097a) (w 0x65421888e70951 0x63e004818f09a2 0x51a0cac0091135 0xd920a3c009024a)) (q (w 0x20ac28c84c30732 0x1940b486bd028e 0x1cfc3ba818f0ed6 0x63e15e8640828f) (w 0x17c41e686850239 0x13bc101885d0002 0x17242d687a10f76 0x113433186590cae))) (q (w 0x77c032818f0712 0xaaa000c25f0a5a 0x242ef807f00e6 0x1f843ab814e80cb) (w 0xaae00480cd026a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95044101629423264749480172737958767960547946412638233),(1,2040039),(2,70126220964852522183737477),(3,8523427206779433664659),(4,163),(5,14631420108),(6,8892267494514810273925),(7,140753663434974),(8,1085495068914720932),(9,140753663434967),(10,66498594654008728811044999),(11,12684861492),(13,1253428),(14,49183464248426962298819205536252354581),(15,93097618525725993520513029),(16,14648192030184112226374),(17,2341909112827688447965376896526818049441653630340134453273),(19,84122438541352),(20,1139537709519003701),(21,7932924201697455186054),(22,8412652158497456267406),(23,8117414159882394960005),(24,1540284404982276118),(25,68627642574071256218709179482255990809),(26,140204444467362),(27,626472924403035518565576253481),(29,37728668508700704392643821735495566170989969915948),(30,1393940871415209497523284587530430737476100104),(31,38387195256937462955843609),(32,1022576859423557065249462099972),(35,9187487473231588991029),(36,77077876473537962840367145),(38,1121528812728401948),(39,126458737049799),(40,1148550411634647254),(41,1040449721154461736),(43,31133308234798268361678855),(44,1085494515534463016),(45,14429659284),(46,18135842833758628912242693),(47,71282427402458384661454701247846359060),(50,990878239416164392),(53,2039961),(54,79723788034088),(55,1121528813399605344),(56,136901412257846),(57,79723788017704),(58,689133216090882069),(59,84122371432488),(60,16980517083),(61,684622468900487209),(62,1783485376896278532),(64,8892267487368790024334),(67,74961518311344329976946836),(69,12282282007),(71,8781474434586323853447),(74,28412966809694823700963348),(75,633898146418155671786125394077),(76,140203907596503),(79,932341889620869256),(80,11363757328498583478292),(81,62870636581019528467644549),(83,72845824349043035194138760),(84,9187564042126802657476),(85,37780887443024900887027720),(86,1270064574820999191),(87,1085480220675416200),(88,999917325649158293),(89,999917328870719671),(90,1085494519159013581),(93,3468379716619109343251),(98,56826646987983072070371289755791048708),(99,19949194611138482535448580),(101,118208037281844),(103,10000425012),(104,707149264204210309),(106,1148550411634532392),(108,8449622215535994978406),(110,10537312308),(111,10000310324),(112,16980517021),(121,69955653860521505860892085782204121113),(122,6937351679212874817536799099248665),(123,37783433305404295186980889),(126,118209782161543),(127,1040449725516685447),(131,8412152194057900466201),(135,118209782013992),(138,100059182432280),(146,122060220375187),(147,16712081637),(149,136904633532512),(151,10330361346456203501573),(152,37780887443024900887068680),(153,37783433354930146722947097),(158,986391135013683357),(159,118210050556051),(160,986406527840714899),(163,12455247340086811371140496203347434545290035641520173590315033),(165,12617654312),(166,846779544820154508),(169,8117414164280441520273),(171,2072817),(173,1153061709319610556),(175,140748361277480),(181,421971238626495623837783361260723659489286),(182,70126220897272134661693519),(183,3689794720588882346055),(184,126458267099289),(185,74961518365402371126960261),(186,100616992293014),(187,77380661375804227284557974),(190,103366039478324),(193,1603336999258103813),(194,23386791817752369743509829610776976960110912053273),(195,13135468944695324999685),(196,63473212974262819592171896764212158508),(197,11363757329598632009769),(198,95118829191208),(199,1416267478904474729092137861358450830964162585),(200,90718635196456),(201,125905154768936),(202,17181843613),(203,125905692565556),(204,1130529414310109317),(205,125905155432500),(206,76170812957718852141391897),(207,968387180119597189),(211,30527406325830817098702855),(214,1052364497245899770231578312751),(216,874016801191287238682191536137),(217,12102523333613012975620),(218,38388006895683748143276049),(219,100617059360808),(220,141303955308646),(221,127005338427432),(222,100616522227752),(223,127005875298344),(224,125351036878872),(225,3910993502292410744876),(227,8892375605650314879111),(228,127005875388551),(229,123709487816756),(230,1035923583015108649),(231,1035927981531652233),(232,70126147164355527891656745),(233,1026936177587101844),(234,37783433282871452972195881),(236,136905372221597),(237,16980517089),(238,9445818456959444689053),(239,3726481021159518445573),(240,14430101639),(241,14905446626656480772125),(242,1044931881714614312),(243,1080992019110461481),(244,1044931881580167208),(246,767560909431238124700080373782),(248,9445881516149850865826),(249,9408924972660920082594),(251,119860593139845),(252,102266259734690),(256,38388006895661207014055961),(257,114859316620756203868667949),(259,127558717841460),(260,9335061425821265403957),(261,4612122917624860950560),(262,1153053461908848844),(263,9335052404329031057553),(264,8560329705973257527336),(265,7674764372902751207569),(266,119687567288493311217205314),(267,337595834557976240164935340792156514484249),(268,14094924830806597050415),(269,16624574865259053319356424),(270,7674764372901878702132),(271,12013690932),(272,13892796566),(273,20937876489859058136802284616439480328),(274,9445818459705941876898),(275,4095654600562530762796),(276,15385134050510213914643),(277,131951059804241),(278,136354408931537),(279,1017933926738911284),(280,30527332525343722908598292),(281,1040455773099253903),(283,8892375605649576943782),(287,11879702568),(288,1711436584052023349),(289,8117364618637226418316),(290,8892321532763677368468),(291,139104395952301),(292,11879686184),(293,125908712800453),(294,8892371093251708624936),(295,140749971931281),(296,97867541938228),(297,103366039601204),(298,11879456808),(299,16174686248),(300,8892312514568165326888),(304,1387177408666705940),(305,284382280405248760023126927619183969521412292888158212),(306,15385156547615750807578),(307,631422266376491896438263136413),(308,12282388532),(309,31243255239406099305667690236011009838287191089177),(310,12685107252),(313,1085494519158923462),(314,136904097587406),(315,125906027847732),(316,846774597487591476),(320,255046175978729513362766635028),(321,103365100077108),(322,139100905775156),(323,12282150964),(324,12282282036),(325,139100503048244),(329,1720444885033271343),(331,12282208308),(334,14500127188533453094978),(336,140754603000023),(338,4021840609816753848364),(340,15237582622516415488022),(341,990878239751823505),(342,9297978754047796494389),(344,124258908332187),(345,1585320401457348685),(346,9445881516150925041704),(354,15302025268),(355,140748361277585),(356,76473450484232698465853602),(357,9335174023513095200925),(358,12282028084),(359,140203907104820),(360,16980090932),(362,990878240020267060),(363,38387896242242555669504032),(364,33551455035463848864268334),(365,614084758338375944328645386257),(369,125358419640452),(376,657605269384118312),(378,14648255077280829849604),(379,1022576859608056048777880059908),(380,1148550411030118557),(381,4095636594410358423596),(382,896305396288897076),(383,11363757328498918924313),(385,14161658060),(387,619038332069011620116506787893),(389,584376917884796147473044504628),(390,17181057064),(391,1139543212245614632),(392,8855446079904817061941),(397,4685936919365754150934),(398,1062975421308510260),(399,1648386740299874350),(401,8154253600435433701509),(403,1080944184649654312),(404,132506251968564),(405,1031445275376590981),(406,1148550411231920273),(407,136354543149262),(409,17181712603),(411,4612122919274396909628),(412,15053020595190753755202),(414,1117013668296630296),(415,14698127508),(416,932334193106534532),(417,1135030266232430748),(418,17114734799),(419,29319919473851127208026134),(420,4706090994732311239536539808825369),(422,31133566403653505653219348),(423,58488567378209363114481932416573603872),(424,114860939934234693262360653),(425,10367642179909597126688),(426,136905372803112),(427,1139542662422175796),(428,140754200338472),(430,14094540948),(431,1049454174515920948),(433,29319919527919614054105110),(436,2251609936497299083896645445173292),(437,15033171992),(438,123709756727431),(440,9445818463005751959728),(441,132506789388328),(442,16980574433),(443,14698602646),(444,29319845686869884097708052),(445,436896997912526856),(448,138546787024920),(449,139103053660364),(450,1085494518219399313),(456,2150190453584585897409895756611588),(459,1012719580152844824450391343129),(462,2576128492271751751310281791447060),(464,12617670708),(465,3579078225696647258134),(467,8449626711987856973876),(469,633902378027414151421710352425),(471,125908510998661),(472,10920936392636995239961),(473,1085494519158644788),(481,139104395477149),(482,923341288241266833),(486,1787965337627672585),(487,132506789404712),(488,126458737123478),(490,9334903782243128590376),(491,31133566489226846711226409),(492,1540300897656692758),(493,16712081448),(494,129661795582611912733114394),(495,1022608598670229526448183894038),(496,122060220588186),(497,127005875159080),(499,8191345281055680061594),(506,8892253967773210910760),(507,123625283051928447866822660),(508,14899929235),(509,539806844492081364398372954152),(511,968374537011044392),(512,14430118095),(514,2535563662182935433296210846433284),(518,38388006895682650913603616),(520,30527406325830817501421593),(522,120960373202996),(525,14765236371),(526,71947000835518941093781409164471451652),(527,9445881515600564813974),(528,140752589676748),(530,8449599697538193670292),(532,1153022120793710742),(534,6530877071554545590414),(535,77380144817418472820965416),(537,17181958363),(538,9798992004),(541,3300658670108606308273438456317853041797963801),(548,1261037034668236817),(549,436896997912608790),(552,17181843496),(553,842264950076522640),(555,118211392749713),(556,230484564263721252378478011697402688264915190729089044),(559,8032705751221024315005588545470493),(562,1603350193599430733),(563,3984960646211910934569),(564,1139543211641258146),(565,128107198849172),(566,9445854494003337920553),(567,1753174),(568,118211393020049),(569,136349105725449),(570,1116993323439153301),(573,74962182511230063470780455),(574,1612420065151172695),(575,12618689956779578343446),(577,16712073312),(578,11363433067675876794373),(580,16710942744),(581,1139543212245614780),(583,3209972179399069605907),(585,6267579036338679193924197855600665),(586,10537312390),(587,38388006895661207953580057),(588,118207768748072),(589,126458267099286),(590,136353871503486),(591,84122639843460),(592,125907839983764),(593,16711974953),(594,31133455732201210788618281),(595,1117020816129425449),(596,8191129076933927813252),(597,51177813408813617934255669873480155177),(598,15385147560757058314260),(600,1387212592770359316),(601,8892371075659052679208),(602,1148555905367113890),(606,3800277004653611393031),(607,26296350433634148407255060),(610,1040449721691447428),(612,103367843513969610435272711),(613,140754468872411),(614,9445881522749135691999),(615,1040432131183337622),(616,9150670555079096615127),(617,5756068777312087449624),(618,1648378493358686254),(619,633901471333153050184327233708),(623,11437373169107428777991),(624,16980582625),(628,1148557009375387855),(631,15237582629110666403887),(632,11437553313092724973609),(633,2576175537922622588514282166984740),(634,1823994134176776196),(635,77380144862470413355827420),(636,140204713058466),(637,1148550411768438946),(643,851280945759027240),(644,127008023109785),(645,31133049903827740552118294),(648,1878068121400131634),(652,125909048418501),(655,1139543212245262498),(663,91819556913296),(665,31131869181592187378540564),(666,16913309820),(667,1153060609606910004),(669,11363649245956488470569),(670,16711983144),(677,9445872508951535780027),(678,140754468610253),(684,115465919361883271307444302),(686,16175079629),(693,15385435793333240111145),(694,140204713058509),(696,75567051024171495647273014),(701,140202833838288),(707,6715317434062517510165),(715,14499438108649850052614),(716,139104865722574),(720,1842008532686258180),(721,3514711),(723,38388006882169101574660118),(724,3800452665381587591190),(725,3514653),(726,3547445),(728,14315015698960621871108),(730,1769972931565568044),(731,14352044320389790793794),(733,1540287703248216083),(737,18135842874288826065534996),(739,3514649),(740,3547417),(743,3350811),(744,84930433299070833855250452),(745,262470492037476332793191841836),(746,3547421),(748,29319919527894322736472084),(750,6247616059698279057990599152410644),(751,990895282651799685),(755,3481897),(757,3547433),(759,14942340130748496445506),(760,1783483730447679532),(761,1085494519158989007),(762,1819512527466643500),(763,1842030525603495980),(764,140753663131793),(765,3910970979345934680080),(768,38388006895683750760792096),(770,37782510923150869070585881),(777,3137847),(780,3547447),(784,120407060545676),(785,2072824),(789,14093884498192760496175),(794,3449161),(795,3481929),(796,3514697),(798,127005875339414),(799,1477236209624916038),(800,14610298737421724516418),(801,84628386433217748785111057),(802,1787965337157812228),(809,136354073264332),(810,11363649245956354228265),(815,3514721),(818,1477234009930588168),(820,3416421),(821,3481957),(824,31133566489221897969254408),(825,4686036005155699957847),(829,487301963791058876397327453678848872620036),(834,14647012062339038109700),(838,38387896273767753061204000),(839,1720444885033402462),(841,1002816059063645395572853194758),(842,123708950888593),(844,29319919505397767626555414),(845,3456759802610970293228846808983953707041439748),(849,3137889),(850,140754603188446),(863,84122572824711),(876,15089733919008555704326),(883,6752310028342995435607),(885,125909182554260),(888,1153046855643529232),(890,14429905074),(891,3800484194429417340950),(893,3579091727149680435208),(895,8892371071810695118993),(896,1265563178176503830),(898,2951794321361308123144),(899,18135842811238431282331656),(904,120409140994196),(905,2951794321361308139528),(906,463918594066292761),(907,13208332683068834242601),(908,1153054010859307215),(911,1261023840260243473),(912,1117010918779699332),(924,12987079838376621506589),(928,136349240836228),(939,6973598929323574829197),(942,1148557009375502524),(953,1148557009375174818),(955,1477234008789426193),(961,17248010364),(962,1540287703718486098),(963,2951794321361308139537),(964,2892057),(965,76775054691294352946413710),(967,1720444885033271358),(968,3800421130838347161625),(969,28412966809682178847457300),(970,28412966809682178847457288),(971,108313439240333),(972,3383639),(974,3383607),(975,18740379584583234373206036),(976,3416445),(977,37783433305411993916276796),(978,37783433323428041827393568),(980,1026940575902449812),(981,12987070831176628543513),(984,1585320401457242144),(985,1540282755446104086),(986,16846127252),(987,262469585527588075255755751428),(988,17114521753),(989,3383679),(992,3948067158065498464297),(993,136354073247823),(994,1261038133911388167),(996,15436669071),(998,140754603163863),(999,38388006895661207953637405),(1001,1873515038850056200),(1003,1153060608666992819),(1006,14765711508),(1008,120958896808083),(1009,9445881522749135503548),(1011,3416373),(1014,3383655),(1015,38388006895683748143300637),(1016,115465033918152339079282710),(1017,703187724824897537175839735820),(1020,1391681012522254396),(1021,14020097521897922011165),(1024,103915527094324),(1025,9371954913422083276942),(1028,16980582632),(1029,3137879),(1031,3579082725450534092808),(1032,3579091732649788833800),(1033,9445881522747994783951),(1034,38387896201690914952200230),(1035,83572547723273),(1036,1711498158918287452),(1039,37783433305410893599178784),(1040,1387141674270367780),(1042,1540287703248429078),(1044,38387896215219308503482400),(1045,136354408882380),(1046,17181311037),(1047,37783433305411993916112928),(1050,28412966863738020437475350),(1051,28412966809694825110355993),(1052,122408425186410819356295234),(1053,2576128490155799620174094440783916),(1055,8191129076933927813265),(1057,12101528030948404568089),(1060,17114554525),(1062,119688342092277903713206338),(1065,29319845686869884097691656),(1067,12987070831177568067609),(1068,122059146576007),(1069,30527332525343723378384916),(1070,1720444882952609847),(1071,11437445226701668032534),(1072,1148544363783618662),(1073,1044961022799282309),(1074,1261030437799796758),(1077,8486204919017993150497),(1078,10920927384338228887577),(1079,12282208403),(1086,1585320400316006429),(1087,9445818464106941358256),(1089,15237506057473788264470),(1092,2040033),(1094,1040455223410835663),(1095,123709756727494),(1096,14430027926),(1097,103915527094429),(1099,1860043277261791270),(1102,131951663431732),(1107,1071953480082833553),(1108,127005875388591),(1111,126458266828934),(1112,131955757473863),(1114,1148550410560356509),(1116,1477234008655208465),(1119,123314344747334449559617602),(1127,139100905914530),(1131,14647106643980540108804),(1132,3800484175735572308009),(1138,1153061709118578863),(1139,136353871487108),(1141,140204713017532),(1143,140203907317936),(1144,132503634845858),(1145,1585336894333091919),(1146,37783433305411991298613273),(1148,2040049),(1151,2150098843603716459575852614696964),(1152,140203907670238),(1153,120960709066900),(1154,1477224662940590105),(1155,140204712960173),(1158,1477236207812550661),(1159,14508622630532926236950536),(1160,14508622630536774728974344),(1161,100067436838928),(1162,9298167939327006572692),(1163,1085481321462112396),(1164,12618036868861837647879),(1166,2072825),(1167,999917328869679127),(1169,29319919473846178935898120),(1173,1261061223655587857),(1174,1085481871150817420),(1175,16980582641),(1178,136903559970902),(1179,1080990362929848399),(1181,936845489248256133),(1184,1585320401456799761),(1185,12281241623),(1187,16980517026),(1189,1148550411634221218),(1190,126457663250569),(1192,2089209),(1193,31133418946813199999303688),(1200,309514329740872988338164072470),(1201,17114734768),(1203,1085497268072390820),(1204,140754200436965),(1205,140204444623077),(1211,17613609726801040847736056702350442500),(1212,33249260510085932839911446),(1215,103366576586897),(1217,226504764604424),(1219,1603340847884836900),(1220,4612122917624860639254),(1221,136354543165644),(1222,14765670533),(1224,1040453574143393927),(1225,1153061708514443439),(1227,9445818456959444811921),(1229,140754603065569),(1231,1139548160517439645),(1232,140203907317905),(1233,118211594543254),(1235,140752589668509),(1236,17181843601),(1239,999917328870727815),(1240,132506252443793),(1247,1387141674270367764),(1254,67),(1257,9445818463007429746864),(1262,17114800369),(1263,122060556394658),(1264,140204377366732),(1265,4686022490505305563183),(1267,1585335794821341216),(1268,131956228079773),(1269,14020088513049064284205),(1281,2080894),(1282,10920927384338698674184),(1284,140204511797486),(1285,38387195256937462955900969),(1286,30527590802285351592599560),(1288,103367843486942513972305945),(1291,14899396635),(1295,15237582618667923464254),(1296,2150190453584401461496005454520324),(1300,1860043276791988246),(1301,12987079838376689066064),(1306,1387212592636117012),(1307,1387177408666705956),(1308,14093884496543895789647),(1309,1540300898462031959),(1311,15089828501747556081668),(1312,140753663434957),(1313,262474118076930293647676858374),(1314,15237474527328594223145),(1315,11363757328497979400217),(1316,8296352310013454361379438493581316),(1318,1153061709118578919),(1319,7600900832114504810640),(1321,12282282119),(1322,1153061707239055513),(1325,15235211430),(1326,132506251968669),(1329,136351724003460),(1331,136349710737540),(1333,122060488810638),(1334,1116971878934913049),(1335,1116984526607818884),(1336,9150584972940603007126),(1338,38388006895679900456771609),(1342,1040449723704950919),(1343,136349710721158),(1345,1117024113858846924),(1346,8052809885368284702762095335383058),(1348,9445849982156702089420),(1349,117661570228367),(1350,1121528814003601508),(1351,1121524412534521910),(1352,140754468225169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733717,get4 s2733717 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733717 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc12c882b14d5 0xaac21a808d00da 0x5a435e806511ce 0x1dd40a387610002) (w 0x11cc37d40018e7e 0xb4c0a9406d8d7a 0x41ff872c828f 0x85c12b877f0eaa)) (q (w 0xfac1f783e904ae 0x1d543bf83f30dca 0x1cb44d780b28003 0x98405085d309e2) (w 0x17042df87e70f3a 0x1a401c86d9023e 0xce41d4832b086a 0x54e09287750e7e))) (q (q (w 0x16b4334801904c5 0x18ec31984350bd6 0x58448287130096 0x2cc086869d0626) (w 0x1a40c7872d01e6 0x6041d4873f0eea 0x106409281530ec2 0xfa420784410886)) (q (w 0xfcc37283eb07de 0x121416e89768097 0x278c40a818b08b2 0x97c29681a90926) (w 0x1344218899082a7 0x216405942178752 0xe64041801484c7 0xb6c35e40158012)))) (q (q (q (w 0x1cb4131882b002a 0xe410b876b02a6 0x239c1d4873f0eea 0x146448141538656) (w 0x54c21a80cd024a 0x247c40841538656 0x1a40c78389068e 0x177c37f8892831f)) (q (w 0x5a420886bd0342 0x1dd401f876b031e 0x54c3b083a90e7e 0x36e00480db048a) (w 0x58409c837d02e5 0x1cb408680b307c2 0x1cb2059c3a901b6 0x26443b5803f04c6))) (q (q (w 0xea405988e7086a 0x1b9402581530ec2 0xfa41f783eb07e6 0x10c421b81f6807f) (w 0x18c0b4803c8167 0x10d400a86bd007b 0x1dd401f882b0166 0x12c0a987610e7e)) (q (w 0xfcc37283110002 0x8243bf83ef07d6 0x11c1f487550d9a 0x20ac1b083068003) (w 0x4940a785170a36 0x21bc09a813f016e 0xfa400080cd020a 0x1dfc1d483f30dca))))) (q (q (q (q (w 0x602387550412 0xfe02a80af08e5 0x1dfc1f988b50dc9 0x1e0418887550412) (w 0x600480470002 0x2972009c58f0025 0xfa44ef40478012 0x600084270012)) (q (w 0x127a025c00913bd 0xea41db898d0932 0x1c82057c00107d2 0xc240f08519009e) (w 0x1cb412f834d0ec2 0xc0421a876b01fa 0xed405c80c9098a 0xfa41d483b7131a))) (q (q (w 0x403580af0002 0x1fc039809e8003 0x954049816111ce 0x92411f8174809f) (w 0x10d2039c3ff021a 0x19404fc8e70556 0x1ce039872c815f 0x233c109842f0ec1)) (q (w 0x1af439c85f9030a 0xe1c1c5838d0cc6 0x1e7c1bc85c905be 0x16140b282570232) (w 0x2ce00486e50182 0x1a4c0f18a170285 0x19742e485d5035a 0x30439f87750cc6)))) (q (q (q (w 0x17e205bc25f097a 0x113c1c686bd041e 0x1aac30b8585016e 0x1cfc0b2877500be) (w 0x155205bc0090182 0x20ac2cc84c7146a 0x2da066c585086e 0x1b9405980e301ca)) (q (w 0x402f860b019a 0x97c0b2873f0eea 0x166202fc6e50182 0xc3c1b984c113a6) (w 0x1f8a059c58504ae 0x17c3c0877309d2 0x285a02fc0090b0a 0x38c2d581430872))) (q (q (w 0xbfc2e187810c16 0x17c3bf82c1092e 0x1b9406081650002 0xf54174405f84be) (w 0x2408680b7853e 0x2de00480b6819b 0x36e12b85850199 0xe342db85b10289)) (q (w 0x104c20c85d50716 0x14b43f786a1103e 0x262072c2c10ff6 0x407287810872) (w 0x640fd873f0eea 0x9bc0db843503f2 0x43c37a829f04e2 0x1dfc0b28009021a)))))) (q (q (q (q (q (w 0x1dac02f872d01b6 0x1b3437280c10eaa 0x2441cf405f8ef2 0x8dc43f8501046a) (w 0x2661e781bb09ce 0xf4c0d080e30435 0x11cc4158321046e 0x11a42fc84070b32)) (q (w 0xf3c1d48099119e 0x1614066872d04be 0x1b94060800904ae 0x2663bc805f0d9a) (w 0xac13f825d14f9 0x6fc25981e502f2 0x1a842d689bf0e5a 0x2643bf82c10ff6))) (q (q (w 0x17c06a83cf0f02 0x1d5436686e50182 0x1de2015c77904ae 0x17e004802b0786) (w 0x2a04cc7f9137d 0x214a066c40907fa 0x35635e8473071a 0x29ac1fe808d015d)) (q (w 0x13e415804f0016 0x36e2048015015d 0x406a804f809e 0x2c1fe80ae81ab) (w 0x5a402786bc815f 0x1de401580d5009f 0x2ba06ac6cd0eaa 0x1af41c2805301b6)))) (q (q (q (w 0xaec15f85f080a7 0x207c1c5884c815f 0x12f432280af105e 0x36e296825f13c6) (w 0x24ac072c685015d 0x198c32b85c909de 0x14b41c6881f089e 0x36c3b58053020b)) (q (w 0x1e0439f87750002 0x2f40278009116a 0x1d5436680d50186 0xac02f877f0ef2) (w 0x90a015c02b00e6 0x10b404e809313d2 0x251c3bf404f8012 0x1a408f85c1095a))) (q (q (w 0x1d540b287790056 0x1b9400486cd0182 0x15144f3843a80a7 0x179c33180a104c2) (w 0x17142e487e70f42 0x47c20984190b82 0x17e29680690bb2 0x98c41584090029)) (q (w 0x11c4086819f086a 0x1cb4039c3a910de 0x14b40008099013b 0x28600488b50f02) (w 0xadc06ac25b05cd 0x17c0b486bd0142 0x1cfc3ba88b50f02 0x1de402980e10efe))))) (q (q (q (q (w 0x436687550056 0xff404f40a18012 0xe142688217033e 0x21b427785e0813f) (w 0x2f406188ff0be2 0xaec11e8a0c824b 0x19142fe812503d6 0x27c3b081a70b2e)) (q (w 0x36c0ea86bd0ed6 0x1dd4000825f020a 0x1a405e80c30e7e 0x1e041e1877f0a5a) (w 0xf4a092c009116a 0x20ac005816106fa 0x3cc388813f8812 0x113c40f865b056e))) (q (q (w 0x43443783a90002 0x1cc35e40f38e5a 0x49439680f3071a 0xf0c3bf852d0172) (w 0x1ce00488b50f02 0x179c12085fb03ad 0x278c30886150f42 0x97c0ea81a910be)) (q (w 0x1a8412040f38a5a 0x604208841d11fe 0x3cc3b5809f0ec2 0x1dd4000825f03aa) (w 0x1dfc29680690e7e 0x1af445a87810786 0x44c35e809d0012 0x2f4061807302d2)))) (q (q (q (w 0x1b3402980a10eaa 0x7e2015c7790056 0x2425a40538012 0x276004880080e7) (w 0x233a04fc0091125 0x241a040a18012 0x50e00488f0824b 0x252a0a2c009059d)) (q (w 0x244bf41538012 0x5d600482c682e7 0xbe20c2c00905f9 0x24548418f8012) (w 0x69e0048266833f 0xb220d6c009107d 0x2427c41bb8012 0x7ae00481f283c7))) (q (q (w 0x1a0f9c00909f5 0x2428f40078012 0x76600481d883f3 0x1d5a104c0090489) (w 0x240f8420f8012 0x84e004832883e3 0x10a210bc0090439 0x2401a421b8012)) (q (w 0x876004824e806b 0x89211bc0090951 0x2445a42258012 0x57e004815e8487) (w 0x141a058c0090161 0x4c3bc40098012 0x163c177402b8056 0x1e0038434848b))))))) (q (q (q (q (q (q (w 0x9263d4898d0989 0x4a402d80c9004d 0x4a601580c981f6 0xeba127c7b90055) (w 0x93c3c040d781ae 0x1c841a1894c849f 0x35c1ae83b70246 0x23644df87610172)) (q (w 0x1a842d680fb0192 0x188c3bf82c10ff6 0x1d54372802b0752 0x326127876b0e5a) (w 0x14241d485990491 0x1de401584cb09a2 0x1a091c7790b0a 0xea407f84d101ae))) (q (q (w 0x6043e7849c800f 0x1b9401580070ec2 0x1dfc12f87550ef2 0x1cb406481290246) (w 0x35e0b8802a8193 0xa6a07fc599048d 0x2e402d412384ba 0x1a842d6812304fe)) (q (w 0x4043aa87810ff6 0xeaa02dc2c10056 0x3fc3bf805b0af2 0x1c4d187610302) (w 0x93437283a901fa 0x40406b863d0ef2 0x1de400980c90056 0x4e1218780800f)))) (q (q (q (w 0x16e35f80d10e81 0xddc1d4813f0679 0xac07d80070222 0x69410c81d6800f) (w 0x3262ba83588057 0x28a068c0030ed1 0x10043e482e3064e 0xf2c058827507f2)) (q (w 0x9541d4853d0006 0x27a420d83fa8147 0x95405184370862 0x35e086849a8163) (w 0xadc082814b0d75 0x1cec12f809903be 0x22ba04cc52d0ee2 0x3ee395810f021a))) (q (q (w 0x14f43af80030132 0x26648e877b0efa 0x5a437180b10d75 0x3ea04cc09902ca) (w 0x1cec06180bd01b6 0x10dc05140b18ee2 0x74c05881690d76 0x3043be877b0dc6)) (q (w 0x3441d480990172 0x429e891d0006 0x1a04cc6cb000e 0x49204cc09912a2) (w 0x2c61fc80a383c2 0x392068c1e71011 0x26fc4f180f3090a 0x14b4034825f0926))))) (q (q (q (q (w 0x36c06b872a81b7 0xc3b4805f02d2 0x27a202fc7710e76 0x1f7437185190162) (w 0x2e406083af0772 0xa8202fc3a900be 0x17c3be80030aea 0x1b2c48e84a30ef6)) (q (w 0x120c00380010132 0x6003806b000e 0x7a202fc0030255 0x1a04cc1e5039e) (w 0x21b2000c00111f2 0x7fc2e28a210bce 0x244408f885b060a 0x1a40c082810e0e))) (q (q (w 0x12942828814800f 0x11cc0b181168163 0x4dc02940d78d7a 0x168c00f80c481b7) (w 0x184430b87e70b8e 0x1af40b4806c818b 0x1cc0cc81d080db 0x16fc2878a2880e7)) (q (w 0x43c9874881cb 0xd142b6865281e7 0x59407984170f02 0x1d5437280790182) (w 0x43a4837501c2 0x1a6a03cc7790d9a 0x80c00f84790452 0x14b412f829510ba)))) (q (q (q (w 0x187200fc68f0f42 0x1a41708259053a 0x3ce08d826100aa 0x1d04110808f01b5) (w 0x24c040893b14c6 0x83c31040db8726 0x194173865314c6 0xef4180884307ea)) (q (w 0x3cc05c80db019a 0x96c00f872d10de 0x1e3c51c86bd09b2 0xd444a0862b0d1e) (w 0x1e8431b86570d56 0x1b9430c85c90b5a 0x192432687990b46 0x105c23f88f50ca2))) (q (q (w 0x1b343bc87750e7e 0xc5c03c877f0a5a 0x7e00087490ed6 0x17043f3882d137d) (w 0xe3c54440f38236 0x39409840fb8676 0x43a4847301ae 0x96c12240d78182)) (q (w 0x396366877901ae 0x1d5407280470dc9 0x1e43bf8779003e 0x43a4876b062e) (w 0x262c4cb401f8f02 0xcb2023c473007e 0x12fc0b28755065e 0x1d2406082c101ae)))))) (q (q (q (q (q (w 0x35e36680010ef2 0x1d543ca83f514d9 0x3cc4cd840f0172 0x27c01f84eb1326) (w 0x1b9442488ef0ca6 0x1b3438a825701ae 0x15e40008749062e 0x1a5a06bc779068a)) (q (w 0x136429585491106 0xd8c20785670aca 0x5941f982c10af2 0x1de40008749062e) (w 0xe542bd40e58d9a 0x29b207ec345065e 0x103c3a08795002a 0x3340c7803f03ee))) (q (q (w 0x1d5407286e510de 0x1cb4219865301fa 0x7c2bc834501ae 0x1dac18b80790efe) (w 0x1b3400087790e92 0x24ac3c48940803f 0x20d41d280c4807f 0x1f141018a43052a)) (q (w 0x16fc301865706a2 0xe741e783df0d2e 0x105c296825f08ee 0x1e653a82dd05be) (w 0x1a3c0d083cf02d9 0x1aac41b84df0ab2 0x168c01c83190c32 0xbd432286890ca2)))) (q (q (q (w 0x180c10185f10bee 0x30c05e82f70d2e 0x29d416f82dd00f2 0x97c23b852d082e) (w 0x1e62bc81948073 0x181437280390f02 0x1de43ba873f0e5a 0x1d24014877f0d9a)) (q (w 0x296c10840398002 0x8a062c1bf079e 0x9841a887f10c56 0x1e643dd82a90cc6) (w 0x16fc2e487e70f42 0x314034811b0b82 0x14b423b8313062a 0x1a42594023882e))) (q (q (w 0x19442e4811b00aa 0x1af412d80230792 0x1de43ba873f007e 0x105c014877f0d9a) (w 0x8e00087490f02 0x6fc2598a5305e1 0x202c1ec40c584b6 0x1b6434083390ab2)) (q (w 0x35e18a83190b2e 0xe244f5824105f5 0xef41808331088a 0x1a3c26c80db019a) (w 0xf242d186ab0c56 0x314034886501ae 0x16fc318865706a2 0x30c12d82f70d2e))))) (q (q (q (q (w 0xfc01186bd0172 0x105c47a86e510de 0x1dd439f87810a5a 0x1dfc23b86cd0ef2) (w 0xe400087490052 0x1c0408d4023803e 0x1a43d480b90462 0x1d841e7840f0a2a)) (q (w 0x7ac48084330ac6 0x15e4028834509c6 0x1de43a480390046 0x8e00f86cd0002) (w 0x11cc25b839b0a05 0x97c3bc81310266 0x11c07940398d9a 0x163c01c86e50806))) (q (q (w 0x95c29686cd0e5a 0xa43bf83cf0ef2 0xe600087790e92 0x4c4023c1950dc9) (w 0x1cb412f877900d2 0x30402340c58d9a 0x11e3bc858f0d9a 0x11c15a80390f01)) (q (w 0x1d24014877f018a 0xe63bc858f0002 0x259c243832f09ed 0xc4c248846104e6) (w 0x6041e3840f0ec2 0x291c28787b302f2 0x1dfc3bc86cd05fe 0x1f9c00087490052)))) (q (q (q (w 0x11e2df87990b82 0x82407d8475149d 0x25c201825b0286 0x46a04bc58f0002) (w 0x25c37280c1008e 0x163c01c845100d2 0x1de400f80230eaa 0x161405b401f8d9a)) (q (w 0x27c173402384ae 0x10344b187808073 0x1b9416083f302ca 0x6dc011877f0072) (w 0x38c3bc8257053e 0x1b3400f80ed0e5a 0x1772011c0010e92 0x17e418081bb0b32))) (q (q (w 0x18dc26086bd1086 0x1d841c3838d0fce 0x1c38285c10b8a 0x1b940608165023e) (w 0x1dd439f858501c2 0x43a483170ef2 0x1dac01186cd00d2 0x18dc10a826a808f)) (q (w 0x171432287e70f32 0x5fc1c585c10b7e 0x5943838705023e 0x2de03483170582) (w 0xb4c048878b0359 0x96c2fc80db013e 0x105c339806d09b2 0x1d2418b843f0f02)))))))) (q (q (q (q (q (q (q (w 0xe340b48704818b 0x1d0400a86bd01af 0x10cc06681f70ca6 0x1b9443780c5068a) (w 0x1de43ba873f016e 0x1a40008749062e 0x129c0d340b78d9a 0x194c10484a105da)) (q (w 0x3141a28433019a 0x2e406086e510de 0x43bc86cd016e 0xd4413540b78ed6) (w 0x1e843cc86370cc6 0x16fc2e285c90fce 0x543a040c58b82 0x5606681f70ca6))) (q (q (w 0x564048813d00a5 0x33400a8139028e 0x96c43780db002b 0x23d403684d90dca) (w 0x1e0429684170ce6 0x11c3bf80b70af2 0x1de43b583170046 0x1cb407380eb01c6)) (q (w 0x1d24366801f01da 0x1443b040238002 0x1c1c20681810f02 0x30416083f302ca) (w 0x1d24014877f0ef2 0x11e36680690002 0x133c11a851b0465 0xbb404f84e7038a)))) (q (q (q (w 0x4dc1108a4e80db 0x248a05bc25b0286 0x36a072c38d02d2 0x2dc437801509ca) (w 0xcfc3e18558802b 0x165c3dd84a10d02 0x3943b086570172 0x14b420b803d1282)) (q (w 0x1d243ba873f0f02 0x15e436680690002 0x2dc03680150d7a 0x1dfc1f180470dca) (w 0x1de401184770052 0x3b439680eb01c6 0x43a486cd003e 0x5ec3f6867a802b))) (q (q (w 0x1c1c2df850d02fe 0x1a40b184490156 0x26c2011c2c10182 0x8c35e8695065e) (w 0x1b343ba873f0dca 0xc5c1ba877f0ef2 0x8e00087490ed6 0xa62c781dd14e1)) (q (w 0x3ec014855d1315 0x1de42c780230806 0x58c2e884488047 0x115435e812d07d2) (w 0xe3c21586950442 0xa636680c10ef2 0x12440b080111315 0x72426787610136))))) (q (q (q (q (w 0x1c1c12e81790302 0x1de435e81630156 0x26c416086cd0182 0x1b941608029065e) (w 0x11440348023012e 0x1d541ba858f0efe 0x1cb40718779002a 0x1d24366801f01da)) (q (w 0x168c48c40158002 0x17d434d84f50c2e 0x10434b86030406 0x14b412f80c3017a) (w 0x29d416e82df082e 0x2a1403e87f2803f 0x171c2d58063130e 0x182c383805d0cd6))) (q (q (w 0x30452382c10c12 0x8e0c08165091e 0x1eec154862b05b1 0x2a0a014c5bf06a6) (w 0x132c27e85030a9a 0x1e64412827a8083 0x46c2e085bf0fce 0x8fc05082ea808f)) (q (w 0x2a2a031c56f05de 0x142a036c80306fa 0x1dfa03ec25f0352 0x19453340978c46) (w 0xdbc15982d88137 0x11fc1e483d90526 0x1e643dd82a90cbe 0xfcc3fd86970d3e)))) (q (q (q (w 0x1d243c084170e7e 0x12ec01040ab8002 0x1e3c51c883b0c82 0x1e8431b86ab0a8e) (w 0x11fc324864d0b46 0x105c3ba873f062e 0x8629680010e92 0x1640f4809f005d)) (q (w 0xe34010876b079e 0xfac1f7809b0d7a 0x1cb4533878107d2 0x1b94069812101f2) (w 0x5412b89630156 0x1e6423f82f68043 0x6401085490d2e 0x105c39f812114ce))) (q (q (w 0x1e0429680010e92 0x258c05586e501a6 0x1e5a010c01504ae 0x1f841dd814f05a6) (w 0x1e8a017c135075a 0x1af41c6802f07d2 0x34c010802700ee 0x14b40008749082e)) (q (w 0x258c05586e50f02 0x25c3bc801504ae 0x16603e872c8043 0x1d243b58049062e) (w 0x1e02024c0150002 0x1f620784171202 0x195c2a383510955 0x75204dc6970c06)))))) (q (q (q (q (q (w 0xdbc16c82fb07de 0x1e6415480310792 0x169c16f82dd0136 0x162018c25f0a5a) (w 0x1dac2bc831714aa 0x103c20b807d0f02 0x16600a80010e92 0x1cb403ec5a90061)) (q (w 0x1b94069812101f2 0x5439f87810156 0x258205bc0010e92 0x1b9435e83f302ce) (w 0x15e44b1819504b6 0x43a48059016e 0x26a43bb86bc816f 0xc5c23f864d0c6e))) (q (q (w 0x260a06dc0010e92 0x1dac072c317112e 0xe340a18039038a 0x68429786bd026e) (w 0x3e4437829f00b6 0x1b94069807d0e5a 0x5439f87810156 0x1d2402c80b700aa)) (q (w 0x54c3b5407d8002 0x1f42bc896301b6 0x25c010877900b2 0x166031877e8043) (w 0xba031ca7f0241 0x34c090802700ee 0x541f483f30dca 0x9ec03a86bc804f)))) (q (q (q (w 0x16b432f8447071a 0x14b42a486a10d3e 0x95c4b18781082e 0x43a4825f0ef2) (w 0x38c00a8097004e 0x1dc03140278042 0x1b9420b81b50d7a 0x95c4b180390f02)) (q (w 0xa7c0de81b70ef2 0x8407180270e5a 0x25c0008749002a 0x241c266841e804f) (w 0x6a4058402f8ade 0x1a9a031c25f062e 0x173c3c780ad04ca 0x1d619c883b0ba6))) (q (q (w 0x19c18b8a451305 0x1a9c2ac4077871a 0x5bc2f785110d0e 0xa9203ec3150782) (w 0x13bc0c5854710ba 0x18c42d687a10f76 0x1f419a863b0c66 0x1d2055c52d04be)) (q (w 0x8ec11c86370cca 0x2ac29d8a0d0c12 0xe3419b81b500ce 0x13ca03ac41700ee) (w 0x20540bf82df05b2 0x1394320847b11ae 0x97c3ba873f06ce 0x14b40008749082e))))) (q (q (q (q (w 0x1eec2ac40ab8ed6 0x17bc29d86870c06 0x1f612f831500fa 0x92c046813902b1) (w 0x2ac00281d1086a 0x1f421f80e300da 0x1cfc3ba84170a5a 0x1cb400087490f02)) (q (w 0x163b5849108c2 0x21742a384bb0075 0x1eec27786370d42 0x14ec30186090b5a) (w 0x1cfc03e80050ec2 0x1d2420b872d0eea 0x163c0852d0002 0x18c4f182dd0135))) (q (q (w 0x14b420b825f148a 0x208442e816a8077 0x1a5c30c85ad0f76 0x12031c5490d42) (w 0x1cfc03a86bd0556 0xfac01d828d0eea 0xfcc37283e907de 0x38c3c081570efe)) (q (w 0x14b403180010e92 0x1dd439f8781082e 0x55c3bf80f101de 0x1da002c0010e92) (w 0xabc3b5815d081e 0x96c0a181530d7a 0x142bc896305d6 0x16000874901c6)))) (q (q (q (w 0x39201dc1570efd 0x1af43b58063871a 0xe402d81a1038a 0x1544378209053e) (w 0xfcc37280d30242 0xec3c0841707d2 0x9c3bc80050e5a 0x1d2400a802101c6)) (q (w 0xa9c2da40398002 0xe941ee868103f6 0x1dac16c84d50c7a 0xe2c14f81a1112e) (w 0x1a3c1498a2b11e6 0x1a7c3dd865f0f1e 0x14b401c85490d2e 0x1cfc3c084170076))) (q (q (w 0x43a480e30eea 0x9c3bc80050e5a 0x19c03140398042 0x293435e840f0ed6) (w 0x26a428b81a10aca 0xe42bc829b053e 0x1d243bc80050e5a 0x9c01080e30002)) (q (w 0x2145338236800b 0xd9c21e80870ca6 0x1e043ba873f1076 0x94198402182aa) (w 0x5fc13e83150712 0x16b431a85d300c2 0x1ab435481a3080a 0x169c3c7881501de))))))) (q (q (q (q (q (q (w 0xfa41f583ef0042 0x97c20b87750e7e 0x1c4415f82bb0a5a 0x5416086e501a6) (w 0x1d243c0843f056e 0x1a8c2ac40218002 0x105c1c680771456 0x18ac30984f0804f)) (q (w 0xadc12b82e68073 0xb9a02ac779000a 0x1af202dc0d30412 0x3341b3802701aa) (w 0x1b942fb868900b6 0xaec15f80210072 0x55c3bf852d0582 0xadc00a87750ef2))) (q (q (w 0x43a48781000a 0x114c0a1402180aa 0x3e414f82e704b6 0x1de401d82c10dca) (w 0xadc00a80210e5a 0x38c0244015800a 0x27841068813005e 0x1f8c475815b00b2)) (q (w 0x1415b85570f06 0x1f8c1a280150efe 0x1415b877f0f06 0x1de2010c0150aae) (w 0x8416086e500f2 0x822002c005002a 0x564778345019a 0x3a010c38d12a5)))) (q (q (q (w 0x1d542c7855d1316 0x1c9a002c779000a 0x3e001848901da 0x9e37187ef0ef9) (w 0x1dea017c91d0009 0x43a38417004e 0x1b2a013c02f0efa 0x1d4c371802702ca)) (q (w 0x9c0358004804f 0xe60008746804f 0xee36386050ed9 0x1814024c06b0d95) (w 0x1401780390ef6 0x38c0bb40558e56 0x282426c837f12f2 0x16637385170aca))) (q (q (w 0xfcc40781b10f55 0xc34115405b82ca 0x3243af845d00b6 0x15d400187690e76) (w 0x1a425687d280b7 0x16a030c1650182 0xc3b488b1051a 0x1400080610d96)) (q (w 0x154013877b0d96 0x14035802f0072 0x162013c7530dc6 0x15d418b800308ba) (w 0x15603586d08073 0x1b2202cc17f00b9 0x1ac362405b80d6 0x1634292800480bb))))) (q (q (q (q (w 0x9e0138063800a 0x11b2033c58102bd 0x19c38a872b0596 0x1243bd840b0b02) (w 0x24d401380030ed2 0x57a033c001000a 0x6f4529406d8aea 0xc8a03ac86f086a)) (q (w 0x1e612a8065064e 0x1d2032c06500e9 0x1e1a03cc86f00f2 0x1df203ec0e302d2) (w 0x22fa036c41700da 0x12f422586990db2 0x21612f80ed012a 0xfa434c80650455))) (q (q (w 0x28fc00c807480cb 0x14b416b833900ca 0x1dc410580850e56 0x1d7a00cc3ef0e76) (w 0xc3b480c90072 0xaec15f82268073 0x6441788290d1a 0x1cac01c877d0a5a)) (q (w 0x1dc439d820b010a 0x6603680030ed2 0x19440a585ad0961 0x1cac3be801f1422) (w 0x1aec0af80790aea 0xc3b4801902d2 0x9c45887710e76 0x14001876900ce)))) (q (q (q (w 0x663a980010e8e 0x13c14c81090399 0x5cc17381f504de 0xe2c407401f8006) (w 0xd43be403987de 0x22fa01ac40f082e 0x1a44a9820b072e 0xe1c3188904809f)) (q (w 0x10d40d0893b112e 0xb94048808f114e 0x1aec00f8175013e 0x136449b804f02d2) (w 0x1cec2968673018a 0x1cac01a886f0ee2 0x7e00187690f22 0x86c35d822b00f9))) (q (q (w 0x7c3be857502ea 0xc3b487910e56 0x1da403380271162 0x43a380050006) (w 0x1402480190ea6 0xf6c00cc0051112 0x106416b401f800a 0x24d4030804c804f)) (q (w 0xd600280190002 0x401a88890e89 0x16fa01ac01f000a 0xe7443280c305ee) (w 0xc3b38727001e 0x105c4e6801f000a 0x91c01b404d806a 0x176400383e90e4a)))))) (q (q (q (q (q (w 0x1ca400289cd0032 0xde01a801f0e2a 0x1c5401b80e10b0d 0x14001819d009a) (w 0xd420b801f0032 0x1ca4062804e806f 0x13438a8317004e 0x273400f80370a5a)) (q (w 0x21aa01bc035082e 0x38436b404d81c2 0x594088804d0e2a 0xc412d882c809b) (w 0x1c9c00786b90b16 0x6740b48417139a 0xd400c8037009a 0xc600f80050006))) (q (q (w 0xe1c222881909fd 0x19343d08637120a 0x11142a4404f8c92 0x16b431b86a1120a) (w 0x1212030c27b0c12 0x70c3228a1f0c06 0x18415d82bf015e 0x16ec1e4850f0226)) (q (w 0x162c02784c90f0a 0x1ca448984d909ba 0xc438a83170ce6 0x5a4026819d0a5a) (w 0x640028003006e 0xd420b89cd003e 0xc0ed874e8063 0x1c8a01bc019000a)))) (q (q (q (w 0x1401b871509c2 0x269a01bc01f006a 0x4c43708a410842 0x1c9c007858904be) (w 0x67403480190e9e 0xd40188037806e 0x13600f80050006 0xccc21087190015)) (q (w 0x1c54027c7231482 0x642c58035003e 0xc6018804d000a 0xc2b688610d49) (w 0x1d64008800a809b 0xd142198179151a 0xcc0f68a370a76 0x16fc3f3879d0316))) (q (q (w 0x1d9c00f80190b82 0x6e401a800f0ede 0xc393825f0062 0xe64052400f800a) (w 0x27c00580910106 0x96c47783450866 0x1b8400786430d72 0x6e4026819d0076)) (q (w 0x14001876f0e4e 0xc400f81110032 0x15b40ce400f806a 0x144c03940118006) (w 0x103c2b8824b1326 0x88c3ca8a8f0e4a 0x4418b8069139a 0xd142c584330016))))) (q (q (q (q (w 0x7c01887150e62 0xce0028019006a 0x63c32282ad00b1 0x1ca44e6840f042a) (w 0x27c3da88e48077 0x2e436b80cd002a 0x273439280070046 0x10cc00580110e52)) (q (w 0x1c5439883450b16 0x6401a801f0062 0x168c1354015800a 0x19e433b85ad0c72) (w 0x116c23e8a088047 0x92c054404d8a26 0x76436b40618016 0x134030801480cb))) (q (q (w 0x39c075803b0046 0xd2c39489cd0066 0x10cc00580110a86 0x1c5439883450b16) (w 0x6401a801f0062 0x24b404f4011800a 0x1b5c4d080830732 0x440b481650d6a)) (q (w 0x162c1a284330016 0x1400787150e62 0xc400f80350032 0xc01a8037001f) (w 0x13a008c01f000a 0x3c00887150b16 0x7c01a8019000a 0x1b840ba86b8801f)))) (q (q (q (w 0xbc3b68201007a 0x1d3c3ac84170302 0x64444858b024e 0xc3b38737003e) (w 0x1b7a008c035000a 0x1d8c0ca852d11ea 0x105c0458794802b 0x1a433881a1062e)) (q (w 0x7644d486b08047 0x54011816902ca 0x64002858b024e 0xd400f8417001e) (w 0x11a00ac011005e 0xadc36e80c10116 0x19c40d082eb03b2 0x162c44481270e9a))) (q (q (w 0xd4008800f0032 0x1400a801f00d2 0x56093875a8023 0x6e429181f305dd) (w 0x1400c80030ede 0xe9452440238022 0x6cc314862d0b6e 0xe243cc86370b76)) (q (w 0x1c142df85c50716 0x5940038059023e 0x1e18b80690182 0x11a017c1270de1) (w 0x35c01786711286 0x1418b80690032 0xbe0078035003e 0xc63b281e30ec5))))))))) (q (q (q (q (q (q (q (w 0x195418f88830c05 0x38c12e868106f6 0x6ac14f82990b2e 0xc433881a1034a) (w 0x3c0038127005e 0x8c18b80690022 0x642c58035003e 0x162c1754011800a)) (q (w 0x1400c8011056e 0x49c0ca86de8023 0x50c177402f8b16 0xc62c5829904de) (w 0x1c01786710342 0x1400c800f00d2 0x1e01a801f0046 0xce00c802f0009))) (q (q (w 0x1f9c33481870721 0x281448785e301ce 0x60433881a50bf6 0xc5c03480d70066) (w 0xce01a801f0046 0x2f401783910ce1 0xaec15f80330186 0x1a400880070582)) (q (w 0x7c01180050032 0x1f0400a4007806a 0x140118317000e 0x1e00f80350032) (w 0x18cc112856b0e65 0x1cdc421858b024e 0xd400c800305e6 0x46002800f003e)))) (q (q (q (w 0x6200ac88900dd 0x684002800f0062 0xd400f80690ce2 0x44003805f002a) (w 0x17ea003c0050032 0x282c10282dd05be 0x236403b846707ae 0x105c002848900b6)) (q (w 0x3e000800708de 0x134c40b80210d5d 0x654373826f043a 0x105c244800f0d82) (w 0x1c2c5800108de 0x172000c0050032 0x642c5800112d2 0x1ac003800500aa))) (q (q (w 0x62000c01f000a 0x6000800513ba 0x1c000806306d5 0x1605a800a8003) (w 0x17ba003c3cd08bd 0x21f439c88390f62 0x4615883e6801f 0x2a00ac4070705)) (q (w 0x267a00cc711078a 0x6a00fc001050a 0x411740218002 0x102c3da801e8047) (w 0xbe06f83ae803f 0x13fc11688e707a5 0xc2c0cb805309da 0x542898371063a))))) (q (q (q (q (w 0x122c2a585370fae 0xea4260858503f2 0x14d43bc800105a2 0x7a00ac535123a) (w 0x1de200fc00101ba 0x2e423540318166 0x105c0b2830b0bb2 0x1e0437285130a2a)) (q (w 0x14dc3eb804107d2 0x7e4245875d003e 0x1d5416884c10b0a 0xc43bc800106ea) (w 0x84366877f0e92 0x5629a891d002a 0x1e643ca8657000d 0x1dc43958a1101da))) (q (q (w 0x59405d89cd062e 0x1e3718769082e 0x1b3200fc0010425 0x5e413c401b8036) (w 0x87c0a0403184ba 0x10ac21180048067 0x400b8018800b 0x6e000801a8033)) (q (w 0xd6000819b10c5 0xde19c80bf0b41 0xee10f80cf04a1 0xf42017c001005d) (w 0xea01ec42711ce 0x29bc0f2403b8002 0xdcc12b820703d2 0x1de400081930076)))) (q (q (q (w 0x14c0e384348083 0x10940a880230276 0xecc06e8017019a 0x17cc2308491006a) (w 0x115c00c40238002 0x18e445c80478d7a 0x7406385e9004a 0x6a40e58755139a)) (q (w 0x3a407186e501ba 0x104c1a740258002 0xa440fe82dd1076 0x97401581d713ce) (w 0x1fb43dd85e70cc6 0x17142e482790f3a 0x14cc08f81790b7e 0x6a403489cd004e))) (q (q (w 0x11a026c0010a5a 0x38c012804d02d2 0x1d5400b80dd0eea 0x9600086e50396) (w 0x179c14a80310761 0x6a42df85c50f3a 0x239c11b40318002 0x24c1c980811276)) (q (w 0x96c1e280191056 0x94018892b0d7a 0x5c0e5875501ba 0x1b9400980010dca) (w 0x4c011876a8027 0x1b94020801508c6 0x215a009c7790036 0x17a432f89e7109a)))))) (q (q (q (q (q (w 0x47c097801d0d0a 0x6a40b28069139a 0x17fc11e401d8002 0x113c00781fd071a) (w 0x198c01583b103ae 0x17243f687bb0bce 0x1a44e685bf0b8a 0x472007c1a902ca)) (q (w 0x594034800f003a 0x144c1d3400f87e6 0x7c4219800b0496 0x42bc83450f9a) (w 0x118c3bc800f0f02 0x6c0098775002a 0xcc21a40138082 0x239c4c883d3030a))) (q (q (w 0x124426880350862 0x1de400084610752 0x4e3a480130ed6 0x1d5401784770079) (w 0x223a00ec7490026 0x3641db836d030a 0x743b5888d065e 0x1d241d480130eaa)) (q (w 0xc9424640138002 0x29a00ec07b008a 0xfc35e825b0726 0x1e02011c0ed082e) (w 0x74011802580a2 0x118424884e5006a 0x2c02087150ed6 0x4c1df84a1067e)))) (q (q (q (w 0x406e801b0222 0x1394005401d8ef2 0xe6c4cb850107ca 0xb540aa808904b6) (w 0x124401a858f002e 0x1c543b584610766 0x100c020801b0026 0x37400e87550dd6)) (q (w 0xd22005c7790002 0x194a00ec16507e6 0x14c19783030022 0x1e6407a84e709ca) (w 0xecc23085bf0f3a 0x124400e8755000a 0x1c543b5800b0dca 0x5400d80130082))) (q (q (w 0x85c2fc40058002 0x1438f86bd0736 0x743aa858f01da 0x1dac00586e50922) (w 0x6c02080130e2a 0x1d542ae8001002a 0x2c3728491003a 0x4c02087150ed6)) (q (w 0xefc01280150036 0x6c00987150ed6 0x10d2002c7790082 0x7a40f28207008a) (w 0x64c01d837304ae 0xdc2ec400b8002 0x82c01c80570176 0x5941f98417004e))))) (q (q (q (q (w 0x46296831700d2 0x9a413b8a63050d 0x1600080050e5a 0x20bc3dd82c30311) (w 0x82c01c88570cae 0xc5c2968417004e 0x122009c3f302ca 0x33200ec005024e)) (q (w 0xea420a80cb0146 0x14f400240258002 0xae0938004804f 0x943b8800f0dc5) (w 0x1d4c00a802f08c6 0x222400280030ed2 0x25443be400f800a 0xac00e800f000a))) (q (q (w 0x1d1c015872b004e 0x1c5400e400f8056 0xac3b48027001e 0x19200ec0050006) (w 0x2c4b587310022 0x1c9c39489cd002a 0x45400780050006 0x743958001003a)) (q (w 0x16002801d00e2 0x21941a3838b0051 0x10d2005c4171312 0x9dc1438103059a) (w 0x16000800504d2 0x406e801706bd 0x460008252801f 0xa0a00ac00104d9)))) (q (q (q (w 0x406e401d8002 0x9e00080ce804b 0x9a2014c00101bd 0x4168402b8002) (w 0xc60008286805f 0xa2a019c0010139 0x416240358002 0xe60008106806f)) (q (w 0x5f201dc0010289 0x444e403d8002 0x11600083568083 0xb32023c0010741) (w 0x4144404d8002 0x1460008380809f 0x5a029c001052d 0x40c840178002))) (q (q (w 0x15e000818c80ab 0x702004c0010011 0x408a40598002 0x4600b80108003) (w 0xf6023803d0869 0x9e01380290869 0xba202ec01705cd 0xbe01782570b0a)) (q (w 0xf200ec0550039 0x26015810f0012 0xbac2c8825700b9 0x15e02b809880ab) (w 0x7621a80290039 0x42014c01700a9 0x11c00e4011804a 0xa62ab8028803b))))))) (q (q (q (q (q (w 0x24400688e702c1 0xe1c1c6840f0d7a 0xcc00a80f7105e 0x95c29682e7056e) (w 0xfcc01086cd02ca 0x1dfc3aa80290dca 0x1d243aa80390ef2 0x5600280210d9a)) (q (w 0xe400a802f0ef1 0x1401087550d9a 0x12c1a18274802b 0x120414781188053) (w 0x1fb408588910626 0x195c05c80270b92 0x215c30089150cc6 0x594014840f0862))) (q (q (w 0x1cac00786e307e6 0x1dec1d480090a4e 0x11743a980210d96 0xc1ed87690ebe) (w 0x5448e8015000a 0x541ed87468013 0x128c00a40098012 0x32004c0050012)) (q (w 0x125421a807f029a 0x6f4050801c801b 0xfdc19c400f836e 0x168c31f81831476) (w 0x19dc31886670dee 0x105c38b8a450352 0xda200ac31708ba 0x1a341b182a30586)))) (q (q (q (w 0xe8c4b087a50c02 0x14b420b816507e6 0xef40a48220803b 0xe4c006802d0086) (w 0xf1404989170046 0xfc35e825b0032 0x5c0128711006e 0x1d843bc801d0dca)) (q (w 0x273400d80ed0eea 0x1404b8009082e 0xa8c1618226801b 0xfcc206868d0c02) (w 0x1cb402986e502ca 0x14b4006801b0eea 0x360048417012e 0xd5426b81ef00ad))) (q (q (w 0x136426d801504ae 0xa3449780510ce6 0x122402d89cd0006 0x56002858b00b2) (w 0x400bc02b0dcd 0x12240248059002a 0x1a000c005082e 0xc1ed877b008a)) (q (w 0x1e0028001051a 0xfc2c0819f0d71 0x105c003819d0e2a 0x4076828d0006) (w 0x1eda003c00d0012 0x18dc2888465121a 0x1924326825d0cd2 0x284418d81af0022))))) (q (q (q (q (w 0x22c422e86f70dc6 0x1dc43af8769003a 0x27340768417077e 0x21aa008c0050a5a) (w 0xf6c38a800b03b2 0x3b400180210022 0x3400389cd0002 0x3c02740078012)) (q (w 0x2e1ed877b0e56 0x2c47c80d10ef5 0x1c00680050006 0x1cac00b87688017) (w 0xc20b83db0ebe 0x4c371400f800a 0x1cec395876900a6 0xc007806911f2))) (q (q (w 0x34003800b0002 0x23e43aa80018012 0x7c000c0010ea6 0x222400040078ef2) (w 0x1e3c08001800e 0x1e003803b0ef1 0x26000877d07b6 0x1e0048951000d)) (q (w 0x6a004c0011405 0x22005c00912a2 0x1c5401c40098076 0x1de2006c005000e) (w 0x2c00687690006 0x1b2a005c0090ea6 0x88c01c400d8082 0xcc3bd88a90ed2)))) (q (q (w 0x9c01e8165006a 0xc402686e301c6 0xac006806900a6 0x1cec3af800b0e56) (w 0x1c00080090ea6 0x15cc236400b800a 0x1de400380050006 0x400580090efa)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h52 h56 h58 h59 h64 h79 h80 h92 h95 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733717 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1080 21),(R u106 Z2367 106),Z3551⟩,⟨Z287,(R (R Z1314 u28 28) u58 58),(R (R Z2618 u52 52) u59 59),Z3820⟩,⟨Z548,Z1712,Z2910,Z4017⟩,⟨Z898,(R u101 Z1999 101),(R u96 Z3303 96),(R Z4166 u60 60)⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1141 21),Z2411,Z3611⟩,⟨(R Z401 u80 80),(R (R Z1393 u95 95) u123 123),Z2688,Z3879⟩,⟨(R (R Z612 u80 80) u92 92),Z1808,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4052⟩,⟨Z936,(R Z2060 u100 100),Z3327,Z936⟩⟩,⟨⟨(R u1 Z104 1),Z1215,Z2437,Z3665⟩,⟨Z471,Z1519,Z2790,Z3924⟩,⟨(R u79 Z657 79),(R u101 Z1894 101),(R u121 Z3150 121),(R Z4098 u60 60)⟩,⟨Z972,Z2185,Z3433,Z972⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1242 57),(R u121 Z2516 121),Z3763⟩,⟨Z506,(R (R Z1574 u15 15) u32 32),(R Z2830 u56 56),Z3954⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u101 Z1938 101),(R Z3258 u123 123),(R Z4145 u60 60)⟩,⟨Z1034,(R u101 Z2310 101),Z3508,Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1103 85),(R u106 Z2373 106),Z3568⟩,⟨(R Z296 u69 69),(R Z1339 u122 122),(R Z2642 u123 123),Z3825⟩,⟨(R u79 Z555 79),(R u106 Z1755 106),(R u57 Z2925 57),Z4027⟩,⟨Z906,(R u36 Z2016 36),Z3307,Z906⟩⟩,⟨⟨(R u65 Z63 65),Z1154,Z2416,Z3632⟩,⟨(R Z405 u80 80),(R u21 Z1467 21),(R u37 (R u21 Z2710 21) 37),Z3883⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z1813 u100 100),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4059⟩,⟨Z945,(R u121 (R u106 Z2093 106) 121),Z3335,Z945⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1219 96),(R Z2457 u44 44),Z3718⟩,⟨(R u106 Z489 106),(R u96 Z1530 96),Z2794,Z3934⟩,⟨Z706,(R u101 (R Z1904 u69 69) 101),(R (R Z3181 u58 58) u64 64),(R Z4130 u60 60)⟩,⟨Z982,(R (R Z2195 u44 44) u59 59),Z3439,Z982⟩⟩,⟨⟨(R u36 Z161 36),(R u121 Z1265 121),(R (R Z2565 u52 52) u58 58),Z3776⟩,⟨Z520,(R u96 (R (R Z1654 u92 92) u95 95) 96),Z2840,Z3984⟩,⟨Z795,(R u37 Z1959 37),(R (R Z3263 u95 95) u123 123),(R Z4150 u56 56)⟩,⟨(R Z1041 u92 92),Z2329,Z3514,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1109 85),Z2383,Z3574⟩,⟨(R u79 Z334 79),(R (R Z1363 u28 28) u59 59),Z2674,Z3861⟩,⟨Z565,(R Z1761 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4032⟩,⟨Z923,Z2046,Z3311,Z923⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1168 85),(R u79 Z2421 79),Z3652⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),(R u101 (R u85 Z2736 85) 101),Z3896⟩,⟨(R (R Z642 u5 5) u15 15),(R (R u36 Z1840 36) u44 44),(R u57 Z3112 57),Z4064⟩,⟨Z957,(R u121 Z2106 121),Z3372,Z957⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1223 96),Z2475,Z3724⟩,⟨Z496,(R u96 Z1539 96),Z2798,Z3939⟩,⟨(R Z720 u80 80),(R u37 Z1908 37),(R Z3207 u122 122),Z4135⟩,⟨Z989,(R (R Z2221 u108 108) u123 123),Z3452,Z989⟩⟩,⟨⟨Z178,(R u121 Z1277 121),(R Z2591 u122 122),Z3784⟩,⟨Z532,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2850,Z4002⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1985 101),Z3295,(R Z4154 u56 56)⟩,⟨(R u85 Z1062 85),Z2344,Z3521,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1130 21),Z2390,Z3579⟩,⟨(R u79 Z346 79),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2680,Z3874⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1774 36),(R u121 Z2942 121),Z4045⟩,⟨Z928,Z2053,Z3321,Z928⟩⟩,⟨⟨Z88,Z1188,(R u79 Z2427 79),Z3658⟩,⟨Z459,Z1506,Z2770,Z3911⟩,⟨(R u79 Z648 79),(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121),Z4090⟩,⟨Z968,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3412,Z968⟩⟩,⟨⟨(R u36 Z150 36),Z1227,(R (R Z2487 u80 80) u108 108),Z3759⟩,⟨(R u106 Z501 106),Z1545,Z2806,Z3948⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u101 Z1933 101),(R (R Z3232 u59 59) u64 64),Z4141⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z2291 37),Z3491,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1310 u28 28) u58 58),Z2607,Z3792⟩,⟨(R u79 Z544 79),(R u37 (R u1 Z1678 1) 37),Z2889,(R Z4010 u56 56)⟩,⟨Z883,(R u101 Z1995 101),(R u96 Z3299 96),(R (R Z4162 u56 56) u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2359,Z3540,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1083 21),(R u106 Z2368 106),Z3563⟩,⟨Z288,(R (R Z1336 u92 92) u122 122),Z2627,Z3821⟩,⟨(R u79 Z550 79),(R u36 Z1724 36),Z2911,Z4021⟩,⟨Z899,(R u101 Z2000 101),Z3304,Z4167⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1142 21),(R u79 Z2412 79),Z3612⟩,⟨Z402,(R u21 Z1449 21),Z2691,Z3880⟩,⟨(R (R Z613 u80 80) u108 108),Z1809,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4056⟩,⟨Z941,Z2064,Z3328,Z941⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1216 96),Z2439,Z3668⟩,⟨Z473,Z1520,Z2791,Z3931⟩,⟨Z694,(R u101 Z1895 101),Z3158,Z4100⟩,⟨Z979,(R (R Z2191 u44 44) u59 59),Z3434,Z979⟩⟩,⟨⟨Z158,(R u57 Z1245 57),Z2541,Z3764⟩,⟨Z512,(R (R Z1577 u15 15) u32 32),Z2837,(R Z3957 u56 56)⟩,⟨Z788,(R u101 Z1939 101),(R (R Z3259 u95 95) u123 123),Z4146⟩,⟨(R Z1036 u92 92),(R u101 Z2316 101),Z3509,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1104 85),(R u106 Z2374 106),Z3569⟩,⟨(R Z298 u69 69),(R (R Z1340 u92 92) u122 122),(R Z2644 u123 123),Z3830⟩,⟨(R u79 Z556 79),(R u106 Z1756 106),(R u57 Z2926 57),Z4028⟩,⟨Z908,(R u36 Z2022 36),(R u96 Z3308 96),Z908⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1156 85),(R u79 Z2417 79),Z3635⟩,⟨(R u1 Z408 1),Z1470,(R u37 (R u21 Z2716 21) 37),Z3885⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z1814 u100 100),Z3105,(R Z4061 u56 56)⟩,⟨Z946,(R u121 (R u106 Z2096 106) 121),Z3337,Z946⟩⟩,⟨⟨(R u65 Z127 65),Z1220,(R (R Z2458 u44 44) u64 64),Z3719⟩,⟨Z491,Z1536,Z2795,(R Z3936 u56 56)⟩,⟨Z707,Z1905,(R Z3183 u58 58),Z4131⟩,⟨Z983,(R (R Z2217 u108 108) u123 123),Z3446,Z983⟩⟩,⟨⟨Z172,(R u121 Z1268 121),Z2583,Z3780⟩,⟨Z521,(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),Z2841,Z3986⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1960 37),Z3291,(R Z4151 u60 60)⟩,⟨(R u21 Z1050 21),Z2332,Z3515,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1110 85),Z2385,Z3575⟩,⟨(R u79 Z335 79),(R (R Z1364 u28 28) u59 59),Z2675,Z3866⟩,⟨Z566,Z1765,(R u121 Z2939 121),Z4033⟩,⟨Z924,Z2047,Z3317,Z924⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),(R u79 Z2424 79),Z3653⟩,⟨(R u65 Z440 65),(R u85 Z1493 85),(R u101 (R u85 Z2742 85) 101),Z3900⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z3117 57),Z4087⟩,⟨Z959,(R u106 Z2161 106),Z3375,Z959⟩⟩,⟨⟨Z139,Z1224,(R (R Z2484 u80 80) u108 108),Z3739⟩,⟨(R u106 Z498 106),(R u96 Z1540 96),Z2802,Z3942⟩,⟨(R Z721 u80 80),(R u37 Z1910 37),(R Z3209 u122 122),(R Z4137 u56 56)⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2222 u123 123),Z3456,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z179,(R u121 Z1280 121),(R Z2592 u122 122),Z3787⟩,⟨(R Z538 u15 15),(R u37 (R u1 Z1666 1) 37),Z2855,Z4004⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1986 101),Z3296,(R Z4155 u56 56)⟩,⟨(R u85 Z1064 85),Z2345,Z3522,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1131 21),Z2394,Z3591⟩,⟨(R Z349 u69 69),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2682,Z3875⟩,⟨(R (R Z589 u28 28) u44 44),Z1782,(R u121 Z2943 121),(R Z4046 u56 56)⟩,⟨Z929,Z2057,Z3322,Z929⟩⟩,⟨⟨(R u1 Z90 1),Z1194,(R u79 Z2428 79),Z3660⟩,⟨Z460,Z1507,Z2771,(R Z3914 u56 56)⟩,⟨Z651,(R u101 Z1889 101),(R u121 Z3138 121),(R Z4095 u56 56)⟩,⟨Z969,(R (R u106 Z2168 106) u122 122),Z3417,Z969⟩⟩,⟨⟨(R u36 Z151 36),(R u96 Z1228 96),Z2488,Z3760⟩,⟨(R u106 Z503 106),Z1546,Z2823,Z3951⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1934 101),(R (R Z3233 u59 59) u64 64),Z4142⟩,⟨Z1018,(R u37 Z2296 37),Z3500,Z1018⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z1311 u28 28) u58 58),Z2613,Z3810⟩,⟨(R u79 Z545 79),(R u101 (R u65 Z1692 65) 101),Z2892,(R Z4011 u60 60)⟩,⟨Z894,(R u101 Z1996 101),(R u96 Z3300 96),(R Z4163 u56 56)⟩,⟨Z1076,(R u106 Z2361 106),Z3545,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1085 21),Z2370,Z3564⟩,⟨Z291,(R (R Z1337 u92 92) u122 122),Z2630,Z3823⟩,⟨(R u79 Z551 79),(R u36 Z1728 36),(R u57 Z2923 57),Z4025⟩,⟨Z901,Z2009,(R u96 Z3305 96),Z901⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1143 21),Z2413,Z3613⟩,⟨(R Z403 u80 80),(R u21 Z1452 21),(R Z2696 u100 100),Z3881⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1810,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4057⟩,⟨Z943,(R u57 Z2076 57),Z3331,Z943⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1217 96),Z2450,Z3670⟩,⟨(R Z481 u42 42),(R u96 Z1527 96),Z2792,Z3932⟩,⟨Z697,(R u101 Z1898 101),(R (R Z3179 u58 58) u64 64),Z4124⟩,⟨Z980,(R (R Z2193 u44 44) u59 59),Z3436,Z980⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1248 57),(R (R Z2562 u52 52) u58 58),Z3773⟩,⟨Z515,(R u96 Z1647 96),Z2838,(R Z3958 u60 60)⟩,⟨Z790,Z1957,(R (R Z3260 u95 95) u123 123),Z4147⟩,⟨(R Z1037 u92 92),(R u101 Z2317 101),Z3510,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),Z2379,Z3570⟩,⟨(R u79 Z331 79),Z1341,(R Z2645 u123 123),Z3835⟩,⟨(R u79 Z557 79),Z1757,(R u57 Z2927 57),(R Z4030 u56 56)⟩,⟨Z920,(R u36 Z2029 36),(R u96 Z3309 96),Z920⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1159 85),(R u79 Z2418 79),Z3641⟩,⟨(R u1 Z417 1),(R u85 Z1478 85),(R u37 (R u21 Z2719 21) 37),Z3886⟩,⟨Z618,(R u36 Z1822 36),(R u57 Z3106 57),(R Z4062 u60 60)⟩,⟨Z954,(R u121 (R u106 Z2100 106) 121),Z3339,Z954⟩⟩,⟨⟨(R u65 Z128 65),Z1221,(R (R Z2460 u44 44) u64 64),Z3721⟩,⟨(R u106 Z492 106),(R u96 Z1537 96),Z2796,(R Z3937 u60 60)⟩,⟨(R Z718 u80 80),(R u37 Z1906 37),(R Z3205 u122 122),Z4133⟩,⟨Z985,(R (R Z2219 u108 108) u123 123),Z3447,Z985⟩⟩,⟨⟨Z173,(R u121 Z1271 121),(R Z2588 u122 122),Z3782⟩,⟨Z522,(R u96 (R (R Z1656 u80 80) u95 95) 96),Z2842,Z3992⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),Z3292,Z4152⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2333,Z3517,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1111 85),Z2387,Z3577⟩,⟨Z336,(R (R Z1365 u28 28) u59 59),Z2677,Z3868⟩,⟨Z567,(R u36 Z1770 36),(R u121 Z2940 121),Z4037⟩,⟨Z925,Z2051,Z3318,Z925⟩⟩,⟨⟨(R u65 Z70 65),(R Z1180 u95 95),Z2425,Z3654⟩,⟨(R u65 Z446 65),(R Z1496 u95 95),(R u101 (R u85 Z2746 85) 101),Z3902⟩,⟨(R u79 Z645 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z3118 57),Z4088⟩,⟨Z962,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3401,Z962⟩⟩,⟨⟨Z141,(R u96 Z1225 96),(R Z2485 u80 80),Z3756⟩,⟨Z499,(R u96 Z1541 96),Z2803,Z3943⟩,⟨(R Z723 u80 80),(R u37 Z1915 37),(R Z3210 u122 122),(R Z4138 u60 60)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2276,Z3458,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z181,Z1282,(R Z2593 u122 122),Z3789⟩,⟨(R u79 Z539 79),(R u37 (R u1 Z1672 1) 37),Z2856,Z4008⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1987 101),(R u96 Z3297 96),(R Z4156 u60 60)⟩,⟨(R u85 Z1066 85),(R u106 Z2356 106),Z3524,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1133 21),Z2399,Z3608⟩,⟨Z382,(R (R Z1391 u92 92) u123 123),Z2684,Z3876⟩,⟨(R (R Z590 u28 28) u44 44),Z1785,(R u121 Z2944 121),(R Z4047 u60 60)⟩,⟨Z930,(R Z2058 u100 100),Z3323,Z930⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1206 u32 32) u56 56),Z2429,Z3661⟩,⟨Z462,Z1517,(R Z2776 u56 56),(R Z3915 u60 60)⟩,⟨Z654,(R u101 Z1890 101),(R u121 Z3143 121),(R Z4096 u56 56)⟩,⟨Z970,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3427,Z970⟩⟩,⟨⟨Z155,Z1235,(R u57 Z2490 57),Z3761⟩,⟨(R u106 Z504 106),Z1566,Z2824,Z3952⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u101 Z1936 101),(R (R Z3234 u59 59) u64 64),Z4143⟩,⟨Z1027,Z2299,Z3505,Z1027⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1312 u28 28) u58 58),(R (R Z2615 u52 52) u59 59),Z3816⟩,⟨Z546,(R u101 (R u65 Z1698 65) 101),Z2907,(R Z4012 u60 60)⟩,⟨Z896,(R u101 Z1997 101),Z3301,(R Z4164 u56 56)⟩,⟨(R u21 Z1077 21),(R u106 Z2362 106),Z3546,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1086 21),(R u106 Z2372 106),Z3566⟩,⟨Z293,(R (R Z1338 u92 92) u122 122),(R Z2641 u123 123),Z3824⟩,⟨Z554,(R Z1737 u42 42),(R u57 Z2924 57),Z4026⟩,⟨Z903,Z2011,(R u96 Z3306 96),Z903⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1144 21),(R u79 Z2415 79),Z3620⟩,⟨(R Z404 u80 80),(R u21 Z1461 21),(R Z2697 u100 100),Z3882⟩,⟨(R (R Z615 u92 92) u108 108),Z1811,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4058⟩,⟨Z944,(R u57 Z2080 57),Z3333,Z944⟩⟩,⟨⟨(R u65 Z118 65),Z1218,(R (R Z2456 u44 44) u64 64),Z3716⟩,⟨(R Z484 u42 42),(R u96 Z1529 96),Z2793,Z3933⟩,⟨Z705,(R u101 Z1901 101),(R (R Z3180 u58 58) u64 64),(R Z4129 u56 56)⟩,⟨Z981,(R (R Z2194 u44 44) u59 59),Z3437,Z981⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1251 57),(R (R Z2563 u52 52) u58 58),Z3775⟩,⟨Z516,(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96),Z2839,Z3982⟩,⟨Z792,Z1958,(R (R Z3262 u95 95) u123 123),Z4148⟩,⟨(R Z1040 u92 92),Z2325,Z3512,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1107 85),Z2382,Z3572⟩,⟨Z332,Z1358,(R Z2646 u123 123),Z3854⟩,⟨Z558,(R u106 Z1758 106),(R u57 Z2928 57),(R Z4031 u60 60)⟩,⟨Z922,Z2045,(R u96 Z3310 96),Z922⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1167 85),Z2420,Z3645⟩,⟨Z429,(R u85 Z1481 85),(R u37 (R u21 Z2720 21) 37),Z3895⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z3111 57),Z4063⟩,⟨Z956,(R u121 Z2102 121),Z3341,Z956⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1222 96),(R (R Z2461 u44 44) u64 64),Z3722⟩,⟨(R u106 Z495 106),(R u96 Z1538 96),Z2797,Z3938⟩,⟨(R Z719 u80 80),(R u37 Z1907 37),(R Z3206 u122 122),Z4134⟩,⟨Z988,(R (R Z2220 u108 108) u123 123),Z3449,Z988⟩⟩,⟨⟨Z175,(R u121 Z1274 121),(R Z2589 u122 122),Z3783⟩,⟨Z528,(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96),Z2849,Z3998⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1970 37),(R u96 Z3294 96),Z4153⟩,⟨(R u85 Z1060 85),Z2343,Z3519,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1129,Z2388,Z3578⟩,⟨(R u79 Z343 79),(R (R Z1366 u28 28) u59 59),Z2678,Z3873⟩,⟨(R Z587 u44 44),(R u36 Z1773 36),(R u121 Z2941 121),Z4041⟩,⟨Z927,Z2052,Z3319,Z927⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R u79 Z2426 79),Z3656⟩,⟨Z455,Z1500,Z2753,Z3910⟩,⟨(R u79 Z647 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z3132 121),Z4089⟩,⟨Z967,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3408,Z967⟩⟩,⟨⟨Z149,(R u96 Z1226 96),(R (R Z2486 u80 80) u108 108),Z3758⟩,⟨(R u106 Z500 106),(R u96 Z1542 96),Z2804,Z3945⟩,⟨(R u79 Z763 79),(R u101 Z1932 101),Z3211,Z4139⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z2287 37),Z3488,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z184,Z1288,Z2594,Z3791⟩,⟨(R u79 Z543 79),(R u37 (R u1 Z1677 1) 37),Z2888,(R Z4009 u56 56)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1988 101),Z3298,(R Z4157 u60 60)⟩,⟨(R u85 Z1069 85),Z2358,Z3525,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1140 21),Z2409,Z3610⟩,⟨(R Z400 u80 80),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2686,Z3878⟩,⟨(R (R Z591 u28 28) u44 44),Z1791,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4049⟩,⟨Z932,(R Z2059 u100 100),Z3325,Z932⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1213 96),Z2435,Z3663⟩,⟨Z470,Z1518,(R Z2777 u56 56),Z3918⟩,⟨(R u79 Z656 79),(R u101 Z1891 101),(R u121 Z3144 121),(R Z4097 u60 60)⟩,⟨Z971,Z2170,Z3432,Z971⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1239 57),Z2511,Z3762⟩,⟨(R u106 Z505 106),Z1571,(R Z2829 u56 56),Z3953⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u101 Z1937 101),Z3251,(R Z4144 u56 56)⟩,⟨Z1031,(R u101 Z2304 101),Z3506,Z1031⟩⟩,⟨⟨Z284,(R Z1313 u58 58),(R (R Z2616 u52 52) u59 59),Z3817⟩,⟨Z547,(R u101 (R u65 Z1703 65) 101),Z2909,Z4014⟩,⟨Z897,(R u101 Z1998 101),Z3302,(R Z4165 u60 60)⟩,⟨(R u21 Z1078 21),(R u106 Z2366 106),Z3550,(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
