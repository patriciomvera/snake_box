import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362632278) (lf 57349) (lf 57349)) (lf 35737416605713) (lf 8707854109071898083468) (lf 1859795)) (node (node (lf 927837190414786694) (lf 125357211287616) (lf 927837190414786694) (lf 927837190414786694)) (lf 1116994424628740264) (lf 122060220809414) (lf 3383707)) (node (node (lf 123708011454609) (lf 16913358972) (lf 123708011454609) (lf 123708011454609)) (lf 12953575611) (lf 15101321435) (lf 3506497)) (node (lf 10920940892388331929636) (lf 98531217821735768159698950) (lf 1071983720075411622) (lf 3285391))) (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (lf 12953460881) (lf 14966972559) (lf 16980599003)) (node (node (lf 151736094523396) (lf 15436636262) (lf 151736094523396) (lf 151736094523396)) (lf 16845856923) (lf 6241869851) (lf 3178789)) (node (lf 55528894308389) (lf 1581121) (lf 53332690051153) (lf 3260747)) (node (lf 876591) (lf 1646665) (lf 68726792429613) (lf 3539325))) (node (node (node (lf 891803995215036551) (lf 100067638165556) (lf 891803995215036551) (lf 891803995215036551)) (lf 1387141674136125476) (lf 14027432137) (lf 139105000063196)) (node (node (lf 981886983818403986) (lf 16644636744) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570745373) (lf 68725718491165) (lf 3309867)) (node (lf 125906229436549) (lf 1597507) (lf 8634112179769926238370) (lf 3178845)) (node (lf 11879686309) (lf 972888033719779464) (lf 69826438094895) (lf 138548129792016))) (node (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 104465954169010) (lf 14832836819) (lf 140204511576254)) (node (node (lf 12819062927) (lf 138553498501216) (lf 12819062927) (lf 12819062927)) (lf 139100905971869) (lf 14832738461) (lf 3506487)) (node (lf 100617059377319) (lf 15369576645) (lf 129757741613220) (lf 3424613)) (node (lf 3154436111) (lf 1679437) (lf 15973843152) (lf 138548935098396)))) (node (node (node (node (lf 1335429) (lf 15302156388) (lf 1335429) (lf 1335429)) (lf 106114751783081) (lf 7449747535) (lf 2040024)) (node (node (lf 1225023082331250702) (lf 16644571200) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 4228358203) (lf 123709622509769) (lf 3490065)) (node (node (lf 319523) (lf 17047683198) (lf 319523) (lf 319523)) (lf 140200686117047) (lf 140202833862863) (lf 3293509)) (node (lf 101716168335525) (lf 127008023060679) (lf 57731139051561) (lf 3359091))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 3959857203) (lf 53331750412361) (lf 16846119099)) (node (node (lf 5838921735) (lf 2031683) (lf 5838921735) (lf 5838921735)) (lf 35738222026781) (lf 14967087323) (lf 3309863)) (node (lf 88253503491431971867082756) (lf 175926223028284) (lf 1585320401457348688) (lf 3211601)) (node (lf 1925293) (lf 1477237857751474246) (lf 16980484325) (lf 3441023))) (node (node (node (lf 92918464454789) (lf 109963242962996) (lf 92918464454789) (lf 92918464454789)) (lf 846777897163571364) (lf 14027399313) (lf 139104060407996)) (node (node (lf 10478164998020038606860) (lf 125358687682646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139101174472891) (lf 139103322218715) (lf 3244337)) (node (lf 8412526037914533249156) (lf 811075) (lf 13134568226422340206660) (lf 3211615)) (node (lf 12684992677) (lf 647235) (lf 16040911055) (lf 92369446043676))) (node (node (node (lf 112711552966797) (lf 125356540198966) (lf 112711552966797) (lf 112711552966797)) (lf 106115288719541) (lf 14765719762) (lf 3187075)) (node (node (lf 122058542678170) (lf 15772450916) (lf 122058542678170) (lf 122058542678170)) (lf 9298023808194401632412) (lf 1826911) (lf 3440955)) (node (lf 127005875314855) (lf 13758931077) (lf 61029808365607) (lf 3359079)) (node (lf 11879702695) (lf 5436448781) (lf 15973613744) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 11879702673) (lf 7449731087) (lf 16711876792)) (node (node (lf 7674638247921714299016) (lf 13423370312) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 94905178124558541550665754) (lf 16711950553) (lf 3227927)) (node (lf 1368227) (lf 12819325111) (lf 14967070935) (lf 3408201)) (node (lf 6789194545579406164104) (lf 118211393151111) (lf 876643) (lf 3449251))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 12550840499) (lf 53331750363153) (lf 68726792364093)) (node (node (lf 155037179543579) (lf 17046683715) (lf 155037179543579) (lf 155037179543579)) (lf 35738221977645) (lf 9224371956933029675162) (lf 3424553)) (node (lf 95119098552453) (lf 106115691421857) (lf 8302034753247350751392) (lf 3359063)) (node (lf 1053944579064430754) (lf 119311039013063) (lf 16980484269) (lf 98965710602256))) (node (node (node (lf 900799099506311300) (lf 126455917625396) (lf 900799099506311300) (lf 900799099506311300)) (lf 103366442524836) (lf 6107619411) (lf 1720444884832075838)) (node (node (lf 990879889489084556) (lf 16644751446) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115557138605) (lf 139103053766813) (lf 3424565)) (node (lf 56628003282983) (lf 1859779) (lf 13134568226422339960868) (lf 3408225)) (node (lf 15906349229) (lf 1679555) (lf 16040714415) (lf 10469531676))) (node (node (node (lf 1216014783430647814) (lf 16644489270) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 136902151184567) (lf 1761367) (lf 3260675)) (node (node (lf 10805813393) (lf 15435915366) (lf 10805813393) (lf 10805813393)) (lf 35738356211759) (lf 69825498701911) (lf 3211583)) (node (lf 127005338427527) (lf 47834058006599) (lf 13208337187768711561254) (lf 3506535)) (node (lf 16040452263) (lf 14027432133) (lf 1007667) (lf 12885426211)))) (node (node (node (node (lf 1089541) (lf 2031779) (lf 1089541) (lf 1089541)) (lf 12953460909) (lf 14966972615) (lf 8389615675)) (node (node (lf 115460667555987) (lf 15033983072) (lf 115460667555987) (lf 115460667555987)) (lf 16845873339) (lf 1794139) (lf 3293467)) (node (lf 29140078370853) (lf 140200551833775) (lf 17114587351) (lf 3539273)) (node (lf 828759099802157192) (lf 7896134315035445444742) (lf 1925347) (lf 3391869))) (node (node (node (lf 13355786375) (lf 15771959336) (lf 13355786375) (lf 13355786375)) (lf 6863008549520194945170) (lf 114912858284177) (lf 14020088513050138345532)) (node (node (lf 120407060603027) (lf 125357748158536) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311917) (lf 68725718605853) (lf 3162411)) (node (lf 125905424130181) (lf 869299194305118368) (lf 1013430876934635680) (lf 3490135)) (node (lf 3288702989) (lf 119311039013001) (lf 9298226494919463764140) (lf 123154966773776))) (node (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (lf 1396149973036711974) (lf 1728659) (lf 140204578824415)) (node (node (lf 990895282853224588) (lf 126458870415456) (lf 990895282853224588) (lf 990895282853224588)) (lf 139101174472877) (lf 139103322218701) (lf 3359031)) (node (lf 56628540203047) (lf 11953832472922519257092) (lf 129757741859012) (lf 3514795)) (node (lf 3288719399) (lf 1794255) (lf 9372022478413690945710) (lf 123155772080156))) (node (node (node (lf 13892722831) (lf 13087801408) (lf 13892722831) (lf 13892722831)) (lf 136901614280873) (lf 999917878962176198) (lf 3350935)) (node (node (lf 15100813457) (lf 139653412798566) (lf 15100813457) (lf 15100813457)) (lf 69823216672815) (lf 12913153249393756520526) (lf 3375425)) (node (lf 8486322024707295297670) (lf 56629748359175) (lf 130857387704518) (lf 3309933)) (node (lf 1450033) (lf 15906480325) (lf 1666398938913718322) (lf 1597603))))) (node (node (node (node (node (lf 1161964990027055108) (lf 15033172003) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 35737416572945) (lf 1695823) (lf 1859763)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 1116998273120780456) (lf 15101272279) (lf 3244301)) (node (node (lf 1008911880453062800) (lf 17046683755) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 140200686117051) (lf 123710025162959) (lf 3522881)) (node (lf 1333122667058085924) (lf 118211393167559) (lf 57731273498697) (lf 3309935))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 7084346957107568115856) (lf 16040714383) (lf 16980598971)) (node (node (lf 450567) (lf 876611) (lf 450567) (lf 450567)) (lf 9224227824150620029082) (lf 6376087635) (lf 3309861)) (node (lf 55528088969221) (lf 35738356260913) (lf 1585320401457348688) (lf 3293515)) (node (lf 10994736881380318609442) (lf 12101532530700077023300) (lf 68726792233005) (lf 3359103))) (node (node (node (lf 92918464454791) (lf 105565196386356) (lf 92918464454791) (lf 92918464454791)) (lf 103916265447603) (lf 15101206733) (lf 139105000063164)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 95509714816837451367415836) (lf 12839366271999406604316) (lf 3326251)) (node (lf 6641602578041397330052) (lf 565315) (lf 1876069) (lf 3277149)) (node (lf 12685025453) (lf 972891882211819656) (lf 13503516619794991923246) (lf 139647641436176))) (node (node (node (lf 112710479126669) (lf 109963377180726) (lf 112710479126669) (lf 112710479126669)) (lf 101167352135846) (lf 14564352197) (lf 140203706269886)) (node (node (lf 14966841499) (lf 139653010145376) (lf 14966841499) (lf 14966841499)) (lf 139100905906333) (lf 16980353181) (lf 3522871)) (node (lf 96218610196615) (lf 13490495621) (lf 1892455) (lf 3457381)) (node (lf 7449468967) (lf 5436448837) (lf 15973843120) (lf 139648446742556)))) (node (node (node (node (lf 1597573) (lf 15435874339) (lf 1597573) (lf 1597573)) (lf 11879702697) (lf 6375989319) (lf 2039992)) (node (node (lf 1225023082331250700) (lf 138551351017536) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 4094124083) (lf 136904298930391) (lf 3522833)) (node (node (lf 417827) (lf 139654889193596) (lf 417827) (lf 417827)) (lf 12953575599) (lf 15101321423) (lf 3342661)) (node (lf 101716705222823) (lf 118210990497927) (lf 1925227) (lf 3391859))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 3959873587) (lf 53331750412305) (lf 9372081034554964132026)) (node (node (lf 152837888065542) (lf 2031811) (lf 152837888065542) (lf 152837888065542)) (lf 68723839311931) (lf 16846135515) (lf 3326247)) (node (lf 88255274378863047984037892) (lf 175926223028272) (lf 193520556818512) (lf 3342673)) (node (lf 1532079) (lf 1477237857751474244) (lf 15906676941) (lf 3506559))) (node (node (node (lf 110510650499205) (lf 117659824472116) (lf 110510650499205) (lf 110510650499205)) (lf 103366442524850) (lf 15101206673) (lf 2089087)) (node (node (lf 103914386186381) (lf 126458199326806) (lf 103914386186381) (lf 103914386186381)) (lf 103916399665309) (lf 123709890977949) (lf 3227955)) (node (lf 8412526040113556504708) (lf 1614019) (lf 13134568226422340206628) (lf 3293535)) (node (lf 11611185293) (lf 745551) (lf 16040911023) (lf 98966515908636))) (node (node (node (lf 918828891648401540) (lf 126456051843126) (lf 918828891648401540) (lf 918828891648401540)) (lf 101717107974313) (lf 14497235140) (lf 3195139)) (node (node (lf 999903581619568782) (lf 16644866148) (lf 999903581619568782) (lf 999903581619568782)) (lf 1564735) (lf 53332690034775) (lf 3522875)) (node (lf 127004935774343) (lf 15369543813) (lf 61029808136231) (lf 3408231)) (node (lf 12819243183) (lf 6241755205) (lf 15839396016) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 106114751766697) (lf 14027448519) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 14362001475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819341499) (lf 16711885001) (lf 3277079)) (node (lf 1466531) (lf 140200551866551) (lf 17114587355) (lf 3424585)) (node (lf 828759099802173604) (lf 127007486173319) (lf 1007723) (lf 3187075))) (node (node (node (lf 319495) (lf 125355600674856) (lf 319495) (lf 319495)) (lf 12148170899) (lf 12396576851988690042896) (lf 1711436586065690716)) (node (node (lf 10537361555) (lf 17047249022) (lf 10537361555) (lf 10537361555)) (lf 35738221977629) (lf 1810525) (lf 3457321)) (node (lf 125905692598437) (lf 106115557171377) (lf 1013431976714764448) (lf 3408215)) (node (lf 1417261) (lf 119310502125705) (lf 15906480301) (lf 100065222246416))) (node (node (node (lf 900812293645844612) (lf 12080472116) (lf 900812293645844612) (lf 900812293645844612)) (lf 1499191) (lf 1522266157846519874) (lf 1720444884831944766)) (node (node (lf 990895282853224602) (lf 138552827412566) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115557138589) (lf 15101305037) (lf 3473717)) (node (lf 30239321546759) (lf 1613893) (lf 130307497681061) (lf 3440993)) (node (lf 15906218125) (lf 1794253) (lf 140203773452495) (lf 13087506460))) (node (node (node (lf 9731956871) (lf 138550679928886) (lf 9731956871) (lf 9731956871)) (lf 136901614297257) (lf 6376054867) (lf 3293443)) (node (node (lf 12953329821) (lf 15772467302) (lf 12953329821) (lf 12953329821)) (lf 69823350956087) (lf 69825498701903) (lf 3277119)) (node (lf 127005875298439) (lf 56630151028807) (lf 13208364209916567142438) (lf 3539303)) (node (lf 16040583343) (lf 14832771277) (lf 811091) (lf 12886237248)))) (node (node (node (node (lf 106501) (lf 16912449571) (lf 106501) (lf 106501)) (lf 11879686289) (lf 16040714439) (lf 8523833435)) (node (node (lf 237573) (lf 15301640259) (lf 237573) (lf 237573)) (lf 12819325083) (lf 6376104027) (lf 3326235)) (node (lf 24741763391493) (lf 17114325175) (lf 17114587343) (lf 3162443)) (node (lf 368675) (lf 8486430125394151096454) (lf 2056427) (lf 3416479))) (node (node (node (lf 11208351879) (lf 16644374568) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 15101206735) (lf 1711436585126035516)) (node (node (lf 12550627475) (lf 126457259802696) (lf 12550627475) (lf 12550627475)) (lf 68723839311901) (lf 68725987057741) (lf 3195179)) (node (lf 99517413499013) (lf 869299194305052832) (lf 1859683) (lf 3539287)) (node (lf 7315267629) (lf 972891882211819716) (lf 1957999) (lf 125353990062096))) (node (node (node (lf 9887797121270329483268) (lf 139650057355316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101717107957927) (lf 14698602707) (lf 140204578693311)) (node (node (lf 12819112091) (lf 15033262176) (lf 12819112091) (lf 12819112091)) (lf 139101174472861) (lf 123709890863261) (lf 3408183)) (node (lf 88858040197222780681601030) (lf 11953940561512599404548) (lf 129757741858980) (lf 3539297)) (node (lf 4228259887) (lf 1925327) (lf 16040960209) (lf 125354795368476))) (node (node (node (lf 11745222791) (lf 109964048269376) (lf 11745222791) (lf 11745222791)) (lf 136902151184553) (lf 122060287959250) (lf 3449251)) (node (node (lf 15101075617) (lf 2031723) (lf 15101075617) (lf 15101075617)) (lf 11732417495893935570990) (lf 12913288357382577635406) (lf 3408193)) (node (lf 1384489) (lf 56630687948871) (lf 130857387704486) (lf 3342701)) (node (lf 35737416622121) (lf 13758931085) (lf 2056419) (lf 13422362659))))) (node (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (lf 11215841098488869093392) (lf 5436465223) (lf 1728691)) (node (node (lf 1225005488064806924) (lf 12885778496) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 1116998273120764072) (lf 14564384969) (lf 3211535)) (node (node (lf 1335331) (lf 17047576702) (lf 1335331) (lf 1335331)) (lf 106115691372719) (lf 140202833862871) (lf 3547567)) (node (lf 1333122667527872550) (lf 127007486189767) (lf 57731273498665) (lf 3342703))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 1466419) (lf 8781650092566125265038) (lf 17114816731)) (node (node (lf 712711) (lf 1925187) (lf 712711) (lf 712711)) (lf 1548349) (lf 6376087579) (lf 3211559)) (node (lf 55528894341157) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3342667)) (node (lf 1433773) (lf 1477224663142154308) (lf 13429720636300764741676) (lf 3383707))) (node (node (node (lf 110510650499207) (lf 12080144436) (lf 110510650499207) (lf 110510650499207)) (lf 103915996995749) (lf 14027432081) (lf 139104999932092)) (node (node (lf 4093878299) (lf 139651399532616) (lf 4093878299) (lf 4093878299)) (lf 106115557187765) (lf 12839492372788972978204) (lf 3178801)) (node (lf 8412526040113757855906) (lf 581699) (lf 55531981545509) (lf 3293533)) (node (lf 11879686285) (lf 972891882211803272) (lf 13503584176538449985582) (lf 10469269532))) (node (node (node (lf 95118293049477) (lf 117659958689846) (lf 95118293049477) (lf 95118293049477)) (lf 104465954168998) (lf 14832836805) (lf 1148555359906676926)) (node (node (lf 104464343318670) (lf 126459138850916) (lf 104464343318670) (lf 104464343318670)) (lf 7084401006900703232156) (lf 139103053652125) (lf 3359035)) (node (lf 127005338443943) (lf 125907571875973) (lf 61029942616135) (lf 3506533)) (node (lf 4228243471) (lf 6241787981) (lf 130857723101360) (lf 11274616867)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 106114751783057) (lf 7449731143) (lf 16711876792)) (node (node (lf 6493974569610265067656) (lf 139650862661696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228341811) (lf 136903762043081) (lf 3277077)) (node (lf 811043) (lf 140200686117039) (lf 17114603743) (lf 3227975)) (node (lf 101716705222821) (lf 127007083520135) (lf 893035) (lf 3424627))) (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 11289668611578937106466) (lf 53331750395977) (lf 2072701)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 14967070875) (lf 3375401)) (node (lf 88255274414894044026257412) (lf 175926223011888) (lf 193520556802128) (lf 3277139)) (node (lf 1925295) (lf 114912455614661) (lf 15906676909) (lf 3539327))) (node (node (node (lf 110512261111941) (lf 123157382692916) (lf 110512261111941) (lf 110512261111941)) (lf 101167217918116) (lf 8265082710607389065360) (lf 69826438225983)) (node (node (lf 121506572230797) (lf 14362173526) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021045) (lf 16980353243) (lf 3375413)) (node (lf 1368103) (lf 1630403) (lf 13134550210374361710628) (lf 3318163)) (node (lf 15906218149) (lf 12175328519692063703106) (lf 17114718415) (lf 100066027552796))) (node (node (node (lf 918828892453732493) (lf 12214689846) (lf 918828892453732493) (lf 918828892453732493)) (lf 136901614297269) (lf 14765670596) (lf 3227907)) (node (node (lf 122058542678158) (lf 138553766936676) (lf 122058542678158) (lf 122058542678158)) (lf 35738356244535) (lf 69825498701915) (lf 3277117)) (node (lf 100617059360903) (lf 8412634141899923931268) (lf 13208364209916567371846) (lf 3424615)) (node (lf 12819226791) (lf 7315497029) (lf 1007715) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 11879686313) (lf 14966989007) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 14362894422) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685107379) (lf 136904298930377) (lf 3293463)) (node (lf 1859747) (lf 17114325179) (lf 140202699579599) (lf 3457353)) (node (lf 792726454291169416) (lf 127008023044231) (lf 1941739) (lf 3219847))) (node (node (node (lf 581639) (lf 126455112319016) (lf 581639) (lf 581639)) (lf 12550856883) (lf 123709085573321) (lf 1711436586065690684)) (node (node (lf 12550643867) (lf 117661166649416) (lf 12550643867) (lf 12550643867)) (lf 68723839311925) (lf 68725987057755) (lf 3506473)) (node (lf 99517145063557) (lf 7121298999747529801888) (lf 1013431976714698912) (lf 3424599)) (node (lf 3288703013) (lf 119311039013061) (lf 139104127590573) (lf 105562780467216))) (node (node (node (lf 900812294115631238) (lf 15772057652) (lf 900812294115631238) (lf 900812294115631238)) (lf 3691405351) (lf 1761491) (lf 1720444884026638398)) (node (node (lf 8117414157133615939724) (lf 139652339056726) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 16980386013) (lf 3506485)) (node (lf 56628540153895) (lf 55530505183301) (lf 125909316706469) (lf 3473761)) (node (lf 8707709976289488437388) (lf 1925325) (lf 140203773452463) (lf 109961632350236))) (node (node (node (lf 96216999387271) (lf 139650191573046) (lf 96216999387271) (lf 96216999387271)) (lf 106115288703145) (lf 1540282755446358086) (lf 3318163)) (node (node (lf 15100813469) (lf 16644882534) (lf 15100813469) (lf 15100813469)) (lf 69823350956079) (lf 69825364451415) (lf 3309887)) (node (lf 6715398561535624495238) (lf 56630687899719) (lf 127008828350631) (lf 3178861)) (node (lf 16040452239) (lf 15906513101) (lf 811059) (lf 548899)))) (node (node (node (node (lf 303109) (lf 16912769148) (lf 303109) (lf 303109)) (lf 12953460905) (lf 13893165199) (lf 8523833403)) (node (node (lf 434205) (lf 15302418532) (lf 434205) (lf 434205)) (lf 16845889723) (lf 6241869907) (lf 3391773)) (node (lf 55528357437477) (lf 17114325167) (lf 9371954918371161194702) (lf 3195211)) (node (lf 483373) (lf 8486466154191170060422) (lf 1941613) (lf 3441021))) (node (node (node (lf 13355835527) (lf 138549740404776) (lf 13355835527) (lf 13355835527)) (lf 3557187621) (lf 14027448465) (lf 139105067180221)) (node (node (lf 14698111123) (lf 13422649416) (lf 14698111123) (lf 14698111123)) (lf 68723570810925) (lf 53332555702301) (lf 3244331)) (node (lf 125906229502117) (lf 869299194036617376) (lf 6913040483) (lf 3359067)) (node (lf 7315234853) (lf 7969930299079227113608) (lf 69826438291535) (lf 126453501706256))) (node (node (node (lf 86321394720901) (lf 105565330604086) (lf 86321394720901) (lf 86321394720901)) (lf 105015777091751) (lf 14430134419) (lf 140204511707358)) (node (node (lf 14966595739) (lf 15772418144) (lf 14966595739) (lf 14966595739)) (lf 103915996946589) (lf 139103322218653) (lf 3424567)) (node (lf 88859811084653856798556166) (lf 13758963909) (lf 125909249589412) (lf 3375461)) (node (lf 7449485359) (lf 1794243) (lf 16040960177) (lf 126454307012636))) (node (node (node (lf 113811198697607) (lf 117660629778496) (lf 113811198697607) (lf 113811198697607)) (lf 864792845495992488) (lf 118761685926086) (lf 3514795)) (node (node (lf 106113677893777) (lf 2031851) (lf 106113677893777) (lf 106113677893777)) (lf 11732696719070832541742) (lf 123710025195735) (lf 3440961)) (node (lf 26940786663461) (lf 47834057990151) (lf 127008761233574) (lf 3211631)) (node (lf 35737416622097) (lf 15906611405) (lf 2056403) (lf 13423108168))))) (node (node (node (node (node (lf 1204357) (lf 15301640227) (lf 1204357) (lf 1204357)) (lf 11215908654132681342992) (lf 6376005711) (lf 137454121795762)) (node (node (lf 1225023080250851340) (lf 15772155968) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 1531963) (lf 16711885015) (lf 3457297)) (node (node (lf 303139) (lf 16913465468) (lf 303139) (lf 303139)) (lf 12953575607) (lf 15101321431) (lf 3178821)) (node (lf 1333122667527872548) (lf 113812943986823) (lf 57731273269289) (lf 3482023))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 3691421747) (lf 1712209) (lf 17114816699)) (node (node (lf 712759) (lf 1597547) (lf 712759) (lf 712759)) (lf 35738222026805) (lf 104576584825608357357961242) (lf 3227943)) (node (lf 55528894275589) (lf 1441187619047702576) (lf 193520556818524) (lf 3178833)) (node (lf 1532077) (lf 1477237857281687620) (lf 13429788191944845393964) (lf 3408255))) (node (node (node (lf 110512261111943) (lf 13087703092) (lf 110512261111943) (lf 110512261111943)) (lf 103916265447589) (lf 15101206729) (lf 1139548160517701820)) (node (node (lf 6241624093) (lf 123159664394326) (lf 6241624093) (lf 6241624093)) (lf 106115557187741) (lf 15101305051) (lf 3211569)) (node (lf 8412490009117514285188) (lf 680003) (lf 59930430971941) (lf 3342685)) (node (lf 15906250925) (lf 745549) (lf 17114718439) (lf 10940022812))) (node (node (node (lf 112710479093893) (lf 123157516910646) (lf 112710479093893) (lf 112710479093893)) (lf 104465887019174) (lf 120960776290500) (lf 3162371)) (node (node (lf 122056529363086) (lf 15301697636) (lf 122056529363086) (lf 122056529363086)) (lf 9298023808194401697964) (lf 9298167940976811278492) (lf 3391803)) (node (lf 100616656707719) (lf 15369609413) (lf 61029942616103) (lf 3539301)) (node (lf 7449600047) (lf 7315529805) (lf 130857723101360) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 876579) (lf 1335431) (lf 1335431)) (lf 12953460911) (lf 7449862223) (lf 16711876792)) (node (node (lf 7674566190327676371080) (lf 13422362691) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228341787) (lf 15101272265) (lf 3293461)) (node (lf 1351843) (lf 17114341567) (lf 140202699612375) (lf 3375433)) (node (lf 101716168319113) (lf 127008023109831) (lf 909419) (lf 3252619))) (node (node (node (lf 882795696314450053) (lf 117659019165736) (lf 882795696314450053) (lf 882795696314450053)) (lf 12282405043) (lf 53331750395921) (lf 68727732019293)) (node (node (lf 155035032059931) (lf 16913031292) (lf 155035032059931) (lf 155035032059931)) (lf 68723570860061) (lf 16846119067) (lf 3408169)) (node (lf 99517413531813) (lf 106115691421873) (lf 1013431976714764496) (lf 3342675)) (node (lf 1532067) (lf 110514274869385) (lf 16980484301) (lf 92368640737296))) (node (node (node (lf 110512261177481) (lf 125356405981236) (lf 110512261177481) (lf 110512261177481)) (lf 103366241173668) (lf 1728595) (lf 1720444884832075870)) (node (node (lf 121508719730843) (lf 15772336214) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021021) (lf 14832853149) (lf 3391797)) (node (lf 30239724216359) (lf 1728707) (lf 13134568224772871192612) (lf 3375457)) (node (lf 12684992653) (lf 1695949) (lf 17114718383) (lf 105563585773596))) (node (node (node (lf 918828892453707908) (lf 15772074038) (lf 918828892453707908) (lf 918828892453707908)) (lf 106115288719529) (lf 14765719748) (lf 3252619)) (node (node (lf 122058542629006) (lf 139653278580836) (lf 122058542629006) (lf 122058542629006)) (lf 69823350956091) (lf 53332690001999) (lf 3162431)) (node (lf 127005875364007) (lf 1630279) (lf 13208364209916567371814) (lf 3457383)) (node (lf 11745419407) (lf 7315628109) (lf 1007699) (lf 12215148598)))) (node (node (node (node (lf 873787397950718084) (lf 2031651) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751766673) (lf 16040730831) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685107355) (lf 1117015867454570696) (lf 3244315)) (node (lf 1351717) (lf 12819292335) (lf 14967038159) (lf 3490121)) (node (lf 828759099802173576) (lf 8486466157489772093634) (lf 1958123) (lf 3375485))) (node (node (node (lf 11208302727) (lf 11275165736) (lf 11208302727) (lf 11208302727)) (lf 12282388627) (lf 14027448521) (lf 1711436586065559612)) (node (node (lf 14698127515) (lf 123158724870216) (lf 14698127515) (lf 14698127515)) (lf 35738221912093) (lf 53332555816989) (lf 3522857)) (node (lf 125906229469349) (lf 869299194305118384) (lf 1013431976446263456) (lf 3473751)) (node (lf 4094042157) (lf 119310502109321) (lf 130307497500845) (lf 117657408552976))) (node (node (node (lf 900812294115631236) (lf 16644472884) (lf 900812294115631236) (lf 900812294115631236)) (lf 4228309031) (lf 1794259) (lf 14093884496544365527102)) (node (node (lf 990895282651873420) (lf 125359358771296) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115557073053) (lf 15101304989) (lf 3522869)) (node (lf 56627600613383) (lf 55530236715013) (lf 130307497435301) (lf 3490145)) (node (lf 1433647) (lf 1695939) (lf 140203773255855) (lf 117658213859356))) (node (node (node (lf 11745239183) (lf 12885450816) (lf 11745239183) (lf 11745239183)) (lf 136902151184565) (lf 122610110881991) (lf 3326211)) (node (node (lf 12953329809) (lf 138553901154406) (lf 12953329809) (lf 12953329809)) (lf 69823216705591) (lf 69825364418639) (lf 3350935)) (node (lf 8486285992611741450374) (lf 47833655336967) (lf 131407143297191) (lf 3244397)) (node (lf 8781505959783715618958) (lf 14832738501) (lf 679987) (lf 1335363)))) (node (node (node (node (lf 565253) (lf 17046683683) (lf 565253) (lf 565253)) (lf 11879653521) (lf 16040845519) (lf 17114833147)) (node (node (lf 434181) (lf 15435874371) (lf 434181) (lf 434181)) (lf 12550824091) (lf 8255152219) (lf 3522845)) (node (lf 29139809902597) (lf 9371810785588751548590) (lf 1843297) (lf 3244363)) (node (lf 483375) (lf 8486466157489704943750) (lf 68726792429645) (lf 3506557))) (node (node (node (lf 13356032135) (lf 139649252048936) (lf 13356032135) (lf 13356032135)) (lf 4094074917) (lf 123709085556937) (lf 139105067049149)) (node (node (lf 14698373275) (lf 15772221512) (lf 14698373275) (lf 14698373275)) (lf 68723570810909) (lf 68725987057693) (lf 3260715)) (node (lf 125905692565637) (lf 869298094524989600) (lf 15504023779) (lf 3391835)) (node (lf 7315365933) (lf 936859236700815496) (lf 69826438291503) (lf 16644177936))) (node (node (node (lf 112709673787525) (lf 12214362166) (lf 112709673787525) (lf 112709673787525)) (lf 855785096552530086) (lf 14698569875) (lf 140204511707326)) (node (node (lf 12819112079) (lf 16644833376) (lf 12819112079) (lf 12819112079)) (lf 139100905971885) (lf 16980353229) (lf 3473719)) (node (lf 88859811120685952352403462) (lf 125907840344261) (lf 1062975421309026468) (lf 3391845)) (node (lf 4228243495) (lf 1053962173398220994) (lf 15906513073) (lf 16644276252))) (node (node (node (lf 13892968591) (lf 123158187999296) (lf 13892968591) (lf 13892968591)) (lf 1116998273120780468) (lf 122060287959238) (lf 3547567)) (node (node (lf 123708011454621) (lf 16912449643) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405495) (lf 140202833862875) (lf 3473729)) (node (lf 1333091880732508196) (lf 56630687883271) (lf 130857387475110) (lf 3244399)) (node (lf 35737416605737) (lf 14832738445) (lf 2056371) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11d2486c37508e9 0x1d4a487c37b09de 0xb7412849118f22 0x8bc13049138276) (w 0x245e09a8250922b 0x6c248cc6150ca5 0x194a181c303061a 0x1e6c3af430d8bde)) (q (w 0x1ae1fd806a8ebf 0x1cc248dc51508f1 0x247e387891d8f4a 0x1e62490c7a50db1) (w 0x24963a889238f36 0x24a629389278c66 0x35a495c59f0976 0x962496c3fb07ee))) (q (q (w 0x4ac0d182f9029e 0x19a433786a10d7a 0x4ae00186670cda 0x15ea497c1f50101) (w 0x17f432e49318c06 0x24d622b84689267 0x190449bc5fd08d1 0x24ee30f86409273)) (q (w 0x1e5c49ec7a50f45 0x140c1c1847e927f 0x250e1b1846a9283 0xc06180830b0361) (w 0x21224a2c53d0ad9 0x21ea4a3c8570926 0x1a724a4c8890926 0x191234ec7510f36)))) (q (q (q (w 0x3ec444494b8c3e 0x1e6c37d494d91be 0x25463ca871c929f 0x254e3d187a50e9d) (w 0x1e242fc49558a56 0x1e4436847898d02 0x146418786608da3 0x256618d826492af)) (q (w 0x9824adc5f30a99 0x1d643ab495d8636 0x1b3a4b0c70112bf 0x257c2944963929e) (w 0x25961c4847c8a53 0x190a4b3c35d08cd 0xe2c23f49698c3e 0x25b6179865292d7))) (q (q (w 0x1be24b7c7a50df1 0x4bc0d849719242 0x128625080b092e7 0x9624bac2130361) (w 0x11ba0f0c1e503c2 0x87419f497786ba 0x25ee36c825892f3 0x17c4114864f05f9)) (q (w 0x25fe2d4864892fb 0x190a33ac6750d29 0x25c419546958bfe 0x1b043a687229303) (w 0x92a4c1c1a3079a 0xe2c00b49858466 0x262616a8644930f 0x1b0a4c5c2a50c89))))) (q (q (q (q (w 0x11a2361c1a30cf2 0xc3423a498d88aa 0x26462fa854c931f 0x6c24c9c2e10c89) (w 0x1e3c34849958c46 0x265e27184688d23 0x266626784e107bd 0x14ac4cdc9610655)) (q (w 0xf041f883c2933b 0x267e0e081b08783 0x5a4d0c79b0d9d 0x1922455c8191156) (w 0x9924d1c4e50b5e 0xc4c0d849a582c2 0x25be4b787a28627 0x182a4d3c9630659))) (q (q (w 0xd344c349a984f2 0x26ae2ce8648930f 0x1d744d6c7a50ed1 0x26c630d8652935f) (w 0x12c24d9c5a90bc1 0x136429749b58c42 0x1b0636081a2936f 0x44408982630fdd)) (q (w 0x26ee0e685e29373 0xca24dec21d032d 0x1b443ce497192e2 0x26664cc8468937f) (w 0x18da4e0c7910f39 0x12fc31b49c3937e 0xf14012824e938b 0x11bc26f83f305d2)))) (q (q (q (w 0x11641ef801706ba 0x181a4e3c60508ae 0xf7c11989c98956 0x11a41b1835d002e) (w 0x25da4e3c9c708d6 0x115c1ef89cb89c2 0x273e0fc832c939b 0xca24e8c2f304b1)) (q (w 0x25c412c49d38df2 0x253c3cc49d585e6 0x1aba4a7c3290f33 0x1bf2367c6cf0f36) (w 0x14724ebc6b10f22 0xd842ae49d9895a 0x2776314860693b7 0x6ac4e389cd1331))) (q (q (w 0x9024ccc175034a 0x270e15f84bf1386 0x9dc13c826d1331 0x2666249860f0222) (w 0x3ba4e3c4930c11 0x25443be49cd84ba 0x263a4efc5c3079a 0x19ec33e87a90e72)) (q (w 0x13c412c86dd0dc2 0x1e4439a467b85e6 0x25b423a87a90cfb 0x13c433d85f10bee) (w 0x1b863c887128cf7 0x1cd61d487138ea6 0x187c32e498f8a56 0x1ea43c886dc93c3)))))) (q (q (q (q (q (w 0x278e32982590dbb 0x19b24f2c1e90bd1 0xc35e89e78f1e 0x27ae16f81b093d3) (w 0x27aa4f6c7910d61 0x279c38f49eb859a 0x18d24f3c3cd0006 0xa8431549ef8b3a)) (q (w 0x27c62ff86648c57 0x14b44f9c9250c6d 0x25ce4b9824c93eb 0x152a4fbc2270481) (w 0xa9431a49f98bda 0x27f6117824c93f7 0x12c24ffc4f108e9 0x6c2500c0b709a2))) (q (q (w 0xbcc1954a038462 0x281e1138258940b 0xb3e16782e30361 0x194a504c1210a99) (w 0x19e433b4a0b92a6 0x19e611980988cef 0x92c18881c90361 0x28361178915049a)) (q (w 0x1ce2507c2350c0d 0x8d40d847398eb2 0x284e3a785269423 0x11d450ac7310d02) (w 0x286621385e8942f 0x14b250dc6150c6d 0xbfc19c4925924a 0x287e1d885e8943b)))) (q (q (q (w 0x149c510c9610651 0x28962d585589447 0xca2513c94f0c6d 0x16cc1ef496392c6) (w 0xd342f485e30826 0x149a515c18b1453 0x71c2f049f393e6 0x28be0d88a2d8bd2)) (q (w 0x16e2518c4870c11 0x182a519c5e1145a 0x166c31281b11456 0x28ae01f811102ea) (w 0x182a51aca1f0c11 0x10641cc8a350316 0x5d418a8a2b0cba 0xfc088834d03da))) (q (q (w 0x62c0ba4a2b88e2 0x182c50f8a3783d2 0x198c20c83990c12 0xfc088834d1456) (w 0xec42f04a2b88e2 0x6c43048a35038e 0x10642cd86270732 0x28d61a686630cbe)) (q (w 0x5bc51a825d0c15 0xfc08884711456 0x189c0d84a2b8aee 0x28b432e81e9146b) (w 0xe6420984190bd2 0x182451888cf0926 0xfc088834d1456 0x1e6431a4a2b8aee))))) (q (q (q (q (w 0xad451dc32d1473 0x9b443e884b147b 0x62c2ce817504e2 0x4442f485e103f2) (w 0x89c15a89d4947f 0x279430a8a3e9483 0x235424983990826 0x18242bb803f069a)) (q (w 0x290e20985e8947f 0x7a4522ca1f0732 0x4441a6827102ea 0xd345224a47807e) (w 0x4440ba81e9148b 0x2743e74a49807e 0x6c407780b51497 0x10742098419145a))) (q (q (w 0x221c42184930732 0x28ba526c609069a 0x273c2f44a2f816a 0x12fc51787cb056a) (w 0x273e37c874f0a4e 0x11d4227862b0c0d 0x3bc4e786810e62 0xf641ed84130832)) (q (w 0xdbc1a683a10732 0x167451d462b8c5a 0x17a4398c5e103f2 0x287a4e7c5770826) (w 0x273c1cc83b10e62 0xfc1a68947056a 0x107431543b18aee 0x29341d883a10732)))) (q (q (q (w 0x5bc12e825b04da 0xd3430a84f11492 0x291c2ba803f0222 0xec62bb8609147e) (w 0x9b43f1809d10b5 0x7a40d88175016a 0x241408885e9145a 0x1cc63ac87168c57)) (q (w 0x27340ba49cf8d6a 0x10642f4862b03d2 0x124c1cc841d0826 0xfc088834d0762) (w 0x29121d8c6090aee 0x15dc01f83b10316 0xec65158a310c12 0xcfc19e82d70601))) (q (q (w 0xec4305462b81e6 0x19bc33680028763 0x25ee340897a939b 0x98250fc44d0bc1) (w 0x9c43054a2f860e 0x28fe25780989477 0x178c2f483f50b71 0x291e2c483a68b73)) (q (w 0x2772526c0b501d1 0x1b0c3c24a4f88b6 0x294e117824894a3 0x1ada358c9110d61) (w 0x19fc37146b78cfe 0x245c11980168dc7 0x2d406a49118496 0x19fe33f86d6922f))))))) (q (q (q (q (q (q (w 0x27f236bc9e90345 0x1c4c29649e984da 0x1af635e81a294ab 0x152252bc5f504b1) (w 0x1c7c1e64a598bda 0x296e16281b08e3f 0x297616e82cb0361 0x25ca52fc2791222)) (q (w 0xa662cd85ff0532 0x25ce29687130745 0x6c40ba8623141d 0x17a451681e90316) (w 0x2dc2584a0f8222 0x298e312851314c3 0x1c42532c5a90ab5 0x1d7c3574a678ebe))) (q (q (w 0x29ae012805294d3 0x182a536c1c90495 0x26044e84a6f84f6 0x1e1c38a498185e6) (w 0x27442f8896c8e2b 0x1a0634086d90f46 0x294a538c52b0e9e 0x9b448a4a7384da)) (q (w 0x29de2da855a94eb 0xa53cc5f10ca5 0x182a333c6690cce 0x1e1c359466984da) (w 0x29ee18d86648d67 0x199251ac59b1469 0x5d253ec6250a26 0xa52fc11114be)))) (q (q (q (w 0x19b6337866d0146 0x19be2788a1513fd 0x28da50ac61f0cbd 0x9c44324a378222) (w 0x121c5244a7f90fa 0x2a0624983989493 0x290c5188a83869a 0x5940b78a48950b)) (q (w 0xb92524c6090aee 0x1904167829703a2 0x2a1e30384610c8a 0x79c2e182ef14a1) (w 0x1822528c64f0ca6 0x3ba522c471148a 0x283e50785fd150e 0x4440ba825d04b6))) (q (q (w 0xf6c20e84130832 0xfc238834d0732 0x9b430485750926 0xfc0888a4902ea) (w 0x283a543c5770c16 0x283e20e84130832 0xfc543818b1489 0x2a12522c60b0aee)) (q (w 0x18242bb803f0316 0x233c5074a878c16 0x97412d84871506 0x2914543817504da) (w 0x15dc01f81111492 0x283e30586090aea 0x9c451b8a850c11 0x15dc01f860b141e))))) (q (q (q (q (w 0x29160638526941f 0x362524c4b308d1 0xe144cc4a8381e2 0x26662ba803f069a) (w 0x5a542c4930c1d 0x1814119846d004e 0x4bc0e1824d0332 0x116400b4a879222)) (q (w 0x280c1268607026a 0xf6c52f84e7150e 0x124c1cc83cf07b2 0x24443078299090e) (w 0x15d40b4816504f2 0xa661a68111007e 0x290a2bac36b0ab9 0xfc1a683990aee))) (q (q (w 0x6b44cc8a3103d2 0x6c41498a749223 0x121c249839907b6 0x27a4307824b0392) (w 0x24440ba826d045e 0x44428f834d0532 0x289a14cca0f007e 0x60a488c61505e6)) (q (w 0x281a4ccc1210b12 0x29c439497192e2 0x34a521c8d31407 0x1840494a5f8166) (w 0x2a262f88636950f 0x11ba545c21b0125 0x13c441f4a8d86d6 0x8dc3034a8f905e)))) (q (q (q (w 0x2cc04c4a9188b2 0x2a5618a86649527 0x3b4078809d0fc1 0x9742f48a2d0446) (w 0x290c139816f04e2 0xe3c1d8860b10b2 0x15dc20c8413083a 0x2a0212ec299141e)) (q (w 0xa661a686091462 0x14b212ec03f04ba 0x1e9435643b192c2 0x34a36cc6d9141f) (w 0x258c1204a43816e 0x2a0622a847a92c7 0xa7e150829f0c0d 0x1d6421887570a59))) (q (q (w 0xf344a887488543 0xb9a3abc4fb0e93 0x189c54a4951852e 0x2060f78080952b) (w 0x296a54bc2030659 0x7241744a5b85a2 0x2a6e24a86089533 0x238c54ec4910c11)) (q (w 0x28ae12e8a2b153f 0xcb2550c35308dd 0x1e943ae4aa38576 0x2a9e2fa854a954b) (w 0x2aa62f483f50bc5 0x195a555c4870c1d 0x296a32bc56d0bda 0x2ab619e8339041a)))))) (q (q (q (q (q (w 0x252557c20f0679 0x2a943d14ab180ee 0x2a963c887a88f47 0x15f2559c4910c19) (w 0x27043b04ab58a7e 0x2ade28184789383 0x6c255cc45d08f9 0x6c2163c2c705ae)) (q (w 0x86419f4abb8432 0x2afe24a860e957b 0xe9a560c03f04c5 0x72c06c4ac394ce) (w 0x16f42df8982958b 0x2b262f98570958f 0x15ea565c91f074d 0xc141634acd8a7e))) (q (q (w 0x2872567c33d067e 0x86410781b1058e 0x83c52d4a1d959e 0x2af61688abc959f) (w 0x1d8221fc43f0a71 0x27042a547618f22 0x2b462d0811d0c72 0x1db2569c59d0c85)) (q (w 0x8641804aa5954a 0x1dba56ac339067e 0x10ec29b476f8f0e 0x2b66283853695af) (w 0x2b6e21d85030a6d 0x98a3b4ca0f0ed1 0x1e1c3b14a0f829a 0x92c1498a988ec7)))) (q (q (q (w 0x7a419e4a99849a 0xb4452d830115bb 0xcfc10b830095bf 0x1dc0fb4ae18672) (w 0x2b7c180820d15c7 0x2b7e57082d114b6 0x2b9632285ff0495 0xcfc17f83051575)) (q (w 0x5bc12f4abb8672 0x2ba617f81b095cf 0x2a02575c0b50545 0x2d40694a818906) (w 0x2bbe2d4864295db 0x15f24cfc1eb133d 0x8c44cf4af18072 0x2bce19f824b04a2))) (q (q (w 0x1c5e3ac87170751 0x197257ac5fb0cbd 0x180c1264af78b8e 0x19de33b800295f3) (w 0x2b761828add04bd 0xcfc19e830514b5 0x2bf603b80ec95f7 0xc4a57fc0730129)) (q (w 0x7c412f43138632 0x24540f682629603 0x14f42b74b03845e 0x29b6536824c960b) (w 0x157a583c50508f5 0x1c143814b098b52 0x2c2e01480d88e07 0x2c361ba853d0ae1))))) (q (q (q (q (w 0x2452506cb031419 0x1e421249158612 0x2c4651a865e961f 0x9342358361028d) (w 0xdc01d808c9627 0x3ec180833c962b 0x1db63c8876c962f 0x2aba58cc4d508d1)) (q (w 0xb6416481b1060a 0x16ac1af8558955f 0xb6416481b09637 0x2c7e29f8578963b) (w 0x1f32590c6150ca1 0x28d2591c8730576 0x2c9633186610b9e 0x2aea593c2eb0cc1))) (q (q (w 0x1982567cafb159e 0x2bee51a81b1062a 0x2bcc2ff85950c85 0x2bce16a83390496) (w 0x2ca601481cb028d 0x1aa497c423125d 0xec040406b8056 0x2ca60878b288103)) (q (w 0x176211cc1130471 0xd341cf45d98b2e 0xe5e1a68396873f 0x15021cdc34d0735) (w 0xd341cc454186a2 0xdb61a5836c8733 0x5d24a0c4891281 0x4440bc41758222)))) (q (q (q (w 0x5de088817682f3 0x51a1cec34d0739 0x43c0a14147821e 0x52608781488287) (w 0x5120a5c10f0295 0x9a448a4145821e 0x267e087899e922b 0x16922d3c58d0b4d)) (q (w 0x4240ad45a58b1a 0x57e084815e82b7 0x8b20aec10902b9 0xd1c229422d8216) (w 0xd6e1a1835a88a7 0x4a21c0c3450701 0x163c2e24129820e 0xd661a183588b8b))) (q (q (w 0x4b22e1c58f0b85 0x160c586412d820e 0x28a60d48a28961b 0x2b1a570c0f715c1) (w 0x3dc56f4ac78b1e 0x25f6113897c95bf 0xa095c1070255 0x19ac00146738ce6)) (q (w 0xe33880028cd7 0x68a338c6b90345 0x1afc0d146b98d76 0x8b6365822c8347) (w 0xa4235dc6e50521 0x1ba414846bf8dce 0xa4637582908d97 0xf32372c71b0799)))))))) (q (q (q (q (q (q (q (w 0x1c841e646e78e3a 0x1bae39183cc8dd3 0x114a1e6c7250799 0x1cbc229471b8e5a) (w 0x1c7639e84a688a7 0x17e2253c73f094d 0x1e342fc47218f16 0x1aee3d286ba8bf3)) (q (w 0x1afa38ec7a50e39 0x1e6c25346bf8f36 0x1c863cd8720894f 0x17e2343c7870d0d) (w 0x1d6434445f98f22 0x1a7e382869e8d13 0xa42345c7050d15 0x1e4c37742918e0a))) (q (q (w 0x19c63c986708ddf 0x19aa372c7930dc9 0x1e5435c466b8f2a 0x1b9e3ca86e68d73) (w 0x1c32353c78f0d4d 0x1e3c11647058f1e 0xe3c08002845b 0x1ba20d1c7810345)) (q (w 0x1d3434746e98f02 0x1a663a686988d1f 0x1d12384c74d0e11 0x1d343a5470d8e9a) (w 0x19ce3a686728e47 0x1a6a375c74d0dd5 0x1bdc355469b8dee 0xf5e1eb80168d57)))) (q (q (q (w 0x5a1a7c34f002d 0x229c00b434b8696 0xd061a080168def 0x5a1a6c34d002d) (w 0xf4400b435186a2 0xf761ee801687a3 0x5a392c82b002d 0x224400b472d913a)) (q (w 0x1cf643c80168e5f 0x5a39fc8af002d 0x225400b47459166 0x1d3643080168e97) (w 0x5a3acc8a1002d 0x211c00b47819132 0x5e3e980168f0f 0xf7a00ac01507bd))) (q (q (w 0x2c1ef478b8ff2 0x4600883de8017 0x15021efc8150f15 0x204c37b4541822a) (w 0xd063fb83408def 0x1c921a8c11506a1 0x202439647258fce 0x1cbe3fe872e8e5b)) (q (w 0x1cfa39ec7f30e79 0x20843a2473f903a 0x1d2e400874a8e8b 0x1d623a6c7ef0e99) (w 0x20143c04759901a 0x1e1e3f587868f03 0xd3a00bc7c7002d 0x24cc2e680110016))))) (q (q (q (q (w 0x4842a8478b88b2 0x4844c882408f1b 0x22aa3c7c9a10ebe 0x23f40058011002a) (w 0x1e4e0b4857c8f23 0x92a3cac1d10c89 0x17fc3138a6d05d2 0x1e9618982608f37)) (q (w 0x16340dd83ed1305 0x21423e9c54b0a9a 0x14ba3fbc84906ea 0x1d8c2a547f98876) (w 0x138c32448138da6 0x20764d38240902b 0xce4106821715d1 0xc1419e482b867e))) (q (q (w 0x21861a9846c908f 0xcb243cc5bb0ca1 0x2ca406c4891854a 0x226652a83aa912b) (w 0x265244ec4e90901 0x71e3248645038e 0x22860a881570dad 0x92a453c61f0cc1)) (q (w 0x8340d848af8462 0x13b44d848b3842e 0x269e0aa8b04932b 0x6124d8c23115d5) (w 0x8ac36b4a5584ae 0x1b5e0c182590246 0x2ba608481070301 0x1884288845b1401)))) (q (q (q (w 0x117622e80989403 0x2952595c0b30466 0xc3494a558d6e 0x2cb601986938156) (w 0x2cbe3d980fd0f99 0x149a598c0a30ced 0x54c33b4b3392a6 0x2cd60c381850246)) (q (w 0x21c41178269145d 0x2cde2768526945f 0x61412a85450e41 0xc3c43a4255830e) (w 0x9a45294b39860e 0x2cf628787909677 0x2cfe50a88a7083e 0x19125a0c117049d))) (q (q (w 0x68c3764b438c46 0x2d040c342c38586 0xc34646ed93da 0x7405080a3168b) (w 0x2cda5a3c6b7030e 0xfec0374b37896e 0x61404d8b2c9693 0x3c43e74b2d8d6e)) (q (w 0x29541954b4b8f6a 0x15c25a7c703169b 0x2cd41e64b5182aa 0x2d5635b8b3496a7) (w 0x19125abc3f70f21 0x187c4b48b3f07fa 0x246e1c1891a87fb 0x1e4259fc4df12cd)))))) (q (q (q (q (q (w 0x11a25acc5170a22 0x11e41c18791099a 0x2d6e22a8b3f16b2 0x2c00880150e79) (w 0x2d7e2f8825896bb 0x241400580110e89 0x174025809696c3 0x2d960228afe96c7)) (q (w 0x9825b3c30f0675 0x152c4034b6984d2 0x11a25b5c107021a 0x2cc25b6c455090a) (w 0x12145ad4b318136 0x120426f8b5896df 0x23041d5835308da 0x7525b7c45516de))) (q (q (w 0xac1b6413b8276 0x2dc606c846d07f6 0x1d5a5b9c5930c65 0x18da5bac6370c2e) (w 0x2d944554b778c32 0x13843c84b6396c6 0x1214234891b099e 0x7743284b6588aa)) (q (w 0x77432a4b7983b6 0x184c43c4b7b83b6 0x2df62dd85e690f3 0x944127822f0505) (w 0x2e06019818296ff 0x3cc5b34b838d6e 0x1b943ba85a6970b 0x16340dd83e7170f)))) (q (q (q (w 0x6ec2c68b869713 0x7645af8b78970f 0x19c43624b5f83b6 0x15425c6c2071717) (w 0x21e42f34b8f803e 0x1b9439348798c86 0xe2423c47278866 0x2e4e0dd85a69723)) (q (w 0x7c1ac86770e15 0x9a41254b958686 0x121423d4b97845e 0xc5c5714b9988aa) (w 0x2e6e18d88a695c7 0x2e761a28343148d 0x1af25cfc5910a95 0x60a116c28d045a))) (q (q (w 0x16345b9428d8246 0x2e8629e872096e7 0x16845d1c1b70c75 0x2e9e1558b76974b) (w 0x167c1f18a590c65 0x2d165a280a094b3 0x15c25d4c11716fd 0x7645824bab806a)) (q (w 0x103c2b64bad83ba 0x19da5d8c40b175f 0xb545cb4bb38246 0x2eae0198baa976b) (w 0xd62364c9cd0d91 0xbac12c435987c6 0x2ee62e385e8976f 0x2e3a5ddc53d0a91))))) (q (q (q (q (w 0x10a438f4b8f8246 0xfac1f78550977b 0x164400f89e6977f 0x2e1c5b5854b0aa2) (w 0xc025c3cb83177e 0x17fc3224bbf8b62 0x1b0c3bd4bc1849e 0x193a5c9c58d1726)) (q (w 0x194a5e1c5930b1e 0x15225e2c2ef0c3a 0x11542364bc787de 0x2f2e2ce86409793) (w 0x57c35486750155 0x193a5e6c54d0a7a 0x13cc2958bcf8812 0x2e7e2c68b9e97a3))) (q (q (w 0x2f4e2d081b70c69 0x2da25eac2ef0651 0x10a41d44b69845e 0x2f66016834a97af) (w 0x2f3600f8bcd0305 0x2f6e12b86310651 0x2f4a5eec4310755 0x2dc25efc5a113f2)) (q (w 0xb844cb80f1090a 0x2d045c14be188aa 0x2f8e00e81829683 0x2e8a5f2c4e317c1) (w 0x171c3324ba38376 0x2fa61a98bc897cf 0x25925f5c123030d 0x2d124b2c455090a)))) (q (q (q (w 0x2fb657481850066 0x2bfa5f7c5c70afd 0x2ea40c34aff81ee 0x225644a8b7e9753) (w 0x2fb25ecc10f17b1 0x2fac5f64bf18d6e 0x5ec35b8ba897e7 0x2d764438b5c9753)) (q (w 0x2aa5fac4f30ca5 0x29540ef86bd0d22 0x2ba4381832b174e 0x1adc0c2803316e6) (w 0x2ba630e86508d23 0x2fde23583f709cd 0x25a25fcc5cd13c1 0x6c25fdc2df0b62))) (q (q (w 0x86c1088bfd915e 0x39c066809297ff 0x1cc0088517087a 0x1e421e8092819b) (w 0x17241c784249803 0x300e28b8079087a 0xcea602c0150699 0xc3c0798b250432)) (q (w 0x1bac3bc85a4980f 0x302e3c285c29813 0x2efe19d8bbf0bd5 0x2d1433b8b370799) (w 0x303e2e789ea981b 0x2f52608c94b13c2 0x7fc3604bd58556 0xbd44c14c1383f6))))))) (q (q (q (q (q (q (w 0x15ea60ac32b0572 0x2e1260bc5cb02de 0x443a54b8585a6 0x306646780150016) (w 0x306e1348307066d 0x7ec5a281171799 0x8ec5d48b4116fe 0x1c443af86b702f6)) (q (w 0x3c43df4bcd8e32 0x22545e683ab0862 0x23ac454881702f6 0xd4c438822f1112) (w 0x11a424288c11792 0x12cc25f87df08aa 0x1c4c1d54bcd91a2 0x3c457e47138a56))) (q (q (w 0xc6410187bf0a32 0x1bf44f68bf2983b 0x30744844bf3865a 0x12fc3ef88711112) (w 0x1c0c5ea4c1d91a2 0xeac4c18719183f 0x12d425d852109e6 0x1be449e86529843)) (q (w 0x260c1778bd51847 0x185461087130852 0x75c5f981ff183a 0x23045e682a514ba) (w 0x2f242348353090a 0x12ec25a87df08aa 0x206411d84b3097e 0x22a447e88fb102e)))) (q (q (q (w 0x2f3644488d111d6 0x2cac5b1c0f116c5 0x80c3df81f90892 0x226400f80a0983b) (w 0x8ec0618c1d1182 0x248c5d38c130d1e 0x205c47d852d0ea2 0x309617e83289843)) (q (w 0x1bcc61087df0576 0x1c0c4918ba70346 0x205c296875b0ea2 0x309e0ff81fb11f6) (w 0x2ca404b8b1514d5 0x1842d981d4962b 0x1e458a81b10f22 0x99c07680b500ee))) (q (q (w 0x126418d80f101d2 0x3074460842d0eae 0x23f447d881902f6 0x242411788d11152) (w 0x80c3df81f909d2 0x234258ac407084e 0x304a614c4e91732 0x32414784fb0e46)) (q (w 0x1e84381869f0652 0xf1c2cf83e90c76 0x1a4a147c2bb080e 0x18dc3d0809b1682) (w 0xaec14787570c2e 0x309c2038b150fbe 0x234445488fb102e 0xfa6438822f11d6))))) (q (q (q (q (w 0xcb45f582bb17d9 0x14b43ad87030d6e 0xbf227dc8a90476 0x2e6446042fd8de6) (w 0x2c5627488d10e47 0x1742d9821b0275 0x2d445587910362 0x3a4039807700f2)) (q (w 0xc6c078849901da 0x23ec40c87571656 0x242446888a911fa 0x21c427d840709d2) (w 0xcb437686fc8277 0x1efc09d87df0576 0x13ec58a842d0862 0x21c411788eb07d2))) (q (q (w 0x234461384fa8277 0xe9c2a285f887d3 0x8b40918693006a 0x99c194814d0306) (w 0xc6c38186b70dc2 0x185c31b87a10f3a 0x230421687570946 0x8ec0fd81ff1852)) (q (w 0x8bc45488fb102e 0x101c152890910e2 0x248c5ba44a387d2 0x2c54196842d0df6) (w 0xa941f484070946 0x23ac45488fb0276 0x1d6c3818c248277 0x2e9c0fd81a30de6)))) (q (q (q (w 0x23ec29387511246 0x2821f4c1ff102e 0xfa415d80ab0002 0x8ec609868f0cea) (w 0x248c5d388fb102e 0x2ae09d85270ea2 0x2ac19682b90d21 0x1d6c3a887031246)) (q (w 0x260a055c13b0a4e 0x1d6c1aa870317aa 0x13b4279852d1132 0x2e9c3cc8bd48277) (w 0x260c216813a87d3 0x205c0fd81ff0e46 0x13a41f488a911f6 0x61209dc4ed09e6))) (q (q (w 0x2fb2251c32b13ae 0x1d6c1ab86b7165a 0x286a27dc52d1132 0x1bf449186ed054a) (w 0x305419645f98df6 0x2c5427d842d0bf2 0x8ec27984ed0276 0x234445488fb102e)) (q (w 0x4ee1f48871045e 0x24f434883231231 0x1d443a782b91246 0x4ec29389f30eb6) (w 0x23ac5e680ab0c2a 0x2f6c0c140ab9112 0x28c5a28123171e 0x1c4438186b70ebe)))))) (q (q (q (q (q (w 0x23041a983ab0e32 0x14843ef8b651792 0x205c11d84b3097e 0x26c339413b9152) (w 0x2e9c2fccc130647 0x19d63a889230146 0x1e84176822b0521 0x129439486370d72)) (q (w 0xa3c3ab84330c2e 0xaec33a852d080e 0x205c4608c1d0fbe 0x80c46888a911f6) (w 0x1f7a147c1ff03f6 0x205c2968c210cea 0x2732148c8a911f6 0x95e12b86bd051a))) (q (q (w 0x1adc19480a305da 0xa3631b87a10e06 0x3345948a6b012d 0x3c444a8b7f09c2) (w 0xa9415d87df094b 0x1d5c24c8617051a 0xa442138407085a 0x7fc3df828f0742)) (q (w 0x205c0fc820303f6 0x5ec45488fd11f6 0x222405589090276 0x1f7a147c8eb11a2) (w 0x2d3c3ad468f96ca 0x248c52c8b748d23 0x101c19686fb0ebe 0x1bb415d868e8ddb)))) (q (q (q (w 0x23ec46086910a5a 0x2344484813b1152 0x1a46348852c8d1f 0x1bce0a782f10945) (w 0x1d5c24c8bff0949 0x1efc15282bb0fbe 0x101c21684310dda 0x1a3c1d08691084e)) (q (w 0x23ec40c813b051e 0x23ac46888a911fa 0x2ac12982831112 0x1aea09dc90902f6) (w 0x8ac19486f90162 0xa3e155861905da 0x1bcc5f982b90d81 0xf3434d828f1826))) (q (q (w 0xd4c38984290dd6 0x1f7c5b28bc91182 0x12cc25f84bb096a 0x22a447d88170476) (w 0x7c4ad84a6894b 0x185c4e680af0246 0x307446084290dd6 0x1af452c86990fbe)) (q (w 0x7fc1488c130cea 0x22a447d881703f6 0x248c5d380a30ebe 0x2d3425285270ea2) (w 0x1294293875b0e06 0x234447589090276 0x2d5209dc0ab1112 0x1a6c38c828f1826))))) (q (q (q (q (w 0x148437583cd0756 0x12d425d84bf09e6 0x1bac5ea8c12851f 0x1eb42148703168e) (w 0xa3c148c96d0e26 0x2f2424283531182 0x12ec25a845508d2 0x205c11d84b3097e)) (q (w 0x129630a88a911f6 0x1d840518b8f1399 0x260c2cf86330f3a 0x129e0fd81ff0d7a) (w 0x18cc59a859f0799 0x1bec37e892313da 0x13cc27684a70656 0xfa61f482f30c2a))) (q (q (w 0x129e1f48b3312d9 0x2ac09d8615094a 0x23ac45488fb102e 0x2db2055c88911a2) (w 0x17ec332413b8966 0x16244b288c0894b 0x2344055858511ea 0x29b458940ab91d6)) (q (w 0x11f2347c9430466 0xe0c5ab46bb8716 0x2ae4234846b095a 0x11ec35d88ab0132) (w 0x12b622a8943045e 0xe2c376c45508f9 0x2fec18986608e47 0x1c0c19447298c3e)))) (q (q (q (w 0x1c6417782a90ec3 0xdbc25e83a91306 0x11545f084810fbe 0x12cc45488fb102e) (w 0xb84078889492b7 0x256c3df48958fbe 0x222410181fb03fe 0x256e46088eb0b12)) (q (w 0x224638188911751 0xdbc535c4550901 0x256c44887190752 0x230447585890a42) (w 0x13b4279888909d2 0x1cd639a852c92b7 0x19dc29e81570ae1 0x1e441c788f50136))) (q (q (w 0xd4c5e484df099a 0x1bf44d686e1074e 0x1f7c15483290df2 0xf344c182ef17ca) (w 0x12041b78735085a 0x22a447d881708aa 0x7fc0fd88eb0b12 0x1b0255cc2030f7e)) (q (w 0xcb417782f5056e 0xcc6064b138656 0x2c4c37e89ed030a 0xe9c5f283570fbe) (w 0x1c643ad87bf0dd6 0x22441b78431085a 0x115455c848109f6 0x242427984ed12b6))))))))) (q (q (q (q (q (q (q (q (w 0x206411d84e90e52 0x22a447e88fb102e 0x162405589071112 0x234443888c111d6) (w 0x285460783fc89f7 0x23f440c8bfb0626 0x308c1944729920e 0x131455cc2a912b7)) (q (w 0x260c3a082ef0c3a 0x5340c14b158dca 0x2d3635b8267165b 0x12dc5abcbe50fbd) (w 0xf942148b1516eb 0x2e3e5f4871296ff 0x22a447d881716fe 0x12cc4758589120e))) (q (q (w 0x7ec0ff82030f7e 0x222446087291212 0x61401989e696ff 0x2c4c37e89ed17d6) (w 0x1b943758741098a 0x205c5ba89e78b12 0x23ac48388a911f6 0xf9421884290f7e)) (q (w 0x2dfc448875b0a56 0x242446088eb0b12 0x1a4a589c8890e52 0x226439a8357006a) (w 0x2f144c14b7f8b12 0x15142b888f49733 0xd44f583a702de 0x1a4c0a68b831682)))) (q (q (q (w 0x205c40c82eb04ce 0x8bc2c488a911fa 0x31438e454590e2 0x26c2a2830d0652) (w 0x186c49e89ad0e06 0x10a42168b9916ae 0x7ec0ff87bf16fe 0x224449e86e10406)) (q (w 0x149c3ad874f0ea6 0x13ec39489091626 0x22a447d881710e2 0x2ac483888911a2) (w 0x31646088eb0b12 0x190227dc9eb17f9 0x1e442d785e707e6 0x197c287851503d6))) (q (q (w 0x2fec27d85cf13c2 0x241c47e88190c3e 0x12f459883cc89f7 0x80c3df88950a8b) (w 0x22a447d881702f6 0x279a394c4b31112 0x224438c83ab07d6 0x23ec40b85210e52)) (q (w 0x23ac2c489071152 0x1ca627684f31112 0xd5c1aa866d0e3d 0x2d5a44ac5891132) (w 0x205c10187bf1662 0x2c4e45488fb079a 0xcac37e89ed1669 0x225421683cd1626))))) (q (q (q (q (w 0x205c27984ed0e52 0x162448388a911f6 0x1ca644482f311d6 0x2dd40ff81fb1629) (w 0x23ec40b82030f7e 0x13ec48489071152 0x26544f68b529627 0x224419587ad0dfa)) (q (w 0x2e3c1f284291626 0x22a447d88170966 0x222417988eb0b12 0xa0c27d89090e52) (w 0xb0a589c17b04a6 0x7fc4b6861d0bf2 0x24f419480a303f6 0x1d6c3a787031122))) (q (q (w 0xbcc3948b130a4e 0x94c14184fb1212 0x8ec4608589018a 0x22a447d881702f6) (w 0x2ac44488d111d6 0x31624284ac8157 0x1952256c93d0ca9 0x1e4227dc32b12de)) (q (w 0x191a272c4e509a2 0x31443845f98c46 0x22aa062c0ab11a2 0x121434789430d76) (w 0xa0c40c817b08aa 0x234405580c504a6 0x2d6423f40ab82f6 0x12fc5c287de818b)))) (q (q (q (w 0x109c4af852c8d1f 0x16cc4d385eb0ee2 0x171c312879111ea 0x198459285bb0b9a) (w 0x162440c830f0cc6 0x7e447584e91182 0x242448a88710d1e 0xc0c592472983f2)) (q (w 0x2c4e3b481849123 0x171c47a8155134e 0xc3c3314b158b76 0x16243948b15166b) (w 0x245443888c111d6 0x1ca6055890909d2 0x22443948bfb120d 0x242447e881909d2))) (q (q (w 0x13845b847298156 0x1dc25a0c2d301fa 0x1efc4d384310a52 0x171c19d88f501ee) (w 0x224433182d10b76 0x7e43478519061e 0x23ac2c488fd1032 0x14a648a88711182)) (q (w 0x86410783031621 0x2c5428c8b348d1f 0x230447585890a52 0xff2294c91510e2) (w 0x241c16a8bfb0606 0x206448487290a52 0xff605588d111fa 0x115416980f316e1)))))) (q (q (q (q (q (w 0x14a625984bf0fbe 0x60a394c357074d 0x14f40aa854d14d2 0x2c561d383811623) (w 0x6445584cf0199 0xb4c5958b4116e2 0x2cc43ef8b4508aa 0xf3411080f70146)) (q (w 0x2254218842d0f7e 0x13cc2768a2f0a52 0x23f447d88170476 0x23ac05588d11152) (w 0x2e5a294c3fd1182 0x12fc3ef8b3185a6 0x98c08b8b2c966b 0x1d6c15286b704a2))) (q (q (w 0x9a459a852713e6 0x3f43df4b2d845e 0x2e3c1698b710862 0x12cc25f87df08aa) (w 0xbdc12b4b359182 0x193c48c85a103ce 0x248c49e80a30c66 0x1d6c3a8874f0d6e)) (q (w 0x2cb44388b350a4e 0x23ec40b86150a52 0x162405588d11152 0x95e1fe88c111d6) (w 0xcec07985450fbd 0x188c18081b1041e 0x12cc32486450b62 0x23f447d88171032)))) (q (q (q (w 0x13cc44a45299152 0x1da40c1454589da 0x23ec40b8544965b 0x13b451785291152) (w 0x241c16a83fd09e6 0x23ac05588c104ae 0x2d0607b8bbe966b 0x2cd421384310f7e)) (q (w 0x230447e881903f2 0x2ac12b890705aa 0x23ec40b8894966b 0x13cc46088eb1152) (w 0x1eb443c489589da 0xbac1808b550b62 0xf3411080f70676 0x109c218842d0f7e))) (q (q (w 0x28bc2948b35112a 0x205c40c84f309da 0x162445488fd11f6 0xb541fe88eb1182) (w 0xff60558257120e 0xcec25b80f30fbd 0x1e4420183010a52 0x6c410786210b5e)) (q (w 0x191431186490b62 0x14a640c88fd0966 0x2dba43cc1550305 0x1d4c37083a906de) (w 0x2d02292c5890a4a 0x109c21887bf0442 0x2ed443885290a4a 0x95c48382d507fa))))) (q (q (q (q (w 0x23ac47e88191182 0x2df212bc0ab11a2 0x3dc19d43fd8b3a 0x259447a45258442) (w 0x225661482568a53 0x2e4259ac1bb0a95 0x193a5a0c48508aa 0x2d0447a4b538b76)) (q (w 0xdbc23f4b578b0a 0x2dbe3a789ad0ae2 0x5545b7813b0a4d 0x12145a088f50a7a) (w 0x15e40f881b08277 0x16c42fd86230afa 0x23425b7c6490c8a 0x23ac5178b570276))) (q (q (w 0x225412b80ab11a2 0x10dc22087908157 0x12141ae846a8277 0x95c0558b5908aa) (w 0xfdc1b640ab91a2 0x23a12bc46908d6 0x1e421e84e701e2 0x253c50d489587b2)) (q (w 0x2d5e3118642929f 0x2aa599cb331231 0x172c2bf4b759462 0x2dfe30a89f296fb) (w 0xdb25c1c01117b1 0xfdc2344b858016 0x15ea5c8c46b170a 0x2e5e2e3865d0bf6)))) (q (q (q (w 0x97432e85fb0af1 0x1dca5cbcb970b8e 0x2c145d4c2590dc6 0x197430385bb044a) (w 0x2f1618e8b24977f 0x289a5e6c2dd14ba 0xca2513c4bf0576 0x13b43754a399472)) (q (w 0xa3c1f44bdb89e6 0x2ecc0c1428f8b12 0x1bca1f4c6b70146 0x13b438f46f383f6) (w 0x304c12a4bb389e6 0x1e9c2fb822b0d6e 0x186c4ca89e30f5a 0x2ecc53884290e3e))) (q (q (w 0xd5c1aa866d0ce6 0x95617980a30b12 0x1b8c35b81ff0dad 0xeac25e8719168e) (w 0x1624379842d0a8a 0x2f8612a82f30146 0xfa409187191629 0x2ecc1e687050cda)) (q (w 0x162427984ed17c2 0x1b5a1f4c2550146 0x1adc3af854d023a 0x1eb43d385f50dc6) (w 0x260a36bc65313c6 0x186c4ea8981036e 0x10b436b85f10c3a 0x9541f48a710852))))))) (q (q (q (q (q (q (w 0x162437982f30146 0xca45228b4487d3 0x1eb43d5870312be 0x1034214898e8daf) (w 0x1b5c4ca86550e3e 0xd5c1aa866d1766 0x304a36bc2f30b12 0x1c3c5aa893d15d2)) (q (w 0x170c1c08a470e32 0x2ecc1e687830e0a 0x13cc179858917b6 0x5f45c3438189da) (w 0x1c643888b470ebe 0x10b42a283ab097a 0x1bcc27984ed0702 0x54c36b81550b12))) (q (q (w 0x2cdc161438187d2 0x1eac143895f1306 0x16ec2e586550362 0x7e42f585e90b62) (w 0xa1e194832b036e 0x15322a2c97b0d59 0x545b0470594d2 0xe3c2bf4783920a)) (q (w 0x12b43a7497b8b92 0x2606243846a895b 0x121c2344a4588aa 0x29c62598a6988aa) (w 0x149a574c7ad0ca9 0x2c4c2b84b1592c2 0x2c4e2c2853d02aa 0x19925a3c4b30a4d)))) (q (q (q (w 0x7cc52d4b558836 0x3dc5708adf155a 0x2b7e217852c955b 0x6c25b0c4bf0a4d) (w 0x9225c3c219041e 0x182a5f0c113021e 0xdbc2404be584ee 0x129e30a84a697db)) (q (w 0xe2e1c1838b1809 0x250a5f9c2110125 0x184c3194bfd88aa 0x1e663cc832c97ff) (w 0x30161c1851708f1 0x15f42bc81f102e9 0x15062cc8540981b 0x1822569c2a515a5))) (q (q (w 0x254c327448d891a 0x185432749538a4e 0x6c418a865e981f 0x305610d8211146a) (w 0xd5c3ad84bf17e1 0x1624389852b0d22 0x285418e822297e3 0x10c45f888d317f6)) (q (w 0x2aa40fc8c150f6e 0x13a428d85131832 0x5ec11d8b970b8e 0x21944498801119e) (w 0x28ca60ac87d0cd2 0x306421e8a338b9a 0x307646784e1099e 0x181c32c82110b71))))) (q (q (q (q (w 0x90c5e68a5d05ba 0x362121c0f116e2 0x2f343c5865980c6 0x197a3c5c45701e2) (w 0x34452e80e30b9e 0x146c60c806301b2 0x90c2fe84570f16 0x200446780f1183a)) (q (w 0x90e5938bbe81c7 0xa363798ad10519 0x19d63ad8675169d 0x14b4214842d0ead) (w 0xa3430b86750a4e 0xa362c482bb097e 0x12ec33ac4b50ead 0x2c4c5f8869106e6))) (q (q (w 0x38c3db84310406 0x8ec469828d0fae 0x192c46688930ffe 0x162433488650c16) (w 0x232429e80ab116a 0x118460840e396ea 0x24ea121c61f0486 0x3064146c5af09be)) (q (w 0x38c121851b0a26 0x3054465854102aa 0x2004467866910ca 0x232445a858910fa) (w 0x2ac3048b750156 0x84403b809281c7 0x173c18e865e8487 0x1e2e18b8ae68d23)))) (q (q (q (w 0x2832568ca5d0495 0x200446780ab04da 0xa3c1484ae796ea 0x12ec30a82f3144e) (w 0xa3e2c484a7096a 0xa3c12a81530dad 0x1ffc11d8ae710ca 0x232445a88cd1126)) (q (w 0x2dd443e80e311aa 0x149c0ff89e684ab 0x24f44af89951732 0x10b414386f90e02) (w 0x1b5c38984270852 0xfa40aa81531196 0x1ffc40088cf0702 0x1bcc46988cd1126))) (q (q (w 0x219417988c90b12 0x2ac11d82550cd2 0x21f407188d5116a 0x1cc04640e396ea) (w 0x2ac4e380e284ab 0x2eba055c0ab17ca 0x167c2a440e386e6 0xfe41b6428786aa)) (q (w 0xa465d8852a851f 0x8121c0c5c50ad9 0x56412c43e99716 0x19b435e44a785e2) (w 0x1024202856c8daf 0x1df42e242918522 0x25401180928de7 0x2b9e100832c93cf)))))) (q (q (q (q (q (w 0x15ea23cc50f08f1 0x192c2bc8a2b9456 0x2c9e15a86349627 0x1ba5a7c4310a55) (w 0x8e04980950046 0x2dd628584350a6d 0x11ba1cfc419073d 0x16a43204b8b89aa)) (q (w 0x2aea5d8c621175f 0x171c3474aaf955e 0x2aee01b8af08d1f 0x25a2578c5ab0bd5) (w 0x173c58e83370bba 0x16c43244bbf942a 0x2fc62f789f2979b 0x18ea608c07701c9))) (q (q (w 0x18404b4925924a 0x307622b846c982b 0x156a564cac91219 0x15ea610c5ad027a) (w 0x156a611c57904ba 0x14fc2ac4c258a7e 0x2c060f98b00984f 0x149a614c1731569)) (q (w 0x14fc6114a0b9416 0xf3405286769857 0x2636241898c985b 0x5da4cfc2ff133d) (w 0x267c5294c2f83d2 0x30c626a8648933f 0xcb2619caa50ca1 0x25e25d1c2b91746)))) (q (q (q (w 0x14fc303497984ea 0x92c1198bd8986b 0x198a61bc46d04a2 0xd8c2374c398b9e) (w 0x30f622585349877 0x174c61fc3850af1 0x310e03f80ec9883 0x31162e685090cc5)) (q (w 0x1922623c1cd0285 0xdac2364c4985b6 0x31361b0846a9897 0x198a621c50b1885) (w 0x146c3314c4f8a1a 0x138c3234c518b9a 0x187c16c864298a7 0x1a441674c558b6a))) (q (q (w 0x282262bc4e30c8a 0x1a4262cc3490686 0x9dc1254c5b8c3e 0x11ec20c847c98bb) (w 0x3186243847a98bf 0x61a631c4911631 0xfdc2354c658d5e 0x2fdc2344c6788d2)) (q (w 0x31a610a8aa897ef 0x25b2635c5bb0ad9 0xaec4884c6d8c2a 0x31c6245860898df) (w 0x3182639c39108fd 0x110c29c4c6188aa 0x31de07a853298eb 0x30aa63cc5c71625))))) (q (q (q (q (w 0x124444b4c7b8b8e 0x91e123855a98fb 0x19ea63ecc7d0c11 0x121459f467b82aa) (w 0xe442404c7f88aa 0x320621b83c48723 0x11a24bcc2d512f1 0x16a45ab4c8388b2)) (q (w 0x32162e385e096af 0x1572643c1eb0bcd 0x142c2984c898a7e 0x26d627e89b49917) (w 0x119c646c5fd0c81 0x902647c3f107ea 0x26b42b84c91856a 0x2ba63718ae89927))) (q (q (w 0x2bba64ac9550ca9 0x18c04b4c978c3e 0x29c42f4c99888a 0x217c518889290bf) (w 0x228c3fa83e890bf 0x217e42f88a887d3 0x11ea451c5d10bc5 0x311c2ac447b88b6)) (q (w 0x326e3008c478aba 0x2eba64ec5ad0ac1 0x13542334c9f8c3e 0x328e0b482629943) (w 0x57a5fcc50917f1 0x72c0a14ca58d4e 0x117c05c8098994f 0x32ae2d6855a9953)))) (q (q (q (w 0x27f2656c31b04cd 0x32b2657c26b026e 0x15b40a685bb13e2 0xad419449f18ae2) (w 0xf3c21d8a329963 0x26c618a89b09467 0x8440d88a3514ba 0x8244ba4cb38436)) (q (w 0x172c10585e292eb 0xf3265ac649059e 0x260a65bc3ef0936 0x50a65cc2f705f2) (w 0x15640e48cbb805a 0x19042fd855b197b 0x56a65fc5a912fe 0x33062b6857103c6))) (q (q (w 0x17e221cc439161d 0x19e22fcc1b1059e 0x116c4da4cc388b2 0xc4c50a49b58992) (w 0x74414981b0998b 0x11e2663c6450c82 0xafc4e2447988b6 0xaf431b49c58c2a)) (q (w 0x16de2db855e9993 0xaf412081bd0c75 0x3242665c9231342 0x27ca648c1070216) (w 0x60a666c4bf0576 0x205a667c1070212 0x12145fe4cd18cd2 0x334e18b826497fb)))))))) (q (q (q (q (q (q (q (w 0x5bc5664cd582c2 0x335e2ce854a959b 0x309266cc5af12d1 0x28c43ff4cdb8b52) (w 0x33443f680a70fff 0x33762e38a1499a3 0x1942668ccd1102d 0x17f424046dd8dba)) (q (w 0xdbc44e4cdf8cca 0x1854278864e913b 0x338e218852c99c3 0xe625bec16516f9) (w 0x339e2bd8ce58836 0x204408280f31439 0x33443f4809d0f8a 0x334464887e899d3))) (q (q (w 0x33ac67487f099d7 0xd842364ce99342 0x33be138881699db 0x268467587f119d2) (w 0x33ae05387ec99d3 0x31ec4054ce999d2 0x1fec2c48587100e 0x182454e84931006)) (q (w 0x1abc6674c7b999e 0x13dc5e783a499e3 0x309c372835306e2 0x201c2d2880b0eea) (w 0x271c3fd85890b0e 0x167440787f50336 0x18d424e83ef19e2 0x207c30a8a1b0f12)))) (q (q (q (w 0x1abc086810b18f6 0x1b3415a87a70e22 0x205c648867f0f42 0x1f9466887e919d2) (w 0x33bc3f8881704e6 0x43640b860b19d6 0x31e20cdc2730c15 0xa944d547f18a7e)) (q (w 0x315c3e247f596d6 0x1fa44088105013a 0x43440d861f19a2 0x16a42328c26820b) (w 0x201c40587c5997e 0x42466789990b0e 0x1fec3f28cd10fd2 0x1fd412041098926))) (q (q (w 0x12cc65f88070b12 0x26843af895f0a4e 0x13c408486af0d6a 0x9cc3f28105103e) (w 0x124c3fd80a70fda 0x41c085860b0c12 0x43440d8cd10fd2 0x11b2082ca9d1006)) (q (w 0x105429c41078bfa 0x41608288168213 0x42e223848f0a71 0x2f4420285ef13fd) (w 0x14e611a8aea821b 0x1762082c1050ffd 0x1f962f185eb082e 0x1fa62d784430bd5))))) (q (q (q (q (w 0x1fb622a84831631 0x323a082c105102d 0x163465b47f587e6 0x1ffe26689348ff7) (w 0x28ca3cdc61f0f35 0x9a4567480387b6 0x1c8e2428722900f 0x2f7a405c5851621)) (q (w 0xf3c44a480f836a 0x33607880cc9023 0x15602a800500ad 0x296202bc585134d) (w 0x13c3df481787ca 0x11c455404f9076 0x14f4504481b9076 0xc8e0828322903f))) (q (q (w 0x174444ac0151705 0xdb40c683b50bd2 0x6c401683f9028e 0x734234846d0496) (w 0x17fc3118621021e 0x2f04324859b0bfa 0x63627182e11326 0x2eb40f385450301)) (q (w 0x151602b81550b0a 0x153400f8bab0ce5 0x94c42f86af0ebe 0x4142c281210a7a) (w 0x16143608183126b 0x484113854502aa 0x269e08280570b1e 0x26ae0aa85850305)))) (q (q (q (w 0x17aa504c1570305 0x264a519c5b10436 0x6324c9c62109a2 0x156a0c6c2e112fe) (w 0x29662d48aef0bf6 0x19220c6c4e30319 0x9b43074acf87f2 0x28c4053887c9623)) (q (w 0x21ea58cc66910ba 0x16ec50c4b6b938e 0x8141f486c89433 0xa2c12c43e9820a) (w 0x295c2b7428b8512 0x295e0ee81db0d93 0x14f45c1c3750ad9 0x16c416f8648975b))) (q (q (w 0x111c247852e9783 0x2e560828b94979f 0x1b2096c1b50259 0x1b6232802f07fe) (w 0x7d42e883970081 0x2f7e2ea866487ff 0x14d2084c1090a65 0x328226dc44309b6)) (q (w 0x13d43274c578906 0x13dc4c14c7b8c36 0x11b2647c10509ea 0xf942934c918c02) (w 0x41452843e58a56 0x2b1e0828ac694a3 0x1f4a450c1051141 0x41433347d3820a)))))) (q (q (q (q (q (w 0xe08280028ccf 0x19da335c1050cd5 0x4144e64677820a 0x19ce0828672939b) (w 0x1b0a360c1050d81 0x41435e46c3820a 0x19c608286708d7b 0x68a35cc1050d71)) (q (w 0x41434941a3820a 0x2e660828b988d27 0x8b24c1c1051305 0x414609422d820a) (w 0x2e360828b8c9827 0x2d12161c1050585 0x4145c94b45820a 0x19b6082866c9727))) (q (q (w 0x30b236bc1050dad 0x41465c4c2d820a 0x32862148982820b 0x57633986a902b9) (w 0x1b023a1c6e90e85 0x27343bf4cb78ce6 0x27fc20683770b86 0x8044c14cb9921a)) (q (w 0x4844174ccf8e4e 0x1d843d64cd19192 0x152c1f685a68ec3 0x33a6090853d103e) (w 0x33ae0e681c10bc9 0x5400580110f01 0x19dc1e64cef91ba 0xcb41768c1299e3)))) (q (q (q (w 0x3f419d4cf38652 0xbe436e8a0699eb 0x36236ec1590b7e 0x2b3a06ec0d701ba) (w 0x940c94acf87ee 0x17fc3204cf7832e 0x74c0e880d899f3 0x2b0e561854883a7)) (q (w 0x33ee37287410985 0x15f20d1c1a305f9 0x1c7a17ec16b072a 0x284267ec4ef09d6) (w 0x9cc132826102c2 0x33fe18986649423 0x34062ca859b0c85 0x61a681c0390731))) (q (q (w 0xfc2bc4d058242 0x16642cb8d078af6 0x342e1ca84809a13 0x287a686c155140d) (w 0xf6c1ea85970442 0x18441da84910b2a 0x156c2f08cbb04ee 0x16542cb81a90ab2)) (q (w 0xf5647488fd0b32 0x15140df82ad0d81 0x26b4120854b126a 0x1abc35689a10ebe) (w 0x89c48081210302 0x21bc680885502aa 0x7e4138833304ee 0xf542c2853d0b16))))) (q (q (q (q (w 0x6fc4d341819072 0x89c686824105ee 0x1ab44d689211342 0x484357875f0a96) (w 0x23f20dfc5850a7a 0x60447e43d58c16 0x28da0c0c21d07aa 0x9021eac61104e2)) (q (w 0x48411381870d9e 0x237424583d48a8b 0x15e46848c230732 0x16641ed85970af6) (w 0x23721eac18111e6 0x165c1ea8c231536 0x6060c088f30b32 0x23f21eac6c31815))) (q (q (w 0x32ec2ac41818302 0x16540d486cf8ab6 0x112c2f049018b32 0x165c61188dd126b) (w 0x88c47e85990b2a 0x287e0d681810352 0x165c46e8c2311f9 0x12541cc4a378b32)) (q (w 0x15e40c586110916 0x165c47e857b1a12 0x28dc50f859907b6 0xf6e22a8c568317) (w 0x21ba094c01d0251 0x28c40cd88cf014e 0xac4361449591fa 0xc344864599854e)))) (q (q (q (w 0x2282467c91d127a 0x27345d94a1f8452 0x27c29583551756 0x1d7c4d6895f0a9a) (w 0x61c35786ad0d6a 0x2404474853d0242 0x22942c5826d10aa 0x62c479858703f2)) (q (w 0xbcc251458b9072 0x162c437885582aa 0x112446e88bf0b0e 0x165c2f084270896) (w 0x23cc44381f90b2a 0x6a411188390316 0x125430581ad0302 0x162e2df86bc8317))) (q (q (w 0x24d20c5c18b11f9 0x2b2241cc5950b2e 0x109c4ce486f86ea 0x19742f082eb09d2) (w 0x241441c88dd0cbe 0x6a424a82230316 0x16540d685970b36 0x6060c0888703f2)) (q (w 0x2eba0c5c2eb189d 0x26b443741a989aa 0x8fc19641ad923a 0x16542cb85e28447) (w 0x19cc35441818302 0x165625a8ac6892b 0x2e0a2cbc7170ee1 0x19f43b6890d0be6))))))) (q (q (q (q (q (q (w 0x166e2788ce10f52 0xe8a38bc4f10a45 0xcb22a4c54914ce 0x4841204839962a) (w 0x221e4eb818690df 0xf41cd48a5865a 0x23761148240917f 0x193a12cc22b04b1)) (q (w 0xea2474c4f30b7a 0x203c65b48f386de 0x114427a847491fb 0x19c43ba490186ea) (w 0x4740ff81868eeb 0x116411b8a92920b 0xeac1f5852c926b 0x2f1c296499d885a))) (q (q (w 0x273251bc42d06aa 0x19da0a9c6bd02a6 0xbbc3604a67814a 0x6d41204a9b85ea) (w 0x2c562f6856e9593 0x273256fc4bb15bd 0x5f450340a98152 0x79c2b7417d864e)) (q (w 0x127c3c441df83be 0x11d42068c0e893f 0x143461e4bc789ee 0x143418d86629817) (w 0x168431a4c4f8b8e 0x61c0ec815e98af 0x7fc35e4d018306 0x343e30c86349a13)))) (q (q (q (w 0x612688c2f30ca1 0x2212096c183025a 0x16342c98d13964e 0x301c16b8b248b27) (w 0x34564828a9a980f 0x285262bc2b918ad 0x343a2eac5d5063a 0x329435e4d0f8556)) (q (w 0x345e3018266994b 0x6c268cc1730af9 0x98c17f83050222 0x340268dc18104c2) (w 0x186c1e64d1d8d4a 0x89c08c812a9a3f 0x1cc020412b8242 0x187414486529a43))) (q (q (w 0x34962e38b1e9a47 0x349e3e682db10b9 0xcea46ec2ad11b9 0x7940384d2985b6) (w 0x34ae64f885883cb 0x97a653c029194d 0x1692696c1130222 0x171c2bd43ed87da)) (q (w 0xe9a698c53f1a5f 0x5542b94d3386ee 0x34d62fd85588ae7 0xc0a69bc0c70651) (w 0x6040d843038302 0xc060c083008363 0x18aa506c1811419 0x6042dc462b8302))))) (q (q (q (q (w 0xb3e0c082ce8b73 0x296a52ec18114b9 0x6041634a5b8302 0x2b560c08ad4858f) (w 0xc4a403c181100d 0x60457043138302 0x2c5e0c08b1695c3 0x27aa58ec1811639)) (q (w 0x60457d49eb8302 0x1e960c087a495f7 0x20aa005c1810015 0x6040e3482b8302) (w 0x22ce0c088b2838f 0x52008c1810021 0x6045b740158302 0x3360c080cc96df))) (q (q (w 0x22425c8c1811721 0x6045c248918302 0x2b460c08ad0970b 0x2ab25dfc181177d) (w 0x6045c34aad8302 0x1a3e0c0868e970f 0x2872557c181155d 0x6041c54a1d8302)) (q (w 0x267e0c0899e8717 0x3312663c181198d 0x6044ba4cc58302 0x32d60c08cb492eb) (w 0x17e2659c1811965 0x60444a45f98302 0x28460c08a10912b 0x1e1a0c0c18119fd)))) (q (q (q (w 0xbc43604cff8016 0x2c00a874c9a73 0x30f607c8c3c9a77 0x33fa69ec31b04bd) (w 0x32aa67fc0150022 0x4cc64e4cab8266 0x2c00a8724993b 0xce417f89748e4b)) (q (w 0x25d44234d3f867e 0x211e69f82c9163a 0x30e269fc69115f5 0x350e4f58d41863a) (w 0x6c26a2c53d0a95 0x2eac6604d47863a 0x352602e802e9983 0x9026a5c2b50c75))) (q (q (w 0xac43604d4d8be2 0xaec3e44d4f854e 0x35366a686369aa3 0x1c826a9c5cf13d5) (w 0x43c1264d55844a 0x14f42a64d578226 0x2f7e18e8bde9ab3 0x2326a1cd431295)) (q (w 0x8540d84d5b80ee 0x2d40d84d5d8416 0xb3c06c80d300c2 0xc5c18881b09abf) (w 0x5400880169ac3 0x443924d638016 0x34ee0088d3a8e4b 0x1e4a17fc2ff0361)))))) (q (q (q (q (q (w 0x219a6b2cca30c06 0x35740cb4d6781f6 0x35ae10983009ad3 0xb641648975162d) (w 0xbfe18282fe92eb 0x170a561c59d1585 0x8d46b44d6d83ce 0x5a46b28ca30766)) (q (w 0x6f60de82408767 0x6c26b2c43b0a69 0x11d26b4cd61149a 0x328c4064acb9596) (w 0xdd45654ca38226 0x34d62d48d349597 0x2e1c19d4d6f975e 0x339e673857c9ae3))) (q (q (w 0x8541d98d03032d 0x183c0f9841b0362 0x180c13289310f26 0x19ca1d9c263046a) (w 0x4cc53b47938032 0x9cc135885694ef 0x35ce2e5857a9a07 0x26c60d88a351361)) (q (w 0x65e1058163032d 0x35926bac50b0f21 0x144c3c84d778a16 0x2b2e2748aca9af3) (w 0x19426bdc9cd19f9 0x2dc3c84d7d83c6 0x36062e687909aff 0x331a2ebc5d70cc9)))) (q (q (q (w 0x187c45389e103e6 0x2f165e28afa9b07 0x1ce43b787ab0cad 0x13dc2de84750e6e) (w 0x66c43a465786f6 0x16ac1af85608e6f 0x13fc28487909b0b 0x35e628d8d789b0f)) (q (w 0x16e26c4c5b10601 0x362e16382d70b9e 0xeca6c6c4e91a7d 0xddc6784d8f82d2) (w 0x364e6b08a109b23 0x258629689610659 0xd32582cc331609 0x1dd42d24ac19582))) (q (q (w 0x293618a8a4c8eeb 0x17aa619c31704cd 0x9cc6c74d958882 0x31de2868c769b1f) (w 0x64a6cbc0b701a1 0x33c26ccc10f0222 0x3a21bfc37f06f6 0x13643c84d7f9afe)) (q (w 0x105c3c844d98992 0xbb41788cb69b37 0x16061cc85809b3b 0x19246cfc5b10361) (w 0x34e61768d389b43 0x8d46d1cd730361 0x36966b082670c06 0x13a42788b9b1211))))) (q (q (q (q (w 0x2df41678b6e9b4f 0x144c28d8d3a96fb 0x36a616786449a77 0xce26d5c10f14c9) (w 0x2d4c6114d6b9ad6 0x25d46b5833e96a7 0x66c433433f81f6 0x4ae08f812a92eb)) (q (w 0x26aa358c6b1030d 0x4842a587670d6e 0x31541814d6b8a7a 0x36b628d89e098ab) (w 0x107c4534daf8b9a 0x210a6d8c61f0cbe 0x33946064db39632 0xcf416488b299cb))) (q (q (w 0x20ae18380f71056 0x21d26dac1f104c9 0x9c44204db79476 0x17ec3224db984ee) (w 0x2bae57581b09b77 0x36263218d89066d 0x1e426dec07b0361 0x5042ae4dbf8952)) (q (w 0x2c7419d436586ca 0x370e16c83009b83 0x2bae133816f15d5 0x1c926e2c3011ae1) (w 0x29c6b34dc78b5e 0x37261838d2c9acf 0x182a6e5cb57170d 0x80c4434dcd84fa)))) (q (q (q (w 0x17241ef81b09b9f 0x18843118c230b96 0x37462d785b10bf6 0x1e0a6e9c5bb12a5) (w 0x2baa3c1c5c70b92 0x305c6d04aeb9ac2 0x368632285fb0c46 0x19126eac3150361)) (q (w 0x70c2f14dd19ba2 0x8445584dd78b62 0x30fe2e48c3e9563 0x27926ecc1e90bc5) (w 0x6c46b0826703e2 0x376e2e78cc493cb 0x35126eec2cf05c6 0x17442f04d458b0a))) (q (q (w 0x37660f88dd89bbf 0x2754194896f14f1 0x36fc3304a7985e6 0x16bc66283130b9a) (w 0x20644b486450b62 0x35e45cd49698c3e 0x37860e085ea9b7f 0x1564367855b076a)) (q (w 0x1b3c6f0855a876b 0x1b3c0e0855a9bc3 0x188426886469bc7 0x379e0a689989bcb) (w 0x351a6f4c7831845 0xdd433d4d47862a 0x188c60b81b08cf7 0x35840764deb8bf6)))))))))) (q (q (q (q (q (w 0x17ec3098b529bdb 0x1674409824096a7 0x142c2974813854a 0x2f0c3d18b9e9bdf) (w 0x37c60eb89828f47 0x37ce32285d5059d 0x262a172c29305c9 0x5bc619498b8c26)) (q (w 0x37d608c82409867 0x1fc03d81f50b01 0xae0158b4883eb 0x302a2c0c585103d) (w 0x4546d5481f81f2 0x2e4e0dd8b929693 0x26c2197c32f133d 0x9bc423499f94ba))) (q (q (w 0x26c66ab8a0c908f 0x7d21bfc34506fd 0x172c1ff41f583de 0x295e0ac8a5687ff) (w 0x301a605c58519d1 0x16146b54c07861e 0x26ae09089aa99d3 0x65a528cbc314a1)) (q (w 0x11a41fc836d076e 0x51c5f082310362 0x155c61b8005039a 0x17fc323860508da) (w 0xb8412884e30496 0xcbe134832e832f 0xffa1dbc5831759 0xb6c6c543ff83e2)))) (q (q (q (w 0x8bc136895c975b 0x34fe69d8d3e986f 0x367a6b5c4130af1 0x362e32286490c46) (w 0x66c4204d9f859e 0x26ae35989aa9b57 0x99a55fc271157d 0x14046ba4df78bfe)) (q (w 0x37e66a08d9e9aeb 0x37ee6b08afd1ad1 0x20644b48d531989 0x174c21c496997f6) (w 0x304c0bf44398a36 0x173c1ef8afa998b 0x22ba6a9c9e10b9a 0xc742eb4dfd859a))) (q (q (w 0x174c58945d78a36 0x35d429a4b138a7e 0x2ba42534dff81ea 0x14ca574c2f30b7e) (w 0x322a700c4c90a02 0x180c1304435886a 0x14fc65e8c249917 0x99c1758654984b)) (q (w 0x15f42bf86030b76 0x247449e89ff06de 0x2d0c0d84cbd89e2 0x34bc4104b4393d6) (w 0xd42697c111022a 0x380e00880150016 0x190e32185b115d5 0x213a575c2a71725))))) (q (q (q (q (w 0x24225c9c8230b12 0x2a7445b4e05953a 0x38265e88a509c0f 0xca2549c4591525) (w 0x2a7446b4e0b9536 0x2a744184e0d91d6 0x187c6f94e0f9076 0x1f163e286089be7)) (q (w 0x3482708c459132d 0x384e0b9838d008a 0x2a74433827110fd 0x9c45594e158c16) (w 0x38662718c489c2f 0x71e19d820d038d 0x1e5630f87951275 0x98a3e3c4e30f8d))) (q (q (w 0x36249dc1130222 0x1e40764e1b80ba 0xeca70fc50b1c3b 0x5a42b182731946) (w 0x33dc0e6814a8767 0x137c3c8414b8326 0x7ac0d84ca3899a 0x188459f879083d7)) (q (w 0x137c6b14cf78bfa 0x38862718d63899a 0x16ec711c93104cd 0x17bc186864f05d6) (w 0xc3649e84f1197a 0x32f615482b70d81 0x2cfa4c8c3571321 0xcaa59fc5af191a)))) (q (q (q (w 0x138c6f94e2583fa 0x389e1648b869be7 0x36a2714c9c7116d 0x367c3e64da989c6) (w 0x38ae088816902ca 0x3684716c2e31b49 0x61a717c4e302d2 0x541a54e318406)) (q (w 0xdac1b383df0022 0x38d60b982649c67 0x2e1400a834f08d9 0x2e161ef80110016) (w 0xc3271bc16f1b3d 0x82c0a54e3982d2 0x32d46cf8e2b0b52 0x1fbc3e6827f09c6))) (q (w 0x206471787de8297 0x38da0a5c09d0296 0x24c43c54e2f8222 0x138c7178d9f0b96) (w 0xa1443888190fbe 0x36420a5c09d0296 0x1e2e1d583a906aa 0x36461a2834708e9))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220456510603268),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,515044718053547161499015979150),(21,108313439338637),(39,1117003217700716560),(42,109962438246537),(43,13208364209366676987945),(53,108313439240333),(54,547235087936270812604686991493),(64,113260906021007),(84,1787976885251530756),(85,1026920227353051177),(98,1117011469273759942),(102,547235391754325861582085693575),(110,1004423675800428684),(113,108202698242201286787850313),(130,2576128490155799620174094440783916),(131,16846127300),(132,1013430876934627488),(133,123709823721632),(134,945892588104301574292467490895),(148,1315079681447624741),(149,51510160965148391581760664216396931078),(150,732948758679150146554412974084),(157,136354073288905),(161,810742502202318980),(162,1026919682631073957),(163,1026915284316102788),(164,1026919682362613892),(165,76473708716122934356656181),(169,2150098843603716468584701271269380),(173,10846928735012546469894),(174,30830043577578349324713988),(175,10847144912193109417990),(186,819750800968704134),(187,1035923583082487942),(188,1035927981531652230),(190,6491138615640223706682639711019045),(192,77078245444448234050519202),(197,140203706294335),(198,16980025501),(203,139100570427549),(205,16711606441),(209,38085074311363111413989420),(212,139105000005857),(214,124825428261900238379884582),(216,102266259734690),(222,11363685274753373192237),(223,89767428043307229095829545),(227,626464157919780223449618972817),(233,1067474069577007261),(239,13208337187768711503919),(240,1396146124410445839),(242,1216014784571498502),(245,860289795288826018),(250,8523413693230765957263),(273,1441187618443624485),(278,32038858752763931136475180),(284,837769598330101906),(289,936844940499099788),(291,8707894651363075236021),(298,6493974569610130817159),(299,1026939476390772868),(300,1396149973305188390),(302,1121523314164293729),(323,107599010100150317097787465),(325,1396149423549374502),(326,17114833101),(327,1067478469435760772),(328,108211847831768195333365839),(332,136903023714438),(335,124258908332187),(336,1932097572630503441),(353,307041168527758110209454997532),(355,869298643609600157),(359,1139514621251829917),(370,7084410015749225414812),(382,1040455773166313607),(383,869299743725289634),(384,106115691282594),(385,1148524020670759074),(390,124830114095222515898785879),(393,1148522920622260386),(401,222655534047238),(407,869299743725363377),(415,9335065917328412975266),(416,80273342496835),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(428,1459210814321369092),(429,1459221259950268420),(434,1031448572972146821),(438,1026932878649892996),(447,32040334654438657617354756),(448,7424248318089640411994315257593902),(453,65894390187793823386845316),(456,999917328870793351),(459,1035945575865450695),(460,963883583378350214),(461,1035941177416278150),(462,1035945575462789254),(463,1035950524204638342),(472,176478126571600),(473,1121523315171057833),(474,71335072983981706570006696),(475,13208364209366677250121),(480,972890232944377992),(486,15053020595190753755202),(488,923326993851793540),(490,33551602663459632861003820),(491,932334193106534532),(493,139103322169540),(494,986377388634980484),(495,119860593524899),(498,193520556818509),(500,143615855595693026251877957636),(502,1639370194458026028),(510,114361021358189),(511,8818507547516330901639),(538,8302025743848468717728),(540,9408879922918737887377),(543,8302025743848334500000),(553,224306412568659),(558,118209446625427),(572,1148538315999994054),(573,122060489294039),(582,16711868617),(586,162182394331140),(591,15237452008780970213426),(592,155037380870171),(593,3837215535395447840806),(594,1148548762098712766),(595,11437445232199360462895),(598,1589840494832894014),(620,1139547060267884750),(621,1013431975707672733),(626,1139547059999326365),(637,4685968442362645954608),(658,106115624304785),(660,136353871896678),(668,9224227824150620070045),(672,15436906723),(674,31435797822529465640943657),(676,267426484283635819374929559620),(697,108202919607636518030991401),(698,125909249327237),(704,13134545706772720951337),(709,119688342114800850189107244),(713,1711473419906539573),(714,21104030009139818081447655068085469228),(715,1616849446199959622),(716,15089914069593136472110),(717,314474552969101674194794111049),(722,1639370194458083372),(723,1639378441399271468),(731,8449626711987856973988),(732,1135037963283333292),(737,1648378493358686254),(738,1648386740299874350),(746,140204712976559),(747,140204511453359),(748,1144045712428351662),(764,76473265944715673285705885),(789,869295894964748445),(801,626473226265370872823395139741),(811,38387232159450403762200638),(812,8117490733720645378193),(819,213859440836612),(820,16711606453),(821,216058464092164),(822,218257487749124),(823,4685909894469455069254),(824,1751958533056086060),(825,222655533858820),(826,20937876497285489741964483696322510914),(827,224854557114372),(828,115460868882579),(829,314467903397401870129397424169),(830,3449175),(831,3547445),(832,15237582613718174720038),(835,3481873),(836,3514641),(837,3547409),(839,1148544911525945506),(840,17114808495),(841,387345855461507076),(842,139104060145843),(844,3318043),(845,3350811),(846,2892061),(847,3547421),(851,3252519),(853,3350823),(856,1589827846287990820),(857,3481897),(859,3547433),(860,1769972931565568044),(861,972895731106521223),(862,1783483730447679532),(863,126035017979635242799349786),(864,1819512527466643500),(865,1842030525603495980),(868,886458763938104537795170590758),(869,126941712344346214680379418),(871,8707894651362471149736),(872,3449141),(875,32038969451244420835147780),(876,2548009),(878,4686022490505305563183),(880,3449161),(881,3547447),(882,14352044320389790793794),(883,14499618272979467206722),(884,14794766178158820032578),(885,14942340130748496445506),(886,14497276102),(887,3187007),(889,1765480330611507246),(891,80273342496875),(897,3547457),(898,10957834409676634619940),(900,3318085),(902,3318109),(905,3837359668177857486916),(906,3481929),(907,12987079838376689066064),(909,219908366057555),(910,124826092304153396034289690),(911,14610298737421724516418),(912,1878068121400131634),(913,14430052487),(914,981897982156013608),(915,262470492148165809933201719312),(916,12101532542244949114885),(918,1026900988382969956),(919,900800198816596040),(920,3514697),(922,3837359667078345859142),(923,1144051205892194358),(924,3514711),(926,864771401797632064),(927,1134987379439861884),(929,12876304794493026664514),(930,1143994578694602878),(932,12950091770787864870978),(933,963850593599782998),(934,819735405523927094),(939,311992929939422362203222278210),(940,1035908187637710950),(943,3416421),(944,210560839303228),(945,3481957),(948,2941225),(950,3449191),(951,3481959),(954,32947139744644019507281964),(960,1008886589873487968),(961,1076487319165960318),(963,810728206269186100),(964,1860053722890649650),(965,446468079780836104071013866428910300315652),(966,107598382910851808959569961),(967,126034354072493372836585513),(968,136354073264332),(969,222660030644230),(970,140204712886445),(972,209461327659056),(973,9408969986663807099036),(977,4685954937063738163236),(978,9408668240540568223906),(994,9335174024613210783912),(995,139103053307932),(1001,484579372508127609298420768501293839138852),(1010,1144044063160664238),(1012,139103322087600),(1014,16980386007),(1016,140204444541157),(1018,139102718140621),(1019,8486403092793753395252),(1020,1013431976714764495),(1021,15053034108739421585474),(1023,16980336856),(1025,1148556458747240655),(1027,869295345544478880),(1029,3800484180133618720804),(1031,114861087508177387602190381),(1032,76170591772475986719899784),(1033,586840704203624726304267845668),(1034,139104060145821),(1035,114861087508177387602452557),(1037,9150490364358582894632),(1038,2398346974700297912356),(1039,140202833838225),(1045,9334921797192467628177),(1052,3579091739246523285552),(1059,9334921796641772290208),(1066,38387232159438307322101801),(1071,1491011),(1072,14765670469),(1079,11363649245956354228265),(1084,10920940922625841242148),(1091,1445712658212134948),(1096,1148539963723579554),(1098,981897982156251301),(1100,3837359667078345859140),(1102,118211593625671),(1104,262474420603587145679918915588),(1105,129756265054383),(1106,3837215534295936213028),(1107,140204712902846),(1109,136349240836228),(1111,103366643876021),(1113,869296994543485073),(1119,1035941177416278159),(1127,124826276812127629019258942),(1134,1387177408666705956),(1140,14093884496543895789647),(1145,1477290086164463689),(1150,4237626170582651440343111891966915264435503108),(1152,12618144960200965808201),(1154,10920940921527000735785),(1158,12618036868861838114889),(1159,12618036870511105556559),(1160,4686035995257544867895),(1161,828761848849604741),(1162,140200686051509),(1163,8117414171977224265868),(1164,1720444885033271358),(1165,9408812373322977894601),(1166,3383639),(1167,2810185),(1168,3383607),(1169,3416445),(1170,4612172460519632535612),(1171,1589839396126687324),(1172,4612235516962065334364),(1173,4612235513113774637133),(1174,923346238124040346),(1175,131401304367238),(1176,130857387319462),(1177,140203706269907),(1178,12282208403),(1179,16846127320),(1180,139104060408024),(1181,12349530275),(1182,3383679),(1183,3137917),(1184,123709488226505),(1185,118761350307973),(1186,13208364209916567396422),(1187,119309091799092),(1188,119309897105472),(1189,140204712886460),(1190,136350247157824),(1191,4686035995257544884284),(1192,9298023808193998979227),(1193,4686022494356415168604),(1194,210562987049040),(1195,140204511518913),(1196,140200082071718),(1197,4686022485558174400572),(1198,140200082071730),(1199,3514721),(1200,3579082725450198777904),(1201,2398355985748044693540),(1202,15503909065),(1203,990910679371849929),(1204,1148557009844887733),(1205,999917878962102407),(1206,14093884496543291547703),(1207,3137857),(1208,2398355985748178935846),(1209,31435650392705809278091332),(1210,1121519463859748918),(1211,120960776249545),(1212,1139516820744904864),(1213,127008023109798),(1214,945882303675396962261567692846),(1215,139103590645948),(1216,136903627784388),(1217,262470492037476332793191841836),(1218,103366442524819),(1219,7933005284632488460420),(1220,1139548159443738805),(1221,139102985871421),(1222,15101296855),(1223,3837359668177857486918),(1224,107598235323373026097266693),(1225,139102919237789),(1226,1720444883154198590),(1227,139102718148765),(1228,10920927395334150496294),(1229,194068164886576),(1230,12987985065750416695369),(1231,9408654724793481052317),(1232,3416373),(1233,139101979771037),(1234,855785096552505513),(1235,886396201694690895436865437737),(1236,16711590057),(1237,15680196388943766659113),(1238,3383655),(1239,2941285),(1240,12349530293),(1241,139104194699472),(1242,1139534415481462938),(1243,9335065933273479381197),(1244,12349366326),(1245,130853696282789),(1246,869295894495019144),(1247,3121461),(1248,3121509),(1249,37783433305389451108974621),(1250,14020097521897922011165),(1251,2040009),(1252,1017935026519163058),(1253,118761014763677),(1254,218257487347716),(1255,2695465),(1256,11437553318590417354790),(1257,226503757905980),(1258,4685765761687045423142),(1259,2629929),(1260,9371954918370892693659),(1261,125909249630372),(1262,1017933926403367090),(1263,274854729019115366590001463342),(1264,140204713033950),(1265,38387896201690914952200230),(1266,7674683304811125112994),(1267,7674638256168252850309),(1268,136901480063140),(1269,1139514621721690274),(1270,3449129),(1271,1711498158918287420),(1272,7261734054629727131289156666015814),(1273,4612235510914550038588),(1274,4612235510914415722556),(1275,1387141674270367780),(1276,13134635782615975370788),(1277,1711471770639220844),(1278,101167352160420),(1279,12618144956902162448454),(1280,139102919516317),(1281,138550679928919),(1282,1441221704109449264),(1283,1396149973036736550),(1284,10920940922624901677063),(1285,4686022487209388245054),(1286,101167352160418),(1287,101167352135719),(1288,9187334333253415149730),(1289,226505905651804),(1290,140204713033918),(1291,3579091739247999860806),(1292,11812069457),(1293,1711437685778513980),(1294,7121271975399509983389),(1295,2150190453584401461496005454520324),(1296,194068164886588),(1297,3579091739246523301948),(1298,125909249663172),(1299,4612235510912603635741),(1300,1071976571437711533),(1301,9187550532427432124542),(1302,15973613741),(1303,136352395337782),(1304,2040023),(1305,139102180974737),(1306,1148555905367113890),(1307,881519697280694527872081698889),(1308,4612235516959917588540),(1309,16711688375),(1310,4612235516959917514800),(1311,1130523917087555731),(1312,4686035980413466746918),(1313,990912327162527901),(1314,16711868612),(1315,12101519016052702871593),(1316,14497235037),(1317,105563585773621),(1318,1148539963320828061),(1319,1017933926738911410),(1320,945824577910268267328631742508),(1321,846777897297813668),(1322,15975348776832025886761),(1323,108210298305266000844955695),(1324,139103590383780),(1325,869298644079460514),(1326,851279847053607069),(1327,990895282853224595),(1328,9224371956933029675165),(1329,1148538865957093533),(1330,139103590695076),(1331,224855966892036),(1332,16711909591),(1333,14899929286),(1334,101167217918125),(1335,16711688361),(1336,16711868509),(1337,1121499673590669476),(1338,136901949841589),(1339,1139536614974136489),(1340,4685896368825353822246),(1341,1148555359906676919),(1342,140203706245310),(1343,9187442420738211446838),(1344,15101313239),(1345,990895282651799692),(1346,16711753912),(1347,62870636653085369849487502),(1348,1711436584052031539),(1349,7674624745369370738828),(1350,125908847100037),(1351,9371909852130196578344),(1352,137454121574547),(1353,11946664083),(1354,140203706269883),(1355,1441187618913329169),(1356,76169411045734638519992476),(1357,14905541226988472623148),(1358,2040033),(1359,139654687866976),(1360,14765719621),(1361,1441220604597764125),(1362,3137895),(1363,13134568226422339821604),(1364,15973589168),(1365,16711868600),(1366,869295895300292753),(1367,9334921797192467628192),(1368,936844940499099784),(1369,16711950520),(1370,127008962560166),(1371,8302007728900404797638),(1372,38387896201692564689477661),(1373,127008760733831),(1374,869295895300382880),(1375,1121520015763841207),(1376,60150848751903525773131908),(1377,71632692189851553521778756),(1378,8117414164280978440349),(1379,314470321470415540720478142508),(1380,11363464594523140005933),(1381,67401451830201503955099716),(1382,1071983720276615343),(1383,139101979844796),(1384,6789217068525882196125),(1385,139104999022653),(1386,869298094524874912),(1387,1013431976446255264),(1388,1013428677844271264),(1389,1013428677844263072),(1390,7121271975400583848096),(1391,1585335794821341201),(1392,869298094524874897),(1393,8781474434586324025489),(1394,1139531664621764789),(1395,1441187618913361937),(1396,38387195225417763256680495),(1397,307042075775556673538286297134),(1398,990895284665188509),(1399,139105000005820),(1400,125908041703600),(1401,9334921797192333410464),(1402,140203706310846),(1403,140204511650014),(1404,124806919266468),(1405,1148539962448511138),(1406,999903582626250897),(1407,7674714826158011121799),(1408,1076461478293684399),(1409,101167352160431),(1410,314473646274736963223181312038),(1411,1148541614534877394),(1412,1139536614974324900),(1413,8117414159882596360325),(1414,13208332683068834390054),(1415,8781650092566125265041),(1416,136903694672053),(1417,1148554809681158351),(1418,13208422760010325221414),(1419,8301904129064263057570),(1420,136902084042816),(1421,125909249663177),(1422,1139516821281816738),(1423,130857387729094),(1424,1720444885033402430),(1425,9297978754048064987190),(1426,1148539963522252962),(1427,14020088513050138124341),(1428,125355601207437),(1429,118209647976595),(1430,1616849443582427172),(1431,7121262956098378498064),(1432,106115154485405),(1433,4686035998008270356542),(1434,107598235323386769858469924),(1435,1585336894333083677),(1436,106115690905654),(1437,869298094457921700),(1438,9408956492909435797708),(1439,1139531666500985033),(1440,127008492937417),(1441,9335043392732535292066),(1442,297266164587872260),(1443,193528878342238),(1444,16980418723),(1445,864779643436367888),(1446,130873230560288213114888228),(1447,1585320401457192977),(1448,108202698242201285109932073),(1449,115461677160245397711233118),(1450,9408965499558397796542),(1451,139103590383803),(1452,136354408882380),(1453,1139547059663855817),(1454,981897982156210240),(1455,14094708658021262041135),(1456,1585335794821480477),(1457,74961075566961964667256977),(1458,1148554258851373213),(1459,1148524020469465248),(1460,106115624263861),(1461,136902083149888),(1462,14765711561),(1463,9335092953770523852962),(1464,68916889231292180689322141),(1465,208915598762076),(1466,1013428677307343008),(1467,1711436584052031547),(1468,1720444884831576111),(1469,1720444882952527919),(1470,76473081477288130128396445),(1471,4686035998008270356540),(1472,1333122667058069511),(1473,108202919607636519910301769),(1474,8412706209390170570952),(1475,106115355779234),(1476,37480722203630075017445425),(1477,139103322177732),(1478,32038895664264827462058000),(1479,66498852647183993585401929),(1480,8412697201091672654024),(1481,8412526037910505988148),(1482,41786274258950),(1483,1148554809681100897),(1484,519972560299795235629690440237428496515116),(1485,140204712902839),(1486,1477236208014221353),(1487,1603340298196131876),(1488,15385134053259932745778),(1489,14020966716625669070893),(1490,14020088501504192159789),(1491,1711436584052072507),(1492,1616826354777866278),(1493,1612345848116297735),(1494,77077433585028865186873501),(1495,139105000005852),(1496,139103590645979),(1497,119688342092277903713206338),(1498,139101174423733),(1499,1396220891536703526),(1500,140203236393136),(1501,13134568226422474448964),(1502,980480551227314684194674253890),(1503,9408978994413220331682),(1504,139102986346669),(1505,210015244607582),(1506,140202632118434),(1507,115465033918169381509677135),(1508,14765711556),(1509,139104999932013),(1510,139102986404013),(1511,123709958095049),(1512,14094897809210108289103),(1513,14020088513049668231213),(1514,1441221708136063035),(1515,12101532540046328537158),(1516,108312969494662),(1517,122408425186410819356295234),(1518,12101532540045925842961),(1519,1148555359436914863),(1520,103366442524835),(1521,1333122667058085893),(1522,16711688373),(1523,1148555359436914878),(1524,14765711429),(1525,10920940921525859852293),(1526,122060220809287),(1527,140203236311206),(1528,4612122919274464043068),(1529,7674633752568625479820),(1530,14093884496543492988990),(1531,9298167939327409668252),(1532,140204712927439),(1533,140204712566957),(1534,14430052485),(1535,1711505855499567196),(1536,932341890627543180),(1537,127008023109777),(1538,972895731106570441),(1539,1148539963723497629),(1540,269902968788186869195566759980),(1541,901327947572958998693593579561),(1542,8523413684433464918150),(1543,1720444885033402462),(1544,855780147206504593),(1545,14905446628855839596585),(1546,62870636653085369849487496),(1547,127008761110703),(1548,981902380337037398),(1549,869298094457921712),(1550,14765744324),(1551,1950128466028929083),(1552,125909249466541),(1553,1121527164602957921),(1554,8707903660211597377704),(1555,129757876101316),(1556,1040457421293019271),(1557,1121527164602982497),(1558,32039855025576994484535300),(1559,1035925232349929606),(1560,139104060448956),(1561,127005875388591),(1562,1126026915805282482),(1563,140204444147893),(1564,140202632265903),(1565,120960776216709),(1566,123709958094993),(1567,127008761307337),(1568,1148544913740783817),(1569,1013423728363954336),(1570,140202833731774),(1571,8449626707038980866180),(1572,1139540462862344349),(1573,125908847050885),(1574,125908578615497),(1575,140203236532407),(1576,17114456254),(1577,1139548160517439645),(1578,9408979014204631015586),(1579,14020088513049668362285),(1580,13134550210372281212969),(1581,17114833071),(1582,1121502422705283250),(1583,118761685926095),(1584,16711925975),(1585,139104932864210),(1586,1873554622812332068),(1587,14497235149),(1588,130855642439849),(1589,13208945174268498165830),(1590,14093884498192558989367),(1591,4686035995257544826909),(1592,16711950551),(1593,999917878962151559),(1594,1013430876934611104),(1595,1148541614803320989),(1596,140204444541154),(1597,1720444884026613847),(1598,16710893635),(1599,139102650998985),(1600,972891332455989384),(1601,14765719699),(1602,140203572125904),(1603,1071986467646464175),(1604,127008962543780),(1605,124807321944247),(1606,139104060408019),(1607,2576128491667288936085707345477676),(1608,15235514564),(1609,15237479035876762239014),(1610,4685968444013859700798),(1611,140204712960188),(1612,7563957791726800871560),(1613,8449559153044570308740),(1614,125907236135081),(1615,140204712960220),(1616,17614238560735380151456110419145769004),(1617,139104865722574),(1618,262474118076966323544475885574),(1619,98967322140813),(1620,120408469905555),(1621,125909249401001),(1622,140200014921894),(1623,125906363785385),(1624,1441220604597878837),(1625,9408654726442077364369),(1626,76473265994280557752893597),(1627,32038969451239472898293764),(1628,465527381693864558343302455483133302521860),(1629,887308094182588581),(1630,14905446628856040898589),(1631,1139536614571540648),(1632,886453928013460644046087569448),(1633,12147966099),(1634,1000345016164241254168213635108),(1635,9335178522162974015650),(1636,14020088513049064284205),(1637,15385147558008279416877),(1638,4612235510914549817373),(1639,144294679032498808326202026140991415001134),(1640,8412679160296561352741),(1641,101167352111270),(1642,101167352111273),(1643,13135149190774271000612),(1644,140204712763580),(1645,139103724937380),(1646,140204712976574),(1647,9408911456363406213310),(1648,14093884498193632993367),(1649,1585320401322975249),(1650,591805162583386717836973244550),(1651,8523413693230765883526),(1652,3984960646211910934569),(1653,130855843766437),(1654,125908847050953),(1655,1008926177124515936),(1656,32039854985043497654992900),(1657,122113314174702019414515753),(1658,7121298999746992775313),(1659,9335183041157442158793),(1660,139104060407987),(1661,262472305979671133941301526556),(1662,119687567288493311217205314),(1663,981897982156111924),(1664,732949363142068962167766679558),(1665,101717107875892),(1666,10920940921526195453993),(1667,130857387704455),(1668,119687567144357779625852969),(1669,1040453574143393927),(1670,11437445230550093045801),(1671,1711436585125814331),(1672,14093884496544365289527),(1673,114855036976131106944147509),(1674,8194826378765837747335423469281321),(1675,124807321936038),(1676,1040455772025577607),(1677,869295895434641580),(1678,970634455147771782262985883654),(1679,123315119627687931564097602),(1680,891803995416363143),(1681,1720444882952626235),(1682,140203236565190),(1683,9334903781686459678748),(1684,9334921800490532733085),(1685,9408870922864898834484),(1686,104465954168995),(1687,15503483006),(1688,140203236565158),(1689,12101532534548367704071),(1690,139105067114692),(1691,1441203012411834397),(1692,14905446628856175190060),(1693,1148540514217672758),(1694,1148519072331612326),(1695,77078245291303855749087286),(1696,17114579119),(1697,9408979010358152175778),(1698,13134568225872583925796),(1699,140200551743650),(1700,7231862353554427674757),(1701,14020088505352482988085),(1702,114859316620739711664037924),(1703,14905446628856040955950),(1704,6198808639032118452264),(1705,9408979010358018146476),(1706,1878099459092267090),(1707,12349513891),(1708,13134550211474074664996),(1709,6494042131851214160008),(1710,102266461036706),(1711,76472675441733133845897361),(1712,105015642783906),(1713,1139532215585308700),(1714,1013431976714690720),(1715,869294794445946967),(1716,67102135280663800927486109),(1717,1071983720075501775),(1718,1648378493358686271),(1719,139103590645956),(1720,7121298999747663904928),(1721,127008761045158),(1722,136354543165644),(1723,123709823770784),(1724,140204377366732),(1725,262472608284899501994368090116),(1726,14093884496541143916583),(1727,74961592098329422049050781),(1728,1148554260462125260),(1729,1148557008100360354),(1730,125907840344228),(1731,1148554259522642124),(1732,76473782331960244600963234),(1733,1139531664621682850),(1734,1148555355477000287),(1735,9187518997881305768098),(1736,188022797295683),(1737,1121496924073304226),(1738,129756131041456),(1739,990912325283455116),(1740,101166882300067),(1741,1117024113858846924),(1742,262463238002884746258285641732),(1743,1139531663682060445),(1744,9335092953769852723362),(1745,8523413677835724046498),(1746,1040432130780610722),(1747,9335169494616445280343),(1748,1139548156356477085),(1749,1121495274603593780),(1750,140204713033935),(1751,17114833103),(1752,140204712779966),(1753,136902083084340),(1754,1076464776895717551),(1755,1144051207502807094),(1756,1121502422502916148),(1757,139103456428220),(1758,837764099563708551),(1759,1148557009845059767),(1760,76471679389618445088997536),(1761,1139516821416157346),(1762,7121289991447958012064),(1763,9335119974269313155112),(1764,106115221610659),(1765,9335083931727190958242),(1766,1121501872546807976),(1767,11843278105419658330129),(1768,76473745636654122702176353),(1769,8818115691462561349724),(1770,1148522920018280610),(1771,139104194371757),(1772,15839125671),(1773,9408978988914655461538),(1774,9408978992213727133853),(1775,129756332417199),(1776,8707894651364350263464),(1777,8707894651362471190696),(1778,1139540462795194525),(1779,10921224648304062013481),(1780,75264155684706096182706273),(1781,9335183031809378451618),(1782,8191178622027722653838),(1783,1013430876934635727),(1784,433311053604868139712348897324),(1785,1148557008703864989),(1786,11363464594523139973161),(1787,138001461469350),(1788,9408979010358152020125),(1789,67102135271651103980363921),(1790,139100771778741),(1791,9150598491436335333533),(1792,1139534415481471136),(1793,124809201172684),(1794,17047494782),(1795,136902620217416),(1796,7748752016770491247400335016730668),(1797,122113314269300151913250860),(1798,15301640288),(1799,11275075624),(1800,139102717714579),(1801,1040442027123286151),(1802,136895640633398),(1803,136904298733751),(1804,139104060186781),(1805,8117414157133615865989),(1806,999912929481719953),(1807,1013423728363831441),(1808,139103053660188),(1809,1071983717659369638),(1810,1441187619047596049),(1811,1139516821281841314),(1812,136904230830152),(1813,76473081477272187074691100),(1814,76473081337668295141376157),(1815,9335092953769517047965),(1816,10920940901734180749329),(1817,125908712800453),(1818,1040435979876753543),(1820,124830114095224165166227543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31ec4ca82f51971 0x13c42148c2d08a2 0x34763358d1c9973 0x74c03582ff038d) (w 0x125a035c2db01b2 0x1e4403580ff187e 0x18842368997159e 0x38646dd86450bfa)) (q (w 0x20643ef82db09c6 0x52c04e847110e2 0x115c530406b90ae 0x1aa0a5c4e30c42) (w 0x38e43ec406b814e 0x13c450941c78f9a 0x12cc27187d9038e 0xdb40028298838f))) (q (q (w 0x16a42f48c910826 0xa661058d730b5e 0x367c65a8b7d0b96 0x124c71587ef0f9a) (w 0x2a740e386090336 0x61a0e3c06b013a 0xd4c56142238446 0x14ec648864106de)) (q (w 0x284e2c48deb0afe 0x38bc0d285cb182e 0x1f142718d9f1c1a 0x38a470787d9100a) (w 0x1824305849104fa 0x2b0e0e3809d00d6 0x257c4ce8cb90a55 0x2b3e2788bc30e62)))) (q (q (q (w 0x340411f81191c15 0x2f0c56787010d6a 0x19ac352867309e2 0xd1c4ff423f813e) (w 0xf7c1a64347868a 0xd8c1ae845908ae 0xf142348385071a 0xd3a1e1c4930786)) (q (w 0x11642be8abb0222 0x11bc01383af0c02 0xebe24983c308d2 0x1f6c2c480a5047d) (w 0x36a43e787c90faa 0xd1c5a9811102de 0x158c48e893d061a 0x369211fc4f1013a))) (q (q (w 0x1ebc1e1ce2f1466 0x340265cc7e70f92 0x1eea6d4c1210b12 0xf0e40487db0786) (w 0xf0c5ce84951b51 0xf0e2b18b4f1972 0x12566d08e2f1c59 0x2941e187fd0faa)) (q (w 0x149c29584b3084e 0x8fc356870f0e9e 0x182c249827d0f8a 0x1ac56184f10c12) (w 0x71e0e3809f013a 0x138c11fcdd11891 0x9c470a87cd1a4e 0x1ac0e383210c16))))) (q (q (q (q (w 0xb3c32141c7813a 0xc345a9816f04b6 0x13c4035860b127a 0x2df40b282988787) (w 0x172c3048493196a 0x8fa14cc4e31b3e 0x71a11fc4e305b6 0x34641a741c7814e)) (q (w 0xd8c3008459075a 0xeb62378469075e 0x32441b78353148d 0x305c427870f0afe) (w 0x9f41e1816f0b96 0xa646cf88230f8a 0x21343f584e3047e 0x18244a3860b153a))) (q (q (w 0x304a1d7c1c700d6 0x6141e1c32905de 0x2b3c0a687010d6a 0x190e48e893d061a) (w 0x1be41e1c3c30659 0x304c4cd46438c86 0xadc15485271536 0x2941918643018e)) (q (w 0x210c41187c51726 0x214c4208db90336 0x251c30584f1108a 0xebc3e5809b0c12) (w 0x71c0358a9d109a 0x37744d1406b814e 0xebe1ae846c838f 0x20644848df30fbd)))) (q (q (q (w 0xeb2321c09d00d6 0x1adc11143ad8926 0x284c47742238e06 0x1f140d285cb1ae6) (w 0xecc41f8d9f1c5e 0x138c1d688c508e2 0x190c410809d0fc6 0xa6413e43ad80d6)) (q (w 0x1f8c1d6860b047e 0x27403588e31042 0x36b211fc643153a 0x37cc6b142998ba6) (w 0xa6466e8d2f198e 0x8fc30f809d0baa 0x137c67f423f80d6 0x331c289851b0533))) (q (q (w 0x1fac66e8af70d22 0x8fc035885b0c3e 0xa66266829880d7 0x357a1d6cc8d08d9) (w 0x2cdc5de43b381e2 0x281a321c3e50a56 0x23a3e2c2f9029e 0x2a9c437499b80e6)) (q (w 0x21843c74a138242 0x291e550878e90c3 0x192431185b11b89 0x89c4374aa18c8a) (w 0x269e4d689a6954f 0x2b0e266845708cd 0x1f7a5a9c09d0f99 0x2e7616d8b7d813a)))))) (q (q (q (q (q (w 0x2ef627180f31541 0x2df2624c60504bd 0x3142646c819177a 0x350465181b1062a) (w 0xa345fd8d791a86 0x115c30343159032 0x44c08a83df196b 0xd3c14a86069973)) (q (w 0x5400580110362 0x3144289854107be 0x316c30f88a719ba 0xf6428d8d52852b) (w 0x191414a8cc71972 0xa3430f8c9f0f2a 0x2746b1429598b6 0x229e14a8daf09c6))) (q (q (w 0xc7630f831d198d 0x21bc62dc5f713fd 0x1d9c3ae867f123a 0x349e04e87da99bb) (w 0x1f32697ca3b1049 0x350e053809d1476 0x1fbc6a9c2711b91 0x138c07982db1542)) (q (w 0x21ba550c0a71a86 0x2b4e1138ce915a6 0x89467c88130c89 0x2662409c2671bee) (w 0x204a3b4cb0d0ed2 0x138c6a1cd9f062e 0x48404e87e31abf 0x53441085850a7a)))) (q (q (q (w 0x11942ac4da18ed2 0x35bc3108e329b5b 0x2ec47194dc5975e 0x30ac61385c908ca) (w 0x34fa5d8c6090b52 0x2fec30f8c370fde 0x362261bc28d014e 0x37f45c38c5d0bfe)) (q (w 0x2c6416a827717c2 0x11b41a9878c9633 0x19023c6c5fd0b3a 0x21bc2fe85f519ae) (w 0x4843af84d510c2 0x30c43c6864499af 0x1d7c26a8cd7054a 0xedc50c83a88f1b))) (q (q (w 0x335e20f85e69433 0x2bda69fc43b1aca 0x26843c64d6589fe 0x36260aa8b0c8f1b) (w 0x2d0a6e4c51b1a81 0x2f045fc8cb91bb6 0x2fe6146861f09aa 0x162409183570a99)) (q (w 0x32e658e8d8a8a9b 0x2c325dec2db1779 0x3142507c9ad141e 0x228c0d84d8b861e) (w 0x17ec3118a771aba 0x16bc5c248a38b52 0x371253bc7ff1272 0x228e5a48baf1146))))) (q (q (q (q (w 0x181a5a4c45119e1 0x91a31fc24b0c7e 0x182c4bf8cbf0bf6 0x14ba123c5a9175e) (w 0x113c21d83531596 0x13546318a771716 0x10ec6f74acb8922 0xd3a53bc4d514ee)) (q (w 0x2f045a143df87be 0x318e01e80ec9717 0x35766288dc91ba9 0x37260d282110045) (w 0x2d0c67981d71979 0x12cc25b86eb1782 0x14ac29383e50852 0x33ce65e8cf29687))) (q (q (w 0x374621684bd0a59 0xbc46eac1fb0655 0x2e240c34cf399e6 0x19cc09185510756) (w 0x154637583551a66 0x2e263f18b9b0f99 0x138c6b187e30a36 0x358e1b1846c9737)) (q (w 0x8a6eac2f51ba9 0x6c2011c093039e 0x16742ac4ddb8422 0x2f865f087ea9bdf) (w 0x218450985fd1795 0x1d0c26248618ebe 0x284e5ca878e8e87 0x24f448e810d0a55)))) (q (q (q (w 0x2f2e03b8dc8821b 0x10143d4867d13fd 0x7fc1964dc997a2 0x1741b64df3856e) (w 0x35b66b6864e9bfb 0x3302706c6670e0d 0x24341ba8cc18be6 0x385621683cc9c1f)) (q (w 0x114435388e90e3d 0x24744868e0f0bde 0x1a9e49e8bc3135a 0x383e2c783b711e1) (w 0x2c3437381e30de5 0x17aa373ce0f076e 0x27c33b46f383f2 0x383e1b083be961b))) (q (q (w 0x19ca715c5bb1705 0x133467f4e2d813e 0xfd41f885589c5f 0x2b26564832c87eb) (w 0x2cfa71bc375074d 0x32f259fc48f09aa 0x115c5314e398646 0xf1401c83ba94c7)) (q (w 0x38f607d810a9c77 0x38fe21b84410015 0xb962e68dd705c9 0x191a552caa51705) (w 0x5cc13343f987f2 0x6bc0d58b8a9baf 0x19fc30f8ad2835f 0x362433d87731212))))))) (q (q (q (q (q (q (w 0x23ac41d88f510ae 0x36fa33dc8df1182 0x2a844134ad3851a 0x2a844414d899076) (w 0x2e746464dbf91ea 0x357a646c889173b 0x4843b48a4b029a 0x22043f9885d0a7a)) (q (w 0x362464685871542 0x21ea6afcdbf014e 0x2a866af88c11542 0x216c21884f1131d) (w 0xc1c4158bbf0f62 0x1fdc42085871b72 0x1fac42488231086 0x2a8442b8851109a))) (q (q (w 0x94c6e6482b814e 0x19ee415867b0642 0x1b12550c375131d 0xbd45dfc2050ce2) (w 0xca4196812505de 0x19142ce82a50a96 0x17446e34d5f8c82 0x6c410885e90bd6)) (q (w 0x188c31087e71466 0x1d7429384b31abe 0x1a9c3d786f90e9e 0x2a84213842d0862) (w 0x2a3c41f853d0b06 0x20d441b88331052 0x138c49c46a788e2 0x1cec35b89048f5f)))) (q (q (q (w 0x114466e89ff1816 0x10b43bb871f1a9e 0x263c4e686730852 0x13c404f815702a2) (w 0x21a443688750ed2 0x24e62c3837510be 0xca41958aeb1a89 0x48446786f90eba)) (q (w 0x263c216876902a2 0x2d22519c3750b0e 0x12cc271866f0fa2 0x1e8c51982eb1026) (w 0x263c214842d1b42 0x274090853d06ea 0x5343168587013e 0x350a337c76902ae))) (q (q (w 0x13c45c488211736 0x1da40a6866f09d2 0x161c29e8121013a 0x5b46fb86448cdf) (w 0x90c07280530196 0x1dc1088ab113ce 0x138c0788d9f062e 0x1eec04e87db0f47)) (q (w 0x13c44c784270862 0x24e4337880911de 0x19be31683750b0e 0x1eee35789a110c1) (w 0x19cc3548d4f1b52 0x138c6cf80a503ae 0x162404e809f0fba 0x227c478880d11ca))))) (q (q (q (q (w 0x350a337c6a70cde 0x48429e8587100a 0x1f642718769029a 0x235c4188867013a) (w 0x20ac453866f11b2 0x1eec0c1466f8cf6 0x353c18b8813029a 0x223c45e809f0ce6)) (q (w 0x138c2c281210a7a 0x367c0eb809d0faa 0x1ff404e87d509c6 0x22ec33d8863014a) (w 0x20ac33788b9105a 0xa546d78e2e8cdf 0x12dc50b4295851a 0x26c53383cd08a2))) (q (q (w 0x1ec43d187cb0d4f 0x109c214842d0862 0xa5442d84f1131e 0x161442287eb10a6) (w 0x1fdc42088491046 0x19bc428884f109a 0x80c63242958cf6 0x23ac3df81210f1a)) (q (w 0x19ee54e883a8cdf 0x1c443b5820f1431 0x23ac444878d1972 0x161c1ba84d51032) (w 0x7e42dd8ae28d53 0x5340c383b71b3e 0x19bc357876b0fbe 0x4843c6809d0ed2)))) (q (q (q (w 0x206447588710d52 0x19ec2c380a7153a 0x23d2337c29509aa 0x19be14a866f153a) (w 0x19bc354ca9d1181 0x1614565466f852a 0x214442788491046 0xa5614a866f10ae)) (q (w 0x98450782eb13a5 0x1e3621686a68cdf 0x21c46d3898f0852 0x20ec3ef8585014e) (w 0x237c45488fb11d6 0x1e8e14a818d06ea 0x2b923d8cc37107d 0x19bc152874f168e))) (q (q (w 0x2094136822f141e 0x20cc3d884f1014e 0x2e2a337cb191062 0x118431f47b19606) (w 0x9b4588822f0f62 0x30dc43a88210c7f 0x1a9c3e647b1814e 0x10a4053885f10da)) (q (w 0x161c278898f085a 0x15043d8866906ea 0x219a3d8c295031a 0x15043d888050c7e) (w 0xa543d1866f014e 0x19be1368a0c8c7f 0x21aa3d1c4291731 0x23d440680a70cde)))))) (q (q (q (q (q (w 0x218a31fc63f052a 0x23043fe80a70cde 0x345231fc63f052a 0x1c3c35b88cf0646) (w 0x19be05285850e32 0x27923d8c16d1155 0x22a433783a9084e 0x2f040d7858511f6)) (q (w 0x6343ef822f1032 0x19be1ba89691212 0x26b4195864d076d 0x193638c870f0e06) (w 0x38dc1aa83571859 0x30f43df82030c9a 0x19bc27484f709ea 0x25a45da89091112))) (q (q (w 0x18fc26a80a710e2 0x161414a88fb1152 0x230447a883b11d6 0xa542488a76852b) (w 0x1ac429542958c7e 0x193603582948c7f 0x2ed4337c0a710e1 0xca44c5896c8d63)) (q (w 0x1d6c3a78703127a 0x24145cc47bb85e6 0x1bf4214893d13da 0x2cdc29583e50df2) (w 0x2e2c0eb87bb1686 0x15423ddc4f10b12 0x24f43708cf3132a 0x1d4c38186b70ebe)))) (q (q (q (w 0x100c3ad87510e9e 0x1eec2598ca30a4e 0x23ec454862d05e6 0x6343ef85891032) (w 0x2a6c511455189e2 0x37541918905197a 0x149c3ad87030d6e 0x2946198b8b0966)) (q (w 0x13c42a88871045e 0x1ac444483151212 0x162440c88fb1152 0x6343ef883b11d6) (w 0x237c46082950c9a 0x80c218863e862b 0x294430d8b988aa3 0x2a6c11489628c7f))) (q (q (w 0x18fa114c1ff1826 0x18fe381893d1baa 0x1d6c3a7835506e2 0x16242958713131e) (w 0x18fc3a7464d89e2 0x32f4194463f8eb6 0x7ec3d146b19baa 0x24146e8852b166e)) (q (w 0x24f44f6895f030e 0x162437c86fd0e02 0x1bac54d86b08f47 0x10a4216863f166e) (w 0x18fe6f984f10c9a 0x247449e8123159d 0x162437c87010f46 0x21b43e6863f09e2))))) (q (q (q (q (w 0x158c42f80a710d2 0x209231fc06b0cd2 0x29c431464d814e 0x634326863f0d63) (w 0x18fe14a806b0cd2 0x18fc326c0a710cd 0xc5414a806b0cd2 0x1e8e05388748c7f)) (q (w 0x1ac334863f186e 0x1aa31fc295062a 0xa5418a863f1632 0x30ca31fca9d062b) (w 0x20645c5866f045e 0x18fc14a806b09aa 0xbdc32947bb862a 0x28a40d847d18c3a))) (q (q (w 0x18943138c170af2 0x171c347865f0bf6 0x248c59343098612 0x1ff668988528d1f) (w 0x2c9a404c5c9163d 0x28c447d480d927e 0x25144d78b9e9027 0x20862c785850242)) (q (w 0x27ca409c8131199 0x54a15fc4bf057e 0x27c336414f829e 0xbe40ac8b0482a7) (w 0x2c5c1628b8682b3 0xc7a162cabd15aa 0x454303431f83e6 0xfc13341138226)))) (q (q (q (w 0x218616c8bcc9057 0x229e03b88b31b81 0x229c040892f1c45 0x3b4240803d0736) (w 0x116c1ec80bf060e 0x13f43ff8489136a 0x3ec3ff848b1032 0x229c13888d0914f)) (q (w 0x3ec4538801155e 0x123c5d78294914f 0x1884264898900d6 0x3ec700817b114e) (w 0x2064423883a8993 0x132607d84c91c2e 0xa52453c26915e5 0x229c03584d50216))) (q (q (w 0x38ca085c1a9108e 0x2b7423683331a7e 0x17fc2648b1d0c7a 0x13544bf85fd09aa) (w 0x42467b41a98216 0x135414a8abf091e 0x42c0d488a700d6 0x385c40c4109908e)) (q (w 0x42c07d81088217 0x385c3f688d08213 0x26640ec81868217 0x42408541a98242) (w 0x42e20d85e68213 0xa562ad81cb0d9d 0x106e20980110735 0x15e2264c4cf14c5)))))))) (q (q (q (q (q (q (q (w 0x229231ec5d3071e 0x1af2423c1ff0572 0x34c2452cba3174e 0x37d2453cd25007e) (w 0x2be42ba492f857a 0x2ec17449398282 0xa5e14b82e88177 0x12d41e640cf819e)) (q (w 0x1c9e0fe872685d3 0x263a49fc4bf1445 0x2ac41749698862 0x44408a857c92db) (w 0x4440078ce69317 0xfbc67d4111822a 0x13e63a484f8935f 0x1d2608a810f1611))) (q (q (w 0x260a27cc5bd09f1 0x108c66f440b8816 0x276a211c0ed083a 0xe6a087c115021e) (w 0x134c21f41158826 0x1fac16a8be0887f 0x26ae4d586d2936b 0x1b5a4f2c5051501)) (q (w 0xfcc2994a0d94ae 0x28666ab87ea941f 0x2632299c4c70a65 0x12cc236498d89ae) (w 0x28ce11786069453 0x74c2af81c91589 0x11ce2398aa083a7 0x64613581670321)))) (q (q (q (w 0x9ae2fd83f707f1 0xfde37d89230c75 0x21ba1fcc9231a99 0x157e4d089231512) (w 0xa421fcc9a107f1 0x1e8a528c53d0b0a 0x121c46a860b04da 0x10b425d852c94af)) (q (w 0x29de1c7880894c7 0x6940e081cd0fc9 0x216c52b86088fcb 0x271c4624a579212) (w 0x242c15a83f89513 0x12cc04e87e309c6 0x2af63048908955f 0x2afe0e68c270fc9))) (q (q (w 0x1f9461180b70f05 0x11942aa836701ae 0x50c0e481cb157e 0x1f8c54e88e30476) (w 0x373c54b4555813a 0x1e421e808e8f07 0x161c3c187c301e2 0x16ac0058de911f2)) (q (w 0x11b464884570ab2 0x1f0a047c36b118a 0x1bec0058a971022 0x23c55784cf09c2) (w 0x1f8c471862d056a 0x138c65f408f813a 0x94014808f1216 0x1f8c54e823b0aaa))))) (q (q (q (q (w 0x124c08b888d013a 0x20440054029907e 0x2a0c047c4cf09c2 0x9415a87830f86) (w 0x5242c4890b0392 0x23bc5948315028a 0x223404e87e30052 0x235454e823b022e)) (q (w 0x20fc24988c5090e 0x23540538db68053 0x2892014c029090e 0x15561b383159922) (w 0xa648480291579 0x2a5a3c1c2b512c5 0xf121d8c4310762 0x80469c43c59c7e))) (q (q (w 0x28c405388d48f87 0x260239bc7371023 0x24224c0c455005a 0xa652b80290e6e) (w 0x1cde68d82350361 0x295e27084cf0015 0x31d2541c38f156d 0x11642354aaf89a6)) (q (w 0x2af6156814e956f 0x19ca55fc32319e5 0x76c3608ac5814a 0x68a565c32d0652) (w 0x101c2194acf83b6 0x14c2203c52d0a4e 0x254406c4433891e 0x22bc5c3495181a2)))) (q (q (q (w 0x2b761f1835a915f 0x38ca23dc4fd08f5 0x133c2344ae38a22 0x10ce26b843295cb) (w 0x28ae29f8a2b163d 0x139a575c5b31b29 0x2dfa579c3cf07b2 0xe0c0054af989e2)) (q (w 0x271c3dd438b8716 0x29c50888409607 0x1e5430484930c7e 0x21643f58db10532) (w 0xc7231fca311096 0x36bc14c431d8fd6 0xc7631f8859063a 0xb94577463f9a56))) (q (q (w 0x138c14c8db118aa 0x216430f87eb0c7e 0x36ac41142e5863a 0x18fe4af8764863b) (w 0x21423cac9c71091 0x1e344c74a1180d6 0x138c14c87cb0806 0x21142c38375048e)) (q (w 0xb9442d84f110a6 0xe8442c87bb1046 0xa6642c8a110f2a 0x9cc172c0a71081) (w 0x212a14cc60b0532 0x90a14cc2991462 0x30042ec478d888a 0x1b8c3b686c88f2b)))))) (q (q (q (q (q (w 0x2166243884a8d93 0xa6614c8a9d1099 0x17624fdc9fb0675 0xcf22f0c5e1041e) (w 0x2bd46114a1181ee 0x2c16163833a95eb 0x215a584c519180d 0x29c6dc4b119462)) (q (w 0x182c42b8b111096 0x17842f54b1190ae 0x1eb436487a88bc3 0x172c2dc46c98ca2) (w 0xb1a58bc2c705ae 0x18ac0798ad5041e 0x2bc62208af09633 0x2c7e1078b1d1b95))) (q (q (w 0x38cc594c5ab184d 0x2d1e07980e89687 0x2d2669288a70731 0x2dfe053831b1081) (w 0x33d200dc01b010d 0x14544f040878442 0x35b43294b898b9a 0x2e7e0788dfa9737)) (q (w 0x148e27984290a45 0x383a5e0c23704c5 0x33c25f0c047070e 0x3e42984c078b7a) (w 0x260c15c82fa8a63 0x194c60781e71a46 0x194e37586f50c2a 0x1c7a37ac4cf14c1)))) (q (q (q (w 0x133c6cb4a618cda 0x30de5d986429817 0x24a22ec0bd08b9 0xb1c48b409380e6) (w 0x2f22106c20d1166 0x11dc332491786d6 0x19ae04f866a88ef 0x7aa086c4f10219)) (q (w 0x3920e1c2930386 0x8d405a82670102 0x30f604e87d683d7 0x158c3734c559096) (w 0x247466084748dcf 0x10645aa4c65935a 0x17c20044198732 0xe3468c405f86d2))) (q (q (w 0x272622f89c896ab 0x19e222fc45f13b9 0x19e629f8459053e 0x14fc0b78c210361) (w 0x93a4eec6790026 0x368c09e855b03a2 0x14fc009867913ba 0x19a445541d1845e)) (q (w 0x277633488188cf3 0x4263ac10f0221 0x181c22b8e33144a 0x15dc1cc8267053a) (w 0x305c61081b1045e 0x32e62e48c750a7e 0x33060b981411155 0x33762ae85750695))))) (q (q (q (q (w 0x5cc66e86691981 0x14fc0e88cb90afa 0x50466e4cb998ea 0x15ec2bc8173069a) (w 0x330663a81d10a7e 0x32e45aa83650cf1 0x2d560e8853f1982 0x74466e81410cf1)) (q (w 0x34620e8c9dd0a7e 0x2d540e88679872a 0xb7c12741d18a7e 0x4f42db49dd827a) (w 0x296c09e8b3a8b6f 0x38cc2ac4b3b85fe 0x994117828496ab 0x80c5514cb984ce))) (q (q (w 0x76c1f389829983 0x2e9c19683290c76 0xf4c28e43e79746 0x2944e643d3879e) (w 0x12d46504ba78136 0x32861f285270a56 0xae419381bb0c69 0x24640f38c0e864f)) (q (w 0x131c269879099bb 0x339e2838a8099bf 0x1bd2679c0f91c3d 0xc1459d46f588ae) (w 0x108e28d8422860b 0x2d1a59dc5871c6d 0x163c1ea4b47860e 0x21e62c3887887ab)))) (q (q (q (w 0x1c9a07ec0fd0419 0x262c5b741a18342 0x6860d08cce841b 0x194a393cb731149) (w 0x2dcc1f346539786 0x25440e480d887cf 0x16343fe48a5994e 0xd7e1af8b288ffb)) (q (w 0x32a24c5c6251ac9 0xc4c5924b29846e 0x2dce15c8ae696df 0x17ec51a81e90af5) (w 0x32a621d8424946b 0x1e141e684f51735 0x126c31b4ccf9a3e 0x16cc2004cf58c2e))) (q (q (w 0x6d42a5406980d2 0x441c98808836b 0x31da1c9c53f144a 0x352404c4d70922) (w 0xc2c18082c700c2 0x5540df818281ab 0x1d8468841bf8242 0x9c450e476185e6)) (q (w 0x141c5078ad8943b 0x2b662258bf2941f 0x6c23fcc5030ff1 0x322c4d28bf39956) (w 0x180c11a8bf2934b 0x31de1678c5297e7 0x269613082351349 0x2b761d48add074d))))))) (q (q (q (q (q (q (w 0x3412299c5010a65 0x2c4c5a44c8b8b12 0x32ae7068adc9627 0x12c605b84cb0961) (w 0x5f6371870302f9 0x3032265ca9d120d 0x47459a4c0d8732 0x2cd610184a2823b)) (q (w 0x198257ac5c715e9 0x238267bc6250a26 0x38fc1de44cb8996 0x33ee2718bc8877b) (w 0xae42d083f70659 0x13c466e43f783fe 0x344e3098a7a9a0b 0x333c1e388170f15))) (q (q (w 0xdc45eb43c78cee 0x2c440bd8dcc8f17 0x2f5e1b4846e902f 0x14ba68ac21b1bb5) (w 0xa8438045078a0e 0x1a9c5d38cfc8a5f 0x211442980a5168a 0x276a353ca9d109a)) (q (w 0x34663008c9b004a 0x10341ea822d1741 0x285c15582f50ea2 0xfdc57c8a0b0a4e) (w 0x8b6278861512a6 0x375462b8bc71731 0x1c0c491891d127a 0x18543ad87510e9e)))) (q (q (q (w 0x260c60f87ac881b 0x37242954b999732 0x1e6462b4ba189e2 0x37523ccc2b903fe) (w 0x2e6448c8bc792de 0x10345d086eb1536 0x2114429822d096a 0x13c4495881704a6)) (q (w 0x2a7442686150f32 0x205e14c8b111086 0x307e6ea896f1a09 0x1be4380895f0219) (w 0x46e08d88469a3f 0x263c2168983180e 0x114427880a50b0e 0x12fc4b04c0793fe))) (q (q (w 0xbcc19449618576 0x740af8cc49a47 0x1aac0538c1f17aa 0x363c411415f8002) (w 0xf343758c2d02be 0x1adc4af852b0852 0x1eac25a84bb0e06 0x16ec67089530f5a)) (q (w 0x29c27888411846 0x212c63c885b0c2a 0xa6442288530fd6 0x210c54e884d1092) (w 0x1aae51885631622 0x33162148371131d 0x24ac2288d2b9732 0x13c440b8c1f0f32))))) (q (q (q (q (w 0xa6442288530c2a 0x2c444218a9d109a 0x216c5bf8af4902f 0x66c4118b93102e) (w 0x212c4278a9d109a 0x14fc243884b05ca 0xb9642486090d56 0x216405388170639)) (q (w 0x212442785830c12 0x25ca18ec2e510a2 0x1b9a355c42906e6 0xe9c40bc70f135a) (w 0x21342c186ab108a 0x167c2a446ab953a 0x114450b4973885a 0x25cc3554b9389d6))) (q (q (w 0xa645c985830a7a 0x1cd2355ca9d109a 0xd5c61685830852 0x214c5c986ab06aa) (w 0x1aae54e884d108a 0x214c4b9c4bb1859 0x213435584b5108a 0x1ca269fc299153a)) (q (w 0x160c4228d3f102e 0xa6435584bb096a 0x2a82355ca9d109a 0x1fdc35584ef0852) (w 0x2a744268a311096 0x2144424884f0b06 0x2eea18ec31d05ca 0x2cb45c146ab9382)))) (q (q (q (w 0x197c65685bb029a 0x17ec301853b022e 0x16ac51285870ac2 0x66c7198cff1046) (w 0x2dfc4208c5119ee 0x7c59d4729814e 0x301a353c70f0d4e 0x1a9c48e88cf05de)) (q (w 0x263c2cd842d0852 0x214c4118587183e 0x2c444218299108a 0x1a9e54e884d09e2) (w 0x12fc3c389350f95 0x98c1b58a0b02ce 0x26945f98c9d05d6 0x21343f58cd51b26))) (q (q (w 0x9cc14c8615153a 0x1a9c54e884d09e2 0x1ca442d80a71082 0xb9442888490fee) (w 0xa663048859063a 0x182414c83a1128d 0xb960308a8a8533 0x14b218ec9d901c9)) (q (w 0x15dc33246a7897e 0x10a429545778902 0xaec1f3852c8e53 0xa6442b4787897e) (w 0x1f2e25a89de8533 0x22fa0bcc03702f1 0x18a415147eb883a 0x1fde16a88ae8547)))))) (q (q (q (q (q (w 0xa6240bc6151385 0x10ec2f4482394b6 0x83c6b88c1903e6 0x2e2c0d785af0c42) (w 0x200426a8c311312 0xb5414c41af85aa 0x296c1638c5483e7 0x14fc61042d59002)) (q (w 0x8ac17b86be9083 0x32c121422b8c3a 0x3ae03b80f101d6 0x1afe16380fd1ab5) (w 0x11a4236849306d9 0x21162678a429087 0x3c40658c11058d 0x19fc0be89f68197))) (q (q (w 0x212618582c682fb 0x100622285af0801 0x2d7228ac5151679 0x1e6c14c484b9686) (w 0x21362498c4c8f37 0x22d20dfc585037d 0x28ec43180a71462 0x214605388b4909f)) (q (w 0x2c5a427c9c7109d 0x17746f143338666 0x214e2e38a2a8bbb 0x2eca42bc09d0fa9) (w 0x28c441748598cda 0x24bc4df8cc890b7 0x22fe4e38e06915f 0x12c24a3cbe50531)))) (q (q (q (w 0x134c4bb44b18a02 0x26261c383ba8a03 0x3924d2c5170901 0xa62210c0e90842) (w 0x864575426984d2 0x201e40382988433 0xa62280c48f0a01 0x1d40fb49bf9662)) (q (w 0x1bc417d407582da 0x2e1c1638aec85f7 0x33b2107c0f3041e 0xf943a146f18966) (w 0x165625d85949387 0x219a17dc6b905f5 0x18245d889d98922 0x27664ec86089457))) (q (q (w 0x3382521c09f19e1 0x31e443a8615101a 0xa64439885d0b3a 0x19f462d8240901b) (w 0x33843d687a90cfe 0x2a2e429887494b7 0x62455a836f14b6 0xad4406855b022e)) (q (w 0x217430589a90532 0x1824243886514de 0x308c2dd8a2b10e6 0x22920c4c53f13b2) (w 0x2d3c597480d81e2 0x124c0e480d910c6 0x16742ad86cf052a 0x1f3431b86350966))))) (q (q (q (q (w 0x109c2ce8de08393 0x257c30a87170c66 0x33843d389230f56 0x6c2319c8750b76) (w 0x36406980610536 0x2d3c3d98b2f010e 0x18cc259884f0b96 0x6243f781c9054a)) (q (w 0x1eac4af84f10c2a 0x1e9c49189c50f9a 0x14fc61185bb19c2 0x27643f888750532) (w 0x9f451588730c12 0x17aa043c1890c16 0x121c43241c987e2 0x21e30480870c67))) (q (q (w 0x31e443a84f112a5 0x14fc4ec8c230b76 0x2a2a367ca3110ca 0x28ac43986cf0c2a) (w 0x1bac0af83cc8d9f 0x21742958429168a 0x6c4018823118ba 0x172c6108c0d14ba)) (q (w 0x1c0c35b895f0b92 0x338427887ad0f56 0x218c43287f110ea 0x12ec3e68493090e) (w 0x158c36784bf096a 0x182443687ef10be 0x308c2dd8a2b10e6 0x624412853f13b2)))) (q (q (q (w 0xf0a043c0870476 0x333a0afcdd51a9e 0x347c49e895f07ca 0x19dc0af86f90e02) (w 0x13c4052809f0ce6 0x23fc456848711a6 0x66c304883d0313 0x242c0e882990ac6)) (q (w 0x2a421e1c53f18f2 0xfc444a8463147e 0x17242ad85eb17b2 0x308c0e8819b0bba) (w 0x117c00a46cf8a7e 0x117c1b5834a88bf 0x1b3c2d685ab0362 0x14fc61185c9182e))) (q (q (w 0x35c52d87d68d9f 0x309414a81170052 0x28e4513859d0ab6 0x38cc61a8613095e) (w 0xdbc175846508c6 0x5cc33c8c2904ce 0x172463c85bb0d9e 0x14fc611819b056a)) (q (w 0x32d206bc1d10532 0x16b400581b10c52 0x35c6138c47144a 0x308c0cd85c9182e) (w 0x1f5a06bc1d10a7e 0x296c40b808d01e2 0x113433c8abb007a 0x2f6408b802907e2))))))))) (q (q (q (q (q (q (q (q (w 0x156c1da85eb052a 0x2ad42d6836f0ab2 0x8dc11a825b0362 0x147c30580d7044a) (w 0x172460b8c790b76 0x308c0cd85dd056a 0x35e0e882990a7e 0xf0c06b848718e9)) (q (w 0xfe43a840d78c12 0x2ec406b425b8a4e 0xa7c0d840d7810e 0xa5606c80d300c2) (w 0xa5415289ef1849 0x2d3c26787b51696 0xafc491895f0f9e 0x338427887a70f56))) (q (q (w 0x1fcc2dd848710fa 0x308c2e4884b08ae 0x2ec444586150532 0x182429f8c79111a) (w 0x66c0e88c1710f6 0x21c51d80d70a7e 0x2d7422b884c852b 0x28ec2e4829506be)) (q (w 0x35c29f8c23010e 0xa5654e88e081af 0x16a43048dad048d 0x20343ec435f8a7e) (w 0x37842e4844d013a 0x14fc6f185e30ab6 0x2641a543b58532 0x369411a829f02e6)))) (q (q (q (w 0xed204ccc170362 0x118c1b580990b5a 0x124c402836708ca 0x74451d835f0a7e) (w 0x23c4a840998922 0x1c0c54b87b901e2 0x2c9c04e87a10fb2 0x16742d68ca7004a)) (q (w 0x2646138c89188e 0x21fc47182b50c2a 0x74414c84911062 0xa5429f8c791476) (w 0x35c043860906be 0x299a043c0870336 0x88c38c408f813e 0xae4361409997ba))) (q (q (w 0x291c259855e81af 0x24ac25a8d2a8447 0x13c430a8af9183e 0xd7e04783cc8573) (w 0x14ac1f284b50852 0x267404f8d7b0a4e 0x88c3888751014a 0x17d43e942238b12)) (q (w 0x12d43c581a9030e 0x1b844f688dd10de 0x1bf44d0875f0abe 0x26921dac1210df6) (w 0x2ac14c43c3871e 0xa5415a8a968157 0x1acc37f817b0f76 0xe840908203030e))))) (q (q (q (q (w 0x1a92226c8d70b12 0x158c6998d010cd6 0x15f2257c5890242 0x30041cc8a571922) (w 0x3474018878100ba 0x24d4257835306ae 0x60c0fc814d01e2 0x158c3578711030e)) (q (w 0xe84090889710ce 0x2a1a1abc8c70b12 0x2544677821b00f2 0xe66078805d00be) (w 0x266c6d281c50129 0x1e040b980731576 0x115c2ce80f10732 0x32442368b2708b2))) (q (q (w 0x21bc25983530be2 0x268449183f90f1e 0x48411d880506ae 0x11343dc85890642) (w 0x235c3dd8295056a 0x21c51888c710ce 0x7160bd8e290742 0x12cc1a98c1d19dd)) (q (w 0xfe43c7843d088a 0x2743ec8357038a 0x1ee43dd8295056a 0x38a41d08589089a) (w 0x4840bd8a31118e 0x21fa0e2c08711ae 0x71643381c51476 0x7160e289751061)))) (q (q (q (w 0x7141abc6690531 0x9f20e2ca9d10ce 0x21d43058af51672 0xe660e2823b02f6) (w 0x24f4398854d078d 0x1ab435a875f1246 0x15fc0a689990d5e 0x158c1b7837106ee)) (q (w 0x4745c643718b12 0x6a40c388dd169e 0x1adc33f875f0e9e 0x27fc39d8733123a) (w 0x217c611853b06e2 0x21a4090858910da 0x7141cc84f1010e 0x2e045e98ca4823b))) (q (q (w 0x6a40c3899911ba 0x1e9c35b867f1246 0xdc609085890f5a 0x47415a88470571) (w 0x158c1b88ce10b76 0x4842c4886d10be 0x18540e2808710d2 0x28c4432411d8732)) (q (w 0x2e8208ec11d06e3 0x12d45cc8377881a 0x8b460f87991256 0x267a116c61509e2) (w 0x263c2138691145a 0x26ec2dc43c78fde 0x128c52e81f9049e 0xdbc2bf814d03da)))))) (q (q (q (q (q (w 0x21a42c487ef078e 0x24fa1e3c2eb0b8e 0xbac1e387cd1646 0x2bd4274865b0c06) (w 0x8b443a8b9718f2 0x18b4434886d10be 0x2f9442e80870156 0x4760e2811d0532)) (q (w 0x13c460f892b1a55 0x1f32116c7990b12 0x196c3018ccd078e 0x2e5c63c8af509d2) (w 0x114442e822d10ea 0x71414c80ab17ca 0x21a4316886d10be 0x8b608e85ef010e))) (q (q (w 0x24ac0528cc51485 0xe6422884f10b12 0x17bc436885f038a 0x8b40438869023a) (w 0x29bc412411d86e2 0x347c658422d823a 0x19dc33983cd1536 0x29430a892b013e)) (q (w 0xad457c84b509e2 0x149c49587ca8733 0x13c46708d05021a 0x257c3cb893d0c2a) (w 0x26a414c410d8f3e 0xe640868c56878f 0x14ac2138c84821b 0x28e4380859d12be)))) (q (q (q (w 0x2bd427482eb1962 0x158c0868875172e 0x21c434886d10be 0x9e414c82b5038a) (w 0x217408e88250c16 0x1ca46164399845a 0x1c0425d812712be 0xbac6588a230f06)) (q (w 0x21d45cb8af509d2 0xe642f886150c2e 0x21c434886d10be 0x9e414c82b5038a) (w 0x217408e88250c16 0x218a08ec371045a 0x47608e8127938e 0x21c3dd827900d5))) (q (q (w 0x21cc30484930c16 0x4763048633023a 0x26745ed422d8336 0x57c6ea83719942) (w 0x138c24a4399908e 0xa64035809d0fae 0x622035c11d0cd2 0x8b441e82990ac6)) (q (w 0x444334806b1116 0x182c1388a310c12 0x2bd20c4c1c5023a 0x624485840d8636) (w 0x714518811100d6 0x3472035c9c7023a 0x4462c489990066 0x32c41968399159d))))) (q (q (q (q (w 0x1cc44af86ff11ba 0x1abc35a86b31342 0x1624423809f0222 0x29fc15a89c7116a) (w 0x20bc464889319a2 0x8b40e280870ac6 0x19a414c806b0c16 0x18242438813023a)) (q (w 0x47420681c48313 0x1d443d38e088733 0x27c1be8672889b 0x23743fe86c11306) (w 0x12d422689a11246 0x27cc3cc8c1f1256 0x4842788615056a 0xdda1a2c3450532))) (q (q (w 0x21bc1ea85f70792 0x163c22689a111ba 0xd1452d87991256 0x27cc25a8c1f0242) (w 0x13c414c8615056a 0xd144e388b8868b 0x62404385631292 0x1824305827100d6)) (q (w 0xdde0e2811d0cd2 0x277c0af896f19c1 0x57a1becc1f0dd6 0xdf468f83c99c5a) (w 0x226c47384bb096a 0xad41a289f3014a 0xd1627886150532 0x1c3c35b8de70619)))) (q (q (q (w 0x64533437d8e32 0x2e6c0b987850e7a 0x13c42b1893d061a 0x2f4c5c6417390ee) (w 0x6a40c388dd169e 0x1e5c35686cd0e9e 0x24d41be878b02e6 0x22143e781210b12)) (q (w 0x158c1bb83451102 0x185427882bf010e 0x182c138806b0312 0x71408e86690532) (w 0x20cc086882682e7 0x21c2b188371052 0x1ac0c48615045a 0x19a414c860b04e2))) (q (q (w 0x4360b981c5023a 0x4740e2840d1119 0xd164d088dc82e7 0x4440ed81a30d5e) (w 0xed404f8cb1065a 0x271c4628589108e 0x23bc45889030242 0x8b40438563107e)) (q (w 0x19a414c82b50312 0x9c4086817300d6 0xe640e2811d0c16 0x32c44b7891880d7) (w 0x36ec0b28d72810f 0x446119824e821b 0x182208ec0a700d5 0x121c233417388ca))))))) (q (q (q (q (q (q (w 0x2044035418988aa 0x2c52b8bd68347 0x1e0c00e80a8838b 0x76113825310be) (w 0x2af2054c0f701d9 0x8b6129885f057a 0x367c6dd825d1ae5 0x2b92106c2db041a)) (q (w 0xe1421c425d88ae 0xdde05680c885b7 0x1e0a1bec513172d 0x2c9a1c2c2270242) (w 0x914323439993f2 0x18842668457186a 0x103615d8760848b 0x1d2a1efc00b07bd))) (q (q (w 0x354441e4439814e 0x17247198392889b 0x1f5c206887c8727 0x1134413440d8c2a) (w 0x21f415d87d6889b 0x12564b688c688cb 0x231a038c68500e1 0x1ac24384af814e)) (q (w 0xa8a2afc6090922 0x6c422b8231053e 0x33942e5839314ba 0x25b429f88411856) (w 0x1ac12984871002 0xe842af86090532 0x125214fc3c7023a 0x147c14c80a70a32)))) (q (q (q (w 0x192c429806b078e 0x2892151c55f172e 0x441ef457d925a 0x115c2be845f07bf) (w 0xa64118853f186a 0xa7c14d829d0526 0xa6e24384948527 0xa642e4831f0526)) (q (w 0x1ac129851f0c12 0x157c4a3829f078e 0x30ac14d42938546 0x147c30482990526) (w 0x1ac053855f078e 0x68c20688d28527 0x30ac2dd8b131762 0xa64035811d12da))) (q (q (w 0xa4c4a383a10abe 0x289a08ec609090e 0xf1c08e42938c2a 0x124c2438850823b) (w 0x476304811d00d6 0xa6e24984871169 0x315214ec4ad0a4d 0x8ec11f8801177a)) (q (w 0x27c0ae429f823a 0x9f40bd8d9f03ae 0x94c42f85630c16 0x138c035811d0476) (w 0x21f44e8809d0fae 0x200411380a3053e 0x47411d823f00d6 0x8fc24888c6853f))))) (q (q (q (q (w 0x9f2151c11d0476 0x94c3058d9f021a 0x138c08e823b00d6 0x27419487d7054a) (w 0x8fc400887d05e6 0x436035811d0476 0x43462a84e30419 0xa7c49086f90546)) (q (w 0x47411d823f1002 0x137c6d78c18821b 0x331c57a420d899a 0x187c40085d5041a) (w 0x1244463810d0346 0x43608e823b047e 0x432106c5c11929 0xd5438f410d890e))) (q (q (w 0x27c090815c853f 0x94c42f82f312c6 0x43430442a3844e 0xc7e04e811c821b) (w 0xe1405188471b39 0x94c42f85890242 0x1e841cc4385813e 0x904369867f0ec6)) (q (w 0x26540584399856a 0x1b3436886cb127a 0x89c15688dd05ee 0x203c1ea440d8c2a) (w 0xbac3e28bf50ca2 0x248449e87630f42 0x1b34369867f0676 0x18542a28aa703f2)))) (q (q (q (w 0x266436c87c488bf 0x117c15e822d0d7a 0x16240908697081a 0x32c2116c09f0cda) (w 0x18541798d1112de 0x103458981a2881b 0x4344698c2b0b76 0x231c4e3806b023a)) (q (w 0x21f222fca31153a 0x1256518845f14de 0x172c16388450725 0x94c079849519ca) (w 0x1f5c40089c700d6 0x231c615853f063e 0x28c422f887d153a 0x9f46348e028727))) (q (q (w 0xdf4187851b1a8e 0x182c2e38b9715ea 0x8ec035825318f2 0x2a744638801023a) (w 0x28c151437d9462 0xad42068a4103c6 0x9ec116882e8547 0x21f40798b190666)) (q (w 0x158c1be81a30546 0x1ac08e825310be 0x2334400810d11a6 0x2a74463831f0fae) (w 0xe4c46489c7116a 0x54c35e410d9462 0x1ac053810c823b 0xaf40de863480d7)))))) (q (q (q (q (q (w 0x68e54e88da821b 0x94c42f892f0239 0x9e414c411d844e 0x8b630a8a3c837b) (w 0x279a13cc4d5179d 0xb4c14c42a39a2a 0xc7e238885a85a7 0x34bc1bec0a7105d)) (q (w 0x187435e431f863e 0x9de13b82988727 0x18544f98a69151d 0x12fc4fa440d907e) (w 0x1256719846688bf 0x12b609e82d10491 0x25da2afc6e3140d 0xa622bec4e1090a))) (q (q (w 0xebc24b424b8496 0x17f423543af98ce 0xcf4713833888d7 0x246408286528b93) (w 0x23401c8114820b 0x2363f58061150e 0x245c1b48c0b1709 0x3c452b805d1792)) (q (w 0x177622189b68bab 0x17de2d48e33184d 0x18ce2e78c870cbd 0x2f12253c4a70d79) (w 0xd9c41946538a32 0x121c22a8c668cb7 0x1b2e24989ca8cf3 0x19a605386691049)))) (q (q (q (w 0x19e4367c299105e 0x20dc414835e8da3 0x160c32d46d987c2 0x10a4227847308da) (w 0x20b427086d9121e 0x11ce03588350d96 0x1ca232dc4b51725 0x196c239471789de)) (q (w 0x20d4365882d06ea 0x1c5c36c447380d6 0x196c239891d0e9e 0x20d4365882d06ea) (w 0x1b4404e87c900d6 0x11ce33c882f107a 0x1c9233cca750531 0x1c92365cc5119ee))) (q (q (w 0x11cc63084a90a2e 0x2be441f46d194d2 0xa6428d82b50db3 0x1d8618f88270cd2) (w 0x20f2119c2330531 0x12cc368882f0ec2 0x1d8623984a90e4a 0xa623b1cbf1142d)) (q (w 0xd6c1d246698cd2 0x33143a985830dc2 0x1c1c1e684290e2e 0x29404f86670cee) (w 0x196c38bc7630976 0x20b43b1c2b506ea 0x20d441b88290926 0xc7c41384e900d6))))) (q (q (q (q (w 0x1e5e25d835e8f1f 0x20a428d840d096a 0x209c20182b5106e 0x12d44f947b5863e) (w 0x1ed439247b98c2e 0x19a43c7846908ae 0x20bc239883d0ec2 0x7441247618da2)) (q (w 0x173433182eb0636 0x132439284030e3e 0xc7c41388371052 0x12fc3e484bb096a) (w 0x1e3e46789d28cc7 0x20a43318a8f0ec5 0x20b418f8827106e 0x19a4417806b106a))) (q (q (w 0x1b44417876108e6 0x2492331c9c7107a 0x1032217c59f085e 0x13242678669056a) (w 0x1c94417831f104e 0xdf6368837c881b 0xdf4412831b18a1 0x209c15a8af9107e)) (q (w 0x198c239840d063e 0x19a4368882f107a 0x129a1bec6d1105e 0x17c430c801d1242) (w 0x289c41281b30df2 0xbac18d8d470652 0x20d43f388370d96 0x1b6418f882700d6)))) (q (q (q (w 0x11343e4882f0d9e 0x11cc368866306fa 0x33da00ec31f107a 0x38406a431f8636) (w 0x3561808217150e 0xa62070c2dd0531 0x8ec11c412f825e 0x8e61248298842f)) (q (w 0xa62124c24d0531 0x9b414c424d9226 0xb46168829884db 0xa62127c24f0531) (w 0x9d414c425184a2 0x4d609a829884eb 0xa62117c22f0531 0xb2c14c42318462))) (q (q (w 0xb3616682988597 0xa6209bc1370531 0x50414c413d827a 0xa1611d82848283) (w 0x9f2140c23b0501 0x8ec13f427d8476 0x50e11d814284ff 0x5120a4c23b0291)) (q (w 0x8ec17341458476 0xb86170829885bb 0xa6216fc2df0531 0x29cc14c42e794a6) (w 0x10364d8829886fb 0xa62226ca5d0531 0x245414c447393d2 0x198e5368298894f)))))))) (q (q (q (q (q (q (q (w 0xa62334ca990531 0x28bc14c46cb93d6 0x1b4659582988d9f 0xa6236ccb690531) (w 0x2fec14c4725976a 0x1d8e60d82988ec3 0xa623dacad10531 0xcbc14c47cb955a)) (q (w 0x1f4e11d8cbe865f 0x326a3f3ccc30531 0x32bc14c47f18476 0x20164fe82988ffb) (w 0xa62406ccb30531 0x63414c480f9326 0x204611d8cba831b 0xa62409c99f0531))) (q (q (w 0x25e414c4817930a 0x65e0cb8298904f 0xa621b2c3650531 0x8ec11f482997f2) (w 0x20b65c58298847f 0xa62419c9390531 0x8ec4a842c5858a 0x20de5198298906b)) (q (w 0xa620c8c1910531 0xc1414c41d183a2 0x16de2db8298860b 0xa6241ecc210531) (w 0x8ec68c483f93ba 0x44608882988477 0xa623fbc7f70531 0x210414c41af835e)))) (q (q (q (w 0x91612282989083 0x1b5a14cc4ad0531 0x21e442744ad8f8a 0x212e69a8aee8f8b) (w 0x167467487d31191 0x9dc61e8e1909c6 0x9ec417832114fe 0x1f12426c06b1196)) (q (w 0x4aa3e2c6d30d66 0x1f14417412b85ee 0x29fc03588cb04f6 0xfc42b047c58642) (w 0x6142d581f90bd6 0x213c62885871832 0x334409588d519ee 0xbac05187c5022e))) (q (q (w 0x1b4c49086b3140e 0x9dc44988cd0d9a 0x20bc1908a7f02aa 0x1f1603588cb04f6) (w 0x31442e78aa91831 0xb5417b88d519ee 0xbac0ed833b0d7a 0x9ec417892f119a)) (q (w 0x1f1404e87d701e6 0x9dc113884d11a6 0xb560fc832114fe 0x15bc18085ed13f5) (w 0x17ac2dd859d0b5a 0x55440084270bd2 0x9ec417884f0b0e 0x1f5c079806b1196))))) (q (q (q (q (w 0x9dc42688d3013a 0x1b6c491832114fe 0x18e2428c6df0ede 0xa9430c822b0942) (w 0x77419d86bd0b8a 0x14ec2d6856f0602 0xfb41b9855d0ac2 0x21441d583a906a6)) (q (w 0x1b7c49187150ede 0x1dfc16a8d0d0db6 0x47c33686970eee 0x224c40088cd022e) (w 0x232c2c3892f02aa 0x9ec417884f00d6 0x1f1404e87d701e6 0x9dc113884d11a6))) (q (q (w 0x7e42a1832114fe 0x24844d68a0c85ab 0x237443c86ad013e 0x24bc44988cd05aa) (w 0x213446982270f8a 0x20bc427858704ee 0x29fc03588cb04f6 0x10c404442d58642)) (q (w 0x1b5c46387b703c2 0xa9404f8a9d0a4a 0x224c46688dd0482 0x234c11387c5125e) (w 0xbac35a8689109a 0x6143568921140e 0x29fc0aa884f0b0e 0x232c13d882f0642)))) (q (q (q (w 0x15820f0c27700d6 0x314460c85ab1c66 0x45c09588d519ee 0x248450382eb03c2) (w 0x233416a81850d5a 0x161c13b81551126 0x20bc427806b1196 0xc8453f80a304f6)) (q (w 0x23744d386ac8257 0x5544648cd11332 0x4ac4178227125e 0x29fc42688d30f8a) (w 0x9dc03588cb0642 0x12b2095c27b109e 0x47c08c8a0705ee 0x200458c8c3c823f))) (q (q (w 0x47c43c41e18256 0x1b3436989210d66 0x189c1188606823f 0x8c4165824e85ab) (w 0x120c22a84948597 0x35e15580d687db 0x125625483f30f21 0x128622a84851235)) (q (w 0x12dc256cba70e3d 0x294191456f897a 0xca46f985c59536 0x2e9a2b7c56f1a3e) (w 0x17bc66646279152 0x115424484688bdf 0x31c44a08cde8913 0x12e427c44898912)))))) (q (q (q (q (q (w 0x18e607a84da89f3 0x19720dac1bb0369 0x302232ec6250a1e 0x18d447484bb096a) (w 0x1c7a344c6150c6e 0x1a5e04f89cd07ca 0xde450489cf15b9 0x1b362c387090ce6)) (q (w 0x1b340af8229110d 0x1a22114c587013e 0x1be437d893d1246 0x2c9c1f785a48d13) (w 0x3282366c2b50c6e 0x257c1b846d397b6 0x1b343ce879f0dc2 0x57c5ea86c30ef6))) (q (q (w 0x8a408c86891baa 0x8a62c382b50c2a 0x260a1b8c1551481 0x1ac468468997a2) (w 0x370c56a46cd9196 0xbcc36445c98b92 0x116412b46db82aa 0x1c2615a89708dbf)) (q (w 0x70e50a81c30bc5 0x182a3b7c2331525 0x21f4468812b8256 0x1dee0f088d08eef) (w 0x2d52162c0fb0589 0x1dfe2738e030b52 0x31323e2c4571899 0x8ee1b0804d0476)))) (q (q (q (w 0x42426c60916f9 0xd3c58d80471902 0x320c30084570fe2 0xd840878467151a) (w 0xd3c21b8be090a3 0x43c22c83df0fe2 0x10dc4c4485386c2 0x214c626485b8022)) (q (w 0x213442884e1099e 0x221c11d83c4910f 0xd844268851099e 0x216c1b283d68477) (w 0x313412e860107be 0x8ec55b810f1396 0x111c3bf43c586c2 0xf5c1a783bb08ce))) (q (q (w 0x2adc087834d07a2 0x38ea1a6c3c506c2 0x250a1ddc85b0882 0xd321b2c3650c02) (w 0x8ec1b283610776 0x1bc41fc423b8f8a 0x116422b83de869b 0xefc01b826686cb)) (q (w 0x16b409e85608777 0x5c60b88d72878b 0x214a233c51b0949 0xff449444a588ae) (w 0xeea1fec61512a6 0x1bc66b083bb9056 0x1bc2063c0c70add 0x180c1b083c5021e))))) (q (q (q (q (w 0x19bc46847c593b6 0x8ec2428493109b 0x214e05388d090a3 0x124c46887c50cdd) (w 0x1f9a3e2c23b090a 0x22ac0888c91019e 0x33dc27340cf8c5a 0x1efc2788b631212)) (q (w 0x2a5c29382eb03f2 0x1c0c4af8329065a 0xa9431d87a10f3e 0x33c0038d63049e) (w 0x214c43887fd1076 0x121446883a11292 0x180c6c2862d078a 0x1f1451485610b3a))) (q (q (w 0x8ec247849311be 0x4464ed860106c2 0x19bc182c3050db1 0x1214468810f0222) (w 0x1b2088c23b0926 0x1f7a036cd6314ae 0x25240d88cc10596 0xbac13386d902da)) (q (w 0x1d3c381893d1232 0x1f16278852b0eb6 0x20ea3fec3130cbd 0x33a0c8c1910f8a) (w 0x1ff44848191060a 0x176c3df806d10a2 0x112421b83b90bbe 0x180c3008111084e)))) (q (q (q (w 0xe844ed85610bf6 0x234424788df021e 0xf1411d84850926 0x159c0bf406d86c2) (w 0x1b644a48203030e 0x1adc49e8d61181e 0x13c4295875b0e9e 0x45c1b083c5021e)) (q (w 0x121446881d111ea 0x1efc24788df084e 0x1b409b883b0892 0x33e1d0823b0926) (w 0x33c4848d7916dd 0x11041b083c5021e 0x20da067c23b0926 0x13c449441118956))) (q (q (w 0x2ffc41b41918c2a 0x99a1dcc7511246 0x358449a88130f62 0xee429384f11212) (w 0x12cc230811109ce 0x124c468848f11be 0x446117862d090a 0x33b422c86f11155)) (q (w 0x15642ce8111045e 0x50424980cf1636 0xd8411d83c500da 0x30bc65c4111821e) (w 0x8ec24983bb0bd6 0xc1411781d106c2 0x4dc06781110aa6 0x43c6b0810f00da))))))) (q (q (w 0x23443378361078a 0x1b611d8493090a 0x10dc5778ddf0d95 0x17ec3008ced1946) (w 0x1b448385a90ab2 0x8ec2498361021e 0x124c2718b7c80db 0x149a067c06d0476)) (w 0x1e7c484895f1b1a 0x167415a8d4b15f2 0x223 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220456510603268),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1225023080250851333),(14,1135044006570106920),(17,515044718533180521813973803150),(20,17047003262),(21,108313439338637),(39,1117003217700716560),(42,109962438246537),(43,13208364209366676987945),(47,8707854109071897665669),(52,8117504253867792375965),(53,2040039),(54,15369576500),(56,1765453937969848326),(58,71938096854073946101915783),(64,113260906021007),(67,4686035996357056512053),(70,569512871704852527901645709457),(71,224855966892085),(73,7674638256168252833927),(76,2109610781212800345787967560032273),(84,999905232900202638),(85,1026874047126208553),(93,76169411036720840517574803),(98,1117011469273759942),(99,2576128492271973256361502818246685),(101,58337681410423267861340301),(102,547235391754325861582085693575),(103,139103590654153),(106,544756488549490770724594622609),(107,15089999660526313381934),(110,1004423675800428684),(112,103915459944500),(113,108202698242201286787850313),(117,67103057689934427164221585),(126,66498041319243261519470732),(130,519972560685190729869383577904118933987372),(131,16846127300),(132,139103321989303),(133,1062963875161890992),(134,114859316620756203868667949),(135,15369576611),(136,340323577796164772260502504051356947980341),(137,16778936483),(138,1035942826683719814),(141,4612154428525782573061),(142,762608847042628189144509431849),(143,51344007465686460214930986561232511014),(147,136901412061238),(148,1315079681447624741),(149,136903560536150),(150,732948758679150146554412974084),(151,95119098552372),(154,92919806599220),(155,125905424130100),(157,136354073288905),(158,125905692565556),(160,125905155432500),(161,774711505958502453),(162,1026915284316102709),(163,1026915284316102788),(164,1026913085091250229),(165,139103120875677),(167,262463237744594294381817946116),(169,218257487749173),(172,314473646274736963223181254703),(173,10846928735012546469894),(174,30830043577578349324713988),(175,122113314269300151913193513),(184,127008761045127),(185,16711917765),(186,819750800968704134),(187,1035923583082487942),(188,1035927981531652233),(190,130868618329269356340879401),(192,77078245444448234050519202),(196,136903963369668),(197,140203706294335),(198,16979828788),(200,4686036004055785635927),(203,139100570230836),(205,16711606441),(208,17614096561584327188257083269163991089),(209,16710983776),(212,89464348029153588610981929),(214,124825428261900238379884582),(215,76472860089334898465882164),(216,102266259734690),(218,13134550210374361554989),(222,136901614182452),(223,4685936921012873895977),(225,9408979019155319005346),(226,981903479848280197),(227,9408979001009820156061),(228,129756131008688),(232,127008962437172),(233,69219342092158518741434525),(239,13208337187768711503919),(240,1121513967912140853),(242,1216014784571498502),(245,62266690315175158497910928),(249,139101174472756),(250,8523413693230765957263),(262,38386973864497126689980463),(263,990898032773185693),(267,837769598262722613),(268,112713432309933),(273,294024736357310482937543682482946531827753),(276,172884213733461342611802763350783052652585),(277,15385156547615750807578),(278,4686036004053637832752),(279,12282388532),(280,12550823988),(281,12013690932),(284,846777896962129972),(285,15369699529),(287,139103723774005),(289,936844940499099788),(290,76473265994285508910686260),(291,1139547610292125864),(292,101167016476724),(293,103366442500148),(294,828757449729155124),(295,103366039732276),(296,103366442385460),(298,6493974569610130817159),(299,1026939476390772868),(300,1396149973305188390),(301,37782510954696407897251876),(302,14698610845),(308,106115288719412),(309,1139535514053419196),(310,136901614297140),(314,106115288604724),(315,136902151184436),(316,139103322226889),(318,864792845495894069),(319,1116998273120780341),(320,1116994424628641845),(322,1116998273120665653),(323,107599010100150317097787465),(325,1396149423549374502),(326,17114833101),(327,1067478469435760772),(328,108211847831768195333365839),(329,4686035998006323953693),(330,138555176222816),(331,9298023808193461977243),(332,8449478081654073696308),(333,136903760986184),(334,4685968444013859799102),(335,980480551374888635134881865794),(336,1932097572630503441),(337,62871005538427247334113413),(348,11602063187185955664374763390166295152228970102825),(351,4612235510914549719069),(353,307041168527758110209454997532),(354,1013416031379800116),(355,869298643609600157),(357,102815344336948),(358,139100906020916),(359,1139514621251829917),(360,106115557072948),(361,106115556941876),(362,1148542163887808564),(365,1148544912465666193),(366,9298023808194401632309),(367,139100905906228),(368,139100905775156),(370,7674624745370176069774),(371,846777897297674292),(372,1010196854899879905402200621122),(381,32038895686787773938122796),(382,1040455773166313607),(383,869299743725289634),(384,106115691282594),(385,1148524020670759074),(388,1148544911525994658),(390,124830114095222515898785879),(393,1148522920622260386),(394,125908847009988),(398,628941248031083339339705614478),(399,17114554551),(401,222655534047238),(403,114859759342613973703311405),(407,869299743725330484),(409,623991603678498999639901225117),(415,9335065917328412975266),(416,80273342496835),(418,1878069768050090020),(419,1540300898059345987),(421,887298196832829572),(422,1032511211515717889992738381860),(423,950348591616016516),(424,124804368744580),(427,16711606324),(428,1459210814321369092),(429,1459221259950268420),(431,32039855025576994484535349),(434,14161658060),(438,1026932878649892996),(440,38388006922689403123310633),(443,10478448742390829391884),(446,1121499673590530100),(447,32040334654438657617354756),(448,7424248318089640411994315257593902),(450,309517050082135957797857566761),(453,8043748802220925706402),(456,999917328870793351),(457,14610393331157719957548),(459,1035945575865450695),(460,309517654655852330344134361124),(461,1035941177416278150),(462,1035945575462789254),(463,1035950524204638342),(470,139104060408004),(471,9150593987837110665421),(472,29319845655362830996938769),(473,9335043388883439165585),(474,436943330423539818384857676756394678067241),(475,13208364209366677250121),(478,65894427067769522454855813),(480,972890232944377992),(481,127008023134415),(482,125907236134964),(483,16711491636),(484,792320012448423157351252828166),(486,15053020595190753755202),(488,923326993851793540),(489,1144037465621446861),(490,4095636594410358423596),(491,932334193106534532),(493,139103322169540),(494,986377388634980484),(495,981900731069595794),(498,193520556818509),(499,63144820480369490933441471402446692412),(500,143615855595693026251877957636),(502,8449622216636043550926),(506,125909249695949),(507,4612140932571649646633),(508,15385147558008749203492),(510,62870636445900541510008924),(511,8818507547516330901639),(512,9335043405928150999180),(515,106397868775004646683508752),(517,2150170653798176453410861072367660),(518,12349530164),(524,77078245336349749439611014),(525,8486484173537817460935),(528,113812205469850),(529,1148536116372553888),(535,37782658542159797596684305),(537,8302034746649273958557),(538,8302025743848468717728),(540,963850593599782967),(543,1013428677173125280),(550,851275997957562420),(553,224306412568659),(558,120410953105555),(559,4612235510913610252317),(562,7896071240446439505981),(563,1148548762098589886),(565,16846094532),(569,136901479923764),(571,77078245444445487419154622),(572,1148538315999994054),(573,123709756735703),(580,15101255881),(582,16711868617),(586,1117015317967151310),(591,15237452008780970213426),(592,140202162643145),(593,3837215535395447840806),(594,8449559157444025810997),(595,140200686051380),(598,32039855025576994484535325),(599,123159664394295),(600,1126023616599310493),(612,17114554525),(613,16912449632),(620,1139547060267884750),(621,1013431975707672733),(626,1139547059999326365),(636,1416267479735343670697610428981491993435193373),(637,4685968442362645954608),(640,15101173961),(643,1013430876934693072),(650,1148554259388358860),(657,12987079838376689000521),(658,106115624304785),(660,136353871896678),(663,1445708812874489873),(664,8302034753247350751377),(665,123709756735648),(668,9224227824150620070045),(672,15436906723),(674,31435797822529465640943657),(676,267426484283635819374929559620),(678,13134536697924534214661),(680,257520848090801436303577874449),(682,15369732301),(687,1950092727203307558),(695,21103644608692004916113431088352010269),(697,108202919607636518030991401),(698,125909249327237),(699,631424986422665533904655990951),(702,118211258949789),(704,13134545706772720951337),(709,119688342114800850189107244),(713,1711473419906539573),(714,2576175538225075449395465035399212),(715,1616849446199959622),(716,15089914069593136472110),(717,314474552969101674194794111049),(722,1639370194458083372),(723,1639378441399271468),(731,8449626711987856973876),(732,1135037963283333292),(737,1648378493358686254),(738,314468809722737119636731822109),(740,1139516820946174112),(746,7933027803180045574277),(747,140204511453359),(748,1144045712428351662),(750,1139534415682797773),(752,9372008965414309183681),(759,4612122919273859915805),(763,1139537714687459534),(764,76473265944715673285705885),(787,218269701824541),(789,869295894964748445),(793,1148555359772344495),(796,123709957972125),(798,1148544913740849359),(799,2924897),(801,8032705751221024315005589015511069),(806,123157516910679),(809,140202162356386),(811,38387232159450403762200638),(812,8117490733720645378193),(813,563003285842878534),(814,140203706245335),(817,101167016550452),(819,213859440836612),(820,76169411045734638318485556),(821,216058464477190),(822,218257487749124),(823,16644489303),(824,1751958533056086060),(825,222655533858820),(826,20937876497285489741964483696322510914),(827,224854557114372),(828,136901949841460),(829,15100870696),(830,3449175),(831,3547445),(832,15237582613718174720038),(835,3481873),(836,4259921471595942850919671708045275787168170028),(837,3547409),(839,15385147574504644943925),(840,17114808495),(841,387345855461507076),(842,139104060145843),(843,7139670653093636008755177795788806),(844,3318043),(845,3350811),(846,2892061),(847,3547421),(851,1585335794821365789),(852,15101132872),(853,14056905430107952029764),(856,109963377303624),(857,3481897),(859,3547433),(860,1769972931565568044),(861,972895731106521223),(862,1783483730447679532),(863,4462608014786254092587878518456456),(864,1819512527466643500),(865,1842030525603495980),(868,314473646274736963220564008998),(869,1139514621251829812),(870,14362132566),(871,136352394297396),(872,118208037281844),(873,4516380041379105864276142906669658923491246124),(875,32038969451244420835147780),(877,314473646274736963220765335593),(878,4686022490505305563183),(879,1026939475719250052),(880,3449161),(881,3547447),(882,14352044320389790793794),(883,59485508650031222213458178638443257922),(884,14794766178158820032578),(885,14942340130748496445506),(886,14497276102),(887,3187007),(889,15839395889),(890,137453853434013),(891,80273342496875),(897,3547457),(898,10957834409676634619940),(900,4611978786491718869030),(902,3318109),(905,3837359668177857486916),(906,3481929),(907,1393940871747516496476768365196803371392532533),(909,219908366057555),(910,124826092304153396034289690),(911,14610298737421724516418),(912,1878068121400131634),(913,14430052487),(914,139101174423604),(915,119697677108564913964982318),(916,1585320401457242185),(918,1026900988382969956),(919,900800198816596040),(920,3514697),(922,3837359667078345859142),(923,7121271975400315388066),(924,3514711),(926,864771401797632064),(927,1134987379439861884),(929,307041169708493860410606764060),(930,1143994578694602878),(932,139103590449315),(933,963850593599782998),(934,819735405523927094),(939,311992929939422362203222278210),(940,1035908187637710950),(943,3416421),(944,140204712501300),(945,869298094457880628),(948,31133566489232893890863142),(950,3449191),(951,10537295924),(954,32947139744644019507281964),(955,14362001472),(957,117660696887349),(959,69219268309697920373457052),(960,1008886589873487968),(961,4611978786491584626724),(963,63145470000283397004500115044417675293),(964,1860053722890649650),(965,12101532540046865457225),(966,923334141616988300),(967,314467903286721405687140171836),(968,136354073264332),(969,222660030644230),(970,628945781760990156851004973196),(971,2535563673064669929035952942497845),(972,4612235513111626752041),(973,9408969986663806894132),(977,139650191573079),(978,9408668240540568223906),(983,139104060375197),(986,6789203555527171481652),(988,563003286044237884),(989,1139536063473451095),(993,122105418783589787157012497),(995,139103053307932),(997,869295894025084980),(1000,1720444882952609847),(1001,1139536614571442229),(1010,139653413183653),(1011,10335969332),(1012,139103322087600),(1013,126457260597391),(1014,16980386007),(1016,8449559153043764707381),(1018,139102718140621),(1019,9334921797192064974900),(1020,1013430876934693071),(1021,15053034108739421585474),(1023,16980336856),(1025,1148556458747240655),(1026,101167352021044),(1027,869295344269393972),(1028,140204444491933),(1029,3800484180133618720804),(1030,9408636703796895031348),(1031,139102919041076),(1032,887303695867617333),(1033,9408623198495906701364),(1034,139104060145821),(1035,103366442246196),(1037,9150490364358582894632),(1038,2398346974700297912356),(1039,140202833838225),(1040,3948067158065498464297),(1041,869298643609600052),(1043,1139516819939524660),(1044,1148557008301383732),(1045,896320791733747847),(1046,1139531663682060340),(1049,125906430500916),(1050,623988277804234894565610455093),(1052,3579091739246523285552),(1054,125909249400884),(1055,1139536611752910900),(1056,127008962355252),(1057,9187505490382770765956),(1058,120409141018781),(1059,4612154428525782573092),(1060,869299744127860893),(1061,139103590449340),(1062,16644751542),(1063,16711688264),(1064,15369576630),(1065,16644751415),(1066,38387232159438307322101801),(1067,109961632350261),(1068,314468810091802611547631968260),(1071,1491011),(1072,139102986444973),(1079,11363649245956354228265),(1084,10920936402533539455012),(1096,1148539963723579554),(1100,3837359667078345859140),(1102,118211593625671),(1104,262474420603587145679918915588),(1105,139103590645929),(1107,140203236565127),(1109,136349240836228),(1111,37783433282871452972195881),(1113,869296994543485073),(1119,16710893640),(1134,1387177408666705956),(1140,14093884496543895789647),(1145,1477290086164463689),(1150,4237626170582651440343111891966915264435503108),(1152,12618144960200965808201),(1154,10920940921527000735785),(1158,12618036868861838114889),(1160,4686035995257544867895),(1163,125908847091845),(1164,1720444885033271358),(1166,3383639),(1167,2810185),(1168,3383607),(1169,3416445),(1170,4612172460519632535612),(1171,1589839396126687324),(1172,4612235516962065334364),(1173,4612235513113774637133),(1175,11363757328498919055401),(1176,130857387319462),(1177,140203706269907),(1178,12282208403),(1179,16846127320),(1181,12349530275),(1182,3383679),(1185,118761350307973),(1186,13208364209916567396422),(1187,16711688244),(1188,119309897105472),(1189,140204712886460),(1190,136350247157824),(1191,4686035995257544884284),(1193,4686022494356415168604),(1194,210562987049040),(1195,140204511518913),(1196,140200082071718),(1197,4686022485558174400572),(1198,140200082071730),(1199,3514721),(1200,4612122911576070422557),(1201,2398355985748044693540),(1202,15503909065),(1203,990910679371849929),(1204,3837359668177387700241),(1205,999917878962102407),(1209,2535563673064669929035952942497796),(1213,127008023109798),(1214,945882303675396962261567692846),(1215,139103590645948),(1216,136903627415685),(1217,262470492037476332793191841836),(1219,7933005284632488460420),(1221,140203236532443),(1222,15101255837),(1223,3837359668177857486918),(1224,107598235323373026097266693),(1226,1720444883154198590),(1227,139102718148765),(1228,10920927395334150496294),(1230,12987985065750416695369),(1232,3416373),(1233,139101979771037),(1234,118211594543302),(1237,11400551763843150684201),(1238,3383655),(1239,269902968640626434001976442908),(1241,139104194699472),(1242,1139516820946182196),(1244,12349366326),(1246,869295894495019144),(1247,106115154288692),(1248,3121509),(1249,58488547095799759462933123253595029532),(1251,2040009),(1252,1017935026518900883),(1254,218257487347716),(1256,11437553318590417354790),(1258,4685765761687045423142),(1259,2629929),(1260,136901412257846),(1261,125909249630372),(1263,274854729019115366590001463342),(1264,140204713033950),(1265,38387896201690914952200230),(1266,17114603735),(1267,7674638256168252850309),(1270,3449129),(1272,7261734054629727131289156666015814),(1273,4612235510914550038588),(1274,4612235510914415722556),(1275,1387141674270367780),(1279,12618144956902162448454),(1280,139102919516317),(1281,138550679928919),(1282,1441221704109449264),(1283,1396149973036736550),(1284,10920940922624901677063),(1285,4686022487209388245054),(1287,1013428677844246688),(1288,869299194036617361),(1289,8458022326779099100543935393898502),(1291,3579091739247999860806),(1292,12349366324),(1293,1711437685778513980),(1294,9187347844051626098845),(1295,2150190453584401461496005454520324),(1296,194068164886588),(1297,3579091739246523301948),(1298,125909249663172),(1299,4612235510912603635741),(1300,14094467165),(1302,15973613741),(1304,2040023),(1306,77078282337941328869294242),(1307,881519697280694527872081698889),(1308,4612235516959917588540),(1309,16711688375),(1313,32039854985043497655377926),(1314,16711868612),(1316,14497235037),(1317,105563585773621),(1318,1148539963320828061),(1319,1017933926738911410),(1320,108211847827263496127111209),(1322,15975348776832025886761),(1323,121509860581509),(1324,139103590383780),(1325,2576175537922622588514282166984740),(1327,990895282853224595),(1328,32039854985043497655394308),(1329,1585335794821341257),(1330,139103590695076),(1331,224855966892036),(1332,16711909591),(1333,14899929286),(1335,16711688361),(1336,16711868509),(1339,127008962699471),(1340,4685896368825353822246),(1341,1148555359906676919),(1342,140203706245310),(1344,15101313239),(1345,8523409190731657134287),(1346,16711753912),(1348,139654687866952),(1350,125908847100037),(1352,137454121574547),(1354,140203706269883),(1355,1441187618913329169),(1357,14905541226988472623148),(1358,2040033),(1359,139654687866976),(1360,31435871776160389450563657),(1361,1441220604597764125),(1362,115758705980227952252215369),(1365,16711868600),(1367,123709555318944),(1368,936844940499099784),(1369,16711950520),(1372,38387896201692564689477661),(1375,792313664112126145553330577414),(1376,60150848751903525773131908),(1377,139102919524548),(1378,222656943636484),(1379,314470321470415540720478142508),(1380,96725429056286703745384493),(1381,6490633542753434875884278257123332),(1382,1071983720276615343),(1383,38085074311363111414013996),(1385,140204713115831),(1387,1013431976446255264),(1388,8301823051074750234764),(1389,1013428677844263072),(1390,99143871166988697842794500),(1391,1585335794821341201),(1392,869298094524874897),(1393,1031446924644434117),(1395,1441187618913361937),(1396,38387195225417763256680495),(1400,125907840344240),(1401,1135030266232430748),(1403,140204511650014),(1404,4686035998008136097852),(1405,1148539962448511138),(1406,999903582626250897),(1407,7674714826158011121799),(1408,1076461478293684399),(1409,1139547610224590935),(1410,58337681351883070110957725),(1411,1148541614534877394),(1412,1148536115432800413),(1413,8117414159882596360325),(1414,224854557499398),(1415,8781650092566125265041),(1418,13208422760010325221414),(1420,106115221438621),(1421,125909249663177),(1422,1139516821281816738),(1423,1139536612759576738),(1424,1720444885033402430),(1426,1148539963522252962),(1428,120408805449875),(1433,4686035998008270356542),(1434,3837215535394978054161),(1435,1585336894333083677),(1436,106115690905654),(1437,12101528030948740333609),(1439,139103322087625),(1440,127008492937417),(1441,1040457422635385037),(1442,297266164587872260),(1443,999905232430538906),(1444,9408879935014238273736),(1446,130873230560288213114888228),(1447,1585320401457192977),(1448,108202698242201285109932073),(1449,100066027552821),(1450,1062975421309206734),(1451,139103590383803),(1452,136354408882380),(1453,1139547059663855817),(1455,14094708658021262041135),(1456,1585335794821480477),(1457,74961075566961964667256977),(1458,1148554258851373213),(1459,1148524020469465248),(1461,136902083149888),(1462,14765711561),(1463,1148539963052490914),(1464,68916889231292180689322141),(1465,1441220604597739537),(1466,1013428677307343008),(1467,1711436584052031547),(1468,1720444884831576111),(1469,1720444882952527919),(1470,16644276277),(1475,106115355779234),(1476,140204712845519),(1479,66498852647183993585401929),(1480,8412697201091672654024),(1481,436899747497435206),(1482,41786274258950),(1486,139104865493045),(1487,8191178622027722629265),(1489,14020966716625669070893),(1490,14020088501504192159789),(1491,218258897125405),(1492,1616826354777866278),(1493,1612345848116297735),(1494,77077433585028865186873501),(1495,139105000005852),(1497,119688342092277903713206338),(1499,1396220891536703526),(1500,140203236393136),(1501,13134568226422474448964),(1502,139101174251677),(1503,32038674262801896899411984),(1504,101167352037523),(1505,210015244607582),(1507,1724948480633724969),(1508,14765711556),(1509,7674764365205163180177),(1510,139102986404013),(1511,123709958095049),(1514,1441221708136063035),(1516,108312969494662),(1517,122408425186410819356295234),(1518,12101532540045925842961),(1519,1148555359436914863),(1521,1333122667058085893),(1523,1148555359436914878),(1524,14765711429),(1525,10920940921525859852293),(1526,122060220809287),(1527,140203236311206),(1530,14093884496543492988990),(1531,9298167939327409668252),(1534,14430052485),(1536,932341890627543180),(1537,127008023109777),(1538,972895731106570441),(1540,269902968788186869195566759980),(1541,120407261945996),(1543,1720444885033402462),(1545,14905446628855839596585),(1546,62870636653085369849487496),(1548,981902380337037398),(1550,14765744324),(1561,127005875388591),(1563,8032705751221024314995693410861085),(1564,140202632265903),(1565,120960776216709),(1566,117658213859381),(1567,127008761307337),(1568,1148544913740783817),(1569,1013423728363954336),(1570,140202833731774),(1572,950363987329343654),(1573,125908847050885),(1575,140203236532407),(1576,17114456254),(1577,1139548160517439645),(1579,14020088513049668362285),(1580,13134550210372281212969),(1583,118761685926095),(1584,16711925975),(1585,999908531435208839),(1586,8377363106487111451337596602859560),(1589,13208945174268498165830),(1590,14093884498192558989367),(1591,4686035995257544826909),(1592,16711950551),(1593,999917878962151559),(1595,9335178530957926088861),(1597,1720444884026613847),(1598,16710893635),(1599,139102650998985),(1605,10920927395334150553641),(1606,139104864436277),(1607,2576128491667288936085707345477676),(1608,15235514564),(1609,15237479035876762239014),(1610,4685968444013859700798),(1611,140204712960188),(1612,7563957791726800871560),(1615,140204712960220),(1616,58488567378209363114513462012817031212),(1620,8781663611061588770958),(1621,812120101532197056694412427268),(1622,140200014921894),(1624,1441220604597878837),(1627,32038969451239472898293764),(1630,14905446628856040898589),(1632,11806479192864413949969),(1634,3837359668178327298121),(1637,15385147558008279416877),(1638,4612235510914549817373),(1640,8412679160296561352741),(1641,101167352111270),(1643,1062972121566273712),(1644,140204712763580),(1645,139103724937380),(1646,1720444885033271343),(1647,136354543149262),(1648,14093884498193632993367),(1649,1585320401322975249),(1651,1843415),(1653,130855843766437),(1654,125908847050953),(1657,123708951216273),(1658,1711436584253612092),(1659,17114554558),(1660,139104060407987),(1661,139102650925213),(1662,119687567288493311217205314),(1665,101717107875892),(1667,130857387704455),(1668,119687567144357779625852969),(1669,1040453574143393927),(1671,1711436585125814331),(1672,14093884496544365289527),(1673,1148548761762848891),(1674,102266460979345),(1675,124807321936038),(1677,869295895434641580),(1678,6003850765039109418193261296664580),(1679,1445725305884565583),(1680,891803995416363143),(1681,1441221704109490231),(1682,140203236565190),(1683,125354795368501),(1684,9334921800490532733085),(1686,104465954168995),(1688,140203236565158),(1691,1441203012411834397),(1692,14905446628856175190060),(1693,1148540514217672758),(1694,1148519072331612326),(1696,17114579119),(1698,13134568225872583925796),(1699,140200551743650),(1700,7231862353554427674757),(1703,14905446628856040955950),(1705,136902151168163),(1706,1878099459092267090),(1708,13134550211474074664996),(1710,140201625485474),(1712,105015642783906),(1713,120960373563525),(1715,869294794445946967),(1716,67102135280663800927486109),(1717,1071983720075501775),(1719,139103590645956),(1721,127008761045158),(1722,136354543165644),(1723,123709823770784),(1724,140204377366732),(1726,14093884496541143916583),(1727,74961592098329422049050781),(1728,1148554260462125260),(1729,1148557008100360354),(1730,125907840344228),(1731,1148554259522642124),(1733,17114456257),(1736,188022797295683),(1740,101166882300067),(1741,1117024113858846924),(1743,1139531663682060445),(1746,1040432130780610722),(1751,17114833103),(1753,136902083084340),(1754,1076464776895717551),(1758,837764099563708551),(1762,139103590645966),(1768,1585320400316342301),(1769,8818115691462561349724),(1770,1441221704109383721),(1771,1040435979809603719),(1772,15839125671),(1774,9408978992213727133853),(1778,1139540462795194525),(1781,9335183031809378451618),(1782,8191178622027722653838),(1783,125909249589357),(1784,433311053604868139712348897324),(1785,1441187617906696221),(1787,138001461469350),(1788,9408979010358152020125),(1790,68916298890444174362026125),(1791,9150598491436335333533),(1794,17047494782),(1797,122113314269300151913250860),(1800,139102717714579),(1801,1040442027123286151),(1802,1010191112170163810792387452994),(1805,8117414157133615865989),(1806,999912929481719953),(1808,139103053660188),(1810,1441187619047596049),(1813,108207678867607536974618697),(1816,10920940901734180749329),(1817,125908712800453),(1818,1040435979876753543),(1820,32038969482772916761501702),(1822,123709823721665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224432f84a91b01 0x64448443038606 0x16b408888890606 0x276c2b085fb0b3a) (w 0x237c1b0810f1b0a 0x12cc24288d1091e 0x8ec24980cf120e 0x2943c9411180da)) (q (w 0x8740f386c10286 0x282c4a982ad057a 0x23ec4548af907fa 0x64609d84f10c2a) (w 0x4ec0c881c107f9 0x13c415f87df099e 0x70625989090c2a 0x1e42181c4cf16f9))) (q (q (w 0xc0c5be84e11b16 0x234424788df0382 0x33c483806d090a 0x706088823b0926) (w 0x2b7c49a8b630f7d 0x27dc3ef81a110e2 0x1e8433f809d11ba 0x14b40fc842707ce)) (q (w 0x1d4427784eb065a 0xad41fc825b0df6 0x44408b81c11292 0xe8425980cf120e) (w 0x123c46f88fb1152 0x8ec242849311a2 0x2b7c0d040cf80da 0x2d8c33f87bf11ba)))) (q (q (q (w 0x14b41f389350f42 0x1d4427784eb065a 0xe841fc825b0df6 0x44615a88fb1152) (w 0x121446888a9011d 0xf3411d806d0926 0x12d447d88a909de 0xe844a481110976)) (q (w 0x237c24288d100da 0x68611d848f0926 0x14ac687842b1811 0x1b5433f895f0f42) (w 0x2b2a0cec19d11ba 0x1d6c3818ae7013e 0x6741af842b0a56 0x2c6c1b2419d856a))) (q (q (w 0x33c1b08ced1922 0x33b422c8b628383 0x12ec0d0819d0f7e 0x22a42a18111096a) (w 0x33c24288d111f6 0x1b4247849311be 0x4461d0823b1292 0x18d20cec4370381)) (q (w 0xd342f886011bde 0xd844d089230482 0x4445be41a180da 0x68437d832d03f2) (w 0x1b415a819d10a2 0x8ec24983a11292 0x4446b789068223 0x33c11d849306c2))))) (q (q (q (q (w 0x12946764111822e 0x4e403680cf15e2 0x33b209cc111043a 0x1b41b080cf0fe2) (w 0x12d44b941398272 0xe7c44889090322 0x100c21b8c3f077e 0x33b464881c108ae)) (q (w 0x1400c813f004a 0x4446b789070272 0x23ec4548361021e 0x124c468848f11be) (w 0x33c036823b090a 0x1464889da800b 0x21c2002c0cf06c2 0x111c219406d92ba))) (q (q (w 0x44609e824e819f 0x4e6406805d1801 0x20ea09fc4e10cb1 0x2741ab41919462) (w 0x20ec41780a7104a 0x91c581419d8322 0x1f242718191105e 0x19ec418801d033a)) (q (w 0x122c23d401d9076 0x67626a8e3c8323 0x68607d84d51aed 0x23aa0e0c8191779) (w 0x366419f423b98e2 0x1eea120c21d04f6 0x6743bd84d51b8a 0x9045ce425b8342)))) (q (q (q (w 0x34a45be424184b6 0x136443088190602 0x87414041a18342 0x94c4a681a10b92) (w 0x31c440c83210a3e 0x105c6b541a18482 0x25fc3dd81ae8483 0x67407d88270fda)) (q (w 0x67626a81a103e6 0x6860538a9d11a1 0x720d7c4b71725 0x281a12dc58905fa) (w 0xbe4490893d1afa 0x12402188aa84f7 0x28c3334281803a 0xc0e4d589f685fb))) (q (q (w 0x266201ac0350d25 0x152c3b386b71142 0x224c46688150b3a 0x1ac46585850a7a) (w 0x271c45a43058242 0xac415382a5060a 0x2042182c2b30fae 0x325c52c884b0fca)) (q (w 0x27c182433f80d6 0x5ec152833f1192 0xd362718c3c860b 0x1adc0af8a090ce5) (w 0x16742a587670e06 0xd344a5864911aa 0x334429e8585013e 0x224c466833f1192)))))) (q (q (q (q (q (w 0xcfe0bd806b1196 0x1c0c35b8a090791 0xd4c2ce83ac86c3 0xd843b385811a8a) (w 0xc0c4328ddd11aa 0x161c3e988c919a2 0x233461e829b09c6 0x1ac46588011126)) (q (w 0xcfc182817b0c12 0x16a40b985608607 0x2a7446380ab048e 0x2aa0b9c30302f6) (w 0xc0c54e88c7000a 0x138c55f87d6860b 0x21e435986ff0146 0x5cc08b8305116a))) (q (q (w 0x2ac1ab824710ca 0x224c466817b0606 0x2a74463806b1196 0xc0e1e3801c82e7) (w 0x5cc00e834d078d 0x4941c98788860b 0xca44b1866d0df2 0x10546c188d5024b)) (q (w 0x17440fb85e905d6 0xd3c1b2816300fa 0x82c236844f08b2 0x200444988cd03ae) (w 0x27c03588cb0a7a 0x66c43282271192 0x271c14785af078e 0xc143208173003a)))) (q (q (q (w 0x20041678c3c80fb 0x19140b9801d078e 0xbcc092428f860a 0x17a420a8d8311aa) (w 0x181c22783650ba2 0x82c03e8007042e 0x16bc14781ab03ae 0x200444988cd0c82)) (q (w 0x1ac465853d0a82 0x219411388c9013e 0x7418283c70336 0x265438d400782e6) (w 0x1be4001893d0f12 0x187c46a82f30652 0x14f404f80070c26 0x232c05188931192))) (q (q (w 0x89c54e88c700d6 0x740cd8865078e 0x19cc6a7400382e6 0xacc3eb8d9f03ae) (w 0x28c4518003013e 0x224c4668305078e 0x740cd88651002 0x4ac43e400382e6)) (q (w 0x22cc50840038006 0x1f600188d0800f 0x72092c1990039 0x4dc00e412b843a) (w 0x5ce1198248826f 0x2ac44068c151025 0x85e2d685e68333 0x1b0a10ec9bd0039))))) (q (q (q (q (w 0xca419682ef03fe 0x752147cdd50b32 0x18c6ba42b38436 0x3ae075807715b2) (w 0x2062182c07301c9 0xd361a5833f938e 0x20621c9ccf50f71 0xd2c3a5839f9462)) (q (w 0x16041368a18875b 0x29c38887ef0ebe 0xd4c03587591676 0x22ac1d6872d0696) (w 0x1d321a6c34d0e5e 0x66e0cd83b9814e 0xd3400e83ad875a 0x10e21a6c34b1032))) (q (q (w 0x1a3c38843bb9462 0x1d2c0898b3b0c26 0x1fcc3048a3108c6 0x1ac3ac83531476) (w 0x156c2ce8a650e7e 0x43c3978bd906a2 0xeb400e834d0696 0x43c1dd874c821f)) (q (w 0x1d2c1ab83b8821f 0x43e455810f1462 0x2743e381891155 0x11c41ed87810156) (w 0x44e00e810f0e92 0x1d243a5833f0f75 0x44e39f8113021e 0xe7c3a5819b1031)))) (q (q (q (w 0x13b43a141138226 0x2d3c51b82910a5a 0x62629e809d0862 0x66e0878a451155) (w 0x1dfc123433f8e96 0x124424983c70f76 0xf5c1ee8791031a 0x182439f811307a2)) (q (w 0xf5c1ee83d10f22 0x388423642478226 0xd3c0878247013a 0xcfc39f811307ae) (w 0x91e537801c8227 0x31ca1a5c01507bd 0x105424a434d8a2e 0xe7e4da87f6869f))) (q (q (w 0x10fa1d6c3cf1685 0x16240d443bb891e 0xf1e49d87368353 0x1dd2151c0090545) (w 0x16fc0ac43db8b1a 0xf762c789de82b3 0x33121efc58d1811 0x212406543e789de)) (q (w 0x7ae18881ea8197 0x4e21fec0f70d7d 0x6ec60441398012 0x26610180988377) (w 0x72109c2130039 0x4c400e4215842a 0x4be097801c8263 0x72104c2090039))))))) (q (q (q (q (q (q (w 0x9bc00e427384e6 0x9d613a801c84df 0x7210fc21f0039 0x12400e420b8416) (w 0x10e021801c8093 0x72023c0470039 0x340c00e4135826a 0x5860b0801c882f)) (q (w 0x720b1c1630039 0x5ac00e416582ca 0x5a60b4801c82d7 0x72099c1330039) (w 0x63c00e404d809a 0x59e0b3801c831f 0x720dec1bd0039 0x65400e41938326))) (q (q (w 0x5d60bd8174803b 0x51a0bbc17b02ed 0x5ec0a1414782f6 0x5260bd81488287) (w 0x1520a2c17b0289 0x5ec141405582f6 0x14e0bd8052832b 0x9f2141c17b0509)) (q (w 0x2f0c082417b82f6 0x9f62c482b8820b 0x1572142c51914d5 0x7340a142b9826e) (w 0x5d221bc5590aba 0xad4488417583da 0x237401988fc8873 0x4844cc81a91916)))) (q (q (q (w 0xcd40b082c68353 0x9bc18389b904ca 0x1824455443f84a6 0x4ac137833c88af) (w 0x11665b98e0a867b 0x115e22b84911155 0x1d340798d531439 0x13c415f8017014e)) (q (w 0x66c3a581130c2a 0x2c642738842802f 0x5346968c4907a2 0x2ce43b48271063e) (w 0x10dc053872d0e9a 0x1d6400b8745048e 0x1cf4455806b109e 0x44c3168351021e))) (q (q (w 0x115c3c0819b0e96 0x287c2cf8398802f 0x211c3b483e7079a 0x161404783750cb6) (w 0xee21ccc121013e 0x182c0cd874b04e6 0xe644e3872e8773 0x1d641dc84370e5a)) (q (w 0x43c37b834100d6 0x5c0cd874b06a2 0x22ac08984570f02 0x44e139860a802f) (w 0x18420cdc01706ad 0x66c3a641bd837a 0x66e19f88ab014e 0x87219fc1690039))))) (q (q (q (q (w 0x9d419b421d84de 0xd462de89448683 0xe6610a820b0361 0xee622a836908d9) (w 0x66a1e8c3cf09ca 0x2e00a80110016 0x1582008c48b0ff1 0x155200ac5ab06ce)) (q (w 0x3f4049443789a6 0x55c0108caa8127 0xdd44f68185030e 0x30ea07ec6e11676) (w 0x15ac4f8418794ae 0x182446f44578ad2 0x13841b3846e88c3 0x17d45db866486cf))) (q (q (w 0x26b42b98b510b76 0x15fa231c1551242 0x1bb21c6c38d02d6 0x9dc3064495930e) (w 0x12a656086ec894b 0x183a255c98108e5 0x7b40bb44d984e6 0x7b611b8bc104c2)) (q (w 0x99411bc1610361 0xc4e3d28313046a 0x2cc05a8dbd0335 0x2012272c0e901da) (w 0x34e412c44e7826e 0x18d212cc1ff1826 0x10c12a45538bda 0xbd42df8b2084ab)))) (q (q (q (w 0x124e24984d88aab 0x102a26cc1870335 0x19444a28c0f03be 0x77e30a853d158e) (w 0x1202085c4130215 0xfcc319440b99ae 0x16bc66c86410d96 0x4c400e43f38c3e)) (q (w 0x15861cd8a6a8abb 0x11e02381670439 0x4921c6c5c70719 0x58c01b81b1025e) (w 0x38cc2708bc8806f 0x7cc13a82508acf 0x102e085840a8ad3 0x2dba0b2c1651ae5))) (q (q (w 0xb40a1456b979a 0x2ee45168a348287 0x3fc26d45738b8e 0x3fe07f8b0489b7) (w 0x14d22c6c16300a1 0x5a263c4c709fe 0x13fe0098009001e 0x283c2998adb0015)) (q (w 0x3ee24180fb0a6b 0xd7a29ac4830a69 0x2a1afc90d08a2 0x7d2285c5330a16) (w 0x172c0b781f71a2e 0xc1c27f80ff02df 0x14dc284800a81ff 0x123c1dd8447098e)))))) (q (q (q (q (q (w 0x16d4099855a83eb 0xb7c09782e68267 0x2346a342df882e 0xeee2c988fe85cf) (w 0x127a263c3c50ca5 0x33dc005449d893a 0x1e4005449f988a 0x24007819a89ff)) (q (w 0x59c6fb40098026 0x143c268856a801f 0x2e240e38ddd0016 0x5a44988cac8027) (w 0x18f4221800a838f 0x141457b85fb0ae6 0x197400544d19316 0x2f7a1f9cb8907e6))) (q (q (w 0x34f2282c1650bf6 0x1426117841702d2 0xe540b580431a41 0xc646da81808a1f) (w 0x7bc0bb4181834a 0x256430285768a6f 0x6c22b5c95d0bfe 0x2c2c12742d585aa)) (q (w 0x38607081108ae7 0x4b2088c231149d 0x4b65f182fd0d42 0x21ca01dc03b0a6d) (w 0x229c0ba42318636 0x89c49741759a62 0x14de1568b7685fb 0x325c1f985cf0d95)))) (q (q (q (w 0xf6c2a982908aef 0x19fc08e43db9306 0x62a08ec2f105da 0xad40be418b8b76) (w 0x154e3c5835e82fb 0x5a2c9c4cd0015 0x10c02480d10166 0x87c64c84e100c6)) (q (w 0x66c0318254802f 0x131a12ac5d50016 0x4dc00e44c786d6 0x9560788254803b) (w 0x306077800d0181 0x5f2268c00909a1 0x234240411d823a 0x6042b58176811b))) (q (q (w 0x25744ac85ff007e 0xb5201fc31b0902 0x38cc005853f0b6e 0x3b421187eb00ee) (w 0x5f600484550902 0x4e607881390ba9 0x342c24082e702f9 0x203407881390336)) (q (w 0x2426486d108aa 0x5f67198bc88273 0x3c464c84ff0129 0x2a0c0c21f012b) (w 0x87c64c8095087a 0x84c10483c685ab 0xf1e0b08b1c85cf 0x1e417285171bd9))))) (q (q (q (q (w 0x108e00480f1087a 0x13b4216828f0799 0x13fe0f382fa851f 0x8da2b5c0b50841) (w 0x98413281b3046a 0x1846a384e4846f 0xb522dac00900ba 0x7642af42d581e2)) (q (w 0x170432a84fb0f5a 0x32522afc2f309e6 0x170627984290b7a 0x191c2fc85fb0265) (w 0x2416788eb0b52 0x13c0c087be8267 0xfd4005404f8276 0x17ac2f185fb0ba2))) (q (q (w 0x360c14685148303 0x27c1f443f58012 0x2d3c15882a707d3 0x1c0c4af83290656) (w 0x265457487ad0f56 0x89c05182f309da 0x257c4ce45c99182 0x176e5dd87650e62)) (q (w 0x17442f2841b0901 0x28045ac87910837 0x23ac2d481330416 0xf841f583ef0bb6) (w 0x23d42e085c90e86 0x22a447d80c30c5a 0x242417988c108aa 0x28821f7c4b307ea)))) (q (q (q (w 0x157c3a3852b0b32 0x1d0c26284f30852 0x7641f4455f85e6 0xcac5a782b1054e) (w 0x28c381895f0652 0x26544f187ad0f56 0x89c46084ed0c36 0xe3c24041d985e6)) (q (w 0x28045ac8791071f 0x157c2e4c3e107d3 0x30c31683ef03b2 0x242422a88a911f6) (w 0xfbe46084b307ea 0x36922edc3730751 0x23ec1948a9b0366 0x2a6c10645df8012))) (q (q (w 0x5a42ef82b10b32 0x1b842ed820d91ea 0x14ac3ad87530e06 0x13cc21487470e1a) (w 0x22a447d8743098a 0xac41538bbe8bb7 0x257c194832b169e 0x26543d687ab0e06)) (q (w 0x108c12a45df89da 0x2e3a12ac935043e 0x17d646087bf0862 0x242424c84ed04aa) (w 0x624475460187ea 0x1d7c4d68755122e 0x66c388870f0e2a 0x1e443df839117ba)))))))) (q (q (q (q (q (q (q (w 0x280449a825516b2 0x115445488fb0c5a 0x6261fa89091182 0x23d20eec1dd07a9) (w 0xf841f5818907d2 0xfbc43886010bb6 0x1154061862d1182 0x62625983f51212)) (q (w 0x2a6c4be85991591 0x1c0c2e085bd05ea 0x1d3c49e875b0cfe 0x83421484f30a56) (w 0x14ac377875b0e06 0x10a43a087470e1a 0x1d0c262887109e6 0x83645488fb0abe))) (q (q (w 0x4cc2d4820b0835 0x115447a858311d6 0x1e445ac8b6d1182 0x2d643c8838f1402) (w 0x17921c7c4551402 0x1e4424085d10826 0x16a41058a0116b2 0x11542c188eb0266)) (q (w 0x6241f0838e87d3 0xfa21c7c4b316da 0x99c3018b55079e 0x75c0b085df05d6) (w 0x160c47581330b52 0x2db4460890911f6 0x31da1f4c49907ea 0x66c0d2825b0bf6)))) (q (q (q (w 0xeb447589351b4a 0x25ec3c885af07a2 0x21c41f488f502d2 0xe3c106849903b2) (w 0x24245b688c10312 0x30c31684b307ea 0x28c45be8a310012 0x18bc39087108313)) (q (w 0x14f42c185490746 0x10a41b9817d11d6 0x1c7c22983530806 0x27c4e686771792) (w 0x21c411380a30992 0x12ec45488fb08e2 0x230447a87df096a 0x12cc0c48907097e))) (q (q (w 0xc4201856083b3 0x27c5a786930eae 0xd4c1d287150eaa 0x3c43df84311792) (w 0x12041b787eb01da 0x23ec23885190636 0x230448484551152 0x12d425d81d904a6)) (q (w 0x241c25f89090fbe 0x1c220ecc4b30312 0x1e0c08b8193029a 0xbb436b420d844e) (w 0x9fc04f820d05e2 0x22a447d832110e2 0x6c40d981c7120e 0x146454a85050732))))) (q (q (q (q (w 0x24245b281d90b8e 0x62448384bf0fbe 0x27c53041c78012 0x83617985c103b3) (w 0x17d42c1817d11d5 0x13a428b851104aa 0x15c213fc8f51182 0x273429e85830066)) (q (w 0x1be438f83df135a 0x170451c81b3013e 0xad41758d611962 0xe6a1c7c0090c2a) (w 0x16744e6810b0062 0x170451c809f0e3e 0x1a221d1c615056a 0x1c0c49e875516e6))) (q (q (w 0xe9438c870f0e2a 0xbbc17a8bc906a6 0xe643df84310746 0x3bc07680b501e2) (w 0x12041b787eb071e 0x23d4106887104fe 0x185422a88a911f6 0x2162106c0091182)) (q (w 0x9fe1798087013e 0x16cc2f583f11791 0x9c5e4438f96b2 0x342c0cd8131067e) (w 0x24d46d28215071e 0x83413f887102d2 0x2422a88a911f6 0x1aec49a819a804f)))) (q (q (q (w 0x121461d827f10e2 0x23ec25981c7004e 0x1f7c25a84bb1152 0x6244838455097e) (w 0x8dc54d41319462 0xd6a0c4c00905d6 0x71e1d483a50b06 0x35840d8823504c1)) (q (w 0x146401f420d8012 0xeb43c8403f8012 0x464423423594ee 0x1d6c3b987a107b6) (w 0x1c2408e82f105da 0x8d447a858702aa 0xfc438838511d6 0xa0c22a82b50992))) (q (q (w 0x47647d88a90642 0x66c4cc891711d5 0x27c34980310066 0xce454847113da) (w 0x57c6ea81ff0da5 0x1bf43a98bd5065a 0x9fc43889350066 0x23ec15a811d1212)) (q (w 0x125208ec8c11152 0x23d40df8871126a 0x23ac5b289651212 0x47400284851876) (w 0x182a08ec0090fbe 0x1dcc5d5423782f6 0x14f404f869306c2 0x12d4534811c867f)))))) (q (q (q (q (q (w 0x12cc09884bf0976 0xe3e28b8ae2823b 0x18c22282430765 0x23ac2c485f501e2) (w 0x2450088c1046a 0x162411a88ea8747 0x1f7c1d18b58875b 0x47448384e911ea)) (q (w 0x12cc5b684b30262 0xf6e0048d8287a3 0x17d460183a30015 0x2d044608a01075a) (w 0x13cc2e487428747 0xf6c48483a309da 0x4c425988f507a2 0x241c22a88a911f6))) (q (q (w 0xf221d1c7df023a 0x52415943ad8e06 0x90c1c782cf0bf2 0x18c2d784450802) (w 0x145c5ac80f10baa 0x241c25984e90bea 0x23042c387df023a 0x52600483a30262)) (q (w 0x47448384b31b05 0xe402942438012 0x10f42e88095084a 0x5f448b821100fe) (w 0xe60048a010766 0x2e7c090880b10e1 0xe41a981a511d6 0xe60048bc90766)))) (q (q (q (w 0x1f7c48384b30bea 0xe8c46081490b0e 0x1efa03fc131023a 0x1d0c1f580990072) (w 0x242403f84ed09e6 0x23042c381490486 0x22a447d81310966 0xe8c3ef811d120e)) (q (w 0xe604e84b316da 0x17ec53281430ab1 0xe203fc5a9175e 0x340f640399462) (w 0x2345cf400d80d6 0x24078845b0a22 0x2c2218506811b 0x2922008c0110322))) (q (q (w 0xe446f848308aa 0x1fe4005403994e2 0x6a204cc5dd0ffe 0x1adc33f875f1246) (w 0x2d3c3ad8751013e 0x2ebc2d48180823b 0x47e0aa811e8263 0x50e1b983791485)) (q (w 0x22220a4c48708c1 0x28c45be80390382 0x2ebc31081308303 0x646010835a8263) (w 0x2cc52f884901d1 0x66a0e0c00901e6 0x54c43841ed92d6 0x22245d980f3087e))))) (q (q (q (q (w 0x12ec45488fb0072 0x23a20a9c4bf0fbe 0x11fa121c42912aa 0x121461d81c1130e) (w 0x15f45ac42b38012 0x1f4436b43a38566 0x248c49e827b021a 0x1d6c3a8874f0cfe)) (q (w 0x27c0ec84290a56 0xff2086c2270c2a 0x3cc70d805d0092 0x32c06843d18012) (w 0x2407980b314be 0xe8c08688c08197 0x10fa086c8a911f6 0x25a43df43df81e6))) (q (q (w 0xf7c43843e99182 0x4ac48388df021a 0x2224259812b02a6 0x1f7c25a84bb0072) (w 0x43646f8907097e 0x245c0cd80311619 0x70447d88a9079a 0x1d7c00c81a882a7)) (q (w 0x1c440cd86b70cfe 0x3b41d4803d0e32 0x1204183879d06de 0x16240ec88710066) (w 0xf622a88a911f6 0x23ac01e82b31181 0x13cc07981c102a6 0x222425984e90a42)))) (q (q (q (w 0x1f7c25a84bb0072 0xbdc65b403d897e 0x1b744f182fd013e 0x89c30a8155023e) (w 0x8d42888d0a823f 0x318c240415388aa 0x111403180928353 0x17d4049c00901e6)) (q (w 0x21c418381a916b2 0x54c47a8587023e 0x115445488fb0062 0x47e00288c101e6) (w 0x66c0e0838f1791 0x263a08fc917023e 0x16240ec842917da 0x23ac22a88a911f6))) (q (q (w 0xee43c841d9823e 0x2d1c07680b7083a 0x76443883070902 0x30ea0ecc0f308aa) (w 0x7660ec88c1090a 0x6fc43883070351 0x7640cd8d0b11ea 0x47c47580f308aa)) (q (w 0x12d425f87df007a 0x12cc01c88890976 0xbc3c6805483b3 0x121416382d7028a) (w 0x19c1b481c501ba 0x24288851701e6 0x19e2c4811c805f 0x19c460848512cd))))))) (q (q (q (q (q (q (w 0xbc0cd80930f7e 0x22a447d81d916b2 0xf408f88eb08aa 0x241c25f87df021a) (w 0x237c01c88890302 0x11b2017ca310966 0x7040688b5907f6 0x12cc079802f0166)) (q (w 0x12fc3ef80391112 0x237c0c0890708aa 0x2ca41c5402f9462 0x12fc58487de807b) (w 0x242446f8181120e 0x28c401c8889005e 0x424438402f8012 0x140c1f64067833a))) (q (q (w 0x3ec01740b389fa 0x4201cc0391112 0x12cc01780390916 0x9bc17383de8023) (w 0xe6065819a805f 0xf1c19b40cb87a2 0x346004826f04ca 0x37627084cf0015)) (q (w 0xe2c06240cb8196 0xe8c24284e1099e 0x1342ae40c58012 0xab415e86bc8213) (w 0x27d42168bb2821b 0x28c4e6810d13e6 0x43208ec6150dba 0x14b43a7827b0cda)))) (q (q (q (w 0x43630a843113ea 0x1efc601850f0195 0x4408e88f5021a 0x2c2448488a911f6) (w 0x27c00480c51182 0x2df45ce890711be 0xf641c183bc818b 0x32e0c3804d06c6)) (q (w 0x2df4062802f10e1 0x257c216852c805f 0x288c33687011766 0xeca062c2f30652) (w 0x1efc276842d1be2 0x338c293852d0a46 0x47e00488a911f6 0x24f45028b5f0dad))) (q (q (w 0x1d6c3a787030dc6 0x31415882a7023e 0x10e448384e3013e 0x51645488fb0022) (w 0x30020c0c4e307e9 0x3c400b800b0b6a 0x1efc274821f0992 0x61e0088ce30a4e)) (q (w 0x32c429b82f10dad 0x1d4438189231996 0x241c04f81870eb6 0x440a289090302) (w 0x237c44488a911f6 0x9520a2c8c1044e 0xd41d2419d9402 0x338c21887530dc2))))) (q (q (q (q (w 0x22a4238819d0f7e 0x138c5f488711182 0x1efc2678254806b 0x13b42168431004e) (w 0xad430a89f313ea 0x4404f8035120e 0x21c446088df1112 0x2e8c5674027828a)) (q (w 0x248c658832d0a6e 0x61c3ad87510e06 0x241c15a88fb0022 0x2443889090026) (w 0x230446f8889004e 0x4e0178b7d028a 0x4421c8b5b120d 0xf2013c4851112))) (q (q (w 0x1aec0cd847d0afa 0x2424065802710e2 0x1f7c22a8b65090a 0xbc0098009013a) (w 0x2d6427080928027 0xc1c2ea819b0352 0x3cc22a89350846 0x1aec60284d8804f)) (q (w 0xbe2428455126a 0xbc43881bf0a51 0x2d94484800511d6 0x241c2718b6c806b) (w 0x4401788710872 0xe2017cb651212 0x8d40a985d5099e 0x9ec35640399806)))) (q (q (q (w 0x27c0a786bd1332 0xab41038544807b 0x2734363803d033e 0x23ac2c480a30cd6) (w 0x22bc3df88f50072 0x44113810d023a 0x230404f88a911f6 0x24245de89070c2a)) (q (w 0xe600488891612 0x2c076841d0901 0xcc42284e116b2 0x14b44fa8753054a) (w 0x24d446084550022 0x9c3df403d90e2 0x21c4183803d0862 0x185407988c10072))) (q (q (w 0x2c244848bbd120e 0x237c01a80091112 0x1c044af811e804f 0x28c1e482b1054e) (w 0x230445488fb018a 0x14b4291828e806b 0xcc37e87530a4e 0x242401a8871126a)) (q (w 0x23ec008818109c6 0xa3a019c8c11152 0x27cc3d084290e06 0xad430a8a1b13ea) (w 0xe62b3800a806b 0x34541c28c0111d6 0xfc2da8a4d10e2 0xd448484c90a32)))))) (q (q (q (q (q (w 0xad41d887bf01e2 0x23ec0088033120e 0x2446084551152 0x9c1908283005e) (w 0x4c46f8b7d013e 0x181401d82668023 0x6c2009c7eb0902 0x2418040278012)) (q (w 0xce004862a805f 0x113201dc009059d 0x24411403d8012 0x24e00482c6807f) (w 0x2b82062c009100d 0x2436540cb8012 0x4760048afa821b 0xf5a08fc0091649))) (q (q (w 0x2444841458012 0x54e00487b4829f 0xe2a0c0c009170d 0x2417f41878012) (w 0x67e0048d60833b 0x35a20d4c0091025 0x246d241b18012 0x7060048bac837f)) (q (w 0x367a0ecc0091bd5 0x245cf42078012 0x9560048ddc844f 0x2ef213dc0090765) (w 0x24416428f8012 0xace0048308855b 0x2c7a15ec0091a8d 0x245b742c78012)))) (q (q (q (w 0xb9e0048d14859f 0x83a17bc0091631 0x24199420f8012 0x35600480d485fb) (w 0x1f2a17fc0090ca5 0x2416243018012 0x70e00481c2858b 0x37e2184c009130d)) (q (w 0x2400343338012 0x6660048198800f 0x13921b1c0091ab9 0x2425443698012) (w 0xe1600483988707 0xda189c0090625 0x241f940378012 0xe6600485768717))) (q (q (w 0x2222004c009098d 0x2cc04c40fb81f6 0x4204cc48309aa 0x3b2008cb7d131a) (w 0xbc19c40ed8026 0x84e01980f30426 0x2a0a2c34d0289 0x2ce28180b309a6)) (q (w 0x492008ca310021 0x23da0bcc19302f2 0xd644f88f9006a 0x1444046821b044d) (w 0x42610a8108811b 0x9a19ccd550e65 0x3d4067434d816a 0x13c41d1c8df019f))))) (q (q (q (q (w 0x14c21dcc4e90767 0x337417d43bd9aea 0xbee27a893d1232 0xdd432d84ef1485) (w 0x108403a834c878f 0x1e417289e71156 0x10ec6ff434d887a 0x135c10743cf879e)) (q (w 0x3fe5be801101fe 0xcd2068c12b01a1 0x2df419ac0f30126 0x4ac137826502c2) (w 0x22240538871060e 0x89a1e8c01111a2 0x24c16b8077063a 0x16ec1108525069a))) (q (q (w 0x2424278859b07d2 0x23441ba851f060e 0xcea16bc0f31182 0x1e4410783670382) (w 0xb5c6c58cf701ba 0x2743ef80f3126a 0x4428f8497060e 0x241c46088f50b0e)) (q (w 0x29c43883d1191a 0xb5e008888911a2 0xc1c19d816f0125 0x10840f5416f81e6) (w 0xc1c1108181016a 0x1f7c0b7818181e6 0x29c43882d7013a 0x5be444801111a2)))) (q (q (q (w 0xd7a0f5c4db1afd 0x1d7448e89ad06a2 0x4842f0859d0a96 0x110c21b88eb0a7a) (w 0x14346ba890907c2 0x135c1e781eb09d2 0x23d41ba858716fa 0x230446888fb1152)) (q (w 0x253419e80ff0022 0x21c4183816f11be 0x222400888d1014e 0x5be008884c81ff) (w 0x8720f5c44916c5 0x342026c161009a 0xc4a068c889060e 0x362c67b87910432))) (q (q (w 0x241c25f8af91212 0x234419b82a501a2 0x9bc09583070022 0x5bc07f87df1112) (w 0xcd4026819a81a3 0x4ac18380d1126a 0x3fc444804704de 0x16f41e6404782de)) (q (w 0x1ee41bf8a5b14ce 0x13c430a81211256 0x3460f587be809b 0xcec152809f0099) (w 0x234407988fb1152 0xd74083404d8022 0x362c6bc865f01ba 0x24c4848c390b9e))))))))) (q (q (q (q (q (q (q (q (w 0xc1c0c0833b009a 0x241c079800511d6 0x222404e87df051e 0x11c47a816f01fe) (w 0xbf40c0833a808f 0x14079830705ee 0x185427882bf0fbe 0x8fc48382b31212)) (q (w 0x5bc023801111a2 0x337a023c88901fe 0x253471e848f16ea 0x222407f804711be) (w 0x17ac3fa8d9a808f 0x2992026c7ff0bc6 0x9941ff818f1a2e 0xc5c0b0807b03ee))) (q (q (w 0x150c54681330336 0x2b0a07fc4e31c22 0x25404b8c991bfa 0x2a8407884270502) (w 0x3fc475858307d2 0x384446888c106ea 0xc4429c409590e2 0x82c1c2803b0c46)) (q (w 0x29c2788871012a 0x35e4199403b91a2 0xec4848095851a 0x1e5a01dc90709c6) (w 0x18542788af90486 0x4442940ff856a 0xdac007810e8267 0x1e442e68a7b08d6)))) (q (q (q (w 0x24d418d84c906ce 0x27d42e68d12801f 0xf8425d842d0f22 0x23ec45484e9078e) (w 0xad400888c111a2 0x2743ef80470992 0xd9c6bc800e821f 0x60614082d4801f)) (q (w 0x3c475858307d2 0x21c449a80a5021e 0x3fc48484c90266 0x2743ef803b0cb6) (w 0x237c24b88fb1152 0x234447a8375008e 0x3282007c8c10022 0xc343a781bf0366))) (q (q (w 0xbd4177887102d2 0x22a405384f1010e 0x8fc48388c111f6 0xee023801111a2) (w 0x24c441585fb0831 0x5a418d8bef0af6 0xec48485c702de 0x3e46f800f0022)) (q (w 0x1cea01dc42d1485 0x263c01d8901075a 0xf9c1ba84f1014a 0x9544a541338b0e) (w 0x138c0998909031f 0x29c438809d0fbe 0x22a4483823f11ea 0x230402388d111f6))))) (q (q (q (q (w 0x7ae00788df0022 0x29c43880a5021d 0x23ec11182291212 0x234424b88df056a) (w 0x3c02381eb0022 0x263a087c8a91182 0xf9c08780a50076 0x23d41ba85870cb6)) (q (w 0x4446888fb1152 0x237c0f588c1001e 0x22ac6758574821f 0x5bc5668935004e) (w 0x229c5a48a950482 0x13a427889090b8e 0x88c475810f0a7e 0x234424b82b511f6))) (q (q (w 0x3c0f5809d0fbe 0x11c00888df1182 0x38d40cd41f79152 0x21c25982eb151a) (w 0xad400888d115f2 0x11aa10cc047126a 0x22ac20c821d86d6 0x242469288a70636)) (q (w 0x7dc0b789350432 0x88c47583210506 0x234424b82b511f6 0x7ac04e87df021e) (w 0x4446f88c1001e 0x1e42007c8a9008e 0x1fa4087cd750296 0x2df410383cf0416)))) (q (q (q (w 0x52e483800f09aa 0x43c2d78cf904c1 0x81c26a83cf062e 0xa0c053887116fa) (w 0x234448384d50296 0x3c00880470642 0x18a40e782dc821f 0x52e37a8c0b108a)) (q (w 0x28e20f5c3171885 0x6cc54d894f0ff6 0x52c3c881eb0362 0x299c33983cd07c2) (w 0x23ec454809f014a 0x3d415a862d0642 0x1854274816f001e 0x13dc27a810f008e))) (q (q (w 0x127a0d8c01111a2 0x24220fbc31b0c72 0x13a40b781f70362 0x6020d8c00f16fa) (w 0x11c19089350296 0x286c4d786348297 0x7dc0b741818c2a 0x22c20481e48433)) (q (w 0x24f43438c0f010a 0x116410086f90dfe 0x256c17782f50d82 0x5c6ba40858c2a) (w 0x16404287bf0296 0x135c36081b3106a 0x27c33586730d0a 0x2944ad82f505de)))))) (q (q (q (q (q (w 0x18b419088fb1152 0x3c5be80f5056a 0x6c405388710c2a 0x444688047021e) (w 0x216286821880b3 0x2df400780591212 0x2cec1e585c280b3 0xd6c1fc84c3181e)) (q (w 0x4642d1893d0dc2 0x1be437d86fd0f32 0x304c0af8a9b045a 0x19cc3be870b0e8e) (w 0xbbc04f866b161a 0xad4052895b05ea 0x2df4061808b8c2a 0x230446888fb1152))) (q (q (w 0x43c007851f0022 0x16602380590362 0x1644848085001d 0x5a40df400f96fa) (w 0xee4199890880b3 0x13a4468890709c6 0x13a41d988d0810b 0x43e008800f16fa)) (q (w 0x299c1e684bb085d 0xad447d88a9009e 0x242426484ef09d6 0x1447588d1021e) (w 0x445be8085008e 0x29ea042c09f001e 0xf842ff87910b9a 0x5bc04783cd12ba)))) (q (q (q (w 0x23ec45480850506 0x13bc27584e90642 0x234408789090992 0xe8c0088b7d008e) (w 0x21600784e916fa 0x43e13c8b3f1ae9 0x52e224821f16c5 0x5be1948ae71535)) (q (w 0x27fc11e85651ab1 0xd64228849d18f6 0x257c29585270d2e 0x347c48e893d0ebe) (w 0x14f437c86fb0e02 0x27c533870b014a 0x5bc0fc80d08363 0x29433981b1065a))) (q (q (w 0x2141d088fb1152 0x3c00288eb013e 0x29c4388b7d126a 0x44468823f11ea) (w 0x1efa068c0471212 0x75c195827b03fa 0x273433986bd1536 0xac415380a50362)) (q (w 0xe8447d88a901a2 0x14475809f010a 0x23d45be84e3001e 0x242400888d1047e) (w 0x2e542c040d1808e 0x1d6c3b380a507ca 0x5be090858506c2 0x19cc1e68d1f08b1))))) (q (q (q (q (w 0x52c3df80a514ce 0x1ee404f88fb1152 0x23ac04286151256 0xad449a800f000a) (w 0x241c053887116fa 0x2344023890901a2 0x2b1454d414b8022 0x1854043814b0f32)) (q (w 0x23ec45480d1120e 0x23ac04f8085008e 0x2344484800f000a 0x35d421940d18022) (w 0x237c223850101ea 0x3465be800f01a2 0x3445be84e30129 0x5a408488aa812b))) (q (q (w 0x24aa02cc38d00b2 0x17341e68a7b0c26 0x22a46bc87910806 0x151c46e410991f6) (w 0x2b9c0ed86bd1a1e 0x248c6328cb1065a 0x1d443a787030cfe 0xdfc215852b0eb6)) (q (w 0x23d408483e1079a 0x273449a86a500b2 0x29453388710cd6 0x23ec454804f014e) (w 0x234404287b9013e 0x3c00288eb0022 0x11c04a8907056a 0x13e0688b7d0992)))) (q (q (q (w 0x2d8c108821b0419 0x4ec0538871126a 0xa0c0688b7d0992 0x2344007804f0642) (w 0x1b202cc0470022 0x80c40e80a7044a 0xa0c09080590f7e 0x144758321009e)) (q (w 0x234415a80d1001e 0x11c04a89070022 0x14046c380ce808f 0x2df4068804711be) (w 0x824049400f801e 0x263a019c0330426 0x254a023c3750b0e 0x374107404f87aa))) (q (q (w 0x11a02ccb671b16 0x1a74064406d8862 0x12fc2f78a16810b 0x32c43e1832c8127) (w 0x138c0c74095856a 0x33e28681f68193 0x1ac068c0a710d5 0x52e00188d28213)) (q (w 0x1cd20b4c9c30a4d 0x38520c7c4bb085a 0x6c6023865b011e 0x1dac0478a510799) (w 0x78443e408f8ea2 0x6020dfc00f0022 0x3f437e41819246 0x76e0088c3c81fb))))))) (q (q (q (q (q (q (w 0x78613f84bb0871 0x71a0f2c4f30485 0x10c422c86fd0dc2 0x17460582d4838f) (w 0x1edc07881f78092 0x2c34018874b038e 0x1bac37283cd0e0e 0xad425d84b50286)) (q (w 0x18540f281db126a 0x78443288b5013e 0x1ac465814b037e 0x4444988cd001e) (w 0x10b43758188838f 0x253c4f989f509da 0x232c45a81e5038e 0x9cc30a82b500d6))) (q (q (w 0x52c0df81e110ca 0x3c0088893119a 0x224c0f088650926 0x6fc007814b119a) (w 0x2a7446341898022 0x440078189038f 0xe942c181908313 0x268437089f70752)) (q (w 0xad404a86fb0dfa 0x1edc07880168323 0x100c214800b0322 0x12ec25a8143079a) (w 0x52c61e84c9119a 0x2c34385809f0ce6 0x232c54e88c70146 0x2194304829b00d6)))) (q (q (q (w 0x62446a860b04e6 0x4444981bf001e 0x25629780948323 0x173421e851b161d) (w 0x10c00b839d0016 0x2543db82d501e2 0x27c26486730322 0x231c43280a3187a)) (q (w 0x271c54e829b04e6 0x62446a86090c16 0x1ac4668893037e 0x5e00780110296) (w 0x232411480051169 0x1ac46588cd1126 0x44007814b002e 0x224c19f4095837e))) (q (q (w 0x16140908371119a 0x5c03588cb012a 0x6fc008800f0296 0x5c1298236812b) (w 0x62600781bf0642 0x31440058e330629 0x1ab20c8c31f0636 0x1a4c0ab8a091926)) (q (w 0x64446481210a7a 0x12cc25d84b50286 0x23340c48865013e 0x271c45a85871126) (w 0x1ac465809511aa 0x44007814b002e 0x17c2d988348287 0xc422280630e96))))) (q (q (q (q (w 0x3c4349800b01ba 0xc7c18d893518a2 0x219400780031126 0x50c1d887b70022) (w 0x27c04e87d70312 0x25446a89c7116a 0x6fc15a8321002e 0x71c008800f0296)) (q (w 0x5e2001c011001e 0x29c0014017834a 0x17c123885c80bf 0x2daa031c00f0226) (w 0x29c42e4095909e 0x6260fb819a8287 0x1be43ae81b50659 0x6b629e8583035a))) (q (q (w 0x2a6c0d6813110d1 0x1a946a7815b0f1e 0x82c04f866b0ce6 0x1f34271820703ae) (w 0x21ac42f80a5013a 0x3c031886d00d6 0x49c001886709e2 0x17342c94131801e)) (q (w 0x56e14689e107b6 0x4c443a828d1a76 0x49a098c05f10e6 0x217c27887b901fe) (w 0x21b4035886b0006 0x3fe03182b5001e 0x2c08385b30391 0x474628866101ba)))) (q (q (q (w 0xf1a083c4c91a82 0x1c04052895f14c6 0x1f3408382eb1962 0x350408e8215013a) (w 0x21ac42f800309d2 0x218c031886d00d6 0x3c07f8875138e 0x218c1ba865b0e2e)) (q (w 0x21b409882b5138e 0x18c02f886710d6 0x3c035800310be 0x17c54e800e80bf) (w 0x3a02fc00f0226 0x2d4a031c0030212 0x280c053885d051e 0x21b40d840ff8006))) (q (q (w 0x18c053837503ca 0x217c02f80ff0c2a 0x50a07fc00309e2 0xc00780ff109e) (w 0x142c56b800a81ff 0x41e2488aaf0a66 0xc05388671ace 0xc053885d001e)) (q (w 0x21b409940ff81fe 0x42642f80a710d6 0x4240538ab310cd 0x3fc190817b00d6) (w 0x426007800300be 0xc0538a8510c5 0xc840bd8109001e 0x273207fc05f01fe)))))) (q (q (q (q (q (w 0x21b442f8cfd013e 0x16410781c08213 0x2743e680f301ba 0x3fc05388751b16) (w 0x1ce42a940598006 0x44e2c387710e62 0x17ec29d8e2b0cbd 0x2c7198a24824f)) (q (w 0x6b617b87cc8263 0x44c093813100b1 0x161c42f80a50212 0x33dc00583e110da) (w 0x29c43a8d8b1672 0x2174001805f01fe 0x1660018063014e 0x3c02c80a713b1))) (q (q (w 0x182c00740598006 0x17c02c832102f6 0x164427823680b3 0x28ec02cc05f001e) (w 0x28ec4414063801e 0x3fe007806b00b2 0x174415180750335 0xf4c05b800b082a)) (q (w 0x84403b822701ca 0x16242a887bd01e2 0x67c49a88e50242 0x81c0d281ab00fe) (w 0x192c02c801109c6 0x2743ee84f10a3e 0x1ac001805f01fe 0x347c0af4011801e)))) (q (q (q (w 0x1d653383cd0ce6 0xd425d84b5013e 0x17c052801111ee 0x1ac478889f0c96) (w 0x4607f8003001e 0x236201ac0f5020d 0x1ac0088077953a 0x271c45d4011801e)) (q (w 0x3c035801101cb 0x2054171807e8023 0x292c03fc5a909c6 0xce2084c06300be) (w 0x99c22889010c36 0x161c1f380470076 0x55c103831709e2 0x14f43b484e3029a))) (q (q (w 0x221408488811496 0x17c02c806310ee 0x6c201dc0110006 0x2214445859b0b7a) (w 0x13c401d806310ee 0xc1ba805f0b0e 0x2a7443f403b8022 0x3c01d80630213)) (q (w 0xd1c48f8b3a8077 0x2a945e140638686 0x18c099858f0b22 0x1f62031c58709e2) (w 0x3c02f807f153a 0x235c01a87da824f 0xec031809d024e 0x3c001805f0022))))) (q (q (q (q (w 0x24041a8829e824f 0x1cec3b989cd1676 0xd840ab809f0e32 0x161c09381210ed2) (w 0x44001837500be 0x60437d41278076 0x13dc05283c9013a 0x4ce15a806309ea)) (q (w 0x18c099809d0115 0x1843ca85e28117 0x4ce0d2821b0b5a 0x3c093808b0529) (w 0x17c008803b00c6 0x31f4007408b8006 0x49c0d1808a824f 0x3c02f803b00c6))) (q (q (w 0x25401dc0110006 0x1fc3ea4063801e 0x3c02f89c71172 0x4642de8a5a8117) (w 0x19cc360837f079a 0xbd417784bb14ce 0x2be43dc809f014a 0x13c446182b5010e)) (q (w 0x29425d8074810f 0xad457c87b9013e 0x5bc045407589e2 0x274278803b0022) (w 0x22e001805f00c6 0x21c002816f11d9 0x4402f80750116 0x18c00184f10076)))) (q (q (q (w 0x1d7c2c28c5880c7 0xd1c00287331136 0x271c45e4075911e 0xc02f807500c6) (w 0x46007803b0022 0x4401d88bf001d 0xee51d88848023 0x18e62880dd0321)) (q (w 0x22343e788810636 0x2ce413240759476 0x197a043c25304e2 0x44c1db85bb1bee) (w 0x314400583e119fa 0x21c446831f0636 0x1da40a68157139a 0x4404e809f00ea))) (q (q (w 0x17c07f800f00b2 0x164007803b0006 0x16451d88768077 0x28ec0844075801e) (w 0x3c02c80750076 0x324201dc00f012a 0x38cc04e87dd01ba 0xc6c628831f0262)) (q (w 0x239400888f900b2 0x304a03ac00f00d6 0xcb433986af068a 0x27c1da80a51a3a) (w 0x1f7406488f7056a 0x1d40908589013a 0x1ac44f88f111f2 0x1641298003001e)))))))) (q (q (q (q (q (q (w 0x1d601d805f0022 0x27c533818f0799 0x1f8c03f890b0cb6 0x240c47783e7013a) (w 0xdd402f85870022 0x3882043c00300ea 0x22e3f08c9f1b5e 0x22c03f823100c5)) (q (w 0x18e02f805904a6 0x18c47680c90fb5 0xeec1e6406380b2 0x2b74388818f1246) (w 0x27c1f38a670e16 0x1fe190862d0cb6 0xdd403f809d00c5 0x17c01d80750b0e))) (q (q (w 0x21ba031c0870006 0x1adc33f8905143e 0x1dcc3c5838080ff 0x1e146a7807f0e32) (w 0x55c04f86770ce6 0x14f43b4882102a2 0x161c01d801100c6 0xc03a837500be)) (q (w 0x15c4274845680c7 0x24744d68d910ada 0x22c459d831b0e1e 0xdd403183430692) (w 0x17c00180750b0e 0x1da031c01100b2 0x1d6031800f00d6 0x16ec2b68b4d0ee5)))) (q (q (q (w 0x14ec00a865f022e 0x4c400585fb0c06 0x1de18d831f18a2 0x1dc46b80cf1a4d) (w 0xdd40088a9f0b0e 0xc02f805900ea 0x1f8a03bc00f00c6 0x197a043c8e3006a)) (q (w 0x1fc6fb877318d6 0x208429e8587013e 0xad43b4814d06ea 0x3144005828d052a) (w 0x164043831b063e 0x18c03a8077013a 0xc02f80110076 0x18e0318127001e))) (q (q (w 0x2a2203ac06b01c9 0x1de007801100c6 0x284a03fc4eb0f71 0x22e42c2808f014a) (w 0x223c45e80750322 0x2743ea80dd07c2 0x230c15a807f00be 0xc6c628800b051a)) (q (w 0x16403b89c7063e 0xc01d8063001e 0x18c40488568007 0x271c45b800f138e) (w 0x3c00880631512 0x1b7c0cd40038006 0xb640178006801f 0x97a003c0cb0592))))) (q (q (q (q (w 0x1f4469401182c2 0x1666bb800a8077 0x2cdc5ed87290dd5 0x29dc2fb405f9ba2) (w 0x1d608589a480c7 0x119a03bc4df0b25 0x99a043cc410ba6 0x145c70e408b833e)) (q (w 0x21c264800a811f 0x27625d82e8812b 0x114430b80af0e39 0x12c4005409f89d6) (w 0x140421a893706ca 0x2be07a84d7091e 0x1dc0c3851708fd 0x31fc2428b6d099a))) (q (q (w 0x67c2b580268193 0x32e03c843d05ca 0x396422813f0015 0x1740cf83050335) (w 0x24d405b8c0b00c2 0x89c64881d280bb 0x17406e851d1c66 0xc1708c5280bb)) (q (w 0x3fe001811080c3 0x59415c8e33004e 0xc29f884114ee 0x108c04680388213) (w 0x93a01cc00303a2 0x10c00e408d8006 0x76001820b02c6 0xc088c41709cd)))) (q (q (q (w 0x265c302824e8227 0x336a08cc00305c2 0xc2d48063048a 0xac048810280c7) (w 0x14c0bb86d103d2 0x4c41581150336 0xdac1c7848101da 0x8bc045819f08aa)) (q (w 0xc2b4402b8006 0x6f2090c003026e 0x28c448341278006 0x55e51888c082a3) (w 0x257c4ca8dd114c1 0x1be4380809b127a 0x2343ef82a50652 0x17ec30185c100c2))) (q (q (w 0x16a40848a6511ea 0x4dc47d888905e6 0x140ab811310be 0x121c09341578006) (w 0xe640ab890882bf 0xc089815f10e2 0x44e0a8812102a2 0x44c04cc09911bd)) (q (w 0x2752089c15102be 0x7ec12582251c72 0x554051858710aa 0x275c09641218006) (w 0x1f7c09082a51a46 0x94c0aa8195032e 0x222445488fb0a86 0x23d42c383991212)))))) (q (q (w 0x14460815100c6 0xaa090c0030226 0x18c28f8cfb01c2 0x8bc089800502a2) (w 0x55e001812110e2 0x5dc08182110121 0x3b4009811500a6 0x2d6403789a50722)) (q (w 0x67c23684df00ee 0x20fc0a0802b0116 0x140898455049e 0x8bc0a880630a3e) (w 0xc0ab812110e2 0x27 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(2,1876169),(3,139101174431889),(4,1148543813490352180),(5,14631420108),(6,1121497474567135273),(7,1026939475719143556),(8,7010591510958326538280),(9,74961850393272253424828513),(10,15369609380),(11,69520023849412203476451368),(13,1225023080250851333),(14,1031420531667165224),(17,515044718533180521813973803150),(19,12483674284),(20,17047003262),(21,38219950105277692320751130552363745321),(23,12953575596),(25,106115221397544),(26,16711950493),(27,56221839806624734437081128),(28,8449577169642304282769),(29,14362312790),(30,103915527053364),(31,106115557081140),(33,79723788034088),(35,31133418946813199999639593),(36,79723788017704),(38,1139547061006041264),(39,21103969139626272919885149391475294252),(41,900795251014271017),(42,109960827576361),(43,13208364209366676987945),(44,1013430877068820640),(46,5152299083573259024573426388148369),(47,1002837821979234539649605582877),(48,139105000063133),(49,139103724937431),(51,139104865755329),(52,8117504253867792375965),(53,2040039),(54,31133418946813199529615377),(56,1765453937969848326),(58,1062967723653980336),(59,16980353230),(62,16980295766),(63,563003285842878524),(64,113260906021007),(66,13023815680191956729868),(67,1148544912465666238),(69,100617260728486),(70,12617924772),(71,968387732090126481),(73,37782510954693659789369373),(74,9408879921269470380189),(76,1139547060536270944),(78,123315045764145496264917058),(79,8377333402272807785253918585864220),(84,999905232900202638),(85,1026874047126208553),(87,15101141149),(89,1031448024693031127),(93,76169411036720840517574803),(96,67103426624814250812620935),(98,106115154313268),(99,2576128492271973256361502818246685),(100,16980304073),(101,7637776300915813490833),(102,547235391754325861582085693575),(103,140202833535133),(104,126456051843159),(106,66498594793639009963974801),(107,15089999660526313381934),(110,14832746653),(112,1031422182813835316),(113,108202698242201286787850313),(114,927844888070037649),(117,5030594717594445920247897218326673),(125,136354543099968),(126,6510911005433887160928994024882217),(127,124259512541371),(130,63473212974262819592171896764212158508),(131,16711950496),(132,127008962699304),(133,129756265242800),(134,139100905914420),(135,139104865755337),(136,125906362728488),(137,125908510801960),(140,139102717771933),(141,4612154428525782573061),(142,140202632134828),(143,140202632265900),(144,9150616503084991348791),(146,828759099466383400),(147,16711876648),(148,1315079681447624741),(149,12953460776),(150,732891939017901185656200437798),(151,95118829191208),(152,125909249769678),(153,76775276079222292149936273),(154,90718635196456),(155,125905154768936),(156,631418639230039630327430914100),(157,136354073288905),(158,125905692565556),(159,923341288442667153),(160,125905155432500),(161,105565330792512),(162,972895730904744068),(163,1026915284114505769),(164,136904231805024),(165,136903559970902),(167,140202632290476),(168,16913195132),(169,828760199649271860),(172,38387896246749454301323311),(173,17114833118),(174,30830043577578349324713988),(176,100617059360808),(179,100616522227752),(180,7139715221655244075063428449320988),(181,127004801294376),(184,127008761045127),(185,101166076813364),(186,9408879935012694573097),(187,1035923583015108649),(188,69520023849412203543560232),(190,1031445275578392782),(196,5903665249002634395688),(197,140202832945215),(198,16979828788),(199,4612154446120116363334),(201,828759099600830504),(202,1116998273120780329),(204,77076695566629534834950196),(205,9798992004),(206,106115691372716),(207,12819292332),(208,15101247543),(212,1148513574035103796),(214,869295895366516764),(215,436899197473046557),(218,13134550210374361554989),(221,269902968788186869195566759985),(225,1148557009174233277),(226,981903479848280197),(232,127008962437172),(236,1139548709937668268),(238,4095636594410358448172),(239,34897343597550057887119129673395410492580658888748),(242,4686022490508124348489),(245,1013423727894192288),(246,8191327264457543008388),(249,139101174472756),(250,140202833682592),(261,11879702568),(267,1071982619355644077),(270,138004078985349),(277,15385156547615750807578),(279,12282388532),(281,12013690932),(282,1117019716550607063),(284,846777896962129972),(285,125359426822244),(291,16711688232),(292,101167016476724),(293,103366442500148),(294,828757449729155124),(295,103366039732276),(296,103366442385460),(299,1026939476390772868),(300,1000349247404609903721594560550),(301,69823804979414295523401801),(302,14698610845),(308,106115288719412),(309,1139535514053419196),(310,136901614297140),(314,106115287646248),(315,136902151184436),(318,1416267478904474746426018383767448650965680169),(320,1116972981668618280),(322,17114521798),(323,107599010100150317097787465),(325,1396149423549374502),(326,17114833101),(328,108211847831768195333365839),(329,4686035998006323953693),(331,9298023808193461977243),(332,8449478081654073696308),(333,136903760986184),(334,4685968444013859799102),(336,1932097572630503441),(342,139102986289204),(350,17114325164),(353,307041168527758110209454997532),(354,123708011642932),(355,139103590424753),(357,102815344336948),(358,139100906020916),(359,140202632208556),(360,106115557072948),(361,106115556941876),(362,981871040161447976),(365,1148544912465666193),(367,1139511322648936488),(368,139100905775156),(371,12483698833),(381,68623971457932995414067006956781355052),(383,17114521772),(384,106115221299252),(385,16710533160),(388,968384434159108228),(399,17114554551),(401,222655534047238),(403,114859759342613973703311405),(407,869299743725330484),(416,7121298999746991915048),(421,119860929085644),(422,41210895595382668150459099492113334417),(423,136354408931537),(427,16711606324),(433,17114456236),(434,14161658060),(435,125908578574493),(436,8191210147224980004996),(438,1026932878649892996),(443,10478448742390829391884),(446,1121499673590530100),(449,65289927187904619238015108),(450,12483698728),(453,1148557009174061108),(456,999917328870793351),(457,1711436584387829820),(459,1035945575865450695),(461,1035941177416278150),(463,1139516820946296884),(471,9150593987837110665421),(472,29319845655362830996938769),(478,74961702841850857367634065),(480,972890232944377992),(481,127008023134415),(482,125907236134964),(486,15053020595190753755202),(493,140204712902876),(494,33551455035463848864268334),(498,193520556818509),(499,468427693399597129),(500,74960780162312020108755014),(507,4612140932571649646633),(515,106397868775004646683508752),(517,8707831592173474275504),(518,12349530164),(523,101717106917416),(535,37782658542159797596684305),(539,15369773261),(558,120410953105555),(559,4612235510913610252317),(561,8377266591294229977744454587965481),(562,7896071240446439505981),(569,136901479923764),(571,77078245444445487419154622),(572,1148538315999994054),(573,123709756735703),(580,15101255881),(582,16711868617),(592,140202162643145),(593,3837215535395447840806),(594,136903694753844),(595,140200686051380),(597,1121514516997251124),(598,32039855025576994484535325),(599,123159664394295),(612,17114554525),(613,16912449632),(616,140203236532439),(636,1416267479735343670697610428981491993435193373),(637,4685968442362645954608),(639,33551602492314600683782188),(640,15101173961),(642,1148544913472086056),(644,1148544910853832744),(650,1148554259388358860),(666,15101255840),(672,15436906723),(678,13134536697924534214661),(682,14093884498193162969135),(695,21103644608692004916113431088352010269),(697,66497856856305024539598900),(698,125909249327237),(709,119688342114800850189107244),(710,60452748093337568881442856),(714,2576175538225075449395465035399212),(715,1616849446199959622),(717,314474552969101674194794111049),(722,1639370194458083372),(723,1639378441399271468),(731,8449626711987856973876),(732,1135037963283333292),(736,4685936918815461417022),(738,314468809722737119636731822109),(747,140204511453359),(748,1144045712428351662),(762,614084758338628171746973065310),(787,218269701824541),(798,1148544913740849359),(799,2924897),(801,8032705751221024315005589015511069),(806,123157516910679),(811,38387232159450403762200638),(813,563003285842878534),(817,101167016550452),(820,76169411045734638318485556),(822,218257487749124),(823,16644489303),(824,1751958533056086060),(825,222655533858820),(826,20937876497285489741964483696322510914),(828,136901949841460),(830,3449175),(832,15237582613718174720038),(835,3481873),(837,3547409),(840,17114808495),(841,387345855461507076),(842,139104060145843),(844,3318043),(845,3350811),(847,3547421),(851,1585335794821365789),(852,15101132872),(853,14056905430107952029764),(856,109963377303624),(857,3481897),(860,1769972931565568044),(862,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(868,314473646274736963220564008998),(870,14362132566),(871,136352394297396),(872,118208037281844),(873,4516380041379105864276142906669658923491246124),(877,314473646274736963220765335593),(880,3449161),(881,3547447),(882,14352044320389790793794),(883,59485508650031222213458178638443257922),(884,14794766178158820032578),(885,14942340130748496445506),(889,15839395889),(897,3547457),(898,10957834409676634619940),(905,3837359668177857486916),(911,14610298737421724516418),(913,14430052487),(914,139101174423604),(915,119697677108564913964982318),(920,3514697),(922,3837359667078345859142),(929,307041169708493860410606764060),(939,311992929939422362203222278210),(943,3416421),(944,140204712501300),(945,869298094457880628),(950,3449191),(951,10537295924),(955,14362001472),(963,63145470000283397004500115044417675293),(968,136354073264332),(972,4612235513111626752041),(973,9408969986663806894132),(977,139650191573079),(983,139104060375197),(1000,1720444882952609847),(1011,10335969332),(1012,139103322087600),(1013,126457260597391),(1014,16980386007),(1023,16980336856),(1025,1148556458747240655),(1028,140204444491933),(1031,139102919041076),(1035,103366442246196),(1037,9150490364358582894632),(1039,140202833838225),(1044,1148557008301383732),(1045,896320791733747847),(1049,125906430500916),(1052,3579091739246523285552),(1054,125909249400884),(1055,1139536611752910900),(1056,127008962355252),(1058,120409141018781),(1062,16644751542),(1063,16711688264),(1065,16644751415),(1066,38387232159438307322101801),(1068,314468810091802611547631968260),(1071,1491011),(1100,3837359667078345859140),(1102,118211593625671),(1109,136349240836228),(1145,1477290086164463689),(1154,10920940921527000735785),(1160,4686035995257544867895),(1164,1720444885033271358),(1168,3383607),(1169,3416445),(1170,4612172460519632535612),(1171,1589839396126687324),(1172,4612235516962065334364),(1173,4612235513113774637133),(1177,140203706269907),(1178,12282208403),(1182,3383679),(1185,118761350307973),(1187,16711688244),(1193,4686022494356415168604),(1195,140204511518913),(1197,4686022485558174400572),(1198,140200082071730),(1199,3514721),(1200,4612122911576070422557),(1215,139103590645948),(1217,262470492037476332793191841836),(1222,15101255837),(1224,107598235323373026097266693),(1226,1720444883154198590),(1233,139101979771037),(1238,3383655),(1241,139104194699472),(1247,106115154288692),(1248,3121509),(1251,2040009),(1252,1017935026518900883),(1254,218257487347716),(1256,11437553318590417354790),(1259,2629929),(1266,17114603735),(1270,3449129),(1273,4612235510914550038588),(1280,139102919516317),(1281,138550679928919),(1282,1441221704109449264),(1285,4686022487209388245054),(1291,3579091739247999860806),(1297,3579091739246523301948),(1299,4612235510912603635741),(1300,14094467165),(1304,2040023),(1308,4612235516959917588540),(1316,14497235037),(1320,108211847827263496127111209),(1322,15975348776832025886761),(1329,1585335794821341257),(1331,224855966892036),(1339,127008962699471),(1340,4685896368825353822246),(1342,140203706245310),(1344,15101313239),(1345,8523409190731657134287),(1352,137454121574547),(1354,140203706269883),(1355,1441187618913329169),(1357,14905541226988472623148),(1358,2040033),(1361,1441220604597764125),(1365,16711868600),(1369,16711950520),(1372,38387896201692564689477661),(1375,792313664112126145553330577414),(1379,314470321470415540720478142508),(1385,140204713115831),(1401,1135030266232430748),(1404,4686035998008136097852),(1406,999903582626250897),(1407,7674714826158011121799),(1408,1076461478293684399),(1411,1148541614534877394),(1418,13208422760010325221414),(1424,1720444885033402430),(1433,4686035998008270356542),(1434,3837215535394978054161),(1442,297266164587872260),(1447,1585320401457192977),(1451,139103590383803),(1452,136354408882380),(1455,14094708658021262041135),(1456,1585335794821480477),(1462,14765711561),(1464,68916889231292180689322141),(1465,1441220604597739537),(1468,1720444884831576111),(1469,1720444882952527919),(1480,8412697201091672654024),(1482,41786274258950),(1490,14020088501504192159789),(1491,218258897125405),(1492,1616826354777866278),(1495,139105000005852),(1497,119688342092277903713206338),(1503,32038674262801896899411984),(1507,1724948480633724969),(1508,14765711556),(1509,7674764365205163180177),(1511,123709958095049),(1514,1441221708136063035),(1516,108312969494662),(1517,122408425186410819356295234),(1518,12101532540045925842961),(1523,1148555359436914878),(1525,10920940921525859852293),(1530,14093884496543492988990),(1531,9298167939327409668252),(1534,14430052485),(1545,14905446628855839596585),(1548,981902380337037398),(1550,14765744324),(1561,127005875388591),(1563,8032705751221024314995693410861085),(1567,127008761307337),(1569,1013423728363954336),(1570,140202833731774),(1573,125908847050885),(1575,140203236532407),(1576,17114456254),(1579,14020088513049668362285),(1583,118761685926095),(1584,16711925975),(1590,14093884498192558989367),(1591,4686035995257544826909),(1607,2576128491667288936085707345477676),(1608,15235514564),(1611,140204712960188),(1615,140204712960220),(1620,8781663611061588770958),(1622,140200014921894),(1630,14905446628856040898589),(1632,11806479192864413949969),(1638,4612235510914549817373),(1641,101167352111270),(1646,1720444885033271343),(1647,136354543149262),(1648,14093884498193632993367),(1649,1585320401322975249),(1651,1843415),(1657,123708951216273),(1659,17114554558),(1661,139102650925213),(1662,119687567288493311217205314),(1667,130857387704455),(1668,119687567144357779625852969),(1669,1040453574143393927),(1672,14093884496544365289527),(1677,869295895434641580),(1679,1445725305884565583),(1682,140203236565190),(1691,1441203012411834397),(1692,14905446628856175190060),(1696,17114579119),(1700,7231862353554427674757),(1713,120960373563525),(1721,127008761045158),(1722,136354543165644),(1733,17114456257),(1753,136902083084340),(1768,1585320400316342301),(1769,8818115691462561349724),(1770,1441221704109383721),(1771,1040435979809603719),(1772,15839125671),(1778,1139540462795194525),(1785,1441187617906696221),(1794,17047494782),(1801,1040442027123286151),(1810,1441187619047596049),(1816,10920940901734180749329),(1817,125908712800453),(1820,32038969482772916761501702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11b40f4807500ed 0x4c086802b0116 0x484438822f107e 0x54422a85a900c6) (w 0xc002851f0226 0x4e51881510132 0x17442f3834f0901 0x42c127813d004e)) (q (w 0x25fc5ab869500ee 0x7cc22a85a9058e 0x18e00981510006 0x4c03182771555) (w 0x44443840138006 0x234400180a700c7 0x6bc38f406f8026 0x1d645488fb0c4e))) (q (q (w 0x38e454d861d12b5 0x37cc6ea83230d7a 0x189c321875b0e06 0x22a447d84f1014a) (w 0x2424569866e8123 0x16a43d787df0122 0x147c24b80051182 0x241c00988d1000a)) (q (w 0x26ca037c06f1112 0x11b4719843b0ba2 0x2ebc15685fd0c42 0x241c03788df09aa) (w 0xb1c026406f8006 0x1bc03384970b52 0x1360098907000a 0x134033c0030605)))) (q (q (q (w 0x52c1ab8a0280df 0x2660018013009a 0x56c0e1841f00ed 0x3b62d48c97193e) (w 0x40e00182cd16ad 0x1ecc21382e70bd5 0x344053806d008e 0x1ac4081864d09e2)) (q (w 0x1ac2d4800506ae 0x52c0378003153a 0x1be04c804d0026 0xc07683570f45) (w 0x1340a5809900de 0x4042c640138026 0x20cc0c98179024a 0x4dc084812b0a6a))) (q (q (w 0x1360018275000a 0x1dba037c0030589 0x8cc22e40998006 0xc16980e481a3) (w 0xc0a0857481db 0xdac0248d488203 0x4cc013801d0336 0x4dc36882cb01e2)) (q (w 0x180c41e401d8006 0xc9c2aa86c08093 0x248c49e86eb17aa 0x1c4438784bb0e06) (w 0x2f7444c84ed0e32 0x10c45a2801f0e26 0x217c051801d0f7e 0xbcc32588fb04a6))))) (q (q (q (q (w 0x42447a861503ca 0x1f7c00280131182 0x1ae403841038006 0x2f545b9801b03fa) (w 0x6e381868b140a 0x1eb41d285651a21 0x2d1400f801b0e32 0x28c00e87bf0862)) (q (w 0x192c47d825310be 0x42447a861503ca 0x1f7c00280131182 0xbcc51380030206) (w 0x6e46f80130c2a 0x7bc5ac80a900a1 0x4940d5830b006e 0x4ac0bc81931066))) (q (q (w 0x94c00d888904ea 0x42409b8015000a 0xe443c8401b8006 0x1b4400484c91156) (w 0x5428a84550fbe 0xdda004c003026e 0xbac69c80ef0372 0x1c0c34f83291546)) (q (w 0x3ba00ec2bb097e 0x180c15e824f052e 0x16742d2855b0366 0x1d6c3d08a630c76) (w 0xc8c3f58779003a 0x18b42a180a30902 0x230447d825310be 0x1454084800508aa)))) (q (q (q (w 0x30c1908137002a 0x4c00482bb097e 0x5c0a740098006 0x2444482750256) (w 0x42400d89090a2a 0x237c09b8253002a 0x292448840098006 0x222415d848308aa)) (q (w 0x1f7c0098253009a 0x564688009131a 0x115400a8b071211 0x29c46880090906) (w 0x5600181728013 0x2e401381710335 0x3740be80d301fe 0x14fc080884105a6))) (q (q (w 0x2ca00bc00314ee 0x6e2418a8108f6 0x257c12c8a6317b5 0x1ab435a89210d02) (w 0x5542c38855025a 0x76001825310be 0x376445585570029 0x9c2e58d731a0e)) (q (w 0x37441980ff183a 0x14fc53b8841046a 0x4c2a1801d11ea 0x263446f88c111f6) (w 0x94c1908195000a 0x120200ac0030012 0x128c52a871911e6 0x4e43df84310406)))))) (q (q (q (q (q (w 0x23040aa85870a32 0x237c00284550012 0xc00a8909131a 0x189423b825c806f) (w 0x8d469285c702ea 0x54484803711ea 0x23a00ac00904a6 0x4fc07680cd01aa)) (q (w 0xeac3df84270442 0x7c398819b17ba 0x4b45a286b50032 0x263446f825310be) (w 0x2114368858702aa 0x28c3ef82d301e6 0x3cc00b40378006 0x54444803711ea))) (q (q (w 0x1f7c46080090a86 0x1be455f4015800a 0x5e051825310be 0xdbc00b879b08c5) (w 0xc842c380c3050a 0x65448480030a32 0x23ec129832118de 0x2d8200bc4bf1182)) (q (w 0x1ad44af8a631766 0x217c04d812d0cda 0xc2c3815504a6 0x38cc2fd85b6806f) (w 0x255c17f8cf70016 0x2424001830f1b16 0x150c00b8889006e 0x230400a88fb0026)))) (q (q (q (w 0x66a00bc009000a 0x4042888d0b01a2 0xc29f8455046a 0x5e468801711ea) (w 0x130424d81bb1471 0x244453c84a3081e 0x217c15d82f30db6 0x3ec30a815504a6)) (q (w 0xde460858711f6 0x150c01b89e51211 0x5400280090026 0x26468801711be) (w 0x23d45418cdf08d1 0x5c46f84830012 0x2605388d108aa 0xc117816d04cd))) (q (q (w 0x39402a8040802b 0x7ac0b6807b072e 0x135c06980b5004e 0x9a4162401781ea) (w 0x2403140378006 0x28a41d840418006 0xa9401c802b0f7e 0x115402088c1049e)) (q (w 0x6c46f8321000a 0x21c411780e103a2 0x1ad2026c0030012 0x2f2471884b30542) (w 0x45c01c802b0f7e 0x8bc3ef80e1009a 0x23d419080410b0e 0x6c46f88c103a2))))) (q (q (q (q (w 0xc002800910e2 0x85c20585d8809b 0x5dc04585ad0436 0x146001822f03a2) (w 0x84404581f10bd1 0x1cd42138051034a 0x1efc349803106f2 0xaec25f83b10136)) (q (w 0x8bc454864b009a 0x23d446080410b0e 0x237c002845503a2 0x2443888d10036) (w 0x1cd2026c0030026 0x1efc1b78a290862 0x38401c82850056 0x23040208587045e))) (q (q (w 0x1422a81d111ea 0x21c400d88df0642 0x2f2201cc0030012 0x5dc57981a50056) (w 0x32b4142882b0736 0x14009862d0636 0x21c400d822f03a2 0x242401c80030012)) (q (w 0xc844688041009a 0x9a414c8d1a8037 0x21c4117801b1112 0xd3200dc0030012) (w 0x1740cf80cb0422 0x1f7c07880e10132 0x166c04883e90b76 0x161c117864b09e2)))) (q (q (q (w 0xdd4009851f08e2 0x2443881d111ea 0x1446080410036 0x874455402b8006) (w 0x6a43c880150bae 0x3841b3825d126a 0x24438831b045e 0x2e9c3ef40158006)) (q (w 0x125c0158909002a 0x196c38f84710a3e 0x23ec4548375031e 0x23d42c3801307ce) (w 0x230400d804103a2 0xc0048871000a 0x5c2b988aa802b 0x3d449a84d7045e))) (q (q (w 0xd9462540178006 0x3d426b8c4306d2 0x35d400b803d086e 0x8bc0708437033e) (w 0x6c238804103a2 0x237c0048871000a 0x1e4200bc003002a 0x3f4660402b817e)) (q (w 0xaa01cc5870406 0x35d407c80e919e6 0x14a015c19f004e 0x25c66f83651896) (w 0x8c0e7807300f2 0xac09e821b049e 0x8bc00284371796 0x3e4225800910e2))))))) (q (q (q (q (q (q (w 0x1f7c01c87bf0006 0x22a40098543002e 0x14460801b0082 0x2443881d111ea) (w 0x56001801511be 0x12b200bc00301c1 0x161c0f2865b031e 0x237a011c61506ea)) (q (w 0x23ec0098023006e 0x230400d80411152 0x1f7c0e888f5000a 0x21c400a8889137e) (w 0x242200dc0030012 0x54444801b094e 0x26001800910e2 0x27cc49e82c10209))) (q (q (w 0x196c0c78b610e9e 0xdd430a84f103ca 0x51406e4015897e 0xc22a84690da2) (w 0x742c786da8037 0x2200ec6150b0e 0x182400440239462 0x10603380088057)) (q (w 0x5e0018049002d 0xd8c34885fb0261 0xc26480170352 0x17ac2138898802f) (w 0x16b41e2821b06a6 0x1bcc41c40498006 0x306427484450b56 0xaf41b1811f19ee)))) (q (q (q (w 0x12fc1d887b70092 0xc8400b87d708ca 0x1ac46585870026 0x10400e88d50012) (w 0xac14d8491118e 0x150c01188651196 0x76004806b0026 0x7600e80230eed)) (q (w 0x8e00184a510fd 0x2a6a015c0a70039 0x299c06b895b0236 0x63c2df86eb079a) (w 0x13c42cd81e50cb6 0x13630a858706ea 0x1f3407c80390f65 0x1344338035020e))) (q (q (w 0x1ac435886d10be 0x3504024811c80a3 0x24c01c84e90f66 0x219c00b87cd097e) (w 0x161c0288875153a 0x150c002886306ea 0x10400e885f0026 0x24035802b10d6)) (q (w 0x60c01083a6800b 0x2172009c70f0d5a 0x140158009128e 0xc00483570006) (w 0xc0788198800b 0x5e00182508013 0x66a00ec003128d 0x1f02010c0450096))))) (q (q (q (q (w 0x8e2015c0030602 0xc12440398006 0x116001824c8083 0x9da024c0030495) (w 0xc134404b8006 0x14e00182d080a3 0x28202ac0030465 0xc117405d8006)) (q (w 0x1c600181f280c7 0xdf203cc00305c1 0xc33c407b8006 0x23e001840c8117) (w 0x11ca01ec0030079 0xc01f40918006 0x25e0018356807f 0x31204cc003094d))) (q (q (w 0xc33140a18006 0x2ce00186688153 0x1b3a05ac0030219 0xc36840b98006) (w 0x316001879a817f 0x1d82065c0030e49 0xc3b140cd8006 0x34e00182c281a3)) (q (w 0x2aa06ac0031689 0xc0a940ab8006 0x3a6001832e81c3 0x203a076c0030fcd) (w 0xc0c640ef8006 0x3ee0018db281e7 0x205a07ec0030351 0xc41440ff8006)))) (q (q (q (w 0x40e00182ac8203 0x26fa082c003073d 0xc13641098006 0x43600182748217) (w 0x105a088c0030269 0xc09741138006 0x46e0018340822b 0x4a208ec00305bd)) (q (w 0xc255411f8006 0x496001838a8243 0x1422094c0030ae5 0x12c03740038006) (w 0x1be086806e825b 0xaac115869b0161 0x2c52058c983079a 0x4be36485f11752))) (q (q (w 0x7b2098c31f0275 0xb52099cbfd090a 0x1cc02180e7016e 0x121400d404381e2) (w 0x2f64046401b97fa 0x16ec2bc8d0b0c06 0x2d3c688836f09d2 0x1c643ad87ad074a)) (q (w 0x1ce218835308aa 0x241a05bcbf503b9 0x6c06487df0526 0x10c41aa88988037) (w 0x1b14505820517b6 0x1b0c33886c1013a 0x32630a85c102b2 0x2de30a80b71641)))))) (q (q (q (q (q (w 0x39e53186d30d81 0x1efc1e180f101c9 0x1eac4af80e703fa 0x32447a80b7816e) (w 0xca45ea81b7054a 0x230447d8455140a 0x23ac51387df0036 0x326002861505e6)) (q (w 0x274408f899100b9 0x2c434686a103c6 0x315c53186e90dca 0x257c4ca8b2117ea) (w 0x248449e875f1246 0x32437c86fb0e02 0x289c00d88c111f6 0x1430a82f311d6))) (q (q (w 0x6dc15280b68163 0x1154502832917aa 0x1f7c00d88c111f6 0x23d430a82f3144e) (w 0x66c00c805c816f 0x1ba4274868d1a16 0x26546368bf514c6 0x1be4380893d12be)) (q (w 0x2c42c188f5016e 0x185451387df017e 0x230447588fb08aa 0x17600282f30036) (w 0xf841b6801901a9 0x13cc44c87430146 0x1efc2fa843109da 0x33ec5b8835301e2)))) (q (q (q (w 0x23ec22a80c309c6 0x2c600289071182 0x1af419180010cd9 0x6dc3718b5f197a) (w 0xbcc19482a9140a 0x17b408f854a8003 0x1de465e85a716f2 0x1d9c02f8dd10d46)) (q (w 0x28140db80010eb6 0x149a05bc2f30652 0x374404d8d3710b2 0x2dc064c7ab12be) (w 0x23ac47d80b10fbe 0xa9402e801b1182 0x2c600282f30652 0x2c0cd826b04b5))) (q (q (w 0x28c0ae83c30032 0x187403986e30516 0x3c43df81fd01a6 0x138c5008cfb16e2) (w 0x23ec22a80c3017e 0x23d415281b7120e 0x6c46088eb0b06 0x2039c00505e6)) (q (w 0x19b2000c2f30192 0x32f45bd8bb30136 0x1d6c3d6805f1ba2 0x2c403987df0002) (w 0x230447d8a050652 0x602e82f30036 0x374404d866d186d 0x22741d2405f92be))))) (q (q (q (q (w 0x3c43df8431169e 0x1e467d8b7106a6 0x257c02f87df09c6 0x437e87010dc2) (w 0x6c460805d120e 0x115443888fb05e6 0x234400280ab10be 0x10c0c440019112)) (q (w 0x446f401b817e 0x10e08880408003 0x40558113011d 0x2d40244001800a) (w 0x4740cf826502c2 0x237a024c11300c6 0x4ac08d40018002 0x44400b405d80e2))) (q (q (w 0x1ce05e8bf6802f 0x5e07f80170335 0xe2047c02d028d 0xbc08a85b10d2a) (w 0xbe038810d00ba 0x4cc18483c116b1 0x3b201ccbfd1036 0xca01cc03900e6)) (q (w 0x121401c4033821a 0xc8c360403988aa 0x1f4449482f90b42 0x185447d88a91232) (w 0x17600284bf11d6 0x1ce143863f14c5 0x28e16082af0d85 0x28c31b805f0f3d)))) (q (q (q (w 0x14f40ac8073079a 0x13b42798d0b11ea 0x23ec454805d09d2 0x230425f88eb0c2a) (w 0x298a018c0050062 0xc202ec59f124e 0xc65b0874f127a 0x10c43df828115fd)) (q (w 0x77c47a405f884e 0xc427484ed1a16 0x230402e88fb1152 0x144758615097e) (w 0x13a46e9857e8063 0x23d41ca8d0b02d6 0x26b449e80310b06 0x117c3a782c1055e))) (q (q (w 0x3fc00b805f0d4e 0x12fc08688eb0c2a 0xc600288c108aa 0x13a43df80f715f9) (w 0x117c4f9830b0862 0x230401882a5007e 0x12fc09586150072 0x241c46f80330fbe)) (q (w 0x234446f80ab0172 0x2018c0050002 0x237c0558031005e 0xbe0338001800a) (w 0x121c03181210705 0xce055802e8063 0x317c06e4039800a 0x422a848708d2)))))))) (q (q (q (q (q (q (q (w 0x29e42cf84f8807f 0xaec51c8911025e 0x55417985850c2a 0x1ffc62f8b9080bb) (w 0x142468455090e 0x225c46b805d11c2 0x403588d911b6 0xe443f803f0fb2)) (q (w 0xc201fc005005e 0xfc433810b001a 0x360008039005e 0x4006804b1555) (w 0x401988c68003 0x144754001800a 0xbe1c3819a801b 0x334a018c0a70001))) (q (q (w 0x992019c11302c2 0x21c201cc11302ce 0xc4483803f8092 0x18b458085b88093) (w 0x82c08980630152 0x44c03180e1000a 0x22244388ccd0fbe 0x13c401880490c2a)) (q (w 0xc5c07040498002 0x126033804880bf 0x46423785b1011d 0x23e00284e30f5e) (w 0x28e1f284ad02d1 0x288c41c82ef1a11 0xa9405a856f03ae 0x31c50540b189e2)))) (q (q (q (w 0x2c42d886470c26 0x22a447d84f10c4e 0x1d425e8a16816b 0x4ec32b83bf06de) (w 0x946b18c1d089e 0x13c405a8147005a 0x9600288eb0b0a 0x7fc15b856f1071)) (q (w 0xaa42c5407589e2 0x12cc05aca23053a 0x1d42788627004a 0x1af2012c8a911f6) (w 0x9405bc2f505de 0x189c058808d00ea 0x23ec45480f30fbe 0x7ec27d402580c6))) (q (q (w 0x12dc1548ac70d7a 0x2d427884bd0ade 0xd2a058c07509e2 0x324460e85af187e) (w 0x7640168d6300c2 0x1e404684e3028e 0x2a016c00500c6 0x17ec2fe8c3f075e)) (q (w 0xb42d88de500c2 0x2ae2016c07909c6 0x265405140618c3a 0x1c0468f893d12be) (w 0x18435e8dd50df2 0x1d405b807509e2 0x18647d88a90c4e 0x11c4012802d11e9))))) (q (q (q (q (w 0x9600080610fbe 0x1f7c0128497011d 0x11c4483887100c2 0x405388890002) (w 0x2e542a740258092 0x101408b84750be6 0x260c04680a50a56 0x18c43af867d12be)) (q (w 0x1eac25a82a50556 0x2ccc4ad87a70f52 0x1e64278892b1232 0x27c3a7402d8c2a) (w 0x13c456385950a4e 0x29400c89cc80c3 0x18447a8dd70336 0x1e6449588a919c2))) (q (q (w 0x3334053887100c6 0x1430a84f111d6 0x66c70988f480c3 0x10ac00c8a510f7e) (w 0x149c2958673013a 0x1eac3b6895f014a 0x1a6449a80610f52 0xbbc54d86bd0d86)) (q (w 0x23ec454802d05d6 0x29c43880630f32 0x13c44758ccd0fbe 0x6600283a10c2a) (w 0x13a016cbc719b9 0xf9c15580d7013a 0x23042c4804d04fa 0x23ac3cc802d0032)))) (q (q (q (w 0x185427888a911f6 0x12444480050002 0x2a40a34019804a 0xb604b8872804b) (w 0xc8c5d38a9b0161 0x21ac3e680a500ea 0x3cc04b885f10da 0x4018802d00d6)) (q (w 0x6407d80190092 0x21b4026886a805b 0x25c053885f10c6 0x1ac0248001138e) (w 0x982026c02d0032 0x1f3c031810b00be 0x21ec053801510ba 0x21dc4418585138e))) (q (q (w 0x4016804d1102 0x1400c806b0092 0x1c408280d08033 0x29c4388051120e) (w 0x95a016c0010032 0xb0427f40498c0a 0x2be44a98b330512 0x21c408487df097e)) (q (w 0xb430a803111f6 0x400c832109e2 0x1b400387b2805b 0x1e278887310d6) (w 0x13c447b806d0055 0x12c03580070196 0x64016884f048e 0x1f6a003c0310002)))))) (q (q (q (q (q (w 0x21a42c38109002a 0xae002889b11ca 0x217c43580150359 0x179a00ac04b00d6) (w 0x674213807b039a 0x11c2dd80e90662 0x12c278859b04c2 0x11e05080630b12)) (q (w 0xf7416082af05f5 0x254c57c874f03ce 0x1f7425f8b611666 0xf9c023889f11e2) (w 0x13c400a81091256 0xac2c486150642 0x1c035884f048e 0x400c802d0062))) (q (q (w 0xc404b88668003 0x2322000c00111be 0x1e00280010476 0x2acc08580a710d1) (w 0x140008007001a 0x18c01980e0800f 0x268c07a8058802b 0x6626e807901de)) (q (w 0x428f87ed0995 0x428f84cb00fa 0xb667380008057 0x4016803511a1) (w 0x424881268063 0x428f805c8067 0xd4096887c806b 0xac01887d70066)))) (q (q (q (w 0x1b344668893000e 0x4468809710ca 0xb6053802b805a 0xce089803190e2) (w 0x147c26581a1007d 0x3b201ac4710002 0x5c0cd80a90176 0x2cc01c40178086)) (q (w 0x21c40318015002e 0xd4190862d005a 0x222200ac02b0066 0x56000801500de) (w 0x4a404681cb028d 0x10200bc00501b2 0x222012c005004a 0x323c32784090822))) (q (q (w 0x18dc25c84c1079a 0x1bfc49e89230d0e 0x80c66086f90df6 0xb636182bb0c2a) (w 0x337a019c5010779 0xb43df803319e6 0xb617582f505de 0x13dc27a859f0959)) (q (w 0x1854015895b1472 0xb4019c2bb000e 0x1f7c48386150f32 0x111c24780af021e) (w 0x23ec00a802b000e 0x401b88891152 0x534133402d8062 0xd618b8063166a))))) (q (q (q (q (w 0x3e410887e91795 0x37ca01cc0190896 0xaa01fc90513ae 0x1efc01a803f0b8a) (w 0x40c00c87df0072 0x222445488fb09aa 0x16240188001006e 0x5401688c1000e)) (q (w 0x2fac05280d48033 0x80c54b86fd13da 0x112c07540358b12 0xf418b80350f7e) (w 0x3d426b8017054a 0x222403188a90fbe 0x17140194017806e 0x241c30a8799002e))) (q (q (w 0x1c01688c10032 0x22a447d80150056 0xc400080371112 0x1c54e8000800f) (w 0x2c28983da8003 0xa34066836300ee 0x241c0008909000f 0x2d3c1488674802b)) (q (w 0x2db200bc00119c6 0x1544e4401981ba 0x1c8c0cd846917ee 0x2ff422a84a10032) (w 0x23443168489090a 0xca200cc0011212 0x3892015c2ab05da 0x150400c402d85e2)))) (q (q (q (w 0x6600280150ac6 0x17d41b9859701c5 0x230447d84b3013a 0x226400f866c8063) (w 0xb436186bd0062 0x23ec041843116e6 0x6a016c02b1182 0xb400dc7bf01e2)) (q (w 0x5429e885f0a32 0x160c46888711212 0x400c800d1182 0x5c28c801a8063) (w 0x1be438089ad12be 0x242447d885f0062 0x160c29e807311a2 0x5400c88c1001a))) (q (q (w 0x27045d240178002 0xb41788bbf036a 0x217c1948aa30056 0x234443888fb0a7a) (w 0xaec00c88c10b06 0x5c3ef84bf001a 0xa443ab401b802a 0x248c4af839316c2)) (q (w 0x1be437d8701135a 0x1f7c00d80010576 0x14f442f8073002e 0x23042c188fb002a) (w 0x237a006c00d0032 0x2424468800d13ca 0xdec049400d8002 0x257c3c3401589de))))))) (q (q (q (q (q (q (w 0x1dac3b887031246 0x13ac03986e70ee6 0x160c29e8093002a 0x1aaa00bc00106ea) (w 0x167c492863b07c6 0x36337800c8033 0x6e0cd80c51521 0x44c03183190021)) (q (w 0x6c0b382628023 0x44c031804301c2 0x150400689090022 0x1400083210ac6) (w 0x16cc31e800a801b 0x19404681d50c06 0x3f401e83850222 0x342c2828a950336))) (q (q (w 0x171c28c84c9017e 0x1154484800d11ea 0x2fda008c00111a2 0x494242838908f2) (w 0x422a89090b8e 0x248c33687268037 0x1d6c3a881fd0e06 0x10c467189610136)) (q (w 0xbc45df402d897e 0xaec194802b065a 0x14b421487568057 0x257c1c98b611ba2) (w 0xac37d87011246 0x2a5401381b3005a 0x6c46085190a0a 0x443ef84bf0576)))) (q (q (q (w 0x241c43888fb10be 0x134446f85c7024a 0x3447a890911a2 0x23d2008c66f0002) (w 0x3400889090006 0x2422001c0670002 0x14c08d400d8002 0x34095830f05fe)) (q (w 0x21c442980031112 0xc00688890132 0x84004400380ce 0x271c48440098892) (w 0x2aa006c001118a 0x29c008c003000a 0x271c013c8710037 0xb64e388de8057))) (q (q (w 0x1104034402b8056 0x25407e80dd06ba 0xc6c0318c33010e 0x271c56989068063) (w 0x14f42c287048067 0x7c0a688f502fe 0x35465680310246 0x22a44758063014a)) (q (w 0x1400189c70186 0x24d400487bf0406 0xc00689c70156 0x33f441c4009800a) (w 0x7e0018203085e 0x12fc00a80190e3d 0x24a00ac2bb00fe 0xd7467e83bf06de))))) (q (q (q (q (w 0xb6c53e800b07c2 0x161400a40198b8e 0x2b404240158006 0xf84076840700b6) (w 0x6453e800b0042 0x5447a85c705b6 0x1cac341801f0f7e 0x22a447d8a67174e)) (q (w 0x23ac25f82bb07ee 0xc04d89c70156 0x1f7c18d8131000a 0x3401989c70012) (w 0x26444440098056 0xb200ac9c70017 0x3401580150012 0x22dc35880aa8013))) (q (q (w 0x25c00280030012 0xba004c0091182 0x24cc65480ed1286 0x31142e680df01b6) (w 0x123c2868bcf19be 0x2400681f5138e 0x343548008801b 0x238c05380aa8013)) (q (w 0x14001800110ea 0x40488908801b 0x360008029001a 0x9200ac51918c1) (w 0x6600180050092 0x640e2804506c5 0xc24b819504ba 0x1dac3af854c8033)))) (q (q (q (w 0x29438f86e7139a 0xdd41f380730cb6 0x21a443585890a7a 0x1ac501801b10da) (w 0xe8405584710032 0xc079885f0642 0x231a00cc0050002 0x219c46f80a70292)) (q (w 0x66004800d0032 0x21a43e6801710d5 0x9c0358a030036 0xc002885f0156) (w 0x237c00a84ae802f 0x64003801710ce 0x2b4a003c00d0012 0x5340094015812e))) (q (q (w 0x1c7c65689ad139a 0x1cc32d80a50dce 0x18c47a853d06ea 0x16241f388a911f6) (w 0x14000800311d6 0x3c62881c48027 0xc6c0318dd70992 0x1864609400f800a)) (q (w 0x29466688390646 0xaec2fe8be709d2 0x29f43ef8bf7097e 0x241c00985c7001e) (w 0xe8447d84971152 0x2ac238831b002a 0xc6c04580050006 0x3c04588de801f)))))) (q (q (q (w 0x3400480070636 0x9c00e8142800f 0x29c3bb400f8022 0x219c46f8023090e) (w 0x2572007c007001e 0x3c005810b00c6 0x3814003c00d000e 0x62c19240018002)) (q (w 0x1acc4d686ff00ae 0x1edc10181850d5a 0x2024083846501f2 0x232401d858302aa) (w 0xc8446888650d9a 0x2e002800313ca 0x2c0538a9d10e1 0x2600380010012))) (q (q (w 0x32b404080c102ed 0x69c067831b063e 0x337c167881f034a 0x40403188030a1a) (w 0x313c0028003153a 0xe00480070002 0x1ddc0a1812d1099 0xc003800113ca)) (q (w 0x2a7401b88888003 0x380030002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h10 h11 h12 h15 h16 h28 h44 h58 h59 h64 h79 h106 h116 h120 h122 h123 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u11 (R u10 (R u1 Z408 1) 10) 11)
  have u74 := (R u10 Z459 10)
  have u75 := (R u11 Z512 11)
  have u76 := (R u12 Z565 12)
  have u4 := (R u12 (R u11 (R u10 Z567 10) 11) 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1196,Z1957,(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4071,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1444 u76 76),(R (R Z2222 u75 75) u123 123),Z3341⟩,⟨⟨Z823,Z4159,Z823,Z823⟩,(R u79 Z1582 79),(R u79 Z2412 79),Z3618⟩,⟨(R Z1011 u28 28),Z1791,(R Z2646 u123 123),Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1228 120),(R u101 Z1999 101),(R u121 Z3137 121)⟩,⟨⟨(R (R u10 (R Z484 u9 9) 10) u42 42),Z4090,(R (R u10 (R Z484 u9 9) 10) u42 42),(R (R u10 (R Z484 u9 9) 10) u42 42)⟩,(R u85 Z1493 85),(R u37 Z2285 37),Z3488⟩,⟨Z898,Z1606,Z2437,Z3666⟩,⟨(R u21 Z1052 21),Z1818,Z2771,Z3879⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4034,(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2049 120),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z669 u69 69),(R Z4111 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1520,Z2349,Z3524⟩,⟨Z929,Z1659,Z2537,Z3742⟩,⟨(R u85 Z1103 85),(R Z1868 u116 116),Z2826,Z3916⟩⟩,⟨⟨⟨Z287,Z4052,Z287,Z287⟩,(R (R Z1390 u75 75) u123 123),(R u106 Z2144 106),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u79 Z764 79),Z4139,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1545,(R u106 Z2373 106),Z3578⟩,⟨Z967,(R u106 Z1752 106),(R (R Z2593 u116 116) u122 122),Z3778⟩,⟨(R u21 Z1141 21),Z1905,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1213,(R u37 Z1961 37),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4076 u60 60),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,(R u21 Z1449 21),Z2254,Z3397⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4166 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1586,Z2416,Z3639⟩,⟨Z1017,Z1799,Z2663,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1242 57),Z2016,(R u121 Z3150 121)⟩,⟨⟨(R u11 Z532 11),(R Z4097 u60 60),(R u11 Z532 11),(R u11 Z532 11)⟩,Z1503,(R u101 Z2304 101),Z3505⟩,⟨Z904,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2459 u16 16) u64 64),Z3690⟩,⟨(R u85 Z1064 85),(R (R Z1843 u4 4) u44 44),(R u120 Z2790 120),Z3883⟩⟩,⟨⟨⟨Z179,Z4038,Z179,Z179⟩,(R Z1336 u122 122),(R u120 Z2056 120),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z695 u16 16),Z4125,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1530,Z2358,Z3547⟩,⟨Z933,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58),Z3752⟩,⟨(R u85 Z1107 85),(R u37 Z1878 37),(R u120 Z2838 120),Z3943⟩⟩,⟨⟨⟨Z293,Z4057,Z293,Z293⟩,Z1421,(R (R u106 (R Z2166 u74 74) 106) u122 122),Z3318⟩,⟨⟨(R u79 (R Z773 u75 75) 79),Z4143,(R u79 (R Z773 u75 75) 79),(R u79 (R Z773 u75 75) 79)⟩,Z1550,Z2382,Z3593⟩,⟨Z971,(R u106 Z1756 106),Z2607,Z3784⟩,⟨(R u85 Z1156 85),(R u37 Z1909 37),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z1218 120),(R u37 Z1974 37),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z402,Z4080,Z402,Z402⟩,Z1470,(R u106 Z2261 106),Z3425⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1591 79),(R u79 Z2421 79),Z3653⟩,⟨Z1036,Z1809,(R u37 (R u21 Z2719 21) 37),Z3861⟩⟩,⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u121 Z1268 121),Z2029,Z3178⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u15 15),Z4101,(R (R (R Z640 u5 5) u9 9) u15 15),(R (R (R Z640 u5 5) u9 9) u15 15)⟩,Z1511,Z2325,Z3510⟩,⟨Z921,Z1635,Z2483,Z3716⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1849,(R u120 Z2794 120),Z3901⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4043,(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R Z1340 u74 74) u122 122),(R u57 Z2076 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z719 u74 74),(R Z4130 u60 60),(R Z719 u74 74),(R Z719 u74 74)⟩,Z1537,Z2365,Z3566⟩,⟨Z943,(R u101 (R u65 Z1704 65) 101),(R Z2567 u58 58),Z3759⟩,⟨(R u85 Z1111 85),(R u101 Z1890 101),(R u120 Z2842 120),Z3947⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),(R Z4062 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1427,Z2170,Z3323⟩,⟨⟨(R u79 Z805 79),Z4148,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1558,Z2388,Z3608⟩,⟨Z981,Z1770,(R Z2618 u59 59),Z3791⟩,⟨(R u85 Z1168 85),(R u101 Z1932 101),(R u57 Z2925 57),Z3987⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4012 u60 60),Z35,Z35⟩,(R u120 Z1223 120),(R u101 Z1995 101),(R u57 Z3112 57)⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4086,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R u85 Z1482 85),Z2276,Z3447⟩,⟨Z894,Z1597,(R u79 Z2427 79),Z3660⟩,⟨(R Z1041 u116 116),Z1813,(R u101 (R u85 Z2745 85) 101),Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4029,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1282,Z2044,(R Z3183 u58 58)⟩,⟨⟨Z651,Z4106,Z651,Z651⟩,Z1515,Z2339,Z3517⟩,⟨Z925,(R Z1655 u128 128),(R Z2487 u128 128),Z3722⟩,⟨(R u21 Z1079 21),Z1862,Z2804,Z3909⟩⟩,⟨⟨⟨Z247,Z4048,Z247,Z247⟩,(R (R Z1363 u28 28) u59 59),(R u121 (R u106 Z2100 106) 121),Z3251⟩,⟨⟨(R Z723 u74 74),Z4134,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1541,Z2369,Z3572⟩,⟨Z954,(R Z1734 u42 42),(R (R Z2588 u116 116) u122 122),Z3763⟩,⟨(R u21 Z1130 21),(R u101 Z1895 101),Z2858,Z3952⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4066,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1435,(R Z2217 u123 123),Z3328⟩,⟨⟨(R u79 Z812 79),Z4153,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1571,(R Z2404 u15 15),Z3614⟩,⟨Z988,Z1775,(R (R Z2641 u116 116) u123 123),Z3816⟩,⟨Z1182,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3999,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1199,Z1958,(R u121 Z2943 121)⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,(R Z1445 u76 76),(R u106 Z2250 106),Z3375⟩,⟨⟨(R Z829 u76 76),Z4160,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1583,Z2413,Z3619⟩,⟨(R (R Z1013 u4 4) u28 28),Z1796,Z2650,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1229,(R u101 Z2000 101),(R u121 Z3138 121)⟩,⟨⟨(R u12 (R u11 Z520 11) 12),Z4091,(R u12 (R u11 Z520 11) 12),(R u12 (R u11 Z520 11) 12)⟩,Z1496,(R u37 Z2287 37),Z3495⟩,⟨Z899,Z1608,(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z1839 u44 44),Z2773,Z3880⟩⟩,⟨⟨⟨Z173,Z4035,Z173,Z173⟩,Z1315,(R u120 Z2051 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,Z1525,(R Z2351 u42 42),Z3525⟩,⟨Z930,(R u37 (R u1 Z1666 1) 37),Z2541,Z3746⟩,⟨(R u85 Z1104 85),(R Z1869 u116 116),(R Z2829 u56 56),Z3917⟩⟩,⟨⟨⟨Z288,Z4053,Z288,Z288⟩,(R (R Z1391 u75 75) u123 123),(R u106 Z2145 106),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u79 Z766 79),Z4140,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1546,(R u106 Z2374 106),Z3579⟩,⟨Z968,(R u106 Z1753 106),Z2594,Z3780⟩,⟨(R u21 Z1142 21),(R u37 Z1906 37),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1215 120),(R u37 Z1969 37),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z4077,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,(R u21 Z1452 21),Z2255,Z3399⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4167,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u79 Z1587 79),(R u79 Z2417 79),Z3641⟩,⟨Z1020,Z1800,Z2700,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1248 57),Z2020,Z3155⟩,⟨⟨(R (R u11 (R Z538 u9 9) 11) u15 15),(R Z4098 u60 60),(R (R u11 (R Z538 u9 9) 11) u15 15),(R (R u11 (R Z538 u9 9) 11) u15 15)⟩,Z1504,(R u101 Z2310 101),Z3506⟩,⟨Z906,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3696⟩,⟨(R u85 Z1066 85),(R (R Z1844 u4 4) u44 44),(R u120 Z2791 120),Z3885⟩⟩,⟨⟨⟨Z180,Z4040,Z180,Z180⟩,(R (R Z1337 u74 74) u122 122),(R u120 Z2057 120),Z3211⟩,⟨⟨Z705,Z4126,Z705,Z705⟩,Z1532,Z2359,Z3557⟩,⟨Z934,(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58),Z3755⟩,⟨(R u85 Z1108 85),(R u37 Z1879 37),(R u120 Z2839 120),Z3944⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4058,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1422,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3319⟩,⟨⟨(R u79 Z774 79),(R Z4145 u60 60),(R u79 Z774 79),(R u79 Z774 79)⟩,Z1553,Z2383,Z3596⟩,⟨Z972,(R u106 Z1758 106),Z2613,Z3786⟩,⟨(R u85 Z1157 85),(R u37 Z1910 37),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1219,(R u101 Z1985 101),Z3105⟩,⟨⟨Z403,Z4083,Z403,Z403⟩,(R u85 Z1475 85),(R u106 Z2263 106),Z3427⟩,⟨(R u85 (R u65 Z873 65) 85),Z1592,(R u79 Z2424 79),Z3654⟩,⟨(R Z1037 u116 116),Z1810,(R u37 (R u21 Z2720 21) 37),Z3866⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4026,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u121 Z1271 121),(R Z2034 u56 56),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4102,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1512,Z2329,Z3512⟩,⟨Z922,Z1643,(R Z2484 u128 128),Z3718⟩,⟨Z1076,Z1853,(R u120 Z2795 120),Z3902⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4044,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1341,(R (R Z2086 u9 9) u42 42),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z720 u74 74),Z4131,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1538,(R u106 Z2366 106),Z3568⟩,⟨Z944,Z1712,Z2574,Z3760⟩,⟨(R u85 Z1112 85),(R u101 Z1891 101),Z2849,Z3948⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4063,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1429,(R u11 Z2183 11),Z3325⟩,⟨⟨(R u79 Z806 79),Z4149,(R u79 Z806 79),(R u79 Z806 79)⟩,Z1560,Z2390,Z3610⟩,⟨Z982,Z1771,(R Z2619 u59 59),Z3792⟩,⟨(R u85 Z1170 85),(R u101 Z1933 101),(R u57 Z2926 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4013,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u120 Z1224 120),(R u101 Z1996 101),(R u57 Z3117 57)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4087,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R u85 Z1487 85),(R u37 Z2278 37),Z3449⟩,⟨Z895,(R u79 Z1598 79),(R u79 Z2428 79),Z3661⟩,⟨(R u21 Z1045 21),Z1814,(R u101 (R u85 Z2746 85) 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4031 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,(R u120 Z2045 120),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z656 79),Z4107,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1516,Z2343,Z3519⟩,⟨Z926,(R Z1656 u128 128),Z2488,Z3724⟩,⟨(R u21 Z1080 21),(R Z1865 u116 116),Z2806,Z3910⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4049,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1369,(R u121 Z2102 121),Z3253⟩,⟨⟨(R u79 Z753 79),Z4135,(R u79 Z753 79),(R u79 Z753 79)⟩,Z1542,Z2370,Z3574⟩,⟨Z957,(R Z1737 u42 42),(R (R Z2589 u116 116) u122 122),Z3764⟩,⟨(R u21 Z1131 21),(R u101 Z1896 101),(R u120 Z2888 120),Z3953⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4067,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1438,(R (R Z2219 u75 75) u123 123),Z3333⟩,⟨⟨(R u79 Z813 79),(R Z4156 u60 60),(R u79 Z813 79),(R u79 Z813 79)⟩,(R Z1574 u15 15),(R Z2408 u15 15),Z3615⟩,⟨Z989,Z1782,(R (R Z2642 u116 116) u123 123),Z3817⟩,⟨Z1187,(R u101 Z1938 101),(R u121 Z2939 121),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1205 u56 56),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4073,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,(R Z1446 u76 76),(R u106 Z2251 106),Z3384⟩,⟨⟨Z830,Z4161,Z830,Z830⟩,Z1584,Z2414,Z3620⟩,⟨(R (R Z1014 u4 4) u28 28),Z1797,Z2651,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1235,Z2009,(R u121 Z3143 121)⟩,⟨⟨(R u12 (R u11 Z521 11) 12),Z4092,(R u12 (R u11 Z521 11) 12),(R u12 (R u11 Z521 11) 12)⟩,Z1500,(R u37 Z2291 37),Z3500⟩,⟨Z901,(R (R Z1627 u16 16) u28 28),(R (R Z2457 u16 16) u44 44),Z3670⟩,⟨(R u85 Z1060 85),(R (R Z1840 u4 4) u44 44),(R Z2776 u56 56),Z3881⟩⟩,⟨⟨⟨Z174,Z4036,Z174,Z174⟩,Z1319,(R u120 Z2053 120),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u10 Z677 10),Z4113,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1527,(R Z2354 u42 42),Z3545⟩,⟨Z931,(R u37 (R u1 Z1672 1) 37),Z2551,Z3747⟩,⟨(R u85 Z1105 85),(R Z1870 u116 116),(R Z2830 u56 56),Z3941⟩⟩,⟨⟨⟨Z290,Z4055,Z290,Z290⟩,(R (R Z1392 u75 75) u123 123),(R u106 Z2154 106),(R Z3263 u123 123)⟩,⟨⟨(R u79 (R Z771 u75 75) 79),Z4141,(R u79 (R Z771 u75 75) 79),(R u79 (R Z771 u75 75) 79)⟩,Z1547,Z2375,Z3589⟩,⟨Z969,Z1754,Z2600,Z3782⟩,⟨(R u21 Z1143 21),(R u37 Z1907 37),(R u120 (R Z2908 u116 116) 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1216,(R u37 Z1970 37),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z400,Z4078,Z400,Z400⟩,(R u21 Z1458 21),Z2257,Z3417⟩,⟨(R u21 (R u1 Z849 1) 21),Z1588,(R u79 Z2418 79),Z3645⟩,⟨Z1026,Z1801,(R u37 (R u21 Z2710 21) 37),Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1256 u9 9),Z2022,Z3158⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,Z1507,(R u101 Z2317 101),Z3508⟩,⟨Z908,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3703⟩,⟨(R u85 Z1068 85),Z1845,(R u120 Z2792 120),Z3886⟩⟩,⟨⟨⟨Z183,Z4041,Z183,Z183⟩,(R (R Z1338 u74 74) u122 122),Z2059,Z3231⟩,⟨⟨Z706,Z4127,Z706,Z706⟩,Z1533,(R u106 Z2361 106),Z3563⟩,⟨Z936,(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58),Z3756⟩,⟨(R u85 Z1109 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2840 120),Z3945⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4059,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1424,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3321⟩,⟨⟨(R u79 (R Z775 u75 75) 79),Z4146,(R u79 (R Z775 u75 75) 79),(R u79 (R Z775 u75 75) 79)⟩,Z1554,Z2385,Z3602⟩,⟨Z979,Z1761,(R Z2615 u59 59),Z3787⟩,⟨(R u85 Z1166 85),(R u37 Z1911 37),(R u57 Z2923 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1221 120),(R u101 Z1986 101),(R u57 Z3106 57)⟩,⟨⟨Z404,Z4084,Z404,Z404⟩,(R u85 Z1478 85),Z2266,Z3428⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1595 79),Z2425,Z3656⟩,⟨(R Z1038 u116 116),Z1811,(R u101 (R u85 Z2736 85) 101),Z3868⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4027,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u121 Z1274 121),Z2042,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z647 79),Z4104,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1513,Z2332,Z3514⟩,⟨Z923,Z1653,(R Z2485 u128 128),Z3719⟩,⟨(R u21 Z1077 21),Z1855,Z2797,Z3903⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4045,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u11 Z1355 11),(R u121 (R u106 Z2093 106) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z721,Z4132,Z721,Z721⟩,Z1539,(R u106 Z2367 106),Z3569⟩,⟨Z945,Z1724,Z2577,Z3761⟩,⟨Z1128,(R u101 Z1892 101),Z2850,Z3949⟩⟩,⟨⟨⟨Z332,Z4064,Z332,Z332⟩,Z1431,(R (R Z2191 u44 44) u59 59),Z3326⟩,⟨⟨(R u79 Z807 79),(R Z4151 u60 60),(R u79 Z807 79),(R u79 Z807 79)⟩,Z1562,Z2394,Z3611⟩,⟨Z983,Z1773,Z2636,Z3810⟩,⟨(R u85 Z1171 85),(R u101 Z1934 101),(R u57 Z2927 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4014,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u120 Z1226 120),(R u101 Z1997 101),(R u57 Z3118 57)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4088,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R u85 Z1488 85),(R u37 Z2281 37),Z3452⟩,⟨Z896,(R u79 Z1599 79),Z2429,Z3663⟩,⟨(R u21 Z1046 21),Z1815,Z2753,Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u10 Z1296 10),(R u120 Z2047 120),Z3193⟩,⟨⟨(R u79 Z657 79),Z4108,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1518,Z2344,Z3521⟩,⟨Z927,(R Z1657 u128 128),(R u57 Z2490 57),Z3733⟩,⟨(R u21 Z1083 21),Z1866,Z2823,Z3911⟩⟩,⟨⟨⟨Z284,Z4050,Z284,Z284⟩,Z1372,(R u121 Z2106 121),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u79 Z754 79),Z4136,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1543,Z2371,Z3575⟩,⟨Z959,(R u106 Z1749 106),(R (R Z2591 u116 116) u122 122),Z3775⟩,⟨(R u21 Z1133 21),(R u101 Z1898 101),(R u120 Z2889 120),Z3954⟩⟩,⟨⟨⟨Z345,Z4069,Z345,Z345⟩,(R Z1441 u76 76),(R (R Z2220 u75 75) u123 123),Z3337⟩,⟨⟨Z817,(R Z4157 u60 60),Z817,Z817⟩,(R Z1579 u15 15),Z2409,Z3616⟩,⟨Z990,Z1783,(R (R Z2644 u116 116) u123 123),Z3820⟩,⟨Z1190,(R u101 Z1939 101),(R u121 Z2940 121),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4001,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1206 u56 56),(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z4074,(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,Z1447,(R u106 Z2252 106),Z3395⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4165 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u79 Z1585 79),(R u79 Z2415 79),Z3632⟩,⟨(R (R Z1015 u4 4) u28 28),Z1798,Z2657,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1239 57),Z2011,(R u121 Z3144 121)⟩,⟨⟨(R u12 (R u11 Z522 11) 12),Z4093,(R u12 (R u11 Z522 11) 12),(R u12 (R u11 Z522 11) 12)⟩,Z1501,Z2299,Z3501⟩,⟨Z903,(R (R Z1628 u28 28) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3689⟩,⟨(R u85 Z1062 85),(R (R Z1842 u4 4) u44 44),(R Z2777 u56 56),Z3882⟩⟩,⟨⟨⟨Z177,Z4037,Z177,Z177⟩,Z1325,(R u120 Z2054 120),(R Z3209 u122 122)⟩,⟨⟨(R u10 Z690 10),Z4124,(R u10 Z690 10),(R u10 Z690 10)⟩,Z1529,(R u106 Z2356 106),Z3546⟩,⟨Z932,(R u37 (R u1 Z1677 1) 37),Z2554,Z3749⟩,⟨(R u85 Z1106 85),(R u37 Z1875 37),(R u120 Z2837 120),Z3942⟩⟩,⟨⟨⟨Z291,Z4056,Z291,Z291⟩,(R (R Z1393 u75 75) u123 123),(R (R u106 Z2164 106) u122 122),Z3317⟩,⟨⟨(R u79 (R Z772 u75 75) 79),Z4142,(R u79 (R Z772 u75 75) 79),(R u79 (R Z772 u75 75) 79)⟩,Z1548,Z2379,Z3591⟩,⟨Z970,(R u106 Z1755 106),Z2601,Z3783⟩,⟨(R u21 Z1144 21),(R u37 Z1908 37),(R (R u120 Z2909 120) u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u120 Z1217 120),(R u37 Z1972 37),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z401,Z4079,Z401,Z401⟩,(R u21 Z1461 21),(R u106 Z2260 106),Z3418⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1589 79),Z2420,Z3652⟩,⟨Z1029,Z1808,(R u37 (R u21 Z2716 21) 37),Z3854⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4024,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u121 Z1265 121),Z2026,Z3166⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u15 15),Z4100,(R (R (R Z639 u5 5) u9 9) u15 15),(R (R (R Z639 u5 5) u9 9) u15 15)⟩,Z1510,(R u101 Z2322 101),Z3509⟩,⟨Z920,Z1634,(R Z2482 u128 128),Z3706⟩,⟨(R u85 Z1069 85),Z1848,(R u120 Z2793 120),Z3900⟩⟩,⟨⟨⟨Z186,Z4042,Z186,Z186⟩,(R (R Z1339 u74 74) u122 122),Z2064,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z707,Z4128,Z707,Z707⟩,Z1536,(R u106 Z2362 106),Z3564⟩,⟨Z941,(R u101 (R u65 Z1703 65) 101),(R Z2566 u58 58),Z3758⟩,⟨(R u85 Z1110 85),(R u101 Z1889 101),(R u120 Z2841 120),Z3946⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4060,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1425,(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3322⟩,⟨⟨(R u79 (R Z776 u75 75) 79),Z4147,(R u79 (R Z776 u75 75) 79),(R u79 (R Z776 u75 75) 79)⟩,Z1557,Z2387,Z3606⟩,⟨Z980,Z1765,(R Z2616 u59 59),Z3789⟩,⟨(R u85 Z1167 85),(R u37 Z1913 37),(R u57 Z2924 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4011 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1222,(R u101 Z1987 101),(R u57 Z3111 57)⟩,⟨⟨Z405,Z4085,Z405,Z405⟩,(R u85 Z1481 85),(R Z2274 u76 76),Z3445⟩,⟨Z883,(R u79 Z1596 79),(R u79 Z2426 79),Z3658⟩,⟨(R Z1040 u116 116),Z1812,(R u101 (R u85 Z2742 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1277 121),(R u120 Z2043 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z648 79),Z4105,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1514,Z2333,Z3515⟩,⟨Z924,(R Z1654 u128 128),(R Z2486 u128 128),Z3721⟩,⟨(R u21 Z1078 21),Z1859,Z2798,Z3908⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z4047 u60 60),(R Z193 u76 76),(R Z193 u76 76)⟩,(R u11 Z1358 11),(R u121 (R u106 Z2096 106) 121),(R Z3237 u59 59)⟩,⟨⟨(R Z722 u74 74),Z4133,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1540,(R u106 Z2368 106),Z3570⟩,⟨Z946,Z1728,Z2586,Z3762⟩,⟨Z1129,(R u101 Z1894 101),Z2852,Z3951⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4065,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1433,Z2201,Z3327⟩,⟨⟨(R u79 Z811 79),Z4152,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1566,Z2399,Z3613⟩,⟨Z985,Z1774,Z2639,Z3813⟩,⟨Z1180,(R u101 Z1936 101),(R u57 Z2928 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4015,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u120 Z1227 120),(R u101 Z1998 101),(R u121 Z3132 121)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4089,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u85 Z1490 85),(R u37 Z2284 37),Z3458⟩,⟨Z897,Z1601,Z2435,Z3665⟩,⟨(R u21 Z1050 21),Z1817,Z2770,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4033,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u10 Z1305 10),Z2048,Z3194⟩,⟨⟨(R u79 Z660 79),Z4109,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1519,Z2345,Z3522⟩,⟨Z928,(R Z1658 u128 128),(R u121 Z2516 121),Z3735⟩,⟨(R u21 Z1085 21),(R Z1867 u116 116),Z2824,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z286,Z4051,Z286,Z286⟩,(R Z1389 u123 123),(R u121 Z2109 121),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u79 Z758 79),(R Z4138 u60 60),(R u79 Z758 79),(R u79 Z758 79)⟩,Z1544,(R u106 Z2372 106),Z3577⟩,⟨Z962,Z1750,(R Z2592 u122 122),Z3776⟩,⟨(R u21 Z1140 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2901 120),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4070,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1443 u76 76),(R (R Z2221 u75 75) u123 123),Z3339⟩,⟨⟨Z819,Z4158,Z819,Z819⟩,Z1580,Z2411,Z3617⟩,⟨(R (R Z1010 u4 4) u28 28),Z1785,(R (R Z2645 u116 116) u123 123),Z3821⟩,⟨Z1193,(R u101 Z1940 101),(R u121 Z2941 121),Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
