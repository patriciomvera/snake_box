import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953460881) (lf 193520556818512) (lf 3408231)) (node (lf 1946329107) (lf 95507501207548606221221916) (lf 16040960233) (lf 126454307012636)) (node (lf 8117414155484147122316) (lf 12027736550504854511622) (lf 13946306041455445753914) (lf 8117414155484147122316)) (node (lf 57727112241189) (lf 186922480205844) (lf 3326245) (lf 57727112241189))) (node (node (lf 11074117765) (lf 1387141674136010772) (lf 1892455) (lf 3375481)) (node (lf 1237015) (lf 9298010295745849426076) (lf 811059) (lf 136351522422836)) (node (lf 6509830169) (lf 1477237857751449608) (lf 1139548161054703804) (lf 6509830169)) (node (lf 1532079) (lf 9076798001593970114710) (lf 3506485) (lf 1532079))) (node (node (lf 1122313) (lf 136902151184565) (lf 9076870068535266164902) (lf 3359103)) (node (lf 118207768879239) (lf 140200686117039) (lf 1859763) (lf 1835104)) (node (lf 106113677893777) (lf 6375989319) (lf 1148555359906676926) (lf 106113677893777)) (node (lf 15906218125) (lf 123709890863261) (lf 3547567) (lf 15906218125))) (node (node (lf 112710479126669) (lf 12819325083) (lf 15906480301) (lf 92369177608216)) (node (lf 7969822186296669536392) (lf 7121298999747529801888) (lf 25233924200) (lf 7969822186296669536392)) (node (lf 98967590576260) (lf 15101206735) (lf 3383707) (lf 98967590576260)) (node (lf 35737416622121) (lf 6376087639) (lf 3473751) (lf 35737416622121)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 193520556703776) (lf 3178861)) (node (lf 1677893637) (lf 139101174472891) (lf 15906709713) (lf 98967321215016)) (node (lf 4228128791) (lf 117661570228358) (lf 17114816731) (lf 4228128791)) (node (lf 10920940888539839889416) (lf 52232641372183) (lf 3522857) (lf 10920940888539839889416))) (node (node (lf 2617319431) (lf 9002857885867424759956) (lf 61029808136231) (lf 3473785)) (node (lf 204823) (lf 4362592303) (lf 2056437) (lf 123158187999296)) (node (lf 18143888220177) (lf 1794253) (lf 2089087) (lf 18143888220177)) (node (lf 4094042157) (lf 136904298930329) (lf 3424567) (lf 4094042157))) (node (node (lf 22541666164741) (lf 106115288604825) (lf 66527500754985) (lf 3506559)) (node (lf 13745439023113) (lf 35738356260913) (lf 16712114357) (lf 139653010145376)) (node (lf 123705863905425) (lf 14966989007) (lf 3187075) (lf 123705863905425)) (node (lf 4228243495) (lf 1135028616763637916) (lf 3490121) (lf 4228243495))) (node (node (lf 6493974569610265067656) (lf 68723839311931) (lf 69826438291535) (lf 123155503644696)) (node (lf 102814874558611) (lf 869299194036617376) (lf 1121531563521933496) (lf 102814874558611)) (node (lf 2751782919) (lf 15101206673) (lf 3178773) (lf 2751782919)) (node (lf 11215908654132681342992) (lf 8523604055) (lf 3490139) (lf 11215908654132681342992)))) (node (node (node (lf 2483101701) (lf 12148170899) (lf 123709890961569) (lf 3211631)) (node (lf 3556941829) (lf 106115557138589) (lf 1071986469257216176) (lf 126455112319016)) (node (lf 6375858199) (lf 4765294601) (lf 208915598884972) (lf 6375858199)) (node (lf 128104447385737) (lf 1540282755446259734) (lf 3309867) (lf 128104447385737))) (node (node (lf 4765048839) (lf 4228276247) (lf 13208364209916567142438) (lf 3219847)) (node (lf 5838675991) (lf 8523358271) (lf 2056439) (lf 138551351017536)) (node (lf 53330676293661) (lf 7315529805) (lf 1720444884832075838) (lf 53330676293661)) (node (lf 7315365933) (lf 12765696389844703002650) (lf 3244349) (lf 7315365933))) (node (node (lf 2751668233) (lf 864792845361676440) (lf 15638257833) (lf 105562780467216)) (node (lf 1261025489527685128) (lf 1441187619047702560) (lf 16712130775) (lf 2080894)) (node (lf 29140078370853) (lf 16040845519) (lf 3293443) (lf 29140078370853)) (node (lf 91277957943850287122137102) (lf 6510338139) (lf 3375445) (lf 91277957943850287122137102))) (node (node (lf 3422724115) (lf 35738221977629) (lf 17114718439) (lf 138548666662936)) (node (lf 119859250954395) (lf 1630279) (lf 1121530463204868280) (lf 119859250954395)) (node (lf 10847144907794660253702) (lf 745555) (lf 3424537) (lf 10847144907794660253702)) (node (lf 12953460911) (lf 123710025162959) (lf 3440993) (lf 12953460911)))) (node (node (node (lf 4630683653) (lf 33538661720085) (lf 1013431976446263456) (lf 3482023)) (node (lf 86321931657349) (lf 139101174472861) (lf 1007715) (lf 117659824472116)) (node (lf 4362346525) (lf 5436383241) (lf 208915598770236) (lf 4362346525)) (node (lf 8560118009301034107016) (lf 8191327264458147414166) (lf 3244337) (lf 8560118009301034107016))) (node (node (lf 11208351879) (lf 170428463366166) (lf 9076870068535266394310) (lf 3416479)) (node (lf 5838659591) (lf 516143) (lf 2056419) (lf 126458199326806)) (node (lf 53330676293649) (lf 15906611405) (lf 140203773386943) (lf 53330676293649)) (node (lf 12684992677) (lf 139103322218715) (lf 3408193) (lf 12684992677))) (node (node (lf 92919001325701) (lf 4094124083) (lf 1941613) (lf 136349106503696)) (node (lf 119307817394313) (lf 106115691389105) (lf 2039929) (lf 138555109113976)) (node (lf 99517413531813) (lf 53331750412305) (lf 3449251) (lf 99517413531813)) (node (lf 12819226791) (lf 69825498701903) (lf 3539285) (lf 12819226791))) (node (node (lf 12013756563) (lf 68723839311901) (lf 17114718383) (lf 105563585773596)) (node (lf 10478020865789331144716) (lf 5839052807) (lf 8389615675) (lf 10478020865789331144716)) (node (lf 126455515504774) (lf 14698569875) (lf 3490077) (lf 126455515504774)) (node (lf 12953460909) (lf 140202699579599) (lf 3228003) (lf 12953460909))))) (node (node (node (node (lf 141838207991812) (lf 1466419) (lf 1585320401457250336) (lf 3457383)) (node (lf 3556941843) (lf 95509714830349899919622172) (lf 16040960209) (lf 136349911810076)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 17114833147) (lf 8117414157133615890572)) (node (lf 57727649128487) (lf 186922480205844) (lf 3309863) (lf 57727649128487))) (node (node (lf 11074183301) (lf 103916265447603) (lf 57731273482279) (lf 3408249)) (node (lf 1677910035) (lf 1564735) (lf 679987) (lf 138550545711156)) (node (lf 4362346513) (lf 1477237857751433224) (lf 1139548161054572732) (lf 4362346513)) (node (lf 12483674284) (lf 136904298930391) (lf 3522869) (lf 12483674284))) (node (node (lf 22541666164743) (lf 101716973658265) (lf 9076870067985174806694) (lf 3383707)) (node (lf 83573018345606) (lf 105565935583406) (lf 1728691) (lf 126458870415456)) (node (lf 123705863938193) (lf 7449731143) (lf 1148553160883421374) (lf 123705863938193)) (node (lf 3288719399) (lf 139103322218653) (lf 3211591) (lf 3288719399))) (node (node (lf 95667176464518) (lf 1548349) (lf 139104127393965) (lf 98966247473176)) (node (lf 7969822190145161576584) (lf 869299194305118384) (lf 25233924200) (lf 7969822190145161576584)) (node (lf 1368103) (lf 123709085573265) (lf 3211529) (lf 1368103)) (node (lf 35737416605737) (lf 8523604059) (lf 3490135) (lf 35737416605737)))) (node (node (node (lf 9798992004) (lf 483379) (lf 123710025212121) (lf 3244397)) (node (lf 3556974613) (lf 139100906021045) (lf 15906709681) (lf 105564391079976)) (node (lf 6375612439) (lf 126457663250566) (lf 17114816699) (lf 6375612439)) (node (lf 10920940892388331929608) (lf 1540282755446358086) (lf 3162411) (lf 10920940892388331929608))) (node (node (lf 4764803079) (lf 9002839869819446395028) (lf 13208364209916567371846) (lf 3506553)) (node (lf 5838675991) (lf 532543) (lf 2007267) (lf 1572928)) (node (lf 35736342732825) (lf 1794255) (lf 69827243663423) (lf 35736342732825)) (node (lf 7315267629) (lf 123159866687640) (lf 3506487) (lf 7315267629))) (node (node (lf 1677795333) (lf 136902151184553) (lf 7047274537) (lf 85771570872336)) (node (lf 10330320810210796666888) (lf 35738221944865) (lf 16980549813) (lf 1884262)) (node (lf 123708011454617) (lf 16040730831) (lf 3195139) (lf 123708011454617)) (node (lf 3154436111) (lf 1826911) (lf 3244363) (lf 3154436111))) (node (node (lf 7674638256168252833928) (lf 33539064504349) (lf 69826438291503) (lf 1245208)) (node (lf 120407060603027) (lf 869298094524989600) (lf 1121531563521802424) (lf 120407060603027)) (node (lf 6912548903) (lf 1008921229322190992) (lf 3227925) (lf 6912548903)) (node (lf 106114751783081) (lf 8523604047) (lf 3318163) (lf 106114751783081)))) (node (node (node (lf 4630585349) (lf 102266662445202) (lf 1013431976714764496) (lf 3244399)) (node (lf 83417800140907063963435012) (lf 139101174472885) (lf 130857723101360) (lf 136350717116456)) (node (lf 1318945) (lf 7047094343) (lf 1711436586065690684) (lf 1318945)) (node (lf 6789194545579406164104) (lf 119311441748167) (lf 3326251) (lf 6789194545579406164104))) (node (node (lf 10134560903) (lf 170428463464486) (lf 128108608413863) (lf 3309947)) (node (lf 188435) (lf 516155) (lf 2023651) (lf 139650862661696)) (node (lf 35736342700049) (lf 7315497029) (lf 1720444884831944766) (lf 35736342700049)) (node (lf 7315234829) (lf 14967087323) (lf 3277117) (lf 7315234829))) (node (node (lf 79790579942186610048679940) (lf 1116998273120764072) (lf 136904835915945) (lf 123154966773776)) (node (lf 1261025489527668744) (lf 1441187619047604256) (lf 17114783975) (lf 136354877866086)) (node (lf 29139809902597) (lf 8781650092566125265038) (lf 3326211) (lf 29139809902597)) (node (lf 11879702695) (lf 53332690001999) (lf 3391829) (lf 11879702695))) (node (node (lf 82814444134824463330082835) (lf 68723839311925) (lf 16040911055) (lf 139648178307096)) (node (lf 119859250946194) (lf 5839118407) (lf 2056315) (lf 119859250946194)) (node (lf 127005338443943) (lf 679955) (lf 3473689) (lf 127005338443943)) (node (lf 106114751766697) (lf 140202833862871) (lf 3490145) (lf 106114751766697)))) (node (node (node (lf 4630814725) (lf 1387141674136125476) (lf 1013430876934635680) (lf 3359091)) (node (lf 99516339658901) (lf 139100905971885) (lf 1007699) (lf 123157382692916)) (node (lf 6509830173) (lf 1477237857751449668) (lf 139105067180253) (lf 6509830173)) (node (lf 163831125229612) (lf 9076798002144061571222) (lf 3375413) (lf 163831125229612))) (node (node (lf 11208417415) (lf 1396149972701069334) (lf 9076870068535266394278) (lf 3441021)) (node (lf 712727) (lf 8523341871) (lf 2056403) (lf 136353804124246)) (node (lf 88521223381137) (lf 15906480269) (lf 1148555360443678942) (lf 88521223381137)) (node (lf 11611185293) (lf 123709890977949) (lf 3440961) (lf 11611185293))) (node (node (lf 92919001391241) (lf 8254890043) (lf 200118431744044) (lf 138548129792016)) (node (lf 6789122479188201341064) (lf 106115691389089) (lf 25233924200) (lf 139654620758136)) (node (lf 99517145063557) (lf 6510223437) (lf 3482023) (lf 99517145063557)) (node (lf 11745419407) (lf 6510338127) (lf 3359063) (lf 11745419407))) (node (node (lf 7748434236364146507923) (lf 33538661785629) (lf 16040714415) (lf 117658213859356)) (node (lf 10478020867438799912972) (lf 6912794631) (lf 8523833435) (lf 10478020867438799912972)) (node (lf 1384489) (lf 119861130453138) (lf 3178789) (lf 1384489)) (node (lf 106114751733905) (lf 1008928926708973774) (lf 3309923) (lf 106114751733905))))) (node (node (node (node (lf 1106053) (lf 434227) (lf 193520556818464) (lf 3506535)) (node (lf 29139004497941) (lf 106115557187765) (lf 16040960177) (lf 138548935098396)) (node (lf 2214813719) (lf 118211393151111) (lf 16980599003) (lf 2214813719)) (node (lf 57727112224777) (lf 22817570836) (lf 3424553) (lf 57727112224777))) (node (node (lf 1105927) (lf 6936804533563976614036) (lf 57731273252903) (lf 3424633)) (node (lf 1677910035) (lf 4362592315) (lf 1666398938913718322) (lf 139650057355316)) (node (lf 6509830161) (lf 181425459019852) (lf 1139548160517701820) (lf 6509830161)) (node (lf 1417261) (lf 123709622509721) (lf 3359031) (lf 1417261))) (node (node (lf 1677795335) (lf 136901614280873) (lf 1908841) (lf 3408255)) (node (lf 117657878806662) (lf 139650796044462) (lf 9224480056518695862450) (lf 136354475212896)) (node (lf 123708011454621) (lf 7449862223) (lf 9408965512754617893054) (lf 123708011454621)) (node (lf 4228259887) (lf 139103053652125) (lf 3408201) (lf 4228259887))) (node (node (lf 44533509398537) (lf 35738222026805) (lf 138554371571884) (lf 105563317338136)) (node (lf 7969822190145161560200) (lf 869299194305118368) (lf 136904835801273) (lf 7969822190145161560200)) (node (lf 3154452519) (lf 15101206733) (lf 3244301) (lf 3154452519)) (node (lf 35737416572945) (lf 69825364418639) (lf 3539287) (lf 35737416572945)))) (node (node (node (lf 1089541) (lf 417811) (lf 123710025179345) (lf 3309933)) (node (lf 1946329093) (lf 139100906021021) (lf 130857723298000) (lf 123156577386536)) (node (lf 6375858209) (lf 5436399685) (lf 16846119099) (lf 6375858209)) (node (lf 10920940892388331913224) (lf 1540282755446358038) (lf 3244331) (lf 10920940892388331913224))) (node (node (lf 2617434119) (lf 9002857884217955877012) (lf 13208364209916567371814) (lf 3539321)) (node (lf 1677910023) (lf 8523358271) (lf 2007251) (lf 126456722931776)) (node (lf 53328528777241) (lf 14631420108) (lf 69827243532351) (lf 53328528777241)) (node (lf 4094009381) (lf 136354006220952) (lf 3522871) (lf 4094009381))) (node (node (lf 22541666230281) (lf 136902151184537) (lf 8121032745) (lf 92368640737296)) (node (lf 1261025489527685140) (lf 11806208975238779502624) (lf 17114800375) (lf 2031736)) (node (lf 123708011454609) (lf 14966972615) (lf 3227907) (lf 123708011454609)) (node (lf 4228243471) (lf 53332690034775) (lf 3293515) (lf 4228243471))) (node (node (lf 1543675923) (lf 68723570860085) (lf 1648378493358686254) (lf 126454038577176)) (node (lf 120409073885339) (lf 630853) (lf 9187586568371679461560) (lf 120409073885339)) (node (lf 6912598055) (lf 1728595) (lf 3375385) (lf 6912598055)) (node (lf 11879702697) (lf 123710025195735) (lf 3375457) (lf 11879702697)))) (node (node (node (lf 4630618117) (lf 1482805) (lf 1013431976714764448) (lf 3285391)) (node (lf 86321931657363) (lf 106115557073053) (lf 130857454665904) (lf 139649252048936)) (node (lf 2214830105) (lf 5436399625) (lf 208915598884924) (lf 2214830105)) (node (lf 8560118009301034123428) (lf 122610110881991) (lf 3457327) (lf 8560118009301034123428))) (node (node (lf 11208302727) (lf 170428463464470) (lf 127008828350631) (lf 3375485)) (node (lf 5838659603) (lf 8523341883) (lf 2023635) (lf 123159664394326)) (node (lf 53328528744465) (lf 14832771277) (lf 1720444884026638398) (lf 53328528744465)) (node (lf 11879686309) (lf 14967070931) (lf 3350935) (lf 11879686309))) (node (node (lf 84122371432583) (lf 1116998273120665752) (lf 16712016041) (lf 1179664)) (node (lf 101715631349911) (lf 1441187618913386528) (lf 17114783959) (lf 138553901154406)) (node (lf 1315075283132653572) (lf 1712209) (lf 3350935) (lf 1315075283132653572)) (node (lf 12819243183) (lf 69825498701911) (lf 3424597) (lf 12819243183))) (node (node (lf 10134659219) (lf 35738221912093) (lf 16040911023) (lf 92369446043676)) (node (lf 33537051025429) (lf 6912860231) (lf 8523849851) (lf 33537051025429)) (node (lf 127004935774343) (lf 14698602707) (lf 3490073) (lf 127004935774343)) (node (lf 11879686313) (lf 140202833862863) (lf 3514795) (lf 11879686313)))) (node (node (node (lf 10000343173) (lf 1387141674136125460) (lf 23757373539) (lf 3391859)) (node (lf 99516071190661) (lf 139100905971869) (lf 1007667) (lf 1474612)) (node (lf 2214797329) (lf 1477224662940811272) (lf 139104127525053) (lf 2214797329)) (node (lf 1433773) (lf 9076770979996205891734) (lf 3391797) (lf 1433773))) (node (node (lf 13355901063) (lf 106115288703145) (lf 8781695141208057757862) (lf 3506557)) (node (lf 5838659591) (lf 1040447) (lf 2056371) (lf 138552827412566)) (node (lf 106113677893785) (lf 1695823) (lf 1148555360443678910) (lf 106113677893785)) (node (lf 15906218149) (lf 139103053766813) (lf 3506497) (lf 15906218149))) (node (node (lf 684626317392527492) (lf 12819341499) (lf 16980484301) (lf 139647641436176)) (node (lf 7969714099905612644488) (lf 106115557171361) (lf 25233924200) (lf 139654889193596)) (node (lf 99517413499013) (lf 53331750395921) (lf 3514795) (lf 99517413499013)) (node (lf 16040583343) (lf 8523620447) (lf 3408215) (lf 16040583343))) (node (node (lf 1220629) (lf 68723570810925) (lf 140203773452495) (lf 123155772080156)) (node (lf 103914654638235) (lf 56630687948871) (lf 8523833403) (lf 103914654638235)) (node (lf 26940786663461) (lf 22817685572) (lf 3227941) (lf 26940786663461)) (node (lf 12953460905) (lf 1843297) (lf 3342691) (lf 12953460905))))) (node (node (node (node (lf 1204357) (lf 3959857203) (lf 1585320401457250336) (lf 3539303)) (node (lf 1946361877) (lf 106115557187741) (lf 16040927409) (lf 139648446742556)) (node (lf 4228128795) (lf 127008023044231) (lf 16980598971) (lf 4228128795)) (node (lf 10920940892388331929636) (lf 1761367) (lf 3457321) (lf 10920940892388331929636))) (node (node (lf 1543577607) (lf 9002857885867424759972) (lf 61029808365607) (lf 3449251)) (node (lf 47830433718291) (lf 69823350956091) (lf 2023669) (lf 117660629778496)) (node (lf 6510092321) (lf 1695949) (lf 1139544861982818492) (lf 6510092321)) (node (lf 3288703013) (lf 136903762043033) (lf 3408183) (lf 3288703013))) (node (node (lf 2751537159) (lf 136901614280857) (lf 8121032807) (lf 3441023)) (node (lf 1253401) (lf 1581121) (lf 16980582645) (lf 138553498501216)) (node (lf 106113677861009) (lf 14027448519) (lf 3162371) (lf 106113677861009)) (node (lf 7449485359) (lf 1008927827197264028) (lf 3424585) (lf 7449485359))) (node (node (lf 114909770817673) (lf 35738222026781) (lf 1957999) (lf 117657945423896)) (node (lf 3959660571) (lf 869299194305052832) (lf 1121531563521933528) (lf 3959660571)) (node (lf 56628003282983) (lf 14027432081) (lf 3391763) (lf 56628003282983)) (node (lf 11215841098488869093392) (lf 6376054863) (lf 3391835) (lf 11215841098488869093392)))) (node (node (node (lf 1409359877) (lf 12550840499) (lf 123710025179297) (lf 3342701)) (node (lf 3557007381) (lf 106115557138605) (lf 130857723297968) (lf 1376296)) (node (lf 4228079639) (lf 7047012421) (lf 2072701) (lf 4228079639)) (node (lf 101716705222823) (lf 1540278906820018198) (lf 3260715) (lf 101716705222823))) (node (node (lf 4764917767) (lf 9002857885867424645268) (lf 13208337187768711561254) (lf 3187075)) (node (lf 47830433718279) (lf 69823350956079) (lf 2007219) (lf 136352327729216)) (node (lf 35736342732817) (lf 5436448837) (lf 1720444884832075870) (lf 35736342732817)) (node (lf 7315234853) (lf 136354476007576) (lf 3178813) (lf 7315234853))) (node (node (lf 1677860873) (lf 136901614182553) (lf 16712016103) (lf 98965710602256)) (node (lf 1261021641035644936) (lf 1441187619047702576) (lf 16712130791) (lf 2064508)) (node (lf 864779649611399312) (lf 16040714439) (lf 3252619) (lf 864779649611399312)) (node (lf 7449600047) (lf 69825498701915) (lf 3342667) (lf 7449600047))) (node (node (lf 1812111379) (lf 35738221977645) (lf 1648386740299874350) (lf 136349643374616)) (node (lf 102265051635858) (lf 565253) (lf 1121531562716496056) (lf 102265051635858)) (node (lf 6912532487) (lf 712787) (lf 3408153) (lf 6912532487)) (node (lf 106114751783057) (lf 140202833862875) (lf 3408225) (lf 106114751783057)))) (node (node (node (lf 2483200005) (lf 33538661834773) (lf 1013431976714698912) (lf 3342703)) (node (lf 99516071190675) (lf 139101174472877) (lf 129757943038128) (lf 105565196386356)) (node (lf 2214830097) (lf 7047094341) (lf 1711436586065690684) (lf 2214830097)) (node (lf 8560118009301034123400) (lf 9076798002144061571270) (lf 3178801) (lf 8560118009301034123400))) (node (node (lf 13355786375) (lf 170427658059798) (lf 131407143297191) (lf 3391869)) (node (lf 188423) (lf 8523341883) (lf 2023603) (lf 1753174)) (node (lf 53330676293657) (lf 15906513101) (lf 14093884496544365527102) (lf 53330676293657)) (node (lf 15906250925) (lf 9224371956933029675162) (lf 3375425) (lf 15906250925))) (node (node (lf 92919001325703) (lf 4228358203) (lf 136355080093864) (lf 126453501706256)) (node (lf 119307817394325) (lf 106115691421857) (lf 16577781975) (lf 139653412798566)) (node (lf 1315079681447600132) (lf 6510223439) (lf 3416479) (lf 1315079681447600132)) (node (lf 16040468655) (lf 6510338135) (lf 3490133) (lf 16040468655))) (node (node (lf 10403111059) (lf 68723839311917) (lf 17114718415) (lf 98966515908636)) (node (lf 10478020867438799962132) (lf 6912925767) (lf 8389615707) (lf 10478020867438799962132)) (node (lf 95668787273862) (lf 14430134419) (lf 3522841) (lf 95668787273862)) (node (lf 106114751766673) (lf 140202699612375) (lf 3539297) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 1387137825643986964) (lf 1884387) (lf 3252619)) (node (lf 702645114753925252) (lf 139100905906333) (lf 811091) (lf 126455917625396)) (node (lf 4362346521) (lf 1477237857080344584) (lf 1139548161054703836) (lf 4362346521)) (node (lf 1532077) (lf 9076798002144061472918) (lf 3424565) (lf 1532077))) (node (node (lf 13356032135) (lf 106115288703129) (lf 9076843046387410583718) (lf 3539325)) (node (lf 118207768879251) (lf 140200686117051) (lf 1859795) (lf 139652339056726)) (node (lf 123705863938201) (lf 6376005711) (lf 1148555360443547838) (lf 123705863938201)) (node (lf 15906349229) (lf 139103322218701) (lf 3522881) (lf 15906349229))) (node (node (lf 9887797121270329483268) (lf 12685107355) (lf 16980484269) (lf 85772107743256)) (node (lf 7969822190145161576596) (lf 106115288670369) (lf 3080313) (lf 7969822190145161576596)) (node (lf 94569275629700) (lf 6510223377) (lf 3547567) (lf 94569275629700)) (node (lf 1450033) (lf 69825364451415) (lf 3424599) (lf 1450033))) (node (node (lf 1677893651) (lf 68723570810909) (lf 140203773452463) (lf 1277980)) (node (lf 8117414157133615939724) (lf 56630687883271) (lf 8255135803) (lf 8117414157133615939724)) (node (lf 22542605918217) (lf 22817685524) (lf 3309861) (lf 22542605918217)) (node (lf 11879653521) (lf 53332689952801) (lf 3359079) (lf 11879653521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b7e08c82ab05a1 0xe2a370c2f70715 0x17c2371c2fd07a6 0x1b9620285710c4e) (w 0x89611284af045d 0xaf4257c4f50a65 0x1ba61b7838c8dcf 0x1bae288849b06f9)) (q (w 0x1bb615f82c10345 0xe42377c49b0a65 0x3442b685610bb6 0x12a429246f187ae) (w 0xf5c1c845258a4e 0x814045821c8a4f 0xa4411f82288de7 0x13541fc83968deb))) (q (q (w 0x1be632185da8def 0x1bee21784a1046d 0x156c2ae86030b56 0x5ac1c885e10bc6) (w 0x16922adc2f70896 0x1bfe2b686fd8c86 0x22c10280cd046a 0x1c0e1ee86e68e03)) (q (w 0x17bc382c6390c6d 0xaec0b282328e0f 0x15ec2c681550336 0x151c2a685490a9e) (w 0x2c406647098006 0x12d425d853a8e17 0x1c3e37c856c8e1b 0x1c46299849d0469)))) (q (q (q (w 0x15642ae86470b56 0xe32389c5df0bc6 0x81411a47158946 0x147a38cc0bb0e2f) (w 0xdbc1bf471b8a06 0x1c7e32186408e3b 0x1c861b780bb071d 0x2ec1f487130719)) (q (w 0x12d41cf472386de 0x21410e43998732 0x12d60558526873f 0x1a2a0bcc1d902f1) (w 0x1c6a293c6af049e 0x8fc345471b898e 0x190c31047258486 0x140c29147278c82))) (q (q (w 0x176c32185d08e53 0x1cb631c85b88e57 0x13ba397c24d0a4d 0x1a4a278c4f1094e) (w 0x149e293872f0492 0x1904349c6430bd9 0xe02398c4070e5f 0x186c25247338e56)) (q (w 0x18642f0461b8ac2 0x1bf42cd47358c06 0x1ce631c85d28e6f 0x1a4c2ed473b8bde) (w 0xe2a349c4030bb7 0x17d42f9473d8bb6 0x16722dec5bd0e7f 0x87a166c2cd0e5a))))) (q (q (q (q (w 0x19ba3a0c5570b3a 0x149c33086650496 0x1d0e26384ea8a4f 0x100a3a2c6270ba9) (w 0x140c29047478e76 0x1d2e15685328e93 0x16da3a6c6430b6d 0x12dc114474f8dfa)) (q (w 0x1d4e0f981a28ea3 0x72e0e681cb0465 0x87a0e6c1fd05d5 0x131c3514755840a) (w 0x15742bc47578992 0x137c2ae862a8af3 0x17ac2e645f38be6 0x1d660cd83250b22))) (q (q (w 0x1a823adc4d109d5 0xb8a3aec4cb098e 0xa4c291475f83fa 0x164a3b1c4cb0ec3) (w 0xe722c9c19b0aaa 0x18e43114765895a 0x1da626f87678b3a 0x1bbc1c5476b8eaa)) (q (w 0xa7426585228edb 0x1dc615182d28edf 0x16723b9c1b50345 0x117429247758c72) (w 0x16823bcc3c50eef 0x87c3bdc5d70bea 0x1d34320477d8702 0xe0e25183828e9b)))) (q (q (q (w 0x13a23bfc5f50bad 0x9142744781899a 0x1a6c0a586968f07 0x1e1e0fe81988f0b) (w 0x1e2609f813d0d51 0x16ec3c5c6270c49 0xb4c3c7c4dd0f1b 0x1e4e39c86228f23)) (q (w 0x14ca2ffc6430bfd 0x14141db464389f6 0x1e5e1df84128f2b 0x66a3ccc3bd0659) (w 0x133427545918b22 0x5d60ba81968f37 0xeda3cec3c30edd 0xe32075c37901d6))) (q (q (w 0xa6417543798dde 0x1d3c16846ef827a 0x15842d282368e9f 0x1e86313863a8f3f) (w 0x145411986fd0c69 0x8ca3d1c4f5055a 0x1cb431b47a5855a 0x264072472d85a2)) (q (w 0x161431385ba8f4f 0x143628684c48b0b 0x1db23d4c1270809 0x15642ae86470bc6) (w 0xf5411985a90b56 0x189c2ef476d855a 0x1d2c1c585df8c8e 0xf543b6849d0946)))))) (q (q (q (q (q (w 0x1eae26784e68edb 0x171a3d6c2b105a5 0x1ebe2f885c78c4e 0x12523d8c4070642) (w 0x14ea3d9c177031e 0x189c2d447b58a06 0x14cc11985a98c8e 0x1ede0e984948c8f)) (q (w 0x16343dcc61f0a99 0xa6c0d147bb8006 0x1ee42e547bd8516 0x14523dcc3250006) (w 0x81410d47bf8e0e 0x1f0e1ea838a8f83 0x1f162e986390b89 0x68a3e3c2050465))) (q (q (w 0x1e6214fc28d053e 0x1cbc2994799878a 0x154e2aa85528f93 0x15562b086410e05) (w 0x16ac3e5c5f50bc5 0x1f3e15687c68f9b 0xdfa3e8c5050989 0x118c0d147d3811e)) (q (w 0x148c2828507065a 0x118e3cc829f0a4a 0x14523eac3550929 0xaf432347d789ea) (w 0x1022323c4f507ba 0x16f416847078e0e 0x1cf420245bd880a 0x1a6409b836f0e7b)))) (q (q (q (w 0xe54122824b0d2e 0xf2c17884e709d2 0x1a66264869c8d2f 0x5dc21984cf0d2e) (w 0x1aaa34bc03f03b2 0x15842cd86f304e6 0x92c10282330b4a 0x10cc0b1839509e2)) (q (w 0xfc0ec81770546 0xd3418446978d2e 0x1a5e01f86970fb3 0xfea3edc36f0715) (w 0x12a428484e7072a 0x133c1a686970a7a 0x19ac21b843307fa 0x1cb639685148d2f))) (q (q (w 0x123c1a384610659 0x68c0c787dd892a 0x142c0ec84e902ee 0x14ec2a184a90a12) (w 0x10cc01f84cf0d2e 0x1efc2024697886e 0x12540db848c8f7f 0x1f862ed84048fbf)) (q (w 0x12a43f1c3950a75 0x139a3f2c4e909e2 0x14f41ca87e78952 0x1f7c23247e98a86) (w 0x1f6429d47eb891a 0x74c0c781768fdb 0x1f663ec85428fdf 0x1eca3f8c50b0345))))) (q (q (q (q (w 0xc241a387b38f6e 0x1fce3e682368f6f 0x1bc609080ab0de1 0x15da2e4c5f50b91) (w 0x81432345778abe 0x10223fac1630c8f 0x21c33b47d58faa 0x1e0e26487828fef)) (q (w 0xdfa3a2c7450c75 0x18ec2eb85150936 0x167c2d085590aba 0x1acc13986f30abb) (w 0x153c2a680028b3f 0xbac03381988a9b 0x11941b581bf037a 0x12542478347066e))) (q (q (w 0x92c0fe850f07fa 0x1fd42cf8433086e 0x133c3c1869d0116 0x17541bf40678866) (w 0x87431d84a30ab2 0x1f0a0ccc55d0a2a 0x153e1b7837f0e56 0x15660ec81d305c5)) (q (w 0x167e10f84a306fd 0x17560ec81d305cd 0x123c24a833708c9 0x5dc0ce81d30c77) (w 0xf7420247f58a1e 0x10cc01f87f48ff3 0x19ac34b8067086e 0x13602680d080cf)))) (q (q (q (w 0x662286c3750a19 0x144234bc08b04e6 0x157c2c447f58666 0x1fee2af85ac8b13) (w 0x1d523fec1730345 0x157c2d147ff8116 0x1eee3dd819a8b47 0x872400c4590a21)) (q (w 0x200e24e855d8aba 0x1a5e34b82730116 0x8ca2c6c58d0335 0x1d141bf48058942) (w 0xdfc24d85108e8b 0x172e2e58324900f 0x1452404c2850345 0x174c31b837d0936))) (q (q (w 0x1f8c27345d38aae 0x1b4436784c70a06 0x202e0cf82c28fc7 0x10dc21984cf0fc5) (w 0x167431c856e8fc7 0x6e60dc82288b3b 0x1c02406c08b043d 0x4b4407c0a9057a)) (q (w 0x118e26384630cf2 0x17b416981df0fa9 0x1e942d285610b6e 0x118c09b82ad040a) (w 0x19c3f1817302c6 0x10cc21b866b0606 0x92c27444638d3a 0x1e0c23147d5898e))))))) (q (q (q (q (q (q (w 0x118e26784330faa 0x84a3eac08b0fed 0x12743a5407980f2 0x15842d286410f4a) (w 0x84e09b84070bda 0x1932320c121101d 0x8e2326c051009e 0x157c2fb47f78152)) (q (w 0x80c3d285ad0812 0xe4e1c984e68abf 0x131c2d6c4cf09d1 0x44c407869c9023) (w 0x1e41db851d0baa 0xfc0bb81a10482 0x157c35540798a0a 0x4dc09686788abf))) (q (q (w 0x88c29187990abe 0x1414262807904a2 0x123c1aa845d065a 0x58c26783950f66) (w 0x74c2638303086e 0x118c408803f02ee 0x10d433580670fc6 0x127429940798866)) (q (w 0x88e37f80d0825b 0x10cc267807909cd 0x133c2638393098e 0x1ce42b740798866) (w 0xe562d287f68727 0x10d62a485470005 0x12541aa83dd0425 0x4dc2db82d303be)))) (q (q (q (w 0x15841ca4213855a 0x10cc0b182ad0426 0x1d5a109c7e3086e 0x190435143958c82) (w 0x133c1ca84e90482 0x84c35887e30866 0xe5615e87f68427 0x19ac03380790425)) (q (w 0x84e30c858680f3 0x1c3c1c744638ae6 0x151e1b780b10e16 0x20322a4c7f3071d) (w 0xe4c066455f8b46 0xe4c1bf456186fe 0x169605680d08b0f 0x15c2033c0670d9d))) (q (q (w 0xaac11c45718c4e 0xf543f087c28c4f 0x1e66281853c8d47 0x19c26383ab09cd) (w 0xff403c8433099e 0x1e6151823880cf 0x1cb23d9c205046d 0x342396c4f5055a)) (q (w 0x18dc28847e18152 0x1d3c3e345578aae 0x87424e85148c6f 0x1f8e31e85a10e9f) (w 0x139c27483a70f6d 0x10dc219803f099e 0x1d5e3ab87b780ce 0x1c8a3f9c08f0a9d))))) (q (q (q (q (w 0x2ec2a44723857a 0x8141788163101b 0x1af41b787570d7a 0x18ea35ec7b7098e) (w 0x1fbc3abc177033a 0x1af41d384f1049e 0x19c21b8433007e 0x157235ec7b7098e)) (q (w 0x1f1a2aec27f011e 0x1f41bf47b78556 0x175c2fa87e29023 0x8ec3e6838e8baf) (w 0x91c26484ec8fc7 0x2026147880889db 0xc2419383470fd5 0x5dc12784ef074e))) (q (q (w 0x10dc219803f099e 0x19e35e850f00ce 0x18ea277c7e90fb1 0x19c0ce81d30a1e) (w 0x19e35e8433086e 0x93c3f784c70ead 0x1b241d484f109ce 0x1f9425487ec8d7b)) (q (w 0x93c0bb475789d2 0x1af427781d90eae 0x76427746bd807e 0x1fc2277c03f02ee) (w 0x8723ecc5090fba 0x1f643f647378e6e 0x10cc3f784ef02e6 0x1f9601f8437099e)))) (q (q (q (w 0x22c11c86ff0199 0x1a6c35480a9023e 0x1f6429d47ed87e6 0x1fa415181630fda) (w 0xe8c3f3853a8fb3 0x1f943ec866907e6 0x13bc3c181730496 0x10cc01f84cf0fde)) (q (w 0x133c3ab8067086e 0x1b4421b8433007e 0x10cc21b80670d7a 0x44c1684433899e) (w 0x13be1f4874a886f 0x1f8a35ec27f0331 0x123a3abc2bd0176 0x1fda3ecc495066e))) (q (q (w 0x1f9605482238446 0x1440c547e7855a 0x10ac24c85368fd3 0xb940f788088fdb) (w 0x21c38e41ef85d2 0xbac0fb86ec8fdf 0xe8c3ad41f785ca 0x12f40da82268eb7)) (q (w 0xba20dbc1b70a42 0x113c274481383e2 0x1f141914815899e 0x205e264875a8f8b) (w 0xe5a40cc3f1072d 0x89240dc37507da 0xe720dac2eb036a 0xdfa207c3a1081e)))))) (q (q (q (q (q (w 0x68a40ec6e90e56 0xbaa143c287052a 0x161c065481f83f2 0x1d163a285148197) (w 0x89a410c735071d 0x67e0cf820f02be 0x208e234846b0eb1 0xe3a412c44f09e1)) (q (w 0xdbc17b871d0e56 0x209e1f486e68e57 0x12842fa8605085d 0x178e1c787e30bc6) (w 0x180a302c28f103d 0xfc420c46038c32 0xf0420d47e386c2 0xeec20a481f86ca))) (q (q (w 0x7406f482987da 0xea4412482b81c6 0x20be25e8228905b 0x1454312c7a10c49) (w 0x13d4418c4db0f43 0x20d637c86209067 0xe32393c72709b5 0x20de1b784db106a)) (q (w 0x12ba41cc5df0dd1 0x7c112483b8e4e 0x1e4c1bf483d803a 0x7543b9479389b6) (w 0xfa441c88268ee7 0x83c3b948278176 0x8be1758229045e 0x134c22184b90a79)))) (q (q (q (w 0x204e37688129073 0x106a41fc4710a75 0x154c0014337866e 0xba40ee84928aa7) (w 0xbdc2f1484183e2 0x21161b084949087 0x8aa423c36f0f25 0x1406241b98372)) (q (w 0x17042df40c5800e 0x13bc2ef838c8b7f 0x14922e0c4f507d2 0x1fc429e45df837a) (w 0xd401c80689093 0x24002809e806b 0xa5c14481a28073 0x6740d082a080d3))) (q (q (w 0x20761b7881c8543 0xb4a277c4f509dd 0x1fc2425c4df0f1a 0x21362a1853f08f2) (w 0x13cc11a82a30a7d 0x8bc172484f893a 0x12c42a1422f8526 0x6ec0af45418a82)) (q (w 0x26c37a40218042 0x150e05d86268377 0x1af20dbc29b036d 0x47c3f34627811e) (w 0x15462a880028d7b 0x1ca001c54b0005 0x162c0cd40738ace 0x66e2c7819a8a97))))) (q (q (q (q (w 0xc920e8c59503a1 0x173c19245678b9a 0x162e2f383b0864b 0x10721d8c5e90761) (w 0x17f420e458f8bf2 0x10762fd841c8b2b 0x1402252c61d0949 0x18e403945018c66)) (q (w 0x162e31c858a80e7 0x742252c6390949 0x17d42ba41d18c32 0xec62fa83b08aeb) (w 0xa2a5c62f0a95 0x187c2b540038c62 0x15f630f857c8ad7 0x66a2c7c61f0b1d))) (q (q (w 0x17ac2a8419b8c2a 0x159e2f585668aa3 0x6da2c0c5b50b01 0xac43c841b78996) (w 0x23c2eb87d28b6b 0x9c413986848b9b 0x82410387ba8b9f 0x88410e8153040f)) (q (w 0x175e00f815e8413 0x8d22f3c22b0372 0x8d22f4c2ab0176 0xaf438c45eb8ff6) (w 0x13743b3821c8beb 0xb422fdc2050bf3 0x185626f85fd8f1a 0x17f426e46198562)))) (q (q (q (w 0x123a30ec2b10bfb 0xb0a30fc45108e2 0x140c3da853f03ba 0xf9c1f085668587) (w 0x18c63c786de8c5f 0xfd4319c3610825 0x81439b87188c73 0x1c4c37446f58556)) (q (w 0x1d9e3c684de8e6f 0x8d236fc2790dbe 0xb04174478d8152 0x1f9e0e0806a8f23) (w 0x83c428c023044d 0x7540d1819f833e 0x8bc17582e5036e 0xdcc1b887b8836f))) (q (q (w 0x21561c9838490a7 0xe0c10e485781a6 0x6621c1c7750e72 0x140c29f41999006) (w 0xa4c26581b69007 0x21660de815e836f 0x12f411382290046 0x8a2011c5250a46)) (q (w 0x15320cfc20f033e 0xf3c321485b814a 0x21761e884048c87 0x217e15e80a90e21) (w 0x22403f80ad0aa5 0x332430c0d301a2 0x154a431c0a500fe 0x218c43080490086)))))))) (q (q (q (q (q (q (q (w 0x190c397840490cb 0x83411a472f879e 0x18a2434c0a510cf 0x21b6271886b8426) (w 0x332437c4d51005 0xfdc19648718146 0xdfc251823490e7 0x15bc2b687390dfa)) (q (w 0x148a43ac0a9019a 0x66c2d948778a0e 0x16ce0b5842e8337 0x14ca43cc169046d) (w 0x10c2d242b7856e 0x216e056885a8b4b 0x17b43fd871f0e21 0x16bc14045f78bee))) (q (q (w 0x16be15182e68503 0x1512388c4f90a29 0x71c298487b89aa 0x152c2cb487d838a) (w 0xad411941e983d2 0x1443f045978416 0x138c090862d0aee 0x2206250842e90ff)) (q (w 0x220e0e281c30471 0x1462442c1c50465 0x9a438848878352 0xbe017842e8e23) (w 0x22262a084710da9 0x222e024808901a5 0x18b2017c02d005d 0x1384068888d8aee)))) (q (q (q (w 0x22462a68598911f 0x1252449c2a30465 0x28c001489588e2 0x148a051c5a501a2) (w 0xa4c44bc22d097a 0x223427148998996 0x225e2658896911b 0x62244dc4710a81)) (q (w 0x117c0af489d82d6 0x228600b8188913f 0x221a451c0870cfd 0x21b40c548878356) (w 0x138c435818c90db 0x229605480cc90d7 0x57c080800701e5 0x2841cc40218042))) (q (q (w 0x40627e853081e7 0x1ed2453c0a9046d 0x117c3a448a988ee 0x1baa455c4cb0536) (w 0x1ee2197c32f0662 0x222c42e85a510c6 0x159c306845a8dd7 0x22b630b846c90c7)) (q (w 0x164243fc44d10fd 0x18820f1c1e103c6 0x22be27185558aaa 0x1ebe20387af0645) (w 0x62a458c71f0a65 0xe6a2c2c2d30b0a 0xaa42c243af875e 0x15c43f0458582ca))))) (q (q (q (q (w 0x21fc36647e18b76 0x22ce38f853490ff 0x1d36169874d0a69 0x212245ac6ed1099) (w 0x21260fc81f10dda 0x164242bc08910ad 0xbc41cc48b78576 0x1bfc1ca48b98142)) (q (w 0x5ac45dc0a901a2 0x22fe15182e2917b 0x21a2460c5a90e05 0x153443288c38dfe) (w 0x622432c5cb064a 0x117c290446388c6 0x30a462c1a30f7a 0xc7a463c397007a))) (q (q (w 0x170c2f883010b8e 0x169444580a30dd6 0x119c0ef84948147 0x1c7c2dd853505a6) (w 0x113c051856d0ae2 0xd6c1ab83550842 0x1efa051c3dd0f5e 0x10ea180c3dd09ea)) (q (w 0x113c238853b0972 0x14ec25c84388ae3 0x113c2b8847100ce 0x15c63fd860680cf) (w 0x172a2c2c1e10b09 0x3421e7c3d9079e 0x16ee42d854d1186 0x3422e1c2ab0fc9)))) (q (q (q (w 0x15f442d815708c6 0x118c177885688c7 0x1b4442681a50b1a 0x134415182ad054a) (w 0x118e10a85850fca 0x1b2c03388bb0da1 0x118e26884630896 0xd0c2c2c8b30bd9)) (q (w 0xf3c1ab87b1080e 0xbbc17685bb10ca 0xab443f80a30e5e 0x60c3f082d28147) (w 0x19c36882ad0146 0x118c0b581690d96 0x1742051c87f09a2 0x28c35541838c36))) (q (q (w 0x119c29a40a380a2 0x2a437280d0879f 0xa743bc44638796 0x14423180a28b77) (w 0x7e40f881a28147 0x14445e86ca88c7 0x1b9645586ec8b8f 0x11ba375c4bd0455)) (q (w 0x10b42c982f50c2e 0x62c25081a7085e 0x17fc10988a70312 0x15cc15c82b30dfa) (w 0x2a406882230ada 0x111402886cb02d6 0x28c12084e9089e 0x171c43f84d10992)))))) (q (q (q (q (q (w 0x134426484e9089e 0x28e43f80a30482 0xe82109c14105d5 0x10fa2b9c0a105e2) (w 0xbaa21fc3a1097e 0x48405142018402 0x16dc37e82348147 0x171e39d837e8b6f)) (q (w 0x21441144617880a 0x1ebe1bb800a8e77 0x14f23d8c4770fd5 0x28c35b47bf88f2) (w 0x1f860b585c28147 0x21223f2c4cd09cd 0x227c1134487890e 0x12c425b85210e76))) (q (q (w 0x215e1d584ea90a3 0x1022432c5f30809 0xf6c203487f8be6 0x5b4119489f86ae) (w 0x5bc11b48a78552 0x22ee1fb83969167 0x230e39c862309bd 0x12642a284670859)) (q (w 0x1c142ff851509e6 0x232626d86230c42 0x136a418c49b1061 0x17c620285f10f16) (w 0x14a421c84330875 0x9cc2894433899a 0x232e1a7830a8f17 0x233626883a709d5)))) (q (q (q (w 0x116a467c73f0c55 0x234e2a588d18c12 0x6d246ac1310809 0x8ba0dac6ed051e) (w 0x2164290422f8996 0x134c238884890b3 0x23661b2832c91af 0x176e20285db0719)) (q (w 0x1a417184850e91 0x1492242c79908f2 0x1bb417248db88be 0x1ba246fc60511bb) (w 0x111c34848e18176 0x37c01980e48d23 0x1c1e383851891c7 0x2072472c0bb1039))) (q (q (w 0x120429d48e7811e 0x49c1eb84068903 0x23a631084da880f 0x1012475c6e50909) (w 0x1cd421748ed8f92 0x23be26688028e6b 0x23c613b888705a9 0x137a479c0b1071d)) (q (w 0x230c1be4835906a 0x73611e81cc91eb 0x137c47bc6fd0c41 0x87247dc23511f3) (w 0x215406648fd840a 0x23fe0a5841490ab 0x332480c0770185 0x8142f449038aee))))) (q (q (q (q (w 0x241e09b80cc920b 0x1c4e1ea82ad0e25 0x2352484c1310d45 0x1dec10e48d587aa) (w 0x15023bdc08f0fa6 0x46c2ed490b88f2 0x105a486c0bb07ae 0x20d41c7490f86d2)) (q (w 0x20fe269883e9223 0x244e23b83f50a81 0x137a48ac08f0439 0xa6429249178c56) (w 0x246e0fe86ee9233 0xdfa48ec2a30469 0x17ac2f248c39186 0xd8e1b184188bd7))) (q (q (w 0xd361cd834d0739 0xaac05485f70809 0x91c11445f7826e 0x24861208228923f) (w 0x23323c6c2050f19 0x1fec38c4923849a 0x16de2db82d0924b 0x247a493c1e505a5)) (q (w 0x9cc31b491f8992 0xea412684f08c6f 0x24ae10284a49253 0x133c496c44f09cd) (w 0x1cb613c872c925f 0x342498c2bd0f19 0xf41cd4933823e 0xc141cc403d872e)))) (q (q (q (w 0xaac09382d2926b 0x24e613986f2926f 0x24ee26384d109cd 0x24f626883a309cd) (w 0x10ca033c4cf00cd 0x24fe255843388e2 0x1db2490c4c91241 0x9240cb476d82d6)) (q (w 0x155426f494180ae 0x23ee24e88fa8aab 0x13824a1c27f0439 0x12ec01e4945889a) (w 0xcdc29249478962 0x250e1028942866f 0xb4248bc575122d 0x252e1558949823e))) (q (q (w 0x240a4a6c2930399 0x240e270862d0152 0x25c108837700f5 0xfcc209407b817e) (w 0x1d9e3b382d4929f 0x24d20eac1d50925 0x25461f889358182 0x1e5206ec0a101b9)) (q (w 0xab4167479587da 0xd241a5854092a7 0x255e22a84f092ab 0xf24acc2ad0469) (w 0x1cc429a495b86ea 0xd9c030806a8e63 0x132412084e880c3 0xd9e22a878280d7))))))) (q (q (q (q (q (q (w 0x115a4aec205073d 0xc2c1cb495f82f6 0x258e4aa849292c3 0xe6a4b2c12705a1) (w 0xfa41c5496786ea 0x25ae26384e892d3 0x187249fc93f09d1 0x113c4b5461d84e2)) (q (w 0x22a61fa88a892db 0x1ec24b7c08b0e15 0x8da3d8c32706c2 0xc1c3d749718e2a) (w 0xc1e26b83990736 0x8dc152806d0f75 0x1d4a3d7c233114e 0x7b40cb475383d6))) (q (q (w 0xdbc488497382e6 0x25d626984389223 0x10ec21e84d70611 0x11c4269844092ef) (w 0x20c048855292f3 0xee41ba879492f7 0x2c438a82348f2b 0x68a4bec6f90dfa)) (q (w 0x148c28f81bf04ba 0x81e103821c92ff 0x22ee26a83751175 0x1452456c5931159) (w 0x21e40aa498184fa 0x16342a8857d017a 0x6bc28c457d8b22 0x1c143ba827d0436)))) (q (q (q (w 0x8dc018838e90f3 0x18b431087fb0df2 0xf5c3744983817a 0x16ac3e586e8930b) (w 0x262638c80bb130f 0x10ba4c5c44f00d5 0xea43cd48219042 0x263e1eb8836931b)) (q (w 0x1d2248bc9170199 0xfcc401499188ba 0x1bf4474499389aa 0x265622a84e891d3) (w 0x1e624cbc8f9046d 0x266e238899989a6 0x233626482471199 0x15162a284bb0741))) (q (q (w 0xba24cec5dd11e5 0xd7c204499f8296 0x10f41a389769343 0x268e09480d292ef) (w 0x20224d2c44909b5 0x204e46f86051026 0x1d5a46fc3a909e1 0xf0c29149a785ee)) (q (w 0x26ae3b4821a9353 0x106a4d6c47900d1 0x113c49f49af8692 0x10ce2278432927f) (w 0x26c627a863f0a29 0x3924d9c24d0e85 0x1f1a4dac24900b2 0xd9424b49b791d2))))) (q (q (q (q (w 0xefc19b49b988ba 0x5241b48418866f 0x26f614c87789377 0x24fa4dfc4cd00d5) (w 0x13243b0493f89a6 0x25ce22889728ec3 0x23624e0c241045d 0x129c42849c386c2)) (q (w 0x8e265802290a3 0x23122e6c27f0b99 0x12cc22048c58996 0x132c475443d887a) (w 0x12ce22486ca8883 0x163a348c44d0d21 0x73c12b858d1046 0x1444257852f0362))) (q (q (w 0x1c14252858b0c92 0x1bc37485dd0f96 0x1be1b7820d016a 0x6c40e782570b19) (w 0x192428884af0a5e 0xe3c2ee87cb0e0a 0x15ac21a82f9017a 0x95c45b456b8ad2)) (q (w 0x192428884af0362 0x162e2ee87cb0e0a 0x18d428881b10b19 0x8c412b82bb0c36) (w 0x24c07a83b08b1f 0x19242528217064a 0x16542c785330c8a 0x162c1c582f305ee)))) (q (q (q (w 0x2c42a685510aa6 0x234a07ac56b017a 0x12bc0d882570576 0x1f2c38286490a22) (w 0x1bc07a86e90bba 0x1be17682ef06de 0x154c07ac5950c35 0xbe417b80b50462)) (q (w 0x1c7c1c5838d095e 0x1bc1bf42178df2 0x85c31a85d10a2a 0x22b2037c36f05de) (w 0xbdc12b82bb0362 0x14bc288851505e6 0x1c7c31e838b095e 0xdf42e8877f0df2))) (q (q (w 0xdf2037c36f00de 0xef43b742178f8a 0x11544b542318a0a 0x14be05480ce8763) (w 0x15ae37e86f912e1 0xbdc067870f11e5 0x163e058858b80a2 0x1916066870f0dd1)) (q (w 0x1d12387c0b10e55 0x79a3a2c49d0946 0x2014216476f9122 0x20160e381c50f8b) (w 0xa6e22f829b0a49 0xee4448c3bf0659 0x6fc4bf884c916f 0xcb41f787b508f2)))))) (q (q (q (q (q (w 0x22dc394851f08ba 0x26ea475c5031152 0x2a4b8c3f3074a 0x10224e2c0c1017e) (w 0xe3a467c4db119e 0x1fd41be49c785ee 0x24a4e4c7050e72 0x55a049c4350ad2)) (q (w 0x25c06f4569834e 0x7f40c949cb817e 0xf741eb86be939b 0xfa415e8378939f) (w 0x49432543798176 0x26bc20a49d18236 0x2d405e8092935f 0xfcc1d049d38162))) (q (q (w 0xf0420b43a189aa 0x1e8426f49d586ca 0xec01f83988f43 0xcc01b8398807f) (w 0x2ac1f0838c8067 0x276647d853093af 0x2522499c0ab1265 0x160c0b849498562)) (q (w 0x153430941718aa2 0x49c2de446d88da 0xc922c1c3dd0562 0x15442bf45bd92f6) (w 0x13343da49db82aa 0x277e1d1874293bb 0x278626684cf0dad 0x21c4f1c0b10c89)))) (q (q (q (w 0xb5415281e293cb 0x128421641e385a2 0x18843fd85ff046e 0x26b43cc49e78c5a) (w 0x65c00f8194935b 0x27ae08a880e93d3 0x27b60a583a50835 0x27be0e081bf0205)) (q (w 0x276a4f8c7fd0879 0x276e10d821d002e 0xbdc17c897b0b29 0x27d608f89e293e7) (w 0x27de1e983cd0b95 0x1c143ba808f0e9d 0x245613889148e9f 0x262a4fcc2ed0f71))) (q (q (w 0x2c411a498b899e 0x1ce42cf49fb840a 0x167e31686230b46 0xdc18449fd89c2) (w 0x280603e875493ff 0x20da474c8e90465 0x2ec2f148378176 0x23a60b588e88bc7)) (q (w 0x1be27a83d500dd 0x1f1a474c20511d1 0x5ac3fb4a0382d6 0x12bc1f188228fef) (w 0x47406843e38a62 0x208e0b5818a895f 0x33a502c08b019d 0x134c29e4a078aee))))) (q (q (q (q (w 0x1be405886e89413 0x1442505c4e10c42 0x4642da4a0d89ea 0x1c7c09682328b6b) (w 0x4b631686210ff6 0x1e92507c03d12c1 0x18b43fd816b1102 0x14423d2c6210bfe)) (q (w 0x12dc113488189ee 0x4b426e4a11894e 0x13d4289412d8796 0x285613985829427) (w 0x285e2d0877f0e39 0x1db250cc36f06f9 0x216c2c6476d85ee 0x165e2cb81e89437))) (q (q (w 0x40250ec35b0811 0x5a42a64101854e 0x2bc2a942a78b1a 0xc42a940a7814e) (w 0x28861b789c8943f 0x2462511c2730fad 0x1fec48249198786 0x289e2708a258c5a)) (q (w 0xde2514c1a70435 0x138c310871f0df2 0x28ae24c842c86f3 0x17a2516c1690125) (w 0x1be41eb80bb0e2a 0x18b431087fb0e2b 0x263e05d898e945f 0x1f1a518c0bd0a99)))) (q (q (q (w 0xe120bec2cf02fa 0x2442a64a3385de 0x28de018818a946b 0x28da51cc29d1351) (w 0x29c2a9838f0086 0x28de1e0832c814f 0xc40c44a3b8776 0xc60578043071e)) (q (w 0x10e0558051019d 0x29c2a985690061 0xab429840318b02 0x2be280861a814f) (w 0x62a280c2ed0649 0xdf20c4c1890ad2 0x15a64eb85018a02 0x275e1c78311019d))) (q (q (w 0x188c51ec7390e39 0xdbc4eb8380947f 0x18b42bb80ab13af 0x188437c86230e72) (w 0xa0a521c4e11483 0x2884192419b8336 0x29161ef83e509ea 0x15a2523c2ed06f9)) (q (w 0x1fc01888f30682 0x16241b78a430116 0x1be431187390c5a 0xc650584e10c42) (w 0x124445810b019d 0x15dc50580310112 0x10f2018c4e10c5a 0xbcc3dc43cf879e))))))))) (q (q (q (q (q (q (q (q (w 0x3c450443d85de 0x3c00b818c8ad3 0x54413782209117 0xade27e82b69143) (w 0x282e10281510e11 0x13f627e82570a65 0xbcc17b85670839 0x14cc2b380ae8a67)) (q (w 0xf0c33f40af85e6 0x1d52521c6c10a67 0x62a524c09102a6 0x15f40b287c7038a) (w 0xc44176832509fe 0x8141b7815106fa 0xc440c641c585e6 0x96c141837d0352))) (q (q (w 0x8141b781c50436 0x13dc280418d811e 0x8144f9861b031a 0x63617985b106de) (w 0x8920e2c49d0a21 0xbe421e425b847e 0x2e44bd428385da 0xbb41418325071e)) (q (w 0xf8421ec08306de 0x2e41c744ff87ce 0x2ec0c6838e8173 0x15344bd86f906de) (w 0x14b407a418d8106 0x3d611b823502d6 0x16243fd8a270319 0x211c31086230e72)))) (q (q (q (w 0x260c31685a31492 0x6361b784e1040a 0x116a280c4711411 0x16c628c857d8666) (w 0x2e2218c16b0861 0x9c19040b985f2 0xc861a0833f071e 0x11c0c4802d071d)) (q (w 0xc842b3857f05f2 0xf841f387b90002 0x134c23f87b48003 0xc8605a8866808f) (w 0x2ba1a0c28306f9 0x403883210566 0x2ec1c783e107d2 0xb92057c0190df2))) (q (q (w 0x1ee611f814b036a 0xdbc3fd82ed015d 0x1624310862b0b92 0xdf442384e10c5a) (w 0xdbc27086230e72 0x2022057c837031a 0x52c3dc82e903ae 0x134c33681d7847e)) (q (w 0x219e3608541109e 0x8fc0a5829105c9 0x219c33986c90d0e 0x186c15186ab0d3a) (w 0x107404080710642 0x1f41e5862f0002 0x172431685890ff6 0x263c1f480190c56))))) (q (q (q (q (w 0x2ec0188837031a 0xdbc27086210df2 0x188c39c837d05da 0x19f2000c36f09c2) (w 0x1502038c13d0296 0x271a0ebc1b503ae 0x188437c836f0176 0x6423800109c2)) (q (w 0xc84516441d8dbe 0xdf400c82ab0a86 0x1fec018818d06de 0x138431187390c5a) (w 0x2bc423841d0002 0xc62a582808003 0x732057c4791011 0x1a320c6c291028a))) (q (q (w 0x1ce440841d783ae 0x13840a5862303ae 0x75e000836f0d1a 0x1bb2057c0af05c5) (w 0xba41758281851e 0x7cc40488dc883b 0x1bb220ec41d03d6 0x7f417482eb052a)) (q (w 0x2046451866a8c5f 0x1bb2433c3e10505 0x228e17282eb03e6 0x1be41be886711e5) (w 0x138431186210e72 0x1e4c1b7866b00fe 0xf5c0eb486786de 0x75e00083cb0e4a)))) (q (q (q (w 0xdf40eb84ff0d11 0x188439c86f906fe 0xdbc34a84e10c46 0x1b02000c8670002) (w 0xf5c12488130296 0x1e14047807083af 0xb04143867e80e3 0xbac174869d011e)) (q (w 0x9240fe83d700e2 0x1b44433800103ae 0x6355836f0f26 0x1c614986e50ebd) (w 0x75e25b820f0585 0x146227fc4a70ea1 0x127410d46e584e6 0xc8450f838e8e4b))) (q (q (w 0xc9415580bb0a86 0x1fec00083e707c2 0x6431086f90c5a 0x136c311873906fa) (w 0x291a000c84706de 0x41b7838f8e72 0x1642000c4db0c46 0x1a6a2a1c26504de)) (q (w 0x14523a8c6690116 0x22444bf47858e4a 0x1ed4401847f08fa 0x198a3c9c50309a6) (w 0x211e3ea865f011e 0x219e34e808b0cd5 0x68a4c1c4670a81 0x5524c7c1ed03ea)))))) (q (q (q (q (q (w 0x4fc33c49f38af6 0x12f451c4a1f8296 0x28b639f87a8944f 0x14ea000c001106d) (w 0xd441fd4837869e 0x8ca3ccc8030f32 0x77c3b84a398386 0x4fc0a4864a8ee3)) (q (w 0x11c40fa848e9493 0x289c1144a4b88a2 0xa4c4178762944f 0xbbc4fc482f8996) (w 0x1fc044855293f3 0x289a526c38100ff 0xde40004a27853a 0xde61b084168003))) (q (q (w 0x55220bc87d059d 0x6a45144155835a 0x293e0c880e49453 0x19a22e0c36f0b81) (w 0x176a528c67d010e 0x171c46a4a53824e 0x114c2d645c786de 0x235623a843a8b5b)) (q (w 0xd8452ac3bb0659 0x295e20c841513aa 0x106c1fa83ef146d 0xfd60a1836914ae) (w 0xdbc1c083930e15 0x4e609c89a08e17 0x23ca4c2c0bb1309 0xf5c52947358e6a)))) (q (q (q (w 0x32a4d0c36f0176 0x1502529c659009e 0x106a057c1fd015e 0x1c4c3744a5986d2) (w 0x1cac369471387aa 0x29763e589d694b7 0x169c2d587390aea 0x298600086cc94bf)) (q (w 0x294e089814d14a5 0x2532531c3e91039 0xbdc2a34a658296 0x29a61d4895694cf) (w 0x1b424cac4cd1329 0x13244c68a6b904e 0x1bc4ca86d094db 0x29b426489958d82))) (q (q (w 0x1d0a536c6cf14c2 0x24243604a6f8752 0xa74355867f14d2 0x1b441b784ff0526) (w 0x133c36582f7099a 0x29a448686c094e3 0xec4538809b0cfe 0x29b65368a6106de)) (q (w 0x24721b3c36714c1 0x1c3c365491d8ff6 0x281e50385e494e3 0x29140b789f91499) (w 0x21a411c83e507be 0x63435582ad0e96 0x1ce432487ef0cfe 0x17942ee87cb0ff6))))) (q (q (q (q (w 0x1b2c05884f5138e 0x133c367866b0da2 0x29841b78367099a 0x2654367436794da) (w 0xd9e53084c906ce 0x19fa4cac3ab12ad 0x132403e8087144e 0x13242d68a70944f)) (q (w 0xd9c3358995144e 0xd9e5368a61070e 0x1e0a522c4cf0761 0x5640d14a4d899a) (w 0x29b61148225041e 0x278a538c2f111e5 0x12c42744a73826e 0x1a723b0c4c90ec2))) (q (q (w 0x131c3c0436786ce 0x412286cc94eb 0x2c42e0436786ce 0xd9e1b3869c8b83) (w 0xa7a53bc143121d 0x7744bf4a7983ba 0x140c4778a7b8f6a 0x19243f648ef899a)) (q (w 0xe2c2f087cb0c06 0xbf617e83e508d2 0x299a1c5c3cb107d 0x35c27f43e58256) (w 0xec43558293039a 0x2652533c24512ae 0x11e431d4a7d848a 0x235253fc287052a)))) (q (q (q (w 0x105a540c1a30ffa 0x1140674417855e 0x15d43bf89d69507 0x275e2cd85a10df2) (w 0x6c1c14a858de6 0x2a1e15589888707 0x2a2e3638a8987ae 0x1ce43e5843d06f9)) (q (w 0x169c2d583e707c2 0x1bd415587191312 0x1abc1f0c27306de 0xf9e00083670db2) (w 0x27c424a836113fd 0x1b4c228843d92e6 0x192411d8537084e 0x17743e587fb094a))) (q (q (w 0x6740ee86e90bca 0xfa416282050176 0xdbc1c386db09ea 0xa8c175825d0002) (w 0x296a11dc1fd05d2 0x6fc05d808f1496 0x8ec31786ed0d06 0x149c0a582eb05d2)) (q (w 0x433782c702f6 0xd7c3a341bf83fa 0x51c34186590fa6 0x1a0a11dc113027a) (w 0xb0414380bb11ce 0xf5c11d82eb05d2 0x6fc362806f0db6 0xb1c0bd852706de))))))) (q (q (q (q (q (q (w 0xd9c0fe80010cde 0x1be1f380010db2 0x436d80ab14c5 0x4744f141bf8116) (w 0x295c1fa83cb0cb2 0x1a0c08a85608477 0x2ac045836f0476 0xdbc0df80ab14a6)) (q (w 0xe1c1d6808b0002 0xc5420141bf818e 0xf5c09084b50196 0x1ce437c85ef0156) (w 0x6fc362837f0ba2 0xd9c045800106de 0x2492037c06f07ce 0x20742b085d9021a))) (q (q (w 0x2ac045836f06fe 0x6fe1278a688197 0xaf438c83e9130d 0x22c542423b8162) (w 0xf8433243158162 0xeb603781bf06ce 0xeb61d680cb06cd 0x24121f3c7751229)) (q (w 0x47c066856d0dfa 0x19c41fac08b0156 0xd9c0df83ad0d62 0x114c27843ad80de) (w 0x1c843e685e8896b 0x47c15587008a6f 0x1aac1f083668c5f 0x1ac41d68a8a87c3)))) (q (q (q (w 0x228a1d6c3e106ce 0xa1c17543e1850e 0x4f41f046d9827a 0xb040f582e887c3) (w 0x27a40b043e187c2 0x25bc08686e882c3 0x15dc3fd80b113f6 0x1c062e886f90bb2)) (q (w 0xbaa38cc113101d 0x1c041bf47218226 0x1b040df866a8e03 0x4f453f88a28e8f) (w 0x2ec395808f0cfe 0xd9c0fe86d10d96 0x115427883870756 0xff403783ad0496))) (q (q (w 0x1f3449f86d08f9b 0xeb41258747104e 0x24a4335406f80de 0x22fc4fd43ad8d82) (w 0x2c418a8a5f04c6 0x22c38047cd8116 0x1b3c1b3836f00de 0x2c4090864480df)) (q (w 0xf54380c08b0c8b 0xf8609e83e09147 0x10ca380c3d70e01 0xf9c2d348bf8956) (w 0xf5c4c385e887cf 0x17ac37445e98176 0x157e2af85d88bd7 0xbfe0b782ff0a91))))) (q (q (q (q (w 0x68a473c20512b1 0xa7c394490588be 0xf5c472429f8786 0xfa44fa48e5811e) (w 0x24542ce896e924b 0x1582095c2050256 0x6b40cd4959826e 0x261e27d89f892df)) (q (w 0x81415680bb0bd5 0x29ba4c4c3e906ce 0x278e3648673049e 0xa7e3a8829f108d) (w 0x93c4c685ad0d85 0x11c1e58a868ea3 0xa7e2638215053e 0x1e4c02383b912fd))) (q (q (w 0x1bd2023c5031006 0x11c205852304c6 0x114c273829f0cd2 0x278c28187510cda) (w 0x14da023c4c713c2 0x17a4102804705ee 0x8144c48a6100de 0xdbc4ac404786ce)) (q (w 0x11a037c0b10116 0x19fa023c36707ea 0xdf214fc6ab1236 0xbf421384a5130e) (w 0x1d5c15e816f0fda 0x177439c83d5040a 0x1f2c32485e10c06 0x20c17b836f0f86)))) (q (q (q (w 0xd9c1ea80bb103a 0x1b441f086aa85fb 0xdf4472867e86fb 0x5ec293836705fa) (w 0x246c34042fd89b2 0xe342ee87390fa6 0xbf435680bb07ae 0x149c2d6836706de)) (q (w 0x265426384d902f6 0x13640bd8527070e 0x207217ec74707fa 0x22c387437d8116) (w 0xd9c06582fc8817 0x109e0a98a0a85fb 0x1d5a17fc0bd05fd 0xbdc252c68f02d6))) (q (q (w 0x14de10282fd06de 0x98c2ec891d05c9 0x2ec50b821d06fe 0x19ac102836f0296) (w 0xa644d445e18d82 0x12c426786810bd3 0x1b0a301c4c714de 0x23c2638603102a)) (q (w 0x180c40a866c8c07 0x17aa2f0c4c70bc2 0x192605d8603857a 0x14dc10285e107aa) (w 0xf5410286488a6f 0x19261d5892c8bc3 0xbe60b482f90a91 0x14dc37ac24d0cd5)))))) (q (q (q (q (q (w 0x1aa41d4892c8a6f 0x131c35684cf0bc2 0x17840b589a68bc3 0x81429b86650d16) (w 0x1b2a29bc2fd06de 0x122c37745e1889e 0x8140b5880c8917 0x278434a82f70d17)) (q (w 0xecc240470f899a 0x1d244c88729078e 0x12121d9c503098e 0x122c1d943c78dda) (w 0x29bc26384e90e92 0x131c1e343b3849a 0x1b441d98297049a 0xbf41b7866b0e1e))) (q (q (w 0xeaa240c6ab0a6e 0x20bc27f87430822 0x198c1208293045e 0x247c10184a4890b) (w 0xdbc2f082f70d3a 0x1b4412684c709d2 0x1296149869c8917 0x13fc34e448b8916)) (q (w 0x1294245824d0a6f 0x8a242c387090a 0x8e14981b70822 0x9041c387430756) (w 0x198c120829310a2 0x35c0db869c8917 0x1a720dbc24d1366 0x6dc126866390a2)))) (q (q (q (w 0xbf4242848b094a 0x13341d941b78902 0xecc14b83c68767 0x6dc266866b049a) (w 0x1320dbc6ab098e 0x15dc327804d826a 0x1ba433b85e50282 0x4d608980b113ca)) (q (w 0x19221d9c0b106f9 0x6dc06384c7070e 0x228c0db43c787fa 0x121612088568903) (w 0x1a7c34480b10ab5 0xff40638387090a 0xf1c24083d5098e 0x27ea1e3c1b705fa))) (q (q (w 0x120604580b114be 0x5442b6859301e9 0x275c02887ff019e 0x120415a82bb14be) (w 0x22c1b780b1040a 0x1ba207ac68f0766 0x2ac1f4848b940e 0xeac12087428ab7)) (q (w 0x175446a46498d36 0x12e428389ef0346 0x26a41e181451232 0x90427287d50532) (w 0x131c40a807d098e 0x13aa272c4c7125a 0x1a74011c2410046 0x1442ad45d5898e))))) (q (q (q (q (w 0x104427544e589ca 0x1a7412089c1105e 0x1a7a2adc4c700fa 0x13942ad80230b1e) (w 0x131c1b783870c92 0x1a322adc0f5018e 0x131c2ad86890046 0x6dc17e83c701ea)) (q (w 0x9041498850878f 0x8ee11d81b68ab7 0x180a2c7c55b0d39 0xbf42c743e987d2) (w 0x191211dc23b078e 0x1c040db43c787ae 0x1a9414989208b1f 0x1f9a301c4bd0a06))) (q (q (w 0xb64376804106aa 0x4843cc80d10806 0x15dc2f6804d0c9e 0xe341de85e50df2) (w 0x1a941eb87d5026a 0xff41b783870482 0x131c29185210162 0xe1c42b807d0c06)) (q (w 0x163c1fe80c7098e 0x1f52026c1b70476 0x6dc02682990526 0x1a22026c1b7078e) (w 0xe1c2c7804d090a 0x6dc06382fd098e 0x156c352404d87fa 0xbf402684cd0e02)))) (q (q (q (w 0x1b42026c23b036e 0xa8c1d983cb1006 0x4d60db823b0902 0x131c36480230d49) (w 0xb6626385e88047 0x11021c6c5d50d35 0xbf4011838d0482 0x8e09a804d0476)) (q (w 0x2c41028a5f046d 0x1a1c043858a826b 0x278436482d90162 0xdbc01184b1099a) (w 0x8e026823b036e 0x3341c6ca3d0add 0xb6433a8087022a 0x1a5434685030156))) (q (q (w 0x8ec026802305b3 0x8e35581b705fa 0x1bb2026c08b0269 0x9341d5413588be) (w 0x131c1c384e909ce 0x1aac1fe8023088a 0x1a24272869e836f 0x1ac33580f50d36)) (q (w 0x6dc274824d0496 0x3d60118445098e 0x1a2211dc44b0a4d 0x3d411d844b0816) (w 0x13a4125806b09b2 0x3d60118445098e 0x1344eb81810ffd 0xb64026c08b0162)))))))) (q (q (q (q (q (q (q (w 0x92c126866b01ea 0x6dc22284c709d2 0x1114035869d0046 0x13434e40f58046) (w 0x3d607a86aa809b 0xeaa0c0c4cf0d95 0x13c41fe81b7870e 0x299c3f9869c8477)) (q (w 0x1334368829f05ee 0x1bd4225868f0476 0x3d401184450302 0x8ee0118445075a) (w 0x1d840e6841114f9 0x904026429f8526 0x108c495899c809b 0x27ec11b852d084a))) (q (q (w 0x22c102837d14be 0x13434a86890162 0x13341b782410496 0x112c0c0404d8302) (w 0xb94089854685b3 0x8dc13182a3084a 0x297c4eb821d13f6 0x60404580b1040a)) (q (w 0x8c07a823b009a 0x13c414f869c8303 0x8c22283870d1e 0x13416c8181018e) (w 0x1aac07a80230476 0x13605d83e88047 0x1a4c37440f5840a 0x60632c80bb06be)))) (q (q (q (w 0x123a11dc02314c1 0x235c238899b026a 0xa7e01186cc826b 0x10ea16cc47f1331) (w 0x1cbc1a042fd88fe 0x185c2f7806d0e72 0xf542ed84050d46 0x1b0408982a306de)) (q (w 0x8f453281cd05c6 0x3d40fe869d0cd6 0x111409a86d080db 0x113434786cb00da) (w 0x19ac4a0830880db 0x11d424a89f1068e 0xa5c3fe81fd00d2 0x1b436583870512))) (q (q (w 0x8ec222844d0d1e 0x273c470406d853e 0xdbc486423b870e 0xbdc1b7868a8513) (w 0xd0622380008613 0xb62036c06d053e 0xb6603482970dda 0x32e35080cb00d9)) (q (w 0x44c1b780ab0bb5 0x55437940ab839a 0x290426f41558ffe 0x21c521882e86fb) (w 0xdf21d6c23d00fa 0xc5434e437d8116 0x8e01180ca862b 0x1b4011837d0d39))))) (q (q (q (q (w 0xa4c1ea80aa8047 0x1c2c18785468157 0x73408980ab075a 0x422682930d1e) (w 0x1b60368023053e 0x8c11e80710da1 0xa7c000844d0d1e 0x1ff417e402380da)) (q (w 0x1aaa036c4d30346 0x1c649280238046 0x12b425480ed076d 0x32e54480228157) (w 0x1a72076c5a30f81 0x133447540cb8196 0x3d436841cd898e 0x32c36081cd053f))) (q (q (w 0xf5c37040cb8d3a 0x25a20e6c5d10df2 0x32c36642fd85ee 0xdf62a885428197) (w 0xeb61d4813f0835 0x86a1d9c2051229 0x2f417c43b782a2 0xbe62638990817b)) (q (w 0x208a1e3c4d113bd 0x135c21f43e98892 0x102e11e841c8807 0x2ba1f0c24907c1) (w 0x2a431740af847a 0x108e0b68804883b 0x25b221fc27f0e9d 0xeac3f2447f899e)))) (q (q (q (w 0x120612384c7089e 0x122a242c24708fd 0x140c02880b10716 0x1a3c36884850cd6) (w 0x26c27f44858196 0x1bf403c44e5853a 0x241c1e5856d1006 0x1e6058802314e6)) (q (w 0x112c27fc2ab0bc5 0xdbc365816b05ee 0x1216242868f0046 0x148636185c70d01) (w 0xc8447982830701 0xf7c39c86fd0df2 0x10c245856f0ada 0xdbc02882ad0162))) (q (q (w 0x242433f43218046 0x19b21efc36f0d82 0xeac334876d125e 0x1db4360448b870e) (w 0x8c272896b0bc2 0xbdc1ef4527848e 0x91c23f85270a42 0xc8401184c70916)) (q (w 0x5ac17b84fe8a43 0x13c422285e109ff 0xdbc33582470752 0x1a3c19085210046) (w 0x1a6a190c0cb090a 0x10941b34485883a 0x1a9434f84cd00f2 0x8c09b854700de)))))) (q (q (q (q (q (w 0x2412037c023090a 0x1e629185250a0e 0x1eaa1b3c4e50761 0xff41d5806f08a6) (w 0x1be06384c7070e 0x4ac1318a430e51 0x8c368869d062a 0x19aa037c4c700de)) (q (w 0x29d4368412b849e 0x1be190806f0256 0x1bc023c445008d 0x34a037c3210046) (w 0x4aa099c133009e 0x4ae190806f00e2 0x1d1a18ac47f0d95 0x1c418a82f70a9e))) (q (q (w 0x1be190806f0256 0x1b2a038c24f11bd 0xf7a095c245148a 0x265409582f706ce) (w 0x293412283870da2 0x19fa095c023008e 0x1e7433586cb07ca 0x1e0c03885ad0962)) (q (w 0x11c03782450256 0x1be26380230642 0x10ba095c7230db5 0x1bc36643158ae2) (w 0xc863cf856c80df 0xd9e043808913a5 0x2c439a84a10a91 0xd9c38986d087bf)))) (q (q (q (w 0x122a1b3c023042a 0xd9c3308673098e 0x1bc06586c10046 0x8c3b686ca86cf) (w 0x1b44347824708fe 0x4ac1b380cb0d82 0xdee003837a86cf 0x80c11684c502be)) (q (w 0x1e6415183d70bd6 0x140c1c3829d0462 0x2ec45584cd0996 0xe1c1d5892f083e) (w 0x1bc03e88110996 0x1b2a1f2c3670196 0x10961b7873d05ee 0xa2e265828b033d))) (q (q (w 0x13140af83b506f5 0x2ec2f582030456 0xb0c29e83cb0546 0x11fc20f88c508f2) (w 0xb1c28183871156 0x1f426584cd0046 0x1bc1f282470516 0xa2e36683670196)) (q (w 0x8a43fb84810d85 0x17ac2f282030ff6 0xa8c4ee83cb0dd2 0x16ec196879908ee) (w 0x2944058829d0462 0x131c03e83870cd2 0x13fc3614203899a 0x91c274847f088a))))) (q (q (q (q (w 0x131c346836f0406 0x1b140378023099a 0x80e1b380cb0516 0x82145ca270cd5) (w 0x149444b8507037a 0xf0c3ce829d0462 0x384062815e8043 0x12dc2f3822b0372)) (q (w 0x131c12383a90e86 0x1f401083871022 0x86065820300de 0x3160b5844b1085) (w 0x1f92010c0210d99 0x219c03740cb898e 0x1b440238a7481c3 0x84070824f0046))) (q (q (w 0x2652070c69d01ea 0x840708245070e 0x19fc09884248373 0x25ac27286c107aa) (w 0x2934368824508fe 0x6e4011802101c2 0x1a020dcc02108aa 0xa2a101c66d010e)) (q (w 0x9140dc806f00e2 0x8c023802101c2 0x1ef453640218042 0x8601086cc808f) (w 0x1be0108a3f09bd 0x2382038c44d0d1d 0x20fc070c3cb106a 0x8400086910a06)))) (q (q (q (w 0x8c639186d08373 0x77c4a941b98372 0x263c3ee806c8517 0x1a7451284de80db) (w 0xdf214ec0210046 0x132c02343678122 0x1b0451784de808f 0x68a011c0210046)) (q (w 0xdee26587bd10ee 0x27c21dac4470d95 0x11140d0847514e2 0x137c520866a87cb) (w 0x21c29944258042 0xa6c1f2837a88ff 0x188437c836f08fe 0x8400081b909be))) (q (q (w 0x19ac14e8023084a 0xf960108001076a 0x6840f684750879 0x1bc03e8047033a) (w 0xe1c1f28243076a 0x6e40108001088a 0x148a010c023053a 0x1ca2011c4b90956)) (q (w 0x2234069404785b2 0x6e612585ac80df 0x99e13382750b21 0x9d6135827b0b21) (w 0xfea13dc98f1371 0x1f1a14ec3270652 0x24ba194c2bb02ca 0xdaa1f2c4c70752))))))) (q (q (q (q (q (q (w 0xfea212c49512aa 0x8f417143fb92c6 0x279c270443d83fa 0x8f40ac822688ff) (w 0x121637e87148903 0x122e14b86ed1359 0x202a062c0bb0189 0x167448344e5833a)) (q (w 0x8dc24f831489ff 0xf7c25183158a92 0x14861f7883e87bf 0x104a034c06900f1) (w 0x2c41ef407986ca 0x24ca1efc16b05ee 0xdea293c97d0ada 0x112c1ef429b8536))) (q (q (w 0xaf405d873687bf 0x46c43243d587aa 0x101415187c88a5b 0x5ac23f453385c6) (w 0x2d605a8a3088ff 0xb3a2a4c4470dad 0x177c1bd42af855e 0x22c4310454f8f7a)) (q (w 0x6860d0829a8ab7 0xa6e45f844f0fc9 0x13722b8c3a30fc9 0x12b41cb458b8c4a) (w 0x167604580cc8b1f 0x1d32153c165054d 0xa1423145bb88ce 0x15d43bf8a5c8b8f)))) (q (q (q (w 0x54c177877c8bab 0x97c07e80ee8bb7 0x24ec35b45df80ee 0xee4263851f0912) (w 0x2418545e38a0a 0x97c2ef80ef0732 0x97e01e830a8013 0x2429184a7141d)) (q (w 0x1a7410289968013 0x1224241897702c6 0x3bc01185250342 0xf405080770bbe) (w 0x1e5400484d712ce 0x104c20a813f06ea 0x1adc1dc85050656 0x231c4b340238042))) (q (q (w 0x1e5407e8523094e 0x1414075841506ea 0x8435b40778772 0x10540a7807701d7) (w 0xee420983690046 0x259c01e890081df 0xdd43ca800909ae 0x10540a285050656)) (q (w 0x3bc35b80fd8772 0x53a011c0230042 0x104c20a836901fa 0x1aea03bc0770772) (w 0xee420980770bc6 0x239a03bc0230042 0x1a0c36d820507ce 0x148c412875d0d5e))))) (q (q (q (q (w 0x259c05085df01aa 0x1e5400484d7107e 0x23fc09f86b706ea 0xcac010802300ee) (w 0x261dc84150a0a 0x236a011c12900dd 0xb742924077852e 0x3be1a7849281ab)) (q (w 0x110a037c64d00dd 0x3f626b8397097e 0xcb2094c4d50f69 0xefc1d2814b0fc6) (w 0xd1c196414f8772 0xa5e1f888b68343 0x27b21f3c4c71245 0x10541f689af11b2))) (q (q (w 0x26bc1f688d88907 0x53c2414489882a 0x1c220a7c3a50296 0x23f40b480b304d6) (w 0x54c0a887c7046a 0x18b42cf87fb0b46 0x81404782bd09b6 0xd8e1f8836284d7)) (q (w 0x23f2241c36513d9 0xfb400444bf8eea 0x163e253858e8013 0x25d22cfc0050185) (w 0x25722efc47d0606 0x3c06645e384fe 0x9f41db40cd81a2 0x137c47b8882876f)))) (q (q (q (w 0xa43dd45e59096 0x8e406680d10416 0x21a42bb85e5046a 0x179626f862d0ff6) (w 0x130e25b84c3072d 0x27322f3c2731355 0xe9420c45e9847a 0x13d439385308bd7)) (q (w 0x185e1f981288c07 0x28d20f3c59903cd 0xdcc1bf45998106 0x255a317c0830c4b) (w 0x4344674645849a 0xf6c200410d8802 0x17ae1f985ea8c93 0x188c39c8705100d))) (q (q (w 0x9cc2db464f89be 0x14450245b7840a 0x19d6090859c8cc3 0x25d201ec3ed0079) (w 0x12e4284850b00da 0x1b641f847108a2 0x19de3ba87050f09 0xc52344c27f0ef5)) (q (w 0x34218ac16b05ee 0xc86022816f0642 0xd3e1a783510731 0x20621a8c0511139) (w 0x1d9a345c4d70606 0x179a346c1b10356 0x67c23145e7840a 0x1a561f689668d27)))))) (q (q (q (q (q (w 0x1b32276c3a709d9 0x48c493469b898e 0x1a86197887e8d3f 0xb121cec0bf0739) (w 0x92c1d842c584ba 0x5060a082008763 0x8064ea8a550829 0x1eb2351c2bd10e9)) (q (w 0x92c25a46a5823e 0x1ba610582a6896b 0x1b6609e87910db1 0x1bd615a82bb0061) (w 0x10a23ac4750c75 0x10a1c9c7ef0726 0x11c422b4043871a 0x256c185438d892e))) (q (q (w 0x13d43d047019176 0xdcc15382368e13 0x1c3437b470b8946 0x1bd615686f48def) (w 0xd2e1a583470ded 0x2a426f88fb0ab5 0xbc459455b857a 0x10ae178842a805f)) (q (w 0x4a22adc3dd0ab5 0xe0237bc47707f2 0x5e0ab82ef002e 0x55e1ec83570801) (w 0x14ea387c4d51169 0x6a42f247138952 0x140c53d853e8353 0x193632680ce8e2b)))) (q (q (q (w 0x194a393c3750fa1 0x23c3a247298246 0x183c2be455d8aba 0x188c3828a228e6b) (w 0xd8e0a683628e6f 0x144a39ec0851345 0x144e13b82cf0356 0x13b23a1c4c7125d)) (q (w 0x90440b44ed89a2 0x120614784808e8b 0x17aa3a3c3c314ed 0xdd401e45eb8296) (w 0xe761bb839c807b 0x15721a5c3f90695 0x112c1a8455d84fe 0xc56225831486a3))) (q (q (w 0xc822edc0910bb5 0x14242904321815a 0x47c13b85e48a43 0x1fc40e9843a8bcb) (w 0x1c20e9c4d30972 0xd841a9406d80da 0x1d26223868086a7 0x4070806d0769)) (q (w 0x28344c0845a80db 0x38627a897b0c1e 0x1e8421a81b111a1 0x13d40468081141a) (w 0x1d3626f86230e0a 0x19fc0c684ef0d55 0x1c4070869d0e9a 0x13d43118a210e0a))))) (q (q (q (q (w 0x1b4426f86210e3e 0x401086cf00da 0x2e426f8623147a 0xdbc26f86210df2) (w 0x284c0d787c080db 0x1c1431685a304fa 0x7f403840b98c46 0x63627b851481c3)) (q (w 0x21c2277c3610659 0x12c022855300fe 0x1b4353404590c2 0x22140c3404b8d5e) (w 0x61e13f839e80ff 0x96612c82570469 0x33a1cfc09d04b5 0x2962024c0490112))) (q (q (w 0x1862044c3c30286 0xfcc13186d7023e 0xe8c36987470ef2 0x1ae404483a50cda) (w 0x26f435640898042 0xfc43a340898112 0x8435c8089065a 0x2241f687468113)) (q (w 0x1ae2044c0210d72 0x178427341438042 0x50c26383a309a2 0x154e1f8863289cf) (w 0x251c4b04633865a 0x1abe25d84b1064e 0x17f4222827b0d21 0xa3435681230562)))) (q (q (q (w 0x1b5c3bc82630532 0x50c044865707e6 0xf0c03c84e70da6 0x50c1e180090c66) (w 0x2a41da888e80f3 0xe94336804f023a 0x139c36980790286 0x185203cc0890cae)) (q (w 0x13aa044c2730246 0xcd420c4143848e 0x1ccc4e3427b882a 0x97c2c7428d86de) (w 0xaac028852684bf 0x1fec2ff86fa89cf 0x2694275c62d0c42 0x5f2293c44902d6))) (q (q (w 0x101a0bec7fb0b7e 0x1e3c34f44078bda 0x185625486ea8bdb 0xdfc1b8837313f1) (w 0x28b43154691870a 0x1bee11f88128dd7 0x11922f6c2ab0bd9 0x97a0e0c1c10676)) (q (w 0xf74476425f895a 0x13d4399c2ad024e 0x1cd62c987348e9b 0x2202022c0450649) (w 0xc96307832508b6 0x217450e889f0089 0x4c44e940458242 0x15cc21741319222)))))))))) (q (q (q (q (q (w 0x128c1b6849f046e 0x15ce154854a88b7 0x1d3e009801b10d5 0x11243d288b90471) (w 0x18b43fd82ad02d6 0x252c05485e48ea3 0x1a440568a828bcb 0x13c08e888e8eaf)) (q (w 0xb942e382e88ebb 0xa4c265869285cb 0x162403f45c783fa 0x23f203fc1650ff6) (w 0x1bec34e4693811e 0x1d8604789428df7 0x8723b3c8090d39 0x23c1028271059a))) (q (q (w 0x18b42df85e4843b 0x1da437942cd89be 0x168c0be87c08bcb 0x1ba610686e882fb) (w 0x1da614985c705d5 0x24c23b6c08b0331 0x5ac323477b9182 0x15bc25187408c8f)) (q (w 0x1676045859d0ac2 0x11ac0b6842303a1 0x1e820e5c2bb0396 0x1b9a0e8c26d09f2) (w 0x25ba15dc9310b52 0x8dc11a82590392 0x13541fb896684b3 0x162e2c58a128b53)))) (q (q (q (w 0x1afa373c33908c9 0x1b435c474180da 0x1df6462869c8d73 0x220aec15d073d) (w 0x1704368439f8746 0x9dc2c945c18d6e 0xa4c18086ce8f07 0x28c34e429384c6)) (q (w 0x11c425c8a088603 0x285434e47918866 0x132412285ac8f27 0x132449745ad8d3a) (w 0x10e04580428f33 0x65225ac3a30969 0x14520cac17303d6 0x139431d479f8932))) (q (q (w 0x101e242840689cb 0x29a242c24b127d 0x58c38f843b08ce 0x13d43eb87a30c6a) (w 0x18d61d388248877 0x24ba31dc29b0da1 0x10ee368843b0956 0xd9a3d1c5bf12c9)) (q (w 0x239c10d821f016e 0x86e10287fb0b46 0x1f3c05081630805 0x10cc368421f91ce) (w 0x19ac126882486cf 0xe9c1d186688807 0xa7c34e44038806 0x133c227806b127e))))) (q (q (q (q (w 0x1ad4334806b849a 0x934416429f8806 0x8e214fc29f0cd6 0x50a201c2350dd2) (w 0x5f44d841438992 0x1ad648a867e8993 0x10ea264c2730991 0x814139844f0536)) (q (w 0xf9436783a9099e 0x1a721f2c66b0d82 0xea41f2843b8f32 0x8021f2c66b0d82) (w 0x1aaa100c679143e 0x23b214fc29f07ca 0xf961ee82bd0236 0x18d635b824d0c69))) (q (q (w 0x18d2374c93f0461 0xa040f7406b80d6 0x1ac35541ef83ee 0xd543f5406b8cd6) (w 0x11c4033829d080e 0x1ac14f850f07fa 0x199c118844f0cce 0x8c615684c883ef)) (q (w 0x16dc34e82470dd1 0xa7c15581270176 0x7de35b81f700d6 0x1e4a140c3cb0f51) (w 0x7dc035829f09da 0x19aa035c66b089e 0x1ac368829b074e 0x3ac367406b83ee)))) (q (q (q (w 0x1d0c1d380ea83ef 0x1ae03586cf0cd6 0x19a14fc0210d9d 0x19ea033c2f910e6) (w 0x1a3a17cc6a704f2 0x21c1c940a38146 0x101e1d186c08727 0xf2c27344c98876)) (q (w 0x10cc23884b90a76 0x1ac2e0806b099e 0x16b434780210d9e 0x8626486ab0d6e) (w 0x132635483a30d4d 0x1ed2111c11f0445 0x8223ec47d07f2 0x6da010c69d1316))) (q (w 0xff421d806b018e 0x28c34e41b78042 0x16b40db806b0042 0x28e2c284048043) (w 0x1b04010864100d5 0xdbc0eb0746 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8121024599),(1,216055242866692),(4,1139534415481471191),(11,12545101066297154043941),(16,16711999540),(17,36573843096727998553006088),(23,108210298305266003730644999),(24,19345063877848428137775132),(25,999917878961578119),(26,6494006103054195196039),(28,85772108734599),(30,9076811514592278274183),(31,999917878961823879),(33,47832312913945),(34,193532837765145),(35,9408979022453518598337),(36,1261030437330010117),(37,1117016417008877632),(38,8523538482),(48,7563957791726800871560),(51,631425893781153563926458761313),(52,1139544860908855470),(53,16711999512),(54,15100485719),(55,50780197631100385352687636),(56,11275280489),(57,126033542186047456325828627),(59,139102986444973),(60,1139537164662710374),(61,968373436022988947),(63,15975348769684663377956),(68,4612230989720588820497),(73,15717068780756244143063044),(81,4685968444013859553312),(83,1720444884832075841),(85,9039904516195933970589),(87,9408839382824771821737),(90,218258896773124),(92,1697926886896082989),(94,391858250913751047),(98,463918595878404137),(101,1148557009912398040),(102,1261025489527685125),(106,9335115471768325136545),(110,7969714099905478328343),(112,106114751340649),(117,2072790),(118,238048294379556),(119,1062963875161890992),(121,999917878962077719),(122,8523538485),(126,71939609662750368669941926),(128,1720444884026400827),(134,12987052820627551027263),(148,1148557009174118615),(149,139654620708951),(150,8227819880554569383974),(152,2454411748706192898622017018961924),(153,1261043631469527057),(154,1148557008771539137),(156,193520556580881),(160,869298094524833937),(161,1121531561642467481),(167,1139534415212847257),(170,11364509429636018675716),(171,193522570109007),(174,7121289988699245977733),(176,574459795457739315134428659877),(184,30829305680793252013326340),(186,70126220762169645747732615),(188,126456656355462),(190,15975173135897138208809),(192,74958714018885525090000928),(193,1535794549719973938),(195,11363757328498918924313),(196,732948758678933967724783665156),(198,208915598630972),(202,70126220802706440843501732),(204,68723503702036),(205,37479061866046405432672284),(207,9002857887516893552808),(208,119860794851527),(212,299601136839301775907113607190),(218,77076142303933757819977876),(219,1139547610426318975),(220,1121530463137570985),(221,9002880402216092672153),(223,136904298537113),(224,16913375373),(226,208915598770227),(229,1052357243690982083009507115055),(230,1535784104292442194),(232,68727597391925),(233,77078282337941882249027756),(234,1071986467646464175),(235,9408979010356273127603),(241,14906410399176231034912),(243,14610042008051426590736),(244,2361444477154332344336),(247,9408708773487171600529),(251,1753212),(256,557140121031331022552951160860),(257,1035913686403563541),(259,762589200042650530362150666244),(260,762589200042650530363560067078),(265,7121289990348714778769),(267,468419446592536584),(269,130870905739041446312574994),(270,2398355981899418304541),(271,6288121451133903653367543031668789),(273,2398355973651537510408),(274,846777897163456660),(279,9334921797192333394068),(280,572025876515299369),(285,188033534795863),(300,767560303418801812444239069206),(301,7121289988698641997972),(303,74357977846845786507894990),(307,1819489987679600669),(309,4686017987455299690525),(314,1819487788119474205),(317,1013431976446238880),(320,193529012559937),(321,405371799984447506),(323,106115557081245),(324,6510272541),(325,1441249196060975164),(326,463918594938552340),(329,7121294492295785881632),(331,1139534415749947607),(333,140204444541144),(334,123160269340877),(335,1015895),(336,1135011022027219100),(339,2140020493476518051844),(343,11806488200064943915055),(347,210015244501051),(349,572025878461456409),(353,9408979023552426016954),(354,139650796069038),(358,563016478237376537),(364,1148557008704118973),(370,869299194036658336),(380,7896071240446439505981),(382,1540300898461999186),(383,463918595878305799),(384,436896446344929305),(387,8523395679932774531204),(388,56630687735849),(394,463918593730748438),(400,463898251557543943),(402,15054254600730106757164),(404,1396185707030372393),(407,1711554783766782029),(411,9335065929974206136480),(416,8121016407),(421,1148536666665394383),(422,9076770979996205965462),(423,1076479072627450006),(424,1333122117302255641),(425,8781663611061588770958),(433,8302007728900203356305),(435,136904701657214),(444,1013431976714690720),(445,1139531664151920812),(446,19647295310230786880356356),(449,15384854802590949605381),(453,140204511649887),(454,77078171661983237098832040),(455,27985068109),(457,47831507509273),(458,170432825442329),(460,999917878962077846),(462,9076770979995400216723),(463,1139547610023682263),(464,9408852905719624155286),(470,9187491979583754051737),(471,614092616688596178394959511702),(472,1139547611432755369),(473,169329153187869),(474,15436030057),(475,11363757328498919055401),(483,1139547610023649464),(487,945856316234855744563084771390),(490,8523620439),(495,56630687637529),(496,1148524019194241177),(497,7748194943148349920961368431214636),(498,69827176439837),(499,1139547609352380569),(500,10921017483819036778504),(506,47833118318617),(509,5172603779724764302148122281754800),(513,11437260573068826427396),(515,136903762042976),(517,1148524019999645856),(519,74357239909522245437104278),(523,115464222261428487545389103),(526,4362510361),(529,13209264929842041069615),(530,631421359682109179315149471888),(531,767561209891769560786784108550),(533,13208765033582005379170),(536,13208364209916567142441),(537,140204444541154),(538,213856219611140),(539,1441240395807178812),(542,869299194305093801),(543,229256563433501),(544,9408979023550479794357),(557,7261870235288784176543076104953894),(561,12953534641),(566,33551454981403057256972292),(570,9298203975268569571500),(574,9408979023553030185167),(575,4464607518978239438870),(576,9002880402216092803241),(577,8302025743298578620569),(578,1148554809680863401),(579,1148553160547639473),(580,8302025743849005654176),(581,1148557009710751933),(594,139101174472756),(599,1261021641035620360),(601,126451958226985),(602,9187519003930767401129),(607,229252201357332),(609,999917878962077875),(612,9187455935386055524416),(626,9298230997417163481264),(629,13909313462567795212310),(630,1121523864993964185),(631,123709689569484),(632,136904768684216),(638,1720444882952626235),(639,11400524722452163641364),(640,140204511649982),(646,74357940935341591244529842),(649,114859759342613973703311405),(656,140203236532443),(658,139104060407996),(659,544992184458616854),(662,66526963810333),(663,153933305774088),(665,3914970574576625223016298763239456),(667,1112492474402766900),(672,140203706269886),(673,1819489987679658030),(674,631423777755100336306609701014),(675,391851652635893780),(676,1144040757646008425),(677,213858904293420),(678,218254266122244),(679,1139531664151920805),(680,222652312633348),(681,1013430876934693071),(682,69827377963105),(683,229256563998828),(684,869298094524981415),(685,69827109330969),(686,8389042205),(687,1535756613347213337),(688,369312763308326932),(691,222657145061452),(692,10920940888539839766533),(693,1860038328989302806),(696,9408961008055076266199),(697,1751935993403359276),(698,3514649),(699,3547417),(700,3514653),(702,200118431686700),(704,3350821),(705,69825498456124),(707,18858262548),(708,3547433),(709,4686036011203349512252),(710,217707194990636),(711,1103503968993730758),(712,222105241501740),(713,224854020571180),(714,27381252195),(715,767561210113112478022038241296),(716,218256615055366),(718,238710573607624726),(719,83573018345605),(721,3547445),(722,1261030437799796743),(724,1148538315999994006),(727,869298093987987519),(728,14021164875007729827884),(729,13208337187768711561257),(730,4686017987456105054237),(733,72238003618342918676676640),(734,3320765255823652986886),(735,3547457),(737,292754868647698440),(739,1139516820946329777),(740,3514697),(741,217709342736460),(742,68724980097053),(743,1134992872366907445),(745,229256563556412),(746,1932092070575652884),(747,94569275629705),(749,369324309858295813),(751,9408884439714182652111),(752,16712015974),(753,1387177408263856153),(754,66524480446489),(755,563016478237302820),(756,7121258456904314945672),(757,9408852905719489896601),(758,544992733878886417),(760,544992736026804256),(761,2891897),(762,170432825843765),(763,572010485298765849),(764,4464580473187864035348),(765,544992733543440404),(766,4464580475937247166496),(767,3383655),(769,4686036011203483729982),(770,869295895300382880),(778,1130504673687797908),(779,1148557009174143191),(780,572023677492101152),(781,1860053722890649650),(782,38387859353240412939878429),(783,1148547662855143593),(786,22817177619),(787,68727664451613),(791,22817447955),(792,544992733879042077),(793,8302025744948584440012),(795,4611978786491584528416),(796,1148541614803321039),(797,136904701575294),(800,69825498357785),(801,1720444883154198590),(802,1121515067424448665),(803,4686036001307006246953),(804,193520556703823),(806,10330933365181262250004),(807,68727597793300),(816,1261037035473543190),(817,9335164993771436048436),(826,1261061225534660630),(827,1878069768117198884),(836,562995036955230237),(837,8523409190731657134287),(838,544995482657988640),(840,186922211377158),(841,169328817643549),(842,9076811514592278274198),(843,68723839246361),(844,16712114228),(845,16980549752),(847,1441187619047546897),(848,114860497212376374477168672),(849,69821136052244),(850,1441221704109391897),(855,9261301474976778084557),(858,1387194451499589682),(860,1035951623715627110),(862,571992889354297352),(876,9408708773486836031641),(879,68727597441053),(880,1540287703718486098),(881,12618036870511105556559),(882,1711436585125814325),(883,138554371711148),(885,207264452165697),(886,140200686117036),(887,9334921797191997825177),(888,436896997308571656),(889,169328817643545),(890,4685756755037345120284),(891,140204712845519),(892,3383639),(893,1148524018590228532),(894,3383607),(895,2547993),(896,631423777459952433327488295118),(897,210015244755041),(898,3416445),(899,4612172460518827065376),(900,69827377963068),(901,93694813440882967220240388),(902,140203706269907),(903,1148539965200146604),(904,208915598417979),(905,1148553161353314526),(906,9408979023553902657756),(907,170428463489046),(908,88519209295897),(909,1148557009912430812),(910,22817726484),(911,3383679),(912,869298094524989473),(913,1040471),(914,1387176309222187044),(915,76473634987712128990503090),(916,1008885487811174433),(917,56630687481876),(918,572025876515127325),(919,572010485097414688),(920,38387453493361538668937248),(921,69827176439873),(922,490930296427233324),(923,1697926886896181301),(924,3416405),(925,9002857885867424759941),(926,10330415388002196004872),(927,3514721),(928,1144038014772559993),(929,139104932913368),(930,1121520016703365301),(931,1139534415682314385),(932,1035913684323213340),(933,1720444884831944769),(934,69827377766465),(935,4464580478135330742277),(936,7647018131244049389835519529590825),(937,106115355779241),(938,169328347742228),(939,1531377810168553492),(940,3320765255823988736044),(941,1121530462735098040),(942,544992731194376209),(943,869299194305118377),(944,169333179719709),(945,1139548159443738805),(946,9076901584935490994326),(947,106115557081140),(948,1139516820946329760),(949,66524010545172),(950,68723503702041),(951,121332028120386467543837097988),(952,1441256895997812768),(953,105015844151461),(954,3416373),(955,139102986543292),(956,139101979771037),(957,572025878662783001),(958,1139548157161881652),(959,3514709),(960,1148554810553598136),(961,15089999637986056552494),(962,14020912673427993042980),(963,8560158546095726952584),(964,725165861937872960),(965,14020088513050138124341),(966,170428463489049),(967,21542936680),(968,140204444541118),(970,1139534415481462938),(971,9335065933273479381197),(973,1148554810553467064),(974,1139548159779184797),(975,208915598696508),(976,68727665008700),(977,1950111969327956028),(979,65288783381671362859958405),(983,6287802012427000061084647896956932),(984,1148556459015676111),(985,170427859386390),(986,1148557009711120606),(987,170428664815654),(988,77077322904563873509220500),(990,139100905971886),(991,1148555360443285679),(992,169328817643556),(994,108210298332288151586324518),(995,170428463489062),(997,3514711),(998,7121271971546185244697),(999,1396185707835727910),(1001,186922480082973),(1004,130857454641328),(1005,188022797295686),(1007,130857454665901),(1008,3800322035702082773000),(1009,1013428677844263072),(1010,1148554810553598168),(1012,10920940892388331929625),(1016,140204578291884),(1018,1711436586065436741),(1020,193522570108960),(1021,3547447),(1023,169328347742233),(1024,208923115102330),(1031,69822545395737),(1032,10470227989),(1033,1148524020201070752),(1037,9076811514592278274246),(1039,1013428677172789405),(1040,257522661627167870579594543126),(1043,8523849815),(1044,8302021240249377882269),(1045,7969822190145161576581),(1047,9335043399330276221076),(1048,563016480854794300),(1049,572025880273813564),(1051,9408965512753544028359),(1052,9408911461310067622054),(1053,4686036011203080994878),(1054,846777897163235461),(1055,140204511650014),(1056,8707800057628622971040),(1058,1071984269764190384),(1060,1148553160883183793),(1061,544971293200875552),(1062,1148553159809417388),(1063,11438129878859730870294),(1065,373841655125557252),(1066,306262368525139988),(1068,76473782561643824523026564),(1069,218254736023556),(1070,193520556793888),(1071,1720545490481430553),(1073,490941842641748012),(1074,66526963810336),(1076,170428463259667),(1077,4464580466589988847624),(1078,4464580466589988864008),(1079,1148557008100319422),(1081,1148540514956067020),(1082,34087008149524),(1084,1878069767647412269),(1085,9408965508355497582782),(1086,1720444884831576111),(1087,66526963695648),(1091,208915598286893),(1092,9408974506756511072358),(1093,10920940892388331790341),(1096,1139534415615705294),(1097,170437120507942),(1098,1148545463832150192),(1100,9335043399330074755220),(1101,140203236507838),(1103,193520556695584),(1104,11363487112520941248532),(1106,153933775577108),(1107,1396172513696170031),(1108,1148557009711014095),(1110,4095636594410358423596),(1111,572025880273813601),(1115,139103322218702),(1118,4685936888025981329416),(1121,8120844308),(1124,42374132388109497791104689175079125030),(1125,131407076188294),(1126,136903627546777),(1127,544992736026689568),(1129,490934144717930540),(1131,140203236270257),(1132,123709689569486),(1134,9408708775686396280992),(1137,7969822190145161560199),(1139,1396185707835727894),(1140,4464580496827968036905),(1143,9408979025203170099420),(1144,14020966716623856967712),(1146,8120844356),(1148,2547833),(1149,67628085788694),(1150,169328817643540),(1151,8302034753247350628505),(1153,544992731664162836),(1157,140202632265903),(1158,53332153090077),(1159,1013431976714305681),(1161,140202833731774),(1163,544953148775776276),(1172,1121523865665151129),(1175,136905574113496),(1176,170432825565209),(1178,8191327264457945718919),(1179,175928370536496),(1180,1387177409069359129),(1182,1121530463204942039),(1183,140204444541112),(1186,25233924137),(1187,1130525566757953671),(1188,1441221704109490201),(1190,1139516820744904864),(1191,9408852908468806017232),(1192,8302007728900203028615),(1193,1441221704109490224),(1199,136355080093737),(1205,1139547611433074872),(1207,37479061866046405432614940),(1208,1148541614467260561),(1209,1040432680737775752),(1212,1148545463832068262),(1213,224853684822022),(1214,1860038328989499417),(1217,140202632265839),(1218,22952026199),(1224,1148557009576632508),(1225,1148557008301646014),(1229,140204712976574),(1231,8301904132363334844569),(1232,6510272577),(1242,65289115463598735545761925),(1243,544992733677658150),(1244,1139538264174731440),(1245,1013431976445812881),(1246,139101979811997),(1247,1148554809747972277),(1249,15101280465),(1250,118207768879236),(1251,1540287703248683030),(1252,1878069772278186061),(1253,65289927187903518518485139),(1256,85771571437601),(1258,1013431975707672733),(1260,14093884495994609451030),(1261,762589200042668544762002423814),(1264,136905774579814),(1269,69822545371161),(1273,1747420847360221188),(1275,1783478785128718412),(1276,405366852047486982),(1277,1396163717401845785),(1278,544992733073539092),(1280,169334790332452),(1281,1396172513494868009),(1288,1112492474403037348),(1292,22817726532),(1293,2140029502324100751364),(1300,1387137825644093485),(1301,13208422760010325221414),(1305,22817177605),(1307,1013431426824650909),(1308,1396149972701159471),(1309,123709890871453),(1313,139103052759068),(1315,22817685581),(1316,1013398437112283152),(1319,576945347090409416261014593684),(1320,1008892088639291413),(1333,17046675543),(1339,1013431976714281105),(1340,1139542110183596189),(1344,74357498236005666696560809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ee2d58575019d 0x13fa273c40701d5 0x1aac13186f30152 0x22c28180470a46) (w 0x1a3c0ff861e808f 0x4cc069865500a2 0x1aac2d081370aea 0x98c16c851d0de6)) (q (w 0x139c02380670116 0x11f4263806b0042 0x133c07581b70da2 0x19e37f8660808f) (w 0x1634153885b046e 0x161c32640d3840a 0x2a403389308267 0x11e023874280cf))) (q (q (w 0x14ba09bc6410da1 0x61c2d08575010a 0x8410280470d9e 0x1440b841b780d6) (w 0x8dc38b80290392 0xe141b980130152 0x1bf404284210d12 0x61c2d0877f0b36)) (q (w 0x6dc0358021040a 0x1b3a009c0470d9e 0x1a5c3554029808e 0xa6014802100d6) (w 0xae41b9815101a5 0x21d42b0859d0566 0x21604580a90242 0x652069c77b0da1)))) (q (q (q (w 0x6740b981eb02c2 0x54c2af838482c3 0x820b8c08b05de 0x21209bc06b026e) (w 0x84042c20502e2 0x1214347417180d6 0x229209bc13702e2 0x4dc01441718226)) (q (w 0xd8c1b681328053 0xfc418180f30d16 0x514414881f065a 0xe8c03580210116) (w 0x84a079c6c10cfe 0x203c1b3413383f6 0x12ac0998653023a 0x58433e82870372))) (q (q (w 0x3cc22984b50496 0x3ce0358021042a 0x1a2c51d87190829 0x4cc1e582ba8267) (w 0x84035892f095a 0x11c367867f0746 0x1aa099c3a30c76 0x8435482730eda)) (q (w 0x3cc09980470d9e 0x4e35b80130052 0xa6368802101ea 0x11c0dc818f09c9) (w 0x25e42558471127e 0x16ac3e5839105e2 0x843c882a313f6 0x10cc25c883f0796))))) (q (q (q (q (w 0x113c03580130162 0x70401a40f38052 0x123c206834906d6 0x235c16d84950fb2) (w 0x764079825102ee 0x1f2c1c882f112f2 0xa8c1e589fb0b56 0x11c425c8791107e)) (q (w 0x31c219829b127e 0x2c40238021042a 0x113c03580130052 0x163c41b825e8027) (w 0xa61f980218952 0xf2201ac2450d39 0xc9c2098419027e 0xa942b940478656))) (q (q (w 0x3ce268881a80d7 0x204a07ac2910d39 0x90434e41338482 0x5ce003859e826f) (w 0x5562a8857f02a9 0x14ec24984f31001 0x63e0508716830f 0x1cfc31685770089)) (q (w 0x1a72022c4df0c56 0x65613182910bca 0x6de086810b0e2d 0x1d720dcc73b0d39) (w 0xf7437541c98152 0x84e08c872c83f7 0x1e5a120c2ab0599 0x75429e424586ca)))) (q (q (q (w 0xbfc2cc41d588f2 0x26e04d869c84a3 0x1c020ccc2730331 0x1a7212fc32b07ee) (w 0x8fc34e42118422 0x1e2c0d38724847f 0xa1e137868d05aa 0x1a72148c34b0bd5)) (q (w 0x91c34e415982b2 0x6ee0dd869c848f 0x1a72113c2270d39 0x8a434e422b8456) (w 0xa16142869c8453 0x1a72147c28f0d39 0x89434e422d845a 0x25e04b869c844b))) (q (q (w 0x1a7204ec09d0d39 0x8f434e429b8996 0x90e121869c847b 0x1a720adc15b0d39) (w 0x854129420f841e 0xa96302869c84a7 0x1a7215dc83d0d39 0x85415042cd8f7a)) (q (w 0x67e0cf869c8543 0x1a72117c22f0d39 0x6d434e42d59132 0xb663ce869c836b) (w 0x1a72193c4410d39 0x1d8c34e43499026 0x1ee03d869c8697 0x1a721b1c8cd0d39)))))) (q (q (q (q (q (w 0x26fc34e43679396 0xdb6508869c86d7 0x1a721c8c7b90d39 0x75c34e40af815e) (w 0xf26205869c83af 0x1a72205c94d0d39 0xdec34e440d905e 0x105621e869c86f7)) (q (w 0x1a72219c4810d39 0x17a434e443d8a9e 0x96e12d869c8883 0x1a72227c4ed0d39) (w 0x185434e44538e8a 0x12063b4869c88fb 0x1a72172c2e50d39 0x171c34e415d82ba))) (q (q (w 0xa4e149869c890b 0x1a720a1c1430d39 0x8540b041ef83de 0x4ce099869c82c3) (w 0x1aea10ac3a504bd 0xae42c8412b8256 0x1daa254c5510566 0x882256c09102a6)) (q (w 0x168c31180910706 0x45448b42218c5a 0x13c39e4383810e 0x132e151878c896b) (w 0x81411b83291435 0xdfc24f842c899f 0x10ee21d8236885b 0x5443e382b5099d)))) (q (q (q (w 0x9a43c142b582a6 0xfbc1dd8a76899f 0xf8e27a83e28777 0x17fc11984a10b65) (w 0xfbe31686210ff6 0x14ea272c1470df5 0x139e26a850907ee 0x8aa276c8f91261)) (q (w 0xfba115c4a7096e 0x260c21843ef82d6 0x18841f785ff0546 0x13fe08d87f8896f) (w 0xa9c385810f0f8d 0x3dc0d9801501ce 0x16842bc808f01f6 0x8d200ac3730d26))) (q (q (w 0x8da073c105020e 0x159207bc169016e 0x3dc0d9805f0a9a 0xbb408b80e701f2) (w 0x145c1c2801505de 0x169c344849b06e6 0x15e4102808f097e 0x168c31f85a10efe)) (q (w 0xcd447f40158d26 0x106a02fc3f30bd6 0x159a07cc7e3116e 0x1024202835b07a2) (w 0x91c115814281f7 0x1ae03589f2820b 0x2442d187a30f82 0x43e0fd84de820f))))) (q (q (q (q (w 0xb3a08bc09b01c9 0x1bb43af41b38f1e 0xade1ee82b6848f 0xc2a1e8c1a70f81) (w 0x13441d180f3007a 0x3ce1318436807b 0x10de176835b0635 0xe5c20986af0341)) (q (w 0xd1408041a18976 0x28aa080c86311a6 0xf20e1c87d0386 0x1c5a01ec0130656) (w 0x41a016c7c7005a 0x814316862310f2 0x41e139819909be 0x1492195c13d045d))) (q (q (w 0xf0c30b899314f2 0x107c28688908827 0x75c23882c30e2a 0x135445486170536) (w 0xefc3bb450d87e6 0x4543fd82588a2f 0x27f448185f90c5a 0x96610280a909b6)) (q (w 0x3aa28ec2490d1d 0x14ee335852f829e 0x1b4215ac2b50ffd 0x92c34786f700ce) (w 0x14ec07586cd078e 0x384239884480cf 0x9640338445076a 0x14ec163850f0116)))) (q (q (q (w 0x15d425a406780ce 0x19fc48785a10caa 0x98c14c82dd11fa 0xee4034852302c2) (w 0x7f44dc832d0a0a 0x19c222844d0d1e 0x2ac4f5867e80d3 0x1dc03484ab1502)) (q (w 0x4d41dc83ed0da2 0x22c03384d7065a 0x113434781fd1372 0x53c33583b5088a) (w 0x24f4366406981d6 0x3ac03484450d36 0x1d1c1f6832c80d3 0x4743418659137a))) (q (q (w 0x19bc033880f022a 0x21ba070c0eb029e 0x1b6a0b0c3f30dda 0x22dc03b816101c2) (w 0xcb2070c0eb00ce 0x35420d406780ce 0x270c03383bf08ba 0x3841d183c7073e)) (q (w 0x143c12c406781d6 0x19c034808b058e 0x682033c52f0cd6 0x12ec25883f10d16) (w 0x35622e832c80d3 0x12941a5852500d2 0xa5c034c00900ce 0xd3c22b849481c3))))))) (q (q (q (q (q (q (w 0x146c077839682c3 0x8f416f88590962 0xa6c2528229045a 0x198a0d0c21106ee) (w 0x12941cd816105be 0xa8c43a866a82c3 0x1f403a8161082a 0x12941bb868b0342)) (q (w 0x44c1b0806708a6 0xefc070832d0fc6 0x1d6297800900d2 0x8a4116823d10b1) (w 0x2c4a383050986 0xa6c2528075013e 0x38419683c300ce 0x14bc0048069077e))) (q (q (w 0x27e16f848480eb 0x58611e815b0449 0x56c15d81790881 0x125422b823d082a) (w 0xe641a78303013e 0x1f8c03a800502e6 0x1294070832d06c2 0x2403384530a5e)) (q (w 0x1a8a034c069077e 0x240c3354075822a 0x15640cb84450d9a 0x6e43a9837b00ba) (w 0xe425e85070866 0x1044206834b00fa 0x8f40898145029a 0x114c14d84a50816)))) (q (q (q (w 0x1a6034852f00ce 0x27e03384530d99 0x1ce440887570cd5 0x138431686230aee) (w 0x27c034852f00e2 0xee4196833d0786 0x141406a4071877e 0x1c425285250696)) (q (w 0xc0c20740e180ce 0x1424a80c308ae 0xd84231847b000e 0x6f41f8815f06f2) (w 0x14bc03e82d5087a 0x12c4252852508a6 0x1c41a585070976 0x1e070806900ce))) (q (q (w 0x44c0a6806f0cd5 0x3841f8800706f2 0x1a4347852f089a 0x1e0758071013e) (w 0x24a033c89f01f5 0xc8c18d800f0056 0x2940568434801f 0x1a612487868057)) (q (w 0x137c24d85570c45 0xe94100406f91ea 0xe940a589b480e3 0x2962268832813f) (w 0x30e1f981b50a7d 0x114c36680a50da1 0x30c15d82630d1e 0x1b3c00f847d0456))))) (q (q (q (q (w 0x52c11783a501ca 0x8fc04e86c1013e 0xd9c005401f8d6e 0x27e1d2823f0296) (w 0x29614d84a50451 0x1adc00f809f0d81 0x12ac2608228803f 0x30e0fe868e813f)) (q (w 0x270c20d83391081 0x7c417540e18ece 0x67c1b6876481d7 0x3ac15281a302be) (w 0xcb40708037000a 0x15c01983ed07e2 0x52c1d280c101c6 0x1adc00f86c1047e))) (q (q (w 0x7e09e86fa800b 0x96a01bc7030cb9 0x572070c09b01ea 0x15f41c240eb851e) (w 0xcc41ab886281f7 0x35c37d41158802 0x218c1ed811482bb 0xdc41c283330be6)) (q (w 0xdfc24d85150362 0x137c31187050e72 0x45603e80050c9e 0x5ce37d85550da1) (w 0x188438f835f006d 0x6f41c6419789be 0xa3c0fc8225030e 0xd540cb84d50e1e)))) (q (q (q (w 0x51c432887f0796 0x188c38281730226 0x45426c823f09be 0x19fa08ac0050d6e) (w 0x1cfc368817389fe 0x140cbc4e10c56 0x67c04d832a833f 0x67e08a86cf047e)) (q (w 0x8fc04b82110149 0x1a3c226819e814b 0x67c26a8326833f 0x1adc11f81150d9e) (w 0xf2c4e885f0822b 0x67c4b983b4833f 0xf84123870f0ece 0x68611f815909ca))) (q (q (w 0x5e411280d7007d 0x10141e580af05ae 0x136c089862b0e7e 0x64c22284510df6) (w 0x7f411f81a100d2 0xfe00281150d6e 0xc2c15f850b0a01 0xe742d4834d01e2)) (q (w 0x1ec37d83e101b2 0x15c00580bf06ee 0x1adc08a84d5007e 0x1a4222819e807f) (w 0x16427283e10e1e 0x1adc01f80eb02b6 0x1b4201fc005022a 0x1a413184451066)))))) (q (q (q (q (q (w 0x1a604e815b02c2 0x1b4427a83e50cfd 0x36a04ec005007e 0x27404d813d138a) (w 0x45401f823f00d2 0x5d41da40698d6e 0x2c1ee85f1088a 0x44c0fe80a50da2)) (q (w 0x56c11f86cf0902 0x12f4107877c813b 0x2740c9822703b2 0x1b3c14d84a505c6) (w 0xfc002823f00d2 0x2a034c11503fa 0xf74299409d814a 0x1b3c36884f50526))) (q (q (w 0x7f411f8113013a 0xed204ec05900ae 0x64413081971502 0x96c04f82e102b2) (w 0x25c03d81fd0a6e 0xa4c36840a5847e 0x40a052c09d014a 0x124437384650676)) (q (w 0x7741da88cf06aa 0x5640c881a31502 0x3a425384ab05c2 0x2940dd80f501c2) (w 0x2c04b821100f6 0x16402b81fd047e 0x1adc08a8069013a 0xda052c005007e)))) (q (q (q (w 0x136c310871f024a 0x5640c88a81076a 0x3840748537013e 0x274404b807b01ea) (w 0x8fc36780a50016 0x1a402d805900ae 0x1adc0028115007e 0x1411f809d0902)) (q (w 0x1b34034803f022a 0x19fa002c6b706c6 0x7c36080050512 0x1b4095401f8722) (w 0xfe0028037870e 0x12034c3d50da1 0x1200fc01f14d6 0x7c14f407b8e46))) (q (q (w 0x175c082401f800a 0xa3c11f83a901ca 0x4aa04bc14b003e 0x25c0a5806d0df6) (w 0x41204bc005070e 0x8fc49483a9149e 0xf2404b803f0296 0x109201fc14b012e)) (q (w 0x139423184790fb2 0xf5c0c04097888a 0x141748113028e 0x1d9c37681f1047e) (w 0xfc00f828f0d8a 0x1bb404b8766813b 0xa3c002809d0002 0x25e01f801f050a))))) (q (q (q (q (w 0xfea04ec1f10ecd 0x1efc14e850908ca 0x274266890b08f2 0xfc2528005070e) (w 0xa3c04b86ed0ece 0x24343434097803e 0x3d4413836f0d92 0xfc00f84a50d9e)) (q (w 0x1b4200fc005012e 0x31201fc14b0df6 0x1914151868f06de 0x8fc00283a905ca) (w 0x14a400280370296 0x5743cd403f807e 0x174437c82fc812f 0xdbc00f807d0e3a))) (q (q (w 0x25c364409d800a 0x1a6401f801f047e 0x27e0e6871c812f 0x7c03e809d012e) (w 0x27a04bc00506de 0x141b7801f00fa 0x2741a086c4813b 0xfe002803f012e)) (q (w 0xdbc00f807d1185 0x15c3474097800a 0x52c37d803680af 0x26143624037800a) (w 0x1c742e886f9006e 0x1400f807d012e 0x50c06b8132800b 0x4c03d89e10dae)))) (q (q (q (w 0x1600f803f000a 0x1b2a00fc4550d1d 0xc5434740378026 0xf8433f403f840a) (w 0xdbc2e6800480f7 0x2ec03d803e812f 0x6fc347407b800a 0xdc04b807a813b)) (q (w 0xfa034c06900f7 0x1b2436b80bb037e 0x1a403d8013000a 0xfe0028205009a) (w 0x1a3c33f827f0029 0x1424386450db2 0xe9c268824d09e2 0x56368803f0d6e))) (q (q (w 0x169a026c3c10905 0xf04501867f087e 0xcb44e1841b057a 0x1b040a5803d0fc6) (w 0x13c400a80050bc2 0xe9c12686450d1e 0x1782034c03f0d6e 0x13c434780690c8e)) (q (w 0xe9c002824d0c8a 0x5600a803f0d6e 0xa7c35b83e70d9d 0x12e441f4015802a) (w 0xfe19683f90bbe 0x1f62034c0bb0ad5 0xa4203dc53d0ee2 0xd144564097874a)))))))) (q (q (q (q (q (q (q (w 0x49c08f8668813f 0x2be0938728814b 0x19aa05dc3b10d1d 0x135412f40c5800a) (w 0x3661d4814281af 0x17a06dc4c711dd 0x135410a405f874a 0x86253802081c3)) (q (w 0x1872014c4d50051 0x71c0e140e58232 0x3ae27a841681d3 0x1a3a078c1ab10c5) (w 0x7cc3474103849e 0x4560fa868e820b 0x1a3a08cc1590d1d 0x1144347412583d6))) (q (q (w 0x50e125868e8257 0x1a3a0a3c23d0d1d 0x7b4347415983fe 0x16e02d868e82b7) (w 0x1a3a02cc0590d1d 0xd4347415d8486 0x5860c9868e806b 0x57a0bac17b02ed)) (q (w 0x5ec12a415f82f6 0x5ee0bd825282ef 0x47c35281a91291 0xb420c0c2ad0152) (w 0x6020c8c84b0352 0x60626f862d0b7e 0x12a2076c0ed0c59 0x7c2784027804e)))) (q (q (q (w 0x21c01141038206 0x110c0ba812a8047 0x20fc23884b90872 0x5d63128550810f) (w 0x1ab20c9c14705c5 0x65e009866d002a 0x45608a815b0345 0x1dfc2d1863d0f09)) (q (w 0xf4196415b8bb2 0x67e1d1827b0fc6 0xe620d0c3a30aa5 0x2841e584990856) (w 0x6ae02d80e28353 0x17fc31f879f0b65 0x21ea0dac59b0b46 0x16cc23384a11126))) (q (q (w 0x5ac37e85ff0862 0x6fe09b879a8377 0xdf2057c159015d 0x4940d141c38166) (w 0x6c00c8754824b 0x42e08585fc8033 0x71e1348277054d 0x1e020e6c01f12d5)) (q (w 0xd1c07741dd803e 0x30c28e86ee81df 0x7b626a848a83d7 0x44c06685a50005) (w 0x212423782e70c22 0xd0c0e7820d0546 0x11fc11b823908ce 0x18b42bb87fb0a4e))))) (q (q (q (q (w 0x752066c16b09c2 0x264428f82cd066a 0x73e14d850308ba 0xef416180ab0e29) (w 0x1b2a055c4d507ee 0x1bb20eac4b311d2 0xf5c03441f18232 0x64c0f8822480d3)) (q (w 0x3b426d4193828e 0x1fec0b587c481db 0x7c631085ff0c5a 0x24d407e81db00c5) (w 0xc0c1a983a51376 0x18e446c406387e2 0x3f61d280e1129e 0x1c4a023c361008d))) (q (q (w 0x1f7c0e941db894e 0x1720e9c471112a 0x5340f7401d803a 0x14740a582ea80bb) (w 0x7be28e899e829b 0x25e04b80e10659 0x142419641f380be 0x13541f989130a7e)) (q (w 0x19b42f1868083eb 0x1c341d041fd8daa 0x8e417884670142 0xfcc0b584b703e2) (w 0x12ba0ffc62d0ff6 0x13e3368657009e 0x30c44a87d909dd 0x83623885210256)))) (q (q (q (w 0x21c221803b0741 0x12e4238870d09a6 0x124a01dc3f3107e 0xcb4043c36508c2) (w 0xcb2107c03b0606 0x52c3f18829009a 0xbac23a8766809b 0x51c061812b054a)) (q (w 0x85640786dc8423 0x15c02cc0590015 0xacc15c819a80af 0x18b43fd81b68337) (w 0x233c26d862b0e7e 0xaac0548190836f 0x251c46583968323 0x135429f85410976))) (q (q (w 0x75c20f84c4844b 0x73c19683f706ea 0x135428186f70536 0x18ac39f81388453) (w 0x184196422b89be 0x2ac0ac805b0276 0x8ac37b867f0caa 0x137c31685a30766)) (q (w 0x1ada02dc0010d6e 0x16e000805b0452 0xaa416984230d95 0x1c4419f83250b26) (w 0x1a8447888cf10ca 0x1fec2df805b0d9e 0x188c38287390c5a 0x49c26f86210bfe)))))) (q (q (q (q (q (w 0x73c196405b876a 0x4ee022866a80c3 0x192202dc6ab00b6 0x6dc200415986ae) (w 0xa1c03582d0836f 0x1b02035c5e704e6 0x47c0c8405b80b6 0x1c5445488b6823f)) (q (w 0xe9401086cf0323 0x352010c4d507e6 0x197c45484130156 0xecc2f280210ce2) (w 0x16c271862d0b46 0x860fb83b509aa 0x1bdc22f88b70a49 0x68c13087948157))) (q (q (w 0x145c0558479065a 0x2ae4c986170dee 0x38407e8047146d 0x19c207ec3f3074a) (w 0x2ac2e780fd083a 0x7dc02d802104c6 0x192c15180888043 0xe944b880fd044a)) (q (w 0x68e2ae83f30a1e 0x69c2cc808903cd 0xa8c044c2cf005a 0x1ac08989d503ea) (w 0x68c336865f114e 0x81449c85fb0f82 0x16fc3fd85a30e0a 0x138c31686230442)))) (q (q (q (w 0x157402d83f304e6 0x1794336406b8042 0x1ac223874901fa 0x9cc287805b0aba) (w 0x9cc044406b8042 0x137c31687fb0b7e 0x17ec45382ab0bce 0x18b43fd8273040a)) (q (w 0x1ae4223808989be 0x8602d802100d6 0x8402d850d0d9d 0x17f413c867e8043) (w 0xcb413d8113076a 0x3f411280470546 0x16c1f983a501c2 0x1ae33580210a1e))) (q (q (w 0x1aa070c477030d 0x1ada010c0210482 0x16c010806b80da 0x13541f981908043) (w 0x8601086aa80b7 0x13aa0c8c10511b9 0x5be17d80b702de 0x1a420d1c0190709)) (q (w 0x44c44f867f011e 0x1a4c34241e785d6 0x79a114c26303da 0x18ac39f86230e72) (w 0x8a417182a3005a 0x137c31687fb0b46 0x147436c80050d82 0x1a820f3c0210186))))) (q (q (q (q (w 0x276c19282630e42 0x5bc348808312f6 0x1cfc3a4868102b2 0x168c39c870510f2) (w 0x18b4311862b0aba 0x1b64002820509be 0x79c01080c30a3a 0x11433641598d82)) (q (w 0x1b040ac813a808b 0x3d40c882ea8277 0x4920acc147028a 0x14fc173850b020a) (w 0x4960f680aa820b 0x4120c8c1f30cd5 0x179413181710996 0x1fec2bb81910116))) (q (q (w 0xfcc26a84df0c5a 0x582082c0210276 0x64c01c8179003a 0xa3c08c805d05c6) (w 0x30c002814702b2 0xfcc38781050042 0x21ea00ec0210276 0x12ec1cb402188ce)) (q (w 0x17609e87a68073 0x7435b83b50001 0x4160eb8726803b 0x45a08cc2f90a31) (w 0x16fc08f4117827e 0x484338413b8c5a 0x586054867482b3 0xcb43ec80af00f5)))) (q (q (q (w 0x1b3c28186f709ce 0x134c26f862d0b7e 0x2be00e812b08e2 0x2bc083c1070d81) (w 0x5c6273832c815f 0x7da057c0af0d55 0x2be35580af020e 0x12e40e985df11b1)) (q (w 0x41e29083f3107e 0x7409580af00d6 0x4240888864815f 0x11c4273803e8213) (w 0x1004279838a807f 0x18ac382873f0a22 0x116436784df0c46 0x2254247813506aa))) (q (q (w 0x30c238812b0d82 0x2bc10680af003a 0x73c0b840af803a 0x4ec26f41118dee) (w 0x11c408886ce826b 0x28e20b8c4d30277 0x23c40788591038a 0x24dc033889f0d42)) (q (w 0x16fc09382ab10ba 0x1cfc39c862d0ff6 0x188c38287110c56 0x2bc355817109be) (w 0x1022078c6c1003a 0x418b830f0262 0x1ce450c871d05de 0x137c311862b0e7e))))))) (q (q (q (q (q (q (w 0x1aac07880af0d6e 0x1f6401f40f18d82 0x3c406184710256 0x1f438e403f803a) (w 0x17bc13187390326 0xd5422c84090e0e 0x225424781130d9e 0x1b041a483270d6e)) (q (w 0xfc06184710256 0x7426980f1028e 0x22a4030403f815e 0x44c07f811880c3) (w 0x188c2df870500f6 0x1b426c804b0c5a 0x137c1b2848d08b2 0x14040e0826104ba))) (q (q (w 0x74c24681150dce 0xcb41b287d90fbe 0x41c03086cf0f62 0x134c238812b0a42) (w 0x83401f80af003a 0x6ea01fc01d007e 0xe6c1cc84bb05e2 0x81a025c0a109aa)) (q (w 0x7442c640618b32 0x5f203dc62f0a9a 0xaac0b287170386 0x8143fd80f70f6e) (w 0x11fc1518020815f 0x138c31687fb0472 0x1a2c196402182d6 0x82078c4bb0a12)))) (q (q (q (w 0xe2010c4490096 0x135425b802105e2 0x28ca010c4490c42 0xe63f481c71116) (w 0xac064857b0311 0x113401f402b8ad2 0x1bdc0e788728097 0x174a064c4d510de)) (q (w 0x163207fc7050b62 0xae415980f700c2 0x18b42d187fb040a 0x18601f84ad09be) (w 0x66c2c8808f02e9 0x18b43fd82b901ee 0x12b426f86230e72 0xfc0308257040a))) (q (q (w 0x1b3a083c2ab00c3 0x98c196867f0ef2 0x3b41fc83f7011e 0x6940a8884d0ed6) (w 0x12c26a803f020e 0x3b6151829f0d6e 0x3b4083c0c90d9d 0x3b6151829f0d6e)) (q (w 0x1ce431784ad004d 0x168c10283b70c46 0x62a013c4df0c5a 0xa9c3d98027089a) (w 0x8140e8862f076e 0x168c2c487fb095a 0x137c31187390c5a 0x160400b807e804f))))) (q (q (q (q (w 0x13e4304860f0a96 0x145407f8831093a 0x188c38287390c5a 0x46c033401789be) (w 0x1cfc15c85910062 0x5c12b84df0c56 0x1d3c4458384802f 0x188c39c862d0b12)) (q (w 0x9c00b403189be 0x1cfc18c810c802f 0x21ac013c4df0c56 0x1c142e98519035e) (w 0x1ba033c4df0c46 0x6b40d8886b004e 0xfc226801700ce 0x5e36080ed0556))) (q (q (w 0x1aac0fc895f092d 0x1504238803f09b2 0x1424196846106ca 0x135442689130a7e) (w 0x9e03686b707e6 0x5e15180170556 0x18b42df89370d81 0x2842a2406789b6)) (q (w 0xfbc11c846705e2 0x1fec26a816b03e2 0x21bc444806f8c5a 0x26f4296868080ff) (w 0x1b3a076c6d50d5a 0x280c07681159336 0xfe419683cb007e 0x1b0403f810707ee)))) (q (q (q (w 0x136c31687fb007e 0x74431782a680ff 0x136c3118739136e 0x14180866c81db) (w 0x3b444d803f0d5a 0x403786c10062 0x19c03f84db007e 0x12b4076406f802e)) (q (w 0x14054866c8233 0x3ec32741318d5a 0x46c2a880930c1a 0x219405480b3016e) (w 0xc420180938796 0x18b43fd803f002e 0x1b0426d86230e72 0x19c03f806f0232))) (q (q (w 0xfa037c017007e 0x1ed436740fb83aa 0x3ee26a80fb08e2 0x1ab4094846703e1) (w 0xfc18080c50d9e 0x407d813b09b6 0x1dc36740fb89aa 0x21242308493066a)) (q (w 0xcb426a86ab0dda 0x3ec1fc83f70a72 0x116c18888f480ef 0x1fec1f4816b07de) (w 0x18842ff862d0b12 0x1c341d740fb89b6 0x11c435584d5000a 0x135426c80fb0262)))))) (q (q (q (q (q (w 0x24c050803f002e 0x1dc08c80310806 0x1fec01f806f002e 0x136c31187390c5a) (w 0x435b86c100ce 0xb4c09386c08063 0x5c271862d0b7e 0x1adc03b807e80cf)) (q (w 0x8141db406f8002 0x1e840d8851080ef 0x24e280813080ff 0x5ac04986ed0d55) (w 0x127427988fb0466 0x5c037807700fe 0xfc0338031034a 0x1c1431685a30ff6))) (q (q (w 0xc636084db0c46 0x1b3a033c2730365 0x16fc16782630156 0xc400b84dd0c5a) (w 0x11c44ea868080ff 0x24e1f9854103ea 0x3f433688690071 0x9e413180ab0d02)) (q (w 0xfcc13d80f08073 0xec077832c8157 0x57c0ce8087037a 0x5dc0dc82270ee6) (w 0x12f428580ab074a 0x11c4290883f03b6 0x9e4049803907e6 0x13640ff807f00ce)))) (q (q (q (w 0x1ce42c487fb058e 0x98c16981130c46 0x137431685bf059e 0xe600b803f0062) (w 0xe601c80010d6d 0x1c201dc1250d55 0x80202fc3f300be 0xe94023805f012e)) (q (w 0x1d843c6866d07e6 0x12433640478daa 0x11c09880050806 0xec35686ed034a) (w 0xe43554047807e 0x235c160820e80bf 0x11c4290805f0dda 0x15dc2d18027008e))) (q (q (w 0x137431681ff0ff6 0x401880390d6e 0x234a00bc017007e 0x5a018c1c51392) (w 0x1c4439a40178096 0x9cc38286e50ba6 0x10241ab83248073 0x182407f82cb0d42)) (q (w 0x1ce4388854b0b26 0x14e4082405f8e0a 0xa6c0e78111065a 0x19e36786f70192) (w 0x18b202fc5f300bd 0xfc25684df015e 0x135420f806700e3 0x19e00086b7058e))))) (q (q (q (q (w 0x168c00b8a2900c1 0x41c10284df0c5a 0x19c35b806f0546 0x1eca030c6c10002) (w 0x18bc07682a70212 0x18b43fd84ad03a2 0x188c38288870e72 0x78402f406789be)) (q (w 0x137c3118705110e 0x1fe01f801700bf 0x164c1ae83590649 0x221c159810d03d2) (w 0x128c1058030810f 0x8ca018c705093a 0x5ac2118031010e 0x18842ff862d0ff6))) (q (q (w 0x1c14443862b0e7e 0x112018c4df0c46 0x1fc01886ad000a 0x1b0401f801700ce) (w 0x20fa018c04b00c2 0xc436785030502 0x11626f862b0e7e 0x11403782a30229)) (q (w 0x1aaa018c6c10062 0x17c1808045818a 0x400b803f00ce 0xfc22686c10062) (w 0x16c038829a8003 0xc60fb86cf0002 0xc435b803b0d9d 0x83a018c00100da)))) (q (q (q (w 0xee0ce84710a42 0xeec1e080e10659 0x8432b404b94ee 0xfcc01f8971074a) (w 0xa8c16488c880bf 0x1354336816b03fe 0xc408f84dd07e6 0x137402f862d0b7e)) (q (w 0x400b803f03ca 0xcb41b2818680bf 0x1fc40ec84430606 0x20fc01d85410972) (w 0x1c1402f84710a42 0xc40ef84dd0c46 0x41f984d5002e 0x202fc03f089a))) (q (q (w 0x11a02fc05f00d6 0xfc01082250546 0x1b402f86b707e6 0x168c2bb87fb0002) (w 0x16bc0ff40218c5a 0x19b43878145052a 0x332023c3f30cca 0x14a4027865101ea)) (q (w 0x2a4316857709aa 0x138c01083a5008e 0x402f806d0d6e 0x13e01f801703be) (w 0x198402783690095 0x77c02380a90392 0xfcc26a8031002e 0x188c382862d0aee))))))))) (q (q (q (q (q (q (q (q (w 0xfc2718021074a 0x4036805f0d6e 0x7fc1518026808f 0x841d2866d004f) (w 0x17c35b803f09c6 0x1ada025c00100da 0x138c036805f004e 0x33a013c03f0002)) (q (w 0x9c10181fd0262 0xe94023804b00a2 0x1adc018850f0042 0x168c2bb806d00be) (w 0xfc00084e30c5a 0xfcc01d870e8043 0x1adc00b81df0d56 0x6000806d00be))) (q (q (w 0xfc000844d0041 0x27f44b785fa8003 0x8600086d0802f 0x5c321802d0b79) (w 0x5e1ad88af057a 0x1aac26f81fb0041 0x19ac0f586ce804f 0x1c7c01080270e06)) (q (w 0x15dc0b084df0c42 0x5ca013c4df0c5a 0x8426f862b0e7e 0x5c0db4027804e) (w 0xdf200bc157056e 0xca4156817d005a 0x5a018c62d0ff6 0xca4310871f09fe)))) (q (q (q (w 0x18ac39f862d0ff6 0x188c39c862f0062 0x436884e3095a 0x2cc2a64017804e) (w 0xd5c23487308077 0xfdc06a403f87b2 0x11e37b871b01b6 0x2362025c0790d85)) (q (w 0xf60d083ad007a 0x3e2027c3a70205 0x24319405f8912 0x5240d54061848a) (w 0x7c0a184f080cf 0x19c40ac821480d7 0x1361d2804c80df 0x1c6136827d0b19))) (q (q (w 0x14441b882ed10c5 0x1ce4382837f070a 0x10bc17a885280f3 0xbbc176849f005e) (w 0x16843bf83850fa6 0x12fc34985a70c02 0x18a017c08f040a 0x25402b406388e6)) (q (w 0x17203fc0e301be 0x1fc05f89c500ae 0x11ac1c7875880af 0x99401f849b0bde) (w 0x1cbc20280a304de 0xf742c182b10e66 0x21e401c403f824e 0xb4431b85b902da))))) (q (q (q (q (w 0x9cc09382050556 0x19dc0a880fe8073 0xee05b803a80bb 0x62a03fc3a512a1) (w 0xad2043c16701d2 0x24e2d187fb02d6 0x15843ba837302a9 0x25e0b080a90ade)) (q (w 0x10b2051c0ad0d21 0x24c0b585d90c0e 0x134405d86aa8157 0x34c335406f80de) (w 0x1aa037c6cd00de 0x1bc35580ad880e 0x6c04b406f8d9a 0x2a4190859d10aa))) (q (q (w 0x814335808b0242 0xa43f2401b806e 0x6c05684c90d52 0x4c1c3801f00de) (w 0x11a4051401b8d9a 0x24c055843b0bb2 0x19ac36880510116 0xdc225816b040a)) (q (w 0x19aa037c6cd0036 0x1d6a00dc01b010a 0xa40cf822505b6 0x1b0400983a307e6) (w 0x1aac03786cd0036 0x1aaa00dc66b083a 0xfc3654029802a 0xfe01480130da2)))) (q (q (q (w 0x1b0435a83c30079 0xab450185a70eea 0x1b3a01ec037040a 0xfc014803d0462) (w 0x19fa01ec6d1009e 0xf144c88263005e 0x11c065832d088a 0x4c06b84c70dee)) (q (w 0xe4367402f82d6 0xf40818029005e 0x1b02017c037074e 0x87201cc4c700b6) (w 0x19fc09781e50546 0xfcc07e8655044a 0x40c35586c112e2 0xe400983a7002a))) (q (q (w 0x1b3400d803d005e 0x1acc00a86728037 0xa6014866a802b 0x81405a82510e55) (w 0xd6c18e402f86de 0xf344fb89f900a6 0x17bc37086e30272 0x158c1b785c50bba)) (q (w 0x21e407f40038006 0x25ec2cc860f0006 0x9cc1b7820505fe 0xe04880830d2e) (w 0x1ebc305805d0b4d 0x5ac0da802f076e 0x9cc1b7820505fe 0x1ada017c1990122)))))) (q (q (q (q (q (w 0xeac03540398036 0x30c0a187cc807b 0x55201fc0390d9a 0x168417780e700e6) (w 0xa342a385dd0b56 0x22c17b89c70baa 0xdbc10282ff0162 0x1b3400986ad0072)) (q (w 0xfe01c83f5007e 0xe601f80430071 0x65a01fc0eb0411 0xa021c6cd0612) (w 0x1b3400986cb05ee 0x66400d86b7053e 0x1adc14f86cd0052 0xba001c01b0072))) (q (q (w 0x5436b82f70896 0xf5414f86cd0026 0x5600d80390d6e 0x6c35b80430005) (w 0x5fc0ad40298072 0xa0c5238217046e 0xf344fb83ff0712 0x16e40f185a70b32)) (q (w 0x664041855104e6 0x81400180bd0bb6 0x1adc14f802906de 0x13dc0c1402f8036) (w 0xd6c18685cb1432 0x1664179802f0802 0x2f4014829f0332 0x1adc1b782050006)))) (q (q (q (w 0x27da017c5ef0036 0x166401787db086e 0x2f4014829f0332 0x1adc1b782050006) (w 0xbe2ee85c50036 0xe242e8884f0c35 0xc3c2008a190796 0x56a021c36f0626)) (q (w 0x27e4523831d030a 0xf341e989f707fe 0x78c01780430fb6 0x169c2e285dd0bde) (w 0x133402e85950b72 0x15444bd8273002a 0x166430585db0106 0x2f4014829f0332))) (q (q (w 0x1adc1b782050006 0x10c200ac6cd0036 0x112c45386e308de 0x169c2ee860105ee) (w 0x182c309805d002a 0xa413981990b32 0x8141ea8003017a 0x6c35b829f06de)) (q (w 0x1b0404e866a8007 0xe01c86cd0006 0x1adc18480370d99 0x5c001c01b0006) (w 0x5e00086d6802b 0x1b7200dc4ed0005 0x8400140298002 0x4359401b8036))))) (q (q (q (q (w 0xde00086c8805f 0x1d2a00dc01b0cd5 0x1fec15688e70216 0x1374310871f0c5a) (w 0xf444a940398006 0x9cc384404384de 0x9cc27a8038808f 0xc05c84dc8073)) (q (w 0x14e07b807a809f 0x1a0202dc329095a 0x1b22025c6d50096 0x1760148001000e) (w 0x87c0b183cb079d 0x18b43fd82ad0f9e 0xba035c6210e3e 0x394001405d80ba))) (q (q (w 0x1ce000868680df 0x1aaa01fc273007d 0x189c33f804d008e 0x4368801b09ea) (w 0x44c2dd40478006 0xf2c20d848d03be 0x1841b2845d1372 0xab403188b7065a)) (q (w 0x1b3c0a786ab0012 0x111400d83a5008e 0xc35b80010da2 0x11e00183b50d82) (w 0x30c0f782c50299 0x26e4131828a80f7 0x1a5419686cf0a2e 0x239c03580a10606)))) (q (q (q (w 0x4ac26b83a50e6e 0x137431687fb0b7e 0x11c01080030036 0xa840a6406b8006) (w 0x402680c300f6 0x1aac03dc01b0006 0x1ec35840838a1e 0x1ec0a786aa80f7)) (q (w 0x1adc03580830036 0xe4037804a80d7 0xe60018017008e 0x1b54340827f1065) (w 0xe4356814f009a 0x6c001806b002e 0x5e36086b7008e 0xe600d851d00ad))) (q (q (w 0xc00b806d0d81 0xe609e8038808f 0xc2108027008d 0x12e4c286be808f) (w 0x137c31086f90475 0x11c00e87410d82 0x7635b87230006 0x29a013c0270005)) (q (w 0xe0418f849b0852 0x8642a880190022 0x48c3b740118a86 0x441108619059e) (w 0x172431187390436 0x16fc021871f0c56 0x8140e587cf0b46 0x18842ff8387002e))))))) (q (q (q (q (q (q (w 0x2cc156802d0c52 0x137431687fb11ce 0x1aac0138003003a 0xf0c09f805e8023) (w 0xdc1d983a500e6 0x6c008802f0052 0xc26e862d0b46 0xa00cc01d004e)) (q (w 0x64008802f0112 0x741c38027002e 0x43c00140118006 0x6422380168033) (w 0xc008801d070e 0x11c00885490d56 0x6a008c0030002 0x1a1200cc01d0072))) (q (q (w 0xbaa014c67d029e 0x1474363814b0186 0xbe0a786c0805b 0x168c3498263005a) (w 0xa400184dd0c5a 0xa600d801d0032 0xe9436381eb0cf9 0xa600e801b0052)) (q (w 0x23c13a81a30aa1 0x8d405980290d26 0x1ce42d182bd02de 0x18842ff81cb0c46) (w 0x18b43fd8017040a 0xe1c00184dd0c52 0x2441c24029803a 0x1c41f1803b0fea)))) (q (q (q (w 0xaf411a851504da 0x1c7c31187050e72 0x81431085ff0396 0x1374314862d0ff6) (w 0xa4001804f09ea 0x111c00e8387002e 0x741c38003002e 0x642ae8072802f)) (q (w 0x5c02e8037074a 0xc00e801b004e 0xc2008c011058e 0x163425685990c4a) (w 0xab40b4817d04ca 0x1aa402187cf0652 0x168c3fd85bf006e 0x137431187390c5a))) (q (q (w 0x5e00a80030022 0x82400881e1055d 0x2ba00cc0111142 0x18b405f800b001a) (w 0x5ec26e80df11c6 0xe94001801109b2 0x3600d8017027e 0x4400185ed0cb5)) (q (w 0xcc1f6832d066e 0x13640bd80e300aa 0x30403f813f074a 0x9401f801904c6) (w 0x1c7c2df88a10016 0x137431685a30c42 0x25404c80030022 0x5c006807d0036))))) (q (q (q (q (w 0x17b402a865c8033 0x4426c817b01c6 0x5c09f83a50002 0x25404c800b0182) (w 0xc00c801b001a 0x54c50080de8017 0xac434f80af1492 0x168c2df801b00de)) (q (w 0xc00884dd0c5a 0x13640bd82b1031e 0x4426e862d0ff6 0x5c00d83a50006) (w 0x1cc1388630801b 0x2e0058003001a 0x1d541e584fd084d 0x20ac03e83070bf6))) (q (q (w 0x28405986ad01be 0xaf407b82351406 0xe9426c817b040a 0x168c3fd801b002e) (w 0x1374310871f0c5a 0x44000800b0d66 0x2c1fe87890006 0x42006c01b002e)) (q (w 0x1acc00bc00304d6 0x3433c80030002 0x1134001400b8016 0x1a12005c00b0022) (w 0x134363400d802e 0xc02e801b001a 0x6a006c00b058e 0x3400a800b005e)))) (q (q (q (w 0x16c364400d802a 0x81431187390ff6 0x137431685a300ee 0x14a00bc0030022) (w 0x12b402680730652 0x188c39c87fb087e 0x18b42d18077040a 0x5c005801109ba)) (q (w 0xc0008015001a 0xc008844d0036 0x12a006c1f70017 0xc000800b0e06) (w 0x1be438f86c1001a 0x3600184dd0c42 0x1d042fa800b0d6d 0x137431687fb001a))) (q (q (w 0x1134001800b0002 0xd8c001c0110006 0x3602886bc8017 0xfa404381a70b2d) (w 0x144226816b06a2 0x17fc31685890ff6 0x464a286210e3e 0x208200ac0510fc1)) (q (w 0x5ac18a84a10946 0x4b43a8401785ee 0x66156844902d6 0x1274515852b0465) (w 0x7600181368037 0xc02012c0030d31 0xc1b340278006 0xb6001836a8053)))))) (q (q (q (q (q (w 0x113a017c00305b1 0xc37a40318006 0xe600184528067 0x4ca01dc00301b1) (w 0xc04d403f8006 0x11e00180f48087 0x1201ac0030069 0xc0ae40058006)) (q (w 0x13600181468097 0x6fa007c003001d 0xc08b404f8006 0x156001821080a7) (w 0xaa022c0030089 0x133401d40038006 0x162c0c681008057 0x188c3828325099e))) (q (q (w 0xee26e86210e3e 0x180c1348277013d 0x20ca02bc8331076 0xc1bf40338066) (w 0xe11982390946 0x14406380a50b85 0x5ac006405b82d6 0xaac054822280bb)) (q (w 0x11b202fc05102d6 0x21a40b4816507d6 0xe5442f804913b2 0x15dc3fd80a9057a) (w 0x137c310871f0c5a 0x69c01980028093 0x1441a8802307d2 0x18b42c487fb0022)))) (q (q (q (w 0x112426f86230e72 0xf7c35d400382d6 0x1e41b9800e8023 0xec4e487f5065e) (w 0x180c41d851308d2 0x3e27a87050e72 0x14d429881a913b1 0xce01a83c68047)) (q (w 0x1b0201bc0370d89 0x1d34367403b821e 0x1aac01d86cc80d7 0xec16380448077) (w 0xee36686c10ab6 0x7c018806b0cc9 0xc42fb86aa8063 0xc635b83dd0076))) (q (q (w 0x7c01a84d109d1 0x1b0200fc03b004a 0x13440e640318062 0xec01a80310d6e) (w 0xc4002803c8063 0x19aa00fc01f0076 0xea018c01f004e 0xc6018803d8016)) (q (w 0x4c02dc05b0d85 0x1aa401e86690076 0x22f201ec01f0062 0x11c0a08653023a) (w 0x7c02880130d86 0xf400e80050cd2 0x19a200ec0310076 0x294433e800500ea))))) (q (q (q (q (w 0xc401e801d000a 0x195200ec7230d6e 0xc6c18f85b500ca 0x10a433f806713f2) (w 0x6c01780a10166 0xab427984fb11f6 0x18842ff862d0ff6 0x11a4025862b0b92)) (q (w 0x1c35584e302de 0x2342a8401b803a 0x17f4348808104ce 0x106403081131486) (w 0x5bc00d874b0796 0x8c4e1846908d6 0xff41d280090032 0x17fc3118739055a))) (q (q (w 0x1aac27186210e3e 0x19aa00cc01d000e 0x18b42df8019023e 0x7400386ab09c6) (w 0x6621083b50d6e 0x2c0b5800d0cd5 0x1adc00c86cd0066 0x3600e80070d56)) (q (w 0x106c28b85bf01e5 0x22dc19689c30c5a 0xe94031800909be 0x19aa004c0130d9a) (w 0x4c3668009026a 0x1aac156800d0d96 0x1b3c35b801d000e 0x261ef866a800f)))) (q (q (q (w 0x3a003c29f000d 0x18ac2df85c90dbe 0x1374235862d0c46 0xab421083b50c06) (w 0x19ac00586cd000e 0x162006c0450d6e 0x10c029802911c6 0x12c109867f027e)) (q (w 0x372007c01d074a 0x44c02082390086 0x212c43687fb0cfe 0x7840b2862d04f2) (w 0x113402b84dd1066 0xe94366800d001e 0x11433582ad0016 0x3635b8007003a))) (q (q (w 0x6540a0400f8302 0x7241c186550cfe 0x1aac001804d0152 0x1c21083b5001e) (w 0x51433f4003801a 0x2a4024838300aa 0x7436580070a1e 0x34001800f0d56)) (q (w 0xd402e86aa8007 0x943ad80390d96 0x3400186cd0026 0xe39186b7003a) (w 0x1b42003c6cd0042 0x940ee800d8006 0x20e2007c007006a 0x1a44be81630546)))))))) (q (q (q (q (w 0x11c406882f10ada 0x1b4c09083d70de2 0x3c1c380a90022 0xc01380368023) (w 0x17c3394019801e 0xc00986d70016 0xc00386b3001e 0x19ac013805a8037)) (q (w 0x3c1c3800b0026 0x2c332401d800e 0x1aa40038387004e 0x1782005c00f003a) (w 0x3c015866b002a 0x940cf81130ae2 0x1c00d800b07e6 0x2684360400b8d56))) (q (q (w 0x56355800b0d6e 0x22005c00b0d6d 0x4c36886cb0056 0x3c0058015000e) (w 0x2616380038006 0x112002c0050005 0x14400840098012 0x400486c50032)) (q (w 0x1b02000c00f001a 0x13c1d58387004e 0x240068001004a 0x6001800f000a) (w 0x51400b83930d01 0x2a4222803f0d6e 0x4c01c800d005a 0x3c0008009000e)))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h42 h44 h46 h50 h58 h59 h64 h91 h100 h106 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1228 120),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3786⟩,⟨(R u42 Z466 42),Z1521,(R u120 Z2886 120),Z3954⟩,⟨Z722,(R Z1791 u33 33),(R Z3129 u53 53),Z722⟩,⟨Z993,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3496,Z993⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1314 u28 28) u58 58),Z2594,Z3858⟩,⟨Z512,Z1551,(R u57 Z2927 57),Z4047⟩,⟨(R u15 Z784 15),(R (R u36 Z1843 36) u44 44),(R Z3206 u128 128),(R u15 Z784 15)⟩,⟨(R u85 Z1066 85),Z2222,Z3569,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,Z1433,Z2645,Z3880⟩,⟨Z547,Z1588,(R u121 Z2943 121),(R (R Z4133 u50 50) u114 114)⟩,⟨Z817,(R u37 Z1969 37),(R Z3261 u128 128),Z817⟩,⟨(R u85 Z1112 85),Z2370,Z3620,(R u85 Z1112 85)⟩⟩,⟨⟨Z288,(R u85 Z1487 85),(R u120 Z2795 120),Z3922⟩,⟨Z615,Z1653,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z615⟩,⟨(R (R Z934 u81 81) u114 114),(R u120 Z2045 120),Z3341,(R (R Z934 u81 81) u114 114)⟩,⟨Z1187,(R u15 Z2395 15),Z3721,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3810⟩,⟨(R u42 Z474 42),Z1530,(R u120 Z2897 120),Z4017⟩,⟨(R u15 Z730 15),(R (R Z1813 u97 97) u100 100),(R u121 Z3143 121),(R u15 Z730 15)⟩,⟨(R Z1013 u28 28),Z2188,Z3515,(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z91 1),Z1337,Z2613,Z3862⟩,⟨(R u27 (R u15 Z518 15) 27),(R u27 Z1558 27),(R u121 Z2931 121),Z4070⟩,⟨Z788,(R u101 Z1891 101),Z3211,Z788⟩,⟨(R u21 Z1078 21),Z2268,Z3575,(R u21 Z1078 21)⟩⟩,⟨⟨Z155,Z1437,Z2656,Z3885⟩,⟨Z567,Z1608,(R u121 Z2976 121),Z4140⟩,⟨Z821,(R u101 Z1986 101),Z3318,Z821⟩,⟨(R u21 Z1140 21),(R Z2380 u106 106),Z3658,(R u21 Z1140 21)⟩⟩,⟨⟨Z400,Z1504,Z2823,Z3931⟩,⟨Z650,(R Z1657 u128 128),(R Z3100 u128 128),Z650⟩,⟨(R u27 Z944 27),(R u120 Z2057 120),Z3412,(R u27 Z944 27)⟩,⟨(R Z1206 u56 56),(R u15 Z2401 15),Z3739,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1271 121),Z2474,Z3820⟩,⟨(R u42 Z479 42),Z1538,(R u120 Z2908 120),Z4027⟩,⟨(R u15 Z743 15),(R u36 Z1822 36),(R (R (R Z3179 u46 46) u58 58) u64 64),(R u15 Z743 15)⟩,⟨Z1031,(R (R Z2195 u44 44) u59 59),Z3524,Z1031⟩⟩,⟨⟨(R u1 Z104 1),(R u27 Z1353 27),(R Z2619 u59 59),Z3868⟩,⟨(R u27 Z522 27),(R u15 Z1563 15),(R u121 Z2935 121),Z4077⟩,⟨Z793,(R u37 Z1908 37),(R (R Z3233 u59 59) u64 64),Z793⟩,⟨(R u21 Z1085 21),(R Z2299 u46 46),Z3601,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1441 u91 91),(R u120 Z2680 120),Z3903⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1629 u28 28) u64 64),(R u121 Z3028 121),(R (R Z4147 u50 50) u114 114)⟩,⟨Z894,(R u101 Z1998 101),Z3325,Z894⟩,⟨Z1154,(R u15 Z2386 15),Z3707,Z1154⟩⟩,⟨⟨(R u1 Z414 1),Z1512,(R u120 Z2837 120),Z3938⟩,⟨(R (R Z668 u69 69) u79 79),Z1765,(R Z3104 u128 128),(R (R Z668 u69 69) u79 79)⟩,⟨(R Z959 u17 17),(R u57 (R u42 Z2070 42) 57),Z3434,(R Z959 u17 17)⟩,⟨(R u120 Z1217 120),Z2413,Z3760,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1305,(R Z2486 u128 128),Z3830⟩,⟨Z496,Z1542,(R u57 Z2923 57),Z4040⟩,⟨(R u15 Z780 15),(R u36 Z1831 36),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u15 Z780 15)⟩,⟨Z1041,Z2218,Z3547,Z1041⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2641,Z3875⟩,⟨(R u15 Z530 15),(R u27 (R u15 Z1570 15) 27),(R u121 Z2939 121),Z4126⟩,⟨Z797,(R u101 Z1939 101),Z3257,Z797⟩,⟨(R u85 Z1107 85),Z2358,Z3615,(R u85 Z1107 85)⟩⟩,⟨⟨Z181,(R u21 Z1452 21),Z2753,Z3915⟩,⟨Z609,Z1637,Z3052,Z4165⟩,⟨Z920,Z2020,Z3333,Z920⟩,⟨(R u85 Z1166 85),Z2390,Z3715,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z449 65),Z1516,(R u120 Z2841 120),Z3946⟩,⟨(R Z696 u46 46),(R u36 Z1774 36),(R u57 Z3112 57),(R Z696 u46 46)⟩,⟨(R (R Z988 u81 81) u91 91),(R u121 Z2109 121),Z3456,(R (R Z988 u81 81) u91 91)⟩,⟨(R u120 Z1223 120),Z2425,Z3769,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1235,(R (R Z2457 u44 44) u46 46),Z3789⟩,⟨(R u42 Z469 42),Z1524,(R u120 Z2888 120),Z3958⟩,⟨Z723,Z1808,(R u121 Z3132 121),Z723⟩,⟨Z996,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3505,Z996⟩⟩,⟨⟨(R u65 Z69 65),Z1315,Z2598,Z3859⟩,⟨(R u15 Z513 15),Z1553,(R u57 Z2928 57),Z4048⟩,⟨(R u15 Z785 15),(R (R u36 Z1844 36) u44 44),(R Z3207 u128 128),(R u15 Z785 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2255,Z3570,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z149,Z1434,Z2646,Z3881⟩,⟨(R (R Z559 u79 79) u91 91),(R (R Z1600 u79 79) u91 91),(R u121 Z2944 121),Z4134⟩,⟨Z818,(R u37 Z1970 37),(R Z3262 u128 128),Z818⟩,⟨(R u21 Z1130 21),Z2371,Z3644,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1500,Z2799,Z3923⟩,⟨Z616,(R Z1654 u128 128),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z616⟩,⟨Z936,Z2046,Z3352,Z936⟩,⟨Z1193,(R u15 Z2398 15),Z3722,Z1193⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 (R u27 Z1248 27) 57),Z2462,Z3813⟩,⟨(R u42 Z475 42),Z1533,(R u120 Z2898 120),Z4019⟩,⟨(R u15 Z731 15),(R (R Z1814 u97 97) u100 100),(R u121 Z3144 121),(R u15 Z731 15)⟩,⟨(R Z1014 u28 28),(R (R Z2191 u44 44) u59 59),Z3517,(R Z1014 u28 28)⟩⟩,⟨⟨(R u1 Z92 1),Z1338,(R Z2615 u59 59),Z3863⟩,⟨(R u15 Z519 15),(R u27 (R u15 Z1559 15) 27),(R u121 Z2932 121),(R (R Z4071 u50 50) u114 114)⟩,⟨Z789,(R u101 Z1895 101),Z3226,Z789⟩,⟨(R u21 Z1080 21),(R (R Z2271 u100 100) u106 106),Z3578,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z156 36),Z1438,(R u36 Z2657 36),Z3896⟩,⟨(R Z587 u44 44),Z1620,(R u121 Z2979 121),(R (R Z4141 u50 50) u114 114)⟩,⟨Z822,(R u101 Z1987 101),Z3319,Z822⟩,⟨(R u21 Z1141 21),Z2382,Z3665,(R u21 Z1141 21)⟩⟩,⟨⟨Z405,Z1506,Z2824,(R (R Z3932 u50 50) u114 114)⟩,⟨Z651,(R Z1658 u128 128),(R Z3101 u128 128),Z651⟩,⟨(R u27 Z945 27),(R Z2059 u100 100),Z3415,(R u27 Z945 27)⟩,⟨Z1213,(R u15 Z2402 15),Z3756,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1282 u81 81) u91 91),(R Z2482 u128 128),Z3821⟩,⟨Z480,Z1539,(R (R u120 Z2909 120) u128 128),Z4031⟩,⟨Z777,(R u36 Z1824 36),(R (R Z3180 u58 58) u64 64),Z777⟩,⟨Z1036,Z2198,Z3525,Z1036⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2630,Z3871⟩,⟨(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z1565 15) 27),(R u121 Z2936 121),Z4078⟩,⟨Z794,(R u37 Z1911 37),(R (R Z3234 u59 59) u64 64),Z794⟩,⟨(R u21 Z1086 21),(R u101 Z2304 101),Z3602,(R u21 Z1086 21)⟩⟩,⟨⟨Z162,(R Z1442 u91 91),Z2682,Z3909⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),(R u121 Z3036 121),Z4151⟩,⟨Z897,Z2009,Z3327,Z897⟩,⟨(R u85 Z1156 85),Z2387,Z3708,(R u85 Z1156 85)⟩⟩,⟨⟨Z429,Z1513,(R u120 Z2838 120),Z3939⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1770 36),Z3105,(R (R Z670 u69 69) u79 79)⟩,⟨Z969,(R u57 (R u42 Z2074 42) 57),Z3436,Z969⟩,⟨Z1219,Z2414,Z3762,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1310 u28 28) u58 58),(R Z2487 u128 128),Z3833⟩,⟨Z497,Z1544,(R u57 Z2924 57),Z4041⟩,⟨(R u15 Z781 15),(R (R u36 Z1839 36) u44 44),Z3192,(R u15 Z781 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2219,Z3563,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u27 Z1367 27) u59 59),Z2642,Z3876⟩,⟨(R u27 (R u15 Z531 15) 27),(R u27 Z1571 27),(R u121 Z2940 121),Z4130⟩,⟨Z814,(R u101 Z1941 101),(R Z3258 u128 128),Z814⟩,⟨(R u85 Z1108 85),Z2359,Z3616,(R u85 Z1108 85)⟩⟩,⟨⟨Z184,(R u21 Z1456 21),(R (R (R Z2776 u50 50) u53 53) u56 56),Z3916⟩,⟨Z612,Z1638,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4166⟩,⟨Z923,(R u36 Z2022 36),Z3335,Z923⟩,⟨(R u85 Z1167 85),(R u15 Z2391 15),Z3716,(R u85 Z1167 85)⟩⟩,⟨⟨Z455,Z1517,(R u120 Z2842 120),Z3951⟩,⟨(R Z697 u46 46),(R u36 Z1775 36),(R u57 Z3117 57),(R Z697 u46 46)⟩,⟨Z989,(R (R Z2112 u97 97) u106 106),Z3488,Z989⟩,⟨Z1225,(R Z2430 u79 79),Z3773,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3791⟩,⟨Z471,Z1527,(R u120 Z2889 120),Z3959⟩,⟨(R u15 Z725 15),Z1809,(R u121 Z3137 121),(R u15 Z725 15)⟩,⟨Z1005,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3510,Z1005⟩⟩,⟨⟨Z88,Z1335,Z2604,Z3860⟩,⟨(R u27 Z515 27),(R u27 Z1554 27),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4049⟩,⟨(R u15 Z786 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3208 u128 128),(R u15 Z786 15)⟩,⟨Z1076,Z2256,Z3572,Z1076⟩⟩,⟨⟨(R u36 Z150 36),Z1435,Z2647,Z3882⟩,⟨(R (R Z564 u79 79) u91 91),(R (R Z1605 u79 79) u91 91),(R u121 Z2945 121),Z4138⟩,⟨Z819,(R u37 Z1972 37),Z3263,Z819⟩,⟨(R u21 Z1131 21),Z2375,Z3653,(R u21 Z1131 21)⟩⟩,⟨⟨Z372,Z1501,(R (R Z2804 u114 114) u117 117),Z3925⟩,⟨Z617,(R Z1655 u128 128),Z3098,Z617⟩,⟨(R u27 Z941 27),(R u120 Z2051 120),Z3375,(R u27 Z941 27)⟩,⟨Z1199,Z2399,Z3724,Z1199⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u27 Z1251 27) 57),Z2466,Z3816⟩,⟨(R u42 Z477 42),Z1536,(R (R u120 Z2906 120) u128 128),Z4025⟩,⟨(R u15 Z734 15),(R u36 Z1819 36),(R u121 Z3150 121),(R u15 Z734 15)⟩,⟨(R Z1015 u28 28),(R (R Z2193 u44 44) u59 59),Z3521,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),Z1339,(R Z2616 u59 59),Z3864⟩,⟨(R u27 Z520 27),(R u27 Z1560 27),(R u121 Z2933 121),Z4072⟩,⟨Z790,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3227,Z790⟩,⟨(R u21 Z1081 21),(R (R Z2273 u100 100) u106 106),Z3579,(R u21 Z1081 21)⟩⟩,⟨⟨Z158,Z1439,(R u36 Z2667 36),Z3900⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1627 u28 28),(R u121 Z3026 121),(R (R Z4145 u50 50) u114 114)⟩,⟨Z823,(R u101 Z1995 101),Z3321,Z823⟩,⟨(R u21 Z1143 21),Z2383,Z3668,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z408 1),Z1507,(R (R Z2829 u53 53) u56 56),Z3933⟩,⟨Z654,(R u42 (R u36 Z1723 36) 42),Z3102,Z654⟩,⟨(R u27 Z954 27),Z2064,Z3432,(R u27 Z954 27)⟩,⟨(R u120 Z1215 120),Z2409,Z3758,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1288,(R Z2484 u128 128),Z3823⟩,⟨Z486,Z1540,(R (R u120 Z2910 120) u128 128),Z4033⟩,⟨(R u15 Z778 15),(R u36 Z1825 36),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u15 Z778 15)⟩,⟨Z1037,Z2201,Z3540,Z1037⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2636,Z3873⟩,⟨(R u27 Z528 27),(R u27 Z1566 27),(R u121 Z2937 121),Z4124⟩,⟨Z795,(R u101 Z1933 101),(R (R Z3236 u59 59) u64 64),Z795⟩,⟨(R u85 Z1103 85),(R u101 Z2313 101),Z3613,(R u85 Z1103 85)⟩⟩,⟨⟨Z172,(R Z1445 u91 91),(R u120 Z2691 120),(R (R Z3910 u50 50) u114 114)⟩,⟨Z597,(R (R Z1632 u28 28) u64 64),(R u121 Z3037 121),Z4152⟩,⟨(R (R Z906 u17 17) u50 50),Z2011,Z3328,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1157 85),Z2388,Z3710,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1514,(R u120 Z2839 120),Z3943⟩,⟨Z677,(R u36 Z1771 36),(R u57 Z3106 57),Z677⟩,⟨Z972,(R u121 Z2102 121),Z3437,Z972⟩,⟨(R u120 Z1221 120),Z2416,Z3763,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1311 u28 28) u58 58),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3835⟩,⟨Z499,Z1545,(R u57 Z2925 57),(R (R Z4042 u50 50) u114 114)⟩,⟨(R u15 Z782 15),(R (R u36 Z1840 36) u44 44),Z3204,(R u15 Z782 15)⟩,⟨(R u85 Z1060 85),Z2220,Z3564,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1431,Z2643,Z3878⟩,⟨(R u27 Z532 27),(R u27 (R u15 Z1572 15) 27),(R u121 Z2941 121),Z4131⟩,⟨Z815,Z1958,(R Z3259 u128 128),Z815⟩,⟨(R u85 Z1109 85),Z2365,Z3618,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1475 85),(R u120 Z2793 120),Z3917⟩,⟨Z613,Z1644,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4167⟩,⟨Z926,Z2026,Z3337,Z926⟩,⟨(R u85 Z1170 85),(R u15 Z2392 15),Z3718,(R u85 Z1170 85)⟩⟩,⟨⟨Z459,Z1518,Z2849,Z3952⟩,⟨Z700,Z1782,(R u57 Z3118 57),Z700⟩,⟨Z990,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3491,Z990⟩,⟨(R u120 Z1226 120),Z2435,Z3774,(R u120 Z1226 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),(R (R Z2460 u44 44) u64 64),Z3792⟩,⟨(R u42 Z472 42),Z1529,(R u120 Z2892 120),Z3960⟩,⟨(R u15 Z727 15),Z1811,(R u121 Z3138 121),(R u15 Z727 15)⟩,⟨(R Z1011 u28 28),Z2170,Z3512,(R Z1011 u28 28)⟩⟩,⟨⟨(R u1 Z90 1),Z1336,Z2607,Z3861⟩,⟨Z516,Z1557,(R u121 Z2930 121),Z4069⟩,⟨(R u15 Z787 15),(R u101 Z1889 101),(R Z3210 u128 128),(R u15 Z787 15)⟩,⟨(R u21 Z1077 21),Z2259,Z3574,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z151 36),Z1436,(R u36 Z2655 36),Z3883⟩,⟨Z565,Z1606,(R u121 Z2973 121),Z4139⟩,⟨Z820,(R u101 Z1985 101),Z3317,Z820⟩,⟨(R u21 Z1133 21),(R Z2377 u106 106),Z3654,(R u21 Z1133 21)⟩⟩,⟨⟨Z397,Z1503,Z2806,Z3930⟩,⟨(R u15 Z621 15),(R Z1656 u128 128),(R Z3099 u128 128),(R u15 Z621 15)⟩,⟨Z943,(R u120 Z2053 120),Z3403,Z943⟩,⟨(R Z1205 u56 56),(R u15 Z2400 15),Z3735,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1268 121),Z2468,Z3817⟩,⟨(R u42 Z478 42),Z1537,(R (R u120 Z2907 120) u128 128),(R (R Z4026 u50 50) u114 114)⟩,⟨(R u15 Z736 15),(R u36 Z1821 36),Z3158,(R u15 Z736 15)⟩,⟨Z1020,(R (R Z2194 u44 44) u59 59),Z3522,Z1020⟩⟩,⟨⟨(R u1 Z103 1),Z1340,(R Z2618 u59 59),Z3866⟩,⟨Z521,Z1562,(R u121 Z2934 121),Z4076⟩,⟨Z791,(R u37 Z1906 37),(R (R Z3232 u59 59) u64 64),Z791⟩,⟨(R u21 Z1083 21),(R (R Z2275 u100 100) u106 106),Z3598,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1440,(R u120 Z2678 120),Z3901⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1628 u28 28) u64 64),(R u121 Z3027 121),(R (R Z4146 u50 50) u114 114)⟩,⟨(R Z824 u79 79),(R u101 Z1996 101),Z3322,(R Z824 u79 79)⟩,⟨(R u21 Z1144 21),Z2385,Z3670,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z411 1),Z1511,(R (R Z2830 u53 53) u56 56),Z3937⟩,⟨(R (R Z665 u69 69) u79 79),(R u42 (R u36 Z1727 36) 42),(R Z3103 u128 128),(R (R Z665 u69 69) u79 79)⟩,⟨(R u27 Z956 27),(R u57 (R u42 Z2067 42) 57),Z3433,(R u27 Z956 27)⟩,⟨Z1216,Z2411,Z3759,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1294,(R Z2485 u128 128),Z3825⟩,⟨Z488,Z1541,(R (R u120 Z2911 120) u128 128),Z4035⟩,⟨(R u15 Z779 15),(R u36 Z1830 36),(R (R Z3183 u46 46) u58 58),(R u15 Z779 15)⟩,⟨Z1040,Z2217,Z3545,Z1040⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2639,Z3874⟩,⟨(R u27 (R u15 Z529 15) 27),(R u15 Z1569 15),(R u121 Z2938 121),(R (R Z4125 u50 50) u114 114)⟩,⟨Z796,(R u101 Z1934 101),(R Z3237 u59 59),Z796⟩,⟨(R u85 Z1106 85),Z2325,Z3614,(R u85 Z1106 85)⟩⟩,⟨⟨Z175,(R u21 Z1449 21),(R (R Z2697 u100 100) u114 114),Z3911⟩,⟨Z604,Z1635,(R u121 Z3039 121),Z4153⟩,⟨(R (R Z908 u17 17) u50 50),(R u36 Z2016 36),Z3331,(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1159 85),(R u15 Z2389 15),Z3713,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z443 65),Z1515,(R u120 Z2840 120),Z3944⟩,⟨(R Z694 u46 46),(R u36 Z1773 36),(R u57 Z3111 57),(R Z694 u46 46)⟩,⟨(R (R Z983 u81 81) u91 91),(R u121 Z2106 121),Z3439,(R (R Z983 u81 81) u91 91)⟩,⟨Z1222,Z2420,Z3764,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1312 u28 28) u58 58),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3854⟩,⟨(R Z507 u106 106),Z1546,(R u57 Z2926 57),Z4043⟩,⟨(R u15 Z783 15),(R (R u36 Z1842 36) u44 44),(R Z3205 u128 128),(R u15 Z783 15)⟩,⟨(R u85 Z1062 85),Z2221,Z3566,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1432,Z2644,Z3879⟩,⟨Z542,Z1583,(R u121 Z2942 121),Z4132⟩,⟨Z816,(R u37 Z1960 37),(R Z3260 u128 128),Z816⟩,⟨(R u85 Z1111 85),Z2369,Z3619,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1481 85),(R u120 Z2794 120),Z3918⟩,⟨Z614,Z1649,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z614⟩,⟨(R (R Z932 u81 81) u114 114),(R u36 Z2029 36),Z3339,(R (R Z932 u81 81) u114 114)⟩,⟨Z1182,Z2394,Z3719,Z1182⟩⟩,⟨⟨(R u42 Z463 42),Z1519,Z2850,(R (R Z3953 u50 50) u114 114)⟩,⟨Z721,Z1785,(R u57 Z3124 57),Z721⟩,⟨Z992,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3495,Z992⟩,⟨(R u120 Z1227 120),Z2444,Z3784,(R u120 Z1227 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
