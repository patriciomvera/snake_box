import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2744066 : Store4 := (node (node (node (node (node (lf 57349) (lf 46734412161093) (lf 15638241449) (lf 57349)) (node (lf 113261375774854) (lf 5436448837) (lf 8389615707) (lf 113261375774854)) (node (lf 1253401) (lf 121510330671253) (lf 3342673) (lf 1253401)) (node (lf 128105521160357) (lf 6376054863) (lf 136354877866086) (lf 128105521160357))) (node (node (lf 13221568645) (lf 954875284611965060) (lf 16980484269) (lf 13221568645)) (node (lf 46730922074131) (lf 7449747535) (lf 17249050849) (lf 46730922074131)) (node (lf 828750302635262088) (lf 1108007568553853078) (lf 3342703) (lf 828750302635262088)) (node (lf 11745419407) (lf 9445746397716005126304) (lf 11745419407) (lf 11745419407))) (node (node (lf 11208351879) (lf 127008023060679) (lf 140753462165712) (lf 11208351879)) (node (lf 117108525670547) (lf 53331750395977) (lf 3293461) (lf 117108525670547)) (node (lf 29139809902597) (lf 53332555767885) (lf 126454038577176) (lf 29139809902597)) (node (lf 101716973740197) (lf 130307766132933) (lf 101716973740197) (lf 101716973740197))) (node (node (lf 84122371432583) (lf 114912455614661) (lf 1859795) (lf 84122371432583)) (node (lf 1677910035) (lf 6107603027) (lf 3227973) (lf 1677910035)) (node (lf 56627600613383) (lf 123709890928845) (lf 117661166649416) (lf 56627600613383)) (node (lf 101716906541208) (lf 8781695141208057757862) (lf 101716906541208) (lf 101716906541208)))) (node (node (node (lf 1204357) (lf 55530236715013) (lf 16712016073) (lf 1204357)) (node (lf 936836693155233928) (lf 7315497029) (lf 138555311210682) (lf 936836693155233928)) (node (lf 1677901844) (lf 990909030104334484) (lf 3318163) (lf 1677901844)) (node (lf 1044936279962452104) (lf 1843297) (lf 2064508) (lf 1044936279962452104))) (node (node (lf 13221666949) (lf 47834058006599) (lf 16040911055) (lf 13221666949)) (node (lf 29139004497941) (lf 14027448519) (lf 3187075) (lf 29139004497941)) (node (lf 119859250946194) (lf 8255168603) (lf 85771570872336) (lf 119859250946194)) (node (lf 3154452497) (lf 194620404039779) (lf 3154452497) (lf 3154452497))) (node (node (lf 7305658333200028598407) (lf 118211393151111) (lf 1007667) (lf 7305658333200028598407)) (node (lf 117108525703317) (lf 123709085573321) (lf 3211559) (lf 117108525703317)) (node (lf 99517145063557) (lf 53332555702301) (lf 109961632350236) (lf 99517145063557)) (node (lf 828761849185206420) (lf 1062977070778040484) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 84122371432581) (lf 1044949476249747652) (lf 16712130791) (lf 84122371432581)) (node (lf 5838675991) (lf 14698586323) (lf 3227975) (lf 5838675991)) (node (lf 127005338443943) (lf 139103322218653) (lf 123159530176596) (lf 127005338443943)) (node (lf 1007675) (lf 15638257893) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1409359877) (lf 11953940561512800755716) (lf 1941613) (lf 1409359877)) (node (lf 3422724115) (lf 15906513101) (lf 68727664902236) (lf 3422724115)) (node (lf 101715094462613) (lf 47834259308566) (lf 3195245) (lf 101715094462613)) (node (lf 1532079) (lf 6510329936) (lf 1532079) (lf 1532079))) (node (node (lf 2617319431) (lf 56630687948871) (lf 17248936173) (lf 2617319431)) (node (lf 46731190509573) (lf 16040714439) (lf 3260675) (lf 46731190509573)) (node (lf 990879889489035404) (lf 14967070931) (lf 85772107743256) (lf 990879889489035404)) (node (lf 1466419) (lf 55531981545509) (lf 1466419) (lf 1466419))) (node (node (lf 40134925950983) (lf 1035945575865442438) (lf 67076786634802) (lf 40134925950983)) (node (lf 99516339626117) (lf 123709085556937) (lf 3260715) (lf 99516339626117)) (node (lf 810742502202318980) (lf 68725718556701) (lf 136349911810076) (lf 810742502202318980)) (node (lf 409638) (lf 60480052543558) (lf 409638) (lf 409638))) (node (node (lf 92919001391241) (lf 1044949476249747592) (lf 136905775456441) (lf 92919001391241)) (node (lf 188435) (lf 1744981) (lf 3195211) (lf 188435)) (node (lf 1384489) (lf 9298167940976811278492) (lf 123159664394326) (lf 1384489)) (node (lf 3959857181) (lf 16712016103) (lf 3959857181) (lf 3959857181)))) (node (node (node (lf 4630814725) (lf 117111478853765) (lf 16980484325) (lf 4630814725)) (node (lf 7748434236364146507923) (lf 15906611405) (lf 139105000063196) (lf 7748434236364146507923)) (node (lf 720660063086346376) (lf 1108007568553951430) (lf 3211631) (lf 720660063086346376)) (node (lf 1433647) (lf 141302345474209) (lf 1433647) (lf 1433647))) (node (node (lf 10134560903) (lf 12027736550504854511622) (lf 1153052362330144976) (lf 10134560903)) (node (lf 86321931657363) (lf 8781650092566125265038) (lf 3178761) (lf 86321931657363)) (node (lf 123705863905425) (lf 68725987057755) (lf 116558433779736) (lf 123705863905425)) (node (lf 12550840499) (lf 55531914428452) (lf 12550840499) (lf 12550840499))) (node (node (lf 22541666230281) (lf 43985364631620) (lf 2023603) (lf 22541666230281)) (node (lf 6641530511650192507012) (lf 14027399313) (lf 3277117) (lf 6641530511650192507012)) (node (lf 1368103) (lf 139103322218715) (lf 1376296) (lf 1368103)) (node (lf 101716973658265) (lf 127008828350631) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 112710479126669) (lf 1695949) (lf 140754200477880) (lf 112710479126669)) (node (lf 5838659591) (lf 50583239802900) (lf 3342667) (lf 5838659591)) (node (lf 22542538801160) (lf 53332690001999) (lf 1835104) (lf 22542538801160)) (node (lf 1024029) (lf 136904835915945) (lf 1024029) (lf 1024029))))) (node (node (node (node (lf 155655) (lf 55530505183301) (lf 136904835899593) (lf 155655)) (node (lf 114908697043081) (lf 6241787981) (lf 8389615675) (lf 114908697043081)) (node (lf 13745439023113) (lf 120960574963908) (lf 3244381) (lf 13745439023113)) (node (lf 1044936279962468516) (lf 123710025195735) (lf 1884262) (lf 1044936279962468516))) (node (node (lf 11074117765) (lf 1026932878649892996) (lf 1135037413527748780) (lf 11074117765)) (node (lf 46731190509587) (lf 6375989319) (lf 17249018081) (lf 46731190509587)) (node (lf 120407060603027) (lf 1794139) (lf 3252619) (lf 120407060603027)) (node (lf 16040452263) (lf 1153045214564843680) (lf 16040452263) (lf 16040452263))) (node (node (lf 11208417415) (lf 118210990497927) (lf 140753327947984) (lf 11208417415)) (node (lf 117110136283283) (lf 53331750363153) (lf 3326229) (lf 117110136283283)) (node (lf 55528088969221) (lf 68725987057749) (lf 136349643374616) (lf 55528088969221)) (node (lf 101716973625493) (lf 128108474179749) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 92919001325703) (lf 110514274869385) (lf 1859763) (lf 92919001325703)) (node (lf 47830433718291) (lf 5704933395) (lf 3293509) (lf 47830433718291)) (node (lf 6912598055) (lf 139103322218709) (lf 138551887888456) (lf 6912598055)) (node (lf 136351858458792) (lf 9076843046387410583718) (lf 136351858458792) (lf 136351858458792)))) (node (node (node (lf 1204359) (lf 55531042086981) (lf 16712016041) (lf 1204359)) (node (lf 936836693155217544) (lf 7315628109) (lf 2072701) (lf 936836693155217544)) (node (lf 13745371906056) (lf 120960574849172) (lf 3228003) (lf 13745371906056)) (node (lf 19998916654) (lf 53332690051153) (lf 19998916654) (lf 19998916654))) (node (node (lf 13221798021) (lf 56630687899719) (lf 16040911023) (lf 13221798021)) (node (lf 46731190542357) (lf 14966989007) (lf 3195139) (lf 46731190542357)) (node (lf 6241361941) (lf 14967087323) (lf 123154966773776) (lf 6241361941)) (node (lf 385041) (lf 15504023779) (lf 385041) (lf 385041))) (node (node (lf 1122313) (lf 127008023044231) (lf 811091) (lf 1122313)) (node (lf 99516071190661) (lf 14027448521) (lf 3309863) (lf 99516071190661)) (node (lf 125906229469349) (lf 68725987057693) (lf 116558702215196) (lf 125906229469349)) (node (lf 99517749035156) (lf 1044961022799544484) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 92919001325701) (lf 936859236700815496) (lf 16712130775) (lf 92919001325701)) (node (lf 1677910023) (lf 14295916691) (lf 3293511) (lf 1677910023)) (node (lf 127004935774343) (lf 139103053717709) (lf 125358553464916) (lf 127004935774343)) (node (lf 483381) (lf 136904835916005) (lf 483381) (lf 483381)))) (node (node (node (lf 4630585349) (lf 117111747322053) (lf 68726792429645) (lf 4630585349)) (node (lf 5570207763) (lf 14832738501) (lf 1153060609606910172) (lf 5570207763)) (node (lf 101715631349911) (lf 51682885550102) (lf 3244397) (lf 101715631349911)) (node (lf 12483674284) (lf 6510313552) (lf 12483674284) (lf 12483674284))) (node (node (lf 4764803079) (lf 56630687883271) (lf 17248936169) (lf 4764803079)) (node (lf 46732801122309) (lf 16040845519) (lf 3293443) (lf 46732801122309)) (node (lf 88521223381137) (lf 9224371956933029675162) (lf 92369177608216) (lf 88521223381137)) (node (lf 434227) (lf 59930162274341) (lf 434227) (lf 434227))) (node (node (lf 22541666164741) (lf 1646665) (lf 2056439) (lf 22541666164741)) (node (lf 117108525670533) (lf 14027432137) (lf 3309867) (lf 117108525670533)) (node (lf 1026915284316102788) (lf 105181121531399715726917660) (lf 1277980) (lf 1026915284316102788)) (node (lf 409622) (lf 60480052543526) (lf 409622) (lf 409622))) (node (node (lf 110511187435657) (lf 1044949476249731208) (lf 141303956185273) (lf 110511187435657)) (node (lf 5838659603) (lf 51132995624981) (lf 3244363) (lf 5838659603)) (node (lf 2751782949) (lf 1826911) (lf 125358687682646) (lf 2751782949)) (node (lf 8389091381) (lf 15638257865) (lf 8389091381) (lf 8389091381)))) (node (node (node (lf 9463472261) (lf 125907571875973) (lf 15906676941) (lf 9463472261)) (node (lf 1220629) (lf 1695823) (lf 140754468831452) (lf 1220629)) (node (lf 828750302635278484) (lf 999917328870719638) (lf 3244399) (lf 828750302635278484)) (node (lf 385063) (lf 1153045214564942032) (lf 385063) (lf 385063))) (node (node (lf 11208302727) (lf 118211393167559) (lf 140753462198504) (lf 11208302727)) (node (lf 99516071190675) (lf 1712209) (lf 3178773) (lf 99516071190675)) (node (lf 88521156264080) (lf 53332555816989) (lf 117657945423896) (lf 88521156264080)) (node (lf 12148170899) (lf 486444291670442020) (lf 12148170899) (lf 12148170899))) (node (node (lf 40133852274697) (lf 40136872591368) (lf 2056419) (lf 40133852274697)) (node (lf 7822230220957683957892) (lf 15101206673) (lf 3350935) (lf 7822230220957683957892)) (node (lf 3154452519) (lf 139103053766869) (lf 138550545711156) (lf 3154452519)) (node (lf 136901614280873) (lf 131407143297191) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 918828892453707908) (lf 1794253) (lf 136905708339384) (lf 918828892453707908)) (node (lf 118207768879251) (lf 46734747664404) (lf 3178833) (lf 118207768879251)) (node (lf 92919941079177) (lf 6510338135) (lf 126459138850916) (lf 92919941079177)) (node (lf 8389042205) (lf 128108608430249) (lf 8389042205) (lf 8389042205))))) (node (node (node (node (lf 141838207991812) (lf 55531042054213) (lf 136904835899561) (lf 141838207991812)) (node (lf 936828446616682632) (lf 7315529805) (lf 16980599003) (lf 936828446616682632)) (node (lf 13745371906056) (lf 120960574963860) (lf 3277149) (lf 13745371906056)) (node (lf 1044928033423917192) (lf 123710025162959) (lf 138555109113976) (lf 1044928033423917192))) (node (node (lf 13221601413) (lf 1026937276964839556) (lf 1957999) (lf 13221601413)) (node (lf 46732801122323) (lf 7449731143) (lf 141304157634784) (lf 46732801122323)) (node (lf 102265051635858) (lf 6376104027) (lf 3187075) (lf 102265051635858)) (node (lf 16040452239) (lf 1153045214430625952) (lf 16040452239) (lf 16040452239))) (node (node (lf 13355901063) (lf 127007083520135) (lf 1007715) (lf 13355901063)) (node (lf 86321931657349) (lf 12396576851988690042896) (lf 3178789) (lf 86321931657349)) (node (lf 1315079681179164676) (lf 53332555767837) (lf 138548666662936) (lf 1315079681179164676)) (node (lf 101167217918116) (lf 130307497435301) (lf 101167217918116) (lf 101167217918116))) (node (node (lf 110511187370119) (lf 114912455614601) (lf 1728691) (lf 110511187370119)) (node (lf 1677910023) (lf 5839151123) (lf 3342661) (lf 1677910023)) (node (lf 6912532487) (lf 123709890928797) (lf 1638472) (lf 6912532487)) (node (lf 136351858360472) (lf 9076870068535266164902) (lf 136351858360472) (lf 136351858360472)))) (node (node (node (lf 9798992004) (lf 55531042021381) (lf 15638012073) (lf 9798992004)) (node (lf 1204243) (lf 14027432133) (lf 8389615709) (lf 1204243)) (node (lf 1677901832) (lf 1761367) (lf 3309923) (lf 1677901832)) (node (lf 1433773) (lf 53332622934096) (lf 1433773) (lf 1433773))) (node (node (lf 1105927) (lf 47833655336967) (lf 16040714415) (lf 1105927)) (node (lf 46730922074117) (lf 16040730831) (lf 3227907) (lf 46730922074117)) (node (lf 88521223397525) (lf 16846135515) (lf 126453501706256) (lf 88521223397525)) (node (lf 335889) (lf 1876069) (lf 335889) (lf 335889))) (node (node (lf 22541666164743) (lf 963883583378350214) (lf 811059) (lf 22541666164743)) (node (lf 117108257235077) (lf 15101206735) (lf 3195179) (lf 117108257235077)) (node (lf 125906229502117) (lf 68725718556749) (lf 117658213859356) (lf 125906229502117)) (node (lf 101167217803412) (lf 1062977070777794724) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 110511187370117) (lf 8560226109437932765320) (lf 16577781975) (lf 110511187370117)) (node (lf 47830433718279) (lf 14698602707) (lf 3342663) (lf 47830433718279)) (node (lf 95668787273862) (lf 121510330736797) (lf 138552693194836) (lf 95668787273862)) (node (lf 483357) (lf 128108608659657) (lf 483357) (lf 483357)))) (node (node (node (lf 2483200005) (lf 125907840344261) (lf 200118431940684) (lf 2483200005)) (node (lf 10134659219) (lf 15906480325) (lf 140754468946156) (lf 10134659219)) (node (lf 101715094462601) (lf 135804653068487) (lf 3309933) (lf 101715094462601)) (node (lf 11611185293) (lf 123710025212065) (lf 11611185293) (lf 11611185293))) (node (node (lf 2617434119) (lf 12027664488512367419398) (lf 17248936145) (lf 2617434119)) (node (lf 83417800140907063963435012) (lf 14966972559) (lf 3326211) (lf 83417800140907063963435012)) (node (lf 123705863938201) (lf 1810525) (lf 98966247473176) (lf 123705863938201)) (node (lf 483379) (lf 59380406698052) (lf 483379) (lf 483379))) (node (node (lf 40133852209157) (lf 40136939708425) (lf 2023651) (lf 40133852209157)) (node (lf 117110136348821) (lf 15101206733) (lf 3326251) (lf 117110136348821)) (node (lf 1026919682362613892) (lf 105181121517887267174711324) (lf 123156577386536) (lf 1026919682362613892)) (node (lf 3355754518) (lf 56631426072614) (lf 3355754518) (lf 3355754518))) (node (node (lf 110512261243017) (lf 745551) (lf 140754200477928) (lf 110512261243017)) (node (lf 188423) (lf 51132995510293) (lf 3260747) (lf 188423)) (node (lf 2751782921) (lf 53332690034775) (lf 1753174) (lf 2751782921)) (node (lf 434205) (lf 15638257833) (lf 434205) (lf 434205)))) (node (node (node (lf 10000343173) (lf 125908377247941) (lf 15906676909) (lf 10000343173)) (node (lf 15944596496403) (lf 5436465223) (lf 17249050873) (lf 15944596496403)) (node (lf 828746454143238280) (lf 1108007568553951382) (lf 3285391) (lf 828746454143238280)) (node (lf 909359) (lf 1013431976714698912) (lf 909359) (lf 909359))) (node (node (lf 13355786375) (lf 127007486189767) (lf 130857723298000) (lf 13355786375)) (node (lf 117108257235091) (lf 53331750412361) (lf 3195157) (lf 117108257235091)) (node (lf 123156108116112) (lf 68725718605909) (lf 123155503644696) (lf 123156108116112)) (node (lf 1482805) (lf 59380406452260) (lf 1482805) (lf 1482805))) (node (node (lf 40134926082057) (lf 43985364631560) (lf 2056403) (lf 40134926082057)) (node (lf 1237015) (lf 1728595) (lf 3178821) (lf 1237015)) (node (lf 2751782919) (lf 121510733455517) (lf 1474612) (lf 2751782919)) (node (lf 136901614280857) (lf 9076870068535266394310) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 113809185431687) (lf 1794255) (lf 140754200363192) (lf 113809185431687)) (node (lf 118207768879239) (lf 50583239688212) (lf 3211601) (lf 118207768879239)) (node (lf 101716168335497) (lf 6510338127) (lf 138553766936676) (lf 101716168335497)) (node (lf 1423205655862738972) (lf 16712016101) (lf 1423205655862738972) (lf 1423205655862738972))))) (node (node (node (node (lf 1106053) (lf 46734143692805) (lf 128108474212521) (lf 1106053)) (node (lf 936836693155233932) (lf 6241755205) (lf 16980598971) (lf 936836693155233932)) (node (lf 13745371906056) (lf 117112082825364) (lf 3293533) (lf 13745371906056)) (node (lf 1044936279962468488) (lf 123160269373646) (lf 2031736) (lf 1044936279962468488))) (node (node (lf 11074183301) (lf 1630279) (lf 201218077605934) (lf 11074183301)) (node (lf 15944596496389) (lf 7449862223) (lf 3162371) (lf 15944596496389)) (node (lf 119859250954395) (lf 6376087635) (lf 3219847) (lf 119859250954395)) (node (lf 385065) (lf 6913040483) (lf 385065) (lf 385065))) (node (node (lf 13356032135) (lf 127008023109831) (lf 1007699) (lf 13356032135)) (node (lf 99516339658901) (lf 12396644407632502292496) (lf 3309861) (lf 99516339658901)) (node (lf 1315106070263537668) (lf 68725987057741) (lf 1245208) (lf 1315106070263537668)) (node (lf 101167217918100) (lf 1062977070778040516) (lf 101167217918100) (lf 101167217918100))) (node (node (lf 110512261111943) (lf 114912455598217) (lf 1126035161941164210) (lf 110512261111943)) (node (lf 204823) (lf 14430150867) (lf 3162439) (lf 204823)) (node (lf 10847144907794660253702) (lf 139103322218701) (lf 117661971955796) (lf 10847144907794660253702)) (node (lf 483379) (lf 9076870067985174806694) (lf 483379) (lf 483379)))) (node (node (node (lf 1089541) (lf 11953868503918762827780) (lf 136904835670185) (lf 1089541)) (node (lf 1543675923) (lf 14832771277) (lf 8389501021) (lf 1543675923)) (node (lf 1677885448) (lf 51682885648406) (lf 3178861) (lf 1677885448)) (node (lf 1532077) (lf 6510329948) (lf 1532077) (lf 1532077))) (node (node (lf 1543577607) (lf 56629748359175) (lf 131407076245678) (lf 1543577607)) (node (lf 46732801155093) (lf 14966972615) (lf 3252619) (lf 46732801155093)) (node (lf 990878240020267148) (lf 14832853147) (lf 1179664) (lf 990878240020267148)) (node (lf 167128854757392) (lf 59930162520133) (lf 167128854757392) (lf 167128854757392))) (node (node (lf 40133852209159) (lf 1035941177416278150) (lf 679987) (lf 40133852209159)) (node (lf 117110136316053) (lf 123709085573265) (lf 3244331) (lf 117110136316053)) (node (lf 125906229436549) (lf 51132995575837) (lf 123155772080156) (lf 125906229436549)) (node (lf 3422871575) (lf 1892455) (lf 3422871575) (lf 3422871575))) (node (node (lf 110512261111941) (lf 1044945627757707400) (lf 2039929) (lf 110512261111941)) (node (lf 5838675991) (lf 14430134419) (lf 3162443) (lf 5838675991)) (node (lf 126455515512999) (lf 139103053717661) (lf 1736788) (lf 126455515512999)) (node (lf 1024059) (lf 128108608659625) (lf 1024059) (lf 1024059)))) (node (node (node (lf 4630683653) (lf 125908377215173) (lf 200119438647372) (lf 4630683653)) (node (lf 10403094675) (lf 13758931085) (lf 140754468946140) (lf 10403094675)) (node (lf 101715094446217) (lf 135804653068439) (lf 3342701) (lf 101715094446217)) (node (lf 15906218149) (lf 141302345474257) (lf 15906218149) (lf 15906218149))) (node (node (lf 4765048839) (lf 12027736546106405347334) (lf 17248919761) (lf 4765048839)) (node (lf 83418980840616371454885892) (lf 16040714383) (lf 3350935) (lf 83418980840616371454885892)) (node (lf 123705863938193) (lf 53332555817045) (lf 109961363914776) (lf 123705863938193)) (node (lf 417811) (lf 59380406698020) (lf 417811) (lf 417811))) (node (node (lf 40134925950981) (lf 44535120437257) (lf 2023635) (lf 40134925950981)) (node (lf 117110136283269) (lf 15101206729) (lf 3211569) (lf 117110136283269)) (node (lf 1026919682631049348) (lf 123709890978005) (lf 138549740404776) (lf 1026919682631049348)) (node (lf 311318) (lf 128108608413863) (lf 311318) (lf 311318))) (node (node (lf 95118293082253) (lf 181425459019852) (lf 1153058410315186360) (lf 95118293082253)) (node (lf 712727) (lf 50583239802948) (lf 3293515) (lf 712727)) (node (lf 2751766537) (lf 6510338139) (lf 138553498501216) (lf 2751766537)) (node (lf 1024053) (lf 136904835915977) (lf 1024053) (lf 1024053)))) (node (node (node (lf 11074084997) (lf 125908377182341) (lf 16980484301) (lf 11074084997)) (node (lf 29138736029715) (lf 6376005711) (lf 141304224751841) (lf 29138736029715)) (node (lf 828750302635278472) (lf 1108003719927611542) (lf 3309935) (lf 828750302635278472)) (node (lf 7449468967) (lf 1153045214564941984) (lf 7449468967) (lf 7449468967))) (node (node (lf 10134610055) (lf 113812943986823) (lf 140753462198480) (lf 10134610055)) (node (lf 99516339626131) (lf 53331750412305) (lf 3277077) (lf 99516339626131)) (node (lf 1351717) (lf 51133398294557) (lf 125354526933016) (lf 1351717)) (node (lf 29140413874196) (lf 125909316706469) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 79791760533807327459983364) (lf 43985364615176) (lf 2056371) (lf 79791760533807327459983364)) (node (lf 1677910035) (lf 5839167571) (lf 3195205) (lf 1677910035)) (node (lf 6912548903) (lf 139103053766813) (lf 116561655005256) (lf 6912548903)) (node (lf 136901614182553) (lf 9076870068535266394278) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 95667176464518) (lf 14631420108) (lf 2056315) (lf 95667176464518)) (node (lf 83573018345606) (lf 117112149942421) (lf 3293521) (lf 83573018345606)) (node (lf 101716168319113) (lf 6376087639) (lf 1867876) (lf 101716168319113)) (node (lf 1613893) (lf 15638241481) (lf 1613893) (lf 1613893))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34606881490399 0xbda2c5c2df061d 0x752223c491088e 0x4222c6c3d5089a) (w 0x1f4042458f81de 0x88a03ec27f00f6 0xc0c18284190052 0x164617484850926)) (q (w 0x322c9c44f061d 0x117418245958182 0x74a2ccc4930b2f 0x167607b859b8366) (w 0x71a2cfc2df05f1 0xc822d0c1cb02fe 0x8ec18dc31b08ae 0x8641834321870a))) (q (q (w 0xf422d2c0d70b47 0x33c18245a7874e 0x16ae207847c8b53 0x11f42d6c4090ac9) (w 0xe6e16b839a8b5f 0xee2024c2430091 0x101c1e345b18896 0x16d6120831e8b67)) (q (w 0xc6a2dbc2130605 0x76c2d545b98486 0x16ee204847c8b57 0xc2a2dec459038d) (w 0xb5c1d245bf8426 0x170e0d981be8b83 0x126a2e2c46b0ae9 0x33c2b745c78832)))) (q (q (q (w 0x142427b45c98aba 0x172e0c5827709a6 0x71a2e6c46b08f1 0x174606185cf8376) (w 0x11ea2e9c0c30019 0x90c00645d5881e 0x62c25b84d48baf 0x1766173830489ab)) (q (w 0x9fa2edc36f0609 0x9c22eec35d06da 0x126a2efc26f051a 0x104424d45e1883e) (w 0x179616f82fa8bc7 0xbea2dcc3830b71 0x134c0c545e7889e 0x17a61b4849689a7))) (q (q (w 0x9fa2f5c2b1085d 0xabc2f6c32b0526 0x174a2f7c3a3074a 0x7c0e545d381ae) (w 0x84c185828f04e6 0xba4175827f001a 0xcb423345f188ca 0x84c006827f0376)) (q (w 0x17c418383050432 0xdb42df45f18ba6 0x17d6211843c8be7 0x9ca2fbc0730231) (w 0xc122fcc2bb0096 0xf2a2f6c3070bda 0xb4c13945fb842e 0x11d22ffc2130bfb))))) (q (q (q (q (w 0x2540064601893a 0x181629184ac8c07 0x13ca303c005099e 0x181613b80050c0a) (w 0x742304c52309e5 0x6cc0e8460b889a 0x183e0d080808c1b 0x62225ac4b70969)) (q (w 0xbf225bc1db0296 0x112c1da46118136 0x2fc2e7461385ee 0x173e2348474817f) (w 0x3a4086461587ae 0x186610282f68c2f 0x12b625784ad0009 0x43a257c20505f9))) (q (q (w 0x17412d461b80ba 0x187e14484908c3b 0x62a310c1bb0019 0xa5411046078c0e) (w 0xf241e580210c47 0x5b2312c14b096e 0x9ec23384890322 0x3411082ef0376)) (q (w 0x11c1e383c90056 0x12420c8c3c90296 0xbbc0dd846708fe 0x1044023814f001a) (w 0x1226161839288ff 0x10dc2b280850a5e 0x84012816d0342 0x11fc1e582950442)))) (q (q (q (w 0x122c02381910c4a 0x11fe0fb855c8323 0xf641eb84690322 0x18541a1824105e2) (w 0x133e267818a8323 0xed2312c4490921 0x12bc2bf4627888a 0x18a61a182410aca)) (q (w 0x18a2279c4f304ed 0x52431046298322 0x11c0ed81cd038e 0x1564102861c8c43) (w 0x89c31085650afe 0x18a42ae809b0482 0x6462a3819103ee 0x72a310c49d0b11))) (q (q (w 0x43a314c49708be 0x188430a462b8096 0x18be20c83c88c5b 0x75a0dfc5e7037d) (w 0x127423b463181ce 0x18ce05582fc88ef 0x18d61eb84690c01 0x129e25484a70009)) (q (w 0xc420c8c1910c59 0x18b616f84a981de 0x151c0c88575044e 0x18de075810c8323) (w 0x42231cc48b0c41 0xb7c188463b8136 0x11a411e85f08c7b 0x17c61ec83d7008e)))))) (q (q (q (q (q (w 0xf5c23481db08f5 0xc4422781d48c7f 0x190e10f83ca8c83 0x19160dd800d0bea) (w 0x342fac14f0be9 0x119c0dd80fe8c8f 0xc74149827f065a 0xb9c2f68305060e)) (q (w 0x174c1ec8469048e 0x6ec32345ed808e 0x1912323c1c7039a 0xf1421e46458382) (w 0x340a982eb060e 0x191c32281cb0bea 0x174c1ec83db07ae 0x9e40c686350c7e))) (q (q (w 0x17c42f6824d0552 0x11c31f816d008e 0x9340c8856e849b 0x93607786408323) (w 0x4321ecc1f70c41 0x87c18543db80ba 0x17c602e86168bdb 0x15722fac0a9021d)) (q (w 0x18540c8863587b2 0x18fe173831c8323 0x482320c1590c19 0x77423d464580ea) (w 0xf5c234855d0c8f 0x15e20c8c6410322 0x64630a81910946 0xc621ebc3650aa5)))) (q (q (q (w 0xe0c18c4615870a 0x149c26f464185da 0x1926201847a89bf 0x11ea325c44b07a9) (w 0xe141d1464d87ee 0x31c0e6464f859a 0x125c22f81c68ca3 0xbdc17d83350136)) (q (w 0x192e32583108ca7 0xc4232ac4190929 0xf41f146578456 0x196e06783068cb3) (w 0x72232ec4630389 0xb9c32d465f88c6 0x198e14883a48cc3 0xf8a25ac4b50009))) (q (q (w 0x19961d583e908da 0xf4a333c2df0cad 0xe640904669874e 0x19ae1d383d48733) (w 0x9c2336c21702a5 0xc12337c2d707e6 0xeac1ee467186c6 0x19be122866e8ce7)) (q (w 0x84413b860909c1 0x8c0ca81528c13 0x106020860e8ceb 0x11ea307c46b08e9) (w 0x128c2dd467788d6 0x19ee07b81d68cf3 0x12259c4b30009 0x12c400244ab8956))))) (q (q (q (q (w 0x12c6266818a800b 0x9da0c5c4d10315 0x13c413b44cd89de 0x13be27a827689a3) (w 0x9da278c4f704ed 0x142c1d4427789f2 0xea628683a889eb 0x1332273c52509cd)) (q (w 0x149c25e44cd8a4a 0x13de2938510897b 0x12c2255c5270955 0x149c26844b18a4e) (w 0x138629184e089a3 0x13d2274c52309d1 0x147400244f58a46 0x62e28e818a800b))) (q (q (w 0x1302277c51d09dd 0x142427144c18a12 0x13ae28484ea89c7 0x141a27cc50909fd) (w 0x142425944ff8a12 0x13c628484f08967 0x1642261c4db0985 0x101425b44db84f6)) (q (w 0x1f6003807c896f 0x32283c0650cdd 0x9ca284c2eb0432 0xb5c285c3ff042e) (w 0xb5c10d82728a1b 0x3dc0e9451187fe 0x148e0dd81c88a3b 0x103413845258296)))) (q (q (q (w 0x8b4256452785ae 0x1646187831305ca 0x19be1c0837f09e1 0x19f62bf82050ac9) (w 0x3233fc1490391 0x1a0e2d4868185d6 0xee2342c0ab021d 0x26c22581cd027e)) (q (w 0x1262343c2fd05ee 0x117418f468988be 0x42c0ba81d68d17 0x1a3e0af86688d1b) (w 0x181a348c377071d 0x3ac25a4693836a 0x43c08680ad0142 0x38405081088d2b))) (q (q (w 0x14c02684b48d2f 0x74a34ac6970d2a 0x1a6e0708699836e 0x1a4234ec33705ed) (w 0x37c0844691866e 0x1a7e22781d281bf 0x1362350c487092d 0x12fa0c5c1fd0316)) (q (w 0xa5c03d4005800a 0xedc0a1820e83fb 0xac1114297876a 0xe9c0af83d4897f) (w 0x1a8e06a830489b3 0xdac2db46a586de 0x1aa604e84b28d4f 0x1a4a355c15d03a9))))))) (q (q (q (q (q (q (w 0x75c0e980ad02ba 0x18da346c69b0d1a 0x39c0e94637809a 0x1abe04d83048d5b) (w 0x129a358c1b508a1 0xecc0868179006a 0xbdc02c80ad0142 0x13e417082c505f2)) (q (w 0x105c2878515099a 0xe4c1c78285053e 0x1ad604d810e8d67 0xb12280c6950a01) (w 0x5e2280c501035a 0x136026810d006a 0x1a56266850f082d 0xb8430c46b7850a))) (q (q (w 0xe3c14f86b70d66 0x82c28046b38726 0x8141c9838f053e 0x5e2280c6b30c26) (w 0x5c1de46b380a6 0x133626684fa8d6f 0x13ee23682410631 0x5c10784b509c9)) (q (w 0x4340ba81d48d73 0x1af600b810e8d77 0x12ac0a18053077a 0x113435d80e101d6) (w 0x137c27b8417052e 0x1aea14bc2c509fa 0xed422684ab81ce 0xa7c14b8281050a)))) (q (q (q (w 0xe4c28081ad04a6 0x39c0864501871e 0x1594360c05d0d7f 0x11341ea45018a02) (w 0x1b160cd81d68d87 0x1b1e209820b0c25 0xe4c14f86910b95 0x1b2636381a703de)) (q (w 0x82430e868f0471 0x189c24846cb8002 0x2da313c4130502 0x43404781f90d96) (w 0xb14213805d021e 0x130427584f90a42 0x189c14f84d309aa 0x6f40d381ef0726))) (q (q (w 0x1600280b689d7 0x140436481ad09d5 0x66c33444eb871e 0x2b40874501833a) (w 0xa9c1e8462780a6 0x17410742a78546 0x12d400284e5021e 0x1af602986bc89cb)) (q (w 0x43c086808f0969 0xed2364c1770286 0x50c35b46cb874e 0x129c36486b28d6f) (w 0xef2359c50f0a2e 0xd52364c2870516 0x1414366c0a1013a 0x1b3e27984ef095a))))) (q (q (q (q (w 0x2de19b833b016d 0x12d2368c2f50d71 0xc9413b86cf01be 0xa2e14583b481bf) (w 0x274270850306a9 0x138617a86d1041e 0x6dc02e86d10771 0x1aec0868109089a)) (q (w 0xf72281c6c9009a 0x2dc26846d18482 0x2de16284fd097a 0xef206fc6c901bd) (w 0x137c27b820f082e 0x2dc16280a109fa 0x1b2402680df0722 0x434029805d0212))) (q (q (w 0x1acc27f86cc816f 0x13841de84170a2a 0x14c0ba80b704ea 0x134086810900ba) (w 0x5dc35f40b78d92 0x139417a810e81bf 0x134c0e881ed02ea 0x105c1de83b7089a)) (q (w 0x69c25a84b30a2e 0x187414b44bd8d92 0x9d419282390722 0x145427384ff06aa) (w 0x57c05384170a1e 0x1af40bc810f077a 0x38425e80530c4e 0x37c02686c9016e)))) (q (q (q (w 0x2de0d684eb037a 0x1206fc2e70d45 0x434087808f01ca 0xd2c0de81770286) (w 0x23c00240e58686 0x8e6015800c82ef 0x182a13ac48f0779 0x139408783b902ea)) (q (w 0x9d20bbc0e102ee 0x13428181770d7a 0xd0c1a58347037a 0x13627580b701ca) (w 0x42205bc2c304bd 0xcd407382e70d5e 0xea4179845081cb 0x7a40ba815f021e))) (q (q (w 0x69c26981b503a2 0x189c34b86370966 0x39602680e50ad6 0x5e20bbc63f0ad5) (w 0x43c0af8275802a 0x12cc23680530af6 0x18dc06e80e102ee 0x6dc02984b282ef)) (q (w 0x134c0bb86bb021a 0x6d425541778c6e 0x1a320bbc1a702ee 0xe3c1b9817701ce) (w 0x13602680e5034e 0x374072c3730635 0xa5e09f83bc82ef 0xbce14082850c25)))))) (q (q (q (q (q (w 0x111a072c22701c9 0x134a142c281050a 0x1342ba4355834e 0x111e17082f6809b) (w 0xee2255c4870931 0xa941ea44bd874e 0x137e0af83a70d1e 0x9fa270c2e709f5)) (q (w 0x88a272c2cb05a6 0x139e18283070526 0x1252004c0090186 0x189c2564495890e) (w 0x1a72275c6370d2e 0x6d40e844f785c2 0xd04160839289f7 0x13fe11d827e89fb))) (q (q (w 0xc6a281c2e70b49 0x894137450f8482 0x68c0b6457b8bbe 0x9a20b6c3e307ba) (w 0x9a20d1c2710042 0x30c1834613844a 0x18fe20484748c4f 0x18c2346c2ef0019)) (q (w 0x3540e3463182be 0x1abe18081ca8d3b 0xed205bc05b016d 0xe42359c2030826) (w 0x58c0e842a7854e 0xa8414e83d08d77 0x81434342a1854e 0x22400d8086854f)))) (q (q (q (w 0x1af61be83908037 0x71a0c8c19107bd 0xabc12846bf818e 0x1b3625084928d93) (w 0x124a369c3630615 0x81412d46d58832 0x196601d86588daf 0xe3a36cc0650019)) (q (w 0xabc12746db86f6 0x3dc2c546dd863a 0xac1e181528dbf 0x46c01c81208dc3) (w 0x19b610c866c8dc7 0x84232fc65f0795 0xf2226ec4a709ba 0xe4220ec41d029a))) (q (q (w 0xeac1e446e586f6 0xaf426182768dcf 0x1bae173831e8dd3 0xc0a319c2050c65) (w 0x85c18146ed85ce 0x1bc61b1849a8ddf 0x1a4a379c2d70885 0x75c0e9869b02c6)) (q (w 0xc9419382f88d27 0x1a1602e86848deb 0x1bde18180290609 0x42237cc0ab0211) (w 0x86418546fb8152 0xb6c1d046fd81a6 0x7a435843a18942 0x1bfe0cb815083d3))))) (q (q (q (q (w 0xc1a2dac46d0b69 0x9041374701842e 0x184e0d186128e07 0xc7a167c2cf0745) (w 0xc72382c31d055e 0x6cc356470788d6 0x1c2e1fb85ce8e13 0x1c361828293060d)) (q (w 0x11d2387c15f0c19 0x173a388c46907e2 0xd8418545cf87d6 0xc64022831c8e27) (w 0x926124831a8e2b 0x1c5e23582e70e29 0x9fa300c46b0c01 0xc7c18d82ab05da))) (q (q (w 0x10c23582710bbe 0x128c23a403b8076 0x11d238cc46b0bbf 0x166436984570782) (w 0x106420f82228e37 0x1c7e0af867a8e3b 0x176a353c2e70d4d 0xb2c13945db8192)) (q (w 0x1c8e22e84968e43 0x1c96229845d0e29 0x9aa331c6630935 0xc2a393c2d1042a) (w 0x262394c0cf042e 0x3ec05d81bb05de 0xc842dc827e8e57 0x1cb617583048b73)))) (q (q (q (w 0x1252397c2e70b69 0x3f412444958832 0x1442399c3850e63 0x1c9c2dc451180da) (w 0x1c9e03280fd0486 0xf2a39ac2eb0e01 0xfe423d47378756 0x1cee17785b48e73)) (q (w 0x11ac0b6803b07c5 0xeac01dc3f70482 0x1c9639283328e7b 0x17e608785f90725) (w 0xb2c1ff821704d1 0xaac135473f8476 0x1d0607e831b00ca 0x1bb23a1c0cf0bb1))) (q (q (w 0xbb418e46ed842e 0x1d1e23083c68e8b 0x11841e586ff078d 0x1d2616b82728dff) (w 0x46a3a5c0bd0e69 0x12842e3474d826a 0x1d461b183028e9f 0x4723a9c0cf0391)) (q (w 0xe1a3aac0210052 0x6540a8427b84f6 0x2ec065800c8eaf 0xc74125868c8eb3) (w 0x9fa346c46d0636 0x74a164c2c905a2 0x1d6e07782d18b26 0x17322dbc3610b6d)))))))) (q (q (q (q (q (q (q (w 0x35c33f475d8946 0xb6c09c80888cff 0x16602c810e8ebf 0x162a3b0c3630e85) (w 0x5c40f2458b81de 0x1d9617387008ec7 0x1b423b3c2bb0721 0xfc438c46d18756)) (q (w 0xd8c39186708ed3 0x1dae15583a48e47 0x10ba39dc0fb0e75 0xab621d8443055a) (w 0x110a21dc02b0441 0x198a3b6c41f05aa 0xb6c1d1466386ce 0xb9c38343a38272))) (q (q (w 0x1936234864c8e0f 0x1b1a26dc35b09b5 0x11541f246c7869a 0xbac00443e187c2) (w 0xbce14182f28013 0x9da142c34d0509 0x1aa21f2c3370682 0xda42e346a9814e)) (q (w 0x3542cb84968edf 0x57c0ea459786de 0x1dce20584768ee3 0x10ea3bac2950935) (w 0x38c18847778526 0xf4a172c22b05ca 0x88a305c19d0c16 0xf423bcc02b0786)))) (q (q (q (w 0x42a1e8c3a70456 0x108424d477b81de 0x1afe0ec86be8efb 0x1dfe07e80fb0019) (w 0x1e0607981b703a9 0x187e1a6861f05ed 0x12ee25384bb0169 0xe7a3c1c37b0ae9)) (q (w 0x3e425d476b8ed6 0x223c2c0ef01e6 0xc6a292c0c30a4a 0x19023c3c039007a) (w 0x8da320c46d0482 0xe3a3c4c4b509da 0x172a141c3910506 0x132c0b3478b857a))) (q (q (w 0xfb436844cb8966 0x4a6094812e8da3 0x12e2097c1970879 0x11a42c144b9894e) (w 0x75422683d28f1b 0xa4e14987748f1f 0x93e346824f0635 0x11b40b5824b07c5)) (q (w 0x1e4604784ba8eeb 0x1e4e1bc837509e5 0xc2a3cac2010c09 0x74a3cbc219019a) (w 0x170a3ccc1b301de 0x13a411b479b8136 0x2bc085479d89e6 0x75422784a88217))))) (q (q (q (q (w 0xa404b800c8f3f 0x3bc34f84a8812f 0x1d4617387508d3f 0x1e861b182e70ded) (w 0x13b23d1c07304e1 0x17a11ac235096a 0x3e4325405f8972 0xcf424844b98466)) (q (w 0x57c0e844ed8902 0x57c36181d08c97 0x1e9622c81c48d87 0x71a333c0ef0ccd) (w 0x8ac26c47a7819e 0x1eae10282fa8f53 0xee23d6c343054d 0xcf42234145828a))) (q (q (w 0x12cc1aa4447840a 0xb1e26682c68f5f 0x13360a1820d0771 0x1ec60b082330cd5) (w 0x1ece267815d0959 0x1ed624083250921 0x38e07180ed0969 0x3bc01980310f3d)) (q (w 0x1e7e01b84b481db 0x59e0b384b10991 0x17b2264c2df0c3d 0x11141e940d381a6) (w 0x11160ae84ba87a7 0x17b61bd80f705a1 0x9aa15fc2bf0b95 0x8142d8461f8576)))) (q (q (q (w 0x2cc25645b18c32 0x12d411983108f6f 0x12842f4423381c6 0x82c14582f68bd3) (w 0x19ac15284268517 0x14141a942a58cd2 0xbcc1c9435389de 0x57c3c0860485e7)) (q (w 0x42407183e489df 0x141616f82f906f2 0x1dba334c03702f1 0x19ae2bf85790942) (w 0x18dc02e86310f11 0x51c0bc46318c2e 0x16243358552828f 0x28405686308edf))) (q (q (w 0x3bc18882a30b1e 0x43a2c5c58b05be 0xb7c17d85050026 0x162e2c585588a0b) (w 0x1702318c2810725 0xb5c13447b98942 0x7bc2e547bb87e6 0x8a4302433d867a)) (q (w 0x104414b47bd840e 0x181214bc49b0c52 0x2c6058833f069e 0x97a13ac01104e9) (w 0x8a611482c7858e 0x154c33584a1052d 0x6a426742978af2 0x66c02f81788353)))))) (q (q (q (q (q (w 0x17e25684cf0352 0x50605981410b85 0x1ef20d4c1ed06a9 0x19a219fc201045a) (w 0xbc0bc46058066 0x18163028311006a 0x15e2314c0230ead 0x138c26346698942)) (q (w 0xd412e81470422 0xa8c14f8311005e 0xd4188402f8002 0x131c1168051028e) (w 0x401784f10c12 0xbe05180b08003 0x57c0db87bd0f39 0xe0433d851d0622))) (q (q (w 0x574051c2df01ee 0xbec14386f50cf6 0xf1a108c2df05f2 0x3cc34c425d87d2) (w 0x6400981788c13 0x1e22009c781096a 0x1dba19fc017067e 0x57c19f82f7005e)) (q (w 0xc4433d860902ba 0xe0410882df01ee 0x97219fc6df06fe 0x122c19f425d8756) (w 0x12d43188276867f 0x18c4000448b802e 0xde42ce82df0916 0xbd419f86df06ea)))) (q (q (q (w 0x7a41aa40018c12 0x7a61a084f10752 0xde416f800105ee 0x636f833f06ea) (w 0xb7c00081e905f1 0xcfc36f837506f2 0xa0412b84dc8003 0x131417b8393028e)) (q (w 0x9d425d84a7068a 0xd04009827683d3 0x12e40f482f905f6 0xdd4000815f0f02) (w 0x1b7c16f833f06f2 0x60b8858b0b3a 0x1ac2009c2370621 0x7bc1aa41e98906))) (q (q (w 0x8de18882a309e2 0x162c2ce82df0f22 0xd340b886df064a 0x19ec304844484af) (w 0x167416f82f7002e 0xa060fc81710b16 0x95c19fc15d0cf5 0x114212bc28103f2)) (q (w 0x7bc24684cf09ea 0xcf41518311039e 0x95c13a81a702be 0x1b7c16f8281069a) (w 0x16220e7c6df0422 0x12ea000c1cf0002 0xebc30284510122 0x24619487b50766))))) (q (q (q (q (w 0xc4415184f106a9 0x13041aa408f811e 0x24404781cf816a 0x167c17b81ef041a) (w 0x167436f858b05be 0x7e40b880010d8e 0x18140f7805e811f 0x1ebc07c823680bf)) (q (w 0x81402f83b103d2 0x1b1c2c582df041a 0x5c436f83250002 0x23a02fc08f0c12) (w 0x7bc0e74091891e 0x17c17d80910d6e 0xb7c04783510c12 0x40b8859d0b16))) (q (q (w 0x3cc277801280bf 0xcfc25640038006 0xdd43c984e90006 0x1334277400386f2) (w 0xe9c26f87b10516 0xa009c00105be 0x186417b820d0416 0x23e00086df05be)) (q (w 0xb7c10682050005 0x23c1a080010dbe 0x24620b86b68007 0xbec04886090169) (w 0x13c426185150006 0x23c1a2834107ca 0x1b7c16f837906ea 0x17c000858b0b3a)))) (q (q (q (w 0xcfc3ce400382e2 0xbdc10586190026 0x1b7c151800105be 0xa2c226851c8027) (w 0x17c00082df06a6 0x636f83250006 0x3dc1bf80130621 0xbea001c6df05be)) (q (w 0x5741a780b10146 0xe0433d80010c12 0x1b7c001832505be 0x42c585328003) (w 0x12d401983108007 0x52c203865e8027 0x185a02fc57d0ac6 0xb7c05080e90026))) (q (q (w 0x2d40fc85448027 0x9dc26180130c12 0xbdc00b83810027 0x23e2cf82df037a) (w 0x3b412a86930f11 0x43416f831105ee 0x23e1bf808e8123 0x158c164840d04d9)) (q (w 0x7fc086804b04aa 0x28e254822701de 0x182425d803703ad 0x2c60fc87850622) (w 0x19ec304879f0621 0xdfc079c27701ee 0xbdc0e7c0170702 0x14720f4c59f05be))))))) (q (q (q (q (q (q (w 0x17c106c4c90892 0x80410581ff0136 0x155a02fc2df05ee 0x40f4805f041a) (w 0x404058405f8b3e 0x5c0de808f0163 0x8342cf82df05ee 0x7a61f78736811f)) (q (w 0x6f400983230145 0xdec2bb82f7002e 0x151425482a30b3e 0x17c000855703b2) (w 0x72a009c2df011e 0x52c20383cb08c6 0x82c100857d0ac6 0x7fc04785570026))) (q (q (w 0xb7c2cf809b05ee 0x3bc04840138002 0x5c29a83810142 0x2c416f82f905ee) (w 0xbe417b801703ee 0x134a02fc01305be 0x16742ad408f83d6 0x1912009c01300be)) (q (w 0x1d4293405f826a 0xbdc10581ce8123 0xf32051c2df05f2 0xbdc0ff84010832) (w 0x4c16f853f0296 0x74a009c0a30006 0x52c0e580b18362 0xbe404d857f01de)))) (q (q (q (w 0xc16f80a30026 0x4e11683108007 0x14720e7c0010ab1 0x52c0e482018362) (w 0x26c0e781d90afe 0xc16f80a305f2 0x4e07c80128007 0xc051c59d0ab9)) (q (w 0x73e20686f28007 0x2b408680ed0d9d 0x2b407684b48417 0x3dc2c7810d0d2e) (w 0x19bc0d584d2841b 0x52c0f44211869a 0x1794008822883d3 0xc1a68325040e))) (q (q (w 0x83413b42298c7a 0xa8c0018325069a 0x82c282420d8c5a 0xa8c07783250682) (w 0x6d4108420b8c5a 0xa8c079851d0452 0xd0c19282df0622 0x84607b8003069a)) (q (w 0xbea048c2270121 0xc94079802f040e 0x4e1a782df0026 0x1592017c0e90df5) (w 0x76406386450422 0x151c09a80010ab2 0x15e41a88553041a 0x3ce05180030686))))) (q (q (q (q (w 0x1572106c30d0f05 0xbd405580af052e 0x151c105858f0136 0x3cc2c48003066a) (w 0xc440488564815f 0x154c1c080f70026 0x156400182df026a 0x8342bc80af0002)) (q (w 0x1afc22f85e88123 0x4c3dc85648417 0xcd42bc820b0aa6 0x83404880af0006) (w 0x42ac80f30b12 0x187a000c0a30702 0xe08783910096 0x4e16b840d0881))) (q (q (w 0x24609a81390a51 0x1b7a057c3450aa5 0x10441de40018002 0x836103879481e7) (w 0x11ea02fc0c700bd 0x10ac1ef42118816 0x106420083c88453 0x102c251847c845b)) (q (w 0x95e31183c8846f 0x102c140c49d08f9 0xa5e077863a8517 0x1dca16fc4690e71) (w 0xa431142f588a6 0x724014c3cb0792 0xe82194c45508b2 0x8541e64137826e)))) (q (q (q (w 0xaa4128433d8836 0xf2a19fc26f04e6 0x77c11b434f88aa 0xd641b3827e846f) (w 0xa2e0ef828a86a7 0x5fc116876d0449 0xb5c29381a304d2 0xdd611b8546845b)) (q (w 0xf2a1bcc40308e9 0xf8a10dc21b029e 0x9c0aa40438086 0xe06215819286ff) (w 0x64a1d0c42904fd 0x107c13f43a98842 0xcd42f183b4875f 0xf24149843a8763))) (q (q (w 0x127432a845b078e 0x1b9a149c3fd0832 0x12cc04743b387d2 0x7f601281fc87cb) (w 0xcf21f7c46d0da1 0x12843b6433d87fe 0x17e0ec805e882f 0x8b20b1c1630c15)) (q (w 0x1194182422d8942 0x108606a836f038e 0xf0437b85bb0445 0x115c181829508fa) (w 0x11e422983630926 0x10341164295893e 0x126c24383a8845b 0x109434743a9892e)))))) (q (q (q (q (q (w 0x1a603481188783 0x88221dc49d0e21 0x64a110c261051a 0xdac13f42618d42) (w 0x10ac220428d86b6 0x1126013830a888b 0x17ea228c21f0c86 0x2221f6c3ab07da)) (q (w 0xb6c222447d8556 0x134a1d4c4a10752 0x87413f41f183e2 0xc141228508888b) (w 0x120e1fb827104e6 0xbac243c6590019 0xc14185802108c2 0x120e23483f70906))) (q (q (w 0x156429783f50751 0xe421d4c05d00b6 0xd242e5448b8f06 0x3e607c86aa8693) (w 0x1dac26d82d504fd 0x12841b185c1074a 0xffc3a38700891b 0xc0a247c419042e)) (q (w 0x1dc2249c35b05d2 0x116c32a44a98366 0x12e62278656896b 0x19c2260c3630b8d) (w 0x33c39144c38c76 0x119426144c98a8e 0x794084809b038e 0x1662261c10101de)))) (q (q (q (w 0x160a1d7c4db075e 0x185c18983a90456 0x160a074c37301d2 0x10fc1fa842507a2) (w 0x33c1d74313882e 0x132c0ea43a986c6 0x7fc1da844d074e 0x29c04e80ed0612)) (q (w 0x3bc084810d0136 0x121417486cd0822 0x154c0cc836302e2 0xc4a04ec57f0b2e) (w 0x27413f841f05aa 0x15fc2b283a90a8e 0x2761b1877d04c2 0x16a418282970a8d))) (q (q (w 0x103420b827f05d2 0x157204ec363013a 0x123409a855303ea 0x16c09b852e814f) (w 0x3a401786170aa6 0x151c1b185650aba 0x19fc111402f814e 0x33c0ec86d308ca)) (q (w 0x164202dc3630b52 0x13440718233064e 0x109c28c85210a36 0xb942d382090406) (w 0x160c1d3822b076a 0xfd42bf85650a8e 0x10b421f84410822 0xb3414d82610332))))) (q (q (q (q (w 0xd8c017805b0efa 0xacc009402f84f2 0x4e1b1802f0736 0x932017c15f0499) (w 0x36202dc15f0456 0x1c6c33840a7812a 0x12e428e40e386c6 0x17b42bc40e981ee)) (q (w 0x66637f8302826f 0x80e203821704d9 0x11bc26184a10991 0x8ce25084c08447) (w 0x986259851f084d 0x9a2136c0cd0dfd 0x151a14bc273007a 0x4c04e429b8b92))) (q (q (w 0x5fc13940138942 0xb9631b86a8813b 0x4c0518223026d 0x4da009c1370146) (w 0x15fa009c0130466 0x15942ac85830f52 0x12fa051c49d0e22 0x4c2c342238e1a)) (q (w 0x19ca051c0a30467 0x10bc09743098852 0xc4e0c6827905a6 0xc0a193c15b0f65) (w 0x154a136c30b04da 0x14342b143a983ea 0xebe2bb856d0afa 0xd661ac8485092d)))) (q (q (q (w 0xf461c2823b0631 0x11b418c846107cd 0xb3e1c282ce87cf 0xe1a20bc4530d15) (w 0xcc618d831f0662 0xe1e08680110211 0xf72045c2d90115 0x109e23483ab07d6)) (q (w 0x181a216c3610605 0xe1c08681b50062 0x1a6c36281d303ae 0x116423283188063) (w 0x12362518710890b 0x15a21e5c3eb0795 0xe3a25cc0010026 0x10641d944bf8f06))) (q (q (w 0x130e05287b68983 0xc2a264c2e305f1 0xd9406f44cb86ca 0xec622583b0899f) (w 0x28605080ad0965 0x1c52056c3850e29 0x33418344d18706 0xa9e1a882a689b7)) (q (w 0xd4630487990009 0x13762e2805b0f19 0x13a63868779060d 0x119423d8409039a) (w 0x7743d385bd09df 0x13d62ae856f0b92 0x115c18381ff0979 0xb7c2c1840b08f6))))))))) (q (q (q (q (q (q (q (q (w 0x1712282c57f03b6 0x141404d82110b1e 0x8460a581db027e 0x15ba083c09b020d) (w 0x13d42a3855d0422 0x185c02642118b0e 0x16c2b2450580ba 0xb041a383928a13)) (q (w 0xdee1bd875a868f 0x160c184c2470611 0x75c196815f088a 0xc1c37083bf08ce) (w 0x1342ec82e7029a 0x39c1bd85750b8a 0x156427a85470ade 0x7062ae81c30382))) (q (q (w 0x9fc1d082cb025d 0xdee2848582865b 0xab21dfc7110c7e 0x71a156c18d032e) (w 0x3bc31d85bd09de 0x119e2ae85870ade 0x15d402683fd0ced 0x7042ac854708ce)) (q (w 0x161c2ae84f50422 0x1e3402d85ae8383 0x128c2e684790aea 0xefc2ba405b8ab2) (w 0x16b412984e905ce 0x16c0e1847308e2 0x12f42bf405b8ab2 0x1e34183870103fe)))) (q (q (q (w 0x4fc0e185df08ae 0xefe2a3805b0cf2 0xefc2b284dd0bbd 0x15640e0857900b6) (w 0x157427a85470422 0x55202dc56f0b0e 0x5520e0c02b0786 0x7dc2c44211842e)) (q (w 0x119e1d4836f077f 0x84618186f70421 0x704201837f0615 0xdfe01584488383) (w 0x704224c2170dfd 0x7061bf81550422 0xbfc2fa81290aa5 0x4a62a382eb05d2))) (q (q (w 0x66409486b50609 0x6542b2805d07fa 0x5540a881c1031e 0x15640de846706fe) (w 0xab2094c5870a8e 0x1124380419987fa 0x5542e781988383 0x6661ec81bd02a2)) (q (w 0xb9c108c51d0ae9 0x664066802b060e 0x3362c381290366 0x161c0fb828b0b11) (w 0x9c1834129819a 0xb9c145c02b0333 0x17340c0860e85ff 0x6043cc85748303))))) (q (q (q (q (w 0x3342c385470c72 0x15bc02d83bf0252 0x33605485c280b7 0x9ac04a803901fd) (w 0x13fc13f82c90642 0x4a617385b706ae 0xe0c222842d04fd 0x4220c0c2e7070a)) (q (w 0xa6a001c00302ee 0x1d9404d813f0b86 0x90c00141778ade 0x1e6c2ae80c3001a) (w 0x5dc08081290af2 0x26c3768217027e 0xe2b78765004e 0xc094c61b0ac9))) (q (q (w 0x5de04d814b0ab2 0x4fc04d85c30ab9 0xea20bbc54702ee 0x15bc0bb85c90192) (w 0xefe0fc855282ef 0xc14338858906ca 0xf662b782e702ee 0x7b41bb81630b95)) (q (w 0x1a3409985830aa6 0xb0c16083730a5e 0x4641c9838f053e 0xac3bf8305066a) (w 0x5dc2b282e7060e 0xf642bc856f0006 0xacc195827e82c7 0xaec113843d0636)))) (q (q (q (w 0x1c34182825f04b6 0x1dfc1e281ff09d2 0x159417383070056 0x12c2b7800302ee) (w 0xabc222416382c6 0xb9c346831f0656 0x27c2ae43d988da 0x1564279814b095a)) (q (w 0x17402782c106ee 0x4341c38393071e 0xc1419a85650212 0x5dc17380dd0006) (w 0x27e0b185470ade 0x10b60a5805d0ab1 0x154c066855d021a 0x1126182813f06ca))) (q (q (w 0x27c233c2bd0725 0x3742248579066a 0xb9c0018565060a 0x58c2a3856f02ee) (w 0x1126158843c813f 0xe3c15d83730636 0xcd41ad84450726 0x11c62528438888b)) (q (w 0x11ce15882b30635 0x39612c80e50719 0x93c03d87870109 0xd74195818d034a) (w 0x11c4239827f085e 0x14bc22280e50576 0x15942378389016e 0x7fc38681630a8e)))))) (q (q (q (q (q (w 0xc2748335078a 0xac04f83d900b6 0x5dc1738307060a 0x10b42ae40b78ade) (w 0x162411381f704b6 0x15e40c086710636 0xc1c0ff809f016e 0x15940bb856f05ce)) (q (w 0xe0b185470006 0x5b204fc35d0aa5 0xf6c2b240438086 0x11b41238614816f) (w 0xb9c31d870c81cb 0x1c94006416381ba 0xc1406f8095024a 0x37e173838306ae))) (q (q (w 0x139c1e881e50b79 0x58c06f827f0c76 0x5540a98547031e 0x374173846f0efe) (w 0x151a06fc2e70516 0xbfc3bf8155009a 0x156418680df0af2 0x49625e858281bf)) (q (w 0x198427381ff0b6a 0x6f4026829b0a8e 0xb9c186813f02aa 0xc06f85590afe) (w 0x15bc17f856f00b6 0x5b6173819882c7 0x9fc00683850491 0xc1c1b083570186)))) (q (q (q (w 0xb9c0b681550606 0x5de346812482db 0xe0c13f85b70251 0x26c14d8177070a) (w 0x15642bf82e7027e 0xac0aa81bd03fe 0x37c0b1857902da 0x4a62b7800300b6)) (q (w 0x139c1ab832104fd 0xac09483050e1a 0x37c0b1857902da 0xc2b782e700b6) (w 0x116404c800c81bf 0xcbc18d831d0486 0x138409241298656 0x4920aac57f0656))) (q (q (w 0xf820b1c57f027e 0xaac159827102f6 0x9fc0b184e107f6 0x84c182815509fe) (w 0x7fc173813f0446 0x151c066855282ab 0x174c05e80c10aba 0x11b418f824b001a)) (q (w 0x55401582e7027e 0x7fc2bf813f024a 0x3362b7800301be 0x1dfc2a3863b02a9) (w 0x15bc01580cd01ba 0xc2a066c0df0006 0x43c06e809b0252 0xb2c169827f021a))))) (q (q (q (q (w 0x4ba092c2e704d2 0x55a094c18d0bd6 0x90413281290c4e 0x19c2a3800d024a) (w 0xb9c025801f00ea 0x12941564125881a 0x11bc006862702ae 0x138c0f885528253)) (q (w 0xdfc107855d06ba 0x67c094800f0292 0xedc1ea85a70512 0x9fc1d384930772) (w 0x90412182d30b06 0x9cc3a482270476 0x4fc206812504de 0x37c066857f05ce))) (q (q (w 0x94c2b7805b0006 0x157406a83be81bf 0xb9c183856f03ee 0x922092c56f019a) (w 0x4241b9800d01ba 0x157414d838f0012 0xdac2a9827f03ea 0x26c013833506de)) (q (w 0x124c18383030af2 0xb9c09285890ea2 0x15bc00180cd01be 0x2617586268007) (w 0x1e3c362805304c1 0x57c118878102f2 0x1e72017c0ef005e 0x3e418783110546)))) (q (q (q (w 0x113422584130646 0x84c1dc83bd065a 0x94c09f81ff0cda 0x15fa029c3f3079e) (w 0xc1c38081ff0772 0x15d2066c2dd0896 0x3e600180df8bda 0x1eec10b80530afd)) (q (w 0x162409f802f0b06 0x89c0b880ef0026 0x15e406683110c0a 0x4fc077809b01f2) (w 0x15bc02d80030aea 0xc2ba80ef0212 0xc2ba80ef016e 0x14e0a5855c805f))) (q (q (w 0xdc12a80050ef5 0x3bc34f860903ae 0x11340e940058412 0x1205bc57f0772) (w 0x52c2bf80b703f2 0x1564077813f037a 0x15d40098589005e 0x159402d856f0006)) (q (w 0x4c2c481f70aba 0x16c00185750ade 0xa1c36285ca800b 0x15fc31283bb0f6a) (w 0x4fc0fb855d0296 0x6d4226802f0ab2 0x164c22783110546 0x15bc009858901de))))))) (q (q (q (q (q (q (w 0x2de02d80030aea 0x2dc1dc84130d71 0x52c2bf844d036e 0x42400282530aba) (w 0xbc2ac810d01da 0x1624077813f03ee 0xc2ba856f0026 0x15d407781d300b6)) (q (w 0xa7c16240058006 0x1622017c393071e 0x15d400980b783f2 0x33602d856f0006) (w 0x15e2076c19503f9 0x4c419a8365097e 0x110a07cc1330192 0xd941e284a50106))) (q (q (w 0x18a4182862709d2 0x3417580f90cea 0x11bc038807300c2 0x7c06485750026) (w 0x3e60d685588107 0x122a086c52508fd 0x32092c5790586 0x1d40bf8063021a)) (q (w 0x7c041852f01f2 0x20e2ba80130b12 0x17b42bc805f08fd 0x11fa02fc0130b12) (w 0x4d407cc12103b2 0x17c2b281250192 0x20c2ba80130b12 0x15bc00180050a8e)))) (q (q (q (w 0x17e066855300b6 0x4cc00980f90b11 0x3242ba805f0a5e 0x151c06685530106) (w 0x15bc02d8003000a 0x160c1e1804280bf 0x1184098815f0cea 0x16a433d804508ae)) (q (w 0x46418581e30d06 0x156406483650242 0x10c06f85788087 0xce415f40438aea) (w 0x1b6c37282830356 0x15e43c1852f03de 0x1162ba81350266 0x8c36d83350261))) (q (q (w 0x15e41b2837e8047 0x17c02280430046 0x3342a980c90106 0x142a3858908de) (w 0x15bc00185750026 0xe0c3a2400380b6 0x8e1d583ca800b 0xc12021c21909b5)) (q (w 0x176c2c4404586ba 0x16e0fb81f50aa6 0xe7202fc0c90995 0x30c182408386ca) (w 0x102430040cd85d6 0x1e340c8842681f3 0x84340410d8756 0x17c3718121060a))))) (q (q (q (q (w 0x124202fc13506ca 0x13cc2238481082a 0x144c1a182c1057a 0x49627583430726) (w 0x4a61a182850725 0x4be13c827d06e1 0x2020aac21d0e25 0x127431f4081834a)) (q (w 0x58e00380d882af 0xc220b6c1b5064d 0x106c12e417788da 0x20615b808082f7) (w 0x9ea0c0c06d0db1 0xfa40bb419184f2 0x19c11f820282ef 0x6661bb85ca832b))) (q (q (w 0x67e38b86030e0d 0xcca0b1c00b02c5 0x1af204bc303012e 0x4cc03d41a5857a) (w 0x8a03dc0850112 0x5f40bf83e304c6 0x8e23483ab0806 0x22629d80a90a99)) (q (w 0x5f629c80010a75 0xc1c181835d02c5 0x1ddc260417f85d2 0x4320d5c41904ba) (w 0xdc1a8410d87d6 0x1a7c2c781d7070e 0xce43c5403781de 0x7c6141838f0722)))) (q (q (q (w 0x129c05082e30f55 0x13c02a84c5098e 0x2862358646809f 0x38a086c3cf0219) (w 0xbb426840e3893e 0x5ee10a817a83fb 0x95a101c2cd0571 0x52e1d581e90296)) (q (w 0x82623581db0ba9 0x83e2b980010ad5 0x1bc20f3c1e703a5 0x304396421d8942) (w 0x53c110843c8447 0xecc1d5846d07ba 0x1c62110c3e904ba 0x76c16f423187fa))) (q (q (w 0x93e166827e8493 0x3409180fb0131 0x1c6204cc4ff0486 0xd5c37741238812) (w 0x1dc045425585d2 0xba41ab85a880ef 0x79e06e81e68117 0x83212bc44f0c95)) (q (w 0xbf417c82e105c6 0xd342258618841b 0xddc279425b8d66 0x98e158844084c3) (w 0x17ea0e7c299039d 0x9e623086ff003e 0x13b213dc34b0725 0x9de28b8277082a)))))) (q (q (q (q (q (w 0x154027844b0289 0x1242027c10f0f56 0x10540cd819d07a6 0x14540f785cb0a02) (w 0x314034405589e2 0xc6073803080d3 0x2b60fe80ad04fd 0x5161d583e90839)) (q (w 0x5b20cec0fb0009 0xf43a4416d836e 0x6de16b85ef0d92 0x16fa0fec0010add) (w 0x9a213ec0cf06c2 0x7f42ba4283847e 0x1534000854a850b 0xa2600e800c850f))) (q (q (w 0x782145c4b90ae1 0x1342ae4299809a 0x174c08b81e0853f 0x7dc14f4117807a) (w 0xab600085748547 0x162215bc43504e1 0xab215cc1f70876 0xfc405042bf8ed2)) (q (w 0xb0e15c855d055a 0xbc414981250b11 0xb0c2a3804d0aca 0xae42ae82ad061a) (w 0x61a026c2bf0af2 0x118c0e3809b0c56 0x2fc006816b0eea 0xb0c2a382ad01a2)))) (q (q (q (w 0xfe415c855d03b6 0x12da026c04d0ab2 0xfac0a581e90042 0x2fe218810c8043) (w 0xbc401086850ab1 0x154c2b282b90aba 0x861618547009a 0xd1401086330afd)) (q (w 0xb0c2a3804d0aa6 0x862b282bf0af2 0x13638582490c69 0x40414c40d18042) (w 0xd7c09841258ab2 0x7dc13f85530b12 0x1c0c155802503ea 0x4542ae81910346))) (q (q (w 0x7743bf81110226 0xafc2bc81250a8e 0xec23085b50632 0xc3423480d10c9a) (w 0xab4010824107ee 0x1cf401182b6804b 0x9408683790c92 0xab401083f70482)) (q (w 0x30c0e5402188d2 0x16c0f040238376 0x13423483f708f6 0xc011855d05d6) (w 0x782012c0210ade 0xee3cb830b01ae 0x34615d827b0af1 0x9fc2498589072e))))) (q (q (q (q (w 0xec2ee828f0aa6 0x9bc122823d001a 0x34404f40d784e6 0xe5c2c482cb04fe) (w 0x9c41098639013f 0x35c10c800d048a 0x1c2c234847b009a 0x842b783f7004a)) (q (w 0x4462348156821b 0xc1406480d503c1 0x9fc06882e90aa6 0x84c08885890596) (w 0x864006824504e2 0x11a423d804d01ae 0x15bc1fb80250e16 0x346246810d0042))) (q (q (w 0xc0c01d8461090d 0xee23483f708f6 0xec1478157013d 0x842b7870b04ce) (w 0x13401280d108d2 0x11940e581e08077 0x45c006830700da 0x11ec0018269048a)) (q (w 0x842b7846907ee 0xec01280d1009a 0x78400186ae80db 0x1964231847b009a) (w 0x34032846907ee 0x842b7806d0432 0x120a026c0d1004a 0x15d4077804d020e)))) (q (q (q (w 0x19401c85470e5e 0xec0368219001a 0x15bc01280d10096 0x92423f40258042) (w 0xeac05f83c88077 0x861f880210006 0x15740ee85050a8d 0xec2ac404d83ee)) (q (w 0x15e43108021009a 0xfc4246871108f6 0x86012856508d2 0x960e9816d03ad) (w 0x11201dc6870ab9 0xd0c343404585d2 0x1b616481a2809b 0x59a04fc19b02cd))) (q (q (w 0x76c2ae40bf83d6 0x35e1b1849681a3 0x1b543a4841f0449 0xe5400380670d9a) (w 0x8b415781b704a2 0x11d4229845501ae 0x19e420580210c02 0x16ac23f40d78946)) (q (w 0x35e06b85890946 0x17ac0c684230de5 0x41e16b86130882 0x1d2206bc0d70ac9) (w 0x41a086c565081e 0x3e4118839b039e 0xab420780210946 0x3e62b280d70ade)))))))) (q (q (q (q (q (q (q (w 0xd5c083c26304fd 0x128c16b85270736 0x43407c8213081e 0x42a07cc56501ae) (w 0xbbc18e855d01ba 0x35c156846b0412 0x1bc033800d0096 0x42e2b2837501f2)) (q (w 0x30e0ed80c30a45 0x15d2086c3650445 0x41406e80ef0e0e 0x157408685530152) (w 0x42c2b780030186 0x12c0378067001a 0x15941ba80d701f2 0x85404e833c8153))) (q (q (w 0xb9c1e8409d85a6 0x3242f940c388d6 0x3e611d874081af 0x9b2036c64100d9) (w 0x133c2ae4105842e 0x35606a855c8217 0x446327866304fd 0x1572063c0c70ab9)) (q (w 0x3f439741138376 0x6140e18186822b 0x4960ee855c822f 0x1572098c1c50ab9) (w 0x71c2ae414b8392 0x33e067855c82af 0x15720b5c1cb0ab9 0x6f406c416d839a)))) (q (q (q (w 0x36e0de80da81b3 0x157205dc0bb0ab9 0x7642ae40cb8196 0x5260a4855c8347) (w 0x15720dbc5a10ab9 0x5342ae41b98372 0x53e0a7855c829b 0x5420ddc1bd03c5)) (q (w 0x16a42ae4151837a 0x71632d855c8387 0x15720e3c6610ab9 0x19742ae41c98ca6) (w 0x736352855c8397 0x15720e7c5d10ab9 0x1a742ae41d98b4a 0x776394855c83b7))) (q (q (w 0x15720f0c72b0ab9 0x1d642ae41e38ec2 0x7ae3a9855c83d3 0x1572104c1bd0dfd) (w 0x1d0c2ae42138a06 0x8b63d2855c8433 0x157211ec7ad0ab9 0x16f42ae420b8416)) (q (w 0x926328855c848b 0x1572131c3290ab9 0x86c2ae42678842 0x29e0de80a68437) (w 0x1572050c0a10ab9 0x242ae40cd819a 0x5fe0de817e8013 0x15720b1c1bd02c5))))) (q (q (q (q (w 0x8842ae408b8116 0x9b60de82788443 0x157213cc2a70ab9 0x6f40e040238046) (w 0x9ee13e855c8383 0x15720a2c1450ab9 0x1a8c2ae404d809a 0x4160de810484fb)) (q (w 0x49a08bc1170ab9 0xb9c2db4127865e 0xc8404b827e837b 0xb9c22986f7014e) (w 0x3b40984097837a 0x149c01f81e5010a 0x90c3c384590636 0xc7a042c2d7015a))) (q (q (w 0x2b407f800509fe 0xe74042813a800b 0xb9c18181bd05ae 0x36400685b9062e) (w 0xb9c002846b0dee 0x25c3a24085837a 0x254190827f0706 0x2140de800b019a)) (q (w 0x3407e85b88017 0x2160de8797017a 0x10cc199820304fd 0xe6c1ce8271025a) (w 0xc5c01c803f05ae 0x6f417382430b72 0x3422980850016 0x21400580c10dfa)))) (q (q (q (w 0x21400580c1000a 0xb9c18281bd05ce 0x12140db8526800b 0x13fc1c280dd0b36) (w 0xd5c13f8321012a 0x73a005c00506c2 0x3ec2cd800b03ca 0x9fc19080c301ba)) (q (w 0x2e002836106ae 0xc0413587870511 0xb9c0728582807f 0x12a40f28156810b) (w 0xe401f85270ab2 0xb5c005800501fe 0xe1419080dd0246 0xb9c1e884590476))) (q (q (w 0x168c0064039810a 0x1cc411d82e7007e 0x2c00283850072 0xd5c1b0827f05ae) (w 0x1c743a84005800a 0x2e002821d0f42 0xe60ae80f503a9 0xfe32783530749)) (q (w 0x85420d83ff078d 0x19407e8118810b 0x9c0cb8150812b 0x115c1a783c7060e) (w 0x1394139409788aa 0x44c0ab40a787fe 0x2f60638120815b 0x142a060c0c90e01)))))) (q (q (q (q (q (w 0xdc2061c74b0302 0xffc08240e5851e 0xa3c165827e81db 0x41617480c301ff) (w 0x3b2090c33b0691 0xaa413f40ed820a 0x101c2d9826f0522 0x6041748461042e)) (q (w 0x3b607680c30e96 0x30c07680ff03b9 0x1b6413940c385d2 0x3fe0fd854e81db) (w 0x9fc1ad8393075e 0xbc412983ad00ca 0xa3c15d83350182 0x3b416582d70dde))) (q (q (w 0x7143a5804307fe 0x10c00682170186 0x14f2021c74b0186 0x10c060c393021e) (w 0x26c16b82bb0096 0xb2c13f82e90e02 0x85c1378269051e 0x1c02061c33507fe)) (q (w 0x4fc1b882e90f36 0x4bc12883ed02f6 0xe24061830d0026 0x1a9c249827e81db) (w 0x1512082c73f042e 0x26c0fb81050bf2 0xffc02182170eca 0x17e429d410f866a)))) (q (q (q (w 0x85c076810f0112 0x22619a83ff0086 0x15da076c3630515 0x3fe04480ed01fe) (w 0x3439a809b0c55 0x1c02087c0ff0a1a 0x85c037801d04da 0x43c0fb85448247)) (q (w 0x3b407f850d0246 0x3b604483ff0086 0x22407680050af1 0x10dc30785868113) (w 0x740138273079a 0x763b283ff042e 0x1d9400e819f0b0d 0xc4c04e8150803b))) (q (q (w 0x9e19e83ff08f6 0x2762c281fb0aa1 0xcf4139801f004e 0xcac18a837101ca) (w 0x141208105003a 0x22406183ff042e 0x7e044809c803b 0x106414684e50891)) (q (w 0xffc10b801f0926 0x25c31f401f8186 0x85c12980a90946 0x127421c402787fe) (w 0xac4013812f0832 0x8419f825104ca 0x85c061801d003e 0x14341b8401d87fe))))) (q (q (q (q (w 0x7042308067010a 0x58c0bf8701091e 0x10c10b801d000e 0x114406c401d87fe) (w 0xc0c185846105d6 0xffc0218217003a 0x19c390827e803b 0xba4104800d010a)) (q (w 0xc0c069822308c2 0x7e00e83ff042e 0x82400682cb0329 0xffc10b82eb04fe) (w 0x9fc1658282804f 0x9c2ca87008113 0x7c1b6835d0112 0x9e10b83ff003a))) (q (q (w 0xd740138123014d 0xffc10b801d003e 0x74004800c803b 0xb4c14b401f842e) (w 0x11840ec40278112 0x9c00f40898436 0xffc00e8089042e 0x9e1c9853c803f)) (q (w 0xe4c29580590aa9 0x95402182bb004e 0xb6419a87010136 0xffc044800d052e) (w 0x85c00e83030012 0x11c08b801f05d2 0x24044800d007a 0x7400f82e90e02)))) (q (q (q (w 0x302013c21707fe 0x9c137804b0576 0x1c0404d82550086 0xa5c1748303066a) (w 0x24044801f001a 0x2610b83ff003a 0x20a00ec2e904fd 0x6c40b5401f85ae)) (q (w 0x183401a859a804f 0xddc1be8054806b 0x11e261820c807b 0x44202ac61102d5) (w 0x20e09a805986b2 0x22612f829d0dad 0x1782027c0ab009d 0xe0c13f409786ce))) (q (q (w 0xda417a84968137 0xa542b386f90a9a 0xa5407381fd01a2 0x8dc0be409d81a2) (w 0x2760688295013a 0x5b408981490019 0x29e0d181e902ae 0x19ec36281ed02cd)) (q (w 0x29c01680f701d2 0xec1d881c8814f 0x29c2b340a9840a 0x68c10582870152) (w 0x29e0b8820f02fa 0x70c29d80130a85 0x29c1b1849708ba 0x8cc2ba40a7813a))))))) (q (q (q (q (q (q (w 0x1134356409d813a 0xda424d8411076a 0x159c102804f050e 0x29c04e820f03fa) (w 0x1262027c4a102e2 0x6cc108409d81e6 0x7f2027c04f014f 0x13c12985750146)) (q (w 0x4009856e809f 0x7c40d281988147 0x4401984ba8153 0x129a008c25f04b2) (w 0x1562019c0e101d6 0xffc11240ab8312 0x14e02985588183 0x30e05d81130295))) (q (q (w 0x55a056c0bb0159 0x18c2ac40d388be 0x17e064805e80c7 0x25a064c73b0019) (w 0x10342ac40978942 0x1a6099806881b3 0x1562070c1df0ab1 0x10142ac40e58816)) (q (w 0x3ae207855881cf 0x1562076c4010ab1 0xfec2ac40f387ea 0x1c6038855881ff) (w 0x156203ac0750ab1 0x19c2ac406b80d6 0x4160a4855880cf 0x1562087c1690ab1)))) (q (q (q (w 0x68c2ac406f80de 0x34606885588223 0x1562089c1830ab1 0x6142ac4117830e) (w 0x4b60b8816e8247 0x6ea097c17102a5 0x6d43d7413182e2 0x4ee0eb81d101e2)) (q (w 0x11ea01ec03d071d 0x42070c46b01c2 0x24c0fc80b50dd2 0x111c25786190286) (w 0x1b1c1a182050b62 0x1d406c82708023 0x26e1c2809a8127 0x4f205ac0130abd))) (q (q (w 0x1c608e811b00e2 0x11ea0a1c6dd0dd5 0x17f20a4c0eb01a2 0x71a0a8c21507fe) (w 0x3c41f24153843e 0x32c082816c82bb 0x41617381428197 0x170a013c02703a1)) (q (w 0xd5200bc019002e 0x3ac23d401989f6 0x50e072847681d7 0x43e079810f0451) (w 0x1cc41f381a100fd 0xe1412382030746 0x14c25a862e80ff 0x1064110416381da))))) (q (q (q (q (w 0x3b402983cc82cf 0x1444393800c82d3 0x2ac035800c82df 0x3d40b2858c82e3) (w 0x118c02a4165845e 0x1561e683c903fe 0x44405ec1350179 0x92c040417b80ea)) (q (w 0x10602083df07c6 0x18340cd8035017d 0x64c0dc814a817f 0x514029810f0052) (w 0x1322014c0f30756 0xc42a240a5814a 0x56c0ae859a81e7 0xe60d980390c1a))) (q (q (w 0x51a054c3470151 0x9d40198103098a 0x13f40d284f08067 0x29419341038d22) (w 0x2961a1860d03e6 0xe4c01782bd04ed 0x134c26a84f90252 0xba087c34303de)) (q (w 0x50405240118022 0x1b1c1518010814b 0xd5408784f9075a 0x40d681a703de) (w 0x29605280118686 0x2a60f781a70151 0x43e17380cf0e19 0x4a606c80750bfd)))) (q (q (q (w 0x1832057c0af0add 0x506278808f0336 0xc941be83930682 0xd402341478726) (w 0xaf41c5837709e6 0x502023c4fd028e 0xe441c782bd066e 0x15942b784fd008e)) (q (w 0x1440b08178808f 0x394310860e8283 0x52e09985f6828f 0x151a070c0e501c1) (w 0x25c13f415b8e12 0xe7c16a809a82bb 0xad423e403f807e 0x1b6120806c8137))) (q (q (w 0x24a03fc42900fd 0x12b20b0c2cb0476 0x160a0bec0f501e2 0x384010817f8e1e) (w 0x4e4167835281c3 0x161c070815a8307 0x1bc033800c81c3 0x1594004857e80cf)) (q (w 0x38607080a680df 0xc3414280130b11 0x61e0238578830b 0x18740ac82270cc9) (w 0x97409f81ff02f2 0x17602e84190982 0x93a089c1590225 0x2d42b0418985aa)))))) (q (q (q (q (q (w 0x1fe03f815c816b 0x56a05fc3cf017d 0x57605382e700b6 0x5c059813f037d) (w 0x23c06c84b30246 0x74c01a815901e2 0x1aec0ad80750c1a 0x15bc05f85830366)) (q (w 0xfa00bc15d008e 0x154c1b481350cd2 0x16242bc815b03ea 0x5e0fb80a7002e) (w 0xaec13880c104d5 0xc6c1b981910722 0x47405c80c50bae 0x384237813102b6))) (q (q (w 0x5fc00b4035802e 0xd63978034807f 0x36c3aa876704d5 0x11bc098811d006a) (w 0x1cec397801701c2 0x56c28783730482 0x3c01c4035807e 0x3ec07e8039801a)) (q (w 0xd600b815b006a 0x1cc01fc1ad0a5d 0x15e400b815b006a 0x61c173805a806b) (w 0xe201ac03502b6 0x4c408d86e301f6 0x4d4070801708de 0x14ba01cc15b006a)))) (q (q (q (w 0x4c408f81ad00c2 0xd409a801708de 0x2e4062800d01fa 0xea4070815b0072) (w 0xd603680c8802f 0xacc07c83ef0449 0x45434683310322 0x904236800701fa)) (q (w 0xd628380348073 0x6cc28e80170ae9 0x11e030800c802f 0x1dfc382845902d5) (w 0xb9c06782f10006 0x5c2c48219051a 0x15d202dc01702a6 0x18602d85890026))) (q (q (w 0x37c2bc80e30b0d 0x16c0308017019e 0x186079805b8b12 0x5c24c830102d5) (w 0x18bc0b4845b08c6 0x5c029841901da 0x11940b5406d80c2 0x23e00b80d5039a)) (q (w 0x151a037c3ad00dd 0xcc1ed40a780b6 0x160c0af80170c36 0x29c030805d075a) (w 0x2d2019c06d00de 0x1b417880090d82 0x18400980330a76 0xa0202dc58700b6))))) (q (q (q (w 0xdec00b80e701a2 0x18405380210012 0x26019805b0aea 0x33c029811102d9) (w 0x2a42b24033802e 0x15d2021c0090086 0x7e400b85530216 0x24021857900b7)) (q (w 0x10e021803280bb 0x2441b983d70739 0x3dc0fc81ad05a2 0x9fc166800900c3) (w 0x5c04580cf02aa 0xcc02e80430af2 0xda004c0310a8e 0xd9413e403383f2))) (q (q (w 0x4442a34037802e 0x72c3174043802e 0x17600b80ed00a6 0x3b402980630155) (w 0x14c0618171002e 0x10c2a3801701da 0x86c01c800c80c7 0x5c1ff83ab0e76)) (q (w 0x1624008856e80db 0x4603180170012 0x21404c877f063d 0x114c22d845d029e) (w 0x31c344849902d6 0x10640048335015e 0x6f802e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,1351764),(2,123709488275657),(4,1876181),(5,139103322169557),(8,138553833824280),(9,139102516093015),(11,53),(12,27112316966),(13,936836693155233925),(14,117112150016204),(15,8302034749398053027997),(16,2040039),(17,117108995416116),(18,2751643652),(19,90169886015526),(20,609136323244053498928696819752),(23,12396648917279309365264),(24,25),(25,68725315895321),(26,8560329705424642711705),(27,123709354033309),(28,8523404686581333958791),(29,6788856733270719103028),(30,563006584780456012),(31,1179689),(32,74357498236005668642996367),(33,12415467544),(34,120410818715796),(35,689131017068421252),(36,64987179143083960426365063),(38,55615199843208263807565876),(39,1139536065151549513),(41,125905154768936),(42,71335183677927803335647284),(44,1153060607929016480),(45,123709353336918),(46,139103590350888),(47,1013427026496037017),(48,68009936603131134868119593),(49,15368257560),(51,110510717607976),(52,707149264204210309),(53,84121834528808),(54,8523427209528213053593),(55,76473007667795485346504797),(56,67706635002884023475404840),(58,110511187370024),(59,7416370328338242347144),(61,515044717905887632269142720644),(62,539804728798092047554146533511),(63,77380587548292787826516121),(64,16040190086),(65,9445872500154502979737),(68,3726625152293264719880),(69,1013430326977044532),(71,139102516445341),(73,936859236700463144),(74,7933005263191407755399),(75,16980385997),(77,1004416527095701640),(78,9335178522156933349412),(79,459399050513670150),(80,1121523864993734708),(81,16979533911),(82,68725986992169),(86,101165338615860),(88,1466390),(91,2064413),(93,84122639949876),(94,8301863581822665949236),(97,828752501658509364),(99,86321931657268),(101,828746453001601064),(102,120960574447668),(103,117108257234996),(104,136901613223976),(105,138001058529332),(106,117108525670452),(107,959379434061930649),(108,15638011944),(111,1753185),(114,16712015912),(116,6912925769),(117,1121531560635858984),(118,15638241320),(127,128108608430120),(129,222657614880841),(130,74357424376964631934189702),(131,9445777920713568125127),(134,123709353599123),(135,968391031631585332),(136,101715093651496),(137,1044936279625891879),(139,1044936279760896040),(144,3579087227949844643869),(146,136901614051380),(147,121508518396059),(148,959379434061897768),(150,126455515504681),(151,1026915284114505769),(155,1835095),(157,22542538555396),(160,463910896545333255),(161,1139547611432681512),(162,127008962355252),(163,136903627079720),(164,1121531560634777640),(165,7416298266895443984529),(166,125905692565556),(167,125905155432500),(168,125907840344200),(171,101167016345652),(176,968387732828266536),(177,1153060608196116520),(178,6912811015),(179,76473339781261803480842292),(181,97867541938228),(182,101166076821556),(183,8449622213886123122834),(187,127008962699471),(189,8301940143016330559528),(190,26642407428),(192,110511187443849),(193,77380587521268990837203089),(194,8322490455),(196,15101280465),(197,558478243121184796),(206,9076811514592210657427),(210,6510207049),(212,27112316957),(213,9335092958719869878472),(225,990909030103982132),(227,968391031027605556),(231,117110337593396),(237,959367887646335028),(240,968358592548855860),(241,9335065929424986906676),(243,1237051),(245,7859141735599247138868),(254,1736791),(256,1466455),(265,968391031362986036),(268,990910129816936500),(272,71939794170730649237487668),(278,135802035404852),(280,136904567431383),(281,139104865656919),(282,25994783138088232987705348),(284,108312969494662),(286,55615199843208263807606836),(290,135802035273780),(292,828752501926993972),(294,47833453740057),(299,6912892969),(301,563005484463398985),(304,1783478785128644684),(305,611612505554079163135789662260),(307,1139527816062410804),(316,55615199843201665932361757),(317,8301994212603360124980),(322,1753300),(326,139103053717710),(333,81919253839896),(335,8412152194057900466201),(336,56631426293839),(338,1648374095244804134),(342,1753173),(355,237711691251768731144170897416),(370,1823980391019782165),(377,454916894853079117),(428,140754468741339),(448,131407143190700),(460,77681785940469776760602760),(464,131407143452876),(479,1278077),(480,131398552559657),(523,138003139313814),(547,563005484866117705),(563,53332488609865),(580,53332488560657),(586,140754468774075),(597,139104060407995),(600,26374258734),(601,222652312633348),(614,454917444138770437),(620,56631627399209),(623,56631627472937),(627,8412674679794329354372),(635,53332421550148),(636,3318097),(638,53332018831433),(640,6913040431),(701,70126110207819738898301060),(747,968384434159108228),(750,121510330744989),(755,46733808001044),(758,794711),(760,47833655091225),(810,140754468946149),(812,9076843046387410083975),(819,463918596079820825),(820,17249050720),(827,136904768676024),(830,125357748035653),(839,60480052568105),(840,6510305365),(842,558506283218092108),(865,6912786473),(867,68726255427661),(869,59380540940356),(911,6912925737),(920,999917328669024391),(921,1013428127551135879),(934,8301863581822666064020),(935,139103590686940),(942,136904298913976),(943,1013394038529835144),(945,136351858229289),(959,118207768879236),(971,990909029500002437),(977,8560226109437932413073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2744066,get4 s2744066 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2744066 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x5c1ff841900a9 0x10f4121808080ab 0x54416c87a300f6 0x5e40d6804b0a5e) (w 0x15409f814d029e 0x15bc2c1815f00de 0x1b41ff84190012 0x15ba02ac0170712)) (q (w 0x31c013406d8012 0x40c0d44027802e 0x15940af80270aa6 0x5e402b813a804f) (w 0x57c013813f0282 0x12ac0c940278aca 0x6ac0b381450856 0x1be00b84190012))) (q (q (w 0x1bc03680270b05 0x15d4031801100aa 0x240fe40118a8e 0x15d2008c0310022) (w 0x64c21581670146 0x242c484a1092a 0x172013c017028a 0x58a02ac0170222)) (q (w 0x4402a853d0942 0x5c0b54055802e 0x1be00b816c80bb 0x2ea03dc01701a9) (w 0x5c0e14081802e 0x24600b81c6810b 0xea04cc01702ad 0x5c0c5403b802e)))) (q (q (q (w 0x29e00b829e8147 0x782054c01703b5 0x5c0f540ab802e 0x2ce00b8212815f) (w 0x8b205ac0170431 0x5c11e40b9802e 0x2fe00b82448177 0x922060c01704c5)) (q (w 0x5c14d40c5802e 0x28600b80a08193 0x73a066c0170199 0x5c11040d5802e) (w 0x38600b827881b7 0x9ea011c0170045 0x5c0a240e3802e 0x3ce00b826681cf))) (q (q (w 0x22a07bc01703c5 0x5c026408b802e 0x3e600b8124809b 0x33a063c017018d) (w 0x5c06840cf802e 0x14e00b805281a3 0x2b2085c0170221 0x5c06940ad802e)) (q (w 0x30e00b80c281a7 0x5ea065c0170195 0x5c05e4111802e 0x45600b8148817b) (w 0x43a014c0170051 0x89c20b4017802e 0x75c36180dd0caa 0x4433480010aea))))) (q (q (q (q (w 0x1b42c4805502be 0x460088578821f 0x3ec040814b007d 0x11a01fc16f077e) (w 0x11e063811900d2 0x179a034c0dd03ad 0x12cc0e88207002a 0x2340bc801902ca)) (q (w 0x31c08c80470096 0x4e41df815f00d2 0xfc2b281ad0a5e 0x5438f8574802b) (w 0x1b408780630022 0x60c3a740158a8e 0x128401381ad0a5a 0xe0406d40278b12))) (q (q (w 0x150201fc00901ce 0x8c401f8581004e 0x1542508575092a 0x9e2c480010832) (w 0x5bc06080290b05 0x14c076810b0186 0x67413f40298012 0x6c32c8079001a)) (q (w 0x4d4236875f010e 0x6b42a9852f05b6 0x5dc236804103f2 0xa42c183ab07d2) (w 0x440368015004e 0x262a38009050a 0x22008c17d0049 0x63403e40098062)))) (q (q (q (w 0x194024813d025a 0x4bc0114015812a 0x2d40558127031e 0xad400a401b8012) (w 0x6c00680fd0e62 0x5c06780b30596 0x41422c805c802b 0x139c048802b000e)) (q (w 0x2d41ad828d002a 0x1e00480cf05ce 0x139a00ac067022d 0x33c17381610196) (w 0x5e00480b50bba 0x2ba011c10b00e1 0x3f407d82390162 0x244067802301ba))) (q (q (w 0x42c00b40238216 0x15ea011c023002f 0x42c06580ad0bae 0x364012c00900ea) (w 0x4fc19a809c804f 0x31c062803b01a6 0xae1a082f28053 0x3201dc46b0229)) (q (w 0x214066801d047e 0x7609487970126 0x34407584590151 0x3e405f847a807f) (w 0x11e2048041819e 0x15d201ac3f30069 0x1ccc006400b8016 0x25c06580ad04fe)))))) (q (q (q (q (q (w 0x12625083590216 0x162025c4a10105 0x1fc250852d0272 0x14e2508359035a) (w 0x24a02ac0c70e99 0xe6400e4059820e 0x16416b80cf00ea 0x36416b808b01c6)) (q (w 0xbdc09582fa803b 0x176004857e80b3 0x48200ac0d90029 0x542b28489034a) (w 0x14640d782a502b2 0x35428084b109ae 0x15e200ac55303da 0x10c07980150016))) (q (q (w 0x2e2c4823300ba 0x562ba80230a8d 0x1a5436580270cf9 0x15e401582a10d22) (w 0x151c2c483a70092 0x2c2b7805d055a 0x52005c0310012 0x1b1c01e40158712)) (q (w 0x2c00a856f0686 0x4441df401580ba 0x17c1df40238a8e 0x154035877e804f) (w 0x38401ec553017a 0x1594013856f0aea 0x151c00a85790046 0xc4021805d0016)))) (q (q (q (w 0x8e211843e802b 0x17b42bc81110a8d 0x17c09b4027802a 0x15bc01385370216) (w 0x5407480150002 0x14c4085801c804f 0x7e42a4401d83f2 0x17b42bc801d01d2)) (q (w 0x42b7800b004e 0x4019401d802a 0x2e00a800b003a 0x1ba00ac0310085) (w 0x7600a80030192 0x27a012c0ff0049 0x113c00681d1005a 0x32c0f68059015a))) (q (q (w 0x9433e80290aa6 0x2c2c1801d05e2 0x151c00a85750afe 0x5c1df401d8012) (w 0x904065857a802f 0x96004807501fe 0x2ec070803d0af1 0x5c2b780250aca)) (q (w 0x160c2a3801d0b12 0x542ba857f0016 0x2ba005c0310012 0x42c2b780030402) (w 0x2c00080310a8e 0x28402082848017 0x562a3800b01ca 0x162406880b90285))))) (q (q (q (q (w 0xfc1df40178016 0x15bc00180170aca 0x44c12640178016 0x19dc2ba80170456) (w 0x842c180d101ca 0x5e00180150016 0x2c00b81470559 0x5c01d82ac803b)) (q (w 0x19f402640258016 0x2c068857f004a 0x76004801d002e 0x15d2012c0250ac9) (w 0x160c2bc875d0cce 0x7401280d10042 0x2e0058015002e 0x1dfc0068039000d))) (q (q (w 0x23c2ba80b30036 0x2c02385870026 0x360d6800a800f 0x4cc03980770045) (w 0x1a3c212800d0a5e 0x15fc0fc855301ae 0x3600580090aca 0x160c1f983a10881)) (q (w 0x11413f82cb001a 0x12940fc855301ae 0x32402380070b12 0x151c2b2856f0006) (w 0x7c04d852e8007 0x43409a81ad0302 0x2c04580e304fe 0x15d42c38185077e)))) (q (q (q (w 0x151c2b28005008e 0x119404c40038006 0x2c03d80370ec6 0xe001856e800f) (w 0x2c00185ed014d 0xb940d4400d8012 0x1c2a9800b0212 0x15d4077810108de)) (q (w 0x1102002c565000a 0x128c20485830782 0xc00285870042 0x342bc82d70afe) (w 0x15bc004800b0aca 0x4416082608007 0x3c2338393071e 0xb9c05a84e7066a))) (q (q (w 0x16004800b04a6 0x37a003c1a70015 0x3242a38579000a 0x142f880a6800b) (w 0xc004800b0af2 0x16c2c440058ade 0x362a3857501ee 0x2c045818900c1)) (q (w 0x34186804f0b12 0x14001856f0a8e 0x15e2001c0310012 0x160058009014e) (w 0x14bc05181e70295 0x154c06381ad000e 0x6b401740078016 0xd140d4802b09f2))))))) (q (q (q (w 0x36005800304a6 0x15fc00680a5000d 0x151c00480030016 0x1a540b983bc800f) (w 0x40c0d284fd0032 0x19f427b80030016 0xc00385650afe 0x29400540078012)) (q (w 0x142bc80070006 0x8d2002c0030002 0x13340eb80f101ea 0xe9c26f815f09b2) (w 0x2c2bf80350b06 0x15d42b280090006 0xb1a003c0030002 0x3600182050112))) (q (q (w 0x15c00581750275 0x15fc0d6800d00a2 0x96c22380090016 0x15fc1c4804b0b12) (w 0x162006c0090006 0xc005805304ae 0x8140068553016e 0x1c00480030afe)) (q (w 0x1400180010aea 0x401885468003 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h52 h56 h58 h59 h63 h64 h79 h91 h108 h120 h122 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3980 u63 63) u79 79) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u30 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u22 := (R u30 (R u24 (R u21 Z1078 21) 24) 30)
  have u88 := (R u24 Z1182 24)
  have u94 := (R u30 Z1500 30)
  have good : Claims4 f s2744066 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1723,(R u120 Z2686 120),(R u1 Z3 1)⟩,⟨(R (R Z352 u69 69) u79 79),(R u37 Z1906 37),(R u57 Z3111 57),(R (R Z352 u69 69) u79 79)⟩,⟨Z565,Z2161,Z3696,Z565⟩,⟨Z1030,(R u15 Z2400 15),Z4151,Z1030⟩⟩,⟨⟨(R u65 Z65 65),(R Z1760 u97 97),(R u120 Z2794 120),(R u65 Z65 65)⟩,⟨Z463,(R u37 Z1961 37),(R u120 Z3304 120),Z463⟩,⟨(R Z617 u108 108),(R Z2221 u108 108),Z3825,(R Z617 u108 108)⟩,⟨(R u85 Z1167 85),Z2485,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1799,(R u120 (R Z2910 u88 88) 120),(R u65 Z126 65)⟩,⟨Z492,Z2022,Z3418,Z492⟩,⟨Z897,Z2340,Z3933,Z897⟩,⟨Z1316,Z2579,Z1316,Z1316⟩⟩,⟨⟨Z172,Z1845,(R u121 Z2942 121),Z172⟩,⟨(R u27 Z515 27),(R u57 Z2070 57),Z3635,(R u27 Z515 27)⟩,⟨Z946,Z2366,Z4104,Z946⟩,⟨(R (R Z1441 u91 91) u96 96),Z2643,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1728,(R u120 Z2690 120),(R u65 Z21 65)⟩,⟨(R Z404 u88 88),(R u37 Z1911 37),(R (R Z3155 u117 117) u127 127),(R Z404 u88 88)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R Z2168 u122 122),Z3756,(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R Z1041 u88 88),Z2435,(R (R Z4167 u63 63) u127 127),(R Z1041 u88 88)⟩⟩,⟨⟨(R u65 Z70 65),Z1770,(R u120 Z2838 120),(R u65 Z70 65)⟩,⟨Z471,(R u101 Z1985 101),Z3318,Z471⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z2290 37),Z3896,(R (R Z670 u69 69) u79 79)⟩,⟨(R u24 Z1188 24),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u24 Z1188 24),(R u24 Z1188 24)⟩⟩,⟨⟨Z139,Z1809,(R u57 Z2925 57),Z139⟩,⟨Z498,Z2042,Z3500,Z498⟩,⟨Z923,Z2344,Z3949,Z923⟩,⟨(R Z1338 u122 122),(R Z2589 u122 122),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z178,(R Z1865 u108 108),(R u121 Z3027 121),Z178⟩,⟨(R u15 Z519 15),(R u121 Z2096 121),Z3645,(R u15 Z519 15)⟩,⟨Z969,Z2371,Z4115,Z969⟩,⟨(R u30 (R u21 Z1456 21) 30),(R u120 Z2674 120),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1735 u33 33),Z2753,(R u1 Z37 1)⟩,⟨(R u1 Z414 1),(R u101 Z1934 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z414 1)⟩,⟨Z594,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3811,Z594⟩,⟨(R u85 Z1066 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1782,(R u120 Z2887 120),(R u1 Z91 1)⟩,⟨Z477,(R u101 Z1996 101),Z3323,Z477⟩,⟨(R Z723 u94 94),(R u101 Z2313 101),Z3918,(R Z723 u94 94)⟩,⟨Z1235,Z2551,Z1235,Z1235⟩⟩,⟨⟨Z151,(R Z1817 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z151⟩,⟨Z502,Z2048,Z3522,Z502⟩,⟨(R Z930 u81 81),Z2348,Z3958,(R Z930 u81 81)⟩,⟨(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z184,(R Z1869 u108 108),Z3087,Z184⟩,⟨(R u27 (R u15 Z524 15) 27),Z2117,Z3663,(R u27 (R u15 Z524 15) 27)⟩,⟨Z989,Z2379,Z4124,Z989⟩,⟨(R u30 Z1506 30),(R u120 Z2678 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1753,(R u120 Z2790 120),(R u1 Z45 1)⟩,⟨Z455,(R u101 Z1939 101),(R (R Z3209 u94 94) u122 122),Z455⟩,⟨(R Z613 u108 108),(R Z2217 u108 108),Z3820,(R Z613 u108 108)⟩,⟨Z1129,Z2477,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z116 65),(R Z1791 u33 33),(R u120 Z2906 120),(R u65 Z116 65)⟩,⟨Z486,Z2009,Z3351,Z486⟩,⟨Z821,Z2332,Z3929,Z821⟩,⟨(R u121 Z1268 121),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z158,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2938 121),Z158⟩,⟨Z506,(R u120 Z2056 120),Z3602,Z506⟩,⟨Z936,Z2358,(R (R Z4033 u63 63) u127 127),Z936⟩,⟨Z1434,Z2636,Z1434,Z1434⟩⟩,⟨⟨Z288,(R u101 Z1889 101),(R (R Z3101 u108 108) u122 122),Z288⟩,⟨(R u27 Z532 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3670,(R u27 Z532 27)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2387,(R (R Z4140 u63 63) u127 127),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z2682,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1724,Z2687,(R u1 Z9 1)⟩,⟨Z392,(R u37 Z1907 37),(R u57 Z3112 57),Z392⟩,⟨Z567,(R (R Z2164 u108 108) u122 122),Z3745,Z567⟩,⟨(R Z1037 u88 88),Z2409,(R (R Z4153 u63 63) u127 127),(R Z1037 u88 88)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1761 u97 97),(R Z2804 u117 117),(R u65 Z67 65)⟩,⟨Z466,(R u37 Z1969 37),(R u120 Z3307 120),Z466⟩,⟨Z651,Z2276,Z3854,Z651⟩,⟨(R u85 Z1168 85),(R Z2486 u108 108),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1800,(R u120 (R Z2911 u88 88) 120),(R u65 Z128 65)⟩,⟨Z495,Z2029,Z3420,Z495⟩,⟨Z899,Z2341,Z3937,Z899⟩,⟨Z1328,Z2583,Z1328,Z1328⟩⟩,⟨⟨Z175,Z1848,(R u121 Z2943 121),Z175⟩,⟨Z516,(R u57 Z2074 57),Z3639,Z516⟩,⟨(R u27 Z954 27),Z2367,Z4112,(R u27 Z954 27)⟩,⟨(R (R Z1442 u91 91) u96 96),Z2644,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1729,(R u120 Z2691 120),(R u65 Z25 65)⟩,⟨(R Z405 u88 88),(R u37 Z1913 37),Z3158,(R Z405 u88 88)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z2169 u108 108) u122 122),Z3769,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53),Z2437,(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53)⟩⟩,⟨⟨(R u65 Z71 65),Z1773,(R u120 Z2839 120),(R u65 Z71 65)⟩,⟨Z472,(R u101 Z1986 101),Z3319,Z472⟩,⟨(R u30 Z690 30),(R u101 Z2304 101),Z3909,(R u30 Z690 30)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R u121 Z2516 121),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩⟩,⟨⟨Z141,Z1811,(R u57 Z2926 57),Z141⟩,⟨Z499,(R u120 Z2043 120),Z3505,Z499⟩,⟨Z924,Z2345,Z3950,Z924⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z2591 u122 122),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨Z181,(R Z1866 u108 108),(R u121 Z3028 121),Z181⟩,⟨(R u27 Z520 27),(R u121 Z2100 121),Z3649,(R u27 Z520 27)⟩,⟨Z972,Z2372,Z4116,Z972⟩,⟨(R u32 (R u30 Z1501 30) 32),Z2675,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1749,Z2770,(R u1 Z39 1)⟩,⟨(R u1 Z415 1),(R u101 Z1936 101),(R Z3205 u122 122),(R u1 Z415 1)⟩,⟨Z597,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3813,Z597⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z92 1),Z1785,(R u120 Z2890 120),(R u1 Z92 1)⟩,⟨Z479,(R u101 Z1998 101),Z3325,Z479⟩,⟨Z814,Z2325,Z3922,Z814⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2560,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z155,Z1818,(R u121 Z2935 121),Z155⟩,⟨Z503,(R u120 Z2049 120),Z3524,Z503⟩,⟨(R Z932 u81 81),Z2353,(R (R Z3960 u63 63) u127 127),(R Z932 u81 81)⟩,⟨(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z185,(R Z1870 u108 108),Z3096,Z185⟩,⟨(R u27 Z528 27),Z2124,Z3665,(R u27 Z528 27)⟩,⟨(R u24 Z990 24),Z2382,Z4125,(R u24 Z990 24)⟩,⟨(R u30 Z1507 30),(R u120 Z2679 120),(R u30 Z1507 30),(R u30 Z1507 30)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1754,(R u120 Z2791 120),(R u65 Z62 65)⟩,⟨Z459,Z1958,(R (R Z3210 u94 94) u122 122),Z459⟩,⟨(R Z614 u108 108),(R Z2218 u108 108),Z3821,(R Z614 u108 108)⟩,⟨(R u24 (R u21 Z1130 21) 24),(R Z2482 u108 108),(R u24 (R u21 Z1130 21) 24),(R u24 (R u21 Z1130 21) 24)⟩⟩,⟨⟨(R u65 Z117 65),Z1796,(R u120 (R Z2907 u88 88) 120),(R u65 Z117 65)⟩,⟨Z488,Z2011,Z3412,Z488⟩,⟨(R (R Z824 u79 79) u96 96),Z2333,Z3930,(R (R Z824 u79 79) u96 96)⟩,⟨(R u121 Z1271 121),(R (R Z2566 u58 58) u178 178),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z159,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2939 121),Z159⟩,⟨Z510,(R u120 Z2057 120),Z3613,Z510⟩,⟨(R u27 Z941 27),Z2361,Z4048,(R u27 Z941 27)⟩,⟨Z1435,Z2639,Z1435,Z1435⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1891 101),(R (R Z3102 u108 108) u122 122),(R Z298 u69 69)⟩,⟨Z542,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3689,Z542⟩,⟨Z1018,(R u15 Z2389 15),Z4141,Z1018⟩,⟨(R u30 Z1519 30),Z2683,(R u30 Z1519 30),(R u30 Z1519 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1726,Z2688,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z402 u88 88),(R u37 Z1908 37),(R u121 Z3137 121),(R Z402 u88 88)⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R (R Z2166 u108 108) u122 122),Z3746,(R (R (R Z586 u16 16) u28 28) u140 140)⟩,⟨(R Z1038 u88 88),Z2413,Z4165,(R Z1038 u88 88)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1763 u97 97),Z2806,(R u65 Z68 65)⟩,⟨Z469,(R u37 Z1970 37),(R (R Z3313 u96 96) u127 127),Z469⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z2278 37),Z3866,(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1171 85),(R Z2487 u108 108),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1801,(R u57 Z2923 57),(R u65 Z129 65)⟩,⟨Z496,(R Z2034 u56 56),Z3488,Z496⟩,⟨(R (R Z904 u17 17) u22 22),Z2342,Z3938,(R (R Z904 u17 17) u22 22)⟩,⟨(R (R Z1336 u94 94) u122 122),Z2586,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨Z176,Z1851,(R u121 Z2944 121),Z176⟩,⟨(R u15 Z517 15),(R u57 Z2080 57),Z3641,(R u15 Z517 15)⟩,⟨(R u27 Z956 27),Z2368,(R (R Z4113 u63 63) u127 127),(R u27 Z956 27)⟩,⟨(R (R Z1445 u91 91) u96 96),Z2645,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1732,(R u120 Z2692 120),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z406,(R u101 Z1932 101),(R u30 Z3168 30),Z406⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z2170,Z3773,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨Z88,Z1774,(R u120 Z2842 120),Z88⟩,⟨Z474,(R u101 Z1987 101),Z3321,Z474⟩,⟨Z698,(R u101 Z2310 101),Z3911,Z698⟩,⟨(R u32 (R u24 Z1199 24) 32),Z2541,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩⟩,⟨⟨Z149,(R Z1813 u97 97),(R u57 Z2927 57),Z149⟩,⟨Z500,(R u120 Z2045 120),Z3519,Z500⟩,⟨Z927,Z2346,Z3951,Z927⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z2593 u122 122),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨Z182,Z1867,(R u121 Z3039 121),Z182⟩,⟨Z521,(R u121 Z2102 121),Z3651,Z521⟩,⟨(R (R Z983 u81 81) u91 91),Z2373,Z4122,(R (R Z983 u81 81) u91 91)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z2676,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1750,(R (R (R Z2776 u22 22) u53 53) u56 56),(R u1 Z43 1)⟩,⟨(R u65 Z434 65),(R u101 Z1937 101),(R (R Z3206 u94 94) u122 122),(R u65 Z434 65)⟩,⟨Z599,Z2213,Z3816,Z599⟩,⟨(R u85 Z1108 85),Z2465,(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1787 u33 33),(R u120 Z2893 120),(R u1 Z102 1)⟩,⟨Z480,(R u101 Z1999 101),Z3327,Z480⟩,⟨Z816,Z2329,Z3923,Z816⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z156,Z1822,(R u121 Z2936 121),Z156⟩,⟨Z504,(R u120 Z2051 120),Z3525,Z504⟩,⟨(R Z933 u81 81),Z2354,Z4025,(R Z933 u81 81)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z187,(R u37 Z1879 37),(R (R Z3099 u108 108) u122 122),Z187⟩,⟨(R u27 (R u15 Z529 15) 27),Z2135,Z3666,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u24 Z995 24),Z2383,(R (R Z4132 u63 63) u127 127),(R u24 Z995 24)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R u120 Z2680 120),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1755,(R u120 Z2792 120),(R u65 Z63 65)⟩,⟨Z460,(R u37 Z1959 37),(R u120 Z3301 120),Z460⟩,⟨(R Z615 u108 108),(R Z2219 u108 108),Z3823,(R Z615 u108 108)⟩,⟨(R u24 (R u21 Z1133 21) 24),(R Z2483 u108 108),(R u24 (R u21 Z1133 21) 24),(R u24 (R u21 Z1133 21) 24)⟩⟩,⟨⟨(R u65 Z118 65),Z1797,(R u120 (R Z2908 u88 88) 120),(R u65 Z118 65)⟩,⟨Z489,Z2016,Z3413,Z489⟩,⟨(R (R Z827 u79 79) u96 96),Z2335,Z3931,(R (R Z827 u79 79) u96 96)⟩,⟨Z1288,(R (R (R Z2567 u52 52) u58 58) u178 178),Z1288,Z1288⟩⟩,⟨⟨Z161,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2940 121),Z161⟩,⟨Z512,Z2064,Z3632,Z512⟩,⟨(R u27 Z944 27),Z2362,(R (R Z4049 u63 63) u127 127),(R u27 Z944 27)⟩,⟨Z1436,Z2641,Z1436,Z1436⟩⟩,⟨⟨Z333,(R u101 Z1895 101),(R (R Z3104 u108 108) u122 122),Z333⟩,⟨Z547,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3690,Z547⟩,⟨Z1023,(R u15 Z2391 15),Z4146,Z1023⟩,⟨(R u30 (R Z1525 u22 22) 30),(R u120 Z2684 120),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1727,Z2689,(R u65 Z19 65)⟩,⟨(R Z403 u88 88),(R u37 Z1910 37),(R u121 Z3138 121),(R Z403 u88 88)⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),(R (R Z2167 u108 108) u122 122),Z3747,(R (R (R Z587 u16 16) u44 44) u140 140)⟩,⟨(R Z1040 u88 88),(R (R Z2432 u79 79) u127 127),(R (R Z4166 u63 63) u127 127),(R Z1040 u88 88)⟩⟩,⟨⟨(R u65 Z69 65),Z1765,(R (R (R Z2830 u53 53) u56 56) u63 63),(R u65 Z69 65)⟩,⟨Z470,(R u37 Z1972 37),Z3317,Z470⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z2287 37),Z3868,(R (R Z668 u69 69) u79 79)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R u57 Z2490 57),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1808,(R u57 Z2924 57),(R u65 Z130 65)⟩,⟨Z497,(R Z2035 u56 56),Z3495,Z497⟩,⟨(R (R Z908 u17 17) u22 22),Z2343,(R (R Z3939 u63 63) u127 127),(R (R Z908 u17 17) u22 22)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z2588 u122 122),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨Z177,Z1857,(R (R u121 Z2945 121) u122 122),Z177⟩,⟨(R u27 (R u15 Z518 15) 27),(R u121 Z2093 121),Z3642,(R u27 (R u15 Z518 15) 27)⟩,⟨(R Z959 u17 17),Z2369,Z4114,(R Z959 u17 17)⟩,⟨(R u30 (R u21 Z1452 21) 30),Z2646,(R u30 (R u21 Z1452 21) 30),(R u30 (R u21 Z1452 21) 30)⟩⟩⟩,⟨⟨⟨Z35,(R Z1734 u33 33),Z2693,Z35⟩,⟨(R u1 Z408 1),(R u101 Z1933 101),(R u30 Z3178 30),(R u1 Z408 1)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3810,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1062 85),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1775,(R (R Z2858 u117 117) u127 127),(R u1 Z90 1)⟩,⟨Z475,(R u101 Z1995 101),Z3322,Z475⟩,⟨(R Z722 u94 94),(R u101 Z2311 101),(R (R Z3917 u63 63) u127 127),(R Z722 u94 94)⟩,⟨(R (R u24 (R Z1205 u22 22) 24) u56 56),Z2547,(R (R u24 (R Z1205 u22 22) 24) u56 56),(R (R u24 (R Z1205 u22 22) 24) u56 56)⟩⟩,⟨⟨Z150,(R Z1814 u97 97),(R u57 Z2928 57),Z150⟩,⟨Z501,Z2046,Z3521,Z501⟩,⟨Z929,Z2347,Z3952,Z929⟩,⟨(R u27 Z1355 27),Z2594,(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩,⟨⟨Z183,(R Z1868 u108 108),Z3052,Z183⟩,⟨(R u27 Z522 27),(R u121 Z2106 121),Z3661,(R u27 Z522 27)⟩,⟨(R (R Z984 u81 81) u91 91),Z2374,(R (R Z4123 u63 63) u127 127),(R (R Z984 u81 81) u91 91)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z2677,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1752,(R (R (R Z2777 u22 22) u53 53) u56 56),(R u1 Z44 1)⟩,⟨(R u65 Z437 65),(R u101 Z1938 101),(R (R Z3207 u94 94) u122 122),(R u65 Z437 65)⟩,⟨Z605,Z2215,Z3817,Z605⟩,⟨(R u85 Z1109 85),Z2475,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1788 u33 33),(R u120 Z2899 120),(R u1 Z104 1)⟩,⟨Z484,(R u101 Z2000 101),Z3328,Z484⟩,⟨Z818,Z2330,Z3928,Z818⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z157,Z1831,(R u121 Z2937 121),Z157⟩,⟨Z505,(R u120 Z2054 120),Z3546,Z505⟩,⟨(R Z934 u81 81),Z2356,Z4032,(R Z934 u81 81)⟩,⟨(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2630,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z287,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3100 u122 122),Z287⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3668,(R u27 (R u15 Z531 15) 27)⟩,⟨(R u24 Z1001 24),(R u15 Z2386 15),Z4139,(R u24 Z1001 24)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z2681,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1758,(R u120 Z2793 120),(R u65 Z64 65)⟩,⟨Z462,(R u37 Z1960 37),Z3302,Z462⟩,⟨(R Z616 u108 108),(R Z2220 u108 108),Z3824,(R Z616 u108 108)⟩,⟨(R u21 Z1142 21),(R Z2484 u108 108),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1798,(R u120 (R Z2909 u88 88) 120),(R u65 Z125 65)⟩,⟨Z491,Z2020,Z3417,Z491⟩,⟨Z883,Z2336,Z3932,Z883⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2577,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z163,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2941 121),Z163⟩,⟨(R u15 Z513 15),(R u57 Z2067 57),Z3633,(R u15 Z513 15)⟩,⟨(R u27 Z945 27),Z2365,Z4103,(R u27 Z945 27)⟩,⟨Z1440,Z2642,Z1440,Z1440⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3105,(R (R Z347 u69 69) u79 79)⟩,⟨(R (R Z559 u79 79) u91 91),Z2152,Z3694,(R (R Z559 u79 79) u91 91)⟩,⟨Z1029,(R u15 Z2395 15),(R (R Z4147 u63 63) u127 127),Z1029⟩,⟨Z1712,(R u120 Z2685 120),Z1712,Z1712⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
