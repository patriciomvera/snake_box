import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2744256 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040468655) (lf 6510321741) (lf 11274993704)) (node (lf 918828891648401540) (lf 3959840795) (lf 57731273498665) (lf 125359358771296)) (node (lf 1794203) (lf 15369609413) (lf 17248813248) (lf 1794203)) (node (lf 810742502202318980) (lf 13893165199) (lf 3260747) (lf 810742502202318980))) (node (node (lf 2483101701) (lf 106114751783081) (lf 69825498701903) (lf 12080472116)) (node (lf 7674638256168252850316) (lf 12685107381) (lf 15906480301) (lf 1925240)) (node (lf 14966546575) (lf 14564237449) (lf 3162395) (lf 14966546575)) (node (lf 468400752277372964) (lf 14027432081) (lf 3309923) (lf 468400752277372964))) (node (node (lf 2617319431) (lf 3959857203) (lf 8302034753247350751392) (lf 14228676692)) (node (lf 5704425491) (lf 1581121) (lf 130857723101360) (lf 5704425491)) (node (lf 1581217) (lf 1794255) (lf 3244331) (lf 1581217)) (node (lf 876591) (lf 50583239802948) (lf 98965710602256) (lf 876591))) (node (node (lf 1140924421) (lf 12819308695) (lf 486445941139210276) (lf 1597566)) (node (lf 5838659591) (lf 9445602264933327044768) (lf 8255135803) (lf 5838659591)) (node (lf 55528088969221) (lf 14832738445) (lf 3277119) (lf 55528088969221)) (node (lf 15906250925) (lf 15034163412) (lf 548899) (lf 15906250925)))) (node (node (node (lf 155655) (lf 16040583343) (lf 15101305051) (lf 11275165736)) (node (lf 13892722831) (lf 104466222637210) (lf 893035) (lf 15033368672)) (node (lf 12684845197) (lf 15369543813) (lf 3227907) (lf 12684845197)) (node (lf 56628003282983) (lf 1712209) (lf 3211601) (lf 56628003282983))) (node (node (lf 4630683653) (lf 12953460911) (lf 12913288357382577635406) (lf 12885450816)) (node (lf 1543675923) (lf 12685058221) (lf 69826438291503) (lf 1543675923)) (node (lf 855771900466610318) (lf 118760544960648) (lf 3178789) (lf 855771900466610318)) (node (lf 97318121824421) (lf 1843409) (lf 3309933) (lf 97318121824421))) (node (node (lf 4765048839) (lf 1482805) (lf 9445746396616225063072) (lf 15033983072)) (node (lf 5704687637) (lf 35738221944865) (lf 1007715) (lf 5704687637)) (node (lf 15101075617) (lf 1679437) (lf 3178801) (lf 15101075617)) (node (lf 1925295) (lf 120960776315076) (lf 116557896908816) (lf 1925295))) (node (node (lf 92918464454791) (lf 1368215) (lf 129757741613220) (lf 14227914836)) (node (lf 2214780949) (lf 581699) (lf 7315628093) (lf 2214780949)) (node (lf 88255274378863047984037892) (lf 6376005711) (lf 3178821) (lf 88255274378863047984037892)) (node (lf 15906349229) (lf 8255168603) (lf 15033172003) (lf 15906349229)))) (node (node (node (lf 9518817198302440767492) (lf 35737416622121) (lf 15101305037) (lf 105565196386356)) (node (lf 2951623176328392572936) (lf 4094124085) (lf 1941739) (lf 15772450916)) (node (lf 14832607373) (lf 1630279) (lf 3326211) (lf 14832607373)) (node (lf 11745435815) (lf 1513254010252525584) (lf 3178845) (lf 11745435815))) (node (node (lf 10000375941) (lf 11879686313) (lf 1843297) (lf 123158187999296)) (node (lf 5570224147) (lf 1432179870104240174) (lf 16040714415) (lf 5570224147)) (node (lf 999903581619536014) (lf 745549) (lf 3309861) (lf 999903581619536014)) (node (lf 792726454291169416) (lf 5839167571) (lf 3285391) (lf 792726454291169416))) (node (node (lf 11208351879) (lf 29140413874196) (lf 59930162520133) (lf 1597542)) (node (lf 14295408787) (lf 35738289045536) (lf 811059) (lf 14295408787)) (node (lf 319523) (lf 6241755205) (lf 3227955) (lf 319523)) (node (lf 3288703013) (lf 990910679573102740) (lf 9664512016) (lf 3288703013))) (node (node (lf 9731907717) (lf 12953526441) (lf 61029808365607) (lf 14228111444)) (node (lf 1476558856) (lf 1630403) (lf 7248511036) (lf 1476558856)) (node (lf 125905692598437) (lf 5302181903) (lf 3162439) (lf 125905692598437)) (node (lf 7449485359) (lf 14967070875) (lf 1925155) (lf 7449485359)))) (node (node (node (lf 1597587) (lf 35737416605713) (lf 53332690034775) (lf 12080300084)) (node (lf 114908697043081) (lf 4094074925) (lf 7315693613) (lf 1925222)) (node (lf 990895282853200012) (lf 12027664488512300269574) (lf 3326217) (lf 990895282853200012)) (node (lf 1384489) (lf 123709085573265) (lf 3277151) (lf 1384489))) (node (node (lf 13221798021) (lf 12953460905) (lf 53332622835744) (lf 15772155968)) (node (lf 10403111059) (lf 1581247) (lf 15906513073) (lf 10403111059)) (node (lf 6510092321) (lf 1695949) (lf 3260711) (lf 6510092321)) (node (lf 385069) (lf 5839151123) (lf 3187075) (lf 385069))) (node (node (lf 7305658333200028598407) (lf 103366442524836) (lf 59930162274341) (lf 1925315)) (node (lf 14295670933) (lf 141300197728433) (lf 1007707) (lf 14295670933)) (node (lf 29140078370853) (lf 14832771277) (lf 3178813) (lf 29140078370853)) (node (lf 7315234853) (lf 51682885648406) (lf 9664708624) (lf 7315234853))) (node (node (lf 11611021453) (lf 4228358203) (lf 495453140528414758) (lf 876630)) (node (lf 155037179535378) (lf 55531042021381) (lf 69827176546398) (lf 155037179535378)) (node (lf 99517413499013) (lf 14027448519) (lf 3342663) (lf 99517413499013)) (node (lf 7449600047) (lf 6510321755) (lf 105564391079976) (lf 7449600047))))) (node (node (node (node (lf 155653) (lf 12819226791) (lf 6241820749) (lf 123156577386536)) (node (lf 1216014783430647814) (lf 4501284810151336230938) (lf 66527500754985) (lf 15033221216)) (node (lf 14698111123) (lf 13758931077) (lf 3162371) (lf 14698111123)) (node (lf 1026919682631073957) (lf 16040845519) (lf 3293515) (lf 1026919682631073957))) (node (node (lf 4630585349) (lf 97318524493969) (lf 69825364451415) (lf 15772057652)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 1067481769849749676) (lf 1032299)) (node (lf 12819030159) (lf 14564335753) (lf 3195163) (lf 12819030159)) (node (lf 468396903785332744) (lf 15101206733) (lf 3178861) (lf 468396903785332744))) (node (node (lf 4764803079) (lf 3557187603) (lf 9445746397716005191840) (lf 704579)) (node (lf 46732801122323) (lf 35738356260913) (lf 1153052362329948336) (lf 46732801122323)) (node (lf 1843361) (lf 1925327) (lf 3260715) (lf 1843361)) (node (lf 876603) (lf 50583239802900) (lf 105562780467216) (lf 876603))) (node (node (lf 2751537157) (lf 1564857) (lf 130307497435301) (lf 14227783764)) (node (lf 1252047976952643590) (lf 9445602263833815416992) (lf 8255283293) (lf 1252047976952643590)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 3309887) (lf 55528894341157)) (node (lf 12684992677) (lf 1794139) (lf 1597475) (lf 12684992677)))) (node (node (node (lf 286727) (lf 16040452239) (lf 14832853205) (lf 15771959336)) (node (lf 11745222791) (lf 1548349) (lf 909419) (lf 15033417824)) (node (lf 14832328845) (lf 125908377247941) (lf 3252619) (lf 14832328845)) (node (lf 56627600613383) (lf 53331750412305) (lf 3244369) (lf 56627600613383))) (node (node (lf 4630814725) (lf 11879702673) (lf 15101321435) (lf 13087801408)) (node (lf 3422724115) (lf 1564735) (lf 61029808201775) (lf 3422724115)) (node (lf 999887088542466190) (lf 118761216065672) (lf 3195173) (lf 999887088542466190)) (node (lf 101716705222823) (lf 15101206673) (lf 3342701) (lf 101716705222823))) (node (node (lf 10134560903) (lf 33538661720085) (lf 6913040483) (lf 15301640259)) (node (lf 46732801122309) (lf 292768064666468384) (lf 1007699) (lf 46732801122309)) (node (lf 15100813457) (lf 5436448837) (lf 3211569) (lf 15100813457)) (node (lf 1925307) (lf 120960776315028) (lf 9664380944) (lf 1925307))) (node (node (lf 9731907719) (lf 104465954029718) (lf 15369535652) (lf 14227955796)) (node (lf 1543675913) (lf 680003) (lf 8188166236) (lf 1543675913)) (node (lf 88255274414894044026257412) (lf 7449747535) (lf 3227973) (lf 88255274414894044026257412)) (node (lf 1433647) (lf 4501428942933745877018) (lf 15301640227) (lf 1433647)))) (node (node (node (lf 1106053) (lf 26941189333009) (lf 14832804045) (lf 12080144436)) (node (lf 97316511015053) (lf 35738221977645) (lf 1958123) (lf 15301804132)) (node (lf 846764701211852940) (lf 56630687948871) (lf 3350935) (lf 846764701211852940)) (node (lf 11342766215) (lf 15101206735) (lf 3293533) (lf 11342766215))) (node (node (lf 11074117765) (lf 12953460909) (lf 53332690051105) (lf 125357211287616)) (node (lf 3025491222364862709779) (lf 1432213954964701230) (lf 131407344681134) (lf 3025491222364862709779)) (node (lf 1318945) (lf 745551) (lf 3326245) (lf 1318945)) (node (lf 828755251310133384) (lf 6107603027) (lf 3309935) (lf 828755251310133384))) (node (node (lf 11208417415) (lf 32988905898004) (lf 59930162520101) (lf 876611)) (node (lf 117110136283283) (lf 35738154827808) (lf 679987) (lf 117110136283283)) (node (lf 417827) (lf 7315497029) (lf 3277107) (lf 417827)) (node (lf 4094042157) (lf 52232641470535) (lf 9664552976) (lf 4094042157))) (node (node (lf 11342520453) (lf 106115288703145) (lf 56631493189671) (lf 15033172054)) (node (lf 2147663880) (lf 1613893) (lf 69827243663455) (lf 2147663880)) (node (lf 99517145063557) (lf 7449862223) (lf 3211591) (lf 99517145063557)) (node (lf 4228243495) (lf 122060556427418) (lf 983075) (lf 4228243495)))) (node (node (node (lf 106662426886276) (lf 35737416572945) (lf 69825498701915) (lf 123157382692916)) (node (lf 6493974569610265067656) (lf 11658630518499585720364) (lf 13429720636300764741676) (lf 983142)) (node (lf 990895282853150860) (lf 12027736546106338197510) (lf 3293455) (lf 990895282853150860)) (node (lf 26940786663461) (lf 14027448465) (lf 3318163) (lf 26940786663461))) (node (node (lf 7231862348606289805445) (lf 11879653521) (lf 53332488618016) (lf 12885884992)) (node (lf 84672462880915) (lf 12953575599) (lf 17248690353) (lf 84672462880915)) (node (lf 53330676293649) (lf 1679555) (lf 3326247) (lf 53330676293649)) (node (lf 483373) (lf 102157552558725185994768402) (lf 3219847) (lf 483373))) (node (node (lf 1122313) (lf 103366442524820) (lf 486445941139456068) (lf 983107)) (node (lf 117110136283269) (lf 7121298999747529801888) (lf 1007675) (lf 117110136283269)) (node (lf 55528357437477) (lf 15906513101) (lf 3277117) (lf 55528357437477)) (node (lf 7315365933) (lf 47834259308566) (lf 11274616867) (lf 7315365933))) (node (node (lf 13758505101) (lf 4094124083) (lf 468430992672604198) (lf 1925206)) (node (lf 155037179789339) (lf 11953868503918561476612) (lf 69827176546366) (lf 155037179789339)) (node (lf 125906229502117) (lf 14966989007) (lf 3162443) (lf 125906229502117)) (node (lf 11879702695) (lf 6241869909) (lf 11274838056) (lf 11879702695))))) (node (node (node (node (lf 286725) (lf 11745419407) (lf 12839366271999406669900) (lf 125355600674856)) (node (lf 9731956871) (lf 12819341499) (lf 66527500738601) (lf 15033262176)) (node (lf 14698373275) (lf 15369674949) (lf 3187075) (lf 14698373275)) (node (lf 1026915284316102788) (lf 16040714383) (lf 3342667) (lf 1026915284316102788))) (node (node (lf 1409392645) (lf 11879702697) (lf 69825364418639) (lf 12080578612)) (node (lf 7674638256168252833928) (lf 12953559221) (lf 1957999) (lf 1925246)) (node (lf 14966841495) (lf 118761216065732) (lf 3326235) (lf 14966841495)) (node (lf 468400752277372936) (lf 123709085556881) (lf 3195245) (lf 468400752277372936))) (node (node (lf 2617434119) (lf 3959840787) (lf 9445746397716005126304) (lf 1597526)) (node (lf 3556941829) (lf 35738356260897) (lf 140753461969072) (lf 3556941829)) (node (lf 12953329809) (lf 1925339) (lf 3309867) (lf 12953329809)) (node (lf 10994736881380318609442) (lf 46734747664404) (lf 9664225296) (lf 10994736881380318609442))) (node (node (lf 2751602697) (lf 1515671) (lf 15839568068) (lf 123159530176596)) (node (lf 1237139) (lf 1597507) (lf 8255283261) (lf 1237139)) (node (lf 55528894275589) (lf 1695823) (lf 3326271) (lf 55528894275589)) (node (lf 11611185293) (lf 6376104027) (lf 14227767331) (lf 11611185293)))) (node (node (node (lf 548871) (lf 8781505959783715618958) (lf 123709890928845) (lf 11275272232)) (node (lf 13892968591) (lf 35738222026805) (lf 876643) (lf 15301656676)) (node (lf 12684796045) (lf 125908377182341) (lf 3260675) (lf 12684796045)) (node (lf 10846892702916925472774) (lf 53331750395921) (lf 3293521) (lf 10846892702916925472774))) (node (node (lf 10000343173) (lf 106114751766697) (lf 15101321423) (lf 116561118134336)) (node (lf 1812127763) (lf 69823350956091) (lf 13503516619794991923246) (lf 1812127763)) (node (lf 999903581619568790) (lf 118761216049288) (lf 3227941) (lf 999903581619568790)) (node (lf 97318121824393) (lf 1712273) (lf 3211631) (lf 97318121824393))) (node (node (lf 11208302727) (lf 32988906012708) (lf 106993846205060452603936802) (lf 15302418532)) (node (lf 10182981059645083369476) (lf 35738289143856) (lf 1007667) (lf 10182981059645083369476)) (node (lf 15101075617) (lf 6241787981) (lf 3326257) (lf 15101075617)) (node (lf 128655344124076) (lf 118761551593620) (lf 123154966773776) (lf 128655344124076))) (node (node (lf 11342520455) (lf 12953526453) (lf 61029942616135) (lf 15772319828)) (node (lf 2214764553) (lf 811075) (lf 8188166204) (lf 2214764553)) (node (lf 99517413531813) (lf 6375989319) (lf 3293509) (lf 99517413531813)) (node (lf 3288719399) (lf 14967087323) (lf 835619) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 35737416605737) (lf 1008927827197329612) (lf 13087703092)) (node (lf 97316511015049) (lf 4362575925) (lf 1941613) (lf 15301853284)) (node (lf 990879889287708812) (lf 56630151012359) (lf 3178761) (lf 990879889287708812)) (node (lf 11745419399) (lf 1712335) (lf 3342685) (lf 11745419399))) (node (node (lf 13221601413) (lf 11879686289) (lf 53332622934096) (lf 12885737536)) (node (lf 10134659219) (lf 12953575611) (lf 16040960209) (lf 10134659219)) (node (lf 4362346513) (lf 745539) (lf 3211559) (lf 4362346513)) (node (lf 828759099802173576) (lf 5704933395) (lf 3342703) (lf 828759099802173576))) (node (node (lf 13355901063) (lf 103915996881045) (lf 59930430971973) (lf 1925187)) (node (lf 12147925125) (lf 106115691421857) (lf 67076786634802) (lf 12147925125)) (node (lf 811043) (lf 7315628109) (lf 3309875) (lf 811043)) (node (lf 7315267629) (lf 52232641372183) (lf 15771762704) (lf 7315267629))) (node (node (lf 11342585993) (lf 105565532881064) (lf 61029808136231) (lf 15301640278)) (node (lf 2147647496) (lf 55531042086981) (lf 69827243532351) (lf 2147647496)) (node (lf 125906229469349) (lf 7449731087) (lf 3227975) (lf 125906229469349)) (node (lf 7449468967) (lf 1810525) (lf 1032227) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 11215841098488869093392) (lf 53332690001999) (lf 125356405981236)) (node (lf 7674566190327676371080) (lf 106115557187765) (lf 15906676941) (lf 1032294)) (node (lf 10403111055) (lf 13893165191) (lf 3178773) (lf 10403111055)) (node (lf 22542605918217) (lf 15101206733) (lf 3342687) (lf 22542605918217))) (node (node (lf 1105927) (lf 12953460881) (lf 141302345490649) (lf 12885934144)) (node (lf 1220629) (lf 1564859) (lf 140753462198480) (lf 1220629)) (node (lf 1297089473536073744) (lf 1925325) (lf 3162411) (lf 1297089473536073744)) (node (lf 876589) (lf 1744981) (lf 9663963152) (lf 876589))) (node (node (lf 1140924423) (lf 101167217803412) (lf 486445941139456036) (lf 1597560)) (node (lf 1237015) (lf 9445602264933595545760) (lf 8523833435) (lf 1237015)) (node (lf 29139809902597) (lf 15906480325) (lf 3211583) (lf 29139809902597)) (node (lf 11879686309) (lf 51682885550102) (lf 12080021539) (lf 11879686309))) (node (node (lf 13758472325) (lf 4094124059) (lf 495453140528185382) (lf 983126)) (node (lf 1269907) (lf 11953940561512599404548) (lf 69827176415294) (lf 1269907)) (node (lf 125905692565637) (lf 14027448463) (lf 3195211) (lf 125905692565637)) (node (lf 12819243183) (lf 53332555767885) (lf 13087604776) (lf 12819243183))))) (node (node (node (node (lf 548869) (lf 16040452263) (lf 123709890978005) (lf 11275124776)) (node (lf 11745239183) (lf 12819325083) (lf 1925227) (lf 15772418144)) (node (lf 10403094669) (lf 14295801989) (lf 3195139) (lf 10403094669)) (node (lf 1368103) (lf 8781650092566125265038) (lf 3178833) (lf 1368103))) (node (node (lf 2483200005) (lf 106114751783057) (lf 12913288357932669026382) (lf 12080627764)) (node (lf 1204243) (lf 12953559213) (lf 69826438291535) (lf 1032312)) (node (lf 14966841487) (lf 114362498449544) (lf 3326241) (lf 14966841487)) (node (lf 468400752277356552) (lf 14027432081) (lf 3244397) (lf 468400752277356552))) (node (node (lf 4764917767) (lf 11289668610479358230546) (lf 9445746397715736690848) (lf 15033172035)) (node (lf 5704425477) (lf 35738356162593) (lf 140753327751344) (lf 5704425477)) (node (lf 15100813457) (lf 1053962173398220994) (lf 3326251) (lf 15100813457)) (node (lf 1925293) (lf 50583239688212) (lf 13087408144) (lf 1925293))) (node (node (lf 9740061023700435124228) (lf 1564839) (lf 15839568036) (lf 125358553464916)) (node (lf 1237127) (lf 565315) (lf 8255152189) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 5436465223) (lf 3350935) (lf 88253503491431971867082756)) (node (lf 15906218149) (lf 6376087635) (lf 704547) (lf 15906218149)))) (node (node (node (lf 548883) (lf 1450033) (lf 15101305045) (lf 11275321384)) (node (lf 927837190414786694) (lf 4362575931) (lf 1007723) (lf 15301697636)) (node (lf 14832607381) (lf 8412670172895966150788) (lf 3293443) (lf 14832607381)) (node (lf 10847144907794593103878) (lf 1513262256791076940) (lf 3277139) (lf 10847144907794593103878))) (node (node (lf 11074084997) (lf 97318390276241) (lf 123160269373646) (lf 12885606464)) (node (lf 3422740499) (lf 69823350956079) (lf 13503584176538449985582) (lf 3422740499)) (node (lf 999903581619568782) (lf 647245) (lf 3260709) (lf 999903581619568782)) (node (lf 828759099802173604) (lf 15101206673) (lf 3244399) (lf 828759099802173604))) (node (node (lf 13355786375) (lf 32988906012692) (lf 1876069) (lf 835651)) (node (lf 12147925139) (lf 35738289143840) (lf 811091) (lf 12147925139)) (node (lf 303139) (lf 7315529805) (lf 3195187) (lf 303139)) (node (lf 1417261) (lf 120960574849172) (lf 125353990062096) (lf 1417261))) (node (node (lf 92918464454789) (lf 12416622761) (lf 61029808365639) (lf 14228062292)) (node (lf 2147663892) (lf 1614019) (lf 8188035132) (lf 2147663892)) (node (lf 95119098552453) (lf 7449731143) (lf 3342661) (lf 95119098552453)) (node (lf 4228259887) (lf 14832853147) (lf 876579) (lf 4228259887)))) (node (node (node (lf 1597575) (lf 26941055115281) (lf 1826911) (lf 116560312827956)) (node (lf 97316510998665) (lf 4362575917) (lf 7315693645) (lf 876646)) (node (lf 990895282853200020) (lf 56630687883271) (lf 3211529) (lf 990895282853200020)) (node (lf 95668787273862) (lf 15101206735) (lf 3211615) (lf 95668787273862))) (node (node (lf 11074183301) (lf 106114751733905) (lf 53332622934048) (lf 12885778496)) (node (lf 10403094675) (lf 12953575599) (lf 17248919761) (lf 10403094675)) (node (lf 6509830161) (lf 12175328519692063703106) (lf 3227943) (lf 6509830161)) (node (lf 828759099802157192) (lf 6107619411) (lf 3252619) (lf 828759099802157192))) (node (node (lf 13356032135) (lf 846777897163456660) (lf 57731139018789) (lf 1597547)) (node (lf 14295408773) (lf 106115557171377) (lf 1040507) (lf 14295408773)) (node (lf 1351717) (lf 14027432133) (lf 3326259) (lf 1351717)) (node (lf 4094009381) (lf 51682885648454) (lf 9664659472) (lf 4094009381))) (node (node (lf 9731940485) (lf 1531963) (lf 495453140528414790) (lf 835670)) (node (lf 155035032051730) (lf 46734412128261) (lf 69826438225983) (lf 155035032051730)) (node (lf 125905424130181) (lf 4058707078566841466894) (lf 3293511) (lf 125905424130181)) (node (lf 4228243471) (lf 53332555817045) (lf 98967321215016) (lf 4228243471)))) (node (node (node (lf 1409359877) (lf 11215908654132681342992) (lf 69825498701911) (lf 12080431156)) (node (lf 7674638247921714299016) (lf 12953559227) (lf 15906676909) (lf 983147)) (node (lf 12819062927) (lf 113263053914246) (lf 3277079) (lf 12819062927)) (node (lf 26940786647049) (lf 1712333) (lf 3228003) (lf 26940786647049))) (node (node (lf 1543577607) (lf 7084346957107568115856) (lf 141302345474265) (lf 14227767363)) (node (lf 3556941843) (lf 1564847) (lf 140753462198448) (lf 3556941843)) (node (lf 1319057) (lf 1695939) (lf 3195179) (lf 1319057)) (node (lf 483375) (lf 51132995510293) (lf 92368640737296) (lf 483375))) (node (node (lf 2751537159) (lf 103366241058964) (lf 468429893160960036) (lf 1032259)) (node (lf 5838659603) (lf 9445602264933595480224) (lf 8523833403) (lf 5838659603)) (node (lf 55528894308389) (lf 13758931085) (lf 3244351) (lf 55528894308389)) (node (lf 12685025453) (lf 15101272277) (lf 12885426211) (lf 12685025453))) (node (node (lf 13758734477) (lf 4228341811) (lf 66527500755045) (lf 1032278)) (node (lf 1532059) (lf 14295867589) (lf 17248821441) (lf 1532059)) (node (lf 125906229436549) (lf 14966972615) (lf 3244363) (lf 125906229436549)) (node (lf 11879702671) (lf 6510321749) (lf 116559507521576) (lf 11879702671))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa6189841d07ad 0x3540bc82a904ad 0x3540b9825682f3 0x1ab626b84fc8d57) (w 0x44a357c3b107b1 0xf02358c1e303ca 0xe1a359c4eb0996 0x804216813100aa)) (q (w 0x324127405583fa 0x1ad620084368403 0xd1a047c20b011d 0xf62105c42d0856) (w 0xec41e146b789a6 0x1aee132825a8d73 0x73229cc5b10a71 0x11da15ac2b50576))) (q (q (w 0x52431d46bd8896 0x16ec2be46bf8d12 0xf5c26584f88d83 0x1b1617f83c88d87) (w 0x5b40ba86910399 0x1b2623f86808d8f 0x732291c5bb0a45 0xbfc1e846cb845a)) (q (w 0x1b3e11c82e28d9b 0xcdc2a2859b0b05 0x34c12d46d1838a 0xdc41ba86c28da7) (w 0xdd60b6825686e3 0x151e0e285130a8d 0x1b0e15c819304d5 0x73236ac4d108bd)))) (q (q (q (w 0x197400d46d783ba 0x1b660c8826a8cbb 0x13f236dc3b10789 0x134c1e246dd89ba) (w 0x15162a281c48dbf 0x6d2081c10307e5 0x57c12946e18472 0xe2402d832c8dc7)) (q (w 0x1b9e26b84ee8dcb 0xdfc374c3f1085d 0x11aa1bfc1310252 0xe7c19646eb860a) (w 0x133427742ff85fe 0x1bbe20f83d68ddb 0x12b419b86c10b59 0x1bce0ab81a08de3))) (q (q (w 0x150437ac5b70a11 0x1bd42bf46f78022 0x4c237ac3370022 0x125427646f9827e) (w 0x1bf62db857e8df7 0x13b237fc4c908b9 0xec437747018516 0x1c1609d843a8e07)) (q (w 0x1442383c15f08bd 0x125427545118a26 0xf04267845a8a27 0x1c2e067825a8e13) (w 0x13ba386c15f0341 0x4e421b470f852a 0x1c4e06483c28e23 0x12f238ac3ff0e21))))) (q (q (q (q (w 0x12f425184c503c2 0x83c14a82d283c3 0xb8415382b48e2f 0xa7c16e471985c6) (w 0x13aa38dc1cd056a 0x132c1e1471d89ae 0x142c28480108e3f 0x94426983c28a13)) (q (w 0x1c8609c80f48a17 0x12fc262835b0945 0x128e07f812c86b7 0x16d2391c06501e5) (w 0xd4c27547258a8e 0x1bde37b81c48e4f 0x93a394c17b04b1 0x1c3c14a80c9099a))) (q (q (w 0x15062a081c48e1f 0x1cae1e184cb09d5 0x116a396c4cd09d5 0x15fc19b472f8992) (w 0xa7614e81cc8aff 0xa8615482a10399 0x132c27747318c72 0x4fc05247338782)) (q (w 0x1cde0f1825a8e6b 0x13f239cc0c904a1 0x140c008473b899a 0x32407a45038a0a) (w 0x1cf615c82da8a0b 0x1ae239fc2a104b5 0x1ce23a0c3ff0192 0xb6a3a1c14f02a6)))) (q (q (q (w 0x4041a34745828a 0x37405e80ee8e8f 0x1d2e1d883da8e93 0x7e425682ad0e49) (w 0x3ca392c4f909fa 0x107c21b474d80b6 0x1d4606280f48e9f 0x45a37dc2950df5)) (q (w 0x1bb4127475381fa 0x14862dc85208eab 0x2823abc4d30ddd 0x107c3074759846a) (w 0x3f405d475b8c02 0x40408b475d81a2 0x1d8605b812a8ebf 0x165a3b1c21b05a5))) (q (q (w 0x10a621483370d82 0x1d1a14ec2a30539 0x82c098812d0702 0xbcc1e842a385e2) (w 0x944268845c8d83 0x96401b86ba8e8f 0x1d9604380a28d77 0xa7e14f82a70399)) (q (w 0x1d9e25384a90da1 0x1c6a3b4c3a90659 0x1c6638c82330452 0x112238dc2290539) (w 0x188c105439d873a 0x8cc15a420b8c2a 0x8323b5c2dd05c6 0x3fc144420d810e)))))) (q (q (q (q (q (w 0xb401782568edb 0x1dc607f81168edf 0x4236bc1fd0dad 0xadc14e45118a22) (w 0x4c215bc2e305c2 0x2140514773810e 0x1dde1d484c68eeb 0x11e23bcc17f04b9)) (q (w 0x1cdc12e477b8896 0x9ac10281308e6f 0xebc052477d857e 0x1e06225847a8eff) (w 0xb823c1c3a90655 0x11923c2c149056a 0x9aa3c3c49d0602 0x135c27d47898572))) (q (q (w 0xcdc37e856a8f17 0x1c6c3b546fd85fa 0x7940c242b7856e 0xe14047471b8066) (w 0xe1624984b2811f 0xc3a18fc2f1063d 0x122424d430f85de 0x6360a8818c8937)) (q (w 0x91a0c7c151031d 0xbac1dd424782a6 0xbf617382fc8777 0xc6a18cc2e90631) (w 0x53c0b3431b85d2 0x12be24584ae82cf 0x12b217dc2e705f5 0x123422644ad8916)))) (q (q (q (w 0x5a60a78168889b 0x1b0a0b5c14f02d5 0x99435d44b381ce 0xa8e0a182a28d77) (w 0x1d9a1b8c42506e1 0x7fc02a46c38916 0x7fe287801080ab 0x42283c5070021)) (q (w 0x14f40e240118a1a 0x143e29f81c48a1b 0x91a0e2c5430389 0x154c123453d8aa2) (w 0x150e2a782468a7f 0x91a2a7c555048d 0x15ec19b42478aae 0x154e2be83368aa3))) (q (q (w 0xcda2aac581066d 0x161419b45578b06 0xeee2c783ba866f 0x11322bdc59f0899) (w 0x16e42b8444d8b42 0x14362dc850c8ae3 0x14aa2a8c5b90aa1 0x16ec2d2452b8b76)) (q (w 0x141e2dd85068afb 0x150a287c5bb0a1d 0x16ec2a945438b76 0x14b62db852c8aa7) (w 0x15aa29bc5b70a6d 0x16dc2ba456b8b6e 0x14f62db853c8aeb 0x14ba2bdc5b70af5))))) (q (q (q (q (w 0x16c4008452f8b62 0x7162d881c48023 0x146a2aac5b10aa9 0x166c2b6451b8b36) (w 0x15de2cd85768adb 0x164a2c0c59b0b19 0x166c0ff45838b36 0x155e2cd855683ff)) (q (w 0x14ca2b2c5670ac9 0x159c29245338ace 0x14ee2b3853a8a4b 0x149a28cc5670a31) (w 0x159c2a645278ace 0x91e2b382468a9b 0x6a2b3c6590035 0xbbc00d433f867e))) (q (q (w 0x16162f1801a85df 0x6a2c6c6570035 0xbc400d42e585ca 0xcee19d801a85e3) (w 0x6a2c7c5fd0035 0x190400d45938c9a 0x167e315801a8b37 0x6a2d0c6610035)) (q (w 0x194400d45a58c8a 0x16de324801a8b63 0x6a2dcc6150035 0x641a3401b8b8e) (w 0x5600a83468033 0x12ca00bc017068d 0x554226434784e2 0x12ce0aa857a889b)))) (q (q (q (w 0x11822bdc15f0e8d 0x1b54126446182be 0x90437b45bb82be 0x93c0ae85c78486) (w 0xc1419645e384a6 0xbc0c245fd8752 0x197230ac25d0e6e 0x1a8400a80170032)) (q (w 0x7541a986d08c57 0x190622e845f0912 0x962322c17304b9 0x15a417d4649806e) (w 0x95c38d811a8c9b 0x117426484ea8ca3 0xed41d986f48caf 0x95c0ab845e8cb3))) (q (q (w 0xf1c1e080bd099e 0x1b5636f824e8cc3 0x166a36ec41b0db9 0x2b407c46df819e) (w 0x5440a781a0815b 0x1d9e22884d48e8f 0x1cf23b5c0bd0789 0x106c21b478d8266)) (q (w 0x4fc2e1478f87ee 0x5c00c859e8f23 0x5c2d04793802a 0x2923cac6a5002a) (w 0x1dd23cbc07700e2 0x9b416d477580d6 0x1e36136878c8f33 0x17aa3cdc2b90f31))))))) (q (q (q (q (q (q (w 0x1e760a7815508ba 0x117c136815704b1 0x1e7e17382ed0c96 0x13b23d0c3ff0875) (w 0xa6a3d1c489091e 0x47408947a58ab2 0x123c27547a78136 0x151413c84fa8f53)) (q (w 0xbea214c5570852 0x136c27747ab80c6 0x1e5c3ba865c8f5b 0x7bc0f884fa8f5f) (w 0xbac17383c08f63 0x1ed60a0879a8f67 0x17c07980450345 0x87c28685488f6f))) (q (q (w 0xe442a885868a93 0xbec288856e8f73 0x96a3ddc2e70052 0x147406647bd84da) (w 0x2f43de47bf8a06 0x83615f820c8f83 0x15023e1c48d08b9 0x1f1e13f87c58a7a)) (q (w 0x125c10f854d066d 0x13ac3d881d30912 0x135c373841b0842 0xae41528798843f) (w 0x1e6613d84d48a9b 0x178432982ed0a92 0x87c3d881d305d6 0x1ea210fc4d70dce)))) (q (q (q (w 0xda43dc85498912 0x13ac24b841b0876 0x11ec25647a989ae 0x114023842908a6) (w 0x304071800b0f6e 0x1ea403280f501e6 0x147c37381d30f62 0x1ecc2ab85b30aaa)) (q (w 0x135c27584970836 0x2e2a4843b06d2 0xbb42a0853d09a9 0xa3c17585e1001e) (w 0x1ec42a4821f0f52 0x87e37381d309ae 0x147c07180010199 0x2a42a885550a3a))) (q (q (w 0x3343cf8628819b 0x19410d80f501e6 0xda42a48249043e 0x1b9c145841b0876) (w 0x2c26b84eb092e 0x3360e984f08017 0x38e24b82f50e11 0x13aa10fc28f0f59)) (q (w 0x10a624b834b0e5e 0x11ea28ec45309a9 0x7b43bd451f808e 0x31c07a45b383e2) (w 0x112c22e472f80c6 0xf1c17a86588f3f 0x11da3d4c7b30786 0x1f261b687b786e6))))) (q (q (q (q (w 0x116a28fc0450a3d 0xcc41c847cb8896 0x122c27c47cd8666 0x137c27e47cf891e) (w 0xa9412b47d1855a 0x116a3eac26d0fa7 0x112c28f47d786aa 0x1f6e1d683268fb3)) (q (w 0x108421c836b09f1 0x1f0e24487c28fbb 0x14723efc2ad059d 0x2a43df451d89c6) (w 0x1f8e01c82ee8fc3 0x68a39ac71b0e69 0x2c41e147e5804e 0x5c2c940b18182))) (q (q (w 0x3323f3c0150032 0x18c0d340cd83aa 0x8a40e647e982c2 0x1fb606c83ce8fd7) (w 0x1e4a3f7c30f064d 0x14242c547938c72 0x1943d483910182 0x1c222c5c7b300be)) (q (w 0x13aa384c34b069e 0x15fc1e083e908b2 0x2c402285090cb2 0x162c07981a7034a) (w 0xda43d9872f0a92 0x1224246845a808b 0x162e26f84fa8163 0x1966044839b0141)))) (q (q (q (w 0x1ea62ab85a90935 0x15fa3f8c5b50959 0xa5c37b47f38aea 0x1fd626c84ee8def) (w 0x15123efc28f0fbd 0x1b423fbc211042a 0x1fe61688297055e 0x155c3ef87f705a6)) (q (w 0x135c20083f90fba 0x18bc33c86430bce 0x1ff615782d08ff7 0x87c214800b0ff1) (w 0x19e432185e70dce 0x10dc20d843b06d2 0x19fc3fd8675090a 0x11433147f98c5e))) (q (q (w 0x5400b85a4808b 0x1ef23fdc67b0032 0x200615287ff81b2 0x1ffa401c3ff0cc6) (w 0x2c21480450516 0x200c21b843b0dce 0x12143fc867f0bce 0xa943c6400b8cea)) (q (w 0x18bc09b85cb047a 0x1eba005c00b0272 0x15841594045827e 0x1e363e886d08ac3) (w 0x117a3d7c3b30781 0xd3c27547f98896 0x8f40a282de8fff 0xe541cf862a9007)))))) (q (q (q (q (q (w 0x201e03b80a0900b 0x15fa005c00b0cf9 0x1e52404c4210836 0x117a3cac6a50032) (w 0xffc21b480b8336 0xe361c6843a901b 0x1cca3f5c2330fd5 0x1752407c6610516)) (q (w 0x8ac0504811847a 0x205606982f09027 0x13e2324c64904b5 0x1ec08d481789ae) (w 0x8ac04380a09033 0x1cfe06c873e9037 0xf0240ec29705a5 0x1ecc31f481f88aa))) (q (q (w 0x1f263e484389043 0x126c17e856d0b51 0xf0c0ed80291047 0x115622a87ae904b) (w 0x1ace24b82f50d65 0x209e1b5836708ed 0x86416947c98f92 0x20a60ec81668433)) (q (w 0x20ae17c80c7078d 0x612416c29509d9 0xe4c223482f860a 0x12742634831885a) (w 0x20d60ca826a9067 0xbf2417c307105d 0x119a41bc5030ad2 0x95a41cc49f02f6)))) (q (q (q (w 0x39c2c7483b830a 0x33c2c7483d81ca 0x210641783d0907f 0x21021b8c37106ed) (w 0x144098437787be 0xaa4394484184d6 0x210e06a87788e53 0xb4a41fc0d5107d)) (q (w 0x111a066c297019a 0xbdc1e348458752 0xbde2a985070806 0xf9e1f283e70785) (w 0x191c27f814d056d 0xf04136865507fe 0xf12423c2e705d6 0xb9c17588498192))) (q (q (w 0x212c42386129097 0xb7414386d6908f 0x135c26a428785c6 0x1b5e1ff87b285bb) (w 0x213606b830707a1 0x4c2427c3a90881 0x121422f4851811a 0xbac17486ee90a7)) (q (w 0x215e0ba81ae90ab 0xf6a42cc3970881 0x4c242dc2eb05d2 0x57c429437d86fa) (w 0x1112429c2ed05ce 0xa1c12b485d89fe 0x5d41398256850f 0x218618283cc90bf))))) (q (q (q (q (w 0x96a428c42d10a1 0xc142344863854a 0x219e425863e90cb 0xb42434c8550c8d) (w 0x534222486b8436 0x21be182846490db 0x18fa438c23b0989 0x11fc3254847908e)) (q (w 0x103c41048738c9e 0xa9442f482187ea 0x21d603280f490bf 0x110243bc30507a1) (w 0x50c2204879885a 0x10241f9487b8822 0x21fe14a824c90fb 0x292440c3ff0e1d))) (q (q (w 0x10ea1d3c3a700f6 0x11a2372c0f50dca 0x11fc22d488382ae 0x11a2442c2ed05ce) (w 0xf5c3214887893e 0x222617582e909ee 0x197a445c1f5095d 0x223617582e90dde)) (q (w 0x602447c537031d 0x2234321489183ca 0x224e1ef8646911b 0x212c31f888d911a) (w 0x13ce279865e912b 0x1f1c167827b0f89 0x194e00786530bc2 0x85416888890565)))) (q (q (q (w 0x150c29c855d031a 0x3432981bb0a7e 0x18fa007c1f5001e 0x3a432383c507be) (w 0x13cc26a800f0272 0xbac174847708f6 0x18fa007c2ed05ce 0x197c1e2841f1126)) (q (w 0x9bc0ba825d017a 0x120c23f85fb0c96 0xba41ed83d7001e 0x184c32182e705d6) (w 0x96a007c64f112a 0x5d412e44f384de 0x2234423454384de 0xb3a007c00f0c52))) (q (q (w 0x642cd4653852a 0x1f163368017002a 0xcda365c2210d95 0x602423c35507ca) (w 0x7d40c648898072 0x1cca446c47708f6 0x34c05d473387fe 0x1d8605a87609127)) (q (w 0x13ba2e3c5c7049d 0x103436248958532 0x9340ec84f08d8b 0x107c35748978532) (w 0x176c2a185ea9133 0x161244dc48308fe 0xa942ef489d81ce 0x22862f882a0913f)))))))) (q (q (q (q (q (q (q (w 0xf3c451c3f50dcd 0x5cc01681b2914b 0x9bc05a8269113a 0x229e09b843884d3) (w 0x22a613788a104b1 0x64413581fd035d 0x22a6134826f1152 0x644455c2bf04d5)) (q (w 0x64c05b8584915b 0x73415e826b0512 0xdc12a816d115a 0x9bc2f882691152) (w 0x9ac072889c816f 0x5cc4508191057e 0x2dc137825b04ba 0x129410685bc816f))) (q (q (w 0x11e4107821b04d3 0x54443185df0e8e 0x226c05b85db02aa 0x1c6a44ec5f30bda) (w 0x27c260832708c6 0x16c18885bd075a 0x1d1c0d1847b0436 0x176c0aa814f02a2)) (q (w 0x17cc44d80b7113e 0x96c103820503f6 0x27e44e85ed04ba 0x11e4032820f04d1) (w 0x54406e80f10e8e 0x120c04f80bd02aa 0x17cc05b85db0bda 0x1f6c2de42059156)))) (q (q (q (w 0x194103c2f30622 0x68c1e2847b00b6 0x5540a781510762 0x34c2c242698906) (w 0x65413485e501b6 0x2f42f685e7040a 0x2dc2ed85f3013e 0x86c02d8206813f)) (q (w 0x1d1c0d183c508f6 0x120c06c85e50762 0x176c0aa814f02a2 0x2f413685df016e) (w 0x179c2f685f3013e 0x81626b85f4832b 0xc142f283b109aa 0xc9c24a879f0bd6))) (q (q (w 0x12942de83ad0982 0x83c10d805b0622 0x1d1c0d1847b08f2 0x5540a7815302a2) (w 0x2dc2ed889b040f 0x9b42ef85e7032a 0x27e2f685f3013e 0x65623283f50a25)) (q (w 0x2dc2ed84830bd9 0x81c2f642698be6 0x117c2f542078bbe 0xf7c19682f3060a) (w 0x5540a783b10bca 0x9a4103446385ba 0x118a103c0b70bb6 0x118e0aa81530756))))) (q (q (q (q (w 0x83c27e82ab0e89 0x68c03285bd0e8e 0x176c134814f02a2 0x17c414e826d016e) (w 0x107c26b85f5013e 0x81c2fa84630bd2 0x68c03285bd00b6 0x176c134814f02a2)) (q (w 0x161204fc5e7016e 0x2de00a80170032 0x13e20a8c5550775 0x1ae2103c4d7083e) (w 0x126c276426987fe 0x117424b82fa8777 0x5540a7800508be 0x118e24a8464800b))) (q (q (w 0x144e1828195079d 0x17c4209840b016d 0x161607483dc816f 0x107421a843706ce) (w 0x2dc1e883df0bd2 0xbcc2b4855106ca 0x117c24b800509d2 0x178428985eb0f3a)) (q (w 0x55426a83b70bde 0x54c128824d017a 0x179404f85dd029e 0x17ac23f85ec800b) (w 0xf3a05bc3cf060a 0xc140ca4155860a 0x1423f85eb016e 0x17cc12880bd0bda)))) (q (q (q (w 0x27c2ee85e5029e 0x1772002c20502a6 0x16002809f0e86 0x1b0204fc3ff0785) (w 0x88c3b240b7817a 0x54e20f8710829f 0x11220cac2bf0261 0x8160a483a907be)) (q (w 0x1f741b384cb0ddd 0x144e09c82d28447 0x16f60a583ab0f2d 0x1132002c0050bcd) (w 0xbb4259444d85da 0x176e1ef85fc8967 0x1f622eec47f0f01 0x122442345df88fe))) (q (q (w 0x179623f879e8bc3 0xada2f3c4030d65 0x4d443542b784da 0x38e20180e28bd3) (w 0x10a22f5c34d0e11 0x1214346434d869a 0x1d42eb44298906 0x1ac2df45ed8c1a)) (q (w 0x11fc2e845ef907e 0xff419b45f18b9e 0x112c38343fd87ee 0x68a2fac47f0be7) (w 0x20da2fec18b00be 0x16042d4468d800a 0xee406f83da8d67 0x1c1e34887e68d83)))))) (q (q (q (q (q (w 0x3d407980a90f75 0x37c1ec4709800a 0x103c0a684488e23 0x112627f83a907be) (w 0x1bd23a1c4850c1d 0x1abc1eb80df0626 0x165c21346f5800a 0x197c35187458aa6)) (q (w 0x1e0606d88148e8f 0x1a3419b83fb0781 0xf023cec0050a22 0x1bda3ecc4030e4e) (w 0xf0c1e084ef0052 0x7440b546f7800a 0x5400c801a8fb7 0x9aa3f3c5d5002e))) (q (q (w 0x15ea40ac2b904e2 0x4d410c48378192 0x137421184f88433 0x226e0a3812a908f) (w 0x1b4244ec5790635 0x227e0028423084a 0x52100c2410401 0x1c92450c3a50732)) (q (w 0x143614725800a 0x178e00285e28d87 0x140a320c0050c81 0x140084503800a) (w 0x141e00285068023 0x1422288c0050a21 0x140ff4509800a 0x1516002854483ff)))) (q (q (q (w 0x15022a3c0050a8d 0x142864541800a 0x143e002850e8a1b 0x1e320e2c0050389) (w 0x14368478d800a 0x1f1e00287c68da3 0x1efa3fbc0050fed 0x143f047bf800a)) (q (w 0x1eee00287ba8fc3 0x171a17bc00505ed 0x7fc2a24005800a 0x19d40af86008b8f) (w 0x22be1c284c09153 0x145603385030a29 0x14de2a085370319 0x6400a80170b6d))) (q (q (w 0x144419b48b18d0e 0x15442c884049167 0x15860e285608b23 0x15fa45ac26f04b1) (w 0x12b245bc41d0832 0xea425e41f183e2 0x21ba45cc4910926 0x14342b448bb8922)) (q (w 0x15fc2ba831a917b 0x20460328810917f 0x19b41ff81370875 0xe2445c88bb1162) (w 0x1f9c2488493097a 0xcf41a28343047a 0xffc3e083c69173 0xbcc44483050cda))))) (q (q (q (q (w 0xb64458846508ce 0x12440e388b909fe 0x1a4419e83450686 0x1f0640881a685b3) (w 0x188a408c8110c15 0x20440d3815f04da 0xb643058481041e 0x120410787c09173)) (q (w 0x9623e0c60b05b2 0x1f063e08157054a 0x12041078811034d 0x188c30582d902be) (w 0xb6611c88b90f82 0x1fc23e0c5111139 0xb6434c47f18a8e 0x2046207844485b3))) (q (q (w 0x4ec44ec23b0ba9 0x1a4436384669173 0x72e24881cb0392 0x1752460c13905a1) (w 0xb42461c23b026a 0xb6431c820f026a 0x230c31c489d913a 0x18e410782d305b2)) (q (w 0x1d2413548c385b2 0xa54311826f04b6 0xaac461828b058a 0x1d2616c8639113a) (w 0x227616c82950c71 0x12f42ea83890e09 0x18e424884930476 0x9c0b3470585b2)))) (q (q (q (w 0x75c0ed845c9187 0x231e1d684bc918b 0x13a416682af0f8d 0x76426a83c10182) (w 0x116c22f83b10db6 0x1a4433685f50896 0xc9c1798309060e 0xd0c0098071063e)) (q (w 0x1a6424184d7090e 0x19ec10782d90c72 0x226c04981148beb 0x19b436d80bd01fa) (w 0x51c21f843d07be 0xcf4233830e8127 0x3f4449443f8922 0x22ec34885f30c46))) (q (q (w 0x16c0d38157087e 0x83c17980930656 0x4aa049c6990906 0xc9404a843d01fa) (w 0x159c0728093064e 0x19ec0a38343063e 0xa5c36840938bea 0x109421184a9051e)) (q (w 0x1f6435684fb059a 0x4c433682ab0762 0x1954243843d07be 0x18e426b8699041e) (w 0x10943ce409585b2 0x113c1eb80df018e 0xec43ec874b0db6 0x121c19e866d061e))))))) (q (q (q (q (q (q (w 0x10f617984d70caa 0xaac12f81090251 0x105c31184fd01b2 0x103c34884410be6) (w 0xbcc21e88bb105e 0x27418880950ed2 0x39c035808500b2 0x51c2fa8093007a)) (q (w 0xebc25e84d70cf6 0x8fc24884930d0e 0x182c24181c9038e 0xb6435086990e92) (w 0xeb428084bc8127 0x12440e481c7047e 0x24c3a484310926 0xaac37c409385b2))) (q (q (w 0x10f60eb82d2812b 0x1502049c0930d49 0xfec27545678a5a 0x6b40cb45f589b2) (w 0x6a423341ad809a 0xcaa37cc0930922 0x71c11f83ad035a 0x24c0e4819700ae)) (q (w 0x254168474985b2 0xf7c343842f0272 0x83c1a283430e92 0xb6431c81c7047e) (w 0x24c0cb805100a6 0x22d431140538392 0x4e4169828b052a 0xb6431c81a9041e)))) (q (q (q (w 0x1e0a04ac09300a6 0xc4404a868707be 0x14c37c86910bba 0x72404981ad030e) (w 0x6a423440538d32 0x254184843e812b 0x11fc30586910352 0x24c34c84910906)) (q (w 0x1c5c31c434380a6 0x964311434585b2 0x83c16983450516 0x175409a81a90356) (w 0xb6431c80930476 0x14c22787ee868b 0x8fc0d683af00ae 0x4c0e3833d05b2))) (q (q (w 0x24c0e48345032e 0x1a4421f846880af 0x4c029849100ae 0x6840ab81c9032e) (w 0x83c04981870c16 0x15e3438343068a 0x1a3423d83150df9 0x30c1a984c909b2)) (q (w 0x1ccc27784f10052 0x195424382950eaa 0x113c34c8093030e 0x19b41ff82d90c72) (w 0x119a0e3c05700a6 0x12440e5860b0de6 0x113c0498187041e 0x8fc0e38622847f))))) (q (q (q (q (w 0xbcc14a8732838f 0x182c0e580950c46 0x124422781c70906 0x14c33686990126) (w 0x25616c863900ae 0x19b425d83ff0e09 0xbcc193805700a6 0x227445c82d2838f)) (q (w 0xb6431c8057041e 0x61c107870d0c16 0x254348847f0126 0x4e402b41cb8d32) (w 0x71a11fc2d90c72 0x177418881c9035a 0x61c34c80950d22 0xffc33041ad8126))) (q (q (w 0x11fc029866d035a 0x1a6404a869100ae 0x24c0d581cb0c46 0xa2c11f82d28357) (w 0xb6431c820f0356 0xb6409c86388357 0x12bc27b8436835b 0x9e42a385b507fa)) (q (w 0x6b416982d103f2 0x6ac30581a102b6 0x19b41078655090e 0x17743bd836f00a6) (w 0xb6431c805708fe 0x61c34c80950d22 0x13b2029c6a10126 0x124c25f405789ae)))) (q (q (q (w 0x1b0a049c0530922 0x57c126409587f2 0x6b620f84348357 0x19ea0e3c0c90da9) (w 0x175409b8439083e 0x14c2608389075a 0x1a1c35284910926 0x116a0e4c63909fe)) (q (w 0x9320e5c45f1052 0x129c27c423f8482 0x31417d42d98842 0x24a18ac73904a2) (w 0xa43f040938392 0xcf628685a28393 0x112c2ef83d51119 0x13041d485008687))) (q (q (w 0xb0402984910926 0x10fe072875c868b 0x119e06f80c101e1 0x121e0b082f908bd) (w 0x12be0c583170bb9 0x124c25f83450125 0x117a029c0530922 0x7d42a34093804e)) (q (w 0x1abc07486b8868b 0x37c07085108923 0x136c14884ec8927 0x12fe17986da8977) (w 0x12461ff84911019 0xb822eac1390ca5 0xab42a2460b84e2 0xae43054623855e)))))) (q (q (q (q (q (w 0x18e61d887d88c17 0xcda1c6c4010719 0x7e423c46538832 0x4ec435465583e6) (w 0x19b61b7879c8cc3 0x19ee02f80e101e1 0x1a1e02180490349 0x124c1ed86918636)) (q (w 0x1a662a983370ae6 0x1a8606a80cf0b25 0x73407e82bd0511 0x214043858f0542) (w 0xdb41ed428980a6 0x151237cc6af0d4b 0x7fc0f9827903ae 0xb4416981a5034e))) (q (q (w 0x1c1607480eb01c2 0x684076843d02d5 0xc5c1ed443d834a 0x1eba38bc4930a22) (w 0x15bc19b82fd07ca 0x69401f874a8e67 0xb3201fc18b062e 0x62e2a7827f04f6)) (q (w 0xbd41e085e108b5 0xf6c1b683e90afe 0x31c1d887050d5e 0x62c26a848f0182) (w 0xec438b81ff0a12 0x112c01f80c1018e 0x3a427482d2807f 0xfc3d9885b110a)))) (q (q (q (w 0x135427285e4807f 0x2314298818b02ce 0x3a42ef82d303fe 0xa041f544e58896) (w 0xbd43eb83c08503 0x1e0e29f84d48e93 0x1dea3ebc48f0386 0x15fc37a819b06e6)) (q (w 0x87c1df83fb08be 0x84410a83b10a8a 0x31c28481ff0896 0xec400887d70182) (w 0x66e22580c1018e 0xba4173880b0bb9 0x112c25787490336 0x1be23f0c2490762))) (q (q (w 0x9fc2bf82cf01d2 0x87c14784d507f6 0x7fc284854509b6 0x1be606080c70762) (w 0x122c3e1819d0ef5 0x1bd418987b68fdf 0x135424783370f6f 0xec438b81ff0316)) (q (w 0x1b4424c85e49017 0x1b0a414c189033a 0x1dee3bd81a102b6 0x1dec0ce87c31051) (w 0x112c26b84d5048a 0x165c3f78552833b 0xf6c1b6819d084e 0x202c06f84670d5e))))) (q (q (q (q (w 0x12bc22583b107f6 0xd441738249033b 0xec41e282f90786 0x202e1b788168ef7) (w 0x1a74414c42507ae 0x1a5c1d883fb0d32 0x221609a806690d7 0x14243eb87b70afd)) (q (w 0x13523dbc3b10022 0x179432084e3048a 0x1abc1ed819f06da 0xfec3db80df08ce) (w 0xd44173844b095e 0xec41e282f90786 0xb9c43548938422 0xf1417c83c306a2))) (q (q (w 0xc7a3bdc77b0762 0xc9c0518381010a 0xcdc21284fc863f 0x3c407a8493058e) (w 0xfec26b831f00b6 0x1a0c1d481470d3a 0x86c44985d10d2e 0xbcc124877b041e)) (q (w 0xbe41e1835105ce 0xf821c0c3b1078a 0x1dee19483270752 0xb9c0ce86970d31) (w 0xf1417c83c306a2 0xdb41f382690762 0xc6c3e187f2833b 0xb9c0ce8893033e)))) (q (q (q (w 0xec41e283c306a2 0x3c402f836d07ce 0x9a41c0419d87b6 0xcdc414860e833f) (w 0xe0630480f10926 0xcdc34cc4250c1d 0xf6c1eb84930f87 0xe0402d877b0622)) (q (w 0xb9c17983bd07f6 0xec41e183c506a2 0xec41e282f90c12 0x92401f819f833e) (w 0xf6a1c0c19f0fc2 0x1a1e24985110d0e 0x1dee1ed836d0d21 0x1c123f0c3b10d5e))) (q (q (w 0x141c29a818f0382 0x1f8407580e1034a 0x31c1d886870af2 0x3c22047e18182) (w 0x105c435c1430fe7 0x191c1eb83f50752 0x1f841d882e90f66 0x224e0f8858a8fc3)) (q (w 0x1f5a44dc623084a 0x224c2a047d7891a 0x132427d48938b5e 0x16d419b81f10e92) (w 0x13443a48552913b 0x137c25682830b5a 0x14942a380f90b16 0xa3c27640f9913a))))))))) (q (q (q (q (q (q (q (q (w 0x15040d184c908a6 0x14d43eb818f0df2 0x38428485070022 0x30406383b101d6) (w 0x87a229c211042a 0x14962bf854107f6 0x1d123fac3fb0fe9 0xb243fa87a301f2)) (q (w 0x1f0402f80f3058e 0x114c35783db06da 0x31c12483b101c6 0x1f8410882150182) (w 0x52c20b87f281f3 0x17141eb83f50752 0x3e417487b30c8e 0xe041d887e10436))) (q (q (w 0x1d240cd40f9833e 0x1b5c22584af007e 0xfdc2bf403f8762 0xf5c35a843706ce) (w 0x10ea0cdc3b10872 0x107445b83fd0bd6 0x142400887d70336 0x4e41d880e10926)) (q (w 0x107402f87c08703 0xe0435783db01e6 0xfc36b81390762 0x304063824901f2) (w 0x153c26a403f833e 0xd0c30787d109ba 0x141c0ff87b70a6a 0x112c3a485fb01c2)))) (q (q (q (w 0x6fc29240f98762 0xfa426a854f0376 0xc5c19b850903fe 0x3e435783db0626) (w 0xec422587170e92 0x13b207cc6090bf6 0x3e430341bf8932 0x67c06080c70492)) (q (w 0xdb43e0403f807e 0x18f207cc0c1018e 0xfec1e1419f89fa 0x1334140854e8687) (w 0xfec26c84d50503 0x121c3a481ff0f6e 0x37c12483b10896 0x153a1c0c6af01c2))) (q (q (w 0x205c34e43f784fe 0xbe4229c7c106de 0x37c1d883d7078a 0x14961c086af01c2) (w 0x68c0d381ed031d 0x149406384528b8b 0xf5c06f80e10702 0x21721c0c3b10d5e)) (q (w 0x149c09e44538756 0xdb421987ef066e 0x119c1ed80ef00ca 0xf0c1f387b701be) (w 0x12bc1c0803f0492 0xec42258749090e 0x153c13d87f488cf 0x1edc0ff83e909aa))))) (q (q (q (q (w 0x121c3a484670182 0x9241d8844b095e 0x124c1fe44678702 0xf0c219841d01de) (w 0x17c07844878762 0xc6a292c4930a22 0x14942b983db0012 0x2619b85530926)) (q (w 0x1a5c00484250d39 0xf141f3835105f2 0x68a004c3b10786 0x38402f83db0092) (w 0x14d407585c48ae7 0x15cc07c850707b6 0x3e606080c70762 0x13b22f5c71d084d))) (q (q (w 0x162c1fb82790a3a 0x135c3d88545095a 0xfc31a415b82b6 0x16b40ad47e188ce) (w 0xcdc2a985570d0e 0xefc0588423084a 0x3e406080c70762 0xf0422c871c8163)) (q (w 0x38c07c83b10162 0x55c3ea87e08163 0x119c00480bd01f2 0x55c3e940098702) (w 0x9b41e2845f017a 0x2417382ed0c52 0x1eda004c03f0762 0xf0c1e282f907f6)))) (q (q (q (w 0x37c2fd82490762 0x3e6303844b01c2 0x2f40adc2a50f79 0x181c225874901f2) (w 0xfc2fc83b10d5e 0x20f442040f98012 0x194406a883f0572 0x9b422782a5029a)) (q (w 0xfd420b803f0bf2 0xbe424386030786 0x3e430483b1078a 0xa1a1c0c0090bf6) (w 0x1c6c0a6811309fe 0x14c22782a504ae 0xa1c3ad8602850f 0x9b407c8381017a))) (q (q (w 0x26004803f0bf2 0x38401fc0df0d19 0xd441eb80f985d2 0x11d440b863c850f) (w 0x1a34011802b0346 0x1abc07080df0c6a 0xf141a883d705d2 0xeea1c0c3b10786)) (q (w 0x19462d1846789b6 0x1d261fd85510da2 0xb240c482150f46 0xac39781a3034e) (w 0xba4189868d0046 0x136c27647b786a2 0x1f5624d850f0fa7 0x14e410a857d0fae)))))) (q (q (q (q (q (w 0x69c16481ed0a6a 0xac39781a30b8a 0xe043db82870046 0x9241e183c506a2) (w 0x38406f83b107ae 0x1c7431e43818d5e 0x1e7420183c106a6 0xec41eb82e90626)) (q (w 0x6940dc818e8f3b 0x63e2e287db02d6 0x63c00887d70f39 0x141c29a81ff0a62) (w 0x9241d883d705d2 0x1f443fb87048f3b 0x1ede06f80e103fe 0x6e40eb82b30595))) (q (q (w 0x6e63ed816b0376 0xa3c26d840309dd 0x11cc10a87f70df2 0x6e40d181a70312) (w 0x1f5c0c7879d0f6e 0x4429a855d0a62 0x3a4075850703fe 0x241248381018e)) (q (w 0xba435780e101be 0x1e220dcc3b107ae 0xb2e0d1818704da 0xf1414380230056) (w 0xec435780dd0786 0x55c13682568703 0x69c10787b48df3 0x3ac37cc2a50df2)))) (q (q (q (w 0x1abc0dc8381017a 0xb9c34641b98012 0x11c426a438181be 0x11c613c827b0b16) (w 0x4f410b8749113e 0x109426b83370a4e 0x10cc1d886370c7a 0x2b4141478983da)) (q (w 0x126c2d185210a1a 0x11dc26884c909da 0xb1c3d1874906e6 0xf543c482c9042a) (w 0x69c0d182e703da 0xe0439780230056 0xf141f3867b06a2 0x6e41d883c30012))) (q (q (w 0xb2410a87d4815b 0x1f5c2a984250c7a 0x171429a85390afa 0x1cbc06f82e7015a) (w 0xac0d381a303da 0xf0c1a883810046 0x240dc83e70cf6 0x2b61d883c50492)) (q (w 0x135c36884710e91 0x171409e8427042e 0x155429d85270b32 0x7b421983b1066e) (w 0x2b209ec1a70346 0xe04011802b0596 0xd4433d800901ba 0x2b61d883c3078a))))) (q (q (q (q (w 0x1a142e983ab064d 0x18c03284330dfa 0x3bc188836d00b6 0xd4405683db01e2) (w 0xf141f382f305ce 0x6e400483b10786 0x8541478466815b 0x109431e87050fee)) (q (w 0x1f5c2d485110e66 0x3040ff83b10022 0x100c12480e1018e 0x85e00480ad0372) (w 0x17aa141c0e10701 0x10ec07085070b2e 0xcbc198834b06a6 0xec410b83c10506))) (q (q (w 0x30406381b90012 0x10ea10bc0ad01d2 0xa0e1fe83c10696 0x3ac05e86f9042d) (w 0x3c4274217815a 0x105c32382cb8286 0x85c3d983f50dae 0x1f6c2b942178372)) (q (w 0x119e29986870a22 0x18dc238c403066d 0x440b585728a43 0x6f60de87d70a5e) (w 0x68c26f847509f5 0x14c43ed87f7058e 0x75c27a82cc8a4f 0x62c239816b09aa)))) (q (q (q (w 0x14c429381a5034e 0x149e1b681ff0f82 0x1f6c163852d1125 0x15cc34881d10422) (w 0xdb40798527062e 0x6f4233857907b6 0xb3c23787988a4f 0x1fdc31184df0b16)) (q (w 0x11cc26a457d842a 0xb4421e818b09ea 0x7fc3e085310afa 0x10f6293805f01da) (w 0x6f42ce84270a42 0x31c060885b08ce 0xf6c1b682490012 0x6e41f283b1042e))) (q (q (w 0xdb40de83fd015a 0x216c23381b907b6 0x2b406380c1042e 0x11ce1d882490012) (w 0x108c19b83530e39 0xcc439944f58c6e 0xdb427a8521884e 0x119c2ce81b907b6)) (q (w 0x31c060821710b6 0x11cc1e08249015a 0x13d631b80090762 0x6f41ed836d0879) (w 0xec406380c110b6 0xf6c1b681bd0a42 0x30442d84670b3a 0x6e427a83b1018e))))))) (q (q (q (q (q (q (w 0x92400480ad042e 0x75c0e981a6887b 0x13c40ebc4db0536 0xf041a982490fb2) (w 0xca602d83288537 0xc5c2b987db0d21 0x15642ad85030a5e 0xa6c27ac4670af2)) (q (w 0xc4431b83370652 0x216c23383db06da 0x2b406380c1042e 0xf0417982490012) (w 0x6e420c83b108e6 0xef421e843107c2 0x10ec1a582fc8537 0x15bc21e829b0272))) (q (q (w 0x30410b885b08ce 0x92400480ad018e 0xa6e1d884730782 0x92423381bd08e1) (w 0xf6c1b683e50762 0x31c06083b110b6 0xcc41a985ea837b 0xf6c1b682fd0653)) (q (w 0x216c233859d0ade 0x6f41d883c10492 0x6920dec0c70182 0x75a1f0c1a30fb6) (w 0x10ec27584f101da 0xbf427a834b06a6 0x216c233856f07b6 0xffc1e082c10492)))) (q (q (q (w 0xf6c1b6829b037a 0x2b406380c1042e 0x2b600483b10372 0x21409581070139) (w 0x3b62df883f0bde 0x3fc0e682890329 0x65612f811702f6 0x91c26a846f0959)) (q (w 0x7e417b83370b5a 0xfec40b86ad06de 0x17ec12487d109ae 0xf0c1e283510c12) (w 0x38406f83b107ae 0x2b430780ad0d5e 0x6f6011868c8373 0xd442fd80090d19))) (q (q (w 0x37c1d883c3078a 0x6520ebc0ad01c2 0xafc3b9419580a6 0xeac07681950542) (w 0x8c07a81350b7e 0x181406e81d7003a 0xf0c1fa83c50012 0x50c0dc84170762)) (q (w 0x1bf2076c053015a 0xf6c078836d0046 0x75e01180f4832b 0xf141e184870866) (w 0x3b430142178762 0x6e41f38195042e 0xd4430485fb0012 0x2b41d883c3078a))))) (q (q (q (q (w 0x73407f812881db 0x1ca441f81fb00a2 0x1ef415c879b04d6 0x14c15280dd04da) (w 0x1abc1f3819480a3 0xec41e183c506a2 0x6e40a080508373 0x18242fd80ed0bf2)) (q (w 0x14605680090c0a 0xbf41a9871d0c1d 0x205a076c56f077e 0x18242fd83b10cda) (w 0x100c1d883d70c1e 0x3b61d880ed0782 0x1a3410bc32f0651 0xa262fd859d077e))) (q (q (w 0x18242fd86990e65 0x3b414483c10806 0xa0c45b40ed8762 0x1424076819b083a) (w 0xec407080e90926 0x31c00486090bf6 0x3b605680510182 0x17ec34683170c0d)) (q (w 0x167438b86068513 0x1abc14485fb042e 0x241df83b107b6 0x3b402880c1018e) (w 0x6ec44d4217815a 0x135c26a853d0316 0x16b438b84b3084e 0x155c19b857f0b32)))) (q (q (q (w 0x18242fd85550aa6 0xf942fc83db06da 0x92410b83c10806 0x14406080c70012) (w 0x2b41d880ed0d5e 0x144414183368013 0x4e420c80f30086 0x18242fd85f90012)) (q (w 0xdb402880c1018e 0x3b435783b107b6 0x14405e815b015a 0x14627482528013) (w 0x189a056c83702be 0xcdc1b780ed902e 0xfec056862102b7 0x14941e183c506a2))) (q (q (w 0x37c1d883d705d2 0x20b431b418b8d5e 0xa0e244848f042f 0xf14357818b050d) (w 0x67a0c5c3b10786 0x1ce413584cd0556 0x94c313419f8c22 0x67c16382c90d5a)) (q (w 0x1cbc0d181a7030e 0xf140c580230056 0x67e35780dd0762 0x188430887b70c4d) (w 0x9d40cf80c9018e 0xec41eb82e90d5e 0xfec0ad419f8012 0xac20adc62105d2)))))) (q (q (q (q (q (w 0x205c356827903f2 0x56c31382878dce 0x3b2144c2c101c6 0xa241f0818f08ea) (w 0x14c40c580c901d6 0x141c0ff85350aba 0x1abc07080df0926 0x3ae1d883d705d2)) (q (w 0x14ec40b84750b89 0xec41eb815b0c4e 0xdbc36840ed8346 0x56e17488170f9e) (w 0x1a8c34e83130da1 0x94c120829902b6 0x7b41fd80ed0e72 0xd4401581a3034e))) (q (q (w 0x31c03183c3078a 0x384174819f01d6 0x241d886af07ae 0x18841c0819481d7) (w 0x1352076c2e70cf6 0x6f4247848d0486 0x189a0c5c0f10372 0x67e19b818f884a)) (q (w 0x674144c6210926 0xb9c1f380ad0c22 0xec41e183c506a2 0xfa0cec00901d6) (w 0x3b40c582e70cf6 0xd4417383e70cf6 0xfe1d883c3078a 0x3c403284530b81)))) (q (q (q (w 0x2b430d814d0512 0xb9c1a8803f033a 0xf0c1e283e707ea 0x3ac20b80090762) (w 0x2b60ff854e807f 0x67c076c4230c4d 0x62e31086130926 0x1c5c2cc80b1084d)) (q (w 0xdb407683370aaa 0xec4071818b07b6 0x32431086130182 0x135c31c83368163) (w 0x189c071c423084a 0xec406080b108ce 0x2407586130c42 0x1d2201fc03f0192))) (q (q (w 0x8541648627084a 0x4f2058c6210c22 0x188405882c1031e 0x1cbc1f38001000e) (w 0xbe41e1835101d6 0xac0d181a703da 0x241d880c7078a 0x1712058c03f00c6)) (q (w 0x143c1b9853508ee 0x68c0d381ed0da2 0x122c23b869681db 0x134412081d301da) (w 0x69c058873904a6 0x3c41a8802b07aa 0x18c1e183c507ce 0xfc0038001018e))))) (q (q (q (q (w 0x66a003c3b101d6 0x31c284862101d2 0xba406f80e104d2 0xfe35783b107ae) (w 0xfc058c0c9013d 0x4e421d403f8762 0x3b620f862681d7 0x2c40038009007e)) (q (w 0x94a003c3b1000e 0x3e201fc29302c6 0x3241a140b186a2 0x241d880070bee) (w 0x3e4405833681f3 0xf5c1e183510c12 0x3241e282f90926 0x2435783b10bee))) (q (q (w 0x1c30780070bf6 0x1ab40fc815a81f3 0xfec14c860f102e 0xac39c82530482) (w 0x1abc1eb80f90162 0x3241e183c506a2 0x1c00483b10bee 0x3bc02188848163)) (q (w 0x146424983db01e2 0x90c22582dc81f3 0x3c402185110636 0x15fc249857507b6) (w 0xf0c1a88425066e 0x3241e282f907ce 0x17ec307813d8762 0x1c00485f70c12)))) (q (q (q (w 0x2234303415b8162 0x124c015873909a2 0x1f0c07085fb0a76 0xf9c0ad81b907aa) (w 0xd4430485fb0162 0x17dc06483c3078a 0x2600483b1000e 0xcdc058c5650561)) (q (w 0xa5c0df415b83f2 0x63e1d483248317 0x1f920cdc88f0a81 0x123426a401f803e) (w 0x137419b419d891e 0x6fe0428058833f 0x13e41fb836f0aad 0x74e3e784cd0e76))) (q (q (w 0x7b626f827909f9 0xa2620183fb0afd 0x135211fc291047d 0x16cc140854109c2) (w 0x142428887c1066e 0x4600887d703fe 0x2242041c1f70105 0x92c27841f78066)) (q (w 0x73602981cc8497 0xd6a140c0530569 0x14c150429b80a6 0xa76029829c8543) (w 0xa8a14fc053053d 0x14c0f042a380a6 0xad602982b683c3 0x5215bc0530f09)))))))) (q (q (q (q (q (q (q (w 0x14c00b401580a6 0x660298018802f 0x1faa16ec0530e7d 0x14c38c42f780a6) (w 0xcbe02986ca8653 0xad2029c0531141 0x39c135434389fe 0x1c74123876686b7)) (q (w 0xf8605584d48703 0x7d60fa81f30f15 0x1e921f3c4e30ecd 0x133427644278a1a) (w 0x1e0cc8006887b 0x30417a8717066d 0x20ac1e183c10f66 0x5043c844538762))) (q (q (w 0x1074229869c88cf 0xdcc35e44718832 0x1ecc17a874506da 0x182a239c3b10782) (w 0x5241a144758472 0x11c4345863d0687 0x121e389861088e3 0x11c426fc7130c4d)) (q (w 0x217c34a44718762 0xf0c0048471017a 0xec426f44e18762 0x5c444344e189c2) (w 0x17e405e854282e3 0x18cc1d88487000e 0xec41e1847109c2 0xcbe19782da88e3)))) (q (q (q (w 0x642c744878502 0x30438b44e1802a 0x223227ac3b10c3e 0x11640b445198a3e) (w 0x144402183da8a3f 0x4e4060849301e6 0x107419b85218762 0xf0401487b30832)) (q (w 0x133412645258762 0x14941a580ea8a4f 0x11c435c83b10782 0xd2e137800881d7) (w 0x11c614682930a89 0x15bc17e84730d39 0x1d141b683db0926 0xf0401487b301d6))) (q (q (w 0x1a52075c6b90762 0x242a180eb05ea 0xec41e086b9017a 0x13bc145825a81d7) (w 0xfa435c80bd0696 0x3ae1d884df01d6 0x17721f4c52709dd 0x1872239c6bd1116)) (q (w 0x31c29044df8192 0x149611d81b48a43 0xf941ff84030e89 0x15661f287448a5f) (w 0x3aa02ec05d01e5 0x3fc0e645598ab2 0x76429481688ab7 0xac276850308b2))))) (q (q (q (q (w 0x71c1278253099a 0x1c06480e101be 0x14a60ba88b4838f 0x159615f82bd0399) (w 0x61c34a826b0e52 0x37434e847d0d7a 0x1d1c1b6837307b6 0xf941d886270696)) (q (w 0x15f607583ff0806 0x9ac0c3847d0d39 0xdcc1ed82b901ba 0x3ac1d8852f06da) (w 0x1c30782710cbe 0x15640e386a488fb 0x100c1ff865f0762 0x11f431e829501d6))) (q (q (w 0x3fc19740eb8afa 0xd2c1388610865f 0x124c0eb83c488fb 0x1a020ebc3b10a42) (w 0x1312290c61b0a86 0x1424144452f8752 0x71e14a81c68ab3 0x1a2a270c01709c1)) (q (w 0x1e6a248c0eb0922 0x64414e82590352 0x1abc06e88150292 0x1c30782710c4e) (w 0x1a540d4846a8afb 0x1bd414f82f905b6 0x384138865f07f6 0xf141a882f30572)))) (q (q (q (w 0x5241d887130192 0x37440a869d0322 0x3ac248857d0d5e 0x6a631e80070c1e) (w 0x4e421b81d707f9 0x112c066801083af 0xa2440784e505ea 0x31c2a185090d2a)) (q (w 0x1a7432f80bd01d2 0x272008c60f0c4e 0xeac03a82f5810e 0x14a42ec810d0542) (w 0x3d434a81350a86 0xfec37a802305f2 0x441e283c306a2 0x1a2c06f80e10286))) (q (q (w 0xd2c34e831303ae 0xf5c003860f0c4e 0x197c0d486af0762 0x3ac35781c701d6) (w 0x732008c1a90cbe 0xd9c19b40eb8ee2 0x10e43c786b50926 0xba420f80e9018e)) (q (w 0x44377841f0d5e 0x218a0d4c2690762 0x124c07141c7817a 0x31c38b863483af) (w 0x71c31480e30182 0x45a0e3c0110762 0x8e43cd43fd865e 0x12460a08009054a)))))) (q (q (q (q (q (w 0x1c5a243c0ff090d 0x126444f8635048a 0x1cc427681eb07ce 0x18cc17c825b0516) (w 0xb9c26b83b10a86 0x7340b6825889cb 0x9ac15f82bd0e62 0x3542cf819301ce)) (q (w 0x38c24884e5019e 0x71c1e283c305ce 0x135c31c80090762 0x121c08b41c78022) (w 0x38c06384f4857b 0x71c00884918c26 0x88427f82b689cb 0x16e2110c29f054e))) (q (q (w 0x4640968031016a 0xb6c1fe822d090e 0xfd41a382b90442 0x18440a484e50786) (w 0x241d881c70c36 0x2423e84170352 0xd8411b80808063 0xa0415e811305b6)) (q (w 0x64c1ad4081890e 0x157c14482868353 0xba405480c70a12 0x13e41b786af008e) (w 0xec400883d709ae 0x11bc22641c78062 0x1f4c13f83e709aa 0x88626b84f903da)))) (q (q (q (w 0x13e41b782e702b5 0x155c11083b107ae 0xf5c27c82e706de 0x1ae420183fb078a) (w 0x441d884d70d5a 0x16da018c031038e 0x3e20adc0e501ce 0x1c1d883bf05f2)) (q (w 0x31c24c8166838f 0x71c1e2845b08be 0x14cc34184530896 0xc400383b101c6) (w 0x148432384250846 0x59e008841f0012 0x8b606080c70a21 0x108c35c81c70329))) (q (q (w 0xec41ed82e901c6 0x65600884d70c72 0xefc37e821f0701 0x108c0ca80c1018e) (w 0xf6c17480e3084a 0x135c01886390762 0x2ac2a742378022 0x87c38e845109aa)) (q (w 0x135c01483bf0dfa 0x19142d842878aae 0xec406080c70e2e 0x8dc1e242a785d2) (w 0x38c00482a7046f 0x441d883db05d2 0xade1a580e701ca 0x50c08b877d0541))))) (q (q (q (q (w 0x8b401e82a701fa 0xec414383c107ea 0x59c2128423082e 0xba407184d70c72) (w 0x241a580110062 0xadc1d883db046e 0x75c41082ca846f 0x59c0088417018e)) (q (w 0x3fc36342a7846e 0x1df4150811704ae 0xb9c0eb82f90286 0xa9c35c83c507ea) (w 0x59c00884170762 0x241a5823701ba 0xec40ca83c482cf 0x1d40c98524832b))) (q (q (w 0x8de17c85cf0d42 0xa2c276849508d1 0x4d411b81750a52 0x124c1a5802301ea) (w 0xcdc17984d7032a 0x109421186b906a2 0xec405e83c505ce 0x2401881670022)) (q (w 0x18e41d8828682cf 0x7e4256423789ae 0xcdc063849284af 0xba426b863907f6) (w 0xec41e283c107ae 0x205c1b780110d5e 0xa1e00883b107ae 0xefc37b42a782ce)))) (q (q (q (w 0x2bc0e940a98152 0xfec45f846f09aa 0xabc1b780a90d72 0x135c35688170c72) (w 0xf5c02382e90fa2 0x4401886af0762 0x2be0b382a70153 0x441d884910789)) (q (w 0x1ec1514167815e 0x5c411d8565014a 0x170403a83ab064e 0x50c30e80f5026a) (w 0x3e406e81c70046 0x38c11b81950d72 0x107c30d86130762 0x108c212816705e6))) (q (q (w 0x4401880070bee 0x2a41438031815e 0xec442440318062 0x76412640a98062) (w 0x3e6311878a815f 0x59e27d81f10599 0x18d40cac4ff0651 0x159425181cc838f)) (q (w 0xa7c197812c83a7 0x8de3d882cc83e3 0x7c2143c5650259 0xac28f41f18efa) (w 0xa54276825303b2 0x134444681c68547 0x401583d5062a 0x14ec09e82fd0372))))))) (q (q (q (q (q (w 0x109431c85510ad2 0x14cc1df82a30846 0x2a426b82e701c6 0x50c00380110062) (w 0x6e406e81f0838f 0x18c415c8141027a 0x1c1df82a3038e 0xc426b841f082e)) (q (w 0xb9c00880e30a66 0x50c0ca41c78152 0xc40e38712832b 0x223431a41c78762) (w 0x384015831509a2 0x4f40dc83d503ae 0x14cc01880070546 0x15442b480e30a76))) (q (q (w 0x108c21284d70c72 0x9c405482e70022 0x2401880c9038e 0x30c06585588013) (w 0xac2054c3c50782 0x14b42ae82210546 0xfec14485530aae 0x7e426b8639077e)) (q (w 0x11c40b836f0152 0x2a61d8884b07ae 0x7b406180cb0b8d 0x2a437383c3112a) (w 0xf5c40b804703f2 0x135c356884b0d5e 0xc400880070762 0x11e434b40098012)))) (q (q (q (w 0x7043eb8539031a 0x1912008c48d0916 0xc6053858d01aa 0x3841ed83170d2d) (w 0xaac0d480310022 0x122c24783b109f6 0x18841a580070c12 0x4600486a30012)) (q (w 0xffc31b81950d09 0x122427684eb052a 0xc60048011091e 0x18240188271042d) (w 0x12242478011000e 0x39432e40078012 0x76c213400981ce 0xffc3a7401183f2))) (q (q (w 0x29e14086d88063 0xa9435583750101 0x2a6204862a8103 0x1762061c42d0c55) (w 0x104400c40e3826e 0x82c222413d8812 0x2a620880a8831b 0x6e624e830108d1)) (q (w 0x1daa0e0c2af046d 0xc2423441c785e6 0x7c607e865c83af 0x11ea015c02b0da9) (w 0xcf424d42218082 0xa8e0a68474846f 0xa9e18b83131165 0x5a215bc0890145))))) (q (q (q (w 0x18424942bd8ace 0xc7a165c0ef01ea 0x50436742f980ea 0xc7e09b8874862b) (w 0x53a194c1370e45 0x22c0e6432f80ea 0xc240bf846a867b 0xd863a186948697)) (q (w 0x1d921b7c6e30d25 0x12043cf43758456 0xefe12182508703 0x13f427c82ad0d85) (w 0xff602f80f287cf 0x17ca0acc1590499 0xba43e044278902 0x6f617481bc889b))) (q (q (w 0x22fa228c2e70df9 0x9cc040445385d2 0x9ce17482a68103 0x1c92153c141090d) (w 0x10c0de445b8f9e 0x2060a08080837b 0x11be1ca84b10989 0x30a23ec31d064d)) (w 0x1dcc0e940c38856 0x57412844818aca 0xd601a830e82bb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,66527433515093),(4,10134519928),(5,1026920227353051177),(7,14563614787),(8,274855635860936928313903366196),(10,119860593524869),(11,119860593524871),(12,119860593524883),(13,657604719426961424),(15,468396903785209861),(21,3136216737647807332357),(24,572010484829167648),(26,1026937276964839565),(31,454899300049461268),(34,936845489315389560),(40,490943490231140372),(41,1013429776952729733),(42,68009752131199995640807559),(43,8523710524),(46,17593662578695),(64,106115020169364),(65,1216014784571498502),(71,131401304367238),(73,3837377684774584492037),(74,2576140873485902440565880637571116),(79,53332018872340),(83,7121271971002134634646),(84,123709890871416),(86,19949416080169151068422148),(87,490925348289396781),(88,1842007436194955310),(91,990910679572062229),(97,123710025072760),(102,50581897322528),(113,79173293711393),(117,8117414164831204016276),(118,810701265616691252),(124,14905541229190247358508),(129,122060556427411),(158,123709890871443),(167,7674633757517434462344),(168,2150158273189152981948456065581074),(169,572010485164728385),(170,125908847075476),(172,270245118056177705),(173,123155436830816),(174,238718270792957957),(179,906210496653136089734894305340),(180,10773348923201055662084),(181,10773348927599370608644),(184,125907236135081),(188,101167217877125),(197,67076987822125),(198,633893310308972276956391538740),(199,123709555261636),(202,15101075640),(205,32040297616812779986280454),(206,7181320242),(207,123315119627687931564097602),(212,104465954054279),(213,454896551270432809),(214,572010485164728400),(220,15369609380),(222,3689691127350883926025),(223,7305658333200229924999),(224,572024227247915055),(226,1806001728584532012),(227,108311895253074),(228,25389988159855548839403526),(229,722988418740655753939327975428),(230,12483674284),(233,999894786331902102),(235,129757741351045),(240,1153052361793077452),(246,69825297096763),(248,85221144821880),(250,8523210791),(251,98967322140813),(255,1823994134176776196),(256,46733271195701),(258,1153045214430666945),(259,69826371133527),(261,1013432525396541492),(262,1071953480082833553),(267,864758205913063477),(268,35738154803217),(271,6174548027),(272,3837386691973973352455),(273,4685909891720273322016),(278,1842018981268070406),(283,32947139744644019507281964),(287,3959857188),(291,1842004136921817106),(293,486439340847964181),(299,1648378493358686271),(308,53332153114644),(313,262474421489161483201370275844),(320,12953575596),(321,12885778485),(323,999893686014918806),(324,14610298739071461736514),(333,1153052361792815276),(334,106115557138606),(335,12953559214),(336,12685058222),(337,140752589430953),(339,7121289990348446441627),(346,140750441848992),(347,7674777876553801015432),(350,262473513614020486333089488900),(357,15089828501748025819153),(364,572024229798355023),(366,117110337872046),(370,80273342496835),(375,108311694327940),(376,109411205955716),(378,7674633752568625463432),(379,12953534641),(380,7674728336958504042641),(381,1459212463857246212),(382,1459221259950268420),(383,118761551667336),(394,1153027620096901289),(396,1468220762757849094),(397,1468229558850871302),(399,53329065574417),(404,53329065590801),(407,936844941103202449),(411,15053020595190753755202),(413,112709740839044),(414,102266125279367),(415,113809252466820),(417,15101075637),(418,15089936610131060293671),(419,12953395335),(421,15369412741),(422,57181383303245),(429,104465954029703),(432,1026913082473914473),(439,8412255762555745935380),(440,38387453479846891496267846),(442,936844940499099784),(443,68010194880076613185478804),(446,8191295734861366821014),(447,8265037665812069138574),(448,486445391383175204),(450,16040706222),(454,53331481591825),(462,9445746396616225038496),(467,923334691372802184),(477,13429779179795774930988),(479,29139474219027),(496,549493036112060435),(499,2576168108166656024956687278940204),(500,50581561843748),(507,1819488887564034066),(510,22542136033287),(531,463926291520200745),(532,125352446599209),(542,7248248883),(543,1745043),(548,15101239489),(550,3763487110841554223108),(552,32040223973969267557703684),(553,32040297760945562395926534),(554,4021863141561068118101),(557,38387896237737305700835372),(560,3984965149812410720297),(561,15369535597),(563,10805051408),(567,140751381332143),(568,14905446628856040955950),(569,906210194384796718875747663942),(570,140750441750688),(574,936862535100989575),(576,999893686014886033),(585,1842020080779714564),(589,1639370194458083372),(599,4464575992130506661895),(601,218259904036963),(605,7248240693),(607,108307734503444),(623,1026919677798555669),(624,981897982156013608),(633,103366241099924),(641,1751936540138848260),(642,46732801212424),(643,1769950938648330244),(644,1787965337157812228),(645,414377898519330836),(646,1751958533056086060),(647,1769972931565568044),(648,1842008532686258180),(649,53330676514864),(650,19948751844240868136501252),(652,88859885128367218314510359),(653,3318031),(654,4021845122763840700453),(657,3219739),(659,67623992074276),(660,125906699329705),(661,3219749),(662,3252517),(663,140753462108336),(667,32038674249289998237229062),(669,3350823),(670,1787960941393371154),(671,1801471740275482642),(672,1783483730447679532),(673,125906229469332),(674,1819512527466643500),(675,1842030525603495980),(676,876636),(678,106115020226720),(680,14352044320389790793794),(681,14499618272979467206722),(682,14794766178158820032578),(683,14942340130748496445506),(685,11678351515),(688,4649056922773817245740),(690,1564844),(693,3252549),(694,3318085),(696,3187015),(697,3837314625581896466439),(698,3252551),(699,3318087),(701,3984965149811403989012),(703,14610298737421724516418),(704,3318097),(705,3318109),(706,423386198426525717),(710,80273342496875),(711,756685010740740136),(712,262472305979671137239970709570),(713,1026900988382969956),(717,954843394345042004),(719,864771401797632064),(720,80273342496894),(722,80273342496854),(728,80273342496870),(729,468430992873758767),(731,1008886589873487968),(732,810728206269186100),(733,3837377668281373466665),(734,123706870472837),(739,262463237744553761983627837444),(746,53330676531253),(749,125909182619784),(750,544992186539229222),(751,544992186538844167),(752,15053034108739421585474),(753,2150098844208105591415721020260358),(754,544994935452770340),(755,6778691661),(756,35738288988177),(758,75324599894032),(760,1026899887998705680),(762,7248502869),(766,468430988847120391),(778,8412544059460069523593),(785,14905541226988472623148),(789,119860593524856),(796,67076048461901),(800,17282012711237326575327518455906025508),(802,828761848581095557),(804,103366442524805),(806,1747442840008957956),(808,14315123802946817974316),(809,1010191112170186332089059213378),(810,468430992672546863),(811,486445941139406884),(812,932341890627543180),(814,80273342496888),(816,436884902143926289),(829,47831507435527),(852,463924093772251215),(854,8523595838),(855,51682885672982),(856,779213455983067284),(857,2990417),(858,53332622811168),(859,51682885394454),(860,50583374045204),(861,103366240952453),(862,495453140528439366),(863,88518739886144),(864,5839044627),(865,314470321470415540720478142508),(866,123709555384525),(868,8412724170455587283040),(870,990910679573176468),(872,262470492037476332793191841836),(873,959370087072440467),(874,382843355748802580),(875,6510256195),(876,855785096015585430),(877,47834460618772),(878,69825498669118),(879,7822234720708013883476),(880,869295894495019144),(881,454896551270359060),(882,7969876198701979140116),(883,8523579452),(884,123160269275291),(885,15369674916),(886,6174507059),(887,572010484829143110),(888,274854729019115366590001463342),(889,743151116342337574),(893,130300315705397),(895,554002134774620196),(896,12684574828),(897,572010484829167686),(899,1026940575633997924),(900,3099395315890183536646),(901,103366442524819),(902,3837377660034230853670),(903,50583239663669),(904,51682885648403),(906,53332622876737),(907,123616465476733269268643844),(909,125355601207437),(910,8523710556),(911,67626139820052),(912,53330676187144),(915,67076383940677),(916,125906430894253),(917,59379802611732),(918,7248511027),(919,46731995906053),(920,864795044452089920),(922,68916446356294430599815304),(923,101167217877140),(926,869298094524989600),(928,53332153114677),(931,4649011904371877331020),(933,47834460635158),(934,9194176534),(935,572010485164728352),(936,29139205685253),(937,990895282853150867),(938,50581561843732),(939,572010484829044787),(940,7674624745369370738828),(941,92365487071272),(942,14295416979),(943,990912327162527892),(944,999887088206897294),(945,292766963879641105),(948,123709555245192),(950,12752224443),(951,846777897163235461),(954,936845490254913671),(955,140753327890608),(956,1031425481885515909),(957,6612323053149729590709282486427670),(958,999900284091367574),(959,8301827554674377588872),(960,959376134184804486),(961,120897083408414749952999442),(963,1876173),(965,8523726910),(966,21103644601263457654040081686669410348),(967,572010485097603104),(969,981897982156210240),(970,119860593524862),(971,936845490254913669),(973,869298094323663008),(976,53332018855968),(977,876604),(979,465518653411004255550139629704),(980,269902968788186869195566759980),(981,11953868503918561271817),(982,6174507067),(983,50583642480708),(984,69827176046639),(988,32039854998555396720312336),(989,3099395315889445421062),(990,106115490029716),(991,25389877416323669033009156),(994,981901280825409620),(995,32038858743756181790359570),(996,3837386691975785865248),(997,486445941273698372),(998,184724061036560),(999,8523702366),(1001,7248248891),(1004,67075914219597),(1006,572024229395554336),(1007,69823350923296),(1009,108312969494662),(1011,981897982155816976),(1012,468429889805295621),(1014,120960574849205),(1016,33551602663459632861003820),(1018,6107603004),(1019,14905446628855839596585),(1020,468430992873914404),(1021,119860593524822),(1022,571992890025566240),(1023,67076383973453),(1024,14295769269),(1025,1153027620231151761),(1026,14631444600),(1027,7674638256168252850309),(1028,119688342092277903713206338),(1029,69825297244231),(1030,53332622876704),(1032,9445746397715535364256),(1033,7674633752568625479820),(1035,8523726942),(1036,8117490733720645304465),(1037,936844940499099788),(1038,35737349496864),(1039,4021863141561068068946),(1041,4021840609817492029444),(1042,269901155104287026273338302525),(1043,468430992672694351),(1044,69824827506767),(1046,67077457584181),(1047,959375034069352613),(1048,1153045214162182304),(1049,1153047412648550576),(1050,855785096015429767),(1052,15369412781),(1053,564557484216872358152156381316),(1054,92369111253032),(1057,125906430894213),(1058,1153045214564909216),(1059,69826371084375),(1062,120960776315013),(1064,8301967182757513920662),(1065,544991084745760809),(1066,69825498636355),(1067,8449437547608025669798),(1068,8302034753247350743200),(1072,125908578640020),(1074,129757741752484),(1075,14227628085),(1076,123153825849411),(1077,8302034753246813167683),(1078,9445746397716005126337),(1079,15839568085),(1080,1153052360450580625),(1081,125352446599235),(1083,1031445275444158612),(1084,8302025743848535875744),(1085,1013431976446263501),(1086,123709958086810),(1087,35737685082148),(1088,53332018733109),(1089,129757741613093),(1092,887308094182588581),(1094,88859885128367218314510342),(1098,67076383744045),(1099,50581092057133),(1100,572010484829167638),(1103,2576128491667288936085707345477676),(1105,14832099388),(1106,959374482702590012),(1107,53332622835729),(1108,1026913079789002789),(1109,101166815166614),(1110,101166815191190),(1111,1062963875094593710),(1112,1008926177124515936),(1115,119687567288493311217205314),(1118,1463728156904374316),(1120,53330676531248),(1121,10773132750418941878293),(1122,468429893160902701),(1123,140753462198417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744256,get4 s2744256 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744256 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9a187c74d064d 0x50c222448780b6 0xcbe1d6832e891b 0x10a4302847f0c0d) (w 0x124624186828853 0x120c34e44a38c06 0x21e2272c60f095b 0x11fc34e43938726)) (q (w 0x1b2434144f58d2a 0x148623683d68a3f 0x3ba292c0e70b41 0x594002453381be) (w 0xf6201fc03f04a6 0x188c167453981c2 0x156610887fc8a9f 0x157e03b80d70235))) (q (q (w 0x40408e80530139 0x4c22b3c11500a7 0x28a2bec42d0112 0x162e044813106f6) (w 0x14a2cbc1fd0399 0x93a029c0770286 0x13741f545998486 0x3ea26ec423076e)) (q (w 0x90412740fb8a46 0x171606887528b3b 0xada2f5c3990f89 0xf7c43b42b780ea) (w 0x5c00c82ee8bdf 0xb3a185c30d0616 0x3841fe430d8272 0xb3c15687f687fb)))) (q (q (q (w 0x40c00c45f385a6 0x19b61db83d88c17 0x21404e46878846 0xd7e1af83ce8d1b) (w 0x57c2dd80b704a5 0x94c12187ba816f 0x1a3e23f868e8d23 0x4c234cc4cf07ad)) (q (w 0x21c2c581290dd2 0x118617984608b17 0x163a350c22b0399 0x1a9609f87970eea) (w 0x57c0d586910b75 0x1a4603184928b77 0x10e2355c0630ea1 0x1f3c35142238446))) (q (q (w 0x88e20f82228d8f 0x114a12bc25709f1 0x11e1eb83d9008e 0xc3e18883d5061d) (w 0x1442229c22b0b15 0x20227cc0c5017e 0x1b2631e862701b2 0x1682365c305064d)) (q (w 0x39429246cf810a 0x1ba62b281a88a4b 0x1bd631a847f0c65 0x5237bc1490bf1) (w 0xf7237cc395073e 0x1c4237ec0e1062e 0x1ba42d047058772 0x1c4609984408dd3))))) (q (q (q (q (w 0x1882389c13901e5 0x4ec3b14217842e 0x1c8e27f886c8e33 0x1c9621584070881) (w 0xdf6216837d0881 0x1a6641383690d31 0x11d2399c2350399 0x85440e447589fe)) (q (w 0xa5c147889e8e73 0x1cfe1c683368e77 0x336066821f0a81 0x2923a1c305061d) (w 0x5623a2c3ad046a 0xfe419b41598532 0x107c0a986b50e93 0x157415984d70fba))) (q (q (w 0x1d3609c85470a1e 0x3cc020804308f5 0xfd41e740418bbe 0x1d4e003862e8bbf) (w 0x1d8e07380e50b35 0x11a223ac14908e9 0x93c0ab84cd0df6 0x22ba37dc29504a6)) (q (w 0x164219cc33906ae 0xdb4368435786aa 0x1d9e1da83c28ecb 0x110a1cec40d0739) (w 0x108c29c4443880e 0x2fc20281ff076e 0x14e62c180c50192 0x7fa3b5c28b0a51)))) (q (q (q (w 0x1fb23b8c0c1018e 0x72407a477387ea 0x2fc28341c981e6 0x1e16035868c8a0f) (w 0x1e52376c6ed0355 0xaca3c4c399074a 0x139c16982cf03de 0x4e436442b389b6)) (q (w 0xc2c3c4887889cf 0x46c08b871b0202 0x176420780d907a2 0x20c2185c133026a) (w 0x1be419646c98292 0x1be63ae85a0865b 0x1a5434e84f50ff1 0x76c0ea82d28e37))) (q (q (w 0x1b4c0c985a08f23 0x1e6640086708da7 0x13923cec2710dc1 0x1e7e27a852502ee) (w 0x1942ec84670f4d 0x1762233c0dd01e6 0x474345809b0652 0x4cc08d8113081e)) (q (w 0x183c0c181dd08ce 0x2e4089411d81ba 0x5bc08e40b9816a 0x7ac0e6811d82fa) (w 0x7fc089854501fe 0x1a8c00e8033006e 0x90c07781330cbe 0x16c12982990482)))))) (q (q (q (q (q (w 0x94426983db0086 0x189c06e80f102ae 0x5be16085250cfe 0x476019802f0239) (w 0xa9a0bec5fd0d39 0x14240be860f04e2 0x4740e681eb0a82 0x3fc1f482990522)) (q (w 0x50408d811307ea 0x2fc06285250066 0x1a8c3cf816f017a 0x189c16081570cbe) (w 0xfa42f084ec823b 0x3141ed871706da 0x133426982430d6e 0xa2c34e824d04a6))) (q (q (w 0x3743cc8627023a 0x19c433f81570cbe 0x50439e411d8d4e 0xa7a0b7c2710472) (w 0x9c40b781e3014e 0x133423184ec814f 0x78c12681831112 0x5be0ab86270516)) (q (w 0xdec21b809d01c5 0x7340468131082e 0x104c345879501fe 0x46c1f783f5081e) (w 0x60401780370226 0x10da04ec1f70502 0x1d4424980e38ca6 0x1941948137071a)))) (q (q (q (w 0x1e541b286590bb2 0xfd420784130d16 0x1a8c358811b07de 0x5f60ee81410cbe) (w 0x1a2c15c84ff05bd 0x10ba0c1c60f063e 0x2841f8837b0f12 0xae404281310252)) (q (w 0x3442d081830bb2 0x7740be80bd006e 0x7dc0b78141013a 0x19fc31380a70c1e) (w 0x1942c585d8813b 0xa7441783cd07be 0x16c3cd81e304aa 0x61c0d081a3041e))) (q (q (w 0x55c15c826b09ca 0x29e307809d04da 0x5be03281450bb1 0x68a0bec13301ea) (w 0xb54135818702de 0x13940be80bd0f7a 0x9b40ab860f014e 0xa7436940a7813a)) (q (w 0x5cc14086d904d6 0x27413680a702da 0x2763538671023a 0xf7c1bb81e30615) (w 0x1e041e640a7881e 0xea43b4832500da 0x89416e411d87be 0xe243b9843a82df))))) (q (q (q (q (w 0x1404273816f098e 0x189c137811d0d16 0x9bc06986e8823b 0x117c17983ce81a7) (w 0xa2c27783f509a2 0x133431380d309e6 0x189c0b6817309ea 0x8720b7c44f02ae)) (q (w 0x7fc2a580e100ba 0xb3c0f785450a1e 0xf943a3417d85a6 0x3a435b83db06da) (w 0x3140be81838272 0x90c120825307d2 0x1a8c307816f052a 0x18f433f81570cbe))) (q (q (w 0xa542dd416f89a6 0x9fc45e417d890a 0xb343f482fb03e6 0x91428141dd8342) (w 0x91617d85690a1a 0x1a2c12ac3df0615 0x1f1c07a81e3061a 0xc0318029030a)) (q (w 0x197c3518245003a 0x19fc33885730332 0x134c04e863d02ae 0x1a8c0ee82110c4e) (w 0x5f4268845f089e 0x18f426984850ae6 0x55c353867f013a 0x7242b687aa830b)))) (q (q (q (w 0x1dea0e4c2c90fee 0x62406f87050ae2 0xbec12280ad0ad2 0xa3c0e481a10fd2) (w 0x117c2b9817d030a 0x126424b816f090a 0x19c40ab865f0d46 0x1a9c04e863d0cfe)) (q (w 0x189a0b7c4d309a2 0xa2c14a868b04aa 0x5f616688c105a2 0x9fc0c2c1f30ac1) (w 0x55c35181a102fa 0x1ec3ca41898332 0x14941f1881b0afa 0x73420283af057e))) (q (q (w 0x5ec0bf81330d16 0x9fc31382cf061a 0x9dc120821f051e 0x168c2d4850d0b06) (w 0x27431e86a30936 0xf6a0e4c16f0d2a 0xeb406f8705061e 0xa54164853d060a)) (q (w 0xd5410f84ef0a82 0x86c10885d90392 0x18f433f86a30312 0x12b426984cd013a) (w 0x19c4353816f0d2a 0x16c2ed868a8393 0x8543c881a70272 0x19c40ab84ad0392))))))) (q (q (q (q (q (q (w 0x1a54353809d0c7a 0x134c0c141c982de 0xb3c0f785608307 0xd540c1879105a6) (w 0xa54120825307d2 0x72430781750c4e 0x55c351816f0d2a 0x5be04e863d0cfe)) (q (w 0x14f406f80ab01dd 0x60e10882c90a82 0x183c0c184e50311 0xa3c31380d909e6) (w 0x13b4416828b052e 0x19c435184cd02de 0x1a9c04e863d0cfe 0x1a541b0845c82df))) (q (q (w 0x6840c2817c8307 0x139430781570d46 0xa5c14780d909e6 0x5bc43f86270516) (w 0x1a9c04e863d02ae 0x17bc0c141858ce2 0x1494456418382ae 0x626137817305ba)) (q (w 0x4e434580d90306 0x13c416984c907ea 0x21fc313818509da 0x18f4338815702de) (w 0x1be20c1c6a7013a 0xb3415581a90a4a 0x5cc06984f30516 0x1a2a069c26f02da)))) (q (q (q (w 0x1d12053c139014e 0x16c03285d9027e 0x5ec0f28361034e 0xdda0c2c1570c1e) (w 0xa3c3a641c9881e 0x7243c882d30d16 0x7cc32f86a3014e 0x183c0be84e50342)) (q (w 0x34c0c280d302ae 0x189c0c180d90cfe 0x19c40ab816f10fe 0x34e353809d0c7a) (w 0x1d743cb87750b41 0x5f607980dd027e 0x1d743cb86cf0145 0x1cd20c1c0dd027e))) (q (q (w 0x1c141dc83db0e86 0x18c0c180ef0f7e 0xeb40be805b00be 0x197c0cc821b0bb2) (w 0x83c0ab816f10fe 0x18f433f867101a6 0xbcc08e417d813a 0x5f430781750e36)) (q (w 0x55c0b7887f0c4e 0x1a9c04e863d0ce2 0x53c16e411d892a 0x29c1d5826f00ea) (w 0x4e4345813301b2 0x474053c1350bb2 0x55c0b7887f0c4e 0x476338809d0c7a))))) (q (q (q (q (w 0x20bc34585df086d 0x120420b80a70392 0x5bc43f862701b2 0x176409f867102ae) (w 0x18f4069860f0436 0xfd432b414f813a 0x157c34a836102fb 0x46a0c1c15702fe)) (q (w 0x79434a836102fa 0x14940a7815702f6 0x21fc31380d90306 0x19c4353815702de) (w 0x86c2ec813f023a 0x27431e80d30c1e 0x157405382b2829f 0x1f4c27684f10a1e))) (q (q (w 0x189c351814f0516 0x19c40ab816f10fe 0x183c10a8211023a 0x29e069809d0c7a) (w 0x29a069c3df0881 0x5bc43f86270312 0x27431e867102ae 0x1bec22b8694813b)) (q (w 0x1c36d82f304a6 0x29e14a80c90d4e 0xdfc2c581fb037d 0x103c069411d810a) (w 0x12941d481e081a7 0x205c20b8844829f 0x1c30b839d029e 0xf7c30f85f70906)))) (q (q (q (w 0x17dc24180070c2e 0x105c408414f8c3e 0x12940038617102e 0x5be2fb8483097a) (w 0x127438e83f50319 0x53c1d4816f092a 0x53e312861f0292 0x1e2c155870105bd)) (q (w 0x131c2628495094a 0xea40a7823909ae 0x5be4518444829f 0x53e27f8149029d) (w 0x205a0bec29f05bd 0xe7c4194183894a 0x62609b80f4830b 0x3d20c6c0d1079d))) (q (q (w 0x960308091004a 0xd8a014c02908a1 0x21c203ec30300fa 0x95c27e4091875a) (w 0x13ac0088816837f 0x135c35686e704f2 0x6320e4c1390023 0x7b41dd418d860a)) (q (w 0x10da0eec4d70376 0xa5c15841c98392 0x205c0fc81ed0da2 0x155c2b184d709fa) (w 0x78e27f839c83c3 0x1dc403881b0e65 0x85614f82da83cb 0x171a10fc0850141)))))) (q (q (q (q (q (w 0x91622585b30082 0x1a6212ac0c50a0d 0x77c2cb425786ce 0xe843c241df850a) (w 0x9fe01182fa84ef 0xf741eb84cf0a31 0xee06a803a853b 0x205a0fbc1f706c5)) (q (w 0x18aa153c6ad03f2 0x4ba159c407081a 0x51c2be42cd81fe 0xb561ef86c4828f) (w 0x120217dc48b0fe1 0xd7419c430b827e 0xca605f83be861b 0x102066c5490199))) (q (q (w 0x1f3c0f0404188fe 0x91623f824483c3 0xd4407881bd0e95 0x6f636d83b10786) (w 0x1abc001836d08a1 0x1bea0dec74b037a 0x6e219cc0c9097e 0xa20fbc49d03ee)) (q (w 0xa61e083c30a92 0x1c8a10bc489042d 0x105c211802907ea 0x10ac246435d8762) (w 0x114436d43618812 0x59a001c0030156 0x14fc055c3f704f6 0x12cc2d684d50006)))) (q (q (q (w 0x15fc2aa85530aae 0x11e363804682cf 0x1fd42fa88250f5d 0x9ee1d8833107f6) (w 0xcc631a84830bf1 0xce400180ab048d 0x12cc2d6863509aa 0x15fc2a9855706ba)) (q (w 0x18e44148047066e 0x1a5c327869d09ae 0xf8c22783a90762 0x1b0c39d86508007) (w 0x2ae254848b0aa2 0x1824310876b0f45 0x155c05580f8848f 0x150c0e384688157))) (q (q (w 0xcbc45740f982ea 0x71e07c85c10476 0xc2c41e817f03ad 0x4cc0e385f70b7e) (w 0x86402b84950f22 0x91c05581cf052e 0x1c241844f0672 0xec441484d70c72)) (q (w 0x125402b41c7882e 0x3e629480f90516 0x6f40b880dd050d 0x184406483c505e6) (w 0x50c2fc810101f2 0xd7443581c70c6e 0x120c1a083a9082e 0xa41fa80070006))))) (q (q (q (q (w 0xf8c26b86391052 0x205a0ebc3b1089e 0x1c0eb82478a42 0x1ca2001c0030762) (w 0x29c2b2862704de 0x50c080863d025a 0x75e06e84750856 0xf0c1e284030379)) (q (w 0x29c3138543017a 0x1abc20b87230c7a 0xea41d8840903ae 0x1c27283e3089e) (w 0xada001c0030d46 0xa5c10c41d78476 0xb4c3b58626850f 0x176431e8135014e))) (q (q (w 0x14bc048820f0472 0x189c1508528856f 0xa8c31e4341814e 0x6143ca42a38682) (w 0xa8c15b82250962 0x1a7424180030c1e 0x9bc42b42a3800e 0xd0431382250322)) (q (w 0x13fc307863d014e 0x1c34e84830546 0xa5c10c85c0814f 0x50c0e380ab03ae) (w 0x20a41d483390c26 0x113c13d84d70c72 0xec4053824701f2 0xcec3c941c7800e)))) (q (q (q (w 0x74c046808b01fa 0x742b28131025a 0x6f4228817101ba 0x50c06486db05e6) (w 0x20a400181c70c22 0x85c227827b0c72 0x91c20b84d701f2 0xe05380070762)) (q (w 0xc31a83390c3d 0xe05383b101f2 0x1a5c327833902cd 0x135c31c844f04f6) (w 0xea045c3b11052 0xc24038817f00ee 0x8642df830b107a 0x2ac2fb81cf052e))) (q (q (w 0x18242fd84170672 0xcc40458483048e 0x18e441480070006 0x113c053827b09ae) (w 0x91c02340038762 0x18e4414800306ba 0x1c05384d704f6 0xe22783a90762)) (q (w 0xc00384750851 0x3c417984868077 0x11e3a583110db6 0xc9c09a80750be1) (w 0x22e1888429061e 0x16c190871101e5 0x2941868034811b 0x4d42f8823b065e)))))))) (q (q (q (q (q (q (q (w 0xd621483a90266 0x8b4226868f066d 0x23401a80f30086 0xf041fa83fb0806) (w 0x31c060808b05e6 0xba41b68417008e 0xec41de874b0d5e 0xc01d86f50752)) (q (w 0x67419b4035800e 0x38406f8493015a 0x122424781c3105a 0xbe2021c493066e) (w 0x50c09a85f10476 0x1b6c179802301ea 0x1bd421483a9018e 0x11e00380030076))) (q (q (w 0xfec2fa845504f5 0x135c27a408b800e 0x20a427a408d8fb2 0xd4023808d0086) (w 0x1bd404588730762 0xe00380030076 0xa6014881f0e39 0x6fa01ac397070d)) (q (w 0x67c2da83370846 0x13641f284ee8077 0x1fc25083628087 0x1fe03d8276808f) (w 0xa0414f80790231 0xebc409408d8576 0x2ae1b6880a814f 0x2b61b58369102d)))) (q (q (q (w 0x3f408981df025d 0x10ac22140c18ec2 0x3e6207884c818f 0x21f20b3c26f0c89) (w 0xfb420a41718202 0x1d120bfc1190256 0x5dc0db419d80f2 0x6f62058154833f)) (q (w 0x3d20e1c47f0f95 0x15a0e3c0ef0d22 0x420e7c499118a 0xa9a008c41f07f2) (w 0xd142da41d7883e 0x8662a8864c842f 0x1c240e3856f04fd 0x1a82116c3fd0f76))) (q (q (w 0x1e4402b4277846a 0x1d341fc81e104f7 0x1f7435684370d6a 0x135c09c87df03ae) (w 0x13fc1024281883e 0xa8e03c8758840b 0xade373835700ad 0x188400182810c35)) (q (w 0x189c30c86250c26 0xbe60a180d285d3 0x186431086130501 0xb5410580d28503) (w 0xa0430d81430752 0x3e2105c2e90c2e 0x82c313428187be 0x10043ff84348417))))) (q (q (q (q (w 0xeb403a86ca85ab 0x82c0a0861085d3 0x8f41d687748613 0x1fe40aa861c861b) (w 0xc7c11680bd004e 0x120c18685c1026e 0x742dc83470bee 0x82c308861f0c26)) (q (w 0x10fc20083f50c4a 0x189a116c3ff0c2e 0xcdc1eb84cb05b2 0x1c14116851104e6) (w 0x187c30986210dfa 0x3b41fc84010612 0x13bc00881e0845b 0x188405684d705aa))) (q (q (w 0x189c21a820b0c26 0x3b630c822d01da 0x189a0cfc073033d 0x186c1058611029e) (w 0x1bc2076c61901da 0xd44393414f87f2 0x7e00f87be8417 0x4fc09781091035)) (q (w 0x2ec2c9422d810e 0x164a05dc129010a 0x2ec184c43f01ce 0x42409f8077021a) (w 0x10ac21687068177 0x1e42b280ba821b 0x26604c83868177 0x42e08583090255)))) (q (q (q (w 0x1561cc80550145 0x262187c0770611 0xde4051404f809e 0x8240fe804f00b2) (w 0x5c18781310406 0x171408b85930202 0x1dc03d813f0216 0x472027c0870176)) (q (w 0x1dc09f81fd0612 0x266205875e80b3 0x25e04b804d0419 0x21c04b80590145) (w 0x1c1c1bd8383021a 0x1ec09f80bb0132 0x10fc2c9404f809e 0x4a2027c077009e))) (q (q (w 0x3fc2b280598612 0x1dc03c804f039a 0x2ec04c87070112 0x162027c07b027e) (w 0x164c0428107027e 0x159403b804f01a2 0x20441d404f80f2 0x2f426f826d054a)) (q (w 0x434134868080b3 0x1ec33a804f0cce 0x1dc027866700b2 0x1c54319405980f2) (w 0x434340841700b2 0x166027866700f6 0x164c08181110ed9 0x21c0428707039a)))))) (q (q (q (q (q (w 0x1dc03d80790112 0x226434a408180b2 0x12c33a80550d02 0x73406e87070b26) (w 0xb34098810101fa 0x1e409f8081025e 0x13c333807700f6 0x13e03c856500b2)) (q (w 0x15644082b90c65 0x33c076813d0d02 0x22430580d10cce 0xc841b14059824e) (w 0xa1405281cd03d2 0xe9408c844103be 0x1540764081827a 0x16404080558d02))) (q (q (w 0x4fc06880cf0cce 0x21c04480fd009e 0x22043334059824e 0x1a52040c6810826) (w 0x45414583f50dce 0x13c09f80590226 0xdec383405981fa 0x77c1f680a106b2)) (q (w 0x5fa04bc113022a 0x4fc095804f021a 0x2ec20880548177 0x13c0958097021e) (w 0x43202ac667027e 0x16c3908681074a 0x77c319809b0142 0x33c02a8119011a)))) (q (q (q (w 0x4ac04b80bd01a2 0x3f4027813f00b2 0x1661cc813c80ab 0x18ca046c2bb053d) (w 0x164340808d0e26 0x45404d80a100b6 0x49405a80b90182 0x4fc02a80dd0246)) (q (w 0x1c1a02ac0fd009e 0x4b41f6813d0102 0x21c15080ed0112 0x16609f80fd0252) (w 0x1a0433a80030d25 0x45406886671102 0x21c15080ed00b2 0x13c09f80e50252))) (q (q (w 0x1c1a02cc05501fa 0xdec08a83ed06b2 0x4bc09480a1016a 0x18cc14f8087044e) (w 0x3f4027813f00b2 0x1ae433a405580aa 0xfd405e80d10cce 0x3f402a81190226)) (q (w 0x196a027c04f027e 0x10ac0b8400f801e 0x16614887ac80ab 0xf42040c3531045) (w 0x2361fa84e908c2 0xc9204bc40d0d99 0x8428a409b863a 0x57c2f286688143))))) (q (q (q (q (w 0x19d205ac5ff0cce 0xc06486010af6 0x7dc24a8429016a 0xea4138841100fa) (w 0x1f60ca82490606 0x1f405ac34301d9 0x2e6206820480fb 0xb43b4407d80fa)) (q (w 0xf7c00a840707a2 0x13fc1ef86c9060e 0x306064850a8177 0x19c2081c6631152) (w 0xb32085c67f0006 0x12f440182f7011e 0x13bc24a828b0eee 0x10b439183f50e3a))) (q (q (w 0xea427f8361002a 0xae40a484d70026 0x4e03e80bb0216 0x8a4119876303a5) (w 0xfd4277828b05be 0xae43e2842d0e46 0x1f627f83610292 0x142c24a82f31105)) (q (w 0xfd4081871d078e 0x3243fd842d0e46 0xad4076807d0006 0x42c0a4847509ae) (w 0x1f61d484ff06c2 0x23e3fd80030f89 0xbbc05dc2f1031d 0x40e1ef80170032)))) (q (q (q (w 0x4361ef84ff1061 0x12e026804b04d5 0x1f408181490219 0x40c20382048207) (w 0x25a009c01300fa 0xc334407d87be 0x60c26140978cee 0x15c0b78495082e)) (q (w 0x13fc16f810b0516 0xa7c3b641038752 0x524081822905ee 0x4e00980b90572) (w 0x94a05cc55d0561 0xa6402b810383b2 0xe44359849a821b 0x1db417b410f869e))) (q (q (w 0x4440a0854c8223 0x44607682b9054a 0x9fa08ec3f502a9 0x48e2f287f906a6) (w 0x2e204ac4010129 0x75c35680b98a1e 0x11c42f94125883e 0x133441641278ab2)) (q (w 0x15ec05e808c827b 0xfa046c15f0cae 0xa5c2a3403d807a 0x4f609e824e82df) (w 0x2de05b83f50dd9 0x2da005c00b01d9 0xabc01f4171852a 0x60e06a86de82ff))))))) (q (q (q (q (q (q (w 0x19b20c7c7410d15 0x1bfc41641d38832 0x7de15080ec83d3 0x2be14c80af09d9) (w 0x170c048832f0709 0x13820fec133026e 0x1bdc06381e31062 0x107421a42038582)) (q (w 0x8363b980ec8413 0x80a113c64901d9 0x180400185ff07be 0xa2119c60d09fe) (w 0xffc26b86390116 0x7740b2823e8053 0x1bf415885110222 0xcdc378855d0b46))) (q (q (w 0x18242fd85530aa2 0xb5435687050582 0x75c103841f09ae 0x9f4092408b8c1e) (w 0xfe426e88950dce 0x182426b808b0022 0x46300860f0582 0x22e119860306ca)) (q (w 0xa2092c459078d 0x1c38183b10156 0x183411986030c02 0x7b436840298c1e) (w 0x18043ad81d705aa 0x13bc0ed86090bf6 0x180c30784d709d6 0x4dc3e641dd8466)))) (q (q (q (w 0x7b40fc850f0b12 0x1b7440b8437086a 0x13bc0ed86090836 0x135c119860309d6) (w 0x108421a41db8c1e 0x180c0ed81dd015a 0x1a920edc60f0466 0xe7c09b85bf047a)) (q (w 0x16fa0eec2330c06 0x35c2c78137061a 0x17140ee84e10132 0x17fc04582330c06) (w 0x16fa045c1410052 0x125426083ad026e 0xa2c14f84ed0452 0x1f7440b84a50116))) (q (q (w 0xfd430784d70842 0x44119860303b6 0x1802008c2330c06 0x188a045c5ff000e) (w 0x4e42fc41db84f6 0x36407641dd8022 0x7b62fc829501b3 0x10da114c2950ea9)) (q (w 0x3ec28b423387f2 0x20b40e8852681f7 0x746149879105a6 0x3b2134c3a50bd5) (w 0x5b4076426d8552 0x97612e80ec82db 0x3b20bcc17901d9 0x354076425f84be))))) (q (q (q (q (w 0x33e06780ec81ab 0x3b206dc0db01d9 0x9bc076417382e6 0x5d60ba80ec84df) (w 0x9d20bdc17b01d9 0x9240c042758492 0x92639880ec8303 0x3b213dc6bb01d9)) (q (w 0x1cdc076427d8ede 0xa163bc80ec84ff 0x3b2149c61501d9 0x1ca4076429f85ba) (w 0xa9642180ec8543 0x3b212cc25901d9 0x14a407642a98e16 0x96e12d80ec856b))) (q (q (w 0x3b215dc34b01d9 0x59c07642dd9072 0x3b60c180ec82cf 0xae065802b04a5) (w 0x32e03d830106c5 0x60e07380e50b49 0x5ba0aec0c502b9 0x10c1ab416f851e)) (q (w 0x7fa021c6e700ae 0xd5424d428f8bfa 0xa54277882d05e7 0xc0e3ee86d08603) (w 0xbca183c17508d1 0x6ec11f84bb02be 0x172c1c488a685e7 0x2182048c091098a)))) (q (q (q (w 0xc141e4402d805a 0x5c1ca809a8613 0x6c09b86e48137 0xbc42db8325075a) (w 0xfd443080bd01a2 0x104c205809b081e 0xcb204dc3050612 0xc24205809b005a)) (q (w 0x6b42ec402d860a 0x6f204dc1370b96 0x26c21d41ad81b2 0xc1406c83ce8137) (w 0x4340f085e28613 0x2f426b82d903ae 0xf8c20081550bb2 0x172c2e887e70dfa))) (q (q (w 0x3c21981370ba6 0x26c0ee83f50612 0xe241d6839f072a 0x107c2ec41dd805a) (w 0x10e43ad831f0b96 0x7741fa8155017a 0x26e1c483ad0136 0x77620f83150c5d)) (q (w 0x10e409982e303f9 0x12e41ca838903ba 0xa2c26b882d096e 0x7820eec49500ae) (w 0x18ba048c0911052 0x134c048841f04e2 0x55405e81dd04a2 0x20b41fa840107f2)))))) (q (q (q (q (q (w 0xb4007871d00ae 0x135c04d817502ae 0x12dc25a84b9092a 0x472007c30508ca) (w 0xa5437d83e9017a 0xef4007809c8123 0x2461828090801f 0x3e182800f08d5)) (q (w 0x1b840cf81930b6d 0x26e37d86310472 0x18c208ec0bd0379 0x47437d809b04e2) (w 0x3c4588323060a 0xb41ef839f072a 0x12e413781b6833f 0xc140cf8175060e))) (q (q (w 0x22c20cfc02d0646 0xe7c1ca800f035a 0x2e20dec02d07be 0x43415385e30522) (w 0x4b434584170d5a 0x18c406e82b90202 0x19ec37d80f10266 0x1940de811d01ea)) (q (w 0x1a1432383050c06 0x19cc1d685cd1162 0xf7c1cf8395001e 0x102c0c641bd805a) (w 0x22c40de819f031b 0xf7c1cf8395001e 0x9c404d400f805a 0x55406b85b700da)))) (q (q (q (w 0x1bec318840b031a 0xb41ef8305023a 0x1b423e409b835a 0x35c068833e823b) (w 0x35e182800f023a 0x5541fa871d0d15 0x22c424a80d7031b 0x26c18281b908d2)) (q (w 0x1c7206bc02d07be 0x3440aa83f508c6 0xcfc01683df0d16 0x5dc182800f023a) (w 0x1e1c45840d781ae 0xb41ef809b01ae 0x60401b818c8137 0xf7c04d8495093e))) (q (q (w 0x11ac1828465005a 0xfd4184409b860a 0xc1423284950e3a 0xb41ef868b0136) (w 0xef438e809c805b 0x1bac437849507ea 0x35e0c4801a8137 0x35a08ec75704a1)) (q (w 0xbc419382e900b6 0xb405e800f01a2 0xc14232849f0302 0x18ba06bc6eb006e) (w 0xc4408e80910f3a 0x35c0c9806d064e 0xdc04e849f0302 0xef4375846502ae))))) (q (q (q (q (w 0x2f4016800f060a 0x552007c09b02aa 0x3e00780d90136 0xb621c838d116d) (w 0x13e201bc2950279 0x1642048c1c707fa 0x75428986030006 0xd542fd860907ce)) (q (w 0x129c26b84ef00ae 0xbe4045409b902e 0x107c23686030752 0x35e356878b082e) (w 0x16fc1c781350049 0x163c270807f0692 0x103c21f872506fa 0xf7c00e883d0286))) (q (q (w 0x54a00ec6030752 0x7fc041801d012a 0x62c311851b0b02 0x1c14045800f0c0a) (w 0x17ec30484f708da 0xaac18b831309ae 0x34a00ec0d7055a 0x1fe0a180258752)) (q (w 0xc2ff8817082e 0x10a2041c2070c06 0xa5c29b847b001e 0xec41db85ff0136) (w 0x7437e83d7099e 0xabc156808309ee 0x1fc2ff401d8c12 0x105c20f86030006)))) (q (q (q (w 0xb3a00ec01d0d5a 0x13fc101407f83b6 0x10b40a188588107 0xf406c408b881e) (w 0x18142c780bd03da 0x10fc00780f900fa 0xe8c43d8417054e 0x22c2fd860909c2)) (q (w 0x9201ec0830bf2 0x183c0a1803d0856 0x2c401d403d87be 0x54c00e814e8077) (w 0x182405580110bf2 0xb540eb82070bf6 0x135c01e8603083e 0x7411186f08107))) (q (q (w 0x81c2fd86090272 0x135c20f82d503ae 0x22c00885f88117 0x180c04186ef076e) (w 0x5ec12f4011807a 0x1804008860e807b 0x7543ef83028023 0x704169840107f2)) (q (w 0xa54373882d0272 0x106c119408389ae 0x25620988188117 0x14da008c0110c19) (w 0xa342ce40498092 0x180400e860c8137 0x7401485f8803b 0x4630780110bfe))))))))) (q (q (q (q (q (q (q (q (w 0x7603b80d50235 0x302008c0110c0d 0x1e2a014c0c900a2 0x133444b40518952) (w 0x306009867c8163 0x7dc15482270cb9 0x35e13781a9115a 0x35c00480d502cd)) (q (w 0x1bc034865c81af 0x10941b840698022 0x42037c0ad094e 0xffc39540ad856a) (w 0x47603180f481f3 0x1fc0b787b10ff9 0xe340458557066e 0x4203fc4d70276))) (q (q (w 0x8e4008413b836e 0x53e0ba8010827b 0x420aac483000d 0x57c0f4416f8366) (w 0x4b404281f082eb 0xdcc17d41778262 0x175c00185c882f7 0x39c41a41898b96)) (q (w 0xf3c12e82bf0fc6 0x103c06c829f087e 0x1dc01782f4831b 0x4d42cd85c904d2) (w 0x39407381330006 0xcc2b38188833f 0x67c2d28135005e 0xbe09980e701ca)))) (q (q (q (w 0x120c35682c70341 0x9ac0088417030e 0xce09986d90efa 0x159401988a3005d) (w 0x9fc14581f702ae 0x25c02a825b04ba 0x3b2017c18d0216 0xce07381830006)) (q (w 0x3b607680030b49 0x5c08383a50d19 0x99c02681470252 0x1e12026c08500aa) (w 0x9ac2b280790756 0x3b409a8189009a 0xbc06a80cf0066 0x44a017c133031a))) (q (q (w 0x13603b827d00a6 0x1a029c1390b99 0x229433241138a3e 0x974089828b0072) (w 0x56c06a828504f6 0x9ac0fd858a8073 0x59c2b281f70526 0x3541428179044e)) (q (w 0x16dc025858a82cf 0xa7c21f822b057e 0xe40b380070cca 0x14c09c86730d16) (w 0x59e099802f026a 0x128c45681f70569 0x19cc01c81670a3e 0xbe01781390d16))))) (q (q (q (q (w 0xe601781390d11 0x240438077014d 0x2406a804c82cf 0xbc01c816703ee) (w 0x4d42eb404d8266 0x136017804d02cf 0x1a320b3c02f02cd 0xc2c02580c300f6)) (q (w 0xebc04282a30aca 0x206c03d862a831b 0x51c06b819700aa 0x35e0c683af04d6) (w 0x7dc0bc82a90cb9 0x63406b82bf0aca 0xbc01c804d02ce 0x82c0e1402f8266))) (q (q (w 0x2a408c4039892e 0x8d41518659023e 0xafc2b281f700f2 0x206c0e6404d875e) (w 0x30c151876d00f6 0x19740048177010a 0x35e02683af003a 0x21c053807b0185)) (q (w 0x47e1d781f7045a 0x59e00482cd03c9 0x2a406181470112 0x45a0bbc3af0822) (w 0x35c0bcc0fd019e 0x175c026811f02ee 0xcc0428128809b 0x7408b80d901da)))) (q (q (q (w 0x41c10f403382f2 0x5a042c0d901da 0x166a06bc0e7028e 0x16941778003079e) (w 0x21408d807b01ae 0xcc08080ff04ee 0xce0bc801d075e 0x8d408d80850231)) (q (w 0x5e4019856500f2 0x4a2019c3af003a 0x21c053810904ca 0x1ee13681f70aca) (w 0x21609782610255 0x3fc06b81e505e1 0xa8c042856501fa 0x105c0478089006a))) (q (q (w 0xb143c586ad094a 0x103c08584d709de 0xcc1fa84090822 0x4d402683af00f6) (w 0x92019c133005e 0xd7c08a4035885a 0x9421581210fce 0x7da012c0d9081e)) (q (w 0x13608b8129057e 0x134080807d0fcd 0x4d406c840f0266 0x39c140801a809b) (w 0x10fc01a8025009a 0x4d409980330312 0x15c24a88c68037 0x205c35684a5058a)))))) (q (q (q (q (q (w 0x4d402982c10a02 0x9609c801b0d16 0xa8c04283750ab5 0x69c1cd808900b6) (w 0x25404c81571162 0x36414582c904be 0x1c21286650086 0x4cc01284170ce6)) (q (w 0x4d4029826f0022 0x1a2434586850c8e 0x128c09c802f0036 0x9bc09c801b0d12) (w 0x22c3c6401b805e 0x51418640258fba 0xce2448236805f 0x1ea201ac48b0de1))) (q (q (w 0xb9c10c40438912 0x14e23f8472809b 0x1ba03dc4d70381 0x112c020406f8626) (w 0x21604680b68083 0x42045c22f0021 0x5b4008408d8462 0x2561388010811f)) (q (w 0x4204cc23b0021 0x1d400840a7844a 0x1b6036801080eb 0x4205bc1730021) (w 0x64400840d784de 0x1ce039801081db 0x42083c1930021 0x6d40084109835e)))) (q (q (q (w 0x460d880108217 0x60208ac199032d 0x66413a41178332 0x46e0a7846a8233) (w 0x45a08fc00f0b35 0x45e235846503ce 0x1172090c13d0215 0x94412984d109d2)) (q (w 0xfc37e845a8253 0x1ec414889f0066 0xd5426982410b42 0x93c12981d909c6) (w 0xf4405e8229006e 0x11242cf8295081e 0x1694177858d05ca 0x4f404a82e0807f))) (q (q (w 0x4d4143854e8257 0xfe1ef803e825f 0x9342dd84d30ae5 0x38435b80ae828f) (w 0xac42ae82550a1e 0x107c35681d709ae 0x5b608680b8815f 0x1ab40eb823f015e)) (q (w 0xfc2db85a1083e 0x2be172858d0b4a 0x93c00280e10d6d 0x1304191813a82e7) (w 0x12540b980bd07a2 0xa2c373805707ea 0x58c0b2809505b6 0xbbc09e846b0b26))))) (q (q (q (q (w 0xaac10384a503ae 0x168420f81410d5a 0x16dc172858d0b4a 0x164a09dc157007e) (w 0x2bc09d815f022e 0x332057c59f05de 0x7fc28487f705e6 0x1aac2d585e3017e)) (q (w 0x24614a809107fa 0xb9405780830b41 0xfe01f85b70b1a 0x169400187410b6d) (w 0xfe32e803f0b36 0xbbc08d84830b61 0x169432e8007007e 0x33623f85b0815f))) (q (q (w 0x197400380af0b26 0x33432e40af8b4a 0x13602681ca819b 0x45e088801b0b3d) (w 0xfc461802101ea 0x48c08b87088237 0x134000811b0ff2 0x155c2a885310ad2)) (q (w 0x2bc01f858d05ca 0x135c01c844b039e 0x169406685b100de 0x1c143e340018cba) (w 0x108c26a84a90d5a 0x73c00083b7108e 0x112c01f858d09ae 0x16842d280cd0b62)))) (q (q (q (w 0xedc38287828003 0x1bc01c8557113e 0x7142a284d70896 0xbbc1ef80ba809b) (w 0x6fa05dc0af0b36 0x2ec2db841f0446 0x62c2a385b5009a 0x167c00d85590fbe)) (q (w 0xfc2c682e50222 0x135c000865d0b4a 0x47a000c5930b42 0x173a000c001015e) (w 0x52c3bf403f809e 0x482026c0770132 0xd4417e404f812a 0x10fc0004077878a))) (q (q (w 0x2ee08283f2815f 0x3363b8876703fd 0x23604680a70399 0x8fc127802702d1) (w 0x14ac28782910482 0x4162428170804f 0x3f407f833d0cb9 0x97207ec12d0262)) (q (w 0x121438640ff829e 0x46e148859c822f 0x47e1ed836d07b1 0x142090c3550065) (w 0x19543b24051855e 0x1b0c27d86bd102e 0x1bf2091c4d70896 0x41c0274131883e))))))) (q (q (q (q (q (q (w 0x85c029413b80da 0x5f2029c5dd0d7a 0x54000414b829a 0x65200ac019002e) (w 0x10b400a4017812a 0x660f18447018e 0x169a063c7530c59 0x53618081690a5a)) (q (w 0xda0b1c0890029 0x8fa0b4c11b0066 0x3142b084db029a 0x152c10e838d02d2) (w 0x144c16781ef004e 0x9e14a813903a2 0x112c02083191119 0x5c601187f8829b))) (q (q (w 0x2920b9c0c901f1 0x22e09f80790116 0x3e201ec26d0079 0x242052c3ff024a) (w 0x4e428987390422 0x3e603580008123 0x18b2092c15f028d 0x10c25d41478026)) (q (w 0x58c05141778376 0x2640b1c13f074e 0x58c1cd801482fb 0xca0b1c099074e) (w 0x5b20acc1590356 0x4fc0b1416d8236 0x17b40be85d682c7 0xa642a0417d900a)))) (q (q (q (w 0x57404041818522 0xf0c1e384eb09a6 0x206064871f0192 0xc2a0aec3530da1) (w 0xa9c05c4189846a 0x8520c8c4230d5a 0xf7c00c41418282 0x17200cc4ff0752)) (q (w 0x1cc027405d826e 0x10fc0a0800101da 0x4ec04a813d0572 0x19ba09dc63b009f) (w 0x19f409d81938e82 0x124c25383368277 0x1ad411980f3040e 0x31420f813700ca))) (q (q (w 0x8f40224197863e 0x1a9c0cb85d7075a 0x18ec34f865b087e 0x64c09d867d0d36) (w 0x20c4159413b8cfa 0x64e27f820507be 0x1a4c0c2846f0c55 0xb7c0a5828b0dc6)) (q (w 0xb5c3b6414b89fe 0x6541b0814b05ee 0xae427f812b0752 0x1afc0c9866f0192) (w 0x4ae31d813b0d12 0x13209dc2bf10a1 0x1a6072800900d2 0xc2a0a5c15f02d1))))) (q (q (q (q (w 0x8c1e241858856 0x32428280ef0926 0x1c3c20183370762 0xc84023860a8047) (w 0x8d43a28659008a 0x374185804780f2 0x175c38783f50882 0x34c3378023026a)) (q (w 0x1a241d484170286 0x19f42118425083e 0x1e6095865b0d3e 0x4042b280090259) (w 0x175c0be808b009a 0x16c2118023026a 0x324212807901e2 0x105c0a180d30cde))) (q (q (w 0x19f420f86890752 0x8e32d869f0256 0x17c03185990a11 0xa2403c80f10046) (w 0x34c33780c90e1e 0x109434483a90286 0x19f434f865b083e 0x1a9c0958295082e)) (q (w 0xeb404c80448047 0x1a9c0bf85d4809b 0x3bc070869f0cb6 0x1a4c33e82950272) (w 0x4ac440866f001e 0x1e60ff812e80c7 0x61204cc29500c2 0x175c1d4817d0116)))) (q (q (q (w 0x9ac0c681148117 0x175c1ba808b0232 0x38407a805b0132 0x196c077853301ba) (w 0x19f41d482c10d3e 0xaac03186890286 0x1a9c0958295059e 0x17b4034808a80b7)) (q (w 0xa0405740698bae 0xc2c02384408117 0x19bc38783f50752 0x4640a1818d0116) (w 0x4d42eb82c100d2 0x4ac031868900b6 0xdbc24e80ca808f 0x1c3c1fa80470186))) (q (q (w 0xa540c6808b0cde 0x4642eb81430752 0x1a2402d813500d2 0x11e09582c100c6) (w 0x39c04586af0cdd 0x18c344804701ba 0xf72023c0230cfa 0x31434f869b04e6)) (q (w 0x19f435a8233017e 0x11c011812b0272 0x8c07080788047 0x1a7c32d804d0bae) (w 0xa5421f80bf018a 0x19bc33e812b0d4e 0x7fa011c0470192 0x8c0c5862307fa)))))) (q (q (q (q (q (w 0x196c09c84d70baa 0x2fc062812b0d3e 0x324337800f0d26 0x8e33e86a7008e) (w 0x1f40a180c301a5 0x2f401186890752 0x8e02380c90cde 0x162023c2bf08a5)) (q (w 0x1b4000404d87f2 0x39c000405b80e6 0x1a6392801480c7 0x9ca036c18f0ce1) (w 0x1ce20084330e0a 0x18a03cc24b0cad 0x3c33a408b81ca 0x1e5c07c80a28133))) (q (q (w 0x1ec2f140a3827e 0x80415e8252815f 0x11dc02484788197 0x34e21e824e8093) (w 0x2e4356817b0f15 0xd5429c85a881bb 0x1472072c4bb05e6 0x126402b40e782a2)) (q (w 0x20240df40f98532 0x46c06e41018b5e 0x7ac0a04115821a 0x122c10386848233) (w 0xa0c04186828257 0x39c0bb412d8582 0x8fc25d805907f2 0x40c06940e78482)))) (q (q (q (w 0x7d408b40d38532 0x40e26b80230f62 0x53203ac07502c5 0xc6208bc44b0f92) (w 0x15dc024888d094e 0x12628785350a8a 0x8f401787970001 0x13c317402f828a)) (q (w 0x2ac2c28222826b 0x13401d40ab883e 0xb540b680ab006a 0x107c0eb82070d5a) (w 0x10c433b88550256 0x193c041403b89ae 0x1a7401d82c10506 0xbe1d6802e8077))) (q (q (w 0xfe319803f0b9e 0x10a026c0c90cc5 0x2941e383b30416 0x27c1ff81730052) (w 0xb64026810d0cc6 0xec09a886709ae 0x190c04140298cfe 0x39a026c2c10506)) (q (w 0x1a5423f844b0f92 0x10040ab849510ca 0x16411f84bb017e 0x8c33886430236) (w 0x9c23f8116813f 0x151428785770a6a 0x7440f7804d013e 0x22042ea82830a26))))) (q (q (q (q (w 0xa416082950272 0x1b9a014c0230076 0x142419b818107f2 0xb540b680c509f2) (w 0x107c04187050d5a 0x215416c812b03ae 0x27e21884d70262 0x3da052c4010e91)) (q (w 0xedc26c83eb0e0a 0x1cc1ee40e78832 0x10e2039c1d30866 0x223207bc41d04ae) (w 0x10e412883d509a2 0x124c2c383910042 0x2942a8853b0596 0x38407a840107f2))) (q (q (w 0x942086c0f701de 0x184010810f0e5a 0x124c39f851480c3 0xf54029806180c2) (w 0x43421b843b0832 0x3d408d809f01ee 0x8c07780df01c2 0x43e007803e821b)) (q (w 0x94208bc0a50596 0x10e4269838b0142 0x182050c41d0d52 0x45c21b843b0832) (w 0x27c338810d08fe 0x38406f80a10e82 0x18601180f501de 0x144408781650251)))) (q (q (q (w 0x12ac28740a1814a 0xa74267853508ee 0x1c1405083130d52 0x27c33884330dfa) (w 0x18409b811b0e82 0x5940b840a181a6 0x90c07d80b281eb 0x3c407a851500ce)) (q (w 0xc5c20c83d507a6 0x39c291858880cf 0x10d41a687b90722 0x46c04f805300ce) (w 0x822033c02301a6 0x112c03380b3904e 0x27c33880a1021e 0x34c03081370e82))) (q (q (w 0x19c23f810e80cf 0x19c40698061026e 0x1860118741013e 0x31427c849300b9) (w 0x17405280e280bb 0x884079405d871a 0x13e438b8493099e 0x10041fc80a504e6)) (q (w 0x19e07b80bf018a 0x10643dc834d021d 0x17403384370876 0x1d0404f867101ee) (w 0x17408740a180c2 0x1843a0809f0ce2 0x38e01180a108fe 0x107421c838b021d)))))))) (q (q (q (q (q (q (w 0x19c4050847f01c6 0x2860118741013e 0x14c03c849704e5 0x16405f80c5021e) (w 0x2c444a40538046 0x112c059805280f3 0x1cc03c810f08fe 0x28409b80e903a6)) (q (w 0x27c3388061018a 0x18a2029c0230e82 0x27c3388053009e 0x1a8c01d80290e82) (w 0x14e01d8029013e 0x4e4033847f004d 0x9e01182c10506 0x9c17582ed09a9))) (q (q (w 0x90408d805909b6 0x144c0e881ef0ac2 0xa5409c85d50506 0xa404f80530582) (w 0x112431740278076 0x19cc060862e8053 0xe4c02a80148077 0x14e20783df00fa)) (q (w 0x18d201dc0270075 0x16601186830026 0x1992029c14300a5 0x186318804f809e) (w 0x14c00bc0170c59 0x18605e80c900c2 0x227a02cc02700b1 0xec431c82470232)))) (q (q (q (w 0xae404a804f000e 0x135c3238631027a 0x13e01180d30236 0x1bd431481230c65) (w 0x1f2a033c00f0026 0x1bd4319820b092e 0x51c007801300ce 0x46c0c8804f0006)) (q (w 0x18426b802301a6 0x186009863c809f 0x16402780230d16 0x19aa01dc0270076) (w 0x52433c80030032 0x8c01d86370d0a 0x38418d4019804e 0x108c1db868707ae))) (q (q (w 0x2f4029403b8666 0x8c0018669009f 0x165401d840480b3 0x26c06985470af2) (w 0xb04141800300b2 0x1b9c02b835500f6 0x4b202cc023052a 0x6434e80590c8e)) (q (w 0x1d42e44059804e 0xadc29c83e3025e 0xb04141804f10ce 0x1b9c02b835500de) (w 0x19e0118003052a 0xcd421186fd0009 0x9cc006888c800b 0x14d423f80050da2))))) (q (q (q (q (w 0xcc268824302ca 0x34c12782530a1e 0x14416082830136 0x1b9c02b835500de) (w 0x1732002c023052a 0x14e41f1812f00ea 0x3240338647056e 0x15c0378355000a)) (q (w 0xb0414182950dce 0xc0278670800b 0x105c05d400d8046 0x441eb8015011a) (w 0xcac0838311063a 0xea402d800105fe 0x14c1ef828101a2 0x94c1fa84d302ae))) (q (q (w 0x19c40068229049e 0x1a2c01182950006 0x640138059000a 0x3240278662800b) (w 0x140138673000a 0xea417f8068801b 0x50c068839300b6 0x461ef840f00a6)) (q (w 0x94c22c807b0195 0x34c33c80370daa 0x198a00ac2950056 0x3400280150022) (w 0x1401386730032 0x262002c0050cfe 0xa41ef8023020a 0x1ec0a5400d800a)))) (q (q (q (w 0x8a420180d304a6 0x4633182950192 0x3400880130c5d 0x19ca006c023000a) (w 0xbc2e54011809a 0x19cc317831f087e 0xa3c06e40158022 0x40c07c823f0a8a)) (q (w 0x190c33a815f090a 0x4400786790046 0x4600a80bf018a 0x109c1c086dd02b9) (w 0x8fc06e80b905b2 0x135c0af810301f2 0xffc0698080802b 0x20c00a86630192))) (q (q (w 0x44339867910ce 0x48a006c00d000a 0x8fc06e8191092e 0x41408180f9010a) (w 0x46011815f090a 0x18ca00ac295015d 0x5a200cc00f0026 0x1ec1aa804f01a6)) (q (w 0x6414a86e7105a 0xf7c01184d70022 0x214c007864a8023 0x812008c0110046) (w 0x44141854907ea 0x19ec06980148023 0x1a1c41482b6802b 0x49c0ac80e909a6)))))) (q (q (q (q (q (w 0x5429c80e50033 0x1b9c416807b06aa 0x10c426b8147052a 0x8c001866b10ce) (w 0x14e400c40118022 0x20b403d80e506aa 0x6626b82950dce 0x4600280110019)) (q (w 0x15ec24b812301b9 0x46c06984850206 0x124400340278046 0x8c340800f0cca) (w 0x75c04f81148053 0x540c880270052 0x5609580d30236 0x3742a084af0a11))) (q (q (w 0x57c08180f9047e 0x64332800f0d02 0x31406480230256 0x15d401d4019817e) (w 0x2ac16a8101006a 0x75c103841f013e 0x4ac00a801909ae 0x14006801110d2)) (q (w 0x8a008c67f001b 0x19c41ef810500c2 0x1a5200ac0230006 0xc3388015001e) (w 0xd5409240158046 0x4200cc1750dda 0x56002800d002a 0xa5401184850031)))) (q (q (q (w 0x1a0432580908033 0x1400c800f052a 0x661de80150022 0x121437684010249) (w 0x9140cd40278046 0x69c0d183fd0426 0x176403281370ea2 0x9c14c843f005e)) (q (w 0x214c1de868b0c7a 0x57c11f8329090a 0x4400680050046 0xb2011c019002a) (w 0x1741fe85090716 0xc7c09b8751017e 0x1a04325803f00ca 0x1400c800f0046))) (q (q (w 0x3435180150022 0x34008801500da 0x361a78042800b 0x12a008c005003d) (w 0x35c084816f03be 0x15a00ac005020e 0x2d200cc6e70242 0x106c006401f800a)) (q (w 0x363ee84370876 0x2011c1390061 0x9b2013c06b00e2 0x1412e4029800a) (w 0xb6002825e8057 0x36a017c00501b1 0x140b54031800a 0xde00282488067))))) (q (q (q (q (w 0x9fa01dc00503ed 0x1429e403f800a 0x2e002800a8087 0xa82025c005053d) (w 0x14152404d800a 0x15e0028258809f 0xaa202cc00504b5 0x1415d405d800a)) (q (w 0x19e002820c80c3 0x722034c00505b9 0x14088406b800a 0x1c600280ce80db) (w 0x72039c00501a9 0x140a7401d800a 0x1e600280b680eb 0x6a03dc00502f1))) (q (q (w 0x1406b401b800a 0x206002808e80fb 0x3fa041c0050159 0x1401e4085800a) (w 0xf60398000800b 0x21402780710001 0x20c03a801500fa 0x36006871c8003)) (q (w 0xb6439c8547014a 0x135c31f844f0cca 0x3c33487df0ab2 0x3200ac0010036) (w 0x3636b84d707fe 0x7fc06683b500ed 0xca039c44f0ee2 0x860d081a50042)))) (q (q (w 0x434e81550d4d 0x5203ac00f0ce2 0x1ca00ac00f0cd6 0x14b42b580330bfa) (w 0x1ce43ef85410a8a 0x19fc24185590e5e 0x198c00d844f0cfa 0x19dc3218679001e)) (w 0x338002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1876008),(1,123703179010133),(2,15369347220),(3,66527433515093),(4,10134519928),(5,125350835830825),(6,4685923408016981721120),(7,1876181),(8,257516918048725890598200033286),(9,15101075577),(10,1031447468493668417),(11,1013426470028574760),(12,4685923387674204684332),(13,532513),(14,990895282853126277),(15,1843393),(16,88255422205021615309529126),(17,572010484829167681),(18,172883715272948066173715475661048672256032),(19,9799082121),(20,1548461),(21,12349374612),(22,12617810068),(23,1745045),(24,14295408773),(25,15368634433),(26,33551455035463848864268334),(27,105565801267264),(28,549505681905721421),(29,1548462),(30,10000416902),(31,12349448340),(32,544992186538917895),(33,218256950845458),(34,936845489315389560),(35,8264929562927666700424),(36,172881056776406533624432470219193250545670),(37,14295695534),(38,15369437357),(39,15369437317),(40,69825901109295),(41,15101239444),(42,1843419),(43,12617973924),(44,12617973908),(45,9799016488),(46,12617973907),(48,1876101),(49,10134634628),(51,14295793757),(52,1876141),(53,572015433302655068),(54,193),(55,69825901289551),(56,1220755),(58,15368962135),(60,11074052136),(61,120958896832659),(62,1515560),(63,38387305919400151960002577),(64,11611185192),(69,1237124),(73,3837377684774584492037),(75,123709286195302),(78,11073994836),(81,936845489315389582),(83,11879702568),(84,123709890871416),(97,123710025072760),(99,954868682239836224),(102,14942277077604128309252),(117,8117414164831204016276),(118,11745419304),(126,67102393526067035731165304),(131,11208286248),(133,828759099600601128),(137,8412724170454983172181),(142,22542136016901),(143,47834259382294),(145,21103644626026188297274718012517597228),(149,123153826013271),(157,1013423727357198486),(169,572010485164728385),(173,123155436830816),(179,549708248595812209745164615800),(193,10134519894),(196,122057670181009),(197,67076987822125),(205,32040297616812779986280454),(206,95118494408840),(230,12483674284),(235,69825498636335),(255,1823994134176776196),(273,572010484829118496),(278,8191291221915823628433),(333,1153052361792815276),(337,936843840987472014),(362,67076719624269),(389,122057334636689),(397,1468229558850871302),(399,53329065574417),(411,15053020595190753755202),(429,104465954029703),(442,936844940499099784),(496,549493036112060435),(510,47831507533831),(543,1745043),(584,1008872844031688745),(634,125352782274665),(648,1842008532686258180),(662,3252517),(672,1783483730447679532),(674,1819512527466643500),(684,571992889958408224),(688,4649056922773817245740),(690,1564844),(699,3318087),(734,123706870472837),(755,6778691661),(756,35738288988177),(785,14905541226988472623148),(800,17282012711237326575327518455906025508),(816,436884902143926289),(854,8523595838),(864,5839044627),(889,743151116342337574),(890,1026926276277772352),(898,6308945939),(900,3099395315890183536646),(908,436884902009708561),(919,46731995906053),(924,35737148137504),(935,572010485164728352),(950,12752224443),(952,1824004582758588422),(963,1876173),(965,8523726910),(967,572010485097603104),(976,53332018855968),(988,32039854998555396720312336),(994,981901280825409620),(1006,572024229395554336),(1007,69823350923296),(1012,468429889805295621),(1030,53332622876704),(1035,8523726942),(1076,123153825849411),(1103,2576128491667288936085707345477676),(1109,101166815166614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744256 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1a43e2813b0399 0x98c3b680550f0e 0x1560a1800f04ca 0x130424f808b0615) (w 0x1e2c2de8417094a 0x86c16185c90d5a 0x3c1d48001041e 0x4227802080e7)) (q (w 0x174031826a8043 0x840c3805500c2 0x14b403982d10556 0x1ce400c85410516) (w 0x120c2ac80150fbe 0x19ac334866f0ce2 0x400d800f089e 0x1ce40068490802b))) (q (q (w 0x400d844f000e 0x1a22006c033002a 0xcc00a800d0046 0x660a180fc801b) (w 0x1e1c03480c301f9 0x50c131826500c2 0x175c11a80448043 0x159400285e900e2)) (q (w 0x30a002c0010556 0x13400480190f0e 0xea40108005009e 0x54019800d0006) (w 0x31a002c03300ea 0x3631a863b0906 0x1b40028001001e 0x1603c802a8003)))) (q (q (q (w 0x4fc023400f8062 0x10fc02585cb00b6 0x60c26b87dd00fe 0x190c005807d001e) (w 0x400d86790cc6 0x1ee2005c62f0ce6 0x179c3d087dd00fe 0x19cc00d878f09ae)) (q (w 0x18bc32186750cf2 0xf2005c0010016 0x1b4005401580e2 0x1f407688aa8017) (w 0xd6a010c04b0033 0x1ee2011c07d020e 0x54c21c807f07f2 0xb54434812b0fba))) (q (q (w 0x135c005841f0272 0xfc053829a8057 0x205c252802f0096 0x2c000807d083e) (w 0xc437a80c68063 0xae00085010056 0x42c1e5832100cd 0xfd405380ed00fa)) (q (w 0x2c017804b0e9e 0x2034337403180fa 0xac31d81390062 0x92015c00b083e) (w 0x135c16a81d70e72 0x2c434812b083e 0x1c2404940258272 0x19418f85110896))))) (q (q (q (q (w 0x88c3dc8337006a 0x107c38283fd0872 0x67401b80ea8063 0x170c1d6802706ea) (w 0x18cc0188133026e 0x10fc00086370c52 0xfe420081f9005e 0x1ac356881707ea)) (q (w 0x18cc31b863b090a 0xac20f83bd004a 0x32013c0010016 0x1b40158027004a) (w 0x3c0ad8020804b 0x1902010c02500fa 0x5843f484d5076e 0x3ba013c1ff0086))) (q (q (w 0x9c06f83b907c2 0x1244323844b00de 0x15642a0854507fa 0x1a1434084d70316) (w 0x94318801b0fbe 0xc6a013c0010016 0x37c1dc86c1023e 0x4408e402b87fa)) (q (w 0x9c0cd802b03fe 0x15641fe85450aee 0x6c3ef80210922 0x1a1432386810316) (w 0x9431884d7077a 0x9434480010016 0x44c332401180da 0x4012800b0022)))) (q (q (q (w 0x19d2005c0250d12 0xbc02940118002 0x10fc03180188043 0x199a007c00f0096) (w 0x4400580030042 0x4600086930002 0x10409183fb0199 0x10402440258bce)) (q (w 0x62c3ef844b00a2 0x6c33c867709ae 0x1cbc0128676804f 0x2c32180210cc6) (w 0x62c01385590a8a 0x443ef867909ae 0x19da012c62f0036 0x7c008802508fe))) (q (q (w 0x2a012c67d0016 0x10c26a40278042 0x227c2a083b70e0a 0x11fc01c80510246) (w 0x6c3ef80970896 0x62c013866b0c7e 0x94005800309ae 0x9c00b402b8022)) (q (w 0x9400580030056 0x8c00a80588007 0x640028008802f 0x8c00b80150076) (w 0x2040148056800b 0xc03e80050aca 0x9c009800c8007 0x16001800b0056)))))) (q (q (q (q (w 0x1ec00481890089 0xafc1164009803a 0x59c185400d8076 0x2a404482a30aca) (w 0x1ab420b800d0012 0x18ec0a185e90bae 0x2600583a9003e 0x38406f872f03fd)) (q (w 0x3bc02f8770801b 0x62c311800d01e6 0x24008802509ae 0x18ec00d80270cde) (w 0x1434f865b003e 0x3a001c00b0006 0x1c33f400580fa 0x1433884f5000f))) (q (q (w 0xc35380010006 0xb40f986f2800b 0x1c6413c828b0ac2 0xc002821b0cc2) (w 0x8ac1d680a28013 0x2401d85d9010e 0x1ce421f802f005a 0x1214036863d0272)) (q (w 0x1400186950d46 0xc04e86a70002 0x24010868a8013 0x2600186710006) (w 0x1a543538485000d 0x40018009000a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h62 h64 h76 h78 h79 h81 h91 h100 h116 h120 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u126 := (R u62 Z3158 62)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744256 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1159 85),(R u62 Z2343 62),(R Z4024 u107 107)⟩,⟨(R Z296 u69 69),(R u21 Z1464 21),Z2651,Z4133⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1750 100),(R (R (R Z3313 u124 124) u126 126) u127 127),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z930 u81 81),(R u101 Z1997 101),Z3666,(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z38 1),Z1213,Z2390,Z4044⟩,⟨Z403,(R u78 Z1532 78),(R u120 Z2795 120),(R Z4157 u124 124)⟩,⟨(R u79 Z765 79),(R u100 Z1859 100),Z3441,(R u79 Z765 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2050 100),Z3773,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2483,Z4082⟩,⟨(R u12 Z463 12),Z1606,(R u120 (R Z2908 u116 116) 120),(R u12 Z463 12)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1895 101),Z3521,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1052 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3901,(R u21 Z1052 21)⟩⟩,⟨⟨(R u12 Z152 12),(R u91 Z1373 91),(R (R Z2567 u58 58) u178 178),(R Z4102 u127 127)⟩,⟨(R u12 Z521 12),Z1657,(R u57 Z3124 57),(R u12 Z521 12)⟩,⟨Z899,(R u101 Z1940 101),Z3610,Z899⟩,⟨(R u85 Z1106 85),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3989,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u85 Z1170 85),(R u78 Z2359 78),Z4028⟩,⟨(R u79 Z335 79),(R (R Z1496 u89 89) u125 125),(R u37 (R u21 Z2710 21) 37),(R Z4138 u124 124)⟩,⟨(R u78 Z705 78),(R u100 Z1754 100),Z3321,(R u78 Z705 78)⟩,⟨Z943,Z2011,Z3690,Z943⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1217 120),(R Z2408 u15 15),Z4065⟩,⟨(R u1 Z408 1),(R u78 Z1543 78),Z2824,(R u1 Z408 1)⟩,⟨(R u79 Z771 79),(R (R u100 Z1868 100) u116 116),Z3488,(R u79 Z771 79)⟩,⟨Z1016,(R u120 (R u100 Z2054 100) 120),Z3816,Z1016⟩⟩,⟨⟨(R u1 Z104 1),Z1288,Z2487,Z4086⟩,⟨(R u12 Z475 12),Z1620,(R u57 Z2923 57),(R u12 Z475 12)⟩,⟨(R u79 Z813 79),Z1905,Z3545,(R u79 Z813 79)⟩,⟨(R u85 Z1068 85),(R (R Z2164 u105 105) u122 122),Z3907,(R u85 Z1068 85)⟩⟩,⟨⟨Z173,(R u123 (R u91 Z1387 91) 123),(R (R Z2590 u113 113) u116 116),(R Z4117 u115 115)⟩,⟨(R u12 Z566 12),(R u37 (R u1 Z1672 1) 37),(R u62 Z3178 62),(R u12 Z566 12)⟩,⟨Z906,(R u37 Z1960 37),Z3632,Z906⟩,⟨(R u85 Z1111 85),(R u37 Z2290 37),Z3999,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1187,(R u78 Z2370 78),Z4035⟩,⟨(R Z375 u136 136),(R u62 Z1507 62),(R u101 (R u85 Z2736 85) 101),Z4143⟩,⟨(R u78 Z717 78),Z1765,Z3327,(R u78 Z717 78)⟩,⟨(R u91 Z967 91),(R (R Z2034 u36 36) u56 56),Z3742,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z66 65),(R u120 Z1221 120),Z2435,Z4070⟩,⟨(R u1 Z421 1),(R (R Z1574 u15 15) u27 27),(R u120 Z2842 120),(R u1 Z421 1)⟩,⟨(R u79 Z775 79),(R u37 Z1875 37),Z3495,(R u79 Z775 79)⟩,⟨(R Z1038 u116 116),(R u57 Z2067 57),Z3823,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2547,(R Z4090 u115 115)⟩,⟨(R u78 Z492 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2927 57),(R u78 Z492 78)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),Z3557,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1077 21),(R Z2169 u122 122),(R Z3911 u115 115),(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u91 Z1425 91),Z2607,(R Z4123 u127 127)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z922,(R u37 Z1971 37),Z3642,Z922⟩,⟨(R u21 Z1133 21),(R u101 Z2317 101),Z4006,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1196,Z2383,(R Z4040 u107 107)⟩,⟨Z392,(R u62 Z1518 62),(R u62 Z2771 62),(R Z4149 u115 115)⟩,⟨(R u78 Z721 78),(R Z1787 u36 36),Z3359,(R u78 Z721 78)⟩,⟨Z989,Z2046,Z3754,Z989⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1226 120),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4074⟩,⟨(R u65 Z443 65),(R u91 (R u79 Z1585 79) 91),(R u120 Z2901 120),(R u65 Z443 65)⟩,⟨(R u12 Z796 12),(R u101 Z1889 101),Z3503,(R u12 Z796 12)⟩,⟨(R u21 Z1044 21),(R u57 Z2080 57),Z3866,(R u21 Z1044 21)⟩⟩,⟨⟨Z139,(R (R Z1336 u89 89) u122 122),Z2560,Z4094⟩,⟨(R u78 Z504 78),Z1647,(R u62 (R u57 Z3111 57) 62),(R u78 Z504 78)⟩,⟨Z894,(R u101 Z1933 101),Z3598,Z894⟩,⟨(R u21 Z1083 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3917 u127 127),(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1449 21),(R (R Z2616 u59 59) u179 179),(R Z4127 u107 107)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1732,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z926,(R u101 Z1985 101),Z3651,Z926⟩,⟨(R u21 Z1144 21),(R u62 Z2332 62),Z4019,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),(R u62 Z2346 62),Z4025⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1470 u157 157),Z2656,(R Z4134 u115 115)⟩,⟨(R u78 Z651 78),(R u100 Z1751 100),Z3317,(R u78 Z651 78)⟩,⟨(R Z931 u81 81),(R u101 Z1998 101),Z3668,(R Z931 u81 81)⟩⟩,⟨⟨(R u1 Z39 1),Z1214,Z2394,Z4045⟩,⟨Z404,Z1537,(R Z2804 u126 126),(R Z4160 u127 127)⟩,⟨(R u79 Z767 79),(R u100 Z1862 100),Z3443,(R u79 Z767 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 Z2051 120),Z3810,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2484,(R Z4083 u107 107)⟩,⟨Z469,Z1608,(R u120 Z2909 120),Z469⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1896 101),Z3522,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1057 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3903,(R u21 Z1057 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u123 (R u91 Z1374 91) 123),Z2586,(R Z4114 u107 107)⟩,⟨(R (R Z538 u15 15) u27 27),Z1658,(R u62 Z3166 62),(R (R Z538 u15 15) u27 27)⟩,⟨Z901,Z1957,Z3611,Z901⟩,⟨(R u85 Z1107 85),Z2276,Z3990,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1171 85),(R u78 Z2362 78),Z4029⟩,⟨(R u79 Z343 79),Z1500,(R u37 (R u21 Z2716 21) 37),(R Z4140 u127 127)⟩,⟨(R u78 Z706 78),Z1755,Z3322,(R u78 Z706 78)⟩,⟨Z946,Z2020,Z3691,Z946⟩⟩,⟨⟨(R u1 Z45 1),(R u120 Z1218 120),(R u79 Z2412 79),Z4066⟩,⟨(R u1 Z414 1),Z1553,Z2825,(R u1 Z414 1)⟩,⟨(R u79 Z772 79),(R (R u100 Z1869 100) u116 116),Z3489,(R u79 Z772 79)⟩,⟨Z1020,(R u100 Z2055 100),Z3817,Z1020⟩⟩,⟨⟨(R u65 Z116 65),Z1305,(R u57 Z2490 57),Z4087⟩,⟨Z479,(R (R Z1627 u28 28) u160 160),(R u57 Z2924 57),Z479⟩,⟨(R u78 Z818 78),(R u37 Z1906 37),Z3546,(R u78 Z818 78)⟩,⟨(R u85 Z1073 85),(R (R Z2166 u105 105) u122 122),(R Z3908 u107 107),(R u85 Z1073 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u91 (R Z1388 u89 89) 91),(R (R (R Z2591 u113 113) u116 116) u122 122),Z4118⟩,⟨(R u12 Z567 12),(R u37 (R u1 Z1677 1) 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u12 Z567 12)⟩,⟨Z908,(R u37 Z1961 37),Z3635,Z908⟩,⟨Z1129,(R Z2299 u173 173),Z4001,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1188,(R u78 Z2373 78),Z4036⟩,⟨Z382,Z1511,(R u101 (R u85 Z2742 85) 101),(R Z4145 u124 124)⟩,⟨(R u78 Z718 78),Z1782,Z3328,(R u78 Z718 78)⟩,⟨(R u91 Z970 91),(R u100 Z2042 100),Z3747,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1223 120),Z2439,Z4071⟩,⟨(R Z429 u137 137),(R (R Z1579 u15 15) u27 27),(R (R Z2858 u115 115) u127 127),(R Z429 u137 137)⟩,⟨Z777,(R u37 Z1879 37),Z3496,Z777⟩,⟨(R Z1039 u116 116),(R u57 Z2070 57),Z3824,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2548,Z4091⟩,⟨Z495,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2928 57),Z495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),Z3559,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1078 21),Z2181,Z3912,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1431,Z2610,(R Z4124 u107 107)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1712,Z3225,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z923,(R u37 Z1972 37),Z3644,Z923⟩,⟨(R u21 Z1140 21),(R (R Z2325 u105 105) u125 125),(R Z4011 u124 124),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1199,Z2385,Z4041⟩,⟨Z400,(R Z1521 u14 14),(R Z2776 u56 56),(R (R Z4151 u115 115) u124 124)⟩,⟨(R u78 Z723 78),(R Z1788 u36 36),Z3388,(R u78 Z723 78)⟩,⟨Z990,(R u120 Z2047 120),Z3756,Z990⟩⟩,⟨⟨Z87,(R u120 Z1227 120),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4076 u124 124)⟩,⟨(R (R Z455 u89 89) u105 105),(R u79 Z1587 79),(R u120 Z2905 120),(R (R Z455 u89 89) u105 105)⟩,⟨Z797,(R u101 Z1890 101),Z3506,Z797⟩,⟨(R u21 Z1046 21),Z2086,Z3868,(R u21 Z1046 21)⟩⟩,⟨⟨Z141,(R (R Z1337 u89 89) u122 122),(R (R Z2562 u58 58) u178 178),(R Z4097 u124 124)⟩,⟨Z505,Z1653,(R u62 (R u57 Z3112 57) 62),Z505⟩,⟨Z896,(R u101 Z1934 101),Z3602,Z896⟩,⟨(R u21 Z1085 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3981,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u21 Z1452 21),(R (R Z2618 u59 59) u179 179),(R Z4128 u107 107)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1734 u36 36),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z927,(R u101 Z1986 101),Z3661,Z927⟩,⟨(R u85 Z1156 85),(R u62 Z2335 62),Z4020,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1167 85),(R Z2351 u14 14),Z4026⟩,⟨(R u79 Z331 79),(R u85 Z1475 85),Z2662,Z4135⟩,⟨(R u79 Z660 79),(R u100 Z1752 100),Z3318,(R u79 Z660 79)⟩,⟨(R Z932 u81 81),(R u101 Z2000 101),Z3670,(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z40 1),(R u120 Z1215 120),Z2399,(R Z4047 u124 124)⟩,⟨Z405,(R u78 Z1538 78),Z2806,(R Z4161 u127 127)⟩,⟨(R u79 Z769 79),(R (R u100 Z1865 100) u116 116),Z3449,(R u79 Z769 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2052,Z3811,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1254 57),Z2485,(R Z4084 u107 107)⟩,⟨(R u12 Z473 12),Z1609,(R u120 (R Z2910 u116 116) 120),(R u12 Z473 12)⟩,⟨(R u79 Z811 79),(R u101 Z1901 101),Z3524,(R u79 Z811 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3904,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u123 (R u91 Z1377 91) 123),(R (R (R Z2588 u113 113) u116 116) u122 122),Z4115⟩,⟨(R u91 (R u79 Z550 79) 91),Z1659,(R u62 Z3167 62),(R u91 (R u79 Z550 79) 91)⟩,⟨Z903,Z1958,Z3612,Z903⟩,⟨(R u85 Z1108 85),(R u37 Z2278 37),Z3995,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1180,Z2366,(R Z4031 u124 124)⟩,⟨(R u79 Z346 79),Z1501,(R u37 (R u21 Z2719 21) 37),(R Z4141 u115 115)⟩,⟨(R u78 Z714 78),Z1758,Z3323,(R u78 Z714 78)⟩,⟨(R Z957 u27 27),Z2026,Z3694,(R Z957 u27 27)⟩⟩,⟨⟨(R u65 Z63 65),Z1219,(R u79 Z2417 79),Z4068⟩,⟨(R u1 Z417 1),Z1557,(R Z2829 u56 56),(R u1 Z417 1)⟩,⟨(R u79 Z773 79),(R (R u100 Z1870 100) u116 116),Z3491,(R u79 Z773 79)⟩,⟨Z1021,(R u120 (R u100 Z2056 100) 120),Z3820,Z1021⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2511,Z4088⟩,⟨(R Z484 u14 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2925 57),(R Z484 u14 14)⟩,⟨(R u78 Z819 78),(R u37 Z1907 37),Z3551,(R u78 Z819 78)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2167 u105 105) u122 122),Z3909,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u91 Z1421 91),Z2600,Z4119⟩,⟨(R u12 Z576 12),(R u37 (R u1 Z1678 1) 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u12 Z576 12)⟩,⟨Z920,(R u37 Z1969 37),Z3639,Z920⟩,⟨(R u21 Z1130 21),(R u101 Z2304 101),(R Z4003 u115 115),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1193,(R Z2376 u126 126),Z4037⟩,⟨Z385,(R u62 Z1513 62),Z2753,(R Z4147 u127 127)⟩,⟨(R u78 Z719 78),Z1784,Z3351,(R u78 Z719 78)⟩,⟨(R u91 Z979 91),(R u120 (R u100 Z2043 100) 120),Z3749,(R u91 Z979 91)⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1224 120),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4072 u115 115)⟩,⟨(R u65 Z434 65),(R u79 Z1582 79),(R u120 Z2888 120),(R u65 Z434 65)⟩,⟨(R u12 Z794 12),(R u37 Z1882 37),Z3500,(R u12 Z794 12)⟩,⟨(R Z1040 u116 116),(R u57 Z2074 57),Z3825,(R Z1040 u116 116)⟩⟩,⟨⟨(R u65 Z129 65),Z1331,Z2553,Z4092⟩,⟨(R u78 Z502 78),Z1635,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z502 78)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),Z3560,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1080 21),Z2188,Z3913,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1446 u76 76) u124 124),Z2613,(R Z4125 u107 107)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1729,Z3227,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z924,(R u37 Z1974 37),Z3645,Z924⟩,⟨(R u21 Z1142 21),Z2329,(R Z4015 u127 127),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨Z35,(R Z1205 u56 56),Z2387,Z4042⟩,⟨Z401,Z1527,(R u120 Z2791 120),(R (R Z4153 u115 115) u127 127)⟩,⟨(R u79 Z761 79),(R u100 Z1798 100),Z3412,(R u79 Z761 79)⟩,⟨Z992,(R u100 Z2048 100),Z3757,Z992⟩⟩,⟨⟨Z88,(R u120 Z1228 120),Z2467,(R Z4078 u127 127)⟩,⟨Z459,(R u91 (R u79 Z1591 79) 91),(R u120 (R Z2906 u116 116) 120),Z459⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1892 101),Z3517,(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1048 21),Z2117,Z3898,(R u21 Z1048 21)⟩⟩,⟨⟨(R u12 Z146 12),(R (R Z1338 u89 89) u122 122),(R (R Z2563 u58 58) u178 178),(R Z4098 u124 124)⟩,⟨Z512,Z1655,(R u57 Z3117 57),Z512⟩,⟨Z897,(R u101 Z1937 101),Z3608,Z897⟩,⟨(R u85 Z1103 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3983,(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z291 78),(R u21 Z1455 21),(R (R Z2619 u59 59) u179 179),(R (R Z4130 u107 107) u124 124)⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1735 u36 36),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 (R u78 Z645 78) 79)⟩,⟨Z928,(R u101 Z1988 101),Z3663,Z928⟩,⟨(R u85 Z1157 85),Z2340,Z4021,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1168 85),Z2356,(R Z4027 u115 115)⟩,⟨(R u79 Z334 79),(R u85 Z1487 85),Z2700,Z4136⟩,⟨(R u78 Z702 78),(R u100 Z1753 100),Z3319,(R u78 Z702 78)⟩,⟨Z936,Z2009,Z3689,Z936⟩⟩,⟨⟨(R u1 Z43 1),Z1216,(R Z2406 u15 15),(R Z4049 u127 127)⟩,⟨Z406,(R u78 Z1540 78),Z2823,(R (R Z4166 u124 124) u127 127)⟩,⟨(R u79 Z770 79),(R (R u100 Z1867 100) u116 116),Z3475,(R u79 Z770 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 Z2053 120),Z3813,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1256 u27 27),Z2486,Z4085⟩,⟨(R u12 Z474 12),Z1614,(R u120 (R Z2911 u116 116) 120),(R u12 Z474 12)⟩,⟨(R u79 Z812 79),(R u101 (R Z1904 u69 69) 101),Z3525,(R u79 Z812 79)⟩,⟨(R u85 Z1064 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3905,(R u85 Z1064 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u123 (R u91 Z1385 91) 123),(R (R (R Z2589 u113 113) u116 116) u122 122),Z4116⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 (R u1 Z1666 1) 37),(R u62 Z3168 62),(R u91 (R u79 Z555 79) 91)⟩,⟨Z904,(R u37 Z1959 37),Z3613,Z904⟩,⟨(R u85 Z1109 85),(R u37 Z2287 37),(R Z3997 u107 107),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1182,(R u78 Z2368 78),(R Z4033 u127 127)⟩,⟨(R Z349 u69 69),(R u62 Z1504 62),(R u37 (R u21 Z2720 21) 37),Z4142⟩,⟨(R u78 Z716 78),Z1763,Z3325,(R u78 Z716 78)⟩,⟨(R Z962 u27 27),(R (R Z2032 u36 36) u56 56),Z3703,(R Z962 u27 27)⟩⟩,⟨⟨(R u65 Z64 65),Z1220,(R (R Z2429 u107 107) u127 127),(R Z4069 u107 107)⟩,⟨(R u1 Z420 1),Z1562,(R Z2830 u56 56),(R u1 Z420 1)⟩,⟨(R u79 Z774 79),(R u37 Z1873 37),Z3493,(R u79 Z774 79)⟩,⟨(R Z1037 u116 116),(R u120 Z2057 120),Z3821,(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2541,(R Z4089 u115 115)⟩,⟨(R u78 Z491 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2926 57),(R u78 Z491 78)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),Z3555,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1076,(R (R Z2168 u105 105) u122 122),Z3910,Z1076⟩⟩,⟨⟨Z179,(R u91 Z1422 91),Z2606,(R Z4121 u124 124)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z921,(R u37 Z1970 37),Z3641,Z921⟩,⟨(R u21 Z1131 21),(R u101 Z2311 101),Z4005,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1194,Z2382,Z4039⟩,⟨Z391,(R u62 Z1515 62),(R u62 Z2770 62),(R Z4148 u115 115)⟩,⟨(R u78 Z720 78),Z1785,Z3352,(R u78 Z720 78)⟩,⟨(R (R Z985 u81 81) u115 115),(R u120 Z2045 120),Z3752,(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨(R u65 Z69 65),Z1225,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4073⟩,⟨(R u65 Z437 65),(R u91 Z1584 91),(R u120 Z2899 120),(R u65 Z437 65)⟩,⟨(R u12 Z795 12),(R u37 (R Z1888 u5 5) 37),Z3501,(R u12 Z795 12)⟩,⟨(R Z1041 u116 116),(R u57 Z2076 57),Z3854,(R Z1041 u116 116)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1335 u89 89),Z2557,Z4093⟩,⟨(R u78 Z503 78),Z1643,(R u62 (R u57 Z3106 57) 62),(R u78 Z503 78)⟩,⟨Z883,(R u101 Z1932 101),Z3561,Z883⟩,⟨(R u21 Z1081 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3915 u124 124),(R u21 Z1081 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1447,(R (R Z2615 u59 59) u179 179),(R (R Z4126 u107 107) u115 115)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1730,Z3231,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z925,(R Z1983 u167 167),Z3649,Z925⟩,⟨(R u21 Z1143 21),Z2330,Z4017,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1206 u56 56),Z2388,(R Z4043 u115 115)⟩,⟨Z402,(R u78 Z1529 78),(R u120 Z2792 120),(R Z4156 u124 124)⟩,⟨(R u79 Z764 79),(R (R Z1817 u107 107) u115 115),Z3427,(R u79 Z764 79)⟩,⟨Z1001,(R u120 (R u100 Z2049 100) 120),Z3769,Z1001⟩⟩,⟨⟨(R u1 Z90 1),Z1229,Z2473,Z4081⟩,⟨(R u12 Z462 12),(R u91 (R u79 Z1596 79) 91),(R u120 (R Z2907 u116 116) 120),(R u12 Z462 12)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1894 101),Z3519,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1050 21),Z2135,Z3900,(R u21 Z1050 21)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1339 u89 89) u122 122),(R (R Z2565 u58 58) u178 178),(R Z4101 u127 127)⟩,⟨(R u12 Z516 12),Z1656,(R u57 Z3118 57),(R u12 Z516 12)⟩,⟨Z898,(R u101 Z1938 101),Z3609,Z898⟩,⟨(R u85 Z1104 85),(R u100 Z2260 100),Z3987,(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z293 78),(R u21 Z1458 21),Z2649,(R (R Z4132 u107 107) u127 127)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1749 100),(R u120 Z3310 120),(R u79 (R u78 Z647 78) 79)⟩,⟨Z929,(R u101 Z1995 101),Z3665,Z929⟩,⟨(R u85 Z1158 85),(R u62 Z2341 62),Z4023,(R u85 Z1158 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
