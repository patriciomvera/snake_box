import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s2676027 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953460909) (lf 14967070875) (lf 3326245)) (node (lf 29138736029715) (lf 11658900734477227950124) (lf 59380406698052) (lf 3285391)) (node (lf 1466531) (lf 13758931077) (lf 16980484301) (lf 98967321215016)) (node (lf 483373) (lf 14027448519) (lf 8389615707) (lf 876630))) (node (node (lf 2483200005) (lf 33538661834773) (lf 139103053766869) (lf 3277107)) (node (lf 1677885448) (lf 16980091053) (lf 60480052543526) (lf 126453501706256)) (node (lf 125905692598437) (lf 14564253833) (lf 16040960209) (lf 116560312827956)) (node (lf 1053944579064430754) (lf 14027448465) (lf 563017030879117372) (lf 136354877866086))) (node (node (lf 4765048839) (lf 2023609) (lf 53332690001999) (lf 3293509)) (node (lf 1564833) (lf 35738356162593) (lf 1908967) (lf 15435874328)) (node (lf 10846892702916925472774) (lf 12175328519692063703106) (lf 1153052362329948336) (lf 12885778496)) (node (lf 3288719399) (lf 14698586323) (lf 17249050849) (lf 3288719399))) (node (node (lf 13758472325) (lf 4501284810151336230938) (lf 123709890961569) (lf 3260753)) (node (lf 1581217) (lf 1597507) (lf 893035) (lf 14228414548)) (node (lf 97318121824421) (lf 15906513101) (lf 2056371) (lf 1925315)) (node (lf 26941189333009) (lf 51682885648454) (lf 3350935) (lf 26941189333009)))) (node (node (node (lf 286727) (lf 12953460881) (lf 68725987057755) (lf 3326247)) (node (lf 46730922074117) (lf 12685107381) (lf 128108474179749) (lf 3219847)) (node (lf 55528357437477) (lf 125908377247941) (lf 139104127393965) (lf 116559507521576)) (node (lf 483363) (lf 13893165199) (lf 16980599003) (lf 125359358771296))) (node (node (lf 11074084997) (lf 32988906012692) (lf 139103322218709) (lf 3195197)) (node (lf 1532059) (lf 4362592303) (lf 127008828350631) (lf 138548129792016)) (node (lf 99517413499013) (lf 1044953874766020804) (lf 17248919785) (lf 126455917625396)) (node (lf 7315267629) (lf 123709085556881) (lf 1153060609606779068) (lf 16912449643))) (node (node (lf 22541666164743) (lf 16711622837) (lf 6376054863) (lf 3227975)) (node (lf 1826971) (lf 35738289045536) (lf 15638257833) (lf 16912449560)) (node (lf 15503532199) (lf 1695939) (lf 1007699) (lf 14227767363)) (node (lf 7449468967) (lf 50583239802948) (lf 17249018049) (lf 7449468967))) (node (node (lf 113261375783055) (lf 16845889723) (lf 9445746397716005126304) (lf 3293533)) (node (lf 15101075617) (lf 811075) (lf 1941739) (lf 15033720928)) (node (lf 101716705222823) (lf 15906480269) (lf 1126035161941164210) (lf 16913031292)) (node (lf 35737416572945) (lf 15101272277) (lf 3326217) (lf 35737416572945)))) (node (node (node (lf 1335429) (lf 3557187603) (lf 68725987057741) (lf 3260715)) (node (lf 10182981044251920580612) (lf 12953559221) (lf 1044961022799544484) (lf 92368640737296)) (node (lf 29140078338053) (lf 56630687948871) (lf 7449927727) (lf 126455112319016)) (node (lf 1417379) (lf 53331750412305) (lf 2072701) (lf 136354475212896))) (node (node (lf 13221601413) (lf 103915996881045) (lf 16980386013) (lf 3211583)) (node (lf 12684796045) (lf 12953575599) (lf 9076843046387410583718) (lf 12080021528)) (node (lf 6641602578041397330052) (lf 1044953874766020744) (lf 17248919729) (lf 138550545711156)) (node (lf 11879686309) (lf 1712273) (lf 7449862207) (lf 11879686309))) (node (node (lf 9740061023700435124228) (lf 106115288703145) (lf 1843297) (lf 3195211)) (node (lf 999903581619568782) (lf 141300197728433) (lf 16712016101) (lf 12080930868)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 679987) (lf 15033172035)) (node (lf 16040468655) (lf 121510599237843) (lf 3162371) (lf 16040468655))) (node (node (lf 6493974569610265067656) (lf 68723839311931) (lf 6913040483) (lf 3162467)) (node (lf 123708011454609) (lf 1859779) (lf 1941613) (lf 15436374118)) (node (lf 128104984289445) (lf 6376005711) (lf 2039929) (lf 126458065109076)) (node (lf 97318524493969) (lf 136354476007636) (lf 3293461) (lf 97318524493969)))) (node (node (node (lf 1409359877) (lf 12550840499) (lf 12839492372788973043788) (lf 3211569)) (node (lf 14295670933) (lf 16980123837) (lf 61029808365639) (lf 116557896908816)) (node (lf 88255274378863047984037892) (lf 15503843527) (lf 16040714415) (lf 138549740404776)) (node (lf 1532079) (lf 1712335) (lf 68727664902236) (lf 136354743648356))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 16980353229) (lf 3178821)) (node (lf 990895282853200012) (lf 1564847) (lf 136904835916005) (lf 14227767320)) (node (lf 8412526040113556504708) (lf 745551) (lf 17248690353) (lf 12885606464)) (node (lf 15906218149) (lf 6107603027) (lf 7382745150) (lf 15906218149))) (node (node (lf 92368641532036) (lf 4228358203) (lf 53332622835744) (lf 3342667)) (node (lf 53330676293657) (lf 9445602264933595545760) (lf 16712016041) (lf 1597475)) (node (lf 26391030841380) (lf 6241755205) (lf 2023635) (lf 15436636262)) (node (lf 16040452239) (lf 972894631594852500) (lf 3252619) (lf 16040452239))) (node (node (lf 7674638256168252850312) (lf 68723839311917) (lf 59930162520133) (lf 3309933)) (node (lf 417827) (lf 11953868503918561476612) (lf 13429788191944845393964) (lf 1925283)) (node (lf 8560118005452542083208) (lf 5302181903) (lf 1121531562716496056) (lf 138552693194836)) (node (lf 11879702673) (lf 8255152219) (lf 3178789) (lf 11879702673))))) (node (node (node (node (lf 155653) (lf 11879686289) (lf 9224371956933029675162) (lf 3211559)) (node (lf 46730922074131) (lf 106115557187765) (lf 59380406698020) (lf 3342703)) (node (lf 1859747) (lf 15369674949) (lf 16980484269) (lf 105564391079976)) (node (lf 876589) (lf 16040730831) (lf 8389615675) (lf 1925206))) (node (node (lf 4630683653) (lf 29140480991253) (lf 14832853205) (lf 3309875)) (node (lf 2147688456) (lf 9298023808194401697964) (lf 56631426072614) (lf 9664552976)) (node (lf 99517145063557) (lf 14564335813) (lf 17248936145) (lf 12080300084)) (node (lf 1417261) (lf 15101206733) (lf 68726725247036) (lf 138553901154406))) (node (node (lf 1122313) (lf 1107989974287270054) (lf 6510338135) (lf 3342661)) (node (lf 1826977) (lf 35738221944865) (lf 15638257833) (lf 876568)) (node (lf 10847144907794593103878) (lf 1695949) (lf 1153052362061512880) (lf 15772155968)) (node (lf 4228259887) (lf 119860996235458) (lf 17249050817) (lf 4228259887))) (node (node (lf 918828891648401540) (lf 12685107355) (lf 9445746397716005191888) (lf 3293521)) (node (lf 1843361) (lf 565315) (lf 909419) (lf 704547)) (node (lf 101716168335525) (lf 14832738501) (lf 1859795) (lf 16643981379)) (node (lf 35737416605737) (lf 6308946002) (lf 3178761) (lf 35737416605737)))) (node (node (node (lf 548871) (lf 7084346957107568115856) (lf 68725718605909) (lf 3162411)) (node (lf 46732801155093) (lf 139100906021045) (lf 130307497435301) (lf 9663873040)) (node (lf 29139809902597) (lf 125908377182341) (lf 9298226494919463764140) (lf 11274993704)) (node (lf 876603) (lf 16040714383) (lf 16980598971) (lf 126458870415456))) (node (node (lf 13221568645) (lf 29140413874196) (lf 15101305045) (lf 3277117)) (node (lf 1794203) (lf 1432179870104240174) (lf 131407143297191) (lf 286744)) (node (lf 125906229502117) (lf 972891882010476680) (lf 15906709713) (lf 12080472116)) (node (lf 4094009381) (lf 14027432081) (lf 1139548160517701820) (lf 16913358972))) (node (node (lf 22541666164741) (lf 12953526441) (lf 12913153249393756520526) (lf 3293511)) (node (lf 12819062927) (lf 35738154827808) (lf 16712016101) (lf 11274616867)) (node (lf 15503581351) (lf 1925327) (lf 1007667) (lf 14228676692)) (node (lf 7449600047) (lf 50583239802900) (lf 141303956119745) (lf 7449600047))) (node (node (lf 2951695242168969052168) (lf 9224227824150620029082) (lf 9445746397715736690848) (lf 3342685)) (node (lf 12953329809) (lf 1614019) (lf 1958123) (lf 15301640227)) (node (lf 97318121824393) (lf 8707854109071898083468) (lf 16712130791) (lf 14227783764)) (node (lf 11215841098488869093392) (lf 136904298930389) (lf 3178773) (lf 11215841098488869093392)))) (node (node (node (lf 1597573) (lf 3959840787) (lf 68725718556749) (lf 3309867)) (node (lf 10182981059645083369476) (lf 139101174472885) (lf 1062975421309026468) (lf 98965710602256)) (node (lf 55528894341157) (lf 56630687883271) (lf 13503516619794991923246) (lf 11275165736)) (node (lf 1532077) (lf 53331750395921) (lf 68727732019293) (lf 138553498501216))) (node (node (lf 11074183301) (lf 846777897163571364) (lf 139103053717709) (lf 3309887)) (node (lf 846764701211852940) (lf 1581247) (lf 9076870068535266164902) (lf 12885426200)) (node (lf 8412526040113757855906) (lf 1044953874766004360) (lf 15906513073) (lf 12885450816)) (node (lf 15906250925) (lf 15101206673) (lf 8188182622) (lf 15906250925))) (node (node (lf 9731907717) (lf 136901614280873) (lf 53332690051105) (lf 3244363)) (node (lf 1318945) (lf 141300197695665) (lf 136904835899561) (lf 12885426211)) (node (lf 22542605918217) (lf 5436448837) (lf 67076786634802) (lf 15033983072)) (node (lf 11745419407) (lf 121510599237829) (lf 3187075) (lf 11745419407))) (node (node (lf 7674566190327676371080) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3228003)) (node (lf 1335331) (lf 1613893) (lf 68726792429645) (lf 876579)) (node (lf 128105521225897) (lf 7449747535) (lf 141303956054201) (lf 14227955796)) (node (lf 11879702697) (lf 1794139) (lf 3326229) (lf 11879702697)))) (node (node (node (lf 2483101701) (lf 1532083) (lf 123709890978005) (lf 3326257)) (node (lf 117110136283269) (lf 12685058221) (lf 56631493189671) (lf 9664380944)) (node (lf 88255274414894044026257412) (lf 126457663250626) (lf 131407143362735) (lf 105565196386356)) (node (lf 1925295) (lf 14027448465) (lf 68727664902204) (lf 138553766936676))) (node (node (lf 2617319431) (lf 846777897163456660) (lf 1826911) (lf 3195205)) (node (lf 990895282450497676) (lf 1581121) (lf 15638257893) (lf 704536)) (node (lf 1368103) (lf 876623) (lf 1153052362330144976) (lf 123158187999296)) (node (lf 15906349229) (lf 5704933395) (lf 17249050873) (lf 15906349229))) (node (node (lf 9731940485) (lf 4094124083) (lf 53332488618016) (lf 3178833)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 1908905) (lf 1335363)) (node (lf 22542538801160) (lf 7315497029) (lf 2023603) (lf 876611)) (node (lf 8781505959783715618958) (lf 990909030104334484) (lf 3260675) (lf 8781505959783715618958))) (node (node (lf 7674638256168252833928) (lf 68723570810925) (lf 59930162520101) (lf 3342701)) (node (lf 811043) (lf 11953940561512599404548) (lf 16980484325) (lf 16644333688)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 1153058409375531192) (lf 15033172054)) (node (lf 106114751766697) (lf 6376087635) (lf 3227941) (lf 106114751766697))))) (node (node (node (node (lf 286725) (lf 12953460905) (lf 1810525) (lf 3227943)) (node (lf 46732801122323) (lf 12953559227) (lf 55531914428452) (lf 3252619)) (node (lf 1351717) (lf 14295801989) (lf 139104127590605) (lf 11274838056)) (node (lf 385059) (lf 14966972615) (lf 1007707) (lf 16643981398))) (node (node (lf 4630814725) (lf 33538661720085) (lf 16980353243) (lf 3326259)) (node (lf 17593863929864) (lf 1564735) (lf 60480052314150) (lf 15771762704)) (node (lf 125906229469349) (lf 14564237449) (lf 17248936113) (lf 123157382692916)) (node (lf 3288703013) (lf 1712333) (lf 1153060609606910172) (lf 16643981419))) (node (node (lf 13745036271623) (lf 12953526453) (lf 6510338127) (lf 3162439)) (node (lf 1269903) (lf 35738289143856) (lf 16712016103) (lf 1925144)) (node (lf 11745435815) (lf 1679555) (lf 1153051262549885104) (lf 136352327729216)) (node (lf 7449485359) (lf 1744981) (lf 141304224555201) (lf 7449485359))) (node (node (lf 11745239183) (lf 16845873339) (lf 8302034753247350751392) (lf 3178845)) (node (lf 12953329809) (lf 581699) (lf 876643) (lf 1335382)) (node (lf 92919941079177) (lf 15906480325) (lf 1859763) (lf 16644595832)) (node (lf 26941055115281) (lf 5839142982) (lf 3211529) (lf 26941055115281)))) (node (node (node (lf 548883) (lf 1466419) (lf 53332555767885) (lf 3195179)) (node (lf 46732801122309) (lf 16980091067) (lf 1062977070778040516) (lf 9663963152)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 1957999) (lf 123156577386536)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 16846119099) (lf 15033262176))) (node (node (lf 10000375941) (lf 32988905898004) (lf 139103322218701) (lf 3326269)) (node (lf 12684845197) (lf 12953575611) (lf 9076870068535266394310) (lf 1335320)) (node (lf 125905692565637) (lf 1044949476048404616) (lf 15906709681) (lf 15772057652)) (node (lf 7315234853) (lf 1843409) (lf 1153060608667254972) (lf 138555109113976))) (node (node (lf 22541666230281) (lf 16711688377) (lf 15101321435) (lf 3342663)) (node (lf 1564815) (lf 106115691389105) (lf 1908965) (lf 11275624488)) (node (lf 1035923583082487970) (lf 1794243) (lf 811091) (lf 704579)) (node (lf 11879702695) (lf 46734747664404) (lf 17248821441) (lf 11879702695))) (node (node (lf 2951695242168969035784) (lf 1548349) (lf 9445746396616225063072) (lf 3244383)) (node (lf 15100813457) (lf 1630403) (lf 1925347) (lf 15302156388)) (node (lf 128104984289447) (lf 1695823) (lf 2040055) (lf 123159530176596)) (node (lf 11215908654132681342992) (lf 16711885013) (lf 3227925) (lf 11215908654132681342992)))) (node (node (node (lf 13020446852) (lf 11289668610479358230546) (lf 12839366271999406669900) (lf 3326251)) (node (lf 12147925125) (lf 12953559213) (lf 1062977070777794724) (lf 105562780467216)) (node (lf 55528894275589) (lf 12027664488512300269574) (lf 16040911055) (lf 15771959336)) (node (lf 1925293) (lf 1513254010252525584) (lf 68727731888189) (lf 15301697636))) (node (node (lf 13221666949) (lf 846777897163571348) (lf 14832804045) (lf 3326271)) (node (lf 990879889287708812) (lf 12953575599) (lf 9076870067985174806694) (lf 548888)) (node (lf 8412490009117514285188) (lf 647245) (lf 17248886961) (lf 13087801408)) (node (lf 12684992677) (lf 1728595) (lf 8188182590) (lf 12684992677))) (node (node (lf 11342520453) (lf 136902151184553) (lf 53332622934096) (lf 3260747)) (node (lf 35736342700049) (lf 7121298999747529801888) (lf 15638241449) (lf 12886237248)) (node (lf 26940786647049) (lf 6241787981) (lf 2056439) (lf 15301640259)) (node (lf 16040452263) (lf 990910679573217476) (lf 3195139) (lf 16040452263))) (node (node (lf 7674638247921714299016) (lf 35738221977645) (lf 15504023779) (lf 3178861)) (node (lf 303139) (lf 55531042086981) (lf 68726792429613) (lf 1925155)) (node (lf 8560118009301034123428) (lf 6375989319) (lf 1153058410315186392) (lf 15772319828)) (node (lf 106114751783057) (lf 6376104027) (lf 3326235) (lf 106114751783057)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 139103322218715) (lf 3162419)) (node (lf 18143619751945) (lf 139100905971885) (lf 61029808136231) (lf 123154966773776)) (node (lf 99517413531813) (lf 14564253893) (lf 1076488969238724782) (lf 12080144436)) (node (lf 1532067) (lf 15101206735) (lf 68727664771132) (lf 15435915366))) (node (node (lf 4764803079) (lf 1564857) (lf 53332690034775) (lf 3227973)) (node (lf 990895282853150860) (lf 35738356260913) (lf 128108608659625) (lf 15033171992)) (node (lf 56628003282983) (lf 745539) (lf 1153052362330144944) (lf 125357211287616)) (node (lf 15906218125) (lf 6107619411) (lf 141304224751841) (lf 15906218125))) (node (node (lf 11611021453) (lf 4094124059) (lf 123710025212121) (lf 3211601)) (node (lf 1297089473536073744) (lf 9445602264933327044768) (lf 16712016041) (lf 1597603)) (node (lf 26391030841352) (lf 7315628109) (lf 2056419) (lf 1925187)) (node (lf 1450033) (lf 990910679573102740) (lf 3293443) (lf 1450033))) (node (node (lf 3422724115) (lf 11658630518499585720364) (lf 55531981545509) (lf 3211631)) (node (lf 1351843) (lf 14295867589) (lf 15906676941) (lf 16912449571)) (node (lf 8560118009301034107016) (lf 7449731087) (lf 2056315) (lf 15301640278)) (node (lf 11879686313) (lf 8255168603) (lf 3260709) (lf 11879686313))))) (node (node (node (node (lf 155655) (lf 11879653521) (lf 53332555817045) (lf 3309863)) (node (lf 29138736029701) (lf 139101174472891) (lf 59380406452260) (lf 3187075)) (node (lf 29140078370853) (lf 15369543813) (lf 139104127590573) (lf 13087604776)) (node (lf 876591) (lf 16040714439) (lf 1007675) (lf 16912449622))) (node (node (lf 10000343173) (lf 32988906012708) (lf 123709890928845) (lf 3178813)) (node (lf 155037179535378) (lf 4362592315) (lf 128108608413863) (lf 136349106503696)) (node (lf 125905424130181) (lf 14564335753) (lf 16040730801) (lf 125356405981236)) (node (lf 4094042157) (lf 15101206733) (lf 1153060609606910140) (lf 16644923512))) (node (node (lf 22541129293831) (lf 12416622761) (lf 6376087639) (lf 3211591)) (node (lf 1564827) (lf 35738289143840) (lf 136904835915945) (lf 16643981336)) (node (lf 127005338443943) (lf 1925325) (lf 1007715) (lf 138551351017536)) (node (lf 4228243495) (lf 51132995510293) (lf 17249018081) (lf 4228243495))) (node (node (lf 13892722831) (lf 12819325083) (lf 9445746397716005191840) (lf 3277149)) (node (lf 15100813457) (lf 680003) (lf 1007723) (lf 15033172003)) (node (lf 128104447402149) (lf 13758931085) (lf 1728691) (lf 16912449603)) (node (lf 35737416605713) (lf 6308945990) (lf 3293449) (lf 35737416605713)))) (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 68725987057749) (lf 3244331)) (node (lf 10182836929063844724740) (lf 106115557138605) (lf 1062977070778040484) (lf 10939924496)) (node (lf 55528088969221) (lf 1630279) (lf 7449927759) (lf 125355600674856)) (node (lf 1433773) (lf 1712209) (lf 1135045110511911098) (lf 15772418144))) (node (node (lf 11074117765) (lf 103916265447589) (lf 15101305037) (lf 3162431)) (node (lf 14832378005) (lf 12953575611) (lf 9076870068535266394278) (lf 11274616856)) (node (lf 125906229436549) (lf 1044953874094915720) (lf 17248919761) (lf 136351522422836)) (node (lf 7315365933) (lf 15101206673) (lf 8255168575) (lf 7315365933))) (node (node (lf 9739988966106397196292) (lf 16711622825) (lf 15101321423) (lf 3162443)) (node (lf 1826959) (lf 106115557171377) (lf 15638241449) (lf 12080021539)) (node (lf 1384489) (lf 1925339) (lf 811059) (lf 1597526)) (node (lf 12819243183) (lf 50583239688212) (lf 1157563659344150720) (lf 12819243183))) (node (node (lf 97317584773257) (lf 35738222026805) (lf 1859683) (lf 3318163)) (node (lf 15101075617) (lf 1728707) (lf 2056427) (lf 15435874339)) (node (lf 97318121808009) (lf 5436465223) (lf 2023655) (lf 125358553464916)) (node (lf 106114751783081) (lf 16711950553) (lf 3277077) (lf 106114751783081)))) (node (node (node (lf 1089541) (lf 1482931) (lf 12839492374438441861196) (lf 3178801)) (node (lf 14295408773) (lf 139101174472877) (lf 1892455) (lf 13087408144)) (node (lf 88253503491431971867082756) (lf 12027736546106338197510) (lf 16040911023) (lf 136350717116456)) (node (lf 1433763) (lf 15101206735) (lf 68726792364093) (lf 15772450916))) (node (node (lf 13221798021) (lf 828761849185206420) (lf 16980353237) (lf 3350935)) (node (lf 990895282853200020) (lf 1564859) (lf 15638257893) (lf 1597464)) (node (lf 8412526037914533249156) (lf 876621) (lf 15638077617) (lf 116561118134336)) (node (lf 11611185293) (lf 5839167571) (lf 8188051518) (lf 11611185293))) (node (node (lf 11342585993) (lf 1116998273120764072) (lf 53332622934048) (lf 3293515)) (node (lf 53328528744465) (lf 9445602264933595545776) (lf 2040041) (lf 548899)) (node (lf 216195324652584968) (lf 7315529805) (lf 2023651) (lf 15302418532)) (node (lf 16040583343) (lf 990910679573217428) (lf 3227907) (lf 16040583343))) (node (node (lf 7674638256168252850316) (lf 68723839311925) (lf 1876069) (lf 3195245)) (node (lf 319523) (lf 55531042021381) (lf 13429720636300764741676) (lf 1335403)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 1153058410315186360) (lf 136353669906516)) (node (lf 12953460911) (lf 6241869907) (lf 3326241) (lf 12953460911)))) (node (node (node (lf 1409392645) (lf 33538661834789) (lf 15101305051) (lf 3227955)) (node (lf 2147688468) (lf 16980091061) (lf 60480052543558) (lf 125353990062096)) (node (lf 95119098552453) (lf 14564335815) (lf 17248936173) (lf 13087703092)) (node (lf 1925307) (lf 123709085573265) (lf 563017030879117372) (lf 15772467302))) (node (node (lf 2617368583) (lf 1515687) (lf 6510338139) (lf 3260741)) (node (lf 14966595739) (lf 35738356260897) (lf 16712016103) (lf 15301640216)) (node (lf 56627600613383) (lf 876635) (lf 1071986469257216176) (lf 126456722931776)) (node (lf 1433647) (lf 5839151123) (lf 141304224751809) (lf 1433647))) (node (node (lf 13758505101) (lf 4228341811) (lf 141302345474265) (lf 3244369)) (node (lf 1319057) (lf 9445602263833815416992) (lf 1925227) (lf 14227767331)) (node (lf 26391030824968) (lf 6241755149) (lf 2056403) (lf 1597547)) (node (lf 35737416622121) (lf 52232641470535) (lf 3326211) (lf 35737416622121))) (node (node (lf 1220629) (lf 11658900736126696767532) (lf 59930162274341) (lf 3244399)) (node (lf 1368227) (lf 15369609413) (lf 15906676909) (lf 16912769148)) (node (lf 368675) (lf 4058707078566841466894) (lf 1024123) (lf 15435874390)) (node (lf 106114751766673) (lf 4501428942933745877018) (lf 3309861) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ea3d7c4370b55 0x4a604a81290536 0x1ec604a81230475 0xf8a3d9c57f0b6d) (w 0x15242db47b5876e 0x1ee61b380628f6f 0x115a3ddc08b0451 0x76403447bd8822)) (q (w 0x113c226835080d3 0x1efe2a883e283b3 0xf541eb80350029 0x1f0e2af83d68f83) (w 0x8d23e2c3b70795 0xc141ec47c78482 0x1de427d876e8f93 0x16fc2de873a8f97))) (q (q (w 0x1f3e2aa85a48f9b 0xabe15782b50341 0x1c8215ac471093d 0x1cda3e8c72f07da) (w 0x1f563a287d387da 0x1f5e36383ed0d71 0x1f6636383ef0d79 0x1f6e3c880e90e89)) (q (w 0x12323eec6890ca1 0x92c35947df89f6 0x95436347e18d5e 0x16ca12ac6af0d66) (w 0x15242d947e38afe 0xf523f3c3e10fcb 0xedc1e647e985fa 0x1fb62bf85b48fd7)))) (q (q (q (w 0x47409287970341 0x135c2bd47ef81fa 0x1fc62ad82348af7 0xf723f9c1fb0341) (w 0x15b42bc47f585fa 0x13ec2d647f789ba 0x184c33786568ff3 0x1f9a3fdc18d0682)) (q (w 0x11621bcc37906fa 0x1f9e35d837d8886 0x18560c685e10c29 0x16a23fec54f0909) (w 0x162c0d047ff853e 0x108c21a83509003 0x20160d881a09007 0x1d9637d87650029))) (q (q (w 0x10e4403c5010b59 0x202e2b784b29013 0x203610b829f0469 0x13c42d6480f8132) (w 0x8142e182de9023 0x20562c285b69027 0xd4240bc54b0b6d 0x15441e64819884a)) (q (w 0x184e309818c9037 0x147240ec4310ffd 0xd9429d481f870e 0x140c0fe85449043) (w 0x20963db83e29047 0x8b23e0c8030f81 0x25c1ee4803821a 0x5421a82fd104f))))) (q (q (q (q (w 0x1f063e083c106a2 0x1672414c4350fe9 0x10c199482b8afe 0x15fc2cd482d871e) (w 0x89a418c4f1105f 0xc0c2484833821a 0x20de22183e0906b 0x1f0241cc5510451)) (q (w 0x3fc176831907da 0x19f241dc6c50f83 0x144c3eec3410fba 0x56241fc2a9107b) (w 0x1a142eb4841820a 0x2116007860f1087 0x562423c29d0341 0xa2c4234849821a))) (q (q (w 0x3c42186528517 0x1a1432948438682 0x212e2a38482908f 0x116a426c217046d) (w 0x2ac201484f81b6 0xa3415081a090a3 0x206621c8818851b 0x177a429c10d0909)) (q (w 0x153424045df8bc2 0xedc41b45e18792 0x215e029833290ab 0x20ec35c88550d75) (w 0x254406483b861e 0x216e2bf859890b3 0x162c1a885090341 0xa342d685a90b12)))) (q (q (q (w 0x20660a585099032 0xedc42ec30f106d 0x2186086848690bf 0x142c2a181b30a75) (w 0xc7c2a148638a76 0x219e13b82ca90cb 0xb2a3e9c7d30ae9 0x1f4413b886503ba)) (q (w 0x36425584a70ae2 0x15d412682490fa6 0x12ae41d84a70ad6 0xb7c16e8295055d) (w 0xb62432c0e10fa7 0x21a60d082af050a 0x129c435c56b0aed 0x13c42cc44ab8956))) (q (q (w 0xf2a437c48f10db 0x175c00748718a92 0x15441e545d78bb2 0xf2a439c40f0bb3) (w 0x21bc3be4875881e 0x21cc1158105021a 0x15fc3e284a9094e 0x176411544a9881e)) (q (w 0x20ec04584a88bb3 0x22c3e2870b0956 0x20ec2558149081e 0x150c1b0850a8953) (w 0x215439143618a7a 0x12a42bb8249061e 0x12a6253856b0956 0x1672255c04d0145)))))) (q (q (q (q (q (w 0x1854341486f84ee 0x21de278853e90e7 0x5243cc35b0b31 0x85c119487b8066) (w 0x2116422818c90fb 0x176243fc2491099 0x152c11448818116 0x220e43782770116)) (q (w 0x632442c7030e02 0x151c240460f8c1e 0x194e3298340910f 0x682141c2830341) (w 0x1d0c444c29b0512 0xf242a4859c9117 0x1ffc2b08238911b 0x22460198234911f))) (q (q (w 0x8aa449c1b50469 0x92443e48958116 0x174c2e8800e912f 0x174e15982d48ba3) (w 0x222444b887b0469 0x21ee0a582170492 0x1f1244cc85f0f0d 0x225244dc40f0116)) (q (w 0x1ce244ec0f501f2 0x217c20788830b92 0x21ea44fc83b0952 0x1e0c43dc0ff05da) (w 0x226442f889f0e46 0x226631882aa90bf 0x115a44fc5bb10bd 0x169420288a18886)))) (q (q (q (w 0x142427484ef0f06 0xc6407f82ed0296 0x20ec06c885f113e 0x229612687389147) (w 0x93407f87431031 0x15ac253857705da 0x217c44f83191146 0x144c15388729033)) (q (w 0x217e2d985b70396 0xc641f687750a11 0x15ac07f857505da 0x14260a58819094e) (w 0x1422439c3ed0ae9 0xfb42bc45098b76 0x129c2b58249113f 0x229e18584909147))) (q (q (w 0x1fc454c2910469 0x228c3ba887a9157 0x21c052487b9032 0x217c1b984589147) (w 0x125c2d9886703c6 0x1cdc06c87730dbe 0x1c24221857f0b92 0x21ec390883b0292)) (q (w 0x142440c87790952 0x1f04254c8190ed6 0x1f062a5859c8a13 0x77443b48198452) (w 0x15ac126889e90ef 0x1da253c4a9094e 0x1d0c284487b8406 0xc2c1ee44a7894e))))) (q (q (q (q (w 0x22be221870a915b 0x167a458c1490e05 0x209a2cfc4f10afe 0x5418288a1080a) (w 0x129c06c85090f06 0xfb441d82ed01fe 0x34c22c44a78952 0x142605580b68953)) (q (w 0xb2a131c2630545 0xa3c14142a383d2 0xa1414a81a08507 0xa3e1248576850b) (w 0x120a413c2f307b9 0x22ce115883b8a9e 0x13b43b083c30ad1 0x8ca1e1c4ef069e))) (q (q (w 0x6cc2d385610362 0x21f401987c6916b 0x19403c47c7842e 0x85c4488896916f) (w 0x22e62a385989123 0x11c425048bb8902 0x18ee344863a917b 0x4d411948bf8cba)) (q (w 0x1fea0c9c1930432 0x12ba460c50f0a22 0x7dc43448c388ea 0x11b2434c7d30402) (w 0x231e21688c58746 0x76638f872d03b1 0xb6416f8201055d 0x232e217846c9193)))) (q (q (q (w 0x2336286830f0969 0xaba467c2a50f65 0x234616c82df03fe 0x90a0edc06503b5) (w 0xab40d048d38296 0x9ae054826a91ab 0x8ea46bc2f30909 0x2da46cc0270052)) (q (w 0x13ec2d348db8152 0x237e2d387aa91bb 0x864402c1cf1009 0x238616f82350476) (w 0x3a471c565046d 0x7dc14145df8bbe 0xb74158828291cb 0x4bc11b48e785be))) (q (q (w 0x23ae0ea824291d3 0x1ea449c893046d 0xbc05e48ed8766 0x23c623884a291df) (w 0xb72479c57d0b55 0xf5a47ac0e9055e 0xa1c0d048f78852 0x11d425648f9852e)) (q (w 0x15ee1f7857a91f7 0xbec1a088470c79 0x239c47288c8908f 0x16942ae849291cb) (w 0x158427485a691cf 0xa4c16c823511c2 0xbc0db813491c3 0x1a61c5806891fb))))))) (q (q (q (q (q (q (w 0x23f21c5c0310f71 0x13bc2c747b981fa 0x1476275851c8b1f 0xc3218dc2ed0635) (w 0x3fc0a6430d85d6 0x142e274850a829b 0x4c209ac0fd0269 0x3f409b413181fa)) (q (w 0x4e607e8138826f 0x207a099c0fd0265 0x15b4147481f89d6 0x201607e8804851f) (w 0x13e22bdc5c70af5 0x138427b44f989c2 0x50607b814089ef 0x8520a1c0f70285))) (q (q (w 0xb8c17d421581f2 0xc56172831485f7 0x45a18bc2e5062d 0xb8c17c411781ea) (w 0x144e271851285f3 0x462239c4e508e5 0x3d408d411981ea 0x222e36a888a8237)) (q (w 0x1f1a448c2491121 0x93c3fb48fd8482 0xa7614e88b48fef 0xde20c9c19d0325) (w 0x138c460419d8892 0x17762ee800e86f3 0x3a2eac5d5001d 0x182c0c6400f8bb6)))) (q (q (q (w 0x182e306818c8bb7 0x8520c6c6110319 0x188410a460d8c3e 0x187e31182148c23) (w 0x85230ec61d0429 0x193c1a042158c4a 0x188e32883408c43 0xd02312c6550681)) (q (w 0x19641a0464f8cae 0x194633984728683 0x18ba239c67108e5 0x1a1c322462f8d0e) (w 0x176e34385da8c8b 0x188230ec6870c39 0x1a1c23946218d0e 0x18a6344862888e7))) (q (q (w 0x175232ac6890ced 0x1a2430545d58d12 0x188e34486228c17 0x17ea2f6c6850bd9) (w 0x1a1430245fb8d0a 0x18f6342863c8c0b 0x1832324c6850c91 0x1a14328460d8d0a)) (q (w 0x17f634085fc8ca3 0x198231fc6810c7d 0x1a0400746578d02 0x636340818c801f) (w 0x179a312c6810c49 0x19bc2f845e78cde 0x190633786408be3 0x198a325c66f0c95))))) (q (q (q (q (w 0x19bc33446598cde 0x177633785dc8cc3 0x18d2327c66f0c9d 0x18dc30046358c6e) (w 0x17d631b85f48c03 0x17a2304c6370c11 0x18dc2f945e98c6e 0x18b631b862c8be7)) (q (w 0x186a2fbc6370bed 0x18dc10a461b8c6e 0x18de3b08014842b 0x521a4c3490029) (w 0xbac00a42ef85de 0x198e36c801485d7 0x52334c75f0029 0xbb400a42e185c2))) (q (q (w 0xbc6178801485db 0x521a2c3450029 0x1c1c00a434d869a 0x19c63ab80148cdf) (w 0x52339c74b0029 0x1da400a46778e6a 0x1a163a780148d03 0x52343c7590029)) (q (w 0x1d4c00a46898d6e 0x1b6638f80148d6f 0xd4200ac6970029 0x4c1a846978dba) (w 0xd4637c86968027 0x198a31bc6f90c6d 0x1bdc334466381e6 0xb8636d82e08cd3)))) (q (q (q (w 0x11ca178c10305e1 0x3ec328447381f6 0x19be366866e8ca3 0x19ca338c6ed0ce1) (w 0x1b5433b46738dc2 0x1a0637f86808cef 0x1a1a342c6e50d09 0x1ab434446878de2)) (q (w 0x1a5e37486b68d13 0x5235bc6d10db1 0x43445940158d1e 0x4343fe82268d1f) (w 0xf7418282ee8db3 0x211236dc42907ae 0x42c36ec211041e 0x4d2378c22d0452))) (q (q (w 0x1be611b88930052 0x1c1e3d380130ec9 0x12c238fc83b044d 0xcc239ac1490ade) (w 0x1fea3a5c3ad09b6 0x121427081a906b6 0x48c11b474f8906 0x1d5e1ce84628ea7)) (q (w 0x57a3acc149095d 0xac416e475f809a 0x234447c81f50ec3 0x1e9e20284568ed3) (w 0x8ca3fec2f307b5 0x64c10c883b8066 0xa740e781a10327 0x73e47082df05b2)))))) (q (q (q (q (q (w 0x2f2459c63905f1 0x230611d88b58f72 0x210a45cc8b90905 0x8a2421c3bb0772) (w 0x6cc40048d19036 0x21120d9c5ad0b52 0x73a400c13d027e 0x6e409a41cf8526)) (q (w 0x158411982350066 0x8d2422c5ad0b52 0x6820c9c2190326 0xb520ffc1ff03ea) (w 0x10fc40a48e1854a 0x176c3138280902b 0x3dc07a815891ff 0x240e12282d49203))) (q (q (w 0xf32482c4790aa5 0x34c2e9490780fe 0x101c21f84569213 0x243620288109217) (w 0x8e2487c24510f9 0x85c03f8911820a 0x17be00785ee9227 0x1204241810f05f1)) (q (w 0x18843328418922b 0x246606f8694922f 0x1fa248dc1af11fd 0x4c33b44338866) (w 0x16c029807a8fd3 0x247e20283ca923b 0x14c009839b00f5 0xacc481439b80b6)))) (q (q (q (w 0x242612289089207 0x3d407d84830dd5 0x248e207845a9243 0x1384273859b0f51) (w 0x249e313827c924b 0x1662494c07f07ad 0x12c17c492b89ce 0x1672496c15f090e)) (q (w 0x24743b2492f8b06 0x70c0e285b49263 0xb9c17183c89267 0x24de02e82ae926b) (w 0x24e627384e30b69 0x29249dc2451019 0x85c488493d80fe 0x24fe10b82389223))) (q (q (w 0x18624a0c0490145 0xd5c0f684f90caa 0x19d427c49438352 0x6a41ab89458c42) (w 0x13844a2494789c2 0x176c30b49458352 0x188432d461783da 0xba448a465b872a)) (q (w 0xe5432e863b0c46 0x252e0d484f89293 0x8c17c85df0c85 0x91411a494d85c6) (w 0x254603f894f842e 0x252c4a484e51229 0xe5432e863b0caa 0x76e15c81da9293))))) (q (q (q (q (w 0x183a4a9c4e50905 0x16d24aac25f0c1a 0x186c1a049578a26 0x138427981ed0c37) (w 0x11142cc8933034e 0x25662bf882b087e 0x185c4adc25b0aa5 0xb9c36b875b05d2)) (q (w 0x20ac4ac8933034e 0x138449549598afe 0x116c1b8865b1257 0x15fc2cc84f3087e) (w 0x183c306855292bb 0xb9c36b800d05d2 0x24ac4ac895d04e2 0x20ac0d3857f1266))) (q (q (w 0x168a006c21d0956 0xbd42f04959834e 0x9c4497495d89e6 0x13cc1a988ba92bf) (w 0x22fe45f83949177 0x22f2049c5ef0125 0x2922f7c1c50382 0x120a4b0c04b0112)) (q (w 0xbd4421496388e2 0x210e49a83cb079e 0xdd44b2c37b093d 0x25a6019813492cf) (w 0x12024b5c35305f1 0xa4c43e496d88e2 0x18640f6496f848a 0xd641ae848683db)))) (q (q (q (w 0x199c041841892e3 0x25ce32986250bae 0x25d63b385c30e65 0x12024bbc29f127d) (w 0xaba48ac915078e 0xd744a249798a06 0xa9c33e895692f7 0x151c27287fb0c46)) (q (w 0x255e4b8848312c6 0x13844a586150cf5 0x139c27185b292fb 0x3640aa80a292ff) (w 0x25ec15388149303 0x151c42f497b92fa 0x25fc4bd848312c6 0x151c4be848292f7))) (q (q (w 0xdcc2dc85b3054e 0x24524bdc35512f6 0x161c2da851308e2 0x1fec33e863d054e) (w 0x16da48ac6230ca6 0x25ea4c1c2a70b0e 0x8ea4bdc4591302 0x261612289818522)) (q (w 0x14fa4c3c35d0901 0xdcc2d949898762 0x254a4c5c44508b2 0x69c2cd495389c2) (w 0xa9c163498d89ea 0x164c23d8552931f 0x221e443859a88f7 0x26324c8c03705d5)))))))) (q (q (q (q (q (q (q (w 0x56a4c6c4f51096 0x4c33849938042 0x25660d48958932b 0x23fa4cbc3530791) (w 0xb2416582591202 0x50c30486429333 0x25c44a08963125a 0x266408481af02b2)) (q (w 0x12c0af492d8596 0xaa41644999821e 0x188a496c92d1337 0x25040a186031316) (w 0x5644b184830a8e 0x240447f8109035e 0x101c206840f04b2 0x12041e3809e933b))) (q (q (w 0x8744ce84e109ca 0x4144c0499d8552 0x1fc04f498180fe 0x294489815e933f) (w 0xb5449b807a9227 0x268604c83da926f 0x264245ac8b5127d 0x1d0c3f4499181fa)) (q (w 0x20c2eb865e8fd3 0x1240268843072a 0x9b44154843926a 0x257449588431226) (w 0x17824d1c37112c2 0xa022f0c35306ae 0x1d0432e82cb0c52 0x210c1ca818b0306)))) (q (q (q (w 0xa7c3a34629809a 0x18a4489826d0596 0x268c2f08961043a 0x240422d845706e2) (w 0x24ac42180a28c53 0x261232ec37112c2 0x22fa421c10500fe 0x246a45fc96b06a6)) (q (w 0x5644a98487038e 0x23fa48dc2591202 0x195c1ca83370552 0x246c08482810c56) (w 0x22fc12c83711202 0xb241368913009a 0xdc44cc821d0596 0x1202140c45b08ae))) (q (q (w 0x16d2315c4e109ca 0xe8403b46578b0e 0x19e427b48bf80ce 0x1a0c28948ff8c9e) (w 0x246e32486529227 0x25ae16d89790a89 0x184a4bcc271131d 0x1fea4c2c1df03c6)) (q (w 0x263e16482790552 0x193c4bc89850596 0x15fc20884091316 0x78c0ef897a9347) (w 0x55448a80a492f7 0x78c0ef894512ae 0x255e04c8976922b 0x24524d2c971020a))))) (q (q (q (q (w 0x268c4bd83f5088a 0x1e1c4d2892d122b 0x1d34371821d1346 0x24b61e287390f02) (w 0x257c45d800d131d 0x1e043a686e31056 0x115c21f845b06e2 0x52c257400d8efa)) (q (w 0x24fc145897b8a2e 0x1dfc03f856f0982 0x5542378471014a 0xd4c2438481020a) (w 0xa040f489471292 0xdc421f800d0f0e 0xf14496845708b6 0x1ce43a686e50f06))) (q (q (w 0x2674164400d8efa 0x1b8c20689150596 0x196a140c7810e9a 0x116c2f081e906e2) (w 0x242c140862908ae 0x1e043a6800d0ed6 0x1e1a006c77d0e72 0x19743b54281886e)) (q (w 0x1e0c00986848bc3 0x197604c894e8c53 0x103c3b589158522 0x1784136865c925b) (w 0x115c22d882b1176 0x1df400686e3125a 0x91415882d68bc3 0x91415982d68cbb)))) (q (q (q (w 0x22ec14e89689177 0xa4c122893b12de 0x342f087870b86 0xa44484400d829e) (w 0x1ce406b869b0412 0x24c2006c00d01b2 0x260c3fd429d81be 0x82407282da8bc3)) (q (w 0xec4072896a9177 0x16ca484c5c30412 0x7540d0492d8a1a 0x15742c584b1095a) (w 0x24c62d685a90a06 0x251e1cc83a50e0d 0x1c1a4a4c05b00ed 0x9940c949699012))) (q (q (w 0xe8406f807292d7 0x162c2d3498f80ce 0x268e28b84b2933b 0x2696222843f0ca5) (w 0x12ce28a83190965 0x115a4d3c1510909 0xe4c22d49a9881e 0x8040fb81a08727)) (q (w 0x40407e82329357 0x1da4d7c291135b 0xac19449b183f2 0xc34194402b8662) (w 0x20ee41d82349367 0x1da4dac05f0179 0x234a03bc1f900ca 0x222411a48d38572)))))) (q (q (q (q (q (w 0x9b42ce49b78132 0x103c2bf8217046a 0x26ee06c80a29373 0x7aa4dec55907ad) (w 0x26411c461b8c36 0x259e4b38458937f 0x19e24e0c0410629 0x270e27b82fb0c82)) (q (w 0x127a4e2c04302ed 0x259e4b3837306de 0x90a0f3c1e70595 0x6b408b49c7828a) (w 0x272e22885ce9393 0x166a4e6c50d0941 0x9a42c749cf84ee 0x176c33a84f684d3))) (q (q (w 0x274e181813493a3 0x2756227839708d5 0x16924ebc3850635 0x10a41ee49d98b82) (w 0x277627d85a493b7 0xa1c47c89ab0ec1 0x13f42a249df9192 0x278e009866e93c3)) (q (w 0x277a4f2c8af0e19 0xc144e949df8b86 0x238e471849093a7 0x279e2e8863905f5) (w 0x15da4f4c3c107b5 0x12ba4f5c56b097e 0x123a4f6c4ad094e 0x132c2bb49ef88ea)))) (q (q (q (w 0x12e423a848c93e3 0x1940e6807093e7 0x75e0eb88ea93eb 0x27c2475c9d307b9) (w 0x22c1e549d38b76 0x6760ce837e93ef 0xdfe27d87cf13a5 0x1f3e1f4830307a9)) (q (w 0x23ae11b83e911d5 0x16b24e9c1cd0299 0xeb42a249f98852 0x3c6078876893f7) (w 0x19ba3b4c09511d1 0x32405a49fd812a 0x256416549ff8186 0xeb4235495984f2))) (q (q (w 0xfd41fd83ca9403 0x280e04583cc87f7 0x2352502c2e305ce 0x201232ec2d70cba) (w 0x99e16f82d904ce 0x154a402c4750ad1 0xd41eb48d58afe 0x103c49a403587aa)) (q (w 0x282614c85a8940f 0xf72505c0951151 0x1202506c097060a 0x11a2507c2e905c6) (w 0x284e2e08a118766 0x20da50ac3190959 0xf9250bc2e705ca 0x214a50cc2e705ca))))) (q (q (q (q (w 0xf6250dc2e905c6 0x6e40984a1d8606 0x288614c85ac943f 0x26ca133c2670475) (w 0x7fc16d402b8056 0x288e0f482c89367 0x28962b584bf0ae9 0x123a513c0ef08d1)) (q (w 0xc0c246422f845e 0x28ae10385429453 0x1512516c3ad08d1 0xc0c1ee4a2f840a) (w 0x267627d899c9463 0x1192519c44f08c9 0x107c2014a3581c6 0x28de13b82268807))) (q (q (w 0xeae1d5805f00f5 0x116a51cc29f0ff1 0x1162416c0a5105a 0x41424a4a3b8876) (w 0x28fe20783c8947b 0x1232520c3a50665 0x158c50fc491143e 0x29161d683329487)) (q (w 0x1fe20bcc14902f1 0x16ec2bb4a478b82 0xa940ee82c49493 0x293625f8a489497) (w 0x50a527c4050b55 0x6dc0984a518c0a 0x294e50c874c836f 0x213252ac2470469)))) (q (q (q (w 0x22aa426c247024a 0xb1a455c245042e 0x14c1954a5784ee 0x1dd400986728657) (w 0x296e188885494b3 0x14f23f9c1ef0fe5 0x16b4146851703e6 0x297e2b7824294bb)) (q (w 0xc6a530c3b707c9 0xd02531c329070e 0x4c2532c35d07ea 0x12340da8a67806e) (w 0x1574535c48f14d3 0x16ec27d87f90b4a 0x128c0e4814094db 0x11d439a4a6f893e))) (q (q (w 0x29ce04c823694e3 0x29d614c85c30b59 0x29de042808d0bbd 0x1a22446c40f1119) (w 0x8a253cc6c50026 0x9ec2ce46dd8dba 0x29c625e8a7094f7 0xd7423d81ad13a1)) (q (w 0xc5a4e8c59d0b36 0x3e451b4a7d86de 0x110c3da4a3781ea 0x227a540c6df14ff) (w 0x15b43718a8109ae 0x2543314a818492 0x2a16124857a9507 0x2a065428a810dcd))))))) (q (q (q (q (q (q (w 0x271a542c2910da5 0x10144154a878562 0x1b8a545c3db1513 0x3ec07c8553076e) (w 0xef418a4a8d8afe 0x1284251850f0c42 0x18e426086450dde 0x248424284f305f2)) (q (w 0x3dc26685530dd6 0x3d4004800501f2 0x15fc37986d701f6 0x1d4a546ca8d0013) (w 0x170c32e4a8f8136 0xa4c4b7811d02e2 0x2a3437e86f501e6 0x91c4074171848e))) (q (q (w 0x19644b383948cbb 0x13e426086790dde 0x5fc07d80d908b2 0x3d407b815b009a) (w 0x277c4a184a8901f 0x1bf40c286f501e6 0x101447944a98da6 0x1b4c12284a891e7)) (q (w 0x110c026835b101e 0x24040ad84850906 0x1aac26686eb001a 0x3d407b84db0d96) (w 0x1aaa254ca8d01f6 0x3d407b815b009a 0x3cc2e280f10d1a 0x5c4365880f8dea)))) (q (q (q (w 0x1b9c54686fd048a 0x27342a041718952 0x120c26084f10dde 0x3d407b84cd0dd6) (w 0x7a434683b301f6 0x1bf42e0890103ba 0x1b4c25486e7151a 0x136c365417182e2)) (q (w 0x35c22c417182e2 0x1bf41db88d48953 0x235c1ed49438dbe 0x8dc091866291af) (w 0x27365418247042e 0x1a32454c2171151 0x7740f4850d03b6 0x22a436989010942))) (q (q (w 0x273436580fb01ee 0x1ee2454c56f0dde 0x1d429f832d0916 0x10c187868d0762) (w 0x24040ad84a303d2 0x1b2c07d80f501ee 0x7344e68171150a 0x8dc11a81d503a6)) (q (w 0x15bc03ac6ef042e 0x52c46141d39152 0x122e0eb81da83ab 0x1a34245814b00e9) (w 0x24040ad81dd009a 0x1b2c10b80f501ee 0x1d60e986ab139a 0x1d20e9c56f11a5))))) (q (q (q (q (w 0x13c424140759506 0x75429f86eb0917 0x7a434685170762 0x3ec07a890103ba) (w 0x250a0eac6ef0ade 0x258c37584fb0606 0xec429f832d09e2 0x10c187850d0d1a)) (q (w 0x128c25081dd03d2 0x3e407b890102b6 0x5c4454c0fb01ea 0x1b4c37189cd0d96) (w 0x1b4c0ea8075048a 0x1b2c0b88075048a 0x10144364075939a 0x1b9c18187cf091a))) (q (q (w 0xed41db84430dbe 0x14342bf85530b66 0x75623a80fb01f2 0x3dc250850d1311) (w 0x1f941f1486d81f6 0xc0c24286ea8fcb 0x1b7c1f4833305e6 0x230e07d80f5076e)) (q (w 0xa2c2d988f308ad 0x1b9c2e7844301b2 0x151403a86f501e6 0x1a341d8853f0a1a) (w 0x3d407b815b009a 0x1aac369890103ba 0x2a040b889cd0d96 0x234e46a86fc8517)))) (q (q (q (w 0x151414588c30b82 0x5c407d80f90762 0x1a34021890103ba 0x3dc0ad86ab009a) (w 0xa2e4e686cb01ea 0xebc461880f11a5 0xb52407c0fb01f2 0x7742db82a501d6)) (q (w 0x1aac026868d1202 0x1b2c07a80f702b6 0x1bd41418245139a 0x16aa03ac0f300ea) (w 0x15241f148d38f4e 0x203c373844300ea 0x5c41458075848a 0x1aac026868d0086))) (q (q (w 0x1b2c07a80f702b6 0x5c403a428b939a 0x1aac026868d0086 0x1b2c07a80f702b6) (w 0x230c2e74075939a 0x1bf40ea854311aa 0x1bbc1d8892109f6 0x13c403a86d31152)) (q (w 0x5c407d80f90516 0x1a34021890103ba 0x2a040ad86ab009a 0x273436580f501ee) (w 0x13405240758dc6 0x756009866282e3 0x154a145c5631069 0x198e07d80f9076e)))))) (q (q (q (q (q (w 0x203e2bf84430b65 0x1f12454c4f70b35 0x51c4d148c3881e 0x198e2bf8662828f) (w 0x121424184f305f1 0x1607d80f5000a 0x23ce03a8a370d9d 0x1a3407583b1126d)) (q (w 0x56c0ee8043009a 0x1bd407980f71202 0xf7c25140eb81ea 0xd5c23a84550dde) (w 0x166427884f7091a 0xf6c1f484050dce 0x143758303143a 0x5fc07b863b0caa))) (q (q (w 0x3ec2a983b50dbe 0x3d407c822b00fe 0x115a31dc0750d9e 0xf7c346893781ae) (w 0x11d437784a310da 0x1b9c2cc84f1091a 0x28741ed83e9080a 0xed407d80f70606)) (q (w 0x10d421181d487bf 0xdbc1f341d58dea 0xfa4373844108aa 0x18841b681d507ba) (w 0x142cb82f30c72 0x1bac490848509e6 0x3ac365820507be 0x154c1de86f30dae)))) (q (q (q (w 0x1fc47986d301f6 0x3e4115822704da 0x2403a86cf01ea 0xf6a002c6ab0dbe) (w 0x18ec0f640eb8606 0x134480818502fe 0x1b2c07a80f702b6 0x23cc36980050496)) (q (w 0x5f2002c0090d56 0x15fc0024009823e 0x3de2b6889e800b 0x15e2002c6630009) (w 0x15d208fc56d049e 0x227436741d587de 0x9b440841ed80ea 0xc3427d85aa87bf))) (q (q (w 0x101405e803106ce 0xc61e282f30792 0x1b3c07a80f90455 0x7b4355436780ea) (w 0x18ee221845483db 0x15b412784dd0aed 0x9b421b85a88cc7 0x1b2e2af83da8d1b)) (q (w 0x22da375c07f104d 0x16142a946ef83e2 0x204607d80f9077a 0x115a413c3550831) (w 0x23da436c44301b2 0x7b436f83b507d2 0x1a3244ec0050dfa 0x22742a9857d0b82))))) (q (q (q (q (w 0x1bf40f686df01f6 0x3d4113807f000a 0x1d4367836701f2 0x1aac43680fb8dce) (w 0xf6c4d9838a8d1b 0x2a42af81bd0566 0x2f405b85a90b5a 0x3cc1b3807f0532)) (q (w 0x1b7c21485c50dea 0x3a400286fd03da 0xeb41f4846c81e7 0x18bc15587b686cf) (w 0x9fe13f862707c6 0x3cc3738443044e 0x3d407c868d0da6 0x140c4818502fe))) (q (q (w 0x9fa079c0750d9e 0x140c4818502fe 0x152441b417f8886 0x18840c2c98b06de) (w 0x116441383550cca 0x2044113817f01b2 0x1b5c07a80f90886 0x1b3c0f680050de6)) (q (w 0x3ec07986ab00ea 0x1d610d826a800b 0x15941f388cd0fc9 0x3ce221856f0486) (w 0x167207ac0d90595 0x135c2ba40f9881e 0x5fe13b882e81f7 0x1942002c0050dc5)))) (q (q (q (w 0xba4239418985d2 0x9fe50286b483db 0xdfa1b7c56b13d9 0x1384532437f8b76) (w 0x51e261814688e7 0x2572313c3e90db5 0x914472462f8826 0x3c62e280f08ca3)) (q (w 0x2632346c0d51445 0x224c47546ab834a 0x1b4e2618a5c8d9f 0x25ba36bc4cb14d9) (w 0x10341a046db823a 0x11c44294407880e 0x1b8e2188a388dbf 0x223c2af899107b5))) (q (q (w 0x10dc04c829f0ffe 0x4fc024815a8dcf 0x1bd600289e68de7 0x1bf62b6824f0aed) (w 0x1ffe2c484250ffd 0x20462dd84d7051d 0x11b2429c6590cf1 0xefc1f2489d875e)) (q (w 0x23963cb8994919b 0x23ae1d683e908c5 0x11b2479c03b0281 0xeb41f4842b01de) (w 0xc741eb49018b9a 0x104c43c83c8863b 0x17442f5808e9243 0x69408d4943800a))))))))) (q (q (q (q (q (q (q (q (w 0x1a94009801492bb 0x263620784549313 0x1a3a4cac4310b55 0x85c52a49a38116) (w 0x79e06a81e69367 0x16ca195c3050655 0xc5a4e6c585088e 0x11243fd49e78c9a)) (q (w 0x1eea4f6c005088e 0xe7c00947bb841e 0x158c1ed4a058752 0x11641aa8456946f) (w 0x28e62dd857486ab 0xde242fc00510bd 0x143784379800a 0x200600288008de3))) (q (q (w 0x17423a7c0050e9d 0x1400745d1800a 0x175600285d4801f 0x175a2efc0050bbd) (w 0x142ee45d7800a 0x184e00286128bbb 0x183a30ac0050c29 0x142ed460f800a)) (q (w 0x182e002860a8bb7 0x17820c6c0050319 0x143fd45e1800a 0x255600289548ff7) (w 0x185a4c2c0051309 0x144b94617800a 0x24e002809292e7 0x25f24a6c0051299)))) (q (q (q (w 0x1436e497d800a 0x274600289d08dbb 0x20aa002c00514ed 0x134c08f4a5584ee) (w 0x29962dd877894bb 0x199a536c5bb0cc5 0x12ba413c8270c4a 0x29de23a8149097a)) (q (w 0x2a063be810d0e15 0x13e2541c51d0a7d 0x11c436f848306b6 0x6c429f44f9821a) (w 0x17442f14a858372 0x502548c051151b 0x1a5a0a0c60f0c0a 0x14ea549c78f0026))) (q (q (w 0xd0254ac501074a 0x109453c4a978bbe 0x2fc05e4a998872 0x43411540bb8176) (w 0x5ec0148174817f 0x2a762b085a49537 0x6ee0de81bb0179 0x2a7e31086650829)) (q (w 0x21f2096c12d0929 0x10f43294aa1848e 0x7142894aa38882 0x2a3e1238a8e954b) (w 0x14ea553c09b07b5 0x2aa627484eb075a 0x1eaa53bc56f14ed 0x13a4202840f0b5a))))) (q (q (q (q (w 0x13a425d8a289557 0x110c3d94aad89da 0x2ac610486a4955f 0xc5a559c83b0c6d) (w 0x239255ac6530c92 0x1345584ab7821a 0x13b42748a289563 0x2aac06b845a9453)) (q (w 0x2a4c3ba829114f2 0x299c1c78aa91452 0x654246848f0a76 0x262427684e909d6) (w 0xd1c1a7834b0412 0x25441e74a29899a 0x299c1818775081e 0x1eac246848f05e6))) (q (q (w 0x170c29a82d11526 0x13a40ca8a290b9a 0xd1c1a7834b09da 0x28a6266848c92a3) (w 0x1e5a55cc08b0141 0x2ac438a495192a2 0x2aee122872c9563 0x8ca55ec14d0485)) (q (w 0x85c55e4abf8522 0x2b0e3e381349583 0x2afa562c2910f8d 0x85c5608ac5026a) (w 0x125c159819b032a 0x1b1255fc95108ee 0x4340ee815f1562 0x1cb44a8c71512a2)))) (q (q (q (w 0x254455d4ab1957e 0xf9a4a8c2051562 0x15bc2568ab1861e 0x13ac27687830886) (w 0x2aa454989510f3e 0x2aa61a3834b069e 0x279a55dc56f0959 0x2ac425a49e78bbe)) (q (w 0x13043cf4abf8ade 0x2aa65548ac592a2 0x12ba563c7af0f55 0x13ac2768ac50ade) (w 0x1e7a564c9510f3e 0x1dd2565c9510ade 0x1e0c5568acd94c2 0x13b427584ad061e))) (q (q (w 0x43443e872c955b 0x2ab44728159020a 0x1c54564813b1596 0x2aa416982d103ba) (w 0xd3c4a8879f158a 0x1d62168c3470696 0xd1e2b784eb09da 0x25443cf8ac505a2)) (q (w 0x123c533848c85a3 0x13b42748195069f 0x21f61df85528eb3 0x14ea472c40508b5) (w 0x25463c785c70766 0x13b427484eb06de 0x2aa61da856894cf 0x119421d878307c2)))))) (q (q (q (q (q (w 0xb2c2ce80d3080a 0x1d0c0ee84ed09de 0x2aa2556c57f05a2 0x12ba554c4ed09de) (w 0x2b1627584ed047e 0x85c556826d1565 0x24a43ba4aad861e 0x15441da83b70452)) (q (w 0x1014232843b07c2 0x2ab439682770b3a 0x15fc562878301ce 0x14ec3a185c10f56) (w 0x82c27584e90766 0xc3c0cd819505a2 0x13b455d49298ade 0xfa45664aad89d6))) (q (q (w 0x2ab44948783061e 0x13a427788d29253 0x9b416548d381b2 0x1d0c06c81dd11a6) (w 0x173c22186c505a2 0x13ac3c183b10a76 0x299c494878f09d2 0xb440cd81950416)) (q (w 0x1fbc24748d38982 0x13a40cf819b0f2e 0x13041a3419f89da 0xedc501434791a6) (w 0x234e10386a48fdf 0x77416480d50d89 0x24a646982d10e86 0x1b14469c0d511a5)))) (q (q (q (w 0x77416582d10e86 0x21b2501c2d10e86 0x26542d5878f080a 0x13a427782770f56) (w 0x267c11a499584da 0xafc4ca872d048e 0x24a43628a0304da 0x156c16887430f06)) (q (w 0x9b413b8ac69253 0x213a533c4e909de 0x81c29d86a5071e 0xb443a184e909d6) (w 0x265446982ca909f 0xb443a181dd0d8a 0x10c42e085ac91a7 0x265613682770f56))) (q (q (w 0x1d0a469c8d30f05 0x90a525c2d11496 0x24a45258247042e 0x2aca494c8d30e5a) (w 0x45a525c247042e 0x9b452541178042 0x234e469872d1252 0x24a60d581af0905)) (q (w 0xf0e2b682170785 0x292e05c802d016d 0x1e3c3d580d910cd 0x1d0c0ee85c70b76) (w 0x220a556c72d05a2 0x2ab42ba4ab3881e 0x15e42b682490d8a 0x220c3964aad8ada))))) (q (q (q (q (w 0x16ec3d583c3081e 0xfb41d887750a76 0x1d0c27484eb0d8a 0x66c16881950416) (w 0x13ac4a888d3155a 0x654469820b09d2 0x25521e1c19b05a2 0x20c2cb82c50552)) (q (w 0x1fac0d685530792 0x11c42408485076e 0x1e5c3ba86df0d8a 0xcb41798307060a) (w 0x137c1a580530636 0x1d0c1a3879f0afe 0x18dc3c181dd05a2 0xecc29d85c10f56))) (q (q (w 0x82c27484eb0f1e 0x234c38a819b032a 0xc1431b495185a2 0xc414f872c955b) (w 0x1fc20380df000a 0x296c3f583c90626 0x2ab43ba83b710aa 0x1d7426f84ef05e6)) (q (w 0x82c1d8853b0b9e 0x13ac274819b032a 0x234c1a3879f08a2 0xc616889510786) (w 0xec419680530c6d 0x234c0cd81950416 0xc6c3c1803105a2 0x13a018c3470696)))) (q (q (q (w 0x36416443c3951a 0x234e2fd860e90ab 0x8ca4a8c4d70061 0x9dc46f4a5b8ab6) (w 0x237e27484ef04da 0x20ac20289ff1459 0x25402d87ab0a6a 0x3543c786a5053e)) (q (w 0x9b416580d301b2 0x77436286370f8e 0x1f1e16887430062 0x23641d7805b00e5) (w 0x354136878f0d4a 0x18dc16482c501b2 0xa9406080cd0d8a 0x1d0c0ee87c70486))) (q (q (w 0x20c54b40c185a2 0x1dd41e483cb05ea 0x11ac23483e9080a 0x13343c7879701ce) (w 0x10ec2218447002e 0xf8c31b83130622 0x3363ae84df07ca 0x82c1a3879f1552)) (q (w 0x6540b985370a6a 0x1e0c06086c50336 0xd9a3e3c2d10062 0x9043e349ff8856) (w 0xc2c3cb40c18182 0x43403f842b07b6 0xedc11382290eea 0x1c5406686370aa2))))))) (q (q (q (q (q (q (w 0x3543c786a5040e 0x156446f82cb01b2 0xd1c3cf872d03ba 0xb443a187830a6e) (w 0x33601885350d8a 0xb120b9c17304ad 0x5cc12182a511be 0x30439681dd019a)) (q (w 0x14d4168874312a2 0x13343cb40c18062 0x1cb446f8227021a 0xc438a8535042e) (w 0x30410682d10e86 0x532018c03109b6 0x58424740c182d6 0xc427684e902da))) (q (q (w 0x66c0a68030819b 0x2a84396416b868e 0x364165826d14ce 0x1d0c0b081dd0d8a) (w 0x5ce018816b05a2 0x5cc3c783e90e95 0x3343cb88f1061e 0xc4060813b02d6)) (q (w 0x5ce1a3879f0336 0x77427489950595 0x8ea29ac2d10e86 0x14d4136872d133e) (w 0x5840b481dd0596 0x81c35286c501aa 0x5ac16887430062 0x103c52a416b8f1e)))) (q (q (q (w 0x1c54420848e8a6b 0x77427684e9033e 0x67e23b80310276 0x13340cf80cd0eb1) (w 0x14e4555884e819b 0x67e0b581730eea 0x175c1c78aa308a9 0xbdc17a8085065a)) (q (w 0x10141e483cb05e6 0x1e0c2d583b70626 0x280c13682770f56 0x1d7427484df09de) (w 0x5cc3ba819b0182 0x1d0c0b588f1061e 0x1e7c066879705a2 0x5b4018813b068e))) (q (q (w 0x4ec0ee88490e2a 0x13b606687970062 0x1d0c0b580d90d89 0x67c196416b85a2) (w 0xc3c0cd80c105e6 0x1e7c066879711e2 0xc40b6813b068e 0x3043f587828183)) (q (w 0x8ec03f81730eea 0x5a40b084ed0e5a 0x5ac16540c18062 0x1d0c0ee80c104da) (w 0xd1c0cd814d05a2 0x22c40140318062 0x237c1f687750183 0x1cb412687430aea))))) (q (q (q (q (w 0x93c38a86c5051e 0x1d643cb40cd8ada 0x336147824f019a 0x336066856d0aed) (w 0x177430341618b92 0x1b1406c837c82d3 0x13ac018853f071e 0x5860b0874309d2)) (q (w 0x1e0a0b5c40906f1 0x171c3c7416182c2 0x8b2066c0cd02c2 0x135c0664161820a) (w 0x13406b80a2819b 0xec438a86a502db 0x13ac2a0853d09b6 0x5ce3c7803109d2))) (q (q (w 0x5ca0cfc0330261 0x13a42758541075a 0xd1e36282d18062 0x2694329840908a9) (w 0x1e0a1bec75d09be 0x35c276c4590886 0x14fc1c783b10d4a 0x13be27484eb0062)) (q (w 0x1e3a29bc2451581 0x13be3a185cd09de 0x1d2e24289c90901 0x16ca3acc20f044d) (w 0xbe23e3c4450a1e 0x1fae44a822b010e 0x266406b89330c2d 0x8442eb804b1146)))) (q (q (q (w 0x137c31e87eb041e 0x24da3f5c10d0eba 0x269432983950812 0x13d43f5865f06fa) (w 0x1b7c4b186f309e6 0x1f1c3ae84df021a 0x2b0c52d437d8afe 0x1ecc15282451582)) (q (w 0x1cb4148800d0886 0x1e5c38a879f06fa 0x13bc26684db0982 0x17342e1878f0f56) (w 0x66c0ca8743068e 0xaec4e541958d8a 0x176c33a419b8b22 0x4240f1815e868f))) (q (q (w 0x14fc1d685ce86fb 0xc427484eb09b6 0x13be06685910576 0x8b2066c0cd0335) (w 0x9dc060419b8116 0xfa419586368183 0x187c041809e8657 0x1efc22384490c9e)) (q (w 0x18bc1db80c10aa6 0x1e0c18d832b0eea 0x25e4051804d0d4a 0x1c543ae84df0696) (w 0x1b143cf84710afe 0xcae04180a08183 0xd2e08782f70909 0x4fe09f831311e1)))))) (q (q (q (q (q (w 0x18da32fc4490681 0x3543528637923a 0x1e3c01880c101a6 0x133426087970d8a) (w 0x3343c783ad0a7e 0xc427484eb09de 0x30636282d1032a 0x13435280df0c6d)) (q (w 0x1c5406c80310146 0x1eac2e0878f032a 0x25ca066c6c50182 0x29401f801f06be) (w 0x134035806d02ba 0x1a941fa844503d2 0xe3c1d8845b08b2 0x1c543ae84df019a))) (q (q (w 0x17043c7819501b2 0x7e36280c10f56 0x13ac00f83ad0a81 0x7c0b9803109d2) (w 0xe3c276401f8d8a 0x13a427584db0a7e 0x17043c780d90062 0x136c29e403f8f56)) (q (w 0x654060801f007e 0x1b1401884e909d6 0xc61538656803f 0xfe1a085f701b9) (w 0x2262035c2911205 0xebc232406d8c16 0xfd42cc40c187d2 0x9cc2cd40cd8b02)))) (q (q (q (w 0x36452b40dd8b06 0x65612582dc82e7 0xb463128667082d 0xfa4232435f8892) (w 0x13a61ac82d089bf 0x13ae15482a70c25 0x24820cac2b30329 0x10c451044ed876e)) (q (w 0x25c45644ef8b8a 0x18962a384a08bef 0x12821c9c4110725 0x174a31bc1c70396) (w 0x36c51145d381c2 0x1b1602480a08d4b 0xf438ac04102b9 0x191c1f2872d862e))) (q (q (w 0x2ad41f247438c46 0x46c0d582ca8ebb 0x1dd60ae8159013a 0x1e0e2ef831307c9) (w 0xb123c7c31314c1 0x1e5e30f825f04b6 0xbd41e484730901 0xf941ba83fd0ca6)) (q (w 0x154c27383b70f6a 0x1e0c2ee85d70f2e 0x1e3c0418089076e 0x20723cfca1908e2) (w 0x261c1e447ab8b82 0x18442a947eb85ea 0x2076273818b0c23 0x1014278829f0b59))))) (q (q (q (q (w 0x210649a8a0f0ece 0x184c1a084471305 0x54445e84e30a1e 0x177433d894b12c6) (w 0x4fc0ef81e30f06 0x1d9c2e088408cf7 0x20c044867b0ea2 0x21061db84710fd6)) (q (w 0x1ed40a8837b1179 0xf1c20584850ca6 0x77c0f1861312be 0x2242eb85dd08e2) (w 0xedc007881d0106 0x54623880830112 0xb9417189a711e1 0x4fc3f5884102a2))) (q (q (w 0x210610e83b708e2 0x22f21fcc3f90aa5 0x213e271895302a6 0x22663da831112c9) (w 0x1e5c2a984e70682 0x22b61db87830bba 0x54c3fd84f512c5 0x4241bc48df827a)) (q (w 0x237a45ec8bd02b2 0x84c45e815312a6 0xdd4238857f0aa6 0x22b419587b507ca) (w 0x4fc23883b70816 0x24861bb87e291bf 0x278a49ac44907c2 0x1ffc5168809089e)))) (q (q (q (w 0x7c07185c1053e 0x252e06a8050926f 0xcac1a0809f0bd2 0x1e3c3da88ad0892) (w 0x87449b87190816 0xf2c1ac82e3080a 0x1c4c1db83cd05ee 0x25144b148ad88e2)) (q (w 0xf940aa83fb06ea 0xb8c33d832b0f6a 0xf3417b83cb06b2 0x22643294945876e) (w 0xedc00785d7103a 0x164c10985529133 0x5541ba89630e9e 0x226419587b507ca))) (q (q (w 0x11c409f89450816 0xbdc1e5835905c6 0x25160ef83b7079a 0xcb403c83890635) (w 0xcb41d683f092a3 0xc3c5304965865e 0xf142b8896512e7 0x13041db83cd05e6)) (q (w 0x261c02180a0930f 0x265618783e4930f 0x269e050804312ca 0xf82490c3751241) (w 0x36404f49c98892 0x254c0a988bc9397 0x191431083170316 0x261c3ce415386ea)))))))) (q (q (q (q (q (q (q (w 0x199420b88df0e86 0xf2c1ac82e302a6 0x272c1db83cd05ee 0x54e024837507f6) (w 0x55418b89531235 0xd641718153128a 0xfec1db83cd0796 0xf94050804906ea)) (q (w 0xedc10e87b502a7 0x55438688ad02ab 0xbcc1e289a68317 0x1c4426083b7079a) (w 0x5540c587438ae2 0xc4406a861a8317 0x102c35583e5013e 0x1d0c2f789370e32))) (q (q (w 0xf2c1ac82e3080a 0x1c3438983b7079a 0x5564e5818b02aa 0x554420821d0f3e) (w 0xf9402487148317 0xdd4396461b8bbe 0x19341db87b507ca 0x20c04483b70c36)) (q (w 0x183a38aca530d57 0xf8418b833b1306 0x2a9432b433b876e 0x210627584490e87) (w 0x139440e48ad8c1e 0x1a0c19d88ad103b 0x175c2ee800f0c9a 0x22410e83b70bbe)))) (q (q (q (w 0xcee0ef81e30106 0x1d0e33f87430c1d 0x2a943f585470b69 0x188a456c6830682) (w 0x98433e854f0fd6 0x29c32b85870a26 0x24e445685f50c2a 0xdd416082c3088e)) (q (w 0x1243da83e50146 0x78c04183b70676 0x29e529871503be 0x2442130c8411309) (w 0x62c053433b853e 0x54433d40a782aa 0x11c409f879f0fd6 0x20c04483b7142e))) (q (q (w 0x110402489e682a3 0xedc3da83e50146 0xcec3b3418b81b2 0xb8c1748a07090a) (w 0x87405381510316 0x554041808900fe 0xc442238340814f 0x1e0c3f587b507ca)) (q (w 0x1c4c38283b708e2 0xa7c21888b482a3 0x13d42cd418b81c6 0x1fb415f84eb0677) (w 0x154c23784ad0a1a 0x111c2bf864f0f2e 0x15bc38987050982 0x19ee48e866e8beb))))) (q (q (q (q (w 0x1a441d785f503ba 0xf405180d301aa 0x62c38c862f13ce 0x1ed41f2830f06ea) (w 0xedc38681510e22 0x22403f8477043a 0x29c0aa87050106 0xd0417a83c882a3)) (q (w 0x110421e85df080e 0x28c3da83e5007a 0x1c14389815101b2 0x5540448083014e) (w 0xdd44f340a7876e 0x187a0a8c0830112 0x7040a1415584be 0x1fa212fc15b02be))) (q (q (w 0x11a22fac41f085e 0xfa38ac3af0b9a 0x1341ba8453109e 0x226419583e5013e) (w 0x29c10e83cb07f6 0x1fac1a5813f0f6a 0x226201fc3b708e2 0x1fac01f8083088e)) (q (w 0xedc238813f0696 0x188201fc7b5043a 0x105c530866506ea 0xf2c1e6835907f6) (w 0x114c04f432b876e 0x177a3cfc3b70796 0x1c18b484f8d8a 0x188c427864707ca)))) (q (q (q (w 0x1d04323c4490682 0xf2c1e6835907f6 0x2543344899876e 0x41412282910476) (w 0xbdc44c864712a6 0xf2c1e683fb06b2 0x1040ad4647876e 0x22b602483e51133)) (q (w 0xedc456815107c9 0x96c30e8926917b 0x11fc23e85a10aa6 0x18761fa83fd0792) (w 0xf1c46fc47f10b5 0x96423d859a9223 0x184c289865702aa 0x246e084857f1266))) (q (q (w 0x186c33e89110792 0x2241a086230c9e 0x42430e862f0e82 0x8743238083117a) (w 0x25dc3a38449076e 0x191c45e810500fe 0x18763da803f014e 0x199433e891b082d)) (q (w 0x1884311864f0c36 0x18ac22384490682 0x20c04483b7078e 0x237c1e4462b917a) (w 0x18bc45e83b70c56 0x191c42188bc8c57 0x29c3da803f0c3a 0xf344c08484807f)))))) (q (q (q (q (q (w 0xb8c1748733048a 0xfe05383b7007e 0xa4407789fd1181 0x29c381824508ee) (w 0x1e7c38683cb080a 0xba601f87b5076e 0x3bc05985cd04cd 0x11dc148823b0f72)) (q (w 0xba403f89e5003e 0x29c38182450f6a 0x10c4516403f807e 0x105a053c0ef0b8a) (w 0x60430f423b8cca 0x15f42d942678236 0x170437142e98b56 0x160e2c188a88c3b))) (q (q (w 0x102c31087fb0cea 0xcb211dc6210476 0x1e3435183af099a 0x13422988470f2a) (w 0xc3c1ba80430096 0xd641f280a1013e 0xf341fd82f305c6 0x1ed401f83b70796)) (q (w 0x160e13885828c8f 0x186c2ef895d1159 0x4bc33b46e38c02 0x104c3dcc74712ee) (w 0x210e39e87410682 0x17f4007811b1159 0x16d2007c183103a 0x60e0ad8587093a)))) (q (q (q (w 0x17fc4ae89850582 0x6ac2d782c48bfb 0x1e5c24d811b0aa6 0x17fc2fe815d02be) (w 0x6ae1ba85dd13ce 0x257416085fb0e85 0x22b439681a503be 0xdd405181ab0626)) (q (w 0x3c371864d07ca 0xb1c24c895a8357 0x261427585870cae 0x126c2a945fd83c6) (w 0xb243ba87970b5e 0x17744f385ff0bfa 0x16be0d58049013a 0x1b8c007807f1086))) (q (q (w 0xfc04480831432 0xedc1f28375043a 0x17f632387b507ea 0xd041ad885b0f71) (w 0xdd403f8741088e 0x286437187b507ca 0x87432380890106 0x1cf41db85fd0792)) (q (w 0xdd42d745fd807e 0x20c50c800f07ca 0x1ed42fe83b70112 0x3e10e803f0c8e) (w 0x16be0ad895d02b9 0x3e32388ab001d 0x1bd22fec3590de9 0x744234647803a))))) (q (q (q (q (w 0x195e1f280a106ea 0xfc3a1c7b507f6 0xf341ac87130e0a 0x1dd600783b70796) (w 0xf2c1e683590e85 0x24dc38c4743876e 0x265c22d47b98826 0x111c4234407880e)) (q (w 0x20761ba87130e0a 0x216c09789770e31 0x1c3c40e835b0cde 0xf1c1db83e50f6a) (w 0x1dd4044807f007e 0x604420481d801e 0x15fc2a9860d0f2e 0x19f43c18189082e))) (q (q (w 0x193c1a086530cca 0x1c4c38286210c46 0xfd438183e506ea 0x20741e484050f72) (w 0x22401f821d0e1a 0xedc3da87750106 0x101c1a0403f801e 0x10f4051803d0bbe)) (q (w 0x1c14381803f01b2 0x1dd404180890e26 0x1ed41db83e506ea 0x22ac3ba400f801e) (w 0x165c116400f801e 0x1d0201fc9a3021a 0x101e27084e7139e 0x105a332c29905b5)))) (q (q (q (w 0x1cac195433f867e 0x1dd61db83cd05c6 0x1384108884f0cbd 0x197e4d1810d112a) (w 0xf341ac82e307f6 0x1dd63ba83b70796 0x1e5e171872b0cad 0x139c27282110aa5)) (q (w 0x1e5c05087430c8e 0xfec36287750c8f 0xf2c1e6835905c6 0x54c38d4775876e) (w 0x1dd41db83cb007e 0x191a0a9c00f0f6a 0xd6417183fb0d8a 0x191e1db83cb079a))) (q (q (w 0x1340698a110d25 0x1cc42e280a1013e 0xf2c202843b0e4a 0xb8c1fd865f076e) (w 0xedc1e583cd06b2 0x1c54349465f8c8e 0x1c9407780a1009a 0x191c0a9865f007e)) (q (w 0x3c1db83cb080a 0x98201fc7b50876 0x1e0c30d867d03c6 0x54e1a086230c9e) (w 0x986223872b0e3a 0x28c34980d31425 0x544355804903d2 0xdd413087eb08e2))))))) (q (q (q (q (q (q (w 0xedc398843107ca 0x1c9438e80830876 0x177430f41518116 0x11e423f8553115a) (w 0xff406683c912be 0xdd40a983b707ea 0xedc0a8862f07ca 0x22c395871d0106)) (q (w 0xd043c1862a819b 0x18bc1f28375088e 0x33438d80a70e62 0x1c74041843b076e) (w 0x33604587250e56 0x6ac0268a130d25 0x10c438e80cd01c6 0x20c21d87250e62))) (q (q (w 0xd020a8c3b70116 0x111c224857f09da 0x1cac38d815102a7 0x1c743da80cd0dc6) (w 0xfc041800f0116 0x4c0314151876e 0x14142c48397075e 0x16a423480bd037a)) (q (w 0x171421884ef0532 0x1cc2031c01f01de 0x1b8c0a8806302a6 0x1cac39280cd0e4e) (w 0x1fc04580830e3a 0x10ec00783b7007e 0x127c12f403f8f6a 0x1fec305837b0c06)))) (q (q (q (w 0x18e0ad815f0382 0xfc044804b0141 0x44c116403f94fe 0xf44a540cd84ea) (w 0x17a41f280a1013e 0x11c446a832a8227 0xf42ef83170422 0x194c32483e50142)) (q (w 0xf2c1ac84490682 0x22c1e682f707f6 0x1c4c3828151876e 0x1ed401f800f0e02) (w 0x22c38987050e86 0x6ae007803f0e02 0x1ed2130c6350555 0x1c0404581ab0f3e))) (q (q (w 0xcea007c00f007e 0xeb419441ab84f2 0x9c411d432b8982 0x182a11dc40b0ff6) (w 0x97c30186550b06 0x7040f1823b0622 0x74012815f02b6 0x4f43fd433b86b2)) (q (w 0x294430745838622 0x18ae00c89928c37 0x18d600c802102bd 0x191e27384e50aa5) (w 0x1ea20f0c1e10c1d 0x8b232ac4e110b6 0xd0232fc10704ea 0x190417d467d8b0a))))) (q (q (q (q (w 0x1b8e15982d88d57 0x183c2c1860504bd 0x9642db471582b6 0x18fc17d45878b0e) (w 0x105e1ac84170cce 0x211c31c831103d9 0x105c2ca855305f6 0xcdc19f41ed86b2)) (q (w 0x104c2058652866f 0x7860f281e0867f 0x79627d84cd0929 0x7840e083c302b5) (w 0x78635a85d70c1e 0x5621e1c2730eb1 0x78635a880103c2 0x105e1e585fd0799))) (q (q (w 0x1fe4136816111cd 0xf444c45fd89f6 0x38c516463f87ca 0x10ec35e85c10862) (w 0x1b2400787b50886 0x170c39d4667801e 0xbc0db47598b82 0x40407f8242836f)) (q (w 0x11cc10885de8eeb 0xf34347822b05ee 0xf92239c10d0796 0xedc239879786ea) (w 0x83c0f044738d6a 0x1e7e3cb884683c3 0x1ee635a82110de9 0x62409e83790949)))) (q (q (q (w 0x12920c4c6530ff6 0x11240c444a5827a 0x9cc2ca81ed0aa6 0x191c1158229020e) (w 0xf2c209840f0f72 0xedc35a83cd07f6 0x16562c889248313 0x16543dcc449108d)) (q (w 0x87e31f86b5043e 0x191c11481ed07c9 0x104c2078189043e 0x1ad41e683fb0796) (w 0x1c540314189876e 0x83c13d81c10d86 0x8b40ad815f0a9e 0x4085801d0456))) (q (q (w 0xf341fd84130312 0x18e1db86b50796 0xf1c2d0835b0de9 0x88c31f82210a96) (w 0x1ad4042808d076e 0x175c3cb833e8313 0x21404683b70c7e 0xf2449281ed8d6a)) (q (w 0x164411182210312 0x54a0c4c063076e 0x62432386b5000a 0x20aa10fc063076e) (w 0xf1c10f863f044a 0x1ed43338063076e 0x1e5c1a0421f801e 0x1635a83b7000a)))))) (q (q (q (q (w 0x193c33c857f1151 0xfd41db86470d6a 0x41c11284490826 0x191c10f83c903da) (w 0x1ed400780630312 0x782031c3b70cce 0x11c44b1855309ea 0xce41fe83e513ce)) (q (w 0x11cc0468085000a 0x43431789530c7e 0x3c35a83b700c6 0x1af2031c6670f6a) (w 0x60c12f4085945a 0xf9435a864f0c0e 0x9400e861f02aa 0x188431c82fb0006))) (q (q (w 0xd641fd86b50c9e 0x1e5c1db83cb079a 0x17fc1334003876e 0x1c000863f0d56) (w 0xf2c1e683590006 0x25bc3924003876e 0xa0c1c7930e76 0xe03187b5001e)) (q (w 0xe001800f0d85 0xd7a0c4c5c10e49 0xc323800f0d6a 0xf341ac87b507f6) (w 0x1e7a001c3b70796 0x110c00141e18002 0x1ad442340038f6a 0x157424641ed8046)))) (q (q (q (w 0x13ec4ee84cd043f 0x1af421882f30d7e 0x88e2e086bc8443 0x7a434542218442) (w 0x34c073826d0596 0x101435f8a2d148e 0x10ec35e83b70792 0x1aca110c2210446)) (q (w 0x88403f86b11276 0x18c3da800f0d92 0xe3da84430006 0x4c2110c4b70919) (w 0x11d411042238a0e 0x68600f81a08443 0x2192112c01f055d 0x7c1b04267803e))) (q (q (w 0xa3600f828c855f 0xa0a1afc01f1111 0x7c1424283803e 0xd8600f8862850b) (w 0x23221fec01f0fa5 0x7c3284473803e 0x168600f88f48b2b 0x4a303c01f11f1)) (w 0x7c0e74013803e 0x6ce00f81b2839f 0x24220ffc01f03fd 0x647803e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,50779459761335241638846505),(2,17614197995917986568899581444951810054),(4,70124486732196270763475077),(6,8412530502476195242009),(7,756671263690891289),(9,119860593524869),(10,9664757776),(15,235),(21,70126110225840185393381574),(24,7382507579),(26,990910679573217413),(31,6198650992155781570585),(49,6198650992155781668905),(52,16040198287),(53,106115020226720),(54,3910998008641085620268),(58,137451705696443),(59,936844940499099788),(66,9445732885813583937560),(73,25389877416323669033009156),(83,139103322226881),(93,1004423675800354956),(95,454892702778335252),(96,8302034753247149031569),(102,454899300049461268),(110,68726724976693),(117,1031445275242807444),(120,76473192180267822750122129),(121,8523251547149223862359),(122,436884902009765913),(123,136904768659640),(124,563017030140862524),(125,140754200477912),(137,1012661249297576467108089462788),(139,10773132750418941878293),(140,10773348923201055662084),(141,10773348927599370608644),(143,136904768684201),(148,101167217877125),(150,8707908163811694452869),(152,810742502202318980),(153,1026919682631073957),(154,1026915284316102788),(155,1026919682362613892),(156,1026919682631049348),(159,463926292795170823),(160,32038674249289998237229062),(161,1324114368627269638),(163,1108012515215138985),(166,126455515512999),(168,2150185510892737655738944522199065),(169,123315045764144396350693442),(170,1819488887564034066),(176,90713736257556),(180,1328598175166021636),(181,2535576054278599099717986134999084),(182,53329065615377),(184,184665178586120209),(185,4612122903329531928601),(188,8560329682881567031432),(191,68726725025845),(193,8264880003536931782708),(194,436896998047211552),(196,1157564204535513140),(197,9335079445719279796372),(198,1806001728584532012),(201,8412562077158187901096),(202,1153027619291472032),(205,382838957232390169),(206,4058707082415199346758),(207,810742502202318997),(208,102266259734690),(213,563017030409134125),(217,77380587498732848208527522),(219,98967322140813),(221,1067474069577007252),(231,5192923325110599020957758645354656),(233,127005942497455),(234,1153058410315186401),(235,1108016912322150575),(236,1013432525396541492),(237,1071953480082833553),(240,17614299420346311988284225442086928391),(242,139103590449316),(243,292766964148019217),(246,262473514794756239832708743189),(255,869296994543485073),(266,1842004136921817106),(271,1130533264413204676),(272,129757876101316),(273,76473302878739515617616004),(274,106115691282594),(279,71335183677961894706487477),(285,1393940871249035713170429693314288213289189420),(298,833231906056503320),(303,10847144905045612494854),(304,1842007436194955310),(305,9298023808193998979227),(307,1153027619828400290),(308,138555311210687),(309,1126004373065261234),(319,5704802357),(320,121510330073174),(321,869298644079460514),(322,106115557081250),(325,1044961021927252132),(326,139100905914530),(327,140754200363189),(334,1117007068609519736),(337,292766963879641105),(343,77380550686333686760472748),(346,60480052568134),(360,307041169819187842248950251586),(368,1081411),(372,9335115471767988977758),(373,13221773444),(374,13355991172),(375,14161297540),(376,1859716),(380,1459212463857246212),(381,1459221259950268420),(390,1026937276964839556),(394,1468220762757849094),(395,1468229558850871302),(397,15436726471),(398,8117526774614909821076),(405,1040455223477846212),(411,1567320847227289693),(413,93545788352693047806337957259047083709059149122813957),(415,119688268305299409180672066),(416,15053020595190753755202),(418,13758644356),(419,1643872141999194156),(420,13892862084),(421,454917444138770437),(422,14698168452),(423,71335183677961894102401192),(424,119860593524899),(426,53332622811168),(431,103915996954786),(432,77380550686333686760734924),(435,1153045214430666912),(439,9187550532977523703905),(444,33551491928950896100589612),(446,454899299512557576),(447,1139547610292125880),(453,108313439240333),(457,563003284902903825),(461,70730204146703035830247557),(469,923334691372802184),(481,68723436593188),(495,1153060607592603709),(508,441403896880578610),(509,52232909922324),(510,9445602261634255175840),(513,9224385468831423414426),(515,105561505751093),(523,247613700556306142509884555268),(537,1139529467276443853),(569,9445602263833815302304),(573,37782953708079925550268453),(581,130298906689572),(594,495452588557590569),(595,1121523314164293729),(596,436900846270357521),(597,22542136057873),(601,1108013067185807526),(623,8302034753247149424800),(628,307041169819187842248950194242),(629,1819512527936544812),(630,563017029469773901),(631,139104060448961),(635,1639370194458083372),(636,110016824841387825380556841),(644,990912327162527892),(645,1135037413527748780),(649,1648378493358686254),(654,131407076245678),(666,563003285440045109),(667,74357424277872794473447592),(701,16711950520),(705,144296839210555928168030771995941166981159),(707,6308732987),(711,138555311210682),(714,1153027619626959008),(719,130300517253180),(720,77379554359465331444252834),(727,88255274414892394825711620),(744,1751936540138848260),(745,106115490054320),(746,1769950938648330244),(747,1787965337157812228),(748,414377898519330836),(749,1751958533056086060),(750,1823994134176776196),(751,1842008532686258180),(752,2150168177918171692144604718940204),(755,3318025),(756,3350793),(758,3252501),(759,56631627227183),(760,3318037),(761,3350805),(762,1013431426019229760),(763,1031445275444158597),(765,3252517),(766,77380587539282838314983444),(768,3350821),(770,3252519),(771,1139516821281816738),(772,3350823),(773,1769972931565568044),(774,1787960941393371154),(775,1783483730447679532),(776,120897083408414749952999442),(777,1819512527466643500),(778,1842030525603495980),(779,32038895664264827462058000),(781,32040297616812779986280454),(782,139103590686901),(783,1819486138784964626),(784,14352044320389790793794),(785,14499618272979467206722),(786,67627347927078),(787,1139534415078375572),(788,119860593524822),(789,22542538678277),(790,3350845),(791,68726255427661),(794,26391030702085),(795,56631426015279),(797,53332488675408),(798,3252549),(799,391858250309730311),(800,3318085),(802,3187015),(803,9335097442526072946833),(804,3252551),(805,3318087),(807,14942340130748496445506),(809,14610298737421724516418),(810,16912310364),(811,144296340851476987808024374821576117526548),(812,3318097),(813,32039854998555396720312336),(814,139102516584617),(815,292763115857453076),(816,3318109),(817,17181909161),(818,9445872482560639369376),(820,1081451),(823,11275370536),(824,15301902436),(825,14228160596),(827,12885983296),(829,7674638260567306018856),(830,15053097165180512075842),(832,16912515196),(834,1081430),(835,15436120166),(836,1081368),(838,292768063391211537),(839,486444288650321940),(843,15033466976),(850,436884902143926289),(859,12080676916),(866,22541666254855),(869,1130524467044843668),(871,557139516457641665558668968084),(873,633901773380122498155723169954),(875,9335174023513095176360),(876,454900949786730537),(877,1139516820744937641),(878,2150098844208105591415719610859524),(879,463926291520200745),(881,1153027620096901280),(883,140754468642997),(885,990910679572062229),(887,7674633757517434462344),(888,2150098844208105591415721020260358),(889,463893304023654407),(892,68915560935102388437680265),(894,140754200363177),(899,1117012568181407864),(911,486444289120182308),(918,12027736546106338050089),(922,1044962122311188649),(929,32040223960462316294840340),(933,88255311515560969450618884),(935,2048766033420227578026672261546020),(937,6789217068525546537093),(939,9445746397716005191887),(940,141304223498304),(942,2150187984959132326650525449207814),(943,216195324518277137),(944,9445602261634255282336),(946,16644079736),(948,1031425481885761669),(954,135252682408099),(961,123616465476733269268643844),(967,56630687997959),(971,52232641462351),(979,121502545199136),(981,139104999973045),(983,1139548160517644476),(984,846777897163497605),(985,8389378110),(986,6308946005),(987,6308913214),(988,2150183034710243162629052733865988),(989,382838957635182617),(990,563003286044123168),(991,6308945971),(992,68725651243059),(993,1130524467246309524),(994,50583374045204),(995,67077122302031),(996,972894631594459269),(997,1067469668241670228),(998,1157564209166024768),(999,1031448024491663570),(1000,977380083239649332),(1002,977386680309416000),(1003,119305065365528),(1004,119305065463832),(1005,1116981226327769152),(1006,13540387581146570522690),(1007,1139538264443338948),(1008,101709120864280),(1009,8389509214),(1010,7382745175),(1011,53331682918424),(1012,981897982156210240),(1013,454917444139106381),(1014,8389509182),(1015,391859901389250585),(1016,1112492474403037332),(1017,8633945523490613698722),(1018,990910679573176468),(1019,16711876777),(1020,1153060608197492924),(1021,262470492037476332793191841836),(1022,990909030103941189),(1023,140754468692149),(1025,454896551270359060),(1026,9224480049372071608498),(1027,1153060607593390268),(1028,140754468577468),(1029,1071984270166769830),(1030,139100570427540),(1031,68726859505751),(1032,16980582581),(1033,9334921799391558049952),(1034,6510305342),(1035,6308741171),(1036,563000534983155732),(1037,46733808001044),(1039,131407076188334),(1040,9445804950007913750725),(1041,9445872504002324045993),(1042,6308945982),(1043,2515281262251981731508037960171586),(1044,118761551667348),(1045,8389361724),(1046,574469467454236214166309511188),(1047,8389492796),(1048,15905824828),(1049,454896551270432809),(1050,1044961022799683748),(1051,53332153090118),(1052,45633759518740),(1053,846777897163571333),(1054,274854729019115366590001463342),(1055,2251609940124593083105291987853375),(1058,633901773084911518939671339176),(1059,262473514794756239832709087236),(1060,454892702644117542),(1061,67627213692964),(1062,125906229469332),(1064,1126021967399051474),(1065,2990417),(1066,436884902143983641),(1067,8560262142083107790981),(1068,139100570427525),(1069,8389492828),(1070,109407917236306),(1071,36876148667408660526800940),(1072,486444289657053225),(1075,562985691106377760),(1076,9445786914167316562080),(1077,1153058409375654072),(1078,436899747228819481),(1079,563017029805154357),(1080,67626139820052),(1081,1153058410315186389),(1082,563003285440184340),(1083,1071984268622536753),(1084,563017029805252677),(1085,7674624745369370738828),(1086,549493036447842323),(1087,136901345706132),(1088,414377898519330841),(1089,4612100396326712680473),(1090,475423382946137693177195593753),(1091,563009333827764284),(1093,864795044452089920),(1094,563003285440069692),(1095,77380587498732848476881044),(1096,136901815607429),(1097,828761849185280148),(1098,382835108740366361),(1099,136901815607460),(1101,4612122915425703338009),(1102,9445746396616224669841),(1103,1121531562716471480),(1104,53332488675360),(1105,238708374114467845),(1106,136901613502528),(1107,8560320698775009263749),(1108,110016861820443817507520556),(1109,12953493525),(1111,92365487071272),(1112,1040437078246555688),(1113,1747442840008957956),(1114,68916889132202542184530068),(1115,7674638264415596716168),(1116,563009333827960868),(1117,1153027620231151761),(1119,932341890627543180),(1121,563003285574426644),(1122,9445746396616225038496),(1123,9445872500154570481824),(1125,9445746394416664912032),(1126,5839044627),(1127,12818817118),(1128,382843355748802580),(1129,1319612968828518444),(1131,66498779337617297264885796),(1132,846777897163235461),(1133,990895284665188500),(1134,1153060609606852796),(1136,7121289990348714803263),(1137,70126147029240945290018964),(1138,121502545084448),(1140,8449437547608159715461),(1141,1153045214564942037),(1142,8301827554674377588872),(1143,8117414159882596286597),(1144,56631627399206),(1145,1324083581899038729),(1147,9335065929974743187604),(1149,9076870068535266418886),(1150,135802303979653),(1151,269902968788186869195566759980),(1152,15101239489),(1153,869298094323663008),(1154,4501496501875354673202),(1155,81919321194564),(1157,53332421550112),(1158,1153060605445120093),(1159,106115490029732),(1161,1837529677708247086),(1162,14295769269),(1163,307041169708493863709275947074),(1164,105563921317904),(1166,936845490254913669),(1167,121501739794452),(1168,8389255239),(1169,563003285440167968),(1170,16912310332),(1171,14314961665113761153068),(1172,55531914371117),(1173,8389484636),(1174,16040018014),(1175,68725651243067),(1176,42540427923884261854723338315358503074),(1177,8187682863),(1178,68725315878991),(1181,139101174407316),(1182,81915763957768),(1183,103366241058964),(1184,22542136057863),(1185,19949194593122984313012228),(1187,136354073288824),(1188,7674638256168252850309),(1190,3099395315889445421062),(1191,106115490029716),(1192,574473699137772625688639185032),(1193,7181475876),(1194,32038858743756181790359570),(1195,139102516584612),(1196,563000535318634528),(1198,10773348927599706152964),(1199,68725651284027),(1200,382828510462550021),(1201,59380540940324),(1202,9150630012235009261704),(1203,463924644199129120),(1204,77380587624850132395589752),(1205,9261292448533922095272),(1206,59380540940356),(1207,139101174407332),(1208,55531578957860),(1209,13355376725),(1210,141295566217280),(1212,68723839295520),(1213,1108013067185963183),(1214,37480722140567033904218156),(1215,876638),(1217,6308765755),(1218,14905446628855839596585),(1220,981897982155816976),(1221,67076719501344),(1222,563003286044188752),(1223,113809185407112),(1224,1613989),(1226,13355376722),(1228,454889953395154949),(1229,35737349513248),(1230,1153060608197230779),(1231,9999482905),(1232,990909030104334517),(1234,14610298741271156064322),(1236,563003286044188704),(1237,1053948428160475298),(1238,103366442524835),(1239,106115221594275),(1240,7674633752568625479820),(1241,103366241099924),(1242,8117490733720645304465),(1243,70730019589193056174588066),(1244,6789217052029918912597),(1245,53330676228104),(1246,1112510068736827540),(1247,959370086871089316),(1248,1468220762757849127),(1249,4021840609817492029444),(1250,8560081976655523119113),(1251,9076653869361316356265),(1252,47834259382342),(1253,53330676228116),(1254,7382720599),(1255,563017030878896181),(1256,2535603289865604191844110128496677),(1257,126455716839591),(1258,1153045214162182304),(1259,15436865735),(1260,1139548160517742812),(1261,9335065929974743072916),(1262,1153060609606852828),(1263,9335106449725059252384),(1264,9445777926760882086064),(1267,30830486412040401280090116),(1268,990912328840544404),(1269,140754200355000),(1270,262472003526792244406432153644),(1271,1062977070912282788),(1272,1153058410315161784),(1273,1121526065091354820),(1274,6457112614906776092808),(1275,414377900465627161),(1276,9445872506202488479932),(1277,1153051262550024368),(1279,140752589594784),(1280,1153045214564909216),(1282,8634089656273022886021),(1284,1153060609606779073),(1285,869295895300423813),(1286,120960776315013),(1288,9445746397716004733073),(1290,9076870068535266394319),(1291,6510272579),(1293,55529833930793),(1294,1031443076219551892),(1295,70126147164355531113824388),(1298,140754200355032),(1299,9445746397716005126337),(1300,129757741859012),(1301,9445804950007913455761),(1302,1153045214564941984),(1303,9445795942808658911401),(1304,1031445275444158612),(1305,8302025743848535875744),(1306,1013431976714764496),(1307,1022438075987951764),(1308,1139547611433074904),(1309,122602056712224),(1310,1062977070777794597),(1311,563003285440184388),(1312,1044953874564677768),(1313,70126147096801536703266948),(1314,1044958823105200264),(1315,1139536614907412668),(1316,1139547611433074872),(1317,990895282853200005),(1318,1139547611433066680),(1319,1139548160517439581),(1321,67),(1324,981901280825409620),(1326,136904567357609),(1327,1040435979876712614),(1329,8818588628805050040516),(1330,1157562007659970644),(1332,584377824689863841435209760933),(1333,71335183677961894706446504),(1334,16980582569),(1335,10847149439983603220486),(1336,127008962560169),(1337,959367887847833764),(1338,139104060408001),(1339,130857387729065),(1340,119860593524760),(1341,563017029805056045),(1342,1468229559052197894),(1343,6510272597),(1344,1026913079789002789),(1345,71335183682455599869984942),(1346,1071984268623061157),(1347,9076667380160198467753),(1348,14832083004),(1349,7859258839084089450556),(1351,959366238378991749),(1352,19948751844240868136501252),(1353,1008926177124515936),(1354,1153060608801571021),(1355,262470492037476332790507159556),(1356,139103053660184),(1357,8560118009301034123397),(1358,1153060608667254963),(1359,262472305979671137239970709570),(1360,103366241099940),(1362,1648378493358686257),(1363,8117526774614708363397),(1367,68725987008574),(1368,13355434071),(1369,4612122914324849532953),(1370,262474119257666047147430658054),(1371,68916815426303677304217637),(1372,46732801155080),(1374,74357424264358696855126184),(1375,8781690634855623934039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676027,get4 s2676027 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676027 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6a328c01f1261 0x7c4db439b803e 0x1aae00f89aa8ccf 0x21a237ac01f13bd) (w 0x7c0784715803e 0x1e7e00f87f281e3 0x2812369c01f0da5 0x1644001401f803e)) (q (w 0x1e5c31047d3829e 0x404786c30bd6 0x2ad23cbc6b5000e 0x1e5c35a83e506ea) (w 0x18c3c789428fe7 0x1e3e0a7803f0d6a 0x1652400c0e90d79 0xfc359481d8b9a))) (q (q (w 0x4c35b4841829e 0x85c3b486889087 0xfc35882450d7e 0x21060a7884100c6) (w 0x1914396c13d0e59 0xf942f285e30c16 0x18fc0ac815f009e 0xf94396815c8bc7)) (q (w 0x17c40478007009e 0x17fc32285db0bce 0xb0c2f1811b0bf2 0x116c2d180db04f2) (w 0xfc0f6835306b6 0x1ed421e844100c6 0x103c4af87d30caa 0x28fc0118841029e)))) (q (q (q (w 0x27440ac415d876e 0xa9c27581e904f2 0x16bc3f6804f0552 0xf942a9849b0932) (w 0x193c3cb878f00fa 0x15fc27687f30892 0x18041db8063088e 0xfc35a81530bd2)) (q (w 0x13e0a788410f6a 0x18d40ef81e30475 0xedc0f683c9009e 0x111c0ae803f0d6a) (w 0x15fc27687b50892 0xfc361814f1082 0xcec1f2404f829e 0x104c1e681e11186))) (q (q (w 0x210402783fb0796 0x53c01f86b50f6a 0xfc35a87b9076e 0x104c3da83fb079a) (w 0x53c1db804f0796 0xc0a7803f0d86 0x8544824003829e 0x24a413e404f90b6)) (q (w 0x160c2f7815882bb 0x7b603e855283c3 0x216c2f98479011e 0xf2417b857f02a6) (w 0x1ad403187b5076e 0x1f14001814f007e 0x7240e387ec8477 0x154c2388ab4838f))))) (q (q (q (q (w 0x15fc003807d07ca 0xd2c238825e8393 0x23c00080190042 0x18242f981c90033) (w 0x1ad41db844902a6 0xc20987b507ea 0x8ec0a7803f00c6 0x84c0f08612811f)) (q (w 0x120c2c984f50aa6 0x164c48241c988e2 0x97e2ed892683c3 0xf942cd847f0391) (w 0x11c42a9821302ba 0x193c2bf80070eba 0x96c10a415d8d6a 0x11f423f85530b36))) (q (q (w 0x18b40ae85df0c7e 0xbdc224857f02a6 0xfd4209808f079a 0x18c3da83b70476) (w 0xc0a7803f0d6a 0x23e0a7803f0d86 0x11c40e4847b0901 0x17b4302801882bb)) (q (w 0x193c0e48ab48033 0x1d720e4c3e5000e 0x154c2da821306f2 0x724084847d09d6) (w 0x1124327857f076e 0x1ed41fa80030c5e 0x1c0a7803f0d6a 0xf940ae8ab48393)))) (q (q (q (w 0x1c0e483cd00fa 0x18bc224864f076e 0x1ad411d83f50006 0x53c04787b5007e) (w 0x166c138860c800f 0x18fc23e847f0aa6 0x641e682f70bae 0x11242bf8653000e)) (q (w 0x1ed41db823b07ea 0x18bc01f86b500c6 0x1b0c0a7808f0006 0x73a003c14f007e) (w 0x76a00cc293135a 0x23e0a581f90a2e 0x11dc358818b0d79 0xedc1e5807f0d92))) (q (q (w 0x18c0038a7f0006 0x1b220aec14f007e 0x7260a78007007e 0xb4417a89070315) (w 0xedc35e84770d6a 0x29fc0038003007e 0x1ed4224815d07ea 0x18c35881c9029e)) (q (w 0xfc361814f007e 0x3c3574003829e 0x38448c40078006 0xfe1028194801f) (w 0x18e09284cf11c5 0x57608080fd046d 0x133c09084ff0929 0x8943cf82d48243)))))) (q (q (q (q (q (w 0x726009866e832b 0xb7c16c82ad0f3d 0x181c3cf876083b7 0x1e0a10ac1db050e) (w 0xedc35887290106 0xe602d80388477 0x168a12dc47f0231 0x152c113427d84ee)) (q (w 0xab61238006850f 0xb66364886f0d61 0x184a17ac0130d01 0x1c9219dc26f04ea) (w 0x16721fdc6bd0116 0x11c42424287850e 0x110626d89fa887b 0x5ea23dc2750ff5))) (q (q (w 0x1c223ec20709b6 0x2f4062828d03e2 0x28a0f8c05b016a 0x7f40d04045808a) (w 0x2a40d041fd83e6 0x2f405b805d0933 0xadc0d0449b851a 0x3bc10a42b78572)) (q (w 0x1c6a2d1c24b0b07 0x2a822d7c2ad0496 0x25434445e3823a 0x166c23f84168bcf) (w 0xf342a58211004a 0x105e1db8229045a 0x1cd22f4c06500e5 0x19da2f6c6870992)))) (q (q (q (w 0x74c44585ef8f62 0x22410b87830e7e 0x1ccc35981530106 0x17c600383b71156) (w 0x1c14882051205 0x2a40ca45f381c2 0x1cfc1098782832b 0x74c0f084f513da)) (q (w 0x9b4445859b037e 0x213439e82f70bde 0x85c171857f076e 0x78404a867683c3) (w 0xf2c17181530be6 0x1c1db85f1079a 0x90a0f0c57f09da 0x15bc0a487350aca))) (q (q (w 0x65405b42138566 0xc3c26482128bdf 0xedc044823b07ca 0x1c7438d8153000e) (w 0x17ba109c1e10d62 0x16822f7c2d503f6 0xa1414a81ef0b9a 0xb435b45a18da2)) (q (w 0x17bc0fd81950172 0x101415985a105aa 0x1c6c07482130796 0xedc0f086d10e4a) (w 0x1c2d78a7f000e 0x60c0918696805b 0x3f44b786fe8307 0x3840c1881d032b))))) (q (q (q (q (w 0x60e0038a7f005a 0x19da0f0c29f1365 0x1d1c14f82171076 0x160a0c1c02d0306) (w 0x1c9438d87310b8a 0x29fc00381830da2 0x1ed400385af005a 0x60e2e285a2805b)) (q (w 0x1d4a0fdc58b0341 0xbdc0894213842e 0x195c00183b7078e 0x54c22387c505ef) (w 0x13b41db83e505ca 0x257c02745838afe 0x20c04483c7108e 0x54c22484470b06))) (q (q (w 0x13b41db83e505ca 0x187a027c57f005a 0x216c23c855300fa 0x8c1e3884712be) (w 0x1a2203ec64f0afe 0xbc42f644798426 0x2243c182130b43 0xb941db84790106)) (q (w 0x13c23c45a3861e 0x54c00385a3079a 0xab41db83e505ca 0x7860f086c8809f) (w 0x20c1db87830b41 0x20343cd44798426 0x1fac23885a08b47 0x168c04484790682)))) (q (q (q (w 0x111c1db81e10426 0xab418782e50892 0xbdc1a04479909a 0x111c1e687c506b2) (w 0xedc1f282e50892 0xbdc23c800685ef 0xedc1f2804f03c2 0xf32027c007005a)) (q (w 0x179c0f0c3b70b06 0xd6422182d100fe 0xb8c22484470f8a 0x13c1db807f079a) (w 0xedc03e404f805a 0x1ed203ec57f09da 0x5543f6404f809e 0x202c237850d0aa6))) (q (q (w 0x524264830f0e6a 0x54c327823b07ca 0x1c741db857f09da 0x2240418449088e) (w 0x62451641558d62 0x554398823b8e4a 0xf341e4840501c6 0x10ec0018701076e)) (q (w 0x55602784430e4a 0x1ac438e807d03c1 0xb4223844902aa 0x38c11d402d809e) (w 0x110c392843b0862 0x1ed4027802d0e62 0xfec0718084805b 0x5e2027c21d0116))))))) (q (q (q (q (q (q (w 0x1544b286c11322 0xf94344830f0626 0x6b4113407d89b6 0xedc1e2807c810b) (w 0x14940bb41558ae2 0x1b044b2880b1322 0x1a24187831300aa 0x5e626d823f07ca)) (q (w 0x7862da8aa50589 0xf14027817902a9 0x110c21d8571076e 0x22c002802d0116) (w 0xb41db8413079a 0x13a002c405088e 0x22c364804f8b82 0x10ec01683b7079a))) (q (q (w 0x1600284050886 0x55610e83fb0799 0xedc0aa80050791 0x11a2002c443005a) (w 0x1a0aac5c1073a 0x173438a4005800a 0x8ee49982c482f3 0xb8c224844709d1)) (q (w 0x81413342d18886 0x1f420b44798b9a 0x15c41e282f704ee 0xb203ec3b7005a) (w 0x1aca17bc44302a2 0xbde17b86ad08f2 0xbec00b86570d11 0x18e41db807d05ee)))) (q (q (q (w 0x11242bf84ed0c42 0x1f61e382e3088e 0x8b40d6802504b5 0x1212dc2770b36) (w 0x5443a1407d80fa 0xf1c03e86bd02a3 0x14171802d0886 0x5e6071817880fb)) (q (w 0xb6435686bd0d66 0x110c10e807d13ee 0xedc016857f0b22 0x96c0a887e080fb) (w 0x1804221802d0006 0x14171857f02a6 0xb64359415180fa 0x92c0a8808b078e))) (q (q (w 0x8742c8857f00fa 0x1203ec005005a 0x13a002c07d05a2 0x1af436487c50862) (w 0xedc03e800513ee 0x1c221843b005a 0x13ec10f40058f6a 0x5d2003c9dd099e)) (q (w 0xb6a016ca9b0272 0x254109404f8d56 0xab400187130cd2 0x1e7203ec0050e56) (w 0x138c09d81490942 0x22c361413989ca 0x5a20a8c00500fa 0xc4c05088f3003a))))) (q (q (q (q (w 0x297c3ce849f0942 0x139c36185b5054a 0x1d6c27284e3030e 0x5441e687130272) (w 0x154c10680030422 0xedc03e84e509ce 0x19ac19b4139800a 0x27dc050801d0226)) (q (w 0x273c361808b079a 0xedc09c824b0e82 0x139c03e80030e26 0x16cc221800509c2) (w 0xe00284e309ce 0x76c1fe81ef0509 0x1b4443f86fa800b 0xadc4e3407d81fa))) (q (q (w 0x15b411a889306be 0x84c3b28113842e 0x13741f785788273 0x1cbc0a9c56d02a3) (w 0xc03f807d0272 0x1e44089872482d3 0xc03f807d02d2 0x1f409c41698886)) (q (w 0x5a60b487b48273 0x61e07085cb0009 0x72c0f7c1af04bd 0x1cc42df8662841b) (w 0x87e20788a08427 0xc09c425b81b2 0xadc1af85e28273 0x2543b2425f8572)))) (q (q (q (w 0x44a09cc0030272 0x44e001807d80fa 0xd7c0a2825f0485 0x1a5a12fc56d042e) (w 0x1ab437f825b02a2 0x2542b6829f04be 0xe3c221898c855b 0x5940a8832d0d2e)) (q (w 0x2644176824302ce 0x85c0b2c56d056e 0x5140fd4167823a 0x1a0417782430ad2) (w 0x59c0fdc2b705e2 0xab444b89ad023a 0x15b410b8113012a 0x171c33141138272))) (q (q (w 0xa443d887648273 0x59e00187450006 0x15b410b816503f5 0x25412f8897023a) (w 0x4744d786d4823b 0x44c001816700fa 0x96c0a8872480fb 0xc397856d0d62)) (q (w 0x29b4398411380fa 0x1f4001872f0226 0x1c9443a82128227 0x1c6c36883b7030e) (w 0x5a403e872f0226 0x91c397407d8006 0x1f6001807d049e 0x1c1a089c05708f9)))))) (q (q (q (q (q (w 0xea4383411d883e 0x113c4b44151873e 0x113c38341658b12 0x17040b28a2c82cf) (w 0x38c3d6829f0f56 0x5a6227815482cb 0x1c6a0c3c5070341 0x10c40b241fb8532)) (q (w 0x84e18889c882cb 0x472002c0ef0009 0xbfc24a411d885e 0x11fc4e7425b89fa) (w 0x1b1c04588d1045a 0x1e6403e857f04ee 0xaa411d425f8006 0xc12f87ac8477))) (q (q (w 0xccc1c0831a84bf 0x54c12f42ad865e 0x12520a9c25f049e 0x49c183817d0a62) (w 0x1a9a12fc4cf00aa 0x81c16582d181aa 0x97c3b242d983ba 0x5da12fc00302a6)) (q (w 0x1d9416c8055024e 0x97c26a86c7047e 0xc3d6827702a6 0x94468425f80fa) (w 0x134c1f7811e804b 0xe520a9c25f02a6 0xaec2e7425f81b6 0x5840be42f782a6)))) (q (q (q (w 0xf94187832d0a72 0x1a5c468805505e6 0x54c13b83b709b2 0xfec17b824f00fa) (w 0xbde03e8153043a 0xbde17b853500f9 0x1f419bc08b013d 0xbdc3c986c901b2)) (q (w 0x36419b415382a6 0xc2e6874485ef 0x102c3fd441782a6 0x4e420b44798826) (w 0x1e442e4873a882f 0x54e0a98003082e 0x54a20bc26d11c1 0xd1c27b415394fe))) (q (q (w 0x11f600186c6868f 0x27c16c894905a1 0xeb451680cf0eca 0x22c441840501c6) (w 0xb46001807d04ee 0x1e4216cc4f1139d 0x11f43d6815305a2 0x11f455980030e8a)) (q (w 0xc3d6807d0e8a 0x95437d826685a3 0xc10282bb029e 0x1212ac2d102a6) (w 0x54c00186fb0496 0x230c3c8400585a2 0x1f412a808b000a 0x2802002c0030f5a))))) (q (q (q (q (w 0x134c37e425587de 0x140a9866285a3 0xdbc286880e800b 0x1cd4190817a82a7) (w 0xc4454b43218292 0x9d408c44d38626 0x462273c2290456 0x13a41e5411991a6)) (q (w 0x1d8c2c883b7079a 0x112403e847d0116 0x110c0018005088e 0x16ec00244e98f6a) (w 0x15c4a8400589d2 0x51c146865089db 0x1433184e8828f 0x76e07081da800b))) (q (q (w 0x14c612684d70aed 0x14c229ac0d702e1 0x13140ea45318b7e 0x160e136822c8a73) (w 0x14c22d0c04d0141 0xedc48f45318ada 0x8b41ef868e8b47 0x1f341f780fa87bf)) (q (w 0x14c62988a7f0e76 0x1c6a0eac4d103a9 0x15b429845af9022 0x172e28a880a8a63) (w 0x12422f1c0570ddd 0x1242111c48d0446 0x1d22f6c307025e 0xb3435585ef8b16)))) (q (q (q (w 0x243434742cd8df6 0x38437145f18796 0x180601981368be7 0x38415982cd05b5) (w 0x892166c5310be6 0x170c16645f38db6 0x89402742cd8532 0x187e15987748c13)) (q (w 0xb2166c0030599 0x1aaa016c24b028a 0xc642e5462d933a 0xb3400187448b97) (w 0x140c0d042cd8a62 0x162c4bd85ad0a63 0x160a322c5a90aba 0x21744054651821a))) (q (q (w 0x194e14685170296 0x285232ac1f9116d 0x1d40d046578a2a 0xedc04585f080eb) (w 0xedc2f887888db7 0x1f641f7808b0b76 0x15b42dd857514fe 0x29fc39245f189ae)) (q (w 0x16ec2b6857507de 0x17c62f886e389ae 0x1942377c5190a75 0xfbc3c447158116) (w 0x29fc07d87d90e2a 0x1b8c2f885bb0ada 0x1b8e108822a8be3 0x1b1a36dc6db0d8d)))))))) (q (q (q (q (q (q (q (w 0x29fc3c847158116 0x1b6a3a1c5c10e5b 0x1cbc3cc87430ca2 0x17c439787150be2) (w 0x6c60d885448be3 0xc8e1a7848f0646 0x15542ab8a6b11b9 0x194626585bb09f6)) (q (w 0xc8e26583230919 0x168e2f885a30dad 0x14ec46e85190519 0x2a6419183990aba) (w 0x13ec2d1808b0d5a 0x16ec32885750dae 0x1c922d1c5f10996 0x168c35881d510da))) (q (q (w 0x16ec36b84050ca2 0x123a2d1c5f1059a 0x15744a3834f0362 0x13ec2d685a7084a) (w 0x1bbc38341b1899a 0x277421c8425128e 0xa84146834f0aba 0x133437d84fb0362)) (q (w 0x1b1a0d8c5a30be2 0x1e4416682a19396 0x6c439787150b82 0xbdc16641b18b46) (w 0x15d2212c7010d5e 0x16ec1f784398ada 0x109438645a389ae 0x6c60d887170b46)))) (q (q (q (w 0x16dc2d982a706f1 0x169e25b89ee884b 0x118a29cc56b0a71 0x2922f8c397089e) (w 0x61a328c04d01aa 0xadc03a41878b16 0xd3a03ac5ab0a0e 0x8a236dc5a50aba)) (q (w 0x15b40ea46ef8422 0x16a40c385ac8e2b 0x6d42494187851a 0x41e0838226836b) (w 0x96a3a1c217151d 0x13042e5425b899a 0x9562e382548b97 0x195a3adc56f12f5))) (q (q (w 0x6a44be46578982 0x1d8617289e68ebb 0x211a10ac24b0429 0x1324190478385c6) (w 0x134e17284d28643 0x7c23c7c97f10bd 0x130c0a341f18022 0x1d61468074828f)) (q (w 0x29320f8c0df03e1 0x16f429c47978ad6 0xa7c21888448f3b 0x1ec640881b08f3f) (w 0x118e226841d08c5 0x16a42d6858b0a61 0x150a3dcc28d0a63 0x25fa28cc3990a32))))) (q (q (q (q (w 0x123e2c0050886 0x1bf2002c7c50f1a 0x1ec426e80050b7a 0x1f16531853a800b) (w 0x6c20b3c44d02cd 0x1f3600287a509d2 0xb3400282a10f21 0x1f342c881648543)) (q (w 0x8aa0b2c0050542 0x1ec439642a18216 0x1cb60718468859b 0xb340b2807f0315) (w 0x4bc3b2418b8362 0x10c4397829f111e 0x59403f86c70116 0x17040c587b1059a))) (q (q (w 0xec42f14165859a 0x6c62dd8a248317 0x143d284e902c9 0x5961cb8a32800b) (w 0x169a002c0030009 0xf8a166c47514d2 0x35404f44e98886 0x178e00982f08b4f)) (q (w 0x1d823d8c55d0b51 0x16ec43947cd8892 0x1fae3c8876d0fa7 0x1cbc38b80bf0f31) (w 0x1dbc05f87088fe7 0x20462ba87d107da 0x15bc22187a70c89 0x1d92329c0d90ca6)))) (q (q (q (w 0x1f4c339481d812e 0x210626080110df6 0x194c36387d71471 0x14260856f1082) (w 0x154440887f28ca7 0x14260856f0ca6 0x4342c186448ca7 0x1cbc38b87990852)) (q (w 0x194c3f5879d0eee 0x14260856f1082 0x170427487ea8ca7 0x194c00284c10ade) (w 0x1fac2a887f28fd7 0x1d72329c6530b76 0x262c41f475d84de 0x1ee23f5c7b70b66))) (q (q (w 0x23e34e8437011e 0x1b721efc10d07bd 0x1fce066822d022a 0x193c53e83f707c1) (w 0x13ac16348118c96 0x210627582c8907f 0x1e763bb879d0ed9 0xc8a0a1c03b0285)) (q (w 0x11d40d885bb09f6 0x1f7a423c6530647 0x1f7e23a84bb0606 0x276a426c0050eee) (w 0x20d41f482230066 0x213e23a84bb0606 0x12dc27d82cd148d 0x217e2b381d2859b)))))) (q (q (q (q (q (w 0x194e32988471099 0x1cdc2df824d10d5 0x15ac26280050fa6 0x145c2a145bf8ca6) (w 0x1a9c32382090c0e 0x130422c838f0a6a 0x1992323c4430df6 0x35c35382b30412)) (q (w 0x1c5c363864701a6 0x88c01988ee8c8f 0x10dc25d8303106a 0xcc1ee422388ea) (w 0x1d142e186468ccb 0x119a323c5bf0ca6 0x17143ed88c702ce 0x6ca3e9c7450f22))) (q (q (w 0xa640fac2db03ea 0x10a41f487d2908f 0x191c00287770f22 0x21022dfc6530b7e) (w 0x14041a84647930a 0x15bc26086450cae 0x16a42c485ad0f62 0x52c15c80f28ca7)) (q (w 0x10dc1ef873d030e 0x1cdc38d86d504ae 0x3ce06c8571000a 0x1f4e00884370ce5) (w 0xa6416d85ef03fd 0x10dc0ffc2b30d32 0x7fa3e9c0050fa6 0x110c55f41ff8dc2)))) (q (q (q (w 0xb6c0d981d10296 0x1bb20d9c2990f62 0x1b441ef82990446 0x1415981ff0366) (w 0x35c06980f30fa6 0xacc21b884681e7 0x1b3438487030d22 0x364069800501e6)) (q (w 0x3ce2df809f01ae 0x6ce35b868f0ce1 0xf6a111c18508b1 0x2f4182828d10be) (w 0x19dc3e9c05b012e 0x1a5439b86d5086e 0x34c2b8800504ae 0x27c2e180d701b2))) (q (q (w 0x1d82079c5bf01e6 0x170c381484186ee 0x143425d84ac908f 0x43435f84750fca) (w 0xf9c3df830f0456 0x1ac4357856f0886 0x38c06040f381e6 0x21362e0876c8183)) (q (w 0x284402d80cf00e5 0x1a641d784310ce6 0x27c06980f30eda 0x14050804d0086) (w 0x217e1f4889c819f 0x1f4a431c1d30519 0x1ba434e8697086e 0x6cc04b81ba8fa7))))) (q (q (q (q (w 0x6ca432c4f10a0e 0x21940d08011109e 0x13c42b0858b03a6 0x6ce21489f90b52) (w 0x8443df87cd07c9 0x9b411487cd8aa2 0x33c3e984970366 0x27c069825701e6)) (q (w 0x284025804d0d8a 0x2132067c5bf0ae2 0x17c55b41b3800a 0x3243df80b90456) (w 0xebc232843b089a 0x25c31340c982ca 0x213c06480150022 0x2f2064c42907d2))) (q (q (w 0x322426c05b012e 0x1f34114826d009a 0x3cc06781b30fa6 0x1b1404f80d304ae) (w 0x125c050804b009a 0x10ca064c5bf0ae2 0x10ec0ec83e3076a 0x10a41f483af08ca)) (q (w 0x32439087250d26 0x1407980a1009a 0x1ca064c09f01a6 0x7e05580c5003e) (w 0x25c02180c5816a 0x1a4433780a100b6 0x1c0c38680d50852 0x1407980c90e12)))) (q (q (q (w 0x2962064c09f01a6 0x1dba067c41d085a 0x13bc278868f059a 0x1438487210862) (w 0x20d20d9c0050eda 0x1e240ecc4750976 0x1f341158105021a 0x1b1424b80a10096)) (q (w 0x3240d9870d0e4a 0x213c34f42cd81e6 0x1f34115810d10be 0x125c050804d0096) (w 0x1a7e36285c50852 0x284026885f0d25 0x1a4e2e284290d3e 0x16a42af83e90069))) (q (q (w 0x19bc14c85c50852 0x6cc16680e90d26 0x1afa064c0c901e6 0x74c0d041b3909e) (w 0x162c34786bf0a0e 0x27e42d484f10ac2 0x1ae421486ad0d5e 0x4340d942cd800a)) (q (w 0x1af400286b9045a 0x32435786b101e6 0x9b42e082cc8367 0x1ac42b882570366) (w 0x16fc06480f30d7a 0xe0440084688367 0x52c28d84b5070a 0x141c28281a114f2))))))) (q (q (q (q (q (q (w 0x162c2c4868f0d7e 0x27e43d885a909e2 0x17142b786af0d62 0x1ae435e84290d5a) (w 0x3240d98299000a 0x131c37e40c981e6 0xd9c06188ea81e7 0x262c154847a8187)) (q (w 0x15241de87b70452 0x13a44c183550aa2 0xb3606c81b38886 0x27121c0c4370ca5) (w 0xe1616580a503ba 0x1db2047c6e9011d 0x143a48773059a 0x13a417381b2859b))) (q (q (w 0x6ce06c844312fe 0x1a720b0c1610709 0x25c06a804303e2 0x10dc34b809f0142) (w 0x1faa0d9c1b3059a 0xd542748549077a 0x1c7439280d90886 0x32424b81b30e56)) (q (w 0x1434558880a8367 0x110c27485490b66 0x5240d9873b03e3 0x162452c41b38192) (w 0x38c40485a902d2 0x1704166c3810862 0x524002816104da 0xb3600282cc82c3)))) (q (q (q (w 0xe1652c844d1459 0x5dc23485271015 0xf94021843b061e 0x5de2a880a10f7e) (w 0x9b4114822d020a 0x17040a48431059a 0x30a0b0c16101a6 0x1c84166c4290b82)) (q (w 0x5da0b0c00502c2 0x8b4082809f01a6 0x1704322826d0452 0x1d820bbc1490ade) (w 0x1b540bb447b807a 0x1c6c00287370852 0x5860d980c902c2 0x170436985010709))) (q (q (w 0x33e07180cf0dc2 0x7e02d80e3003d 0x5de15482bf0fe5 0x111c1de858507fd) (w 0x32426481608367 0x854069809e82c3 0x584125861f0b86 0x27620b0c0c90ade)) (q (w 0xffe28084330abe 0x58400282cd0d71 0x52426481f0859b 0x131e10782288867) (w 0x32416684330d79 0x159452f40c982c2 0xc3c28682a5096a 0xf8c1f387e50f6e))))) (q (q (q (q (w 0xe7c52c41618ade 0x8b40d282ca859b 0x131444f439f84ea 0x13160ec86be896b) (w 0x1cd2264c3e91461 0x28da28dc3b5132a 0x1ee43ad8563063a 0x10dc2b784c3028e)) (q (w 0x24b455f41478dd2 0x30a18ec55d0afa 0x1fc0a380c38852 0x43438f41478192) (w 0xc241a882ea8a4f 0x52c3dc43098616 0x13406a80a28617 0x1c3439d808f0ac3))) (q (q (w 0x33a047c1470186 0x30e00280e302d2 0x14044048a9d10c5 0x30c12b8169070a) (w 0x1db4370843101c6 0x7c2047c005011e 0x10cc04740c38292 0x51e07f830a819f)) (q (w 0x10dc0b0c44302c2 0x33e04780cf04ae 0x1014219825702c1 0x33c39b80d908ae) (w 0x23e002808f0886 0x33e17282e707c1 0xc141ed8a370a35 0x1db421b84c30d2e)))) (q (q (q (w 0x37c3e94161800a 0x95c38685610d3a 0x1d642e0876d02c2 0x23c064807f000a) (w 0x1f941bb847a82c3 0x110c040808707ce 0xb9624b82579376 0x3c173c84d0ced)) (q (w 0x5b414684370d2a 0x3fc0a582e50e06 0x3e21984c103e2 0x58400782570e6d) (w 0x3e0648497000a 0x58600782990701 0x10041b4865714b1 0x29c3d880b7017a))) (q (q (w 0xa6421880ef09de 0x1b8412581da814f 0x20dc31f8840816f 0x120c2a3854d0b66) (w 0x164427887cb021a 0x7fa12bc443000a 0x101422b80d301ae 0x2dc384825714ea)) (q (w 0xa64053876d0886 0x125c00281610ade 0x324040808700fe 0x8940fa40a7801e) (w 0xa6405e81bb0716 0x5861da83e2816f 0x3e00785c3014d 0x1f941bb83bd0cb5)))))) (q (q (q (q (q (w 0x110c1f3816d07c6 0x10cc380845906aa 0x23c0c4844301b2 0x3c38e872b0e36) (w 0x16a405b86ca811f 0xa642e280ef09de 0x1c84053c07f086e 0xc7205bc0050da2)) (q (w 0xa6421b85a9028e 0x170c05b87250886 0x140078721011e 0xfb40d8400f8192) (w 0x143ce408f801e 0x1e5c11f81f0816f 0x23c05b800f097e 0x2612007c00f0ae2))) (q (q (w 0x23e16582c7054e 0x111c05bc3bd07c5 0x32403f86268313 0x3c35c86bd0d5a) (w 0x17ac04841b1800a 0x1312048c6b50ba2 0x126a0ddc105021a 0x11c40841ff81be)) (q (w 0xb2c0ab83910676 0x115c1aa84590552 0x1a2c06d86a503d2 0x51c2e186b303fe) (w 0x1ab435a8497086e 0x1abc0dd84430d86 0x4ec00286b90866 0x1fc26081f10296)))) (q (q (q (w 0x6c400786b10192 0x11e1df83e2801f 0x13c429340918122 0x3264ee85a50f12) (w 0xf7c36c807f0ff9 0x6c6086848282af 0x6ee27884fb0f12 0x8b20ffc07f07b9)) (q (w 0x8fe08686d90dd6 0x182212bc6151225 0x16a42d6858b0a06 0x8b4108894c85cb) (w 0x10dc07082e48617 0x15642b3824285cb 0xed42a688d6863b 0xb9614c82e486ef))) (q (q (w 0xe06102825105ad 0xc221c2c4d710e5 0x1e4ee80070b12 0x3260ab855f0191) (w 0xf6c1c5c2f310c1 0x16b41c8c55f09e2 0x1fc064826d0b52 0x122c4ec40c987be)) (q (w 0x55c419855f0a9e 0x16a20abc10d0852 0x55c13689f90722 0x55e21483df00fe) (w 0xe461ed807f0bf9 0x67e249819f07b5 0xd9c47b80d3133d 0x14c2200c42907d2))))) (q (q (q (q (w 0x1ba417244338c0e 0xa4c128823288f7 0x552241c0fd0202 0x1d5a0aac44f01c6) (w 0x1574117448b87d2 0x27741bf87f90dae 0xbba117c4cb09f6 0x18fc2ee437f86a2)) (q (w 0x83c1088023130a 0x20cc36c822d0aa2 0xb92011c10d12a6 0x322262c73d0dda) (w 0xb92281c70d086e 0x1b9c392451b8da2 0x14c60ef82c88a4f 0xb9638186cd05c9))) (q (q (w 0xf7c03f837707c5 0x43422b840506ef 0x10dc08683768ac3 0x1b9c38d43778886) (w 0xddc373851a8acf 0xb941bb856705ca 0x140c3c442e5898a 0xb96172852705ca)) (q (w 0x259c1bbc0b7104d 0x285c002859108e2 0xd5422b845912fe 0x51c0f844c58886) (w 0x131438841478982 0x3643574147828e 0x51e21b8147098b 0x242011c2c30045)))) (q (q (q (w 0x5dc40b45038c6a 0x57c01d8503017e 0x158406c80231092 0x285c0028147021a) (w 0xdf2011c44312fe 0x6141bb41478096 0x116422b817786aa 0xdf60028591030b)) (q (w 0x140e221897f142e 0x140c06c86e70d61 0x1afa011c2e50046 0x5dc22c451b81b2) (w 0x1d543ca837c82ef 0xb9401184430a36 0xb961828aa68047 0x1e2438680c90a4d))) (q (q (w 0xaa429840238046 0x8e21b80228193 0x27742af83030721 0xa5c26686da86fb) (w 0xa5e3fc84fb0526 0xdf414b829f0e35 0xa5e01184370ff2 0xb2c1c781dd0a81)) (q (w 0xe84345453188b2 0x159e0fc868a8ac3 0x15042b386ad030d 0x14c406c80db0ac2) (w 0xc2422185b30a1a 0x15f42af84fb0722 0x1fe413689dd0b12 0x14c406c86b0830f))))))))) (q (q (q (q (q (q (q (q (w 0x15f427d85b30a1a 0x110c3fc826d13ba 0xa5c21b86e7030e 0x7e40d041878046) (w 0x149c1be8022852f 0x562011c437030e 0x20ca0a1c15f0286 0xa7c0fd41878f7e)) (q (w 0xdf64d686d083f7 0xe4622888470045 0x21b438980d902ed 0x164400287050722) (w 0x19ea0bbc6af115e 0x140c2439181be 0x16444ba87410886 0x61622880230b86))) (q (q (w 0x7ec38d80991169 0x9b417341fb886e 0x35c34a81fb030e 0x1acc21b818501a6) (w 0x8c2e1873d0886 0x1b620c3c17708a2 0x7ee08688330616 0xad2173c04b1145)) (q (w 0x36c32d430b8622 0x164448b845708aa 0x1e3a293c187000a 0x1204084854708e2) (w 0x12061ae897106b2 0x97e22b825f08a9 0x149e4bf80cf0a4d 0x149a298c1e90ebd)))) (q (q (q (w 0x15861118527816e 0x10dc04c829f1169 0x1b04287830a8acf 0x34c06c8567001e) (w 0xc2e0c385270ac2 0x1ac41ab835310c1 0x364240856708aa 0xc2c19a835501a6)) (q (w 0x5de2218177030e 0x2da185c4430445 0x164422b89170886 0x3641858443000a) (w 0x61c3ca87550d7e 0x146c1aa40b782ee 0x5dc0c38443016e 0x11442e18022816f))) (q (q (w 0x16cc0e5851282ef 0xcd62e88638830f 0x1d42d580b100ed 0xec4246855d146e) (w 0x1b5427d8075899a 0x35c34a84370606 0x34c05b81770d66 0x88c48b40b1830a)) (q (w 0x33c1aa80050b22 0x8b435840cf92fe 0x1fc1368231014a 0x157451b80430b56) (w 0x794246832d020a 0xf841878303099a 0x101427d80cf077a 0x2dc22c838f08ae))))) (q (q (q (q (w 0xc0c03a40cf8886 0x1a2c35680d309f6 0x2dc06c843701b6 0x28ba03ac0b1019e) (w 0x239400340b18b86 0x2c429e838f0706 0x13ec26785c3040a 0x21c04085de800f)) (q (w 0x10cc411802c816f 0x1c2e1820509b6 0x116422b838f080a 0x1acc22186ad043a) (w 0x1d0c344400780ea 0x33e03a802d8d62 0x33c00380d30de9 0x1d40a787e10d66))) (q (q (w 0xc0c19640078d5a 0x1ad41bb40cf89aa 0x88c1aa845708b2 0x110c36180050b22) (w 0x89c010809082ef 0x209418982bf0452 0x1ac436087bf07ce 0x1c0bb8005001e)) (q (w 0x1e03a865d0886 0xe02010c8a30bb9 0x24614985f30b86 0x204a0bbc4d51069) (w 0x616069824b0532 0x19da111c0d30315 0x10dc111849b012e 0x1d40c286d50d2a)))) (q (q (q (w 0x140c06b80d901a6 0x28dc2464007800e 0x61600982ee80eb 0x28dc2d5807f0b05) (w 0x55c35f42238aba 0x1b9a0abc5c10d5e 0x58420042318b82 0xd4e21488eb0876)) (q (w 0x16d20abc1570d61 0x15f42ed82a90a22 0x9d427c87af0cea 0xd6c0fd826d04de) (w 0x1b7c09f81bb12c6 0x142c88471021a 0x88a0ddc0070f1a 0x7942468105086e))) (q (q (w 0x1e2427d8303099a 0x1d6438687250376 0x1d2011c0070046 0x1d627d8303099a) (w 0x1d42b380d30145 0x6ee00386bd0132 0x26406f80750acd 0x1c340dd804d0d3a)) (q (w 0x8c21b80070d7a 0x67a011c0070f16 0x3a43814075836a 0xc0c26687c4833f) (w 0xd4c0ab41b589f6 0x10a41ff41578b82 0x118c53c41bb87d2 0x6d4373815686ef)))))) (q (q (q (q (q (w 0x8c2e083e9075a 0x1cec3ac847a8047 0x1c35e4157800e 0xeb42f88376836b) (w 0x10a42e081bb07d2 0x20404f41b5836a 0xe641d280128377 0xe064ca832c86ef)) (q (w 0xc141da83c106ee 0x154182809707b6 0x10dc003869709b6 0xe0c2e083528707) (w 0xf9a011c1b50046 0x3c01141b58626 0x414298869c86a7 0x3c2b3895701be))) (q (q (w 0x1c011870d0d7a 0x19741a9400782ae 0x1e1a98231000e 0x1e00387df0045) (w 0x13ba011c1b10f29 0x145447d415789f6 0x8c62e68a268363 0x1e4a1a9c8390795)) (q (w 0x106c23243838b8e 0x173401f43ff889a 0x15542ad826a807f 0x1cdc00387388803) (w 0x118e00287228867 0x14339447b8e42 0x120600886e5000e 0x17142c4841d1411)))) (q (q (q (w 0x258c27884ee883b 0x73a24dc771021a 0x1c820e7c215048a 0x126c3b744cf800e) (w 0x133c00782150e12 0x1c2e28157039e 0x73e00386e082af 0x55e0e780ef02ad)) (q (w 0x4ac112862d05ad 0x9144b782930b8a 0x1e7c0cac591032a 0xf7a0e7c5c5048a) (w 0x1c8c385877d014e 0x1b943b585c50852 0x1daa053c157039e 0x10a4245421582ae))) (q (q (w 0x1d216bc5c5089e 0x16944fc855d0abe 0xb5c18486290a0a 0x73c05382150852) (w 0x1d60ab841d0b8a 0x55c053c6e50305 0x18942da407580ea 0x1d400280a682af)) (q (w 0x22c49d8722814f 0x5c20c1c00500fe 0x3c400c869b01a6 0x1b942e28245032a) (w 0x1aec0c180a70e16 0x27a00cc075000a 0x1d400286bb0306 0x7d42d0869a81e3))))) (q (q (q (q (w 0x141c11284310532 0x1c2c372868f0efa 0x13c407880d30e46 0x1aec0c1801909de) (w 0x171403a80a7000a 0x18a40028a588033 0x9e413889ec80eb 0xec4101807a814f)) (q (w 0x3c613d810680f7 0x21b41aa84090681 0x18542bf898b0886 0xf4251410781b2) (w 0x1ce20b8c0a30076 0x12e424841838006 0xd7c41d8672832b 0x85c12482430296))) (q (q (w 0xa8a0a5c56d0dc2 0x3a401f41cf81aa 0x152c16c8494807f 0x9dc1168229020a) (w 0x14003876c83eb 0x3fc08184b0842b 0x1c8c003847a8547 0xc262e38a2485af)) (q (w 0x5621efc4cb143d 0x42608489630352 0x1fea20ec35d153d 0xeec1e5442986ea) (w 0x3f426688348917 0x109c46241038206 0x1b44149837c8937 0x3f40808a7286fb)))) (q (q (q (w 0x13be4df86d0899f 0x127a27cc0030ec9 0xbe2281c4a11382 0x9dc27745058c86) (w 0x13be07e810104da 0x1052233c41b08cd 0x198404585078312 0x109c20d83508a27)) (q (w 0x149e01d80a08a37 0x20e04180890bb9 0xf52044c4051341 0x2042ea453187da) (w 0x157e3e088328a7b 0x4da25ac56b0969 0x1f3a244c0370912 0x4da2b0c3031486))) (q (q (w 0xd61ea80350606 0x1224268860107b9 0x134601b86648913 0xd424483031485) (w 0x27c201ac4d1026e 0x4de2b6824d0b92 0x122626584fd0919 0x159e21a84230025)) (q (w 0x15f60d781a90595 0x177430c804503d5 0xb1c0e186130c16 0x98c05e41eb8596) (w 0x11d40ca40b5816a 0x98e21183d6832b 0x8b226fc42b09bd 0x1c820d2c1a7034a))))))) (q (q (q (q (q (q (w 0x118c39841a780fa 0x160e2dd838488c7 0x118c39085a58ada 0xe9c42144638e62) (w 0x69c39143a7873a 0xa1416d41a787d6 0xa5428b82ae8b53 0x7dc1424295850a)) (q (w 0x99c070847388e6 0x93439785c90da2 0x1f438042678e5e 0x16ce1d289e080fb) (w 0x16fe0fb86070c59 0x2922e2c4fd0441 0x49c0bb45d181ae 0x175627f822082ef))) (q (q (w 0xdaa2dfc5c30b7d 0x17c618085eb80c2 0x17ce1d884db1455 0x1f8a0c3c1870b6d) (w 0x20ac12c8599041a 0x364106c57f0f66 0x6042c388a88bfb 0x17f422b46018afe)) (q (w 0x1fec13c82aa8bfb 0x16dc3f181cb0b0e 0x161e32786330afe 0x2142303c5cd0935) (w 0x21c29e46098846 0x7600e82f88a7b 0x18663b380070e91 0x12ec23a85ed0d01)))) (q (q (q (w 0x18b640786968c4f 0xbb2319c0030ed9 0x12bc25680ff0bda 0x13e2257c4750ade) (w 0xbac246851f051e 0x12bc23a86730d0a 0xa8a27cc4750bda 0x13e437286e112e6)) (q (w 0xfa431642a38ade 0x13ec29086270652 0xc0c1768685091a 0x40c257850d0bda) (w 0xa8e25d84750546 0x894141812b121d 0x1ae400286ba895f 0x1c24002870a8977))) (q (q (w 0x1cbc001872289f3 0x1ddc00287848a3f 0xdae0db836a8c4f 0x7141bd83f51079) (w 0x249416285b70b6a 0x15fc4e7835d0b22 0xf622dbc2771056 0x164013836f0ac6)) (q (w 0xca419783b10a46 0x1752197c3ed0982 0xbf452043d98606 0x7be12c81ee8a47) (w 0x166c0f0835d0fb9 0x16741fa857f1056 0x1fb43d9837b0afe 0x13ec266848e83c3))))) (q (q (q (q (w 0x17561258a8684b3 0x9e416281a90b35 0x1ecc0e587e28c5b 0x106c21387068397) (w 0x191605480d08c6b 0x6c2048c4830121 0x13342d941b1896e 0x12de1e086088907)) (q (w 0xd2158c2b1095d 0x13840f7403587da 0x95e271825683df 0x161a257c0810dc5) (w 0x13c451e458792fe 0xbcc1e3827d050e 0x92c0ba43c784ee 0xdac12d4175840a))) (q (q (w 0xbfc2e2436b89fa 0x107c226872c8b67 0x182613c81e68b8b 0xe32329c82106c1) (w 0x111c0c3438d873a 0xe7633e86830682 0x16062c083f50b39 0x19763be80050edd)) (q (w 0x47a332c5c71139 0x1cda08fc4dd07da 0x13763a281838306 0x1dc233dc3b31361) (w 0x19f63bf8005000e 0xdc61b983710fc5 0xdce38c80070e11 0xaa233c44d08cd)))) (q (q (q (w 0x3ea349c32906c6 0x11441c183ef0ada 0x1a7e2158a0c81f7 0x1a9610b82470ea5) (w 0x1f3a055c0ab0805 0x1aa2201c3c10836 0x172433146cb81ae 0x2602a80088cc7)) (q (w 0x1eb203dc05d00f5 0x1b4e07d86d18006 0xd7a36cc12702f9 0x29fc3c946db83a6) (w 0xf0440246d38da6 0x68417a821b0b1a 0x1bfc2b7875b0cae 0x86e2d983d908ea))) (q (q (w 0x86c3bc86d10f0d 0x108c07542f58ae2 0x250404186468b1b 0x36438e872b12b2) (w 0x1b4c4af83b70796 0x11ee391847b0e42 0x191e0f182790595 0x6f60de83690a15)) (q (w 0xda627a8929105d 0x1b4622184090419 0x1582371c4430395 0x15861f4842b141a) (w 0x11ea375c6211165 0x216a23dc3c5081e 0x11ec39246ed880a 0x99c38d83ef0fa2)))))) (q (q (q (q (q (w 0x69c3fb46f58ae2 0xa5e1018296834f 0x210a37ec0e31195 0x38c2e286fd13aa) (w 0x69c38086f5075a 0x69e35884630b8e 0xd629880350515 0x158c52180291069)) (q (w 0x103c1db83c88517 0x193c27587b28793 0x1cac43684091316 0x6ac22187bd0e3a) (w 0x69c39280d90afe 0x118c2b882670e36 0x1e9c01a45318e46 0x1c8c22180d90606))) (q (q (w 0x1c8429887270996 0x1c6c3fb870108f6 0x1c94231857104ce 0x1f201ac6b1034e) (w 0x99c38d86b108f6 0x1f440d3872508c6 0xd601a87230ae2 0x161c03ec57d105d)) (q (w 0x115c1aa81070812 0x3644bc86e31316 0x1672083c4430afe 0x69e2bf885b03de) (w 0x110c0f7c92107cd 0x20f4007873104cf 0x1ecc0d384090822 0x110c083880f0dc6)))) (q (q (q (w 0x1cc424b871d0e56 0x3a41b341a7801e 0x7bc39843678b9a 0xf520f7c449001e) (w 0xf941f48305076a 0x1c8439a830f0d6e 0x130c01a872f0006 0x2ac1d384de88c7)) (q (w 0x118c2ae856301c6 0x1c9c0d5878f0876 0x1cbc001872103de 0x15fc24b871b006a) (w 0x118a1d3c00f0e62 0xe9e01f83a708ea 0x1c9400183670e41 0x21ea231c0350e5e))) (q (q (w 0x6ac3c7447b80ba 0x158423287270876 0xeb41f4857f01c6 0xe9c231871b0982) (w 0x1c840078731092e 0x7bc01a872f0006 0xc390842b0e4a 0x69c01a872f0e4a)) (q (w 0x147a0d3c6b10e46 0x38c26f4035806a 0xe9e1f4869e83df 0xd601a87210d6e) (w 0x1c7439581070d61 0x1c9416b87310e46 0xd5c2cc4107806a 0x33a231c41108aa))))) (q (q (q (q (w 0x13a067c3b100ae 0x5c35b404f8b86 0xf842a487c68a3f 0x147c2ef84d30682) (w 0x1c7439581b5008e 0x102420881a70e52 0x69e22182d70e62 0x118c2ce86d10b0d)) (q (w 0x1c7439583710afe 0x115416b8731020e 0x41e39181a70886 0x1c920d3c0550db1) (w 0x1aaa01ac107006a 0x81414985bf0326 0x64e3fc8844820f 0x24a16bc35910f1))) (q (q (w 0x2b403b40938c56 0x2b603280df01a2 0xd6600380030edd 0xd2284c4230a11) (w 0x1b4c3bc451f8522 0x41c16f45318f0e 0x25c3e441078526 0x11cc2e483fc8a93)) (q (w 0x15b430f43fd8b92 0x69430b43fd87fa 0xff612683fc834b 0xff214ac2cf0529) (w 0x113405542cf81c2 0xff61ad89c28157 0x10142cb838b07b9 0x11ce21387f48717)))) (q (q (q (w 0x21f22b0c2450069 0x130414a457d8422 0x258c03f8771017a 0x1c243b7810d0d1e) (w 0x1c2c347877c852b 0x173414a80030116 0x17c41b584f101de 0xeb4125842f00c2)) (q (w 0x87400c83010022 0x1aea030c01102f2 0xc0635c82958006 0x18401a824502f1) (w 0xd9a030c0110602 0x18603085bf884e 0x22022f8c85b0d91 0x142a30bc76b1502))) (q (q (w 0x136c2208009034e 0x173400c824b040a 0xee416b87828013 0x185c1e583cf08ee) (w 0xdb42278231080a 0x1dac04585c50026 0xee600b85cd0f02 0x22ec35580690c89)) (q (w 0x13c413689fb0a76 0x8c4202885b0b3a 0x17342e28013089e 0x3a42bf8011075a) (w 0xbe42be833480d3 0x1b7c238813f05ae 0x1334260876f0ee2 0xee4001870900d2)))))))) (q (q (q (q (q (q (q (w 0xacc0748595006a 0xc042bf8a530012 0x5c03083a70a62 0xeb42e680190022) (w 0x1861798a3c8013 0xf3c2ec84cd09e2 0x8c4202861710b6 0xc0458629089e)) (q (w 0xfc2ca80350ce6 0x171400c853101d2 0x1b9201fc3ad0b9a 0xfc034c6e10006) (w 0xc52c403f8602 0x240401f42318c52 0xfa4239403f8012 0x1dfc001877085f3))) (q (q (w 0x16fc0348344866b 0x20c2004c009007e 0x245401a403f84da 0x244149819280d3) (w 0x8b2048c5c3048a 0x64e13d882f035a 0xd5c1ca885309ed 0x1aac20085368527)) (q (w 0x34c16a835783ee 0x14d40d7829308b6 0x26b403f82b110b6 0x11dc151826d129e) (w 0x914457800d0b3a 0x6be22284430afe 0x814035c0e100d5 0xd20d7c1af0527)))) (q (q (q (w 0xd5c03543958526 0x26bc1abc2b30522 0xd412283b98546 0x83437b83568803) (w 0x9aa106c2bb006a 0x91403586ab12d6 0xa0c035c2b3042e 0x8342b781d30eea)) (q (w 0x6bc1ca82b30802 0x6be01a8217048a 0x245414886e100d5 0xee40d7840f006a) (w 0x1ae01a8293048a 0x6be1eb84d105dd 0xd403589150a61 0xd448a830080d7))) (q (q (w 0x1ecc20b882a841b 0x1ae035820c8507 0x1a5c10b82451415 0xa4620280ea841b) (w 0x24035820d0069 0x41c057809080d7 0x1ac1be85c31276 0x245a035c035048a)) (q (w 0x8543bd409186aa 0x3842f7804e815f 0xd643be404f8566 0x120414c804e820f) (w 0x10f41ad801c809f 0xd6c4a6420d92c6 0x5ae208816a848b 0x110c371806d0f65))))) (q (q (q (q (w 0xa6613787ba8527 0x23e064833b011d 0x86e25c821b0a61 0x93c16885250641) (w 0xc1c17542d188ea 0x27cc278817e8643 0xc8615180350642 0x2acc19081030dc1)) (q (w 0x54a190c2a3006a 0xc8435d84750972 0x29b419141538436 0x29720a9c2a302a6) (w 0x203c39c421b85a2 0x4dc10d83230e8e 0x11d41b7850d0546 0x273a0a9c1530972))) (q (q (w 0x3ec3c942d18a96 0xc86002877a81f7 0x1cea191c2a30645 0x6c20bfc03502fe) (w 0x107c32280130712 0x2d20d8c46108ba 0x5fc15b81b101c6 0x3f40db80330342)) (q (w 0xf7c24484f109fe 0xa8c2b589f3032a 0x11d425c875b026e 0x1f6205ac32301f6) (w 0x1db42b8877b0fde 0x2d417983ed07de 0xd3a05ac2a3006a 0xd439d847505b2)))) (q (q (q (w 0xdc34b417f8546 0x5fc27f848d091e 0xc8c07d84750afe 0x2d418481370972) (w 0x86c53b40b582a6 0x1fc1c540b5816a 0x4de08688b90d1e 0x18520a9c24d0d65)) (q (w 0xb44114417f84f2 0x8fc202855e832b 0x3600680348363 0x1af41c180d510cd) (w 0x1af210dc3850b06 0x143698277039e 0x1a740f4821b0eda 0x1af210dc56b0762))) (q (q (w 0x1436982770336 0x1e24086877b0eda 0xc1442b419b816a 0x73c34e423f8d2e) (w 0x1af41c18277047e 0x66c1c2858307da 0x1dec25f856b0436 0x66c167873a8337)) (q (w 0x1af41fd85a68337 0x44c3b6869d043a 0x1c341278149096a 0x198c39d41138336) (w 0x44e0cd870d0226 0x1ba434b86db1121 0x44c01a8249042e 0x10bc20f80128227)))))) (q (q (q (q (q (w 0x44c2e385388337 0x2acc53f87388227 0x1dac17b88a48437 0xe14298800f0976) (w 0xa3c01a81130ad6 0x1daa11fc9eb097e 0x15ac4528ab3070a 0xd411f89eb0226)) (q (w 0xb4635d84bf051e 0x9dc3eb840f050d 0x1abc35f8153021a 0xd408980b50ae2) (w 0x289407984bf051e 0x95a0a9c23f13d6 0x203c0d583c31316 0x15fc06c80c9021a))) (q (q (w 0xe143b742d9806a 0x125c2b887d505b2 0x54c10d80b50ad6 0x27ac126823f05a2) (w 0x44c1478035144a 0xe1438442d1897e 0x54c10d80f30ad6 0xd44f5824d047e)) (q (w 0xb4425f8113051e 0x92444d803481e7 0x44c25f856b0af2 0x1cdc39c85bb0e8e) (w 0x1b6a0a9c0f30b92 0x19dc01a8891042e 0x1d1c08986d50436 0x15cc07985c90b76)))) (q (q (q (w 0x3cc2e4873702a6 0x158c32b856682a7 0x19dc11fc549141a 0x3cc2e4815307da) (w 0x3cc2e486b30ad6 0x93604a867282a7 0x26e453f80950d09 0x110c467814a85a3)) (q (w 0x12d429882d10ed6 0x3cc2dd81130492 0x17744a081ea8297 0x13ac04f80870102) (w 0x3640d58173054e 0x1ae43b987490ede 0x9dc07c82770afe 0x44c05a85310afe))) (q (q (w 0xd40a980f30b76 0x8fc34240b58296 0x3e605a856b07da 0x44c07c84bf03e1) (w 0xcbc18282ea81f3 0x3cc07c80ff094e 0x12fc05a889f049e 0x1db205ac1130ad6)) (q (w 0xf0413140f38642 0x44e42589ce81f3 0x52e1d183970309 0x1ce20a9c01306fd) (w 0xd20c2c737000a 0xfb43b541eb86be 0x98e559876a847f 0x21613d80850b35))))) (q (q (q (q (w 0x27ea129c2530069 0x207c0e8818f0a16 0xae1d6802b06c2 0x1472168c5bd0ae9) (w 0x35c34a85f30316 0xa5c4a4418b81a6 0xc261d9869085b3 0x722132c2650b1d)) (q (w 0x67c233860713aa 0x22401a419f8576 0xc8641d80348113 0x2a0a191c0030e11) (w 0xfa40cf432f89fe 0x173438580030e12 0xf0a0cfc2cf0e2e 0x177c0358601022a))) (q (q (w 0x18c433a81b50556 0x188c3108341107a 0x11c15d87130e0a 0x110c2bf84630f66) (w 0xc1b986e3101e 0xa4a1a7c2cf0e2e 0x6cc53d882b04ba 0x15fc1a786d10812)) (q (w 0xaec389800306e6 0x6ce38582cf0e2e 0x9760cf870d06da 0x1c5c149c0030e15) (w 0x1aba1abc2cf069f 0x8241c8435981ae 0xe9435780d70d22 0x19ba1afc19f0e1a)))) (q (q (q (w 0xd7c0e48509012e 0x3841ab870904ba 0xec41ac869084bb 0x166c0fb84f10a7e) (w 0x130412e826d050a 0x262c3f187110a1a 0x15fc36684450f8e 0x1c340d9819f0e1a)) (q (w 0xdcc385419f833e 0x11920cfc357033e 0x100c1f487cf0296 0x6ce14987088297) (w 0xdca03ec07d09d5 0xc8c38b41f78006 0x1c0a12ec3ef07d2 0xc8e0cf8293898a))) (q (q (w 0x206204cc0990069 0x2834337435984ee 0xdbe204845686bf 0x1c2420283ed06bd) (w 0xa4a1afc719081e 0x22bc22b4293859e 0xd2149c35f0526 0x1c3b9435f9122)) (q (w 0x1dc14643738f52 0x171452c880900be 0x1b841d985c102d2 0xb32073c43101ce) (w 0xa6c01a42cd8752 0x8ce11980348537 0xd211bc2370069 0x8d401a41298252))))))) (q (q (q (q (q (w 0x9261248034846b 0xd211cc2390069 0x26c01a4095812a 0x94612880348137) (w 0xd2091c1230069 0x85c01a4247848e 0x86610c8034842f 0xd2144c2890069)) (q (w 0x4ac01a4125824a 0x4be09780348257 0x4ca098c21d0261 0xa7c01a4133843a) (w 0xdf64068034853f 0x22121bfc8970069 0x222c01a4383843a 0xe2e42c80348713))) (q (q (w 0xd21c8c87f0069 0xa3c01a439591fa 0xe5e46c8034851f 0xd21d1c8930069) (w 0x1be401a43a991d2 0xf5e49f80348773 0xd21efc9030069 0x1b3c01a43fb8cce)) (q (w 0x100e3b480348803 0xd220bc21d0dad 0x187401a44419366 0x11763ff8034888b) (w 0xd2230c6e70069 0x1eac01a44658e86 0x12262f3803488e7 0xd2031c0630069)))) (q (q (q (w 0x57401a44a78fe2 0x12d62f6803482bb 0x3a25cc4cf0069 0x8740db400f843a) (w 0xac61588034836f 0xd21b5c21d06d5 0x87414542a38546 0xa2e3528034843b)) (q (w 0xd2172c2e50069 0x154444a4035849a 0x2d43b8424d879a 0x9411644bf8eee) (w 0x21c1504025811a 0x8641448238811b 0x5fe138817e8543 0x1072262c82b0d91))) (q (q (w 0x133e415882f0b02 0x15fc3d9862d13d9 0x104420488fe89a3 0x15fc2ce859b0f8e) (w 0x10ce00c84328a17 0x10cc3bd451d842a 0x243c944338f0e 0x10ce219851d0e8e)) (q (w 0x14c228ec0050da5 0x10cc0278525878a 0x10cc1e28525030a 0x106c3f441858552) (w 0x156c11b441b884e 0xbfc27e8a28884f 0x10ce13685d285ff 0xa0229bc1b90261))))) (q (q (q (q (w 0x9dc0d8428184ee 0x13de1ae84f68a73 0x12522a4c98b0ff5 0xcca26ac4d5024a) (w 0x22322a5c4cd06ee 0x103c1ac8277078e 0x37408684f6878f 0x12a20c0c1810786)) (q (w 0x17cc2a1869b071e 0x1bc2a144a989b6 0x87450e446b88d6 0x9e1818055004e) (w 0x40c1ea85f705dd 0x40c17743d58606 0x5406b882c89ef 0x1a2434b83290762))) (q (q (w 0x13dc50e807f05da 0xf5421584050206 0x152a2a1c303099a 0xf542118543004e) (w 0xd22013c4cd0606 0x3e42b18153096a 0x40c04c8829143a 0x1a6a013c027099a)) (q (w 0x1aea07cc0d70c76 0x163207cc0f90c76 0xf5653c83c10132 0x27a207cc0f908b5) (w 0x35c4c485438132 0x1bc21eac30307aa 0x1f1c37181930b0e 0x1044075807f0afe)))) (w 0x1aa40da83f30782 0x1a8c34d86a11312 0xf54529845301ae 0x54b880a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,16979255381),(3,16980287575),(4,15101075577),(6,8412152194057900466201),(7,139103723774005),(9,119860593524869),(10,9664757776),(12,16980385985),(14,1459212463857246217),(15,1013395138041413765),(16,1002751381052680664796064972806),(17,8412201745201760739369),(18,46733271146501),(19,15369699541),(21,5192920850440811527055868610379980),(22,117109330182168),(24,7382507579),(26,116558232453172),(28,7231862348606625349765),(31,15906349181),(34,17593863905287),(35,6308945939),(39,2072769),(48,1062977070776754213),(49,8449491592452351623220),(52,14295769140),(53,12953002036),(54,3910998008641085620268),(58,1139530566720929996),(59,936844940499099788),(61,95118494408840),(62,122106119944513272890753056),(65,14942245541958624911366),(66,563017027187785773),(68,959382182504931380),(70,238718270792998917),(71,14905446628855503986720),(72,20605184110272963916698432820180697120),(73,207993875794613579707081441286),(74,10000310324),(76,14295408692),(77,117107988668468),(83,2535563672459985595237813312790574),(85,137454054760658),(86,8191291221915823628433),(87,16980377696),(88,9335115478366401601705),(90,2040039),(91,15089733919008555704326),(93,1004423675800354956),(95,454892702778335252),(96,1013431976714739857),(97,1044962118485155927),(98,557139514502124644365111459973),(100,35737282355232),(102,454899300049461268),(103,1031441425945141393),(110,68726724976693),(115,1139534415011127380),(117,1031445275242807444),(120,562979093835259945),(121,139103255036000),(122,436884902009765913),(123,136904768659640),(124,79171347513424),(125,138555176222816),(129,15369674915),(131,139103522725988),(132,463926289976598566),(137,4612172462716843630628),(139,10773132750418941878293),(140,262473513614020486333089488900),(141,10773348927599370608644),(142,1117016417478754424),(143,16711852201),(144,125907236135081),(145,92919806599220),(146,125905424130100),(148,101166680678452),(149,125905692565556),(150,8707908163811694452869),(151,125905155432500),(152,774711505958502453),(153,1026915284316102709),(154,1026915284316102788),(155,534854476883351220476549963817),(156,16711950505),(159,463926292795170823),(160,32038674249289998237229062),(161,10847144908894574551076),(163,3726535061606871801861),(165,69219305207690767400976544),(166,126455515512999),(168,9150598490336890331256),(169,119860929085644),(170,139103322210511),(171,60480052248614),(174,101166009712692),(176,14160740439),(178,1013430876934627488),(179,1117016417612955768),(180,1139534415548506272),(181,309518561313305554164122075180),(182,53329065615377),(184,463924639836610567),(185,4612122903329531928601),(186,1044941227764793508),(187,1031448573777354885),(188,123708011643042),(191,15089999660526313381934),(192,13429792686745225437225),(193,116561118437440),(194,558512880690389039),(195,1648384540672770126),(196,745559),(197,5192866373219662924496324526350361),(198,1806001728584532012),(201,68723033874452),(202,4612172442925298786324),(205,123709890871429),(206,4058707082415199346758),(207,12953387048),(208,102266259734690),(210,262462633281675482617090310160),(211,8560320675682782093445),(213,563017030409134125),(215,8117540287060777386132),(216,65289853135170858488602665),(217,116559507824680),(218,56631157776391),(219,92370050850869),(221,29139205824531),(222,138554371768461),(227,8388993063),(228,981897982156013608),(229,8389378095),(231,292766963879583761),(233,127005942497455),(234,1153058410315161825),(235,1108016912322150575),(236,127008962683044),(237,9445602263833815359650),(240,37782843032104238372601916),(242,139103590449316),(243,292766964148019217),(245,103915527094324),(246,549493036112060435),(247,123709958037712),(248,1044962118283829335),(250,70126147029208501911461908),(251,756672915240050728),(253,30528476340580330452099078),(254,102266461036706),(255,990910679573102613),(262,11953954086056383250441),(265,56630687973455),(266,139103254085719),(267,1466420),(268,12550823988),(269,7084112727589907767321),(270,574473397090852727758504665141),(271,563003285574426656),(272,129757876101316),(273,626468994877572400713564594212),(274,106115691282594),(279,9445872513349582553256),(280,981901280825409657),(281,846777896962129972),(282,846777896961998900),(283,828760198978109492),(284,846774597487591476),(285,67074571862063),(287,136903760986196),(290,4021768548371941965830),(291,12416524340),(292,16711622708),(294,3136252766444759228436),(296,106115288604724),(297,136901614182452),(298,136904298971296),(299,4095636594410358423596),(300,139103590695076),(301,15369609380),(302,1013429224444977192),(303,101553347939368098071150657),(304,1842007436194955310),(305,64077680562490220864774169),(306,138555311210685),(307,68725987008591),(308,138555311210687),(309,1126004373065261234),(318,563009333223759925),(319,5704802357),(320,8154420194583614300213),(321,58337459990946486531375196),(322,106115557081250),(323,563000534983155748),(324,12685107252),(325,92918665748532),(326,139100905914530),(327,140754200363060),(328,1031441426750275677),(329,1135044006570106920),(330,8120868888),(331,102266460979345),(332,382841706414252057),(333,12684992564),(334,1117007068609519736),(335,16980090932),(336,102815344263220),(337,15504023604),(342,1044961571884269704),(343,77380550686333686760472748),(344,1031430430359044148),(346,60480052568134),(347,12819202210),(358,8302016734450324480084),(359,2040001),(360,9335174032859749687512),(363,68727664648261),(364,62871005538427247334113413),(368,1081411),(370,990909030103818292),(371,238713322386694149),(372,9335115471767988977758),(373,13221773444),(374,13355991172),(375,14161297540),(376,1859716),(378,9298203975272125923449),(379,436895897461628953),(380,123709353992340),(381,1459221259950268420),(383,15369781453),(384,14228070424),(388,1013424826398081040),(389,53332153065504),(390,1026937276964839556),(394,1468220762757849094),(395,1468229558850871302),(397,15436726471),(398,116011228922022),(400,846777896961876020),(401,92365486620705),(405,1040455223477846212),(407,574473699912589936473717194925),(410,126458065264742),(411,46732801212441),(413,14905446628856040955950),(415,119688268305299409180672066),(416,15053020595190753755202),(418,13758644356),(419,32947139744644019507281964),(420,13892862084),(421,454917444138770437),(422,14698168452),(423,136350716829736),(424,119860593524899),(425,414377898989232148),(426,53332622811168),(427,106114147065896),(428,563000535318700052),(431,136901815214132),(432,77380550686333686760734924),(435,123709823819969),(436,68726255534125),(437,69219120677191388044263477),(439,563003286044237856),(440,8389271631),(441,68176902283348),(443,14631444613),(444,33551491928950896100589612),(446,139100570157108),(447,136901815468084),(448,8560226106684992053330),(449,475419754582110236312508629017),(450,140754200477909),(452,864795043981426740),(453,139100570034228),(454,8781663611061588770958),(456,136900204724276),(457,563003284902903825),(458,135802303586356),(459,846777894210412596),(461,8043699247229109936261),(462,123314344769850798227685442),(463,292763115857379348),(465,828760199582089268),(467,15101239429),(468,8449437545956878884916),(469,923334691372802184),(476,68915560921586090655162420),(481,68723436593188),(483,70126146709437536547643445),(484,563003285574426692),(490,4645216557236418966255743378292769),(491,103365100077108),(492,127008962683053),(495,869298093987987508),(508,441403896880578610),(509,7859141735599918301236),(510,490947339595644932),(511,8302021240249244057760),(512,557139516457641663908730273844),(513,1031425481684066356),(515,105561505751093),(523,9335174023513095077941),(525,8302030245798761463872),(526,269902968640626434002379194434),(530,302088502893881115386365616172),(531,1112490274037334068),(532,2150170653798176453410861072367660),(537,106115221553213),(540,140754200363224),(542,56631627382820),(544,103365435621428),(546,139103590686772),(558,140754468692020),(560,140754468642868),(561,563017030140936269),(562,117109330845748),(563,9445746396066469290144),(565,5192886188119527041940888235417737),(569,139104999972916),(572,2535563671855448907461402672087084),(573,936843840987472014),(574,136345281011736),(576,2072739),(577,140752857964720),(580,9999646744),(581,50583239294995),(588,95669055668379),(589,9445746394417000456352),(594,495452588557590569),(595,1112492474402766900),(596,633897237694396846799657287705),(597,22542136057873),(599,29139474259987),(601,1108013067185807526),(602,1044961022799028276),(603,137453853434069),(604,117110337724468),(605,16980279320),(607,116556286443604),(610,138544639606808),(611,32989308690452),(612,1031448024491663508),(615,309517049897767606699468275772),(616,2535563670041728082602387122372654),(617,262474421489161483201370275844),(618,1062975419295539252),(622,136353670496320),(623,1013431976244936864),(627,722987208486467894123423760388),(628,6510272594),(629,1819512527936544812),(630,574473699137772625689243287697),(631,959356339216719933),(635,125908377297028),(636,139102449369128),(641,12027772588649064611918),(642,1837514832556367876),(643,12839366271999205343308),(644,986405429000274068),(645,309517050156044548875559075884),(649,1002760449472315026431040233493),(652,1153049061848645807),(653,1013431426489106595),(654,8322211925),(655,12953559092),(657,1044953875101622408),(658,16912449621),(659,21442154627079),(664,16913170556),(666,436871705521192977),(667,1067445481737584693),(668,65289853135170858824146985),(670,14499438108649850052614),(673,990912328840544308),(676,20272877111325525395355467232955432992),(677,2810206992845897821901638190140521510154280985),(687,4612140932571314167849),(688,12953526324),(691,121510330744965),(701,16711950520),(705,139104933036245),(707,37782400256209871622914109),(710,1031444725486993556),(711,138555311210682),(719,130300517253180),(720,22541666254865),(721,16980582625),(722,16980582613),(724,77378373754329416970027168),(727,1139547607807819828),(729,15504023757),(731,4612145421877625995317),(738,140752589643984),(741,15503843494),(744,436862909092601864),(746,1107991623152033961),(747,1787965337157812228),(749,1751958533056086060),(750,1823994134176776196),(751,1842008532686258180),(752,2150168177918171692144604718940204),(753,124809201172684),(756,7674633752568625463432),(757,8707854109071898083461),(760,138545713610776),(762,1013431426019229760),(765,3252517),(766,37782843009601635210395673),(770,3252519),(772,562985690569318417),(773,1769972931565568044),(774,1787960941393371154),(775,1783483730447679532),(776,120897083408414749952999442),(777,1819512527466643500),(778,1842030525603495980),(780,68175560081475),(781,32040297616812779986280454),(784,14352044320389790793794),(786,67627347927078),(787,139104865648760),(788,119860593524822),(791,68726255427661),(793,1008922872884494423),(794,9150598491986426708088),(795,56631426015279),(797,53332488675408),(798,3252549),(799,391858250309730311),(800,3318085),(802,999903583431557262),(803,562985690569449504),(804,3252551),(805,3318087),(807,14942340130748496445506),(808,292756517445337105),(809,77380550686333686760734917),(810,936844940499099784),(811,135255434215631),(812,3318097),(813,32039854998555396720312336),(814,139103523471460),(815,292763115857453076),(816,3318109),(818,9187491979584290947217),(820,1081451),(823,11275370536),(824,15301902436),(825,14228160596),(827,12885983296),(829,8301823051074750234764),(830,16980426854),(832,16912515196),(834,1081430),(835,15436120166),(836,1081368),(838,292768063391211537),(839,486444288650321940),(841,70126110248360382821957830),(843,15033466976),(847,123709555384453),(853,106115355779234),(866,22541666254855),(869,9297807599672186118169),(878,2150098844208105591415719610859524),(879,463926291520200745),(881,68725987008559),(885,262470492258846274375257702404),(886,14832083052),(887,32988905766931),(888,2150098844208105591415721020260358),(889,463893304023654407),(894,1153045214162190541),(899,1117012568181407864),(906,140754200338657),(933,88255311515560969450618884),(935,2048766033420227578026672261546020),(942,307042075775556673538286297134),(946,16644079736),(954,135252682408099),(961,32040223973969267557703684),(967,4501464972829403914284),(985,8389378110),(986,6308946005),(989,382838957635182617),(990,563003286044123168),(991,6308945971),(993,1130524467246309524),(995,67077122302031),(997,1067469668241670228),(1002,977386680309416000),(1003,119305065365528),(1004,119305065463832),(1005,1116981226327769152),(1008,101709120864280),(1009,8389509214),(1011,53331682918424),(1014,8389509182),(1017,2150185501824687082370019671310342),(1021,262470492037476332793191841836),(1025,454896551270359060),(1027,1153060607593390268),(1028,140754468577468),(1031,68726859505751),(1034,6510305342),(1035,6308741171),(1036,563000534983155732),(1037,46733808001044),(1038,136353737252984),(1039,131407076188334),(1045,8389361724),(1047,8389492796),(1049,454896551270432809),(1050,1044961022799683748),(1051,53332153090118),(1054,274854729019115366590001463342),(1055,14905446628855973773344),(1060,454892702644117542),(1066,436884902143983641),(1069,8389492828),(1070,109407917236306),(1078,436899747228819481),(1080,67626139820052),(1083,1071984268622536753),(1089,4612100396326712680473),(1091,563009333827764284),(1094,563003285440069692),(1104,53332488675360),(1107,8560320698775009263749),(1111,92365487071272),(1112,1040437078246555688),(1119,932341890627543180),(1126,5839044627),(1128,382843355748802580),(1133,990895284665188500),(1142,8301827554674377588872),(1143,8117414159882596286597),(1144,56631627399206),(1152,15101239489),(1157,53332421550112),(1166,936845490254913669),(1168,8389255239),(1169,563003285440167968),(1173,8389484636),(1175,68725651243067),(1177,8187682863),(1178,68725315878991),(1182,81915763957768),(1184,22542136057863),(1188,7674638256168252850309),(1194,32038858743756181790359570),(1198,10773348927599706152964),(1200,382828510462550021),(1201,59380540940324),(1206,59380540940356),(1208,55531578957860),(1212,68723839295520),(1215,876638),(1217,6308765755),(1221,67076719501344),(1223,113809185407112),(1224,1613989),(1228,454889953395154949),(1229,35737349513248),(1234,14610298741271156064322),(1236,563003286044188704),(1242,8117490733720645304465),(1246,1112510068736827540),(1253,53330676228116),(1254,7382720599),(1255,563017030878896181),(1257,126455716839591),(1258,1153045214162182304),(1259,15436865735),(1262,1153060609606852828),(1270,262472003526792244406432153644),(1274,6457112614906776092808),(1279,140752589594784),(1286,120960776315013),(1291,6510272579),(1293,55529833930793),(1302,1153045214564941984),(1306,1013431976714764496),(1307,1022438075987951764),(1309,122602056712224),(1314,1044958823105200264),(1316,1139547611433074872),(1317,990895282853200005),(1319,1139548160517439581),(1321,67),(1329,8818588628805050040516),(1330,1157562007659970644),(1334,16980582569),(1335,10847149439983603220486),(1336,127008962560169),(1340,119860593524760),(1344,1026913079789002789),(1345,71335183682455599869984942),(1346,1071984268623061157),(1348,14832083004),(1349,7859258839084089450556),(1352,19948751844240868136501252),(1353,1008926177124515936),(1354,1153060608801571021),(1359,262472305979671137239970709570),(1367,68725987008574),(1369,4612122914324849532953),(1372,46732801155080),(1374,74357424264358696855126184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676027 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c0c985870a15 0xf04075807f0afe 0x29e436084110812 0xf542a586c90d86) (w 0x11dc191845314a6 0xe941cc80f9080a 0x1a6a191c38f0762 0x116445785350886)) (q (w 0x10141e080eb00fe 0xec407c83230fce 0x14dc2464323871e 0xc8c1bb85e3106a) (w 0xe641d284cd0606 0xddc17780888647 0x3e420283230a86 0xec41c783030206))) (q (q (w 0x35c49e80ea81f3 0x1a6c2b1804d0842 0x123435d870b0c52 0xc0c07c84fb000e) (w 0xe641d283b1099a 0xcc098809881f3 0xc8e22d840501d6 0x3ac1ea80330261)) (q (w 0x1564191885b080a 0x13ec29082f5095a 0x76411083d909e2 0x133418180f908ea) (w 0xe641d283b1071e 0x29c207cc027063e 0x76607c8027063e 0x76e22181db0e71)))) (q (q (q (w 0x34c16f818b0d65 0xe641c781db08b2 0x15fc4e7852f0a66 0x76e278882f04da) (w 0xb7e25489350b0d 0xb7c221824b0e71 0x76c3f0822b0aa2 0x104420480eb00fe)) (q (w 0x216c41789cf080a 0x294c0ec814f0206 0x15fc07c8125020a 0x14bc290853309e2) (w 0x1a840c9816a83b7 0x116451b80d700fe 0x18ec221880f080a 0x35c51d84b685bf))) (q (q (w 0x15741e182df0d36 0x28dc03f819285bf 0x18ec407842302d6 0xf0c16f86bb0d82) (w 0x13340ed848d0bc6 0xe641d283b1071e 0x41452981d90606 0xa420edc0f9024a)) (q (w 0xa46116828700fe 0xb7e376809901d5 0x1f8217ac43b096d 0x7d422c824b0316) (w 0x108c075807f05ea 0x14cc297817d05be 0x12542ae85e309e2 0xe3c26681db106a))))) (q (q (q (q (w 0x53c1938399074a 0x9c0ec830301f2 0x76636586c88317 0x1c35d80d70d35) (w 0x41411141db83b2 0x13ec0f284d5091a 0x1e1a111c4cd0606 0x116420282230886)) (q (w 0x76c07c838f08b6 0x54a07cc3b10316 0x69c34b41538782 0x13340fa873b040a) (w 0x69e03f858c8317 0x7d40c5824b0e75 0x2a4c2668303034e 0x54c07c80af0f26))) (q (q (w 0x9c1f483a50732 0x14cc123817c8317 0xc0c0c5812509aa 0x62e0138327099a) (w 0x1c3402681a70141 0xec434e8a930d7a 0xe941cc815301f2 0x3e60c5802707d2)) (q (w 0x62e07580970d2d 0x69e01383e90846 0x7f40d085cf0a31 0x26403182a104a2) (w 0xfa405783ed0206 0x4941818121004e 0x49412d8a93099a 0x18e0d3802707d2)))) (q (q (q (w 0x48608180970691 0x484092c6ed01d5 0x96c24a8a9309e2 0x2bc3c984cd0606) (w 0x48601383e9034e 0x7d60d082a504d5 0x48409381030691 0x88e13b829083fb)) (q (w 0x1cec10285d51505 0x13f42ab85650446 0x7f454982ff0b66 0x69c0318121020a) (w 0x2bc3c980f9099a 0x13da031c02707d2 0x18e031856302ee 0xc0c1da821d0701))) (q (q (w 0x18c3bd80f9099a 0x492090c02707d2 0x13fc092c1310066 0x1e4c090806309e2) (w 0x5de01383e9015e 0x4ec0d3c2d30485 0xe1c251853f0a76 0xa4112832d061e)) (q (w 0x15942ab8103025a 0x1334181848d08de 0x4f403687ec83fb 0x68c542850d0942) (w 0x1e2c1e181fd0262 0x5dc246822108de 0x1e3407c84cd0606 0x414111873b0e1a)))))) (q (q (q (q (q (w 0x2bc3c9812100c6 0xdaa0bbc02707d2 0x18c07c8303086a 0x63c100832e8347) (w 0x108c07580970262 0x88c39d80f9099a 0x2bc3c9812100c6 0xfa408281a31526)) (q (w 0x4920bbc177004e 0x5dc11083d909e2 0x18c05787930606 0x18e090802707d2) (w 0x48442d84050315 0x1334181849509e2 0x9c1f480af0f26 0x4ac24a406380c6))) (q (q (w 0x4bc177412189fe 0x9b404c83d701d6 0x13c442d859b080a 0xfa405787930afe) (w 0x4960318103004e 0x49424a812f0d2d 0xfa418184cd00c6 0x167c24a4063804e)) (q (w 0xc0c1118277020a 0x1b241e88405099a 0x49601386bb000e 0x110c22b80d30505) (w 0x49435987e1040a 0x18c35d80070d92 0x10ca092c14f080a 0x8142bf859d0496)))) (q (q (q (w 0x34c27681d88257 0x1e1c22180c308ae 0x3e426682050256 0x30e202830300c6) (w 0x133406184fb0161 0x207c19640b181f2 0x151429d816f03e6 0x133411084950b9e)) (q (w 0x10dc18180f907d2 0x30e01383ed0162 0x4ae3c3886d0e8d 0x10dc092840510b6) (w 0x30c27880b100c6 0x108c1cd82f08163 0x1d1c06981d90412 0x1014221886d08ae))) (q (q (w 0x13c42f886ed0f0e 0x96c0f28835092a 0x101403184cd0606 0x173c11281a68187) (w 0x14ec2ab856513a6 0x115a092c48d0a7e 0x1e1c221898f03b6 0xe1c09284f110b6)) (q (w 0xcb40db81030632 0x133418181310052 0x10141f680b101f2 0x9c1f480630186) (w 0x2c406181310ace 0x4b4178848c8163 0x133418180b109fe 0x7d42da40b1886e))))) (q (q (q (q (w 0x14ec2ae81d10a1a 0x13c4136848d0a8a 0x10142bf885b0b3a 0x30c09586c88187) (w 0x30e2e78121080a 0x794003812f0d09 0x40c03582170186 0x18c07c83e907da)) (q (w 0xc0c26680b1004e 0x1a242e880148163 0xbb419680cf0086 0x18c03f80f90206) (w 0xc0c24684ff0262 0x30e26688350066 0x30e061809705e1 0xd040b584a50c29))) (q (q (w 0x20bc204841104f6 0x1dfc38580dd10b6 0x294c41b87810f0e 0x195c014832d061e) (w 0x49c27884fb06da 0x15641da815309ee 0x3ac41a848d05fe 0x133418180c3146e)) (q (w 0x30e058806301f2 0x28dc07584b505dd 0xc0c26680b10206 0x2c606180990186) (w 0x1a9c061c2090539 0x115422b838f01ae 0x1f5c43687450886 0x1e141f48791078a)))) (q (q (q (w 0x9c1f680b1080a 0x28dc17f8152819f 0x3e6067830301d6 0x9c1f680b10ec9) (w 0xe6442e832c8243 0xa407580f9076a 0x133418181210066 0x2c43c283e90f22)) (q (w 0xce067802707da 0x30e35383b10185 0xcc41a881d146d 0xfb40678303099a) (w 0x652013c0b1004e 0x12c052403384ee 0x3d40018a9e819f 0x1c1438984250352))) (q (q (w 0x15fc2ce882f06ba 0x6ca075c7e30a1e 0x110c38683ad03de 0x7dc07cc7b30876) (w 0x177400b866e8243 0x9c38781ab09d6 0x1c4c2d880470366 0xc4c0fb857f0e0a)) (q (w 0xeb426f40178242 0x10ec092c0e30243 0x1c3400187090fc6 0x128a095c1f7101e) (w 0xef407582790282 0x5c0da83e10a9a 0xaa4153812b0b62 0x7dc07c81f70e26))))))) (q (q (q (q (q (q (w 0x1f603e82c6802f 0x3ae233849b0391 0x3e61f4869f0cdd 0x20f2095c2610739) (w 0x1c0c43680170812 0x1c143898921033e 0x110c23186e3101e 0x7dc2bf80f90e1a)) (q (w 0x5c185883c825b 0x203c382871301b2 0x15fc22184630dc6 0x67c381416f83ee) (w 0x4b441b83bd02de 0x3e635780f90e1a 0x10240d489790a91 0x36411d82cb0822))) (q (q (w 0x15fc13b882b139e 0x5be21f836e825b 0x1c2a0bbc4351369 0x160c14940f981f2) (w 0x3e438b81250e1a 0x62e07c87170ada 0x63e07c85a50e2d 0x62c22780e301d5)) (q (w 0x63c149870d07d6 0x1c342e380f90e2e 0x3e438b818f0526 0x106020814081d7) (w 0x8ba07cc26f098d 0x171c38a41418b76 0x1824184853a8317 0xe0c4e7847909e2)))) (q (q (q (w 0x143c38685c7051e 0xa9c26582930a1a 0x1ecc38b857f0fc6 0x13e400b851d0396) (w 0x1c2438287130e16 0x5e35782bb01d6 0x1c2400b83570e05 0x25405e401781d6)) (q (w 0x170423440bd80b6 0x1c2405a834e831f 0x5e00b871101d6 0x123c17981050499) (w 0x18920cac08b091a 0x6ca0cfc9330382 0x10ec12a41a381d6 0x1c5c149870d01c6))) (q (q (w 0x5c07584f90346 0x68e28887ec802f 0x9f4446847f050d 0x16b20d3c40f04ee) (w 0xaa0dbc5c1053e 0x3ac05a85c709ae 0x9741d686fd002e 0xc38b85c709f2)) (q (w 0x5e38580eb0e12 0x1c3414981b30e2d 0x5e07584f9002e 0x1e12075c42d100d) (w 0x39c34c41b38012 0x7062ef850481cf 0x72617385dd011d 0x7463b280950515))))) (q (q (q (q (w 0x134415e801d02bd 0xc2cb8971090e 0x7660bf864304e2 0x13cc26882bd0285) (w 0x5c30281d910b6 0x8e4220860f020a 0x6ac10b826d04e2 0xed417241438afe)) (q (w 0xce44908415106e 0x27b4330878f0d12 0x101427982a709d6 0x50c415882f03c2) (w 0x125c36186b50132 0x1afc0d580030d72 0x50e359857f0546 0xfa417c83ff14f1))) (q (q (w 0xb24069812083b3 0x72c49986bd0876 0x1ae40a182a90dc6 0x4862bf86b30006) (w 0x9c40ef82bd09a1 0x4f40bf86428287 0x50c0af8159003a 0x41400b843d05ae)) (q (w 0x9b404c82390882 0x15fc10b86c30d6a 0x5940ec401d878a 0x1af41f483ad0132) (w 0xa9c4f687e302d6 0x1ad416582c501a6 0x15fc359823b0d86 0x24743444143880a)))) (q (q (q (w 0x5a0acc3b101be 0x56434581e9005a 0x20bc279814303ba 0x11c41b4801d098a) (w 0x1b2435980b10d7e 0x11240ce401d8d82 0x72016c3710a1e 0x1ae200ec6c90242)) (q (w 0x7600e80b18006 0x7600e80070975 0x50e13b81218d76 0x15fc15986b30b3a) (w 0x50e0a186b282b3 0x20bc1ae8453153d 0x5641fa8143058e 0x1ad43d987ed0a1e))) (q (q (w 0xacc35982a50d86 0x16dc0904143852a 0xa940a186b30d6a 0x1434d41438566) (w 0xa044de41598d32 0x22c3b5823f070a 0x16ec04f86bb00fe 0x168c3bd86bb01b2)) (q (w 0x76637981c8833b 0x1dac21b84171502 0x1d343c0808b0102 0x1dec06c80b50efe) (w 0x76e0a786bb0b46 0x77e0ed819d0459 0x10141e983530ed5 0x2a0427d8141092a)))))) (q (q (q (q (q (w 0x6740ed81df020a 0x135c0a785bb0872 0x50626b85bb051e 0x5a0cec2ff0c51) (w 0x1ce20a0c14114da 0x5060a081db859e 0x77e40181d50ef9 0x15742c481690339)) (q (w 0x38c2e0843113ba 0x5fc499899a833b 0x5bc327834100fa 0x1f62bf80db0726) (w 0x14720bec17d002d 0x434089417f8792 0x7861bd82568227 0x1dd4121814503d5))) (q (q (w 0x1a620f7c247042e 0x7d634d86a70006 0x109a0f7c1ef0801 0x10ac04c83db1322) (w 0xa42f441f78ab2 0x1a6416681fd80b6 0x7400180d50ce6 0x7d200ec0d30576)) (q (w 0x354014802f018a 0x34c00e86bb0d0a 0x9b40f58a890ae2 0x129c213815d0a62) (w 0x15642aa80ab06fa 0xc01a401d83ee 0xc342402f8d0a 0x7404a802e818b)))) (q (q (q (w 0x7c059401d83ee 0x7aa00fc05b072e 0x1de02d801f00ee 0x2ce37080350ce6) (w 0x1a14372809500ed 0x7d41d780b30006 0x48406a857101a6 0xae40f740778576)) (q (w 0x26425c83fb046a 0x7410b80770856 0x1a2c06c869c803b 0x35406d86bc80ef) (w 0x7341dc80708167 0x1db41fd846500ca 0x16c15b82430006 0x1a5c04a83a90252))) (q (q (w 0x1db2038c6e9042e 0xc13680371516 0x1a5c04a8395084e 0x1c405787930ab2) (w 0xaec09080d90ef6 0x34c00e80b300ee 0xa44fa8242803b 0x8dc02d82b703d6)) (q (w 0x15b4014c3a3046a 0x1ab436384890d12 0x2540144037842e 0x1ba43c886970ada) (w 0x2cc03b803701b2 0xa600e80d3042e 0xde03283af1291 0x73401b857b0ec9))))) (q (q (q (q (w 0x16c1dc807280e3 0x5440e880950752 0x15542b680ab0eca 0x1940388243063a) (w 0x7a038c2170572 0x9a455e401f812a 0x15b409c856900ea 0xd141a482f1016a)) (q (w 0x7c3b2834d05de 0x7e10b83fb03d6 0x1c400f857b0df5 0x7e00e80d30052) (w 0xa400e857b0d8d 0x3542bd86a680e3 0xa400e801f00e2 0x13cc16b896c803b))) (q (q (w 0x143c05384ce803f 0x15fc2da87b30a22 0x266402385d68053 0xb0415389ed0c1e) (w 0x6ac00f80290552 0x1b1a014c57f027e 0x7412482bb0242 0x1404230807480e3)) (q (w 0x6dc2e081690b12 0x1ce21880d308e6 0x22fc065811d0171 0x7ac02e820308f6) (w 0x1761d982b9056e 0x59a053c0bd0ec9 0x2b4032867b00be 0xb6205cc3b303d6)))) (q (q (q (w 0x59c03387650c8a 0x29c1d9842f023a 0x176353805d0172 0x19ca017c099005d) (w 0xbac177800307b6 0xbe05e802f0d0a 0x99417782410ad1 0x113c226805f0bc6)) (q (w 0x2b4032867b006e 0xa6c0f582b703f2 0x34201bc3b3042e 0xb64176405f847a) (w 0x19c1c6805f0152 0x1ecc286843b0462 0x15fc2ce82bf0fda 0x107c217842b0a62))) (q (q (w 0xecc01b802f080a 0x1c406a805d00e6 0xbe069801d0492 0xbc0fa83a70029) (w 0x1c406a801d0492 0x137c2268350805f 0xc370809905f2 0x30201bc2490df6)) (q (w 0x1b842158037089e 0x1b9400a80030766 0x34c01780110df6 0x1c406a801d0492) (w 0xde001877a805f 0x74124802f0f22 0x1dea02ec07101b2 0x105419c82570052)))))))) (q (q (q (q (q (q (q (w 0x1984415882f06ba 0x1ecc27582a9057e 0x5c2bf81ab0fc6 0x260c3c68751048e) (w 0x364017805d003a 0x2bc3c9402980e2 0x364017802900bb 0x18c3c8402980e2)) (q (w 0xdc3b640638492 0x1e44014878900c6 0x36400e8249005e 0x195424c402980e2) (w 0x19c021847b00be 0x414549815f0742 0xb0c1eb81770a12 0x1db4267809904da))) (q (q (w 0x1e4c3bd80030892 0x34c014843b015e 0x35403b8247002e 0x1e443c686e90ea2) (w 0x36400e8249005e 0x1704075401d80e2 0xffc0b283508053 0x20ac20280e307d2)) (q (w 0x240436a84ef075a 0x1bfa017c2fd05d6 0xbac342802f000e 0xc0c586fa805f) (w 0xbac342802f0ce6 0x82c0378330806f 0x4e42a2831b08da 0xd0c1b18365059e)))) (q (q (q (w 0xc341d683ef09ae 0x1bec05a85c7006e 0x1a1401786730006 0xbe17581970322) (w 0x5fa01bc6e505d5 0x19cc017869705e6 0x26440ba405f806e 0x18e17584db01fe)) (q (w 0x196242854d09d1 0x192037c6ad05d5 0x147c11c4065821a 0x264417980650132) (w 0x1a5c33882eb0202 0x19602f8037005e 0x1c64c5816f0bc1 0x70c279857f0886))) (q (q (w 0x3d444382c70352 0x1c340807389de 0x19c417982e10cd2 0x1a5c06c805f006e) (w 0xbac03286d5005e 0x18c00b406580de 0x364039406380ca 0x1c34080630daa)) (q (w 0xbac17982e10cd2 0x1a5c037805f0ce2 0x5a017c037005e 0x40c02f4037823e) (w 0x1a02017c02f05d6 0x1c340405f8902 0x1fc21b83da80c7 0x1d4031868480cb))))) (q (q (q (q (w 0x17c1a48345069a 0x136c00b405f8d02 0x1be28e861880c7 0xd2039c51d06e5) (w 0x2cc03b40358132 0x1de10f851c80eb 0x6ba053c9a90a39 0x40c0a540a981fa)) (q (w 0x2e600882d88167 0x20f2060c4e1068d 0xb8c37540cb89c6 0x36e0e2819e81a3) (w 0x11aa075c57f0475 0xc4401640f58766 0x3f62388170805b 0x5a07fc1370361))) (q (q (w 0x81400b410189b2 0x47e25e80168207 0x5a090c4c3002d 0x92c00b4129849e) (w 0x4e61038016826f 0x5a0a5c1f3002d 0x48c00b405780ae 0x54612380168247)) (q (w 0x5a0a2c145002d 0x49c00b41498292 0x15602a8016824f 0x5a0aec163002d) (w 0x5ec00b416384a6 0x5360a7814c802f 0x4c209ac14f0269 0x53c0994131829e)))) (q (q (q (w 0x1660a780588267 0x123424881b90261 0x5be0818016829f 0x3da0b8c1490961) (w 0x3de3b2810102ba 0x1e3a0aec56f02e1 0x27b406087f3036a 0x154410780eb126a)) (q (w 0x8b40d6859306ba 0x1fc1ac80330452 0x19dc13b842b07ba 0xbc33482e11202) (w 0xb720b8c68500be 0x124a0bac103026e 0x8040a781310a5a 0xfc2a041318206))) (q (q (w 0x182441f403f85b6 0xfa40b8417781aa 0x7ec2a8863e82e3 0x1efc042417b844e) (w 0x15fc15586310c16 0x21622187b30dc6 0x2120bfc19300d9 0x1a140b886970786)) (q (w 0x8a2042c66900be 0xc9c0be41918f7e 0x1fc1ee80630a7e 0x20bc20284f10322) (w 0x4dc16a826d1056 0x203c286802f0206 0x110c07087b3054a 0x5c434b805f0d0a)))))) (q (q (q (q (q (w 0x14a401f417d820a 0x53c24981310a56 0x4140be810d0ce2 0x143415280e1010a) (w 0xbc221880f0f66 0x5c434b805f05e2 0x72201fc6770d0a 0xfb40d840859282)) (q (w 0xb84096803e8263 0x5c434b805f0cd2 0x4a42bd403f8d12 0x19dc5598697029f) (w 0xfc339805f059e 0x31433941718d12 0x275c07a40c5807e 0xccc531832901eb))) (q (q (w 0x542e383ad07de 0x19dc55986510d2e 0x2d40b882cf09ae 0x19cc04580c50eca) (w 0x1a24017805f007e 0xca407a8058802b 0xfbc0b1833314c6 0xbc26b857b075a)) (q (w 0xfe2e380b5002a 0x19dc02cc0d900ed 0x1a2401f8697059e 0xdfc0a680f6807f) (w 0x163c13282430332 0xbbc1a6856904d2 0x85c2b682490972 0x1644178803f0ce6)))) (q (q (q (w 0x543b280b500be 0x1a14001803f8d0a 0x57425c82ec818b 0x19cc00a82f102a2) (w 0x1d2a07ac121018a 0x7433b40d181a2 0x6c05280f780d6 0xfc3448015022e)) (q (w 0x83407b80a2822f 0x17fc31c80d1022e 0x19a4170864f0c42 0x11c41b480c5002a) (w 0x1a1c016857f003e 0xfc342805f01ea 0x11c4aa40d18d12 0x111c2a985110f66))) (q (q (w 0xda406883bd139a 0x11c400a86690afe 0x1a1402f80f50d0e 0xef4023861081a3) (w 0xb400f864f13da 0x634309857f08e2 0x146c0ff80a481eb 0xcac52282ed0086)) (q (w 0x19cc344802f07d2 0x61a052c4c1018a 0x29434b84430616 0x3d4343856f0cae) (w 0x25e40d586150d06 0x1ac33b801d0192 0x54178866905c2 0x15fc068803f0d0a))))) (q (q (q (q (w 0x19ca00ac67100be 0x5600a80c5004e 0x16c09c80ed11d9 0x28400d822a80b7) (w 0x4dc0b7401b810e 0xee01d8ab880bf 0x296041848b0bb9 0x1ae2062c82f0f0d)) (q (w 0x19f2068c6c9000e 0x26640e040f5801e 0xf601e80a081ef 0x229a08bc5671419) (w 0x47e08f8475024e 0x49e0a48121002d 0xf8a0a6c273098d 0x3020aec3e506ea))) (q (q (w 0x48c34b416386ba 0x5c60808a4882df 0xfa0bec2a90345 0x10a201fc067022e) (w 0x16d415a87e30c6e 0x45e2bf847106f2 0x1cda0c6c4430369 0x3bc2d441918032)) (q (w 0x4e009801481df 0x1e8a0cbc3f707f1 0x19c00941998cfa 0x5340608032833f) (w 0x6a618380388347 0xf3a0d6c2190465 0x8e2030c22b00c2 0x6a20d7c09511de)))) (q (q (q (w 0xf320d4c12f00a6 0x9cc49741b785f6 0x5ee086817a8373 0x1e2008c0110029) (w 0x1e606f83ab033e 0xeac03c83a10025 0x20cc06040798272 0x37c03c40f181e2)) (q (w 0x1cec207874680f3 0x4409b817881bf 0x9cc13d860e833f 0x154404683fc8383) (w 0x22c1e583cf0b32 0x682046c08b10e2 0x4414641a18022 0x73600881ea838b))) (q (q (w 0xfea0e8c0110509 0x4435541eb8022 0x7ce00882b683df 0xac20bcc01102f1) (w 0x4414b41f78022 0x4600880ee83f3 0x1772077c35b0ff5 0x2acc3d141ff8de6)) (q (w 0x4943c842038ee2 0x1b2092c43b0886 0x81622387b30396 0x74607081d105a9) (w 0x17a103c20905a9 0x74400a814500aa 0x40c031805f8566 0x8363a2820b826e))))))) (q (q (q (q (q (q (w 0x1d14363816d0185 0x275431a40c3841a 0x5b62e6836707d2 0x133424185190e0d) (w 0x4413688030f32 0x1a9a008c5cd05b6 0x171400882090b42 0xacc2e68175075a)) (q (w 0x1b1c0b687770116 0x1d1406187910fb6 0x20ac20e859a8023 0x49431340c38afe) (w 0x1d92092c7850f5a 0xcdc06a86a700b6 0x1ddc04580a10086 0xeb421d80e309be))) (q (q (w 0x443c284430f22 0x1bbc2eb416d8d8e 0x2840b680490096 0x1ddc0458883067e) (w 0x1e441d680e309be 0x1e943b184430892 0x9dc21d86c70f0a 0x42025c011024a)) (q (w 0x52092c6c71396 0x1ed43bb416d874e 0x1e14092879102da 0x5841ed41258096) (w 0x584182802e82c3 0x1ddc21b807f0096 0x1b1c3c281250116 0xb1c0f384ea805f)))) (q (q (q (w 0x5d60a481f082c3 0x134c1f341e78f42 0x21c3d281e7041b 0x1e143de836f0102) (w 0x494025801101b2 0x18c01787ad0d8e 0x79e4a085dc8097 0x5cc02581ab09d6)) (q (w 0x36401787ad0afe 0x21c00887a50ec6 0x1ddc01387990102 0x4636381250116) (w 0xbe4071816709bd 0x1fc0088791075a 0x1b1c092808b0eee 0xbe0a087868023))) (q (q (w 0x115a025c0370021 0x12bc0ec40918122 0x6e20a0c10d024b 0x15400a41678812) (w 0x5ce1ff801280ab 0x1e2a0dcc2630ef5 0x76c00841d98406 0x80e025876a83b7)) (q (w 0x1dac10ec0270ef9 0x9dc101876b0262 0x80e0ed8011005e 0xbc0ed814f0371) (w 0x53e10183c50022 0x6e42e3856d03bd 0x22c0a781db04ee 0x440178203078a))))) (q (q (q (q (w 0xb3c01b8736829f 0xb3c00841b98022 0x147410d873a83b7 0x77e0dc81db029e) (w 0xeb44ea85f508d9 0x76c00880e307de 0x37c1e541db83be 0x22c0ed85c70b92)) (q (w 0x440dc8005076e 0x20410640df829e 0x4a42bb41b9810e 0x40600881010ada) (w 0x4042dd80370a61 0xdc0ec41db8022 0x6e44e541df816a 0x110c450841106de))) (q (q (w 0x2acc02587730373 0x171c0ef81db029e 0x4406f81010b76 0xdc19b876c83b7) (w 0x4408085c703b6 0xec448e869683b7 0x34c06c80750272 0x4042e380df03b6)) (q (w 0x283400a40758022 0x3642218457080a 0xfb41c285c70f16 0x15b405a82cf0e7e) (w 0x1bc206fc14f0022 0x10c051410181d6 0x2d424282f3055a 0x43426b83c50faa)))) (q (q (q (w 0x9c39e847100ea 0x4e600882cf01be 0xc1402980970071 0xfc23d8133002a) (w 0x34c06b86950762 0xe142e3873b0272 0x15b403a87d5004e 0xe600882cf078a)) (q (w 0x6e201fc5a50021 0x5043cd409781b2 0x1d404b803f004e 0xe40a780d901be) (w 0x53c2218a1712fe 0x1e242e38384812f 0x9dc09840df804e 0x15b406f80750072))) (q (q (w 0x4404b803f01f6 0x1cdc10d851c8073 0x44167814f0072 0x1d243b981c8807f) (w 0xe405389410376 0x1d4221803f01b2 0x644079403f829e 0x1bf40154097800a)) (q (w 0x171c1f781d50057 0xb3c39d84d7075a 0x25c008856d016a 0x25e01c814f007e) (w 0xfbc0ea82d10055 0x135c3b683ad0b8e 0xe4008856d016a 0x38c33240a7807e)))))) (q (q (q (q (q (w 0x76435080df87de 0x1401c8011016a 0x9dc40c84050ca2 0x29c28e808b012e) (w 0x8b201cc075029e 0xf3207dc2770216 0x102c20983b70f06 0x147404582771032)) (q (w 0xedc109880301f6 0x1d428e808b04ee 0x53c05380970072 0x1e3406f86a28073) (w 0x194440c84050072 0x22c01f80750022 0x53c053851d04ee 0x9c35f4039812e))) (q (q (w 0xe402586b8807f 0xe42d286c88097 0xb3c35940758022 0x9dc0d8803e812f) (w 0x1d40088039012e 0x12e02580390fae 0x12e02580390d71 0x147435f84d7078d)) (q (w 0xb3c35986bb0096 0x4203ac0390022 0x1d435e40978316 0x1d601c86bf012e) (w 0x147416781a70d65 0x4403a86bb0096 0xeb401540978072 0x25c35e87d90b8e)))) (q (q (q (w 0x2d426b807508ee 0x1aec0258005078a 0x1ce2002c0110072 0x9fc3a440118032) (w 0xe60c887788033 0x12e3dd81190459 0x10624f80410941 0x1fb2008c0110f0d)) (q (w 0x1d603687b303c2 0x6041ae85130cf1 0xc068409781ba 0x3760ba8198814f) (w 0x8e27084e50045 0x37e13d84f5105d 0x3ee33f89a5030d 0x42e0c9814d00e9))) (q (q (w 0xacc09b81bf03a1 0x138c407878c8233 0x1e2408f86968263 0x1e2c3b684eb0356) (w 0x101c2db812d0a26 0x9dc415835d0576 0x1d4208fc57f139e 0xaa442a4133942e)) (q (w 0x5a4009413981b6 0x53e10a87928283 0x25e20c0c00701cd 0x10242f087fb08a6) (w 0x21220c3c57f0f8e 0x62e2bf8933038e 0x1ce2008c0110ef5 0x69e3c38191809e))))) (q (q (q (q (w 0x17aa03cc05700f1 0xf040a983770a02 0x1a1404f830500ca 0xcdc3b54065886e) (w 0x5242b784b300ca 0x3640cc81210f0e 0x2a5428b81c480cb 0x4a014c5c10052)) (q (w 0x170425980290b8a 0x1dec0a4856f075a 0x1940cc81210f0e 0x13c39b4065834e) (w 0x69e0b6814e809f 0x664090853101ba 0x39a032c06501ea 0x3c0c840dd81aa))) (q (q (w 0x2040f340f58332 0x3644e5808f05ce 0x4a047c74d0f02 0x13040b48029089a) (w 0x1a6c1d780ed031e 0x5b43b5808b0ca2 0x3d4047877b0862 0x3e0cc800f00ca)) (q (w 0x83c40b81c30349 0x1e6c09d80bf1092 0x14d4260802703e2 0x1e1c22185310f52) (w 0xd5433584188053 0x27405b818908ae 0x4ec086815b0092 0x130401381f10f36)))) (q (q (q (w 0x66403284430052 0x1e1c28e85310ece 0x240a74029801e 0x1d1c00287870052) (w 0x11c0424029801e 0x69c047c44301b2 0x1ea43b380650052 0x3e00787870a62)) (q (w 0x8a4030826d149d 0xa60ca855d0116 0x64428e8007009d 0x1860398780809f) (w 0x144032c33b02c1 0x14f42ee85e50146 0x204013877d01fa 0x36409c89cb010e))) (q (q (w 0x1daa028c0070e9a 0x84032407385ee 0x1e419881590086 0xef441b830f00c6) (w 0x1164048838f07e6 0x110c0c6830b008e 0x36409c80730a3a 0x1441f880510032)) (q (w 0x3c02784510ae2 0x206a010c061000a 0x1dac17980290116 0x9c0f284cd09f6) (w 0x494082810d020e 0x1403080d9011e 0x146037874c8053 0x84027800f0052))))))))) (q (q (q (q (q (q (q (q (w 0xf401d88f08043 0x1c01c40298116 0x1405780110006 0x4f40c281568023) (w 0x143c18a40398a22 0x153c01dc04114de 0x184c32580010036 0x1e0407c860b0c06)) (q (w 0xf429384a28003 0x153c10885dd0037 0x176c2fc800109ce 0x607c87810c26) (w 0x44400d8a910141 0x8a4116854f0422 0x41cf827501aa 0x184c325803a8003))) (q (q (w 0x19b200dc60b0c06 0xdd4281844b0c92 0x16e42a38585093e 0xee28882a90b6a) (w 0x11c401480cd0035 0x1daa000c2990002 0x177201ec0af02da 0x27c0438081008a)) (q (w 0x1c07380dd00ca 0x2bc0308011007a 0xb2400380dc807b 0xf406d82a90076) (w 0x201ec0af0022 0xf4001808b0076 0x84008800500c2 0x12bc2ee4001801e)))) (q (q (q (w 0x434238834b0052 0x2bc0c0819c8053 0x140088651020e 0x132406e80848077) (w 0x41c01d807f0102 0x4402880610862 0x3da01dc005015e 0x258c1ad81fb0eba)) (q (w 0x43436f86f3095e 0xe402880110076 0x674083403b800a 0x197c3098029015e) (w 0xec001808b0532 0x44000803900c2 0x14007802100a2 0x4609b805e8003))) (q (q (w 0x40c03180010e8e 0xcb2010c0010e8e 0xc3c03180270ca6 0x273441b850d00aa) (w 0x1164048838f077a 0xaec06c85cf0616 0x1ea43b385710042 0x1e1c221877908a2)) (q (w 0x52010c0050002 0x8241d88029923a 0x1d1c07085350d52 0xe63b387a9011e) (w 0x43436f824512c5 0x8401c80270f36 0x1e1c221818d008e 0x149400780010ef2))))) (q (q (q (q (w 0x5b43bc400f8002 0x1494000800f0f26 0x82401440018002 0x40c008400f81ca) (w 0x484010c7390023 0x5340bf40298efe 0x32c0b3812a8073 0x203c3d9846304ce)) (q (w 0x285c09884430dc6 0x42bf84510052 0x4b450b874c8053 0x401482bb080e) (w 0x3e1d8800e8053 0x4b2010c0630041 0xee15d84070e9a 0x20aa010c0010042))) (q (q (w 0x175c1a081c10812 0x118c01c8087016e 0x110c09680470f66 0x285c3e381310dc6) (w 0xe6228857f031a 0x8600080290042 0x15c43bd81b30e71 0x4a014c0050042)) (q (w 0x5943e181530156 0x38c21583e905f2 0x1cec0818118807b 0xfa420d8a348083) (w 0x1cfc45884dd0b96 0x10ec02083ad0012 0x142b8810b0396 0x1cec09080108083)))) (q (q (q (w 0x67c39b40458f16 0x114028c03d009f 0x4020807f0116 0x82c39d40418042) (w 0x1ccc08b873c808b 0x1cda02fc0270012 0x7c39e40618012 0x184013800900be)) (q (w 0x53410280450006 0x17e2bf80050326 0x1fc04580510089 0x4014804100be) (w 0x17344ff40298042 0x3a43c080030ee6 0x1401487410f1a 0x1fc01e40298042))) (q (q (w 0x15c02d8014807b 0xf428981770d32 0x20bc1ae82bb080e 0x1400182771056) (w 0x185433585068083 0xc02080f90326 0xd7407582bb080e 0x1413b882b105e)) (q (w 0x116045811e8083 0x27b42a889350f1d 0xa9c02281930452 0xaec20387510b6e) (w 0x20bc1ae80eb0afe 0xa402082771056 0x1a62020c0010042 0x144c1f9817700f2)))))) (q (q (q (q (q (w 0x101c01e80190186 0x20bc1ae802d0576 0x1400182771056 0x111c0da86dc808b) (w 0x2c5374051867a 0x180c02887fb09a6 0x3042a78211022a 0x64c114822d0c16)) (q (w 0x5f415d840701f2 0x20ac417835d005a 0x1e434e400b84ee 0x30c28983f302ee) (w 0x2c04580450ea2 0x20ac417802d06ba 0x10415d840704ee 0x2e00080290042))) (q (q (w 0x2c045803d0ed5 0x10600580210ef6 0x18c1d6852302e5 0x10ac071816500aa) (w 0x3ac025404587d2 0xcc468822d08fe 0x9dc01281930f02 0x94022876a804b)) (q (w 0x401480410016 0x2e00580210ef6 0x861f485390439 0x2c01089010e71) (w 0x4340d140218002 0x104c0c9822d01d6 0x1dac13b808b06b2 0x940048738804b)))) (q (q (q (w 0x14000800b0042 0x9601d877a8043 0x1ce429a800f0d35 0x1d2007c0250ef6) (w 0x37c1e1861303fe 0x1d343be810d0316 0x21c01280270f02 0x3ba007c00f0102)) (q (w 0x1f1c36f8963102a 0x37c1e1807500da 0x962bf810d0316 0x22c20781930119) (w 0x6409680250ed6 0x2c007877b0f02 0x45a007c0210002 0xf0c03a820509e6))) (q (q (w 0x14e40c580df01fe 0x9dc0804021821a 0x9c004873c8053 0xf40c981a28013) (w 0x20ac4e780eb06ba 0x15fc010800904ee 0x1d52004c3e9000a 0x260048a1b004e)) (q (w 0x101421d80b30045 0x101c495897f01d2 0x64c01440098012 0x24d406140218d8a) (w 0x8e07885510312 0x3ac1ae8021012e 0x18413b882b139e 0x1dcc00c84510afe))))) (q (q (q (q (w 0x2600480050006 0x3ac04b835d0045 0x15fc13b882b139e 0x2c004800e8033) (w 0x45c03a40098002 0x64c0c5868f09e6 0x9c3194023829a 0x42a014c0050f12)) (q (w 0x8c01486e30072 0x64c0a68021040a 0x4fc2eb40218262 0x37c1e180750c1e) (w 0x9c3c4810d0316 0x22c09880190eda 0x32a00cc081010e 0xe413384630312))) (q (q (w 0x15fc371880f0886 0x2409980210032 0x60058001001e 0x44c2af835d02f5) (w 0x435d400984ee 0x140b683008017 0x5d4007c0010d7a 0x20aa00cc00b00c6)) (q (w 0x1b0c35a8277030e 0x4435940218002 0xda437184630042 0xfc06884710afe) (w 0x643608063078a 0x3c00584430002 0x2c00080030d72 0x1ad40124011800a)))) (q (q (q (w 0x3c00180090d86 0x400580a70022 0xfc0584009800a 0x14000800b0012) (w 0x4a002c0930003 0x58c41740098a2a 0xa240d6400b9056 0x40d4400f8002)) (q (w 0x6628e802e8023 0x147a010c0530029 0x411b40238002 0xa60008234804b) (w 0x8e2017c0010ac1 0x404c40338002 0xee000809a8073 0x86201ec001042d))) (q (q (w 0x408d403f8002 0x116000812e8083 0xe22025c001053d 0x41c540518002) (w 0x15600081cc80a7 0xd7a02bc0010721 0x4147405b8002 0x18600083a280bf)) (q (w 0x2552032c0010c19 0x41ef406d8002 0x36000800c80df 0xc82039c00103d5) (w 0x420140758002 0x206000844480f3 0x2572042c00108b9 0x42d740878002))))))) (q (q (q (q (q (q (w 0x22600080888117 0x17f2046c00103ed 0x4151408f8002 0x1ae000806a8127) (w 0x1a201ac0010069 0x412440698002 0x2560008094812f 0x48a04cc0010179)) (q (w 0x400e409b8002 0x2760008150803b 0x6ba050c00102dd 0x25400a40018002) (w 0x2be01386b88157 0x2c601980450029 0x1e601e80790029 0xeec0db40b3813a))) (q (q (w 0x20c05285dd081a 0x104c0db40b78c82 0x20c2ee80a50776 0x25401940bd88ee) (w 0x21c37940bf808a 0x183c30985fb016e 0xec429f850d0062 0x7740f181e90d36)) (q (w 0x13344b080c908ee 0x24c3bf874d0f02 0x9c3b580b30d76 0x1143424031803a) (w 0xf404f807f0066 0x3cc01882cb04da 0x7435d802709f6 0xc60138531033a)))) (q (q (q (w 0x18f402086f30179 0x25e430786130bf6 0x3244b080310c8e 0x9c3b5801d08ee) (w 0x24c3bf874d0f02 0x2ba018c0b30d76 0x106018803388fa 0x7e40af804d02b1)) (q (w 0x96429f810503ba 0xba42ae858b0a1a 0x133405980270b56 0x1164202838f0096) (w 0x11600e844310da 0x1f2c02280810ed9 0xc401384770a62 0xd405840458082))) (q (q (w 0x191c005826d007a 0x11dc064804512f2 0x2fa005c0b3003a 0x9b40e74035807a) (w 0x254008803503ea 0xc05980270eca 0x2e020800b0062 0x2c008c09700f1)) (q (w 0xc601986ba8017 0x1e14035800b0e71 0x2c01384dc8067 0x81a01ac06b0017) (w 0x34c06b86a70046 0xc40bc879100ee 0x2c017808d0066 0x4401380350eee))))) (q (q (q (q (w 0x4603a81348017 0xec013c09b0049 0x3404e86850063 0x2c01e876b0d76) (w 0x4400740338ef6 0x52007c00b007e 0xd604e801180a6 0x248c4c5807d0cb5)) (q (w 0xd4298857f0c5e 0x7448586bb001a 0x1d343be87810ef6 0x2c01983c50e72) (w 0x1a12019c78500d6 0xae4121403580b6 0x15b401a8055028a 0xce0198129007a))) (q (q (w 0x1dec019800d0d75 0x29c363400d8016 0x196412f4033801a 0xda423184eb02d6) (w 0x1f8c15384e30a1e 0x15fc22184710f66 0xd600586b50d7e 0xf404e81430485)) (q (w 0xd436081490ade 0x3401986c70d66 0x1c01886808067 0x14c201ac09d007a) (w 0x3404e80350022 0x1f4204865a8023 0x4c44c5886d08b2 0x110c06c84630266)))) (q (q (q (w 0xaba01ac57f001a 0xe403980610296 0x110c3f180630a1a 0x2c04e803d0b22) (w 0xcc01a8183001a 0xd600885910b9e 0x156405483250111 0x18c157801703ae)) (q (w 0xf401280610b22 0x10140a58145013a 0xe403988a10016 0x5e04e803d001a) (w 0x36400b89a90eed 0x16442e780350e8a 0x3422180330022 0x5c200bc0370023))) (q (q (w 0x4a400b85310ada 0x7422b40178022 0x9635c840f0886 0x1643b740338d66) (w 0x2abc00640358016 0x51402a8028806f 0xdc15282430156 0x5c2b6803d0252)) (q (w 0x1c36440118022 0x4240364017801a 0x27340cb83e1093a 0x11c422183bd102a) (w 0x36428e8090806f 0x95c0a385d68077 0x16144e6803701f6 0x21b41aa803b006f)))))) (q (q (q (q (q (w 0x250402389830616 0x1e6c3d487670192 0xee00580d90886 0x3401d80070019) (w 0xec00387468077 0x1e008800d002e 0xc2c1aa80370121 0x2504023886d0192)) (q (w 0x1d244c186b901b2 0x14c432e87370ee6 0x44221851d000e 0x1c2003c00b001a) (w 0x15fc23186e30c8e 0x4c400e80178886 0x4435986b5001a 0x4c400b4037800e))) (q (q (w 0x36400bc00d0266 0xc2c255865a8077 0x68201fc44308b2 0x195403d805111b6) (w 0x35c34a83b10042 0x1d04399803f01a6 0x101420484110072 0xdc01d8741011e)) (q (w 0x1c00680110886 0x137400e80168043 0x1e00880070042 0x6453284d700bd) (w 0x1c0108025002f 0x10242124019801a 0x1dc3a484bf08ae 0x36401a87bd0356)))) (q (q (q (w 0x15fc2b8800d0886 0x8400380170032 0x1540fe8134802f 0xf402b802900c2) (w 0xec4055800b012e 0x1dc06980d70d2a 0x22c39b87470066 0x440038021002e)) (q (w 0x8040074007801a 0x384037810303de 0x1e003802f0046 0xc434b400f80ba) (w 0x46003803d013a 0x26642a983bd0e9d 0x5e2ee8065021e 0x5c1df81ed013d))) (q (q (w 0x25043a88471005a 0x32430786130d7a 0x1e343c4857f0356 0x1c39d801d12f2) (w 0xc5a00cc00b001a 0x25041df88cd02ba 0x1600280ce8043 0x6430d80210bba)) (q (w 0x3244a086130c96 0x6ac00e89790022 0x1e343a886bd0f12 0x1cec007857f078a) (w 0x1a4005800d000e 0x1c0068633001f 0x28405580568023 0x6600380110f22))))) (q (q (q (q (w 0xec40f980ad00a9 0x1fc34e80610052 0x10ec051809f009a 0x7404b803d0f6a) (w 0x3c3b686bd0e76 0x443c88019001a 0x443c882cf000e 0x2c3be4007800e)) (q (w 0x3e0178178801b 0x4601e80310029 0x1c001816d0edd 0x15ea006c00b001a) (w 0x343cc8007012e 0x102c052400d8016 0x6631780fd022e 0x170421880850281))) (q (q (w 0x20240aa80128047 0x1704218804b010a 0xa63c38007004b 0x11c40be80fd0035) (w 0x6e2bf81ab12f2 0x1a14063819b1495 0x74c259824300aa 0x6c3bf856f0292)) (q (w 0xf43c0800701c6 0x6e04e8063003a 0x6f4062826d0175 0x1f8c286853b09e2) (w 0x38c2c88a2d0876 0xd82017c00b000e 0x1714017842f0012 0x260058591000e)))) (q (q (q (w 0x601e80010029 0x20bc165851710ed 0x4a00ac26d00aa 0x107c21786930632) (w 0x2400a800108be 0x643bf84c10156 0x5b4071876b12c2 0x184c00383ad0e9a)) (q (w 0x6ac35d801b0192 0x344bc87810afe 0x1ce4005801d0052 0x10c0ee81268003) (w 0xa9400e80a30592 0x2742b781490486 0x3c0004009807a 0x5b435c4001800e))) (q (q (w 0x4e00080070006 0x5b400340158d8e 0x12c40480228033 0x38c00885310b82) (w 0x1942a94011800e 0x27b430783bd008e 0x7c0be802d0ff6 0x244bc833508e2)) (q (w 0x643b98749003a 0xc008857f0356 0x13a004c00d0002 0xc04e80090032) (w 0x2600a8001000e 0xf405580270ec9 0x14c2004c009013a 0x460038019004a)))))))) (q (q (q (w 0xb44f68047002d 0x15fc0068471003e 0x5e309860f0002 0x8430d80050bad) (w 0x1854307864d002e 0x744a080c912f2 0x4c00c87730e92 0xc008857f0356)) (q (w 0xe000800d0012 0xc00c800f09b9 0x1ecc28e4003800e 0x4e04c8764800b) (w 0x5e02a82b90159 0x7cc32280b90ec9 0x4c08e806708f6 0x1a9c002843b002e))) (q (q (w 0x3c3a280e30d1a 0x20a002c007075a 0x13ac051809f0092 0x428e857f0356) (w 0x643bb8005001a 0x540078745003a 0x2400187a50ec6 0xaa000c001000e)) (q (w 0xeb426b80110b22 0x42e380b507de 0x58019000e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h63 h64 h75 h78 h79 h91 h100 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have good : Claims4 f s2676027 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1223 120),(R u101 Z2317 101),Z3496⟩,⟨Z462,(R Z1525 u14 14),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1751 100),(R u120 Z2793 120),Z4017⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u57 Z3111 57),(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z43 1),Z1294,Z2361,Z3559⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R u78 Z1546 78),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3911⟩,⟨Z922,(R u100 Z1853 100),(R u120 Z2888 120),Z4039⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2047 120),(R (R Z3183 u58 58) u190 190),Z4151⟩⟩,⟨⟨(R u1 Z104 1),(R u91 (R u75 Z1377 75) 91),Z2387,Z3639⟩,⟨(R u79 (R u75 Z756 75) 79),Z1614,(R u120 (R u100 Z2679 100) 120),(R Z3933 u76 76)⟩,⟨(R Z957 u27 27),(R u37 (R Z1888 u5 5) 37),(R u120 Z2909 120),Z4073⟩,⟨(R u21 Z1130 21),(R u121 Z2096 121),(R u120 Z3304 120),(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 Z291 78),(R Z1470 u157 157),Z2474,Z3692⟩,⟨(R u79 (R u78 Z806 78) 79),Z1659,(R u37 (R u21 Z2710 21) 37),Z3996⟩,⟨Z1016,(R u101 Z1934 101),(R u121 Z2941 121),Z4094⟩,⟨Z1188,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u120 Z1228 120),Z2332,Z3506⟩,⟨Z474,(R u78 Z1532 78),Z2583,Z3868⟩,⟨Z896,Z1755,Z2799,Z4023⟩,⟨(R u21 Z1053 21),(R u101 Z1997 101),(R u121 Z3137 121),Z4133⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2367,Z3599⟩,⟨(R u79 (R u78 Z647 78) 79),(R u63 Z1562 63),Z2636,Z3916⟩,⟨Z926,(R u100 Z1865 100),(R u120 Z2896 120),Z4043⟩,⟨(R u21 Z1080 21),Z2052,(R Z3207 u122 122),Z4158⟩⟩,⟨⟨Z149,(R u91 Z1424 91),(R u63 Z2399 63),Z3645⟩,⟨(R u79 (R u75 Z763 75) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u100 Z2683 100),(R Z3938 u76 76)⟩,⟨(R u91 Z971 91),(R u101 Z1894 101),(R u57 Z2924 57),Z4081⟩,⟨(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z3308 120),(R u21 Z1142 21)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u85 Z1488 85),Z2485,Z3747⟩,⟨(R u79 Z813 79),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨Z1020,(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122),Z4100⟩,⟨Z1199,(R u100 Z2260 100),Z3359,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1245 57),Z2343,Z3522⟩,⟨(R Z481 u14 14),(R u78 Z1538 78),(R Z2591 u122 122),Z3900⟩,⟨Z900,Z1782,(R u63 Z2824 63),Z4027⟩,⟨(R u85 Z1061 85),Z2020,Z3158,Z4138⟩⟩,⟨⟨(R u65 Z68 65),Z1331,(R u78 Z2371 78),Z3608⟩,⟨(R u78 Z714 78),(R u91 Z1584 91),Z2644,(R Z3923 u76 76)⟩,⟨Z930,(R u100 Z1869 100),(R u120 Z2900 120),Z4048⟩,⟨(R u85 Z1103 85),(R u120 (R u100 Z2056 100) 120),(R u63 Z3231 63),(R u85 Z1103 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1431,Z2435,Z3663⟩,⟨(R u79 Z774 79),Z1647,(R u100 Z2687 100),Z3984⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4085⟩,⟨(R u85 Z1159 85),Z2144,Z3317,(R u85 Z1159 85)⟩⟩,⟨⟨Z400,Z1504,(R u57 Z2490 57),Z3765⟩,⟨Z823,(R u101 (R u65 Z1704 65) 101),Z2753,Z4004⟩,⟨Z1028,(R u37 Z1960 37),Z3052,Z4117⟩,⟨Z1214,(R (R Z2272 u76 76) u107 107),Z3418,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1268 121),(R Z2354 u14 14),Z3546⟩,⟨(R u78 Z504 78),(R u78 Z1542 78),Z2606,Z3907⟩,⟨Z906,(R u100 Z1797 100),(R u120 Z2842 120),Z4032⟩,⟨(R u85 Z1066 85),(R u120 (R u100 Z2043 100) 120),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4145⟩⟩,⟨⟨Z87,(R Z1339 u122 122),(R u78 Z2375 78),Z3632⟩,⟨(R u78 Z721 78),(R u91 (R u79 Z1596 79) 91),Z2675,(R Z3929 u76 76)⟩,⟨Z934,(R u37 Z1879 37),(R u120 Z2905 120),(R Z4069 u107 107)⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u85 Z1109 85)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u21 Z1449 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨Z796,Z1655,(R u120 Z2691 120),Z3990⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R u121 Z2937 121),Z4090⟩,⟨(R u85 Z1171 85),(R Z2167 u122 122),Z3322,(R u85 Z1171 85)⟩⟩,⟨⟨Z404,Z1515,Z2547,Z3816⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1734 u36 36),(R Z2777 u56 56),Z4008⟩,⟨Z1039,(R u37 Z1971 37),(R Z3102 u122 122),Z4122⟩,⟨(R u120 Z1218 120),(R u37 Z2284 37),Z3488,(R u120 Z1218 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1224 120),Z2325,Z3500⟩,⟨Z463,Z1527,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1752 100),(R u120 Z2794 120),Z4019⟩,⟨(R u21 Z1048 21),(R u101 Z1987 101),(R u57 Z3112 57),(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z44 1),Z1296,(R u78 Z2362 78),Z3560⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z1548,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3912⟩,⟨Z923,(R u100 Z1855 100),(R u120 Z2893 120),(R Z4040 u107 107)⟩,⟨Z1076,(R u100 Z2048 100),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4152⟩⟩,⟨⟨Z141,(R u91 Z1389 91),(R u63 Z2388 63),Z3641⟩,⟨(R u79 (R u75 Z757 75) 79),Z1620,(R u120 Z2680 120),(R Z3934 u76 76)⟩,⟨(R Z962 u27 27),(R u101 Z1889 101),(R u120 Z2910 120),Z4074⟩,⟨(R u21 Z1131 21),(R (R Z2112 u73 73) u107 107),(R u120 Z3305 120),(R u21 Z1131 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1481 85),Z2482,Z3694⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),(R Z3997 u107 107)⟩,⟨Z1017,(R u101 Z1936 101),(R u121 Z2942 121),Z4097⟩,⟨Z1193,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3351,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1229,Z2335,Z3517⟩,⟨Z475,Z1533,Z2586,(R Z3895 u76 76)⟩,⟨Z897,Z1758,Z2804,(R Z4024 u107 107)⟩,⟨(R u21 Z1057 21),(R u101 Z2000 101),(R u121 Z3138 121),Z4134⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2368 78),Z3602⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1574 u15 15) u27 27),Z2639,(R Z3920 u76 76)⟩,⟨Z927,(R u100 Z1866 100),(R u120 Z2897 120),Z4044⟩,⟨(R u21 Z1081 21),(R u120 Z2053 120),(R Z3209 u122 122),Z4159⟩⟩,⟨⟨Z155,(R u91 Z1425 91),(R Z2404 u15 15),Z3649⟩,⟨(R u79 Z764 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2684 120),Z3981⟩,⟨(R u91 Z980 91),(R u101 Z1896 101),(R u57 Z2925 57),Z4082⟩,⟨(R u21 Z1144 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3309,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z378 u136 136),Z1496,Z2486,Z3749⟩,⟨(R u78 Z817 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z4001⟩,⟨Z1021,Z1957,(R u121 Z3027 121),(R Z4114 u107 107)⟩,⟨(R Z1205 u56 56),Z2261,Z3412,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1254 57),Z2346,Z3524⟩,⟨(R Z484 u14 14),Z1539,(R Z2592 u122 122),Z3901⟩,⟨Z901,Z1785,(R Z2829 u56 56),Z4028⟩,⟨(R u85 Z1062 85),Z2026,Z3166,Z4139⟩⟩,⟨⟨(R u65 Z69 65),(R Z1336 u122 122),Z2372,Z3611⟩,⟨(R u78 Z718 78),(R u91 (R u79 Z1585 79) 91),Z2645,(R Z3925 u76 76)⟩,⟨Z931,(R u100 Z1870 100),(R u120 Z2901 120),Z4065⟩,⟨(R u85 Z1106 85),(R u120 Z2057 120),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1435,Z2439,Z3665⟩,⟨Z777,Z1650,Z2688,Z3987⟩,⟨Z992,(R u37 Z1906 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4086⟩,⟨(R u85 Z1167 85),Z2154,Z3318,(R u85 Z1167 85)⟩⟩,⟨⟨Z401,Z1507,Z2511,Z3769⟩,⟨Z830,Z1712,Z2770,Z4005⟩,⟨Z1033,(R u37 Z1961 37),Z3097,Z4118⟩,⟨(R u120 Z1215 120),Z2276,Z3420,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 (R u91 Z1274 91) 121),Z2356,Z3551⟩,⟨Z505,(R u78 Z1543 78),Z2610,(R Z3908 u107 107)⟩,⟨Z908,(R (R Z1817 u67 67) u107 107),Z2851,Z4035⟩,⟨(R u85 Z1068 85),(R u100 Z2044 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4146⟩⟩,⟨⟨(R u1 Z91 1),(R Z1340 u122 122),Z2382,Z3633⟩,⟨(R u78 Z722 78),Z1606,(R u100 Z2676 100),(R (R Z3930 u76 76) u107 107)⟩,⟨Z936,(R u37 Z1880 37),(R u120 Z2906 120),Z4070⟩,⟨(R u85 Z1111 85),(R u57 Z2074 57),(R u120 Z3301 120),(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1452 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨Z797,Z1656,(R u120 (R u100 Z2692 100) 120),Z3991⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u121 Z2938 121),Z4091⟩,⟨Z1180,(R Z2168 u122 122),Z3323,Z1180⟩⟩,⟨⟨Z405,Z1518,Z2548,Z3817⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1735 u36 36),(R u120 Z2790 120),Z4012⟩,⟨Z1040,(R u37 Z1972 37),(R Z3104 u122 122),(R Z4124 u107 107)⟩,⟨Z1219,(R u37 Z2287 37),Z3491,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z1226 120),Z2329,Z3501⟩,⟨Z469,(R u78 Z1529 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3854⟩,⟨Z883,(R u100 Z1753 100),Z2796,Z4020⟩,⟨(R u21 Z1049 21),(R u101 Z1995 101),(R u63 (R u57 Z3117 57) 63),(R Z4130 u107 107)⟩⟩,⟨⟨(R u1 Z45 1),Z1305,(R u78 Z2365 78),Z3561⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1553,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3913⟩,⟨Z924,(R u100 Z1859 100),(R u120 Z2894 120),Z4041⟩,⟨(R u21 Z1077 21),(R u120 (R u100 Z2049 100) 120),(R Z3205 u122 122),Z4156⟩⟩,⟨⟨Z146,(R u91 Z1421 91),(R u63 Z2390 63),Z3642⟩,⟨(R u79 (R u75 Z761 75) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u100 Z2681 100),(R Z3935 u76 76)⟩,⟨(R u91 Z967 91),(R u101 Z1890 101),(R u120 Z2911 120),Z4076⟩,⟨(R u21 Z1133 21),Z2117,Z3306,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1482 85),Z2483,Z3742⟩,⟨(R u79 Z811 79),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),(R Z3998 u107 107)⟩,⟨Z1018,(R u101 Z1937 101),(R u121 Z2943 121),Z4098⟩,⟨Z1194,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3352,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1235,Z2340,Z3519⟩,⟨Z479,(R u78 Z1536 78),(R Z2588 u122 122),Z3898⟩,⟨Z898,Z1763,Z2806,Z4025⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,(R u121 Z3150 121),Z4135⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2369,Z3604⟩,⟨(R u78 Z705 78),(R u91 Z1580 91),Z2641,(R Z3921 u76 76)⟩,⟨Z928,(R u100 Z1867 100),(R u120 Z2898 120),Z4045⟩,⟨(R u21 Z1083 21),(R u120 (R u100 Z2054 100) 120),(R Z3210 u122 122),Z4165⟩⟩,⟨⟨Z158,(R u91 Z1427 91),(R u79 Z2412 79),Z3651⟩,⟨(R u79 (R u75 Z767 75) 79),Z1637,(R u120 (R u100 Z2685 100) 120),Z3982⟩,⟨(R Z985 u67 67),(R u101 Z1898 101),(R u57 Z2926 57),(R Z4083 u107 107)⟩,⟨(R u85 Z1156 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3310 120),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z379 u136 136),Z1500,Z2487,Z3753⟩,⟨(R u78 Z818 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z4002⟩,⟨Z1022,Z1958,(R u121 (R u91 Z3029 91) 121),Z4115⟩,⟨(R Z1206 u56 56),(R u100 Z2263 100),Z3415,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z1256 u27 27),(R Z2351 u14 14),Z3525⟩,⟨(R u78 Z502 78),(R u78 Z1540 78),(R Z2593 u122 122),Z3903⟩,⟨Z903,(R Z1787 u36 36),(R u120 Z2838 120),Z4029⟩,⟨(R u85 Z1064 85),(R (R Z2034 u36 36) u56 56),Z3168,Z4142⟩⟩,⟨⟨(R u65 Z70 65),(R Z1337 u122 122),(R u78 Z2373 78),Z3612⟩,⟨(R u78 Z719 78),(R u79 Z1587 79),Z2646,(R Z3926 u76 76)⟩,⟨Z932,(R u37 Z1873 37),(R u120 Z2903 120),Z4066⟩,⟨(R u85 Z1107 85),Z2064,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1438,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩,⟨Z794,Z1653,(R u100 Z2689 100),Z3988⟩,⟨Z1001,(R u37 Z1907 37),(R u121 Z2935 121),Z4087⟩,⟨(R u85 Z1168 85),(R Z2164 u122 122),Z3319,(R u85 Z1168 85)⟩⟩,⟨⟨Z402,Z1511,(R u121 Z2516 121),Z3810⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,Z2771,Z4006⟩,⟨Z1037,(R u37 Z1969 37),(R Z3099 u122 122),Z4119⟩,⟨Z1216,(R u37 Z2278 37),Z3449,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,Z2358,Z3553⟩,⟨Z576,Z1544,Z2613,Z3909⟩,⟨Z920,(R u100 Z1846 100),(R Z2858 u127 127),Z4036⟩,⟨(R u85 Z1069 85),(R u120 Z2045 120),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4148⟩⟩,⟨⟨(R u1 Z92 1),(R u91 (R u75 Z1373 75) 91),Z2383,Z3635⟩,⟨(R u78 Z723 78),Z1608,Z2677,(R Z3931 u76 76)⟩,⟨Z943,(R u37 Z1882 37),(R u120 Z2907 120),Z4071⟩,⟨(R u85 Z1112 85),(R u57 Z2076 57),Z3302,(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1455 21),Z2462,Z3690⟩,⟨(R (R Z801 u14 14) u15 15),Z1657,(R u100 Z2693 100),Z3992⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u121 Z2939 121),Z4092⟩,⟨Z1182,(R Z2169 u122 122),Z3325,Z1182⟩⟩,⟨⟨(R u1 Z414 1),(R Z1521 u14 14),Z2551,Z3820⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1749 100),(R u120 Z2791 120),Z4013⟩,⟨Z1041,(R u37 Z1974 37),Z3105,(R Z4125 u107 107)⟩,⟨(R u120 Z1221 120),(R u37 Z2290 37),Z3493,(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1227 120),Z2330,Z3505⟩,⟨Z473,Z1530,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3866⟩,⟨Z894,(R u100 Z1754 100),Z2797,Z4021⟩,⟨(R u21 Z1052 21),(R u101 Z1996 101),(R u63 (R u57 Z3118 57) 63),(R Z4131 u107 107)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2366,Z3598⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u63 Z1557 63),Z2630,Z3915⟩,⟨Z925,(R u100 Z1862 100),(R u120 Z2895 120),Z4042⟩,⟨(R u21 Z1078 21),(R u120 Z2051 120),(R Z3206 u122 122),Z4157⟩⟩,⟨⟨Z147,(R u91 Z1422 91),(R u63 Z2394 63),Z3644⟩,⟨(R u79 (R u75 Z762 75) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2682,(R Z3937 u76 76)⟩,⟨Z969,(R u101 Z1892 101),(R u57 Z2923 57),Z4077⟩,⟨(R u21 Z1140 21),Z2135,(R u120 Z3307 120),(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1487 85),Z2484,Z3746⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3999⟩,⟨Z1019,(R u101 Z1938 101),(R u121 Z2944 121),Z4099⟩,⟨Z1196,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3357,Z1196⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),Z2341,Z3521⟩,⟨(R Z480 u14 14),Z1537,(R Z2589 u122 122),Z3899⟩,⟨Z899,Z1765,(R u63 Z2823 63),Z4026⟩,⟨(R u85 Z1060 85),Z2011,(R Z3155 u127 127),Z4136⟩⟩,⟨⟨(R u65 Z67 65),Z1325,(R u78 Z2370 78),Z3606⟩,⟨(R u78 Z710 78),(R u79 Z1582 79),Z2642,(R Z3922 u76 76)⟩,⟨Z929,(R u100 Z1868 100),(R u120 Z2899 120),Z4047⟩,⟨(R u21 Z1085 21),(R u100 Z2055 100),(R u63 Z3227 63),(R u21 Z1085 21)⟩⟩,⟨⟨(R Z163 u36 36),(R u91 Z1429 91),(R u79 Z2417 79),Z3661⟩,⟨(R u79 (R u75 Z768 75) 79),Z1643,(R u120 Z2686 120),Z3983⟩,⟨Z989,(R u101 Z1901 101),(R u57 Z2927 57),(R Z4084 u107 107)⟩,⟨(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3313 u127 127),(R u85 Z1157 85)⟩⟩,⟨⟨Z396,Z1501,Z2488,Z3756⟩,⟨(R u78 Z819 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z4003⟩,⟨Z1027,(R u37 Z1959 37),(R u121 (R u91 Z3040 91) 121),Z4116⟩,⟨Z1213,(R u100 Z2266 100),Z3417,Z1213⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u91 Z1265 91) 121),(R Z2353 u14 14),Z3545⟩,⟨(R u78 Z503 78),Z1541,Z2594,Z3905⟩,⟨Z904,(R Z1788 u36 36),(R u120 Z2839 120),Z4031⟩,⟨(R u85 Z1065 85),(R u100 Z2042 100),Z3178,Z4143⟩⟩,⟨⟨(R u65 Z71 65),(R Z1338 u122 122),(R u78 Z2374 78),Z3613⟩,⟨(R u78 Z720 78),(R u91 (R u79 Z1591 79) 91),(R u120 Z2674 120),(R Z3927 u76 76)⟩,⟨Z933,(R u37 Z1876 37),(R u120 Z2904 120),Z4068⟩,⟨(R u85 Z1108 85),(R u57 Z2067 57),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1446 u76 76),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨Z795,Z1654,(R u120 (R u100 Z2690 100) 120),Z3989⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1908 37),(R u121 Z2936 121),Z4088⟩,⟨(R u85 Z1170 85),(R Z2166 u122 122),Z3321,(R u85 Z1170 85)⟩⟩,⟨⟨Z403,Z1513,Z2541,Z3811⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,(R Z2776 u56 56),Z4007⟩,⟨Z1038,(R u37 Z1970 37),(R Z3100 u122 122),Z4121⟩,⟨(R u120 Z1217 120),(R u37 Z2281 37),Z3475,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1293,(R u78 Z2359 78),Z3557⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R u78 Z1545 78),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3910⟩,⟨Z921,(R u100 Z1849 100),(R u120 Z2887 120),Z4037⟩,⟨(R u85 Z1073 85),Z2046,(R (R Z3182 u64 64) u190 190),Z4149⟩⟩,⟨⟨(R u1 Z100 1),(R u91 (R u75 Z1375 75) 91),(R u63 Z2385 63),Z3637⟩,⟨(R u79 Z754 79),Z1609,(R u120 Z2678 120),(R Z3932 u76 76)⟩,⟨Z946,(R u37 Z1885 37),(R u120 Z2908 120),Z4072⟩,⟨Z1129,(R u57 Z2080 57),Z3303,Z1129⟩⟩,⟨⟨(R u78 Z288 78),(R u21 Z1458 21),Z2473,Z3691⟩,⟨(R u79 (R u78 Z805 78) 79),Z1658,Z2700,Z3995⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1914 37),(R u121 Z2940 121),Z4093⟩,⟨Z1187,Z2181,Z3327,Z1187⟩⟩,⟨⟨Z459,(R Z1524 u14 14),Z2560,Z3821⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1750 100),(R u120 Z2792 120),Z4014⟩,⟨(R u21 Z1045 21),(R Z1983 u167 167),(R u63 (R u57 Z3106 57) 63),(R Z4126 u107 107)⟩,⟨Z1222,(R Z2299 u173 173),Z3495,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
