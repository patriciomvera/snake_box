import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2753081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771959336) (lf 57349) (lf 57349)) (lf 127005875298439) (lf 118761216065732) (lf 1957999)) (node (node (lf 11342520453) (lf 17046683755) (lf 11342520453) (lf 11342520453)) (lf 15906218125) (lf 1712335) (lf 17114816731)) (node (lf 3691175955) (lf 9002839869819446395028) (lf 6510321755) (lf 3195179)) (node (lf 270365) (lf 8523341879) (lf 59930430972003) (lf 9663963152))) (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 1794255) (lf 16040960209)) (node (lf 11745239183) (lf 16040452263) (lf 712787) (lf 69827243532351)) (node (lf 2214780949) (lf 855785096552530070) (lf 53332690034775) (lf 3178821)) (node (lf 417827) (lf 4094042145) (lf 1062975421309026468) (lf 10940022812))) (node (node (node (lf 13221666949) (lf 876611) (lf 13221666949) (lf 13221666949)) (lf 385069) (lf 14832738501) (lf 811091)) (node (lf 7674638256168252850312) (lf 11879686313) (lf 1761367) (lf 17249018081)) (node (lf 12550627475) (lf 4228341811) (lf 15101321431) (lf 3244369)) (node (lf 99517413531813) (lf 6778626117) (lf 495453140528185382) (lf 12080021539))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 7449731087) (lf 16712114357)) (node (lf 1220629) (lf 12282388627) (lf 136904298930391) (lf 3227927)) (node (lf 14966595739) (lf 4094124085) (lf 53332622835744) (lf 3228009)) (node (lf 56628540153895) (lf 14430101703) (lf 909419) (lf 1925155)))) (node (node (node (node (lf 548871) (lf 12080144436) (lf 548871) (lf 548871)) (lf 8486322024707295297670) (lf 118761216049288) (lf 13503516619794991923246)) (node (lf 9887797121271134789636) (lf 4228259887) (lf 14027448465) (lf 8255283293)) (node (lf 5838921751) (lf 30239992635415) (lf 6510321693) (lf 3326251)) (node (lf 270353) (lf 11732696719070832541742) (lf 59930162520101) (lf 100065222246416))) (node (node (node (lf 4630585349) (lf 12214689846) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 1053962173398220994) (lf 17248919761)) (node (lf 13892968591) (lf 8781505959783715618958) (lf 5839151123) (lf 69827176415294)) (node (lf 2147663892) (lf 101717107974313) (lf 69825498701903) (lf 3162439)) (node (lf 1466531) (lf 4161142816) (lf 1892455) (lf 10469531676))) (node (node (node (lf 1543577607) (lf 16643981379) (lf 1543577607) (lf 1543577607)) (lf 483375) (lf 14832738445) (lf 2056437)) (node (lf 1812111379) (lf 1466419) (lf 47834259308566) (lf 3195139)) (node (lf 88521223397525) (lf 4501284810151336230938) (lf 140202699612375) (lf 3244383)) (node (lf 125906229469349) (lf 15369609413) (lf 130857387704518) (lf 548899))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 16040730831) (lf 141303956054201)) (node (lf 1946329093) (lf 32988906012708) (lf 1794139) (lf 3326235)) (node (lf 12819062935) (lf 499757) (lf 9445746397716005191888) (lf 3309933)) (node (lf 56628540137479) (lf 14430036103) (lf 1958123) (lf 16644333688)))) (node (node (node (node (lf 1204357) (lf 125356405981236) (lf 1204357) (lf 1204357)) (lf 57727112241189) (lf 745539) (lf 16040911023)) (node (lf 112710479126669) (lf 4228243471) (lf 15101206733) (lf 8188166236)) (node (lf 12282159251) (lf 30239925518358) (lf 761885) (lf 3195187)) (node (lf 10805813393) (lf 12819292335) (lf 59930162274341) (lf 123154966773776))) (node (node (node (lf 9463472261) (lf 14362001475) (lf 9463472261) (lf 9463472261)) (lf 101716168319113) (lf 7315529805) (lf 140753462198448)) (node (lf 1771031555610981269512) (lf 3288703017) (lf 981902380672499858) (lf 1153061709118554334)) (node (lf 1270046982634954770) (lf 101717040857256) (lf 12913288357932669026382) (lf 3342663)) (node (lf 55528357437477) (lf 581699) (lf 61029808365639) (lf 125354795368476))) (node (node (node (lf 2617434119) (lf 123159664394326) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 5436465223) (lf 2056419)) (node (lf 5570224147) (lf 3959873587) (lf 118211661586583) (lf 3293443)) (node (lf 103914386137229) (lf 16845889723) (lf 14967038159) (lf 3342687)) (node (lf 125905692565637) (lf 1026932878448541828) (lf 66527500755045) (lf 14362001443))) (node (node (node (lf 2751537157) (lf 136354743648356) (lf 2751537157) (lf 2751537157)) (lf 11879686309) (lf 16040845519) (lf 140754200232120)) (node (lf 1946329093) (lf 103916265447589) (lf 8255168603) (lf 3309861)) (node (lf 855771900466610318) (lf 103916399665309) (lf 9445746397715736690848) (lf 3244399)) (node (lf 100617059377319) (lf 8486466157489704943750) (lf 7315693645) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 136351522422836) (lf 1335431) (lf 1335431)) (lf 468400752277372964) (lf 1679555) (lf 140203773452495)) (node (lf 918828891648401540) (lf 12819243183) (lf 15101206673) (lf 7248511036)) (node (lf 14429642887) (lf 101717107859607) (lf 123160135155868) (lf 3326259)) (node (lf 123156108116112) (lf 1144019321196298414) (lf 486444291670442020) (lf 15771762704))) (node (node (node (lf 10000375941) (lf 15301640259) (lf 10000375941) (lf 10000375941)) (lf 792726454291169416) (lf 5167947789) (lf 140753327751344)) (node (lf 97317584773257) (lf 97318524493969) (lf 6174687300) (lf 1148555359906676926)) (node (lf 12550643867) (lf 1531963) (lf 140202833862875) (lf 3260747)) (node (lf 55528894341157) (lf 1630403) (lf 495453140528414790) (lf 136349911810076))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 7449731143) (lf 1859763)) (node (lf 10403111059) (lf 12282405043) (lf 972895731106496662) (lf 3326217)) (node (lf 8117414157133615939732) (lf 1548349) (lf 53332690051153) (lf 3309923)) (node (lf 1368103) (lf 56630151012359) (lf 1621353597059760168) (lf 15301640227))) (node (node (node (lf 9731907719) (lf 136354877866086) (lf 9731907719) (lf 9731907719)) (lf 12684992677) (lf 53331750412305) (lf 1007675)) (node (lf 99516339626117) (lf 134702322458773) (lf 14698569883) (lf 3260711)) (node (lf 999903581619536014) (lf 1564735) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 127005875314855) (lf 14564335815) (lf 15906676909) (lf 123156577386536))))) (node (node (node (node (node (lf 155653) (lf 136350717116456) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 114362498449544) (lf 69826438291535)) (node (node (lf 11342585993) (lf 17047576702) (lf 11342585993) (lf 11342585993)) (lf 8707709976289488437388) (lf 14027448465) (lf 17114816699)) (node (lf 5838659603) (lf 9002857884217955877012) (lf 761947) (lf 3244331)) (node (lf 6509830173) (lf 8523341871) (lf 57731139264581) (lf 10939924496))) (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 1925327) (lf 17248936145)) (node (lf 13892722831) (lf 12819226767) (lf 745555) (lf 69826438225983)) (node (lf 1543675913) (lf 828762948696850582) (lf 69825498701915) (lf 3227973)) (node (lf 811043) (lf 34088887386144) (lf 1099004218327990436) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 1925187) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 15906480325) (lf 811059)) (node (lf 7674638256168252833928) (lf 11879686289) (lf 52232641372183) (lf 141304291852512)) (node (lf 981886983818403986) (lf 4228341787) (lf 140202833862863) (lf 3293521)) (node (lf 95119098552453) (lf 5167947781) (lf 495452590436827174) (lf 12080930868))) (node (node (node (lf 13355901063) (lf 15033262176) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 4058707078566841466894) (lf 16443547829)) (node (lf 1946329107) (lf 12550824083) (lf 16711885015) (lf 3277079)) (node (lf 10805764239) (lf 4094074925) (lf 53332488618016) (lf 3342697)) (node (lf 56627600613383) (lf 15503843527) (lf 876643) (lf 1335403)))) (node (node (node (node (lf 548883) (lf 13087703092) (lf 548883) (lf 548883)) (lf 1384489) (lf 647245) (lf 13503584176538449985582)) (node (lf 86321394720901) (lf 7449485359) (lf 15101206733) (lf 8255283261)) (node (lf 47832446984211) (lf 34638307581975) (lf 6510321741) (lf 3178801)) (node (lf 6509830161) (lf 12819325111) (lf 55531981545509) (lf 9664225296))) (node (node (node (lf 2483200005) (lf 15772074038) (lf 2483200005) (lf 2483200005)) (lf 101716168335497) (lf 1679437) (lf 17248919729)) (node (lf 927837190414786694) (lf 1450033) (lf 14698602707) (lf 69826371108926)) (node (lf 1476558856) (lf 136901614297269) (lf 69825364451415) (lf 3211591)) (node (lf 1859747) (lf 4026925088) (lf 57731273482311) (lf 13087506460))) (node (node (node (lf 2617319431) (lf 16644595832) (lf 2617319431) (lf 2617319431)) (lf 876591) (lf 15906480269) (lf 2007267)) (node (lf 3422724115) (lf 3691421747) (lf 51682885550102) (lf 3227907)) (node (lf 103914654638235) (lf 12819341499) (lf 14967070935) (lf 3277151)) (node (lf 125905424130181) (lf 13758931077) (lf 130857387704486) (lf 1597475))) (node (node (node (lf 1140924423) (lf 126459138850916) (lf 1140924423) (lf 1140924423)) (lf 4094009381) (lf 14966972615) (lf 140754200461528)) (node (lf 237589) (lf 32988906012692) (lf 6376104027) (lf 3178789)) (node (lf 12819062927) (lf 499741) (lf 8302034753247350751392) (lf 3342701)) (node (lf 88858040197222780681601030) (lf 15503777927) (lf 1925347) (lf 17046683683)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 876635) (lf 17114718415)) (node (lf 95118293049477) (lf 7449600047) (lf 123709085556881) (lf 8188166204)) (node (lf 14429642899) (lf 34088551759894) (lf 6241755165) (lf 3227955)) (node (lf 15100813469) (lf 140200551833775) (lf 486445941139456068) (lf 125353990062096))) (node (node (node (lf 10000343173) (lf 14362894422) (lf 10000343173) (lf 10000343173)) (lf 101716705222793) (lf 5436448781) (lf 130857723101360)) (node (lf 2951623176328392572936) (lf 3288702993) (lf 6241804357) (lf 1153061709118554302)) (node (lf 1270064574820999186) (lf 136351858475188) (lf 12913288357932668993614) (lf 3162443)) (node (lf 29139809902597) (lf 680003) (lf 61029808365607) (lf 126454307012636))) (node (node (node (lf 4764917767) (lf 125358687682646) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 6376005711) (lf 2056403)) (node (lf 3025491222364862709779) (lf 3691405331) (lf 122609976533143) (lf 3326211)) (node (lf 121508719730829) (lf 12550824091) (lf 17114587351) (lf 3162467)) (node (lf 125906229436549) (lf 1630279) (lf 57731273498665) (lf 14362632278))) (node (node (node (lf 2751602697) (lf 139653278580836) (lf 2751602697) (lf 2751602697)) (lf 12685025453) (lf 16040714383) (lf 2056315)) (node (lf 3557007381) (lf 134702859493557) (lf 4501428942933745877018) (lf 3326245)) (node (lf 999887088542466190) (lf 103915996946589) (lf 9445746396616225063072) (lf 3285391)) (node (lf 96218610196615) (lf 14027382981) (lf 7315693613) (lf 11274838056)))) (node (node (node (node (lf 1597575) (lf 139650057355316) (lf 1597575) (lf 1597575)) (lf 468396903785332744) (lf 1794253) (lf 140203773452463)) (node (lf 918828892453707908) (lf 16040468655) (lf 1712273) (lf 2089087)) (node (lf 14429905047) (lf 100617327796375) (lf 121510666272924) (lf 3211583)) (node (lf 1335331) (lf 4228358193) (lf 486445941139210276) (lf 136349106503696))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (lf 828755251310133384) (lf 7315628109) (lf 1007715)) (node (lf 6493974569610265067656) (lf 11879702697) (lf 6174687252) (lf 17249067257)) (node (lf 14698127515) (lf 4228358203) (lf 15101321435) (lf 3293515)) (node (lf 88253503491431971867082756) (lf 1728707) (lf 495453140528414758) (lf 139648446742556))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 5302181903) (lf 1728691)) (node (lf 14161207443) (lf 12550840499) (lf 999917878962077846) (lf 3178765)) (node (lf 8117414157133615939724) (lf 4094124085) (lf 53332690051105) (lf 3342691)) (node (lf 30239724216359) (lf 56630687883271) (lf 1621361843598311464) (lf 15302156388))) (node (node (node (lf 11342520455) (lf 139653412798566) (lf 11342520455) (lf 11342520455)) (lf 11611185293) (lf 53331750395921) (lf 8523833435)) (node (lf 85771907383428) (lf 6936804533563976614036) (lf 9224371956933029675162) (lf 3309863)) (node (lf 999903581216882830) (lf 4228341815) (lf 15504023779) (lf 3187075)) (node (lf 127004935774343) (lf 14564253833) (lf 15906480301) (lf 125355600674856))))) (node (node (node (node (node (lf 548869) (lf 139649252048936) (lf 548869) (lf 548869)) (lf 8486322024707362447522) (lf 118760544960648) (lf 69826438291503)) (node (node (lf 756683911430455428) (lf 139654620758136) (lf 756683911430455428) (lf 756683911430455428)) (lf 1433647) (lf 15101206735) (lf 16846119099)) (node (lf 3691175943) (lf 9002857885867424645268) (lf 6510321741) (lf 3260715)) (node (lf 2214830097) (lf 69823216705591) (lf 57731139264549) (lf 92368640737296))) (node (node (node (lf 1409359877) (lf 125356540198966) (lf 1409359877) (lf 1409359877)) (lf 92919941079177) (lf 1794243) (lf 17248936113)) (node (lf 11745222791) (lf 16040583343) (lf 679955) (lf 69827176546398)) (node (lf 2214780937) (lf 855785096552431766) (lf 53332690001999) (lf 3293509)) (node (lf 1351843) (lf 4161241136) (lf 9003074083391570215076) (lf 98966515908636))) (node (node (node (lf 7231862348606289805445) (lf 1597547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 876589) (lf 13758931085) (lf 679987)) (node (lf 1204243) (lf 11879653521) (lf 51682885648454) (lf 3162371)) (node (lf 1286173) (lf 8254906427) (lf 15101321423) (lf 3342673)) (node (lf 125905692598437) (lf 6778560517) (lf 127008828350631) (lf 12214255651))) (node (node (node (lf 13356032135) (lf 15772418144) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 14027448519) (lf 2039929)) (node (lf 172051) (lf 1482805) (lf 16711950553) (lf 3162395)) (node (lf 12819112087) (lf 499765) (lf 141302345490649) (lf 3178861)) (node (lf 30239724199943) (lf 13893165191) (lf 1007723) (lf 1925283)))) (node (node (node (node (lf 9518817198302440767492) (lf 117659824472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 745549) (lf 17114718439)) (node (lf 95117487743109) (lf 4228243495) (lf 1712333) (lf 8255152189)) (node (lf 47832446984199) (lf 34088551858214) (lf 6510321693) (lf 3309873)) (node (lf 794657) (lf 140200551866551) (lf 59930430971973) (lf 13087408144))) (node (node (node (lf 4630683653) (lf 136351656640566) (lf 4630683653) (lf 4630683653)) (lf 101716705222821) (lf 5436448837) (lf 17248690353)) (node (lf 1187857) (lf 3288719401) (lf 14430134419) (lf 141304358985967)) (node (lf 2147663880) (lf 136901614297257) (lf 69825364418639) (lf 3227975)) (node (lf 1351717) (lf 1597507) (lf 61029942616135) (lf 117658213859356))) (node (node (node (lf 4764803079) (lf 17046683715) (lf 4764803079) (lf 4764803079)) (lf 876603) (lf 8707854109071898083468) (lf 2007251)) (node (lf 1812127763) (lf 3959857203) (lf 119311441748167) (lf 3252619)) (node (lf 86322065875085) (lf 16845873339) (lf 17114587355) (lf 3293535)) (node (lf 99517413499013) (lf 15369543813) (lf 127008761233574) (lf 1335363))) (node (node (node (lf 2751537159) (lf 15301697636) (lf 2751537159) (lf 2751537159)) (lf 7315234853) (lf 16040714439) (lf 140754200461496)) (node (lf 172037) (lf 29140413874196) (lf 8255152219) (lf 3227941)) (node (lf 14966841499) (lf 4094074925) (lf 9445746397716005191840) (lf 3162479)) (node (lf 88859811084653856798556166) (lf 118211393151111) (lf 2056427) (lf 17046986878)))) (node (node (node (node (lf 1597573) (lf 12080472116) (lf 1597573) (lf 1597573)) (lf 57727649128485) (lf 12175328519692063703106) (lf 17114718383)) (node (lf 112710479093893) (lf 4058562945784431820814) (lf 14027432081) (lf 8188035132)) (node (lf 118209782145171) (lf 105015777091751) (lf 123709890977949) (lf 3277107)) (node (lf 15100813457) (lf 17114325175) (lf 486445941139456036) (lf 126453501706256))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (lf 6789194545579406164104) (lf 6241755205) (lf 1153052362329948336)) (node (lf 97316511015053) (lf 3288670225) (lf 5570600981) (lf 1153061709118423230)) (node (lf 1270064576834273307) (lf 136351858475176) (lf 12913288357382577635406) (lf 3195211)) (node (lf 55528894308389) (lf 811075) (lf 56631493189671) (lf 10469859356))) (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 7449747535) (lf 2056371)) (node (lf 10134659219) (lf 3959840787) (lf 999917878962176198) (lf 3350935)) (node (lf 6936696433977169445004) (lf 16845856923) (lf 17114587343) (lf 3195235)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 66527500754985) (lf 15033172003))) (node (node (node (lf 9740061023700435124228) (lf 15435915366) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686285) (lf 8781650092566125265038) (lf 1040507)) (node (lf 3556941829) (lf 101716973625493) (lf 16846135515) (lf 3211559)) (node (lf 999903581619568790) (lf 103916332548268) (lf 1859683) (lf 3309935)) (node (lf 127005338443943) (lf 14564253893) (lf 13429720636300764741676) (lf 13087604776)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 468400752277372936) (lf 1925325) (lf 9372022478413690945710)) (node (lf 25839664226311) (lf 12819226791) (lf 15101206673) (lf 69827243663455)) (node (lf 118209782145159) (lf 105015642742935) (lf 123160135041180) (lf 3277119)) (node (lf 303139) (lf 4228358177) (lf 1099008066820260036) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 15435874371) (lf 13221601413) (lf 13221601413)) (lf 828759099802173576) (lf 14027432133) (lf 1007699)) (node (lf 7674566190327676371080) (lf 11879702673) (lf 5503483924) (lf 141304358969569)) (node (lf 120407060603027) (lf 4094124083) (lf 123710025162959) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 1859779) (lf 4058752127208773959718) (lf 11274616867))) (node (node (node (lf 11208351879) (lf 139652339056726) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 7449862223) (lf 1126034062429536434)) (node (lf 14161240211) (lf 12148170899) (lf 999917328870719638) (lf 3244301)) (node (lf 8117414155484147122316) (lf 4094124061) (lf 53332622934096) (lf 3178857)) (node (lf 56628003282983) (lf 12027664488512300269574) (lf 1925227) (lf 15435874339))) (node (node (node (lf 92918464454789) (lf 16643981419) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 1513254010252525584) (lf 8523833403)) (node (lf 98966046916740) (lf 9002857885867424759972) (lf 1810525) (lf 3326247)) (node (lf 1318945) (lf 8523341883) (lf 8634112179769926238370) (lf 3219847)) (node (lf 100617059360903) (lf 14564335813) (lf 130307497500845) (lf 126455112319016))))) (node (node (node (node (node (lf 286727) (lf 100067638165556) (lf 286727) (lf 286727)) (lf 8486285992611741450374) (lf 118761216065672) (lf 13503584176538450182222)) (node (lf 9887797121270329483268) (lf 3288719399) (lf 123709085573265) (lf 1144052309766652090)) (node (lf 5838659591) (lf 1499191) (lf 794717) (lf 3309867)) (node (lf 6509830173) (lf 69823216672815) (lf 59930162520133) (lf 98965710602256))) (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 101716705222823) (lf 1925339) (lf 16040730801)) (node (lf 13892706439) (lf 16040452239) (lf 6107619411) (lf 69827176546366)) (node (lf 2214764553) (lf 855784546461073558) (lf 69825498701911) (lf 3342661)) (node (lf 1368227) (lf 4161241120) (lf 1099008066820014244) (lf 100066027552796))) (node (node (node (lf 1105927) (lf 1925315) (lf 1105927) (lf 1105927)) (lf 385059) (lf 15906611405) (lf 67076786634802)) (node (lf 1543675923) (lf 797232803100295312) (lf 51682885648406) (lf 3187075)) (node (lf 3394471143134332092428) (lf 3959840795) (lf 17114603743) (lf 3211615)) (node (lf 99517145063557) (lf 11953940561512599404548) (lf 131407143297191) (lf 12215148598))) (node (node (node (lf 7305658333200028598407) (lf 136354475212896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 14966989007) (lf 141303956283609)) (node (lf 3556941843) (lf 33538661834789) (lf 136354476007638) (lf 3293467)) (node (lf 10403111055) (lf 4094009373) (lf 141302345474265) (lf 3195245)) (node (lf 56628540203047) (lf 15503909063) (lf 1941739) (lf 16643981347)))) (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 745551) (lf 16040911055)) (node (lf 95118293082253) (lf 7449468967) (lf 14027432081) (lf 7315628093)) (node (lf 10256777044238822162438) (lf 34088551858198) (lf 761933) (lf 3162419)) (node (lf 6509830161) (lf 17114325179) (lf 57731139018789) (lf 117657408552976))) (node (node (node (lf 4630814725) (lf 139650191573046) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 6241787981) (lf 140753462198480)) (node (lf 44533509398537) (lf 3288719377) (lf 14698569875) (lf 141304358887615)) (node (lf 2147647496) (lf 136901614280873) (lf 12913153249393756520526) (lf 3293511)) (node (lf 29140078370853) (lf 565315) (lf 57731273252903) (lf 123155772080156))) (node (node (node (lf 4764852231) (lf 17047249022) (lf 4764852231) (lf 4764852231)) (lf 10994736881380318609442) (lf 1695823) (lf 2007219)) (node (lf 3422740499) (lf 3557187603) (lf 122610110881991) (lf 3260675)) (node (lf 103914386186381) (lf 12819325083) (lf 140202699579599) (lf 3318163)) (node (lf 125906229502117) (lf 125907840311429) (lf 130857387475110) (lf 1597603))) (node (node (node (lf 1140924421) (lf 15772450916) (lf 1140924421) (lf 1140924421)) (lf 7315365933) (lf 13893165199) (lf 136905573990584)) (node (lf 434197) (lf 32988905898004) (lf 6376087635) (lf 3260709)) (node (lf 14966841487) (lf 4094074909) (lf 9445746397716005126304) (lf 3211631)) (node (lf 88859811120685952352403462) (lf 127008023044231) (lf 1941613) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 15772057652) (lf 1204359) (lf 1204359)) (lf 216195324652584968) (lf 1695949) (lf 16040714415)) (node (lf 112711552966797) (lf 11879702695) (lf 1843409) (lf 67077457805372)) (node (lf 12282159239) (lf 105015777091735) (lf 123709890863261) (lf 3309875)) (node (lf 123705863938193) (lf 17114325167) (lf 468429893160960036) (lf 9664552976))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 828759099802173604) (lf 7315497029) (lf 140753461969072)) (node (lf 97316511015049) (lf 11215841098488869093392) (lf 6241689621) (lf 1153061708313116862)) (node (lf 10537361555) (lf 136351858458792) (lf 123710025195735) (lf 3244363)) (node (lf 55528088969221) (lf 1614019) (lf 61029808136231) (lf 15771861020))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 6375989319) (lf 1859795)) (node (lf 14161191059) (lf 92484965266054652776169490) (lf 999917878962176150) (lf 3227913)) (node (lf 8117288054694580748428) (lf 9224227824150620029082) (lf 1843297) (lf 3228003)) (node (lf 8412490009117514285188) (lf 47834057990151) (lf 66527500738601) (lf 15033720928))) (node (node (node (lf 92918464454791) (lf 15772467302) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 1712209) (lf 1007707)) (node (lf 99516339626131) (lf 134702859460773) (lf 16846151899) (lf 3227943)) (node (lf 999903581619568782) (lf 103916332482716) (lf 6913040483) (lf 3342703)) (node (lf 100616656707719) (lf 13356277897) (lf 15906676941) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 468400752277356552) (lf 1695939) (lf 17248936173)) (node (lf 9731956871) (lf 11745419407) (lf 1728595) (lf 69827243663423)) (node (lf 963870385950048390) (lf 855785096552530086) (lf 1826911) (lf 3350935)) (node (lf 319523) (lf 4228259873) (lf 1099008066820260004) (lf 10469269532))) (node (node (node (lf 11074183301) (lf 15436636262) (lf 11074183301) (lf 11074183301)) (lf 828759099802157192) (lf 15906513101) (lf 1007667)) (node (lf 7674638256168252850316) (lf 97318390276241) (lf 6174572564) (lf 17249067233)) (node (lf 120409073885339) (lf 8254890043) (lf 140202833862871) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 1613893) (lf 468430992672604198) (lf 11275624488))) (node (node (node (lf 13355835527) (lf 125359358771296) (lf 13355835527) (lf 13355835527)) (lf 1925307) (lf 6375989263) (lf 16712114405)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 15101272279) (lf 3326221)) (node (lf 8117414157133615890572) (lf 499771) (lf 53332622934048) (lf 3211625)) (node (lf 30239321546759) (lf 12027736546106338197510) (lf 893035) (lf 15436374118))) (node (node (node (lf 9731907717) (lf 16644923512) (lf 9731907717) (lf 9731907717)) (lf 15906349229) (lf 15101206735) (lf 8255135803)) (node (lf 1237015) (lf 9002857885867424759956) (lf 6510321755) (lf 3162411)) (node (lf 2214830097) (lf 4228309039) (lf 1876069) (lf 85771570872336)) (node (lf 127005875364007) (lf 14564237449) (lf 1067481769849749676) (lf 11275165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x221e1ea85250989 0xbee17d864f0609 0xc1607c81cd06e6 0xbea444c2d90641) (w 0x1aa2445c0f9038e 0x1284263488d8cea 0x9e413d8154911f 0x1a4431e84b89123)) (q (w 0x225631e86a89127 0xbaa44bc66307a1 0x135244cc2cb01de 0x190c188489b8a9e) (w 0x142c2af489d8b7e 0x1b4038800c913f 0x168432585a69143 0xa9e15380aa8b43))) (q (q (w 0x4a22d3c6590b95 0x194c35848a38212 0x229e31f830e914b 0x22a62a2853b0851) (w 0x12ea455c645098d 0x8c417f48ad8942 0x3dc0aa48af8606 0xf8426d48b1826e)) (q (w 0xc5410448b38a7a 0x1dcc37c48b5853a 0x22de197866e8df3 0xaa245cc5770b71) (w 0x1df439a48bb8c2a 0x22fe1cb8260917b 0xc92460c77d0e01 0xe5419048c3872a)))) (q (q (q (w 0x231e1f385cc918b 0x1a92464c3e709b1 0x2312465c4c50c7a 0xfa426d48cd85b2) (w 0x7244378260919f 0x1aa2468c1a50382 0x7ec03348d38702 0x235e2e8885e91ab)) (q (w 0x15ca46cc1c104c1 0xb2c17648db892e 0x237e13e826091bb 0x1054383874f0e75) (w 0x185413048e1849e 0x7dc19148e38bd2 0x239e16e82fe91cb 0x118622d84611195))) (q (q (w 0xbea465c3e90041 0xde419048e98382 0x93c36a870891d7 0x19bc32684d88e13) (w 0xde41d448ed87d2 0x1b863bc86e091df 0x23c6202843d080d 0x82479c27104c1)) (q (w 0x1362425c7e91096 0x7e42e748f587d2 0x23e61c6826091ef 0x232a47dc32f0cd9) (w 0x128425e48cb8772 0x23fe2a084da91fb 0xc8a480c67b0d51 0x191425e49038cb6))))) (q (q (q (q (w 0x1c1e383824e920b 0x1872483c1fb0479 0x110c317490988da 0x12bc09e84fa9217) (w 0x2436160823e827b 0x51a487c39502f1 0xc8c3e349118a1a 0xc4a489c1a70352)) (q (w 0x1aec42e49158702 0x246616582ea922f 0x245a48dc1b505dd 0x1a5248bc6950cea) (w 0xe04186491d8cea 0x2486342865c923f 0xc32491c63f0d29 0x22f43b7492586f2))) (q (q (w 0x24a63048927882a 0x234a495c1ad0431 0x149c496c91f0c7e 0x24c63bc86ca925f) (w 0x1cda499c00d0e06 0x24c620a800d1262 0x1cda46cc8d90601 0x18ec2ca49358ef2)) (q (w 0x24e616c8300926f 0x158a49dc5270989 0xe041d4493d831e 0x2506321830c927f) (w 0x167a4a1c2cb0619 0x6d42cb49458392 0x5cc1a78398928f 0x1b54369494982f2)))) (q (q (q (w 0x1b5616e80de8da7 0x167c315c62b047d 0x164a4a5c32f0392 0x9824a6c4b90c82) (w 0xc0417f838b04f2 0x824a7c2d91112 0xb7c32e495181ee 0x255603f840892a7)) (q (w 0x862473c0f711cd 0xb7c1304957836a 0x12ec064813092b3 0x4c633a86908193) (w 0x12f24adc3811285 0xfe431b495d8c82 0x2586101829712bf 0x141c4b1c18d0abd))) (q (q (w 0x22624b3c51f12cb 0xd94175496986ca 0x25b607784ba92d7 0x18c423285fb0851) (w 0x89c232c3b90c6e 0xa74336820304c2 0x17b432486810d06 0x69c4b386b10d6e)) (q (w 0x18ba4b7c5c700ca 0x19ac13083f90bf6 0x192434086830852 0x1adc359846b0bda) (w 0x69c4b8c3b9062a 0x18dc13b862e92e7 0x19241ca86b284ef 0x25bc0ff89730cda)))))) (q (q (q (q (q (w 0x133c358496f8b8e 0x133e33686710c92 0x25ce31782770bfd 0x25d614b82270405) (w 0x9821fcc3f90c5d 0xd941d549778d06 0xcbc4ad880c92f3 0x7640d388210406)) (q (w 0x25ee08484ca92b7 0x25e24bec54b09ad 0x3fc096497f8556 0x1a442f783f89303) (w 0x18c21fcc6750a0e 0xfe433849838bde 0xf9c4ad43f98b8e 0x1940ec83f9125e))) (q (q (w 0x7e4330880703ea 0x256e07587a487f3 0xfe633083f91035 0x4c24c2c4770ac5) (w 0xcbc113881b1306 0x141c2e383f90cda 0x23ee33088fa87f3 0x167c4c1c5ef0d21)) (q (w 0x26264b483f8930f 0x19d44c5c3650d29 0x7e42838989105e 0x1b2c00643f987f2) (w 0x197c4c349898d9a 0x18fc0d681b510e6 0x141c1b282eb05de 0x263e32f859c931b)))) (q (q (q (w 0xfe42e2898d1009 0x12ea2e2c0ef12de 0x2646176898d8c8a 0x264e33a85071315) (w 0x63409745c58b8a 0x265e09c8174932b 0x20344ccc4a11275 0x198440d899b87ce)) (q (w 0xf4c4cd499d87a6 0x1a4431f83109337 0x2686039812c933f 0x206c4b0c32b12c1) (w 0x19ac2e38065034e 0x25844cd49a38cda 0x2674335866d1346 0x69c4b783f90b8a))) (q (q (w 0xc4a1fcc5c700ca 0x12ac49045c581fe 0x25be2f7863292c3 0x1a424cdc0ff0251) (w 0x2564190499d886e 0x12fa4acc1a703fe 0xb6417e49a381c2 0x222c16e8020934b)) (q (w 0x7d413049a785fe 0x26ae07788dc9353 0x2692499c933049d 0xcac49c49ad839e) (w 0x3bc31f82ea9273 0x1fbc4c5c98b06ca 0x26c6283898a935f 0x1a424d9c703049d))))) (q (q (q (q (w 0x1a424dac4bb0c7a 0x1cdc20a49b78c7e 0xdcc1b882608e6f 0x269e19789a71373) (w 0x17b432a834d11b1 0x26ee31e869491b3 0x142425f49bd8972 0x270601f82fe937f)) (q (w 0xbb24e1c27905fd 0x3bc4ad49c581de 0x271e047828292b7 0xd5a4e4c32b1349) (w 0xcac44449cb8272 0x273e31f86a8939b 0x141425c49d1923e 0x1b1c362800c93a7))) (q (q (w 0x1b1e0c6812c8d8b 0x12ea4eac1090991 0xfc4a849d78a12 0xcac4dc89c905fe) (w 0x14242af495185b2 0x276e1ca86b893b3 0x206c2af89dd8a3e 0xf4c4d8818d1332)) (q (w 0x198432485070b8e 0x27864c5880c93bf 0x277e330850713be 0x2786330850713c1) (w 0x201c49786bb1035 0x19844ef89e11362 0x12844ea492f83b2 0x25de2f6897693bf)))) (q (q (q (w 0x25443dd80eb0975 0x220c40d882f03fe 0xf4c1dc89df0d76 0x24bc2838065034e) (w 0x26661e989990942 0x1a044f0c54d0d71 0x26664d8899893c7 0x279635d891f10b9)) (q (w 0x26324f3c51f0abd 0x76441089e50a0e 0x26361f383f91332 0x18f44f2c36b0d29) (w 0x7fc4a887ad0976 0x1940d383b9131a 0x203442c892f0a0e 0xf9c1fc89991362))) (q (q (w 0x69c0ff8950931b 0x69c4d3820292a3 0x27a6082812c934f 0x1b3436588a1001a) (w 0xd7c12787030d97 0x20c4283891706d2 0x1fdc0c688570fa2 0x20844d3828503ea)) (q (w 0x3b407587ad12a2 0x20344c680e101ca 0x24bc4cc88591362 0xfe41f380650772) (w 0x1b3609d842887f3 0xc4a381c1a712e9 0x128426448a186f2 0x24be4af866a922f))))))) (q (q (q (q (q (q (w 0x4b24a8c2cb0621 0x1dec375495f80d2 0x1324322831092eb 0x2666293855e931b) (w 0x1d1a4d3c3650d25 0x2fa460c24f1182 0x248c17549eb811e 0x1b963bd86e493db)) (q (w 0x25ba4f7c6bb105d 0x4244c649f18556 0x27d616180be93e7 0x20124fbc91b0f61) (w 0x37a4fcc7f70a4e 0xe3c35c49fb826e 0x27fe07084ba93fb 0x1972500c5070d29))) (q (q (w 0x1d1a1a9c35506a6 0x14d41aac415117a 0x80c1c686b8917b 0xe360d3825b0d06) (w 0x2aa4fec68313f9 0xad41d540ab853e 0x281613c83769407 0x234a503c0db0961)) (q (w 0x282e2938a098cea 0xa743598649125d 0x19438181a70406 0x13f40be856e925f) (w 0x1a042328976941b 0x28460d38a0f8bda 0x7d450885470d61 0x1942e38703125e)))) (q (q (q (w 0x208c4bd88509427 0x2844358851f1426 0x7d4032870307a6 0x28462e383f9125e) (w 0x69c2a98a0f0d61 0x1c0c49781f51422 0x25c2381c5c700ca 0x171c0d3870303fe)) (q (w 0xe544bd88228e07 0x1ac428f84e510a2 0x19c426786490d66 0x171c1e987030cda) (w 0x277c42e44cf87f2 0x133c41783d307ce 0x1984195866c8e07 0x25c607782ee925f))) (q (q (w 0x21cc507c365036a 0x19aa509c65f1423 0x206c5098a1589ca 0x1c0c0fc8805125e) (w 0x133e1fc84cf10d2 0x5e40ba846f0d99 0x15aa366c3b91152 0x1b0443447038a82)) (q (w 0x133c35d84cf07f2 0xdac0c083aa899f 0x4440a0817a9153 0x144434a41418716) (w 0xbb432185949427 0x285e28888ac85db 0x286631b843f0c61 0x17ac4238a070cb9))))) (q (q (q (q (w 0x1e9a503c5ed084e 0x3ac50b4a1b81d6 0x287e32c85a4943b 0x12ea510c0a10181) (w 0x1b043364a238a22 0x289e2bd85cc944b 0x270616c89c11391 0x93c0df89750dfd)) (q (w 0x12ac29b84d492eb 0x45425684d89453 0x28b607082fe9457 0x284a517c5470d69) (w 0x1941914a318cea 0x18144704a3380c6 0x19042df4a358c06 0x28e62bd85ca946f))) (q (q (w 0x240c190829d040d 0x12142b849038cb6 0x28f628b85729477 0x281251fc65f0cdd) (w 0x281618082ff0696 0x1322520c1ff063d 0xd417d4a37946e 0x18042e44a438066)) (q (w 0xc740308202948b 0xa644794a47853a 0x292602d85cc91e7 0x292e325865905f9) (w 0x293632586590601 0x32527c4970c6d 0x14fc26d46d38da6 0x294e02c832294a3)))) (q (q (q (w 0x30252ac2010645 0x2840bc4a578932 0x296e04f80c094b3 0x18e247cc39311f1) (w 0x96c1bb4a5d892e 0x297e288869884b7 0x298633181d30601 0xc8a531c2a1063d)) (q (w 0x299616c8889053a 0xc02533c5770b75 0x14fc26b49c39386 0xc9414f817894d3) (w 0x23e44444a6b8722 0x29be24e80c294db 0x16fa538c03b02bd 0x29944a74a738aee))) (q (q (w 0x29d60518474929f 0x2ea53bc497080d 0x3ea53cc05900ba 0xc7a53dc017001e) (w 0xf242ce4a7d80c2 0xf4c5224a7f8bee 0x2a060798a22948b 0x1a9a541c57b0b91)) (q (w 0x13943384a858cea 0x2a261b587a6950f 0x1adc35a861512ed 0x2a361b587b29517) (w 0xf1c20a89350e45 0x27f445f8a8a926b 0x19442d248bf8c1a 0x9841c786b4951f)))))) (q (q (q (q (q (w 0x9ec0eb4a9192ee 0x11cc1534a938076 0x2ae02e80aa854f 0x2a4a523c1a7148d) (w 0x69c1024a93834a 0x1a1e2f68686840b 0xfc230ec5e90c39 0xef42be43f18772)) (q (w 0x12c61dd84b08afb 0x225a1e8c3b707a1 0x137c4594897876e 0x80e0d382029167) (w 0x81a104c1a70411 0x179c2ff4207834e 0x75e0d281d68bff 0x22d20eac1a503a9))) (q (q (w 0x17a448448b5834e 0x272633089c89213 0x23ca49cc6611271 0x1b0454348f3834a) (w 0x17d62ef85f4952b 0x7ba0f5c19f03d5 0x67c0f641ef833e 0xb5e0d082d683db)) (q (w 0xf721e3c3af078d 0xec41ef43dd8762 0x6ee0ce81ba87bf 0x181a305c5e10c15) (w 0x178430446078bc2 0x15e62f185788c13 0x6fa0dec19d0379 0x1ec48341bf833a)))) (q (q (q (w 0x270619589c0920f 0x1192476c4e311d9 0x192446c446584ae 0x1b360c986cc91b3) (w 0x28d2230c52d08c1 0x19844a54a358bc2 0x1b46368800c9297 0x32364c6c90019)) (q (w 0x1bfc127400d8d9e 0x1bfe380824e8d9f 0xb5a127c705049d 0x1c5416b47018e26) (w 0x1c4638882d68e0b 0xb5a389c71705ad 0x1c6416b470f8e1e 0x1c56399841485af))) (q (q (w 0x105238bc7350829 0x1cec20a47198e72 0x105639e84148e67 0x15e239ac7570af1) (w 0x1d542bc47398eb6 0x1cf63ac85788e77 0x1ca22bcc7530af1 0x1dec3b647298ef6)) (q (w 0x1b3e3bd86ce8ea7 0x1c52387c77b0e1d 0x1dec2bc47158ef6 0x1d563be87668af3) (w 0x1bfa364c77d0d91 0x1df438846ff8efa 0x1c5e3be87168e23 0x1b5a39dc77d0e75))))) (q (q (q (q (w 0x1de437646d78ef2 0x1bde3bc86f68ddb 0x1cb2391c7790e45 0x1de43b0472d8ef2) (w 0x1c063bc87008eaf 0x1bba39ac7790e69 0x1dcc00646ef8ee6 0x93e3b9824e801b)) (q (w 0x1b9a38cc7730e31 0x1d3c39246e78e9e 0x1cbe3a7872e8e4b 0x1d323a1c74f0e85) (w 0x1d3c368474d8e9e 0x1cce3a787328da3 0x1ba2379c71f0de5 0x1c7c37e46e98e3e))) (q (q (w 0x1b6638f86d88dfb 0xb5a36fc71f0dbd 0x211c01042d78e3e 0x107e20f80208e3f) (w 0x821ddc3bb0041 0x1f2c01043b7876e 0x1d6642280208e9f 0x821d6c3ad0041)) (q (w 0xef401043b98772 0x106620c8020877b 0x82212c4250041 0x20ec010475b8fea) (w 0x1d9e42780208ec3 0x823b6c8330041 0x20fc0104773903e 0x1dee41b80208ef3)))) (q (q (q (w 0x823bec80b0041 0x1eac010478d8f1a 0x7e00f84288043 0x10a23d5c7cf0851) (w 0x6c2144015802a 0x10a63f287aa8037 0x15f238fc7e50e3d 0x66c3a7457d8356)) (q (w 0x1d663f187588e9f 0xef21d6c7cd0759 0x19844e043bd8356 0x1ce60d187388f57) (w 0x15e239ec1a30e79 0x68c39d45798346 0x1cd60d187348e77 0x1d823adc7bf0eb5))) (q (q (w 0x1fb43b347618fb6 0x1db63e9876c8ecf 0x1de23b9c7c70ee5 0x1f5c3bd47798fbe) (w 0x1df63e1877c8ef7 0x823c1c7830f19 0x256419240218f42 0xbb60da82ec8f1b)) (q (w 0x1f2e34c85ef0b49 0x5400d801f1095 0xf3420447cf90fe 0x7e42e647f5892e) (w 0x17dc248862e9017 0x9a421b88e0903f 0x20ce2ca85970bbe 0x20de1b2836b0f49)))))))) (q (q (q (q (q (q (q (w 0x172a41dc60d0b4d 0x2116306883f83f2 0x29e419148478af6 0x19f4469484f823a) (w 0x270601f82fc92b3 0x2a5e2ca863b0d21 0x2a6625284a31261 0x190417d81ad0b2d)) (q (w 0x2a6e25f84b901c2 0x862482c90505d5 0x4044c44a9d83b2 0x2a860f085ba953f) (w 0x4ca480c5231201 0x3a409740cd819a 0x2a960f08a669547 0x1b8e00686e3021d))) (q (q (w 0x872553c2db1395 0x24ca185c12d0616 0x67410c4aa985a2 0x44c06f4aab833e) (w 0x3dc09b82dd095a 0x2abe0458761155b 0x3b407280510dc5 0x2aac097812d043a)) (q (w 0x2ace090830e9563 0x3b407281050da5 0x4a255ac12f025a 0x1b4a55bc10101ca) (w 0x2adc55a807100da 0x2ade169830e956b 0x38425e4ab98202 0x2af627f84b89577)))) (q (q (q (w 0x2afe27f85230abd 0xc3a560c58b0c8d 0x161c3234ac38c8a 0x2b1e2a986b8958b) (w 0x1aa2564c0f71095 0x7842df4acb8a3e 0x226a567c577159b 0x152c3e74ad187c2)) (q (w 0x38c3684ad38aa2 0x2b5604580c281c7 0x135a56bc63f0619 0x6c3b34ad981fe) (w 0x30a56dc883002a 0x296a56ec08b00fe 0x23c05d4a5b80f2 0x12cc3234adf813e))) (q (q (w 0x68c2ca87d88967 0x41454f4ae1833a 0x2b8e0d689a4953f 0x233a572c3e70f65) (w 0x141c2b148cf8232 0x177c2f2869295cf 0x734223828295d3 0x98400a80f902be)) (q (w 0x4ec09c8761155e 0x5d404f80a30142 0x2ab443787db02f2 0x2bae2f28690955f) (w 0x2bb634a86771179 0x46447a4aef923a 0x2bc6168864691eb 0x1a52579c55109b5))))) (q (q (q (q (w 0x296c4254af58cf2 0x4644254af795ba 0xa2c3534af98226 0xebc25c4afb8512) (w 0x3840974afd8766 0xc0c16c833495ff 0x14410d4b0185f6 0x2bea581c06d025a)) (q (w 0x2b5e144828715ae 0x2c1623e87150e7d 0x26ca583c5e30b29 0x2c2e1a08b098e02) (w 0xc4a586c6430b7d 0x2baa587c289050e 0x180431a4aeb8bbe 0xe6c3618b118d4e))) (q (q (w 0x17bc33a869b0556 0x155c33a891d0d22 0x1a62589c56308ee 0x2c5e2f98b1584ce) (w 0x2c662f883c11299 0xd7c383874308f9 0x2bf42298aeb15de 0x2bd61af8af49637)) (q (w 0x18ca58dcb1b0ac5 0x182c2de87dd0c1a 0x1cfc394875307ba 0x1fac57085ef08fa) (w 0x2c6c0cf80070346 0x11dc58b82ab055a 0xad458c856308a6 0x17c4216894c8b7b)))) (q (q (q (w 0x63458985bc8e53 0x2c4e0d68b008ea7 0x16fa3a9c75312c5 0xa1c5334b1780a6) (w 0x3b40974b1b8516 0x15dc2ca4b1d80e2 0x12fc1e08a98963f 0x16e2590cafd0976)) (q (w 0x2c9622b8b2388ba 0x18da58bc051162d 0x15dc2c94b278c1a 0x103c206847c9653) (w 0x17942f086a49657 0xdf433e86a8965b 0x2cc621d8592965f 0x1834599c3e70b91))) (q (q (w 0x2cde2bb8b16966b 0x1a9259cc49b0805 0x2cee294856108aa 0x1a4a583c5df160d) (w 0xe9a59ec5f304ce 0x10c1db4b3f86fa 0x1d4e28387529683 0x24de2f989371679)) (q (w 0x27a259ec0e10605 0xac10d49e980da 0xdec1af83a69687 0x39406884ba968b) (w 0x1bb40df8b0281a3 0x2bd438389b30da2 0x21b417280d11607 0x63458e88390fb2)))))) (q (q (q (q (q (w 0x4a40728b02968f 0x1f6443682e5168e 0x2c7415882ad1072 0x9a458a4b03831a) (w 0x2d1e21684b8962b 0x1d4e3a985071605 0x87a581c60d0d71 0x173a5a4c1b700e2)) (q (w 0x3845894b4b8c1a 0x1aa2589c12f043e 0x6945a04b4d86f2 0x2d3e08d83269683) (w 0x1d02589c20b1625 0x2c8423e80e51312 0x1d0657e806d00e6 0x12e427885910d21))) (q (q (w 0x1444c48a990e6e 0x4b410f821d01a2 0x2bf458e8aeb0e82 0x158c2af872908a6) (w 0x19cc35c4b519556 0x2d5629486a896a7 0x43a5abc36b0755 0xc2c14689b30dc2)) (q (w 0x2bac55583a915ea 0x4bc063821d00a2 0x1b7c3a2410f825a 0x21e219808708fa) (w 0x10ce2ef85e30b25 0x2d4236fc67d0d4d 0xf42370c5070ea6 0x122405f4b5995ba)))) (q (q (q (w 0x6343704b5b8146 0x2b7408c87608dc3 0x2abe0c88aad155e 0x25dc54586250d71) (w 0x1e4c55782c3057a 0x11dc28f810f00e6 0xda42b1855f0f62 0xd643ed850716ae)) (q (w 0x6341d583a906f2 0x2abe0ec8326821f 0x874412864f01fe 0xde41858b13025a) (w 0x2d5e00f83b89627 0x43e3708753021d 0x76410c826b12e9 0x46c589832700e2))) (q (q (w 0xe041c1882505b2 0xde419d810f10e6 0x6341d583590752 0x1f64436875305ca) (w 0x10c4449410f8dc2 0x1da42fa46e1885a 0x1ddc30447538e66 0x2c4e396873692eb)) (q (w 0x13725aec0150ec1 0x195c2a986b9148e 0x2d2c30685c90ca2 0x17bc31c4b5f8416) (w 0x19d428386c30d22 0x126c5af88730aae 0xf9c15582b50f26 0x2d862eb85d510d6))))) (q (q (q (q (w 0x23825b1c3691265 0x2cec34885630862 0x2afc33a850706d2 0xea41be83830756) (w 0x21b45b08b5f10e6 0x21ac1f388390fb2 0x43e08785d70baa 0x43a5afc9e709a9)) (q (w 0x18342e5410f831a 0x2cfe1af8b3e96c3 0x2d9615682b10e0d 0xea41b4838311c1) (w 0xea25b3cb650756 0x7fc2e54b698706 0x16f42af4b6b8c22 0x175c34d850716a2))) (q (q (w 0x2c122dec10f10a6 0x158c39482b508a6 0x2afc2838b510abe 0x215c41885bd10ba) (w 0x43e08788530bae 0x7c00a801b0ed9 0x63408745bd90b2 0x2bde0c88af6821f)) (q (w 0xaac24d8b51955a 0x216c5b6c2b50f36 0x19dc34a4b6f821e 0x212443e8aec96e3) (w 0x17c434c4b7386d6 0x2dcc5bbc36b16eb 0x158c2298b6f0f72 0x1d025b7c10f10e2)))) (q (q (q (w 0x1c741c4474180e2 0x2dce3a08ab08e3b 0x183426e86570b91 0x1cc10e4b7987ce) (w 0x21f43f38b7296f7 0x2c642b184531092 0x157c087887116de 0x2dce2f8869096df)) (q (w 0x212443e8563160a 0x148c29482b50cea 0x2c140398ab096fb 0x212443e85631632) (w 0x157c5be85230a52 0x43c438850716de 0x114c5bb8aec96df 0x2db43dc836b0ac6))) (q (q (w 0x141c42d884910fa 0x22f2576c10f10e2 0x2db62b184531632 0x4bc07280ed0d95) (w 0xea2365c9b30e82 0x2db420686cb06fe 0x114c1d5835f06d2 0x212443e87e70ac6)) (q (w 0x2dbc4388aed0a0e 0x141c2af46cb821e 0x2382365c6cb0e83 0xea415682b116e6) (w 0xe0433a85290a46 0x19d428388d315ea 0x1f9c5b786cb15db 0x43c438884910fa))))))) (q (q (q (q (q (q (w 0x2db632886b88d97 0x2d2c5bc85c9148e 0x2d9a523c3e70c1a 0x183c3e7842b0e66) (w 0x137432b84ab0b92 0x2bd429485230236 0x82c28f8a47110a 0xf9c424887d0fce)) (q (w 0x154c5234b678a0e 0x18e424d879a96df 0x157a5b9c2ab056a 0x174c43c882d16ce) (w 0x2dca5b3c8710a0e 0x2dbc44286751306 0xea410585d310f2 0x2dbc44286c30702))) (q (q (w 0x174c43c850716ce 0x216c10585570d96 0x12e2087c10f10e2 0x18ec34b46cb8946) (w 0x9a413282670b2a 0x2d9e2bb85968d2f 0x174c55284590b7d 0xf725b9c1e10aee)) (q (w 0x1ca45824b778e62 0x1d1655a87451656 0x2ad607f83d309b5 0x1f3a595c3e7080d) (w 0x43a5bec481091a 0x1634348410f831a 0x1d125c0c4b916ff 0x114c2af47458ba6)))) (q (q (q (w 0x1d162b187451707 0x172a5c2c6110b9d 0x18343588b878ca2 0x19442e44b898d76) (w 0x18341fc8b8b8d62 0x2a2a5c4c6bb1712 0xdcc4dc8b8d872e 0x279628689e4971f)) (q (w 0x2e4629485230e65 0x2e4e29485230e6d 0x2e5630783e30b9d 0x2b6a55ec4a31579) (w 0x165a5cbc883003e 0x6c5ae4b99841a 0x174c5674b5d90de 0x2e6e08d88c4959f))) (q (q (w 0x11ec2b14b9d85b2 0x69417e4b9f8a0a 0x19541804ba18352 0x2e961e984dc9747) (w 0x195c2e64ba781fe 0xd644de4ba989ba 0xfa45ab4bab9536 0x19d44f24b5787c2)) (q (w 0x2ebe15e80be975b 0x10225d8c36b074d 0x2ed62478bb38796 0x136a5dbc6770d21) (w 0x43a5dcc0ff07ce 0x154426a4bbb8d76 0xb6c1814bbd87c2 0xaf45a082611372))))) (q (q (q (q (w 0x3e456e84090586 0x1f1c415877300fe 0x1e42034bbf8936 0x2efc5e1c3e91783) (w 0xf442024bbf8936 0x2ab45df4bc591e2 0x2a2448e4bbf8322 0x1e245df87a70a12)) (q (w 0xcac2718661105e 0x1d9a5dfcbbb021e 0x1d645764bc7975a 0x1d843b3874f075a) (w 0x126c03f84069793 0x172415082029797 0x1e5c5764bcd8b9a 0x1e043c9879d0f16))) (q (q (w 0x2f465e48bcb179f 0x4ec15e89b902a9 0x2b6c5e9c19115ba 0x126c00987bb1106) (w 0x6441558adc95b7 0x2bb25eac79f127e 0x2f542838afd15d6 0x2f4c5ae4bd58936)) (q (w 0x2b6c5ea886f0f62 0x10241e58041007a 0x2f3c009849b00fe 0x2b6e5e883e11792) (w 0x1ea43cf8aed0f75 0x2b6c55687b10f6a 0x2ed603f8bb495b7 0x101a56dc4e315b5)))) (q (q (q (w 0x1d025e4c0790936 0x46426d8bcf8a3e 0x2f4e27183e917a3 0x44c5eac9e709ad) (w 0xefc25f4bd7895a 0x2f6624d807f0812 0x2f1c5ec8bad0f39 0x138c28480eb17ae)) (q (w 0x2efc5e98adb17a6 0x15f256dc10f1776 0x2145e2457d8bd6 0x101c01b84009777) (w 0x2f1e1e88400977f 0x2f12558c5d31561 0x2f342e6800f00b2 0x2d7c32b8ab1104e))) (q (q (w 0x209408784e30416 0x209a5e9c507103a 0x1cc5e983e71562 0x2b6c15a881d104a) (w 0x2d7a558c10f0656 0x210c5764b5f8a0e 0x2d7400a85dd0fc2 0x445af84ab172e)) (q (w 0x2eec5df8481091a 0x2d765e880ad0416 0x24fc4398acf10f5 0x2d741e983e7056a) (w 0x2b6c55884e30d76 0x244c4814ab1821e 0x19ba268c30709a2 0x43c27186611562)))))) (q (q (q (q (q (w 0x27064e082fe9207 0x198427189030cd5 0x47426d4903821e 0x12b41dd4ab187d2) (w 0x2b6e33a86a4959f 0x1aca481c18d1205 0xaf44bb8261071e 0x184c4b94b5d8586)) (q (w 0xaf405080be96bf 0x18541cb86b29777 0x29061c88a4097a3 0x1a525e9c6bb125d) (w 0xb6433082ff06b2 0x2f5e19585070cea 0x3842af85291641 0x215c3e8850717ae))) (q (q (w 0x20845e9885d031a 0x1b4038810f10a6 0x26044a74bd39206 0x6343e9885915fe) (w 0xcac3308bd31042 0x2bfe08789031042 0x21525aecb5d0c6d 0x126c5ae860d0e8a)) (q (w 0x1f4c42c80730f1e 0x1d1642b88310fa2 0x6345e9c9e71711 0x18dc3008aa497af) (w 0x6342b184770556 0xc2c1d44bd98a0e 0x1d145eb885517b2 0x2bfc08786bb0a0e)))) (q (q (q (w 0xc2e4818853031a 0xc2c2e98bd310a9 0x240c429818d0a0e 0x634576410f821e) (w 0x20c43e8810f10ba 0x240c4298aff10ae 0xc2e35d866a821f 0x1d163fd83291049)) (q (w 0x1a5447c861516a5 0x240e1ac83731372 0x1fcc3ff836b15dd 0x2a245774aed8abe) (w 0x2bfe2af8829103a 0x2c25a9c4531179 0x11f4157806b013a 0x1cfc127800d0112))) (q (q (w 0x39438787050db6 0x12e425d8647078a 0x2bd45a984a30cee 0xda41d5409d88a6) (w 0x27234bc6970e1f 0x291c3fe873f8aee 0x1ca428f845315da 0x1a6c34b85630abe)) (q (w 0x2bb63f987bd0ffe 0x291a5e9c58d0971 0x2bb42e887fd13ce 0x89c3194aed9006) (w 0x2f661f3860d1696 0xdac25c85870139 0x19dc2778aef0d22 0x157c394845316a6))))) (q (q (q (q (w 0x1a6c17286970ac6 0xca43e28829103a 0x9fc0208302813b 0x18cc22185ff07a2) (w 0xd6459e4b538806 0x3fc1bc83a70252 0x2cf63068b790d72 0x8ac32c898516a5)) (q (w 0x2d2c2e48223044e 0x174441383e70c1a 0x2bb4194882d013a 0x1d142ab86c305ca) (w 0xea204ec507021e 0x2bb61bf87459636 0x2f6e01586ed0375 0x27f416082bb04c1))) (q (q (w 0x2c942b04bdd8c66 0x2f7e3068bdc964b 0x197420484cd0805 0x1ab432382c9115e) (w 0x2f741df858701c2 0x21dc3ef86cb0976 0xd642f78bd90afa 0x19dc2778aef0d22)) (q (w 0x2bac34d8afd117a 0x1ca42af851f08ee 0x1541ee46ad8ac6 0x182c2dc8a6717b3) (w 0x68438487310eee 0x22f433b84ef0c8e 0x2bac2bb8aed15fa 0x2cf25f0c69715ea)))) (q (q (q (w 0x172411186510cb2 0x2cf61f3860d1696 0x147c59e86ad10d5 0x1ca45f046ad8abe) (w 0xf1c392876897c3 0xda40168be38bea 0x2bbc3488be58976 0x22f433b84ef0d96)) (q (w 0x2f845f3c8390dc2 0x158c575869b0d5a 0x2dfc36546ad8abe 0x1b8445e8b7f8cee) (w 0x2fa6575886b107a 0x2bac5f485d117cd 0x19dc2f888bc97d3 0x2a345f5c6950d32))) (q (q (w 0x2fb6575886b107a 0x147c59e8be90d59 0x1ab634d85630abe 0x2df407b80f90849) (w 0x19644dc8b530606 0x89c0fa81fb0456 0x18345a585c90446 0x2cf643f87e907ce)) (q (w 0xc0c20181c71195 0x12ec16480e1115e 0x1545bb48af8c8e 0x2bb42dc8a670e12) (w 0x17cc5ee86010aee 0x19dc57a86910bde 0x21fc43e87e70fd2 0x164a5a9c51f08ee))))))))) (q (q (q (q (q (q (q (q (w 0x2d4c45e842d0be2 0x15dc424887d0d36 0x1b2a5a9c5630abe 0xb145a84b778b1a) (w 0x2dfc45e847b0f36 0x212443e869b08ee 0xf044494b5196a6 0x2d442b148938be2)) (q (w 0x2cf443c8b518abe 0x2faa59ec6ad10e2 0x21c4424887d0d36 0x1ab459e87b906d6) (w 0xcd42ab86c30abe 0x158a04ec09d060e 0xfa426e46ad9706 0xdfc0f3830c967b))) (q (q (w 0x2a7c0f4831096a7 0x2dfe38389b30da2 0x16e204ec6ad0139 0x2c945f7c45508a2) (w 0x634283809c964b 0x2fc65ce87f0813b 0x291c3fe8be917c1 0x1ab42b1855f0a3e)) (q (w 0x141c08787fb0d36 0x2742ab86c317e2 0x2b8a5f8c10f1006 0xed440e85971206) (w 0x2b8e3e68843075e 0x20f429a8aed1181 0x29b2208c7c90822 0xbfc0e080e11336)))) (q (q (q (w 0x157c28f8903134a 0xc405f453585b2 0x26e451640318182 0x7d432c85eb0252) (w 0x2d2c2e480ff034e 0x23061f3860d16f2 0x2e743e2873f104d 0x157c28f8ae31182)) (q (w 0xb9434b872915d6 0x1dca0a2c1450d36 0x26e444582ff01ee 0x7d40fd86590bd6) (w 0x2d2c2e481a703f2 0xeaa39fc3e70c1a 0x1f7c29a49038566 0x5142e8882710ee))) (q (q (w 0x20920a2c5630e7e 0x5143ed886f0a6a 0x161c1df88ae828b 0x13bc1ac86910972) (w 0x22f45778aad0cee 0x1ca45f084110fbe 0x11dc57a8aeb0d2e 0x2fa45f3855f0ac6)) (q (w 0x158c2af851f1182 0x1a6c0a286ad15d6 0x3dc1de41458a0e 0x19644dc888b05fe) (w 0x2d2c2e481f503f6 0xc7a208c3e70c1a 0x2e0c5a8453583e2 0x2e7441685630a0e))))) (q (q (q (q (w 0x21c4283841110f2 0x5160a287e910fe 0x2d2a208c5ef0d31 0x100a34bc3e703f2) (w 0x35407d80810082 0x19445bc86b9140a 0x18341f385c90cb2 0x2fb239fc47713ce)) (q (w 0x114c4498aff17c2 0x22bc2e88bec915f 0x2e7439f855f08a6 0x21a39fc5630d36) (w 0x24440148b15015e 0x114c4de83ab025e 0x3ac283836b0abe 0x141c39f85630f62))) (q (q (w 0x2e0c5f5855e810f 0xdac424887d0a0e 0x1ee42ab86c30d36 0x141c04388710ac6) (w 0x1b0c04e8bf1028a 0x12fa043c18d0aae 0x172a04ec3c501da 0x1a6c2e48145899e)) (q (w 0x1cfe1a88686899f 0x1462457c0db0961 0x276228cc51d0836 0x14443d1451d830e) (w 0x24462a28a3a9183 0x1d6a516c46b07e1 0x1645244a3b826e 0x2b8e2fb85a09493)))) (q (q (q (w 0x81a576c5f70c71 0x2bbe03282a10b8e 0x168a57fc6bb0ce1 0x1c841e34b51949a) (w 0x23c0614b838d8a 0x17e40e7859e97c3 0x17241fc85ca97cf 0x2fa62bd859e87f3)) (q (w 0x263a5f5c6bb0cd9 0xa5c05d4bed8af6 0xa945314bf18142 0x44408b875a94c7) (w 0x2fd607b875a97e7 0x29f616c8a7d1399 0xc925fbc061040d 0x15ec1fc4bf983b2))) (q (q (w 0x1186230846297f7 0x25da231c4e30cdd 0x23e435b86b514c6 0x2ffe14b820697fb) (w 0x29824d6c3731359 0x3e45fa4c0181f2 0x1404290855e97eb 0xda458a83aa9807)) (q (w 0x2ae40f38aa8980b 0x15c2554c313061e 0x302626f8c07892e 0x1b2428783c3097d) (w 0x13bc25d43c38e2e 0x68418644ef89d6 0xec44ea4c0b833e 0x3bc25e4c0d8766)))))) (q (q (q (q (q (w 0x30461d783b3181f 0x304e32f857b0cb9 0x191a60ac1810251 0x7841884c178cea) (w 0x3ac0c181289833 0x30761b58a309837 0x4a260fc50715f9 0x1b042b44c21831a)) (q (w 0x26fe07589be9847 0x1ada612c51115f9 0x287c1814c278c2a 0x125c26f8568943f) (w 0x30ae0e483029853 0xc0a616c49d0add 0xf8c2e44c2f83a6 0x1ac2619c6191863))) (q (q (w 0xec449d4c358c1a 0x72411b4c378766 0x30ee19f8af09873 0x132261ec2cb0c8d) (w 0x1ada61fc3b30762 0x1ada620c6130a86 0x155435b4c438a8e 0x2efc5e34c458c26)) (q (w 0x311e24b856a978f 0x312e2a08c498326 0x28ba626c4df1061 0x137c5344c4f8d7e) (w 0x314e1c083a498a3 0x228a62ac3e109b1 0x2b2c26b4c5781de 0x316661b88349597)))) (q (q (q (w 0xe9a62dc381074d 0x6342b14c5d86ca 0x318615a83a898bf 0x19c2631c65f17d5) (w 0x28244264c658d82 0x31a632f866a98cf 0x2852635c3810d4d 0x6542b84c6d8d7a)) (q (w 0x135403184d698df 0x31ce162823898e3 0x136c23384ab0035 0x138c20388f109b2) (w 0x19aa233c05900c2 0x31de2708c758d82 0x15b2233c4670b99 0xe041874c798326))) (q (q (w 0xc3a63ec2cb18f7 0xb1431b4c7f8212 0x320e606881c9903 0x321641e85d11071) (w 0x233a643c6130d6d 0x320c6264c898aa2 0x320e0c083a6989b 0x137c4674c8b86d6)) (q (w 0x12442b54c8d8a82 0x324627e8afc991f 0x4ba649c4970add 0x1ea43c580eb00e6) (w 0x32560be8193032a 0x30960c98c250f51 0x15cc28f86bf18cd 0x207461284970ad6))))) (q (q (q (q (w 0x14fc2b4481d989a 0x2076648881c984b 0x18d20c2c1850755 0x15ec2d14c4d8532) (w 0x325e2a2856a98cf 0x32661da83b3182d 0x15aa64dc3e70b9d 0x327e28b8c9d8326)) (q (w 0x31ba63ec10918f9 0xd9434c4c6f8a8e 0xf9c2338bcc9943 0x20d2651c57b08cf) (w 0x207640e8ca5983e 0x329e24a80910185 0x1682654c4810c6d 0x61c1d34cab835a))) (q (q (w 0x32be28384b8995b 0x164a658c3eb0b91 0x32ce1da83af0ba2 0x135a4bec4ab12f9) (w 0x125c2044cb58956 0x32e61ca8326996f 0xc9a65dc3790749 0x1a7c65ec6470592)) (q (w 0x20741da83b306f2 0x32fe1ca831e8d3f 0xe92660c1f90645 0xc02661c3790556) (w 0x331e16c8cc58cc6 0xc9a13dc27b03a9 0x276c426483b9076 0x147c40e86730d3a)))) (q (q (q (w 0xcf4584469d8c02 0x21043e48b0b074e 0x1f2640e83070016 0xac41d4869f0711) (w 0x1c4437c871b03d6 0x243e482430e0a 0x76440e83070016 0x48425e4009851e)) (q (w 0x16fc34e86470012 0xebc1d983b10b72 0x331a004c0ff076a 0x20e419481c91576) (w 0x242ea85d10fe6 0xecc1d884c9098a 0x30444048831075e 0x23c3c54009903a))) (q (q (w 0x32441b982b502be 0x3ac09087a90752 0x20d447e8c9501c2 0xe2c3f98c3704c2) (w 0xc9c19483790722 0xebc42187cd0646 0x304440482d91062 0x98234ec0ff103a)) (q (w 0x4dc09c83ad0126 0x32444dc815902be 0x325407080eb0f52 0x210c3e684e711fa) (w 0x1fcc4188665075e 0x7e434fc1ff0402 0x3044404881d0d3a 0x1a7a34ec009107a))))))) (q (q (q (q (q (q (w 0xe541908cb90652 0xb6407f869d109a 0x20f440e8c111012 0xecc1d884c90012) (w 0xca417f40099062 0xca40e48cc68d3b 0x2426f8ca48d3f 0x1c46040823a8013)) (q (w 0x10045df844307a1 0x105c2428b5e8f93 0x22ac1884b098d7e 0x2a9e1c78aa696bf) (w 0xaf413089771372 0xfbc5674c378586 0x2352567c4db09ae 0x55a46ac3ef013e))) (q (q (w 0x24ca652c5170122 0x2d4c188837b018e 0xb6c17e4933861a 0xaec11e4cc98392) (w 0x16c1f84ccb83ea 0x3336200840908da 0x333e21d84eb0829 0xe1e1c2838711c1)) (q (w 0x8ea668c04303a9 0x7aa669c23f052e 0x33562dc85bf051e 0x202a66bc32d0ce1) (w 0x120c53a4cd98af6 0x336e092856094eb 0x50a66ec5071379 0x22ac1874143869e)))) (q (q (q (w 0xcc11a48ab8212 0xdb434a4235807e 0xc4402a84c899bf 0x11441ef4ce1821a) (w 0x339635d87ea99c7 0x1faa673c1090621 0x6844e24ce9923e 0x149c4474ceb833a)) (q (w 0x1ef434f87d899db 0x1f42677c5d50ba2 0x2592678c66108c6 0xcac6788cf38a4e) (w 0x33d608b874e99e3 0x289211ac2730469 0x33e61958cf78cc2 0x1f544978cf119c9))) (q (q (w 0x4744724ce599f2 0x33c608d832291cb 0x322a67cc64d01bd 0x33f63cf8cfb86f2) (w 0x33fe194888901ee 0x33fc3a780f919f9 0xb64191888903ee 0xcc11d4cfd8652)) (q (w 0xc7467a8cff838e 0x1e7a67ac0d50652 0x1843a780f9182a 0x3fc06a8cf5063e) (w 0x38419482d919fa 0x33f61c8832499eb 0x68460bc4a1182d 0x28743cf4d018346))))) (q (q (q (q (w 0x1d3c0e382fb1372 0xc7c088811703e2 0x34043f588c5072a 0xca416c87e10336) (w 0x71c11b4d0199ea 0xc7c08a82990e9e 0xca447281f114ca 0x46c3e84d0385b2)) (q (w 0x26e43cf4d059a02 0x71c683c2fb1916 0x340c67a87e10336 0xca4682888906f2) (w 0x341a684cd010fa2 0x37c1a782610382 0xde4684874f095a 0x23946818d051112))) (q (q (w 0x1f840cd8d010fa2 0x1d3e67a832905b2 0x1e0251cc1ff1471 0x1a41df83d31672) (w 0x86c25e85bf056a 0x67c2ea84a11556 0x1d3c3de81a3033a 0x33d667287e701c2)) (q (w 0x18cc3ec85ef0b29 0x1e04308849b1472 0x67455582ab056a 0x184451c4d018346) (w 0x1f7468085d70fb2 0x33943f38cf51a07 0x289a67ac74f0f7a 0x175c3ec8d0587ce)))) (q (q (q (w 0x33943f381ff1a02 0x34063e8874f0f7a 0x182c1ee872d0ee1 0x1a6c2df85bb08b2) (w 0x91c0d18007033e 0x1ef467287e70baa 0x137c36140078e9e 0x126c31b8407048f)) (q (w 0x1a41e986010f02 0x16fc2dd82ab056a 0x6740cf8aab0436 0x1c3f385d50346) (w 0x1f443a787bd19ca 0x33d4680cd010fba 0x1e00387dc99eb 0x1afc32386750fd5))) (q (q (w 0x18dc20384e70942 0xf4c30087810936 0x16ec15582b500d2 0x67c555821b0b7e) (w 0x13040d1819d0342 0x1d3c3de8cef1a0f 0x33943f38d0119ea 0x1ef467287e71a06)) (q (w 0x46c26e4cef8e9e 0x1a9424f851f19eb 0x1fac30086750c8e 0x6841f38b350b92) (w 0x175c3ec857b0346 0x191a680c5d50fba 0x305c3f54d038942 0x68c0d08c178c1a)))))) (q (q (q (q (q (w 0x6843398d029a13 0x276c3f54d038346 0x191c26286750a3e 0xf4c681865d093e) (w 0x68c0d08d090b92 0x1f442ea87dd0af6 0x175c3ec86631a02 0x33943f3874f0f7a)) (q (w 0x305c3194d0185b2 0x68468387dd0936 0x1e0455582ab0346 0x6740cf821b00e6) (w 0x33943a787bd1a02 0x11f43a18774982f 0x10bc3528b3b0c12 0x149c0c685610abe))) (q (q (w 0x147c1c687ea9a07 0x128432384c50cea 0x17242e583d307d6 0x17e42bd82611a12) (w 0x17bc68387dd15c2 0x1f840cd81a1182e 0x34046728cef0346 0x2cd21c6c74f0f7a)) (q (w 0x1fac0038c178af6 0x2b841c687d10cea 0x2d5a003cd010bde 0x1fd4203856b0a6e) (w 0x141c3ea84df032e 0x1a4c27e836b0f3e 0x126c57085f70d22 0x1f840cd85ef000e)))) (q (q (q (w 0x86c039878100d2 0x1ef4680819d033e 0x1e1c687d10e9e 0x15ec5958b35048d) (w 0x66c2dd87dc8337 0x126c31c86330c02 0x339415581a3033e 0x137c204419b9a02)) (q (w 0x1f541df8499048f 0x66c3ec810f0b2e 0x1e041c687d1000e 0x2aac10d806900e6) (w 0x1ef40d1819d033e 0x247a003cd010e9e 0x223a0cdc1a1033e 0x67c673419d8212))) (q (q (w 0xe3600387c50342 0x23523a7c20b0669 0x15ec599478180ee 0x19ac35d8ce88f3f) (w 0x1f1433081a1033e 0x13723f0c4e3000e 0x19b246ac6b90ca6 0x149c3524aab8d7a)) (q (w 0xe343e84ae18cea 0x141c45647e18fc2 0x339e2fa869299cb 0x18043298ba50b85) (w 0x67c35b8a2f174b 0x33a635f85530346 0x136a677c4df09ad 0x154c1f38d0189be))))) (q (q (q (q (w 0xe343e88ce90fba 0x1f442a98b7899d3 0x67c18880ff071a 0x1f140cd87eb0342) (w 0x2e9435a4d07800e 0x2e960d1819f0d6e 0x1f6432686571289 0x17542e884dd0f7a)) (q (w 0x187c2e185bb07a6 0x1f9c0d1819f0c02 0xfd42d147d98fc2 0x16fc2ea87bd0392) (w 0x21c26b84dd07a6 0x1ae432486510ca6 0x154c0d18ba50fb2 0x33a43ea838d0fa2))) (q (q (w 0xc4407f8c0b06f2 0x66c3f581a1033e 0x1c3e287e10fce 0x1c68387dc800f) (w 0x21e0fa8b84800f 0x1e0038ceb0f81 0x133a0cdc6131951 0xcb4337419f8c1a)) (q (w 0x68e28384ba8343 0x28821c6c32d0cd9 0x149c4b147bd8572 0x1f161c881788f83) (w 0x1834336864b099d 0x6341d544cf8d76 0x1f5624c8adc8fa3 0xed439e47d9832e)))) (q (q (q (w 0x1cd61da87348e7b 0x15e239cc3b50e71 0xed439d4579876a 0x1f761958a7c8e77) (w 0x299a3f0c5d114e5 0x174459b47e78ba2 0x251633189ac8fd7 0x32923c0c1190f01)) (q (w 0x177c66749ad832e 0x2cde3318cc894fb 0x224a5c2c5d1163d 0x108c58448938a1e) (w 0x2e960c48c609613 0x24da552c5d31549 0x143c58c493784ca 0x10be21787289633))) (q (q (w 0x21aa370c50f0dc1 0x1e6a394c5d50bae 0x1e12605c8030106 0x1e52652cbf500f2) (w 0x212a654c7930ba2 0x56a664c80300f6 0x1052667c441088a 0x251a674c4ff0a0a)) (q (w 0x3a407149478aee 0x17444a340e3800e 0x33ae3b8860a81d3 0x341e0f1806d0435) (w 0x30b25c1c0071705 0xb0c31c4d098d7e 0x34363a187689a17 0x1322687c4990ae5)))))))) (q (q (q (q (q (q (q (w 0x1ad2688c4a90206 0xcf41864d13872a 0x25042dd4d158676 0x345e14582891283) (w 0x201268cc1090255 0xf544984d1b8bae 0x1c44784c50206 0x1c5c3a385309263)) (q (w 0x347e42688811a3b 0x12e2690c4ab09b9 0x2e0c691c4150a06 0xc42692c0070da6) (w 0x12e2693c10b05a6 0x2d8a4cec50f133a 0x12ec25c8695005a 0x9940df4b63800e))) (q (q (w 0x34ae37581be9a53 0x1ae25afc10916bd 0x141c2ae4d2d8c36 0x34c629f84dc9a5f) (w 0x34ce24885170add 0x34d623f85430add 0x1a72176c0ef05d9 0xda434a469d85b2)) (q (w 0x240e0c489029a6f 0x442a08113159d 0xf9c5144011803a 0x19ec29586a49453) (w 0x34ee0ca81729a73 0xf7a69ec8a70d4d 0x2cbc51a4d3f8e62 0x17cc2b5851f0d4a)))) (q (q (q (w 0x247434984fd0a06 0x23826a0c0070cea 0x350e003852b0a5a 0x121e24984870029) (w 0x17245e682a7121d 0x243e2e8894c854f 0x20ca4a6c0071469 0x1c3624833800e)) (q (w 0x36003800c8d8b 0x2a62364c0070d91 0x1c3694a35800e 0x262600389888da7) (w 0x1c1a368c0070da1 0x1c3844707800e 0x26ce00389b28e13 0x1bfa367c0070d9d))) (q (q (w 0x1c12746ff800e 0x2a660038b20849f 0x2382371c0070dc5 0x1c58548e1800e) (w 0x2c860038b649617 0x2dfa54fc007153d 0x1c1e14b65800e 0x2aa60038aa88787)) (q (w 0xe1a499c0071265 0x1bec0f64007800e 0x174441343878da2 0x1b443834b7f904a) (w 0x2c1415988e09a8b 0x20fe2bd883e8567 0x18ca6a3c61d0c65 0x7aa6a4c27d04e2))))) (q (q (q (q (w 0x68237bc9b30dee 0x6c3bd4d4b89c6 0x3536432801f002a 0x2c826a7c6d30829) (w 0x35461d383ab06f6 0x354e18886430b75 0x3556256811509ad 0x5760ae816102bd)) (q (w 0x173c0b0c1a71351 0x93e127871c9353 0x1cda38ec3291349 0x18226abc5250a42) (w 0x3cc4f64d598516 0x23e435c4d5b8a22 0x357e1658c7e9abb 0x179c2f484970c5d))) (q (q (w 0x17ac2f48cb09ac3 0x1cdc39683de9ac7 0x359e32f84629acb 0x8726b4c1e116bd) (w 0x2fdc1904d6b83c2 0xf4c2e74bf7863e 0x35be3698d3e9adb 0x7e41e989f31055)) (q (w 0x21642e585c903b2 0x27ce2f485eb1666 0x33462cf8cd10b39 0x18ba6b8c3590605) (w 0x35ce43286c1093a 0x21626bac4a10989 0x17ac2e44d7787ce 0x17c4a44d798bd2)))) (q (q (q (w 0xbc10b405f80c6 0x1b4c0768071097a 0x41c296852b082a 0x245c4ce84c50206) (w 0x19d442185dd0942 0x172c0ec8d7707a6 0x18bc35f88831af2 0x17ac2f385e9093a)) (q (w 0x95c16388010556 0xe0c681494984ba 0x149c49d863d112a 0x220c1f383d310b2) (w 0x252443280ad0b52 0x2b612e8257058e 0x18f62f485ed13b9 0xaac44ac18d127d))) (q (q (w 0x2b46bc494990ca 0xf4c31e8d74815b 0x172c6b182031aee 0x17ac2f48d79015a) (w 0x114c6a740ad84ba 0x21bc468859e8c7b 0x17ac2f3825f04ba 0x340e0c683a893bb)) (q (w 0x2b0c4ea4d6386f2 0xe926bbc1091587 0x27cc0564d7986ca 0x27ce1628798815b) (w 0x6243cc4d7b831e 0xea46bfc2c51afb 0x360e15583811b03 0xaac6c2c1890751)))))) (q (q (q (q (q (w 0x35fc1d549f393e6 0xbfc11683029aff 0xe74084812901c2 0x18b4201422d86b2) (w 0x362627e84b89b0f 0x24f26c5c0ef097d 0xb14317879908ee 0x220a6c6c5e70bd2)) (q (w 0x35fa563c381158e 0x1c7a6bfc2ab06ca 0x1f444324d8f838e 0x17b435c82ab0a8e) (w 0x32ee1558cbb0bd2 0x364619482d9063d 0x220c6618c531056 0x35fc40b82ab1976))) (q (q (w 0x21bc33189dc98a7 0x44408b871e93bb 0x32ee19483231116 0x234c54286051a85) (w 0x19d465d882b0702 0x2b443b88430bba 0x364e26183129987 0x140c2984d958fc2)) (q (w 0x13245b183d50a0e 0x177432382d30612 0x21dc0f481e71086 0xf140dd4309815a) (w 0x1a2c346890f0b2a 0x1bfc37687470612 0x17746ca81e71366 0x2b443b85d10aee)))) (q (q (q (w 0x82c455835f06d2 0x151c3a088648613 0xde41ce86b90a3e 0x220c2f485ed0612) (w 0x1edc6618cbb1056 0xda41b5835f1632 0x174440b864f0942 0xc261ac80ad10ee)) (q (w 0x243e16c8a070645 0x8b46c04a078652 0x2f6c094422d8556 0xc3c1bd839d1366) (w 0x82c2ee826b0212 0x151c2b0886497b7 0xe7444186b90a3e 0x17a42f683790702))) (q (q (w 0x8b41648c7e9977 0x314c1848a071056 0x35fc40b885913ba 0xf4c25384c498ff) (w 0x1ae420187330a3e 0x1c1c441847717de 0xde41bd83811976 0xefc21b826f18fe)) (q (w 0x17b45ed85970b2a 0x15dc42185dd0bd2 0x20ac11682c916a6 0x17446298309140e) (w 0x205c056887713ba 0x1c7a253c8591afe 0x129c1198a4300f6 0x281c415822d05ba))))) (q (q (q (q (w 0x2774629830906b2 0x8b66bf881710b2 0x17a42f68379158d 0x9ac13785948613) (w 0xaac1848d80894f 0x23946c7823a940f 0xc8c08a832905b2 0x281c415832905b2)) (q (w 0x23961168d7f102e 0x35f2503c2d919e1 0x2b1e07b871f00ee 0xbec56381810f6d) (w 0xe941d483591486 0x8bc503882b0612 0x205c11688e50466 0x562116c2ab1afe))) (q (q (w 0xde46bc416d82da 0x17b447d86b3102e 0x239635d82ab0bd2 0x243a503c22d10fe) (w 0x139443f490f8cc2 0x23bc1924ac7845a 0x205c077812901fe 0xaac0c684e3121e)) (q (w 0x2524415832d10ca 0x21fc5038883158e 0xe40ac4949845a 0x13f43db803982b6) (w 0x5a44c585110e3e 0x205c088811702ca 0x198418f832306ea 0x95c19681a10c9e)))) (q (q (q (w 0x1b04432425f84be 0x20aa5a9c895158f 0x220c4a4825f1b06 0x8b6116887f140e) (w 0x19aa12fc64f063d 0xcc4330894996a6 0x255a503c3070556 0x19ba5a9c5d303c2)) (q (w 0x2d4c40b8661140e 0x2b443b82ab10de 0x197c4a44a079002 0x25e24a4c2ab140e) (w 0xaac3608865031a 0x26c44324979902e 0x25e4317849d140f 0x179c2f4832b102e))) (q (q (w 0x20ac12e8257058e 0x26c440b49499292 0x1b04330886512f3 0x8b44a486710cde) (w 0x2d4e24d862e9293 0xb1c2f385e90cd2 0x25e25edc25d04ae 0x138c44a882b121e)) (q (w 0x8b44a48bdb0556 0xb1c2f385e91ae6 0x225612e8257045a 0x247a487c36505dd) (w 0x1cc24a4c1e1161a 0x11644bcc3dd0da6 0x12401382d30986 0x252410c83130d4e))))))) (q (q (q (q (q (q (w 0xe045048d6b123e 0x2c362ea867503c2 0x2f2c5158bc9076d 0x15046aa4bc98802) (w 0xd643268b009797 0x150408d8d4109ae 0x251c2f88817032a 0x10443785770b26)) (q (w 0xefc1fb8b410fea 0x97412b82c7093a 0x2c3441584df0baa 0x2b443b880110fe) (w 0xfa438f88430556 0xfa45e5871f12aa 0x20ac3f284df1792 0x95c163849d161a))) (q (q (w 0x225443f886504ba 0x2b443b822d1002 0x2c2a3f2c8430556 0x39434783a50706) (w 0x23f413686470972 0x15dc2c985970942 0xefc1e6886f01d2 0x3c03f83f10806)) (q (w 0x175433a85dd0846 0xaac0568877161a 0x55a074c8591086 0x1edc09b8d3b016a) (w 0x159447e80e101d6 0x205a05ac1950ace 0x23f42cf80ef112e 0x17ac2f3841d07a2)))) (q (q (q (w 0x87c0d68955877e 0xefc05a840700d2 0x2b443b85d50556 0x4dc64587b6816b) (w 0x15940bc817306f2 0x2d42018401016e 0x108c1f8871f0222 0x210c1558b0d1056)) (q (w 0x2b443b8859032a 0xda447040b581d2 0x14ac302835f016f 0x223435383a50a5a) (w 0x5e41bc84a1133a 0xaac42185dd0aca 0x1ede33a80ad10ee 0x40c076852d1a49))) (q (q (w 0x245c47e857f098a 0x10741e884a1133a 0xefc33a88430bba 0x19c1e987b7196e) (w 0x11c08b8079013e 0x21640ca80e9016a 0x18bc586882b0fca 0x179c2f48865093a)) (q (w 0x95c16382ab1086 0x21dc116880104ba 0x2d644a887f015a 0xb1c24d86c30c5d) (w 0x17a42f3825d04ae 0x2254116869b0aae 0x3fc19340b5816a 0x1afc31740e986f2))))) (q (q (q (q (w 0x179c2f4849d0f6f 0xaac1848d028fcb 0xf6c0868a368613 0x28de13583aa912b) (w 0x22544c489b3031a 0x349c681837b06fe 0x210c2ee830910b2 0x9c05688770556)) (q (w 0xe544b386b88613 0xc24580c82b112b 0xaac2f68219043a 0x21dc40085d50bd2) (w 0x220c3f28865015a 0x95c11682c7016a 0x784580430984ba 0x21dc2f485ed0612))) (q (q (w 0x1f944328801015a 0x8b416380b51106 0x2d4a184c25d04ae 0x220c184887f0d76) (w 0x95c11682c7016a 0x2d62f3825d0bd2 0x8b633b85030d21 0x310a184c395145d)) (q (w 0x36546b447e586f2 0x364c4e84b0183c2 0x2c2e0f083811292 0x8a602c8229040d) (w 0x17ac2f382210b3d 0xf4c53b4b0d816a 0x1c243bb4bc98fc2 0x7645e488769797)))) (q (q (q (w 0x97405680b50452 0x12f407788169793 0x16fc103864113ba 0x101c1df83d300ca) (w 0x76424b8bc9196e 0x21dc12e80b50452 0x8842d04bc9815a 0x45447583a497b7)) (q (w 0x8241f8871f06ca 0x29dc3fa864f00ca 0x27741138b0d102e 0x17542e8880110de) (w 0x8a415584231792 0x2b443b825d016a 0xf344aa88588847 0x21bc1108bdb09be))) (q (q (w 0x179c2ea85d11002 0x108c05a80ad10ee 0x3844cd88888e3f 0xe0440b82fb1056) (w 0xea44bf835906f2 0x88411382ab0756 0x2d416287990312 0x15fc1e884028f33)) (q (w 0xb1c114849d00ca 0x81c0078257083a 0x2b405a825d0f32 0x21bc4aa85a0883b) (w 0x179c26f8859083a 0x974103800f0846 0x200410c81ad015a 0x1e6415580b503b2)))))) (q (q (q (q (q (w 0x1afc6b0441d8e3e 0x1076432841d1106 0x2e0c2df83d91269 0x39c21b863b0cee) (w 0x337434a8699005a 0x210c2ee836513da 0x2b443b80b503b2 0xf6620e85070afe)) (q (w 0x198c400892b0b3d 0xaac2f585e713ba 0x108e2bf80b503b2 0xf6621183d9102d) (w 0xefc211c36519b9 0x20044ee8bdb102e 0x179c2bf83d90baa 0x10740568877016a))) (q (q (w 0x18b42838d8c87b3 0x18b61df8403083a 0xaac1b28d7b0755 0xaac4ab8801083a) (w 0x21bc2e880b503b2 0x1c7e056887707b2 0x18b23ccc18d0839 0x1f841e9825d0452)) (q (w 0x2b443b83d910de 0x2a6a114c0b503b2 0x10742e882290a0e 0x2b443b83d910de) (w 0x2d4113871f102e 0xd643cc83aa8453 0x157a114c2ab0452 0x1ddc674860b0d46)))) (q (q (q (w 0xea4149833b0e12 0x8640d8818d0756 0x210c2ee82291002 0x1f8453384590556) (w 0xf64437841d0ba2 0x2d40ec80ad10ee 0x35c6a584b08453 0x82416c89390cba)) (q (w 0x17ac213825d0bda 0x21fc3308221015a 0x220a1ecc0b50452 0x20ac4f9838111ca) (w 0x21fc05a83d903ee 0x139450343d98452 0xf6440b822910fe 0x89c114887f0ce2))) (q (q (w 0x26c45634227816a 0xf6440b8227083b 0x2d4a113c22910fe 0x97416385e70bd2) (w 0x21fc20e8257044e 0x23b425842578452 0x198419582d90cba 0x109c2f68257102e)) (q (w 0x81c03080170bd6 0x2d412e8227040a 0x2b6114887f015a 0xba205ac6750d25) (w 0x128425c4205836a 0x8a654f89b2844f 0xc3212bc1d90fcd 0x180c352425d85a2))))) (q (q (q (q (w 0x6ea20ec52907b3 0x140c36544278de2 0x17ae36787648bbb 0x33522f6c6d11641) (w 0x15dc3f584c30212 0x1c7e0c68ae68c5b 0x18cc23b849710ca 0x2b605685e70bd2)) (q (w 0x179e08180e50255 0x6de0db83c50b2d 0x78c2f4c3db0fc1 0x200607789048f33) (w 0x1c0a40bc37d0dbd 0x77c4c4470389be 0x13ac348482b9366 0x48445648438cee))) (q (q (w 0x41c3694859911e 0xca444448658206 0x21de1df88fc90df 0x424026804b1319) (w 0x4d61a1813490ff 0x1bd21a1c1bb0b35 0x1c1a2cdc1ed0dfe 0x2e44441c38306fa)) (q (w 0x23b6055817891cb 0x1052495c4a11339 0x764189495588b2 0xe94106894292ff) (w 0xa3414985ba93bb 0x27ee17089fa93e7 0x3492503c18f18c1 0x41c0954a9b88b2)))) (q (q (q (w 0x15410e4ac780da 0x2f261ef8b0d809a 0x105439588650992 0x3dc3b04bdb8e2e) (w 0xe2c1ab4bef81f2 0x98400f81370d0a 0x284051875b1372 0x2b43df82d9013e)) (q (w 0x31fe22b84c898a7 0x9ac3834cbb911e 0x87c368828d0676 0x41c1d483ab043a) (w 0x6fa661c1210246 0x87410c8127146e 0x33c61ed84c8946f 0x1b2a69dc8650da6))) (q (q (w 0x1c9c20a83c709d6 0x87402489169a83 0x81a6a5c1e307b6 0xe540bc805d053e) (w 0xe926b0c1931972 0x35a63898341067a 0xf0425c8a7d0b25 0x132422b84f10e6e)) (q (w 0x3b42508cc3111e 0x35a432385e501ca 0x128469d86d11312 0x15dc6a580e501da) (w 0x48434783aa94fb 0x29f457e8c3f1966 0x191c3458b8494fb 0x129c3788d690376)))))))))) (q (w 0x4843f583ab0da2 0xd1c27944a78aee 0xf0459884b8868f 0x1e9c65c87ba8d17) (w 0x93438286469663 0xcb38bca 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2576128490155799620174094440783916),(4,14563614787),(6,1805979735667294212),(8,1040455223477985427),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,7674638256168252850309),(28,8117414157133615939717),(47,76774980796214072717869191),(67,127006881996969),(78,6778748933),(85,113260906021007),(86,235),(90,8523710524),(91,262470492037476332793393266734),(100,10404378033821774479387),(102,1270064574820999191),(104,6174203923),(113,1823994134915096582),(116,824256599484260375),(135,1026920227353051177),(152,8523710556),(154,1270064577169817627),(158,9224371956933029240979),(160,999901933895573646),(161,981889732597473426),(162,9187550532427432124542),(174,8228238752157111845004),(176,8634116660276118233255),(182,67405731871198902352060564),(194,32988570296337),(205,140754602811568),(206,6308945975),(207,140204444541154),(208,1121530462130856105),(209,6510231572),(219,468429893160738821),(221,10773132750418941878276),(222,10773348923201055662084),(223,10773348927599370608644),(234,810742502202318980),(235,1026915284316102788),(245,10846928735012546469894),(246,10847144907794660253702),(247,10847144912193109417990),(257,819750800968704134),(258,454896551270432809),(259,1035923583082487942),(260,1035927981531652230),(275,6174728260),(276,262463237744594295481530769412),(278,884827),(282,57128534157826009028796549),(291,1013428127618597000),(295,38085074311363111413989420),(299,752167665607172197),(301,103915594285212),(302,34088820334630),(303,1103486374659940518),(315,140753461969069),(317,810740302977540228),(339,42373828161878637430324623932461809798),(345,2150158271677774314969489413120046),(363,15089697890763104739346),(374,486445941139087401),(381,846777897163456660),(386,828761848849604741),(388,1153061709118447799),(389,140204444647640),(417,5922731030750571264488588374769668),(419,36875705900513246224801843),(425,1099002567986733211),(426,12950091770787864870978),(451,252559716987521837668862312452),(454,1153058410180567209),(470,80273342496835),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(481,973052910733293934067721584646),(483,1459221259950268420),(488,125358017388676),(492,572024229798330447),(494,1468220762757849094),(495,1468229558850871302),(504,1035945575865442438),(508,1121527164602957921),(520,15905554492),(522,15053020595190753755202),(524,923326993851793540),(526,572024229798355023),(527,932334193106534532),(529,6510116917),(530,986377388634980484),(531,14905203422929881440260),(532,119860593524899),(535,57181383303245),(537,58830852235332),(560,38387453479846891496267846),(561,136905573982392),(562,9445804942310728138925),(563,75264266387692935362035880),(579,8634089656273022886021),(595,90552450345192613884011887178651272911795610219331588),(600,119861130453138),(601,549493036850651186),(615,140204444541112),(616,569517405619501529370367164550),(631,6376087572),(652,15034196124),(654,6510329885),(666,7010591510958326538409),(700,213861857525859),(702,15436906723),(717,262474118076930293647676858374),(720,129757741613220),(723,130857387319462),(734,981902380337037398),(738,83017289097254),(750,745540),(755,5838626824),(756,4464575992130506637319),(757,1643872141999194156),(758,262463237744567271133242507268),(762,1639370194458083372),(767,130307430383788),(771,1648386740300070990),(772,1648378493358686254),(773,1648386740299874350),(782,1144045712428351662),(789,9482693908164808835208),(790,5963328036398969960842355181682711),(798,2150170653798360943369593620054020),(835,139654822838458),(837,468429893161074765),(843,1148544913002389673),(846,9002857885317668872340),(847,1031424932129874068),(854,53332488609824),(866,1751936540138848260),(867,6509740040),(868,1769950938648330244),(869,6174761028),(870,70730462401132714161053846),(871,1751958533056086060),(872,1823994134176776196),(873,1842008532686258180),(874,7748447747163028619411),(875,3252489),(876,3350793),(879,69826370846779),(880,663629),(881,25994340335139282386731012),(882,3186971),(883,3318043),(884,3350811),(886,3252517),(887,3285285),(889,3350821),(891,262460819745340580137078677510),(892,3285287),(894,3350823),(895,1769972931565568044),(896,14646976032994075500562),(897,1013430876867526816),(898,14757656497436332810258),(899,1819512527466643500),(900,1842030525603495980),(903,3221594144),(904,828755251310133381),(905,14905230450026009223186),(906,14352044320389790793794),(907,14499618272979467206722),(908,14794766178158820032578),(910,9002857885317668872356),(911,794704),(913,3252549),(914,3318085),(916,1035953266741813289),(918,3252551),(919,3318087),(921,14942340130748496445506),(922,218259904036963),(923,14610298737421724516418),(924,224307217989731),(925,216060880781411),(926,222108194734179),(927,139654822838463),(928,6510329888),(929,3318097),(930,3837386693622704234528),(934,3318111),(935,136351858475049),(937,269902968788186869195566759980),(938,3219821),(939,3252585),(940,80273342496875),(941,756685010740740136),(944,1026900988382969956),(947,1143994578694602878),(950,963850593599782998),(953,819735405523927094),(956,1035908187637710950),(957,1008886589873487968),(958,810728206269186100),(960,1040449722765156487),(961,657604719426961424),(966,70730683699002957085638806),(972,4464575992130506661895),(975,130857387729111),(981,1121499673590669445),(987,1148548762702717136),(990,7674633757517434462344),(992,69825498677335),(994,8191178623676855795854),(996,1067478470509592774),(997,73752924623199417563578428),(999,1117012568181407864),(1000,6510051376),(1002,8301827554675182936197),(1004,1013406683718885509),(1006,1121500773102297223),(1008,544992186539229222),(1010,1153061708313141311),(1011,544996034964398118),(1013,544992186538844167),(1018,1031448024222597253),(1024,4563894325),(1029,1040455772025577641),(1035,8523726907),(1038,1491011),(1039,1153052361860325581),(1045,17613609726801645310645872814238875652),(1049,17282012711237326575327518455906025508),(1051,12080873533),(1053,9408879913571680829590),(1055,1071983720276615337),(1057,7248535643),(1058,1148544913740587177),(1059,1148544913941913769),(1061,1116972980930379896),(1063,4361173682034490242070852326752391),(1068,51683221233697),(1074,1842020080779714564),(1079,855784546662424726),(1083,13221158932),(1087,47832446869511),(1089,1819524075560099884),(1091,463924093772251215),(1092,855785096552554646),(1093,6936804533563372576901),(1094,8523595838),(1095,6308945942),(1096,6383316631413488566420),(1097,827469),(1098,1148555359906357345),(1099,1103494072113733764),(1100,4026982453),(1101,9408812373322977894598),(1102,3837386676579804168214),(1103,53332622811168),(1104,105007051751446),(1105,47832447057940),(1106,1153061708313116883),(1107,67624126308374),(1108,393245),(1109,51682885484599),(1110,6174728212),(1111,119861130453143),(1112,6936791011218812985484),(1113,123709488226454),(1114,1035932930072174726),(1115,1121530462130839721),(1116,495453140528439366),(1117,9408695258289840373902),(1118,311992929939422362203222278210),(1119,77380661348783180349800610),(1120,92369446477864),(1121,1148519072331514006),(1122,1148519072331612310),(1123,127008761372838),(1124,1040450275608510614),(1125,968383332164452484),(1126,1148519072331636886),(1127,122060287959175),(1128,6863004042621361627236),(1129,69827176415287),(1130,77077802650529023699435670),(1131,8412724170455587283040),(1132,621503028255454755554388623508),(1133,1153045214430691488),(1134,30240126828564),(1135,8744810635517391839394),(1136,262470492037476332793191841836),(1137,1148549309102653602),(1138,314468810091802611547632033836),(1139,9002857885867424587923),(1140,6936804533563641110676),(1141,828762948696719423),(1142,67102983902946036691419280),(1143,12818186272),(1144,118761014739080),(1145,1053947328648847525),(1146,118761685926023),(1147,1071983718196240553),(1148,9408893424920318804130),(1149,140754199945385),(1150,5839028244),(1151,1013428677844189334),(1152,69825498669118),(1153,4026900497),(1154,37387422310420),(1155,1040432680804884615),(1156,1144045712428294318),(1157,1153052360450875589),(1158,828757450534715528),(1159,3557064724),(1160,1153045214162182304),(1161,101166009729078),(1162,69822679662614),(1163,5839044630),(1164,32989040254996),(1165,454896551270359060),(1166,8523579452),(1167,69822679760934),(1168,9003029041896664555698),(1169,6174507059),(1170,105007051849766),(1171,13540387581146570522690),(1172,274854729019115366590001463342),(1173,8187994189),(1174,69825297047590),(1175,140754199961781),(1176,17614360265099242864724736733840719876),(1177,17614360195764021198591594200123359236),(1178,262473514794756239832709087236),(1179,57181383041069),(1180,1121496924677243028),(1181,572010484829143110),(1182,53332488618001),(1183,69822679744544),(1184,4058752127206357917734),(1185,34088551882790),(1186,8449437548707872874653),(1187,3837386693623106936873),(1188,4685941425713019543593),(1189,77682671420237203461447816),(1190,314470321470415540720478142508),(1191,604185468120939107331091906708),(1192,30240126844950),(1193,9224471039422762541239),(1194,123314529255307582965866562),(1195,3837377660034230853670),(1196,69825297080375),(1197,12080873493),(1198,6644334612),(1199,9194176534),(1200,9003029041897000100018),(1201,6510329948),(1202,794718),(1203,1826913),(1204,450613),(1205,3557179412),(1206,6174687285),(1207,130855843790957),(1208,4026966052),(1209,9445804951108767580364),(1210,1837529677708247086),(1211,1148555905367113890),(1212,25994783133581884581265412),(1213,51682885550135),(1214,120411020517526),(1215,91813382119446),(1216,10133700616),(1217,15905800284),(1218,114905475416096),(1219,9003042556540749824092),(1220,1787965337157812228),(1221,753717),(1222,391851654179504150),(1223,1121526064957112516),(1224,50581091942420),(1225,8523620405),(1226,6509723656),(1227,8191210155471317213334),(1228,572010485164728352),(1229,10133700628),(1230,8187953229),(1231,486439340982190102),(1232,22542136033297),(1233,9999974468),(1234,9002857885867559002276),(1235,8188166197),(1236,71939720383737310022566057),(1237,3691421732),(1238,8301958157414907936913),(1239,98967321542696),(1240,794677),(1241,1783483730447679532),(1242,7248510996),(1243,7248511027),(1244,8633927506343123763357),(1245,6174695484),(1246,6174572604),(1247,6510116893),(1248,9002857885867424759941),(1249,9002839869819446468756),(1250,3557179428),(1251,71333560125763489279221905),(1252,1121499673590669476),(1253,9224227824150620029085),(1254,1121500773102297238),(1255,69825297104947),(1256,572008833883758630),(1257,53331817504836),(1258,47834259308599),(1259,53331817111572),(1260,53332622442525),(1261,1148555359906676919),(1262,2287666511357753499685),(1263,5839044663),(1264,1148555359906652350),(1265,140203706245310),(1266,8188076061),(1267,122602056810528),(1268,30239321489415),(1269,62870636653085369849487502),(1270,50581561843732),(1271,1157562005646721078),(1272,130855843242033),(1273,468430992672546863),(1274,7674624745369370738828),(1275,68914527372429977790414868),(1276,9371909852130196578344),(1277,7748456756011550802067),(1278,140203706269883),(1279,9999974482),(1280,8188076092),(1281,32988100558865),(1282,73751522481490385890934932),(1283,53330475032593),(1284,8523595831),(1285,69825498636343),(1286,9445746397715198877729),(1287,6778429481),(1288,1144039658133823529),(1289,8187772957),(1290,140754200461537),(1291,5838708756),(1292,140753461944496),(1293,100066027552789),(1294,712733),(1295,604186074244114431924260602004),(1296,7674638264415596716168),(1297,5503164436),(1298,136905574064312),(1299,127008962560166),(1300,1040455223679320279),(1301,972895730301067411),(1302,1035950524204638342),(1303,1153061709118447806),(1304,8523317277),(1305,896317493198864519),(1306,32039596730626465721270276),(1307,5922721126019523290834496206839812),(1308,1071983720276615343),(1309,6198813159129051332648),(1310,77379554463061318959366301),(1311,136904567357624),(1312,1040432681274720431),(1313,846777897163235461),(1314,127008760520775),(1315,1148544913472413864),(1316,127008760733831),(1317,1022420481855627428),(1318,1022418282630906004),(1319,140753462108336),(1320,9408852906269715513494),(1321,6789226075723526119559),(1322,8523224525002509566087),(1323,8301827554674377605256),(1324,8191210148874247389329),(1325,936845490254913671),(1326,140753327890608),(1327,7248248861),(1328,8449437547608159715461),(1329,1076461478293684399),(1330,828762948898250902),(1331,495453140528439334),(1332,9408852906269715611798),(1333,8191183131675536392342),(1334,631420148985217473379543826582),(1335,8301827554674377588872),(1336,66497856797758229383905413),(1337,468430992873930790),(1338,1071978770998018193),(1339,123709555261576),(1340,6494006103054195196039),(1341,10470203527),(1342,20106683061891809031104470112618749973),(1343,134155788370125),(1344,5503361053),(1345,130857387729094),(1346,8523726910),(1347,140754200305848),(1348,100066027610166),(1349,9445881505702812680354),(1350,126454307012669),(1351,9261364533069014925476),(1352,77380661348778229326250146),(1353,125355601207437),(1354,16711950520),(1355,486445941139406884),(1356,32040260876464610472935428),(1357,18445188624546488454208307310419296260),(1358,752158315597078564),(1359,1787965339640979460),(1360,4058752127208773836841),(1361,17594132267013),(1362,495452590638030889),(1363,9408965480865357799581),(1364,2150190453584733520903729460592644),(1365,1148554810553540792),(1366,118209647976595),(1367,855784546460942375),(1368,999917878961954951),(1369,279253416822448149),(1370,999917878961037335),(1371,34088551628819),(1372,4161200147),(1373,9999892548),(1374,6510305348),(1375,69825498669088),(1376,4501460462632102674469),(1377,391851654649405462),(1378,4501496501875354673202),(1379,47831507435527),(1380,74960079244608755796574328),(1381,65289927304980064185040958),(1382,3837386691973973729321),(1383,69823657410009289765077124),(1384,1148536666665402575),(1385,1117015317564457080),(1386,62870636594536924620849285),(1387,69822679752751),(1388,999917878962176023),(1389,8523726942),(1390,7674638256169058181253),(1391,53199119357155448965890183),(1392,69826371133527),(1393,125907840303268),(1394,968383331761438748),(1395,6510215200),(1396,876604),(1397,876636),(1398,1153047412648550576),(1399,131404995559591),(1400,549493036112371767),(1401,972895730905170070),(1402,753723),(1403,74961075454361527884324984),(1404,1117010915222388856),(1405,69827176046639),(1406,753731),(1407,140204444418232),(1408,36573806527533111983923241),(1409,1148555359436914878),(1410,32039854998555396720312336),(1411,58830852235300),(1412,140203035205839),(1413,4685941425714160394281),(1414,468413397130878983),(1415,30239858483222),(1416,77379960255384546129690686),(1417,12064648055249806393410),(1418,6174416941),(1419,468430992672219143),(1420,6980149325),(1421,468430992873758767),(1422,2751725573),(1423,486445941273698340),(1424,1819512527466668073),(1425,3837386691975651647558),(1426,3837386691975785865248),(1427,1153061707843240112),(1428,486445941273698372),(1429,1040450275608494216),(1430,8523702366),(1431,8523595835),(1432,53803323994527483543601180),(1433,130857387704535),(1434,140203236540631),(1435,8449455565305607004329),(1436,108864805675144),(1437,572024229395554336),(1438,999917328870326407),(1439,8523309088),(1440,108312969494662),(1441,3837107435808439205893),(1442,3959873568),(1443,50583038468173),(1444,468429889805295621),(1445,140203236311206),(1446,105011884277854),(1447,968378385771675814),(1448,73752924488084832814137492),(1449,140753462198417),(1450,572024229395554366),(1451,70730204196258027511496836),(1452,564563529583912254038936363153),(1453,932341890627543180),(1454,77380661366799227187118225),(1455,51682885427238),(1456,140203236540582),(1457,2474716442742151706773866986749958),(1458,17614360195764928077450771906454241284),(1459,468430992873914404),(1460,69822209974304),(1461,127008761110703),(1462,1148548762098712766),(1463,140203236450472),(1464,6174761020),(1465,463926292258414633),(1466,55531511849020),(1467,490950090522591323),(1468,1148544913472413846),(1469,468400752277372945),(1470,136354073288824),(1471,8486529194685113376822),(1472,549496885678407762),(1473,30225949706249592599789572),(1474,544994935452770340),(1475,138004683088038),(1476,1148554809681100897),(1477,9445881514501657575622),(1478,9445881505701806047394),(1479,633902377769191262887582384285),(1480,122408425186410819356295234),(1481,119688342092277903713206338),(1482,15503843494),(1483,1144034165945630846),(1484,31435797993673398038110247),(1485,1148536114828992690),(1486,1148536114828992693),(1487,53331481591825),(1488,1098981675520925859),(1489,9261364504478491115668),(1490,4161085457),(1491,999917328869679127),(1492,8523395679381877997718),(1493,6789217027839052447812),(1494,8523620381),(1495,7674633752568625479820),(1496,4161011741),(1497,972891882479747205),(1498,118761014304901),(1499,7248511067),(1500,1040453574210543639),(1501,936844940499099788),(1502,118761685926095),(1503,118761216065669),(1504,972891882010058887),(1505,972895730971844743),(1506,1026939475584942212),(1507,1026939476256587974),(1508,98531291680769657035685929),(1509,1652879341253935148),(1510,8523413684433464918150),(1511,14966071328),(1512,140754603163823),(1513,490950090522591314),(1514,65289927304980062171529248),(1515,1148554809680076892),(1516,1468220762757849127),(1517,1182081069936244715450552555141403134587641860),(1518,631421359829728177797912141986),(1519,631420755293017883389604470946),(1520,62870636653085369849487496),(1521,4021840609817492029444),(1522,32946918347689637716729917),(1523,1099004218327867565),(1524,1099008066954502308),(1525,140204444647608),(1526,1121526065091354820),(1527,8412530535465772695652),(1528,6457112614906776092808),(1529,824251100920053800),(1530,6678478045741919027240),(1531,69520245219352135872135336),(1532,855785096552300583),(1533,1121527164602982497),(1534,5192928278685214803058177340702882),(1535,1035925232349929606),(1536,8449437547608159789189),(1537,53332421566496),(1538,6174384160),(1539,1153045214564909216),(1540,1153045214564901024),(1541,1116968032187777040),(1542,5839020087),(1543,5503483957),(1544,548917),(1545,9224493560170953719986),(1546,1946337300),(1547,140203236565207),(1548,463901001544704022),(1549,6509797398),(1550,1040413),(1551,794691),(1552,6509740052),(1553,9187491980684071469264),(1554,77380661308244735987212496),(1555,1153061707239112879),(1556,1153045214564942039),(1557,73752924452054386326446228),(1558,9445746397716004733073),(1559,73752924452054386326274181),(1560,130857387704527),(1561,140203236540623),(1562,1153061709118496990),(1563,77077654891907956163715217),(1564,8449437547608025669798),(1565,441397847553171511),(1566,549493036112338997),(1567,5839020054),(1568,1153061707440578750),(1569,1153061708313141438),(1570,140754602811582),(1571,1013431976714764448),(1572,1013431976714764445),(1573,1013430876934693021),(1574,9445804952206936891567),(1575,140204511600830),(1576,1148541614467727510),(1577,33899026021659107245098904584226635816),(1578,972895731106570390),(1579,47832447229984),(1580,123153825849411),(1581,69823015346208),(1582,4161183776),(1583,6510313552),(1584,34087612186641),(1585,140204444524728),(1586,136904298922168),(1587,1099005318040944804),(1588,140754200338648),(1589,69827176546359),(1590,140204444647649),(1591,9445881507353825247377),(1592,999917878962176135),(1593,761199607497760904),(1594,136905574064344),(1595,136905574064343),(1596,9445746397716005191837),(1597,69822679760918),(1598,69824827285557),(1599,427889798859579414),(1600,1153052360450580625),(1601,4161241117),(1602,1035953266741813315),(1603,1153061707239252158),(1604,118761685901447),(1605,507933),(1606,15101255815),(1607,8302034753247350726816),(1608,1810499),(1609,1153045214564941984),(1610,123705863200809),(1611,8302025743848535875744),(1612,8523374642),(1613,130857387614374),(1614,8302034753247350751389),(1615,8302034751047790600349),(1616,7248511029),(1617,75264266387694584629477544),(1618,54710092150717800872476688),(1619,7563957791726800871560),(1620,8486529173794392449040),(1621,129757741613093),(1622,53330475188253),(1623,6510231620),(1624,130857387704455),(1625,120896530006092538398015506),(1626,999919528296767638),(1627,123709555245192),(1628,1148518522240155798),(1629,47834259382294),(1630,57430728687705873198104658),(1631,1148519072331612326),(1632,8523224525002509721750),(1633,17614380530170430972451434583310876676),(1634,8449437547608159846548),(1635,8449437548707872800916),(1636,9150242661430939549736),(1637,1040432680737775752),(1638,8818579613909079687364),(1639,7564052382712339865754),(1640,73753182891143742128226472),(1641,828758550046343304),(1642,727940178971584252433408524294),(1643,1153058408301519017),(1644,1040457421293019305),(1645,436900846270341129),(1646,6510116924),(1647,67076383744045),(1648,391858251249369095),(1649,1468229559052197894),(1650,6510272532),(1651,13429779179795774930988),(1652,15053020599040051101762),(1653,1783494729120989230),(1654,69825498636310),(1655,1013431976379170966),(1656,463918595878076423),(1657,8523620439),(1658,999917328870719671),(1659,136904298660021),(1660,9039706321523815121043),(1661,1564701),(1662,828762948495523990),(1663,6789217063577542893701),(1664,1013431976379072662),(1665,6510067760),(1666,127008962699430),(1667,468430988847120391),(1668,9408852909568585629841),(1669,1153051260938985617),(1670,2990417),(1671,9445746396616224669841),(1672,5839044627),(1673,1153061709118423223),(1674,33539064520742),(1675,3837386668333064380454),(1676,47832446959624),(1677,9371702663459204046949),(1678,311992929976338370547801489474),(1679,76771438557433324471173196),(1680,999919528229519510),(1681,123314344679773857743667266),(1682,2150183030780791477478642004574212),(1683,47832447107091),(1684,10773348927599706152964),(1685,14315123789751604518916),(1686,9408965504507206680751),(1687,6510329936),(1688,9408852905719624155286),(1689,9445746397714998100125),(1690,9445881507354093674656),(1691,8188035117),(1692,69826371084375),(1693,123616465476733269268643844),(1694,572017629976780822),(1695,1837524728295251974),(1696,1010191112280866791583379898372),(1697,2576128491667288936085707345477676),(1698,262463237744553761983627837444),(1699,76775497444674020832575662),(1700,130855843766437),(1702,1008926177124515936),(1703,262470492037476332790507159556),(1704,14905446626106859135008),(1705,4058752127205888016406),(1706,999917878961954963),(1707,119687567288493311217205314),(1708,1648378493358686257),(1709,4026966045),(1710,631424986680973997978596769954),(1711,47832917008437),(1712,5172583969359515764981220412465302),(1713,12818587696),(1714,262474119257666047147430658054),(1715,136904567349432),(1716,14905212434527920979986),(1717,3837386668332997222408),(1718,130857387212871),(1719,30830486412040401280090116),(1720,9002826357370357186621),(1722,6308945990),(1723,47833453936695),(1724,4161183792),(1730,4161142801),(1731,1157533969040154760),(1732,14831730756),(1733,6174572597),(1736,855784546662424742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753081,get4 s2753081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c4106845d14cd 0x12dc28185970e6e 0xac4250870715ea 0x26243688577055a) (w 0x3465980e501da 0x15dc07280ed0942 0xebc5cc87e0841b 0x1e64345820d0762)) (q (w 0x2e6617284a10aee 0x1cdc1d381211975 0xd7c32385030682 0x2624383867915ea) (w 0x39407684a10da2 0x1c9c1e38d229a97 0x190c30585ba9a47 0x1ddc18983110702))) (q (q (w 0x35ce0848d3b03c2 0x1784583820f14cd 0x24c41ea8b229af7 0x191c2f284151647) (w 0x128469d86d11ad2 0x23842f98b849afb 0x25326bfc1dd041e 0x360653382190362)) (q (w 0x36041078b071afd 0x15dc33a864705aa 0x1d1c6bd87169aff 0x132422b8d7f0a62) (w 0x35f408185e7111e 0x1e642bb84a10a06 0x10d41d782e51af7 0x128425e83c50976)))) (q (q (q (w 0x35862a38d609afb 0x13146bfc45915b5 0x358443d8d818a5a 0x21d4250850317b6) (w 0x62403a4d8385b2 0x32cc59187369b1b 0x2c8e250800d1312 0x20cc34482d50c8d)) (q (w 0x13241098457170a 0x2c8c08185e7111e 0xebc2bb87990a06 0x12f41e284bb086a) (w 0x1eca16ac2ad0942 0x10d41d78d831446 0x218425084bb097a 0x12f41e28d7d104e))) (q (q (w 0x2cbc2f646898942 0x223c43d8103020e 0x17b643a851f0a8e 0x304237809f07e1) (w 0x14b435448338806 0x4bc432839f082a 0x19d441980690256 0x17b4684887b0a06)) (q (w 0x21d44308497032a 0xaac15a82d50f2a 0x13f417284c10d12 0x12ec21a83af077e) (w 0x17b625084bd078a 0x1014201849709cd 0xa3434683a48d13 0x1bd46b481ef0c8e))))) (q (q (q (q (w 0x41c2c586c90da2 0x179c095821d043e 0x35f61e283af0942 0x162c383828d0431) (w 0x1a341b486470bc6 0xea41d58d690676 0x132408181250da2 0x1a4036868907a6)) (q (w 0x12ec26086651afa 0x12f41e283af077e 0xb94346c5a90942 0x86c2c886929afb) (w 0x1bd438381ef0cf2 0xe8436486d115d2 0x179c095812f020e 0xab415883c5075e))) (q (q (w 0x161c1a086468bcf 0x19e41af8693074e 0x40c09286d10e0e 0x1a2458383d30992) (w 0x179c034806d0426 0xebc1df84c10cca 0x16a425084bd078a 0x17b46be82ad0562)) (q (w 0x158467184c48bcf 0x2f6c34688748bdb 0x12ec21a83af1af6 0x339425084bd078a) (w 0x2c4a346c45709de 0xb5410983df160e 0x12ec21a83af0d1a 0x115c27784a1097a)))) (q (q (q (w 0xb56264812b00da 0x33942f380ff111e 0x1d22f3c4a105ca 0x2c4e20a868d8db2) (w 0x20125edc5471a11 0x10543c28bdb1b02 0x4ac09788650312 0x1afc4024ce38ffe)) (q (w 0x147c20a8c930a5a 0xf4c26484c510ca 0x64c67180690d12 0x199450b85030f46) (w 0xebc1df84fd0982 0x128425d84bd086a 0x12f41e287f90ffe 0x17b2671c5e70942))) (q (q (w 0x1cc420a8d57110e 0x40c08388651312 0x338c0c684ff0252 0x10d41e285e70ffe) (w 0x128425d84bd075e 0x2e641728a7d0bcf 0x2c3426445ed8bce 0x2f22443c8650da6)) (q (w 0x128444784c908ae 0x7bc1258cc2961b 0x41c10e86c90dea 0x221c3988b0d0246) (w 0x2c3607280ed0942 0x32545ccc0090ad5 0x131427e84970a3e 0x12841d88afd106a)))))) (q (q (q (q (q (w 0x1afc35b4b0d961a 0x18342a3839519c7 0x35f66ac86de9af7 0x32ca6c1c8830a5a) (w 0x35f44d94cb38bc6 0x18ec3534d7d8ee2 0x1ddc20a8d590d16 0x190c34587169b1f)) (q (w 0x19f430483490ede 0x1ba438481330dbe 0xd7c34941339b1e 0x26cc10d863b0b12) (w 0x1bd465981ef1a96 0x41c4c486c9001a 0x39407684a10246 0x2bd22c4c2ad0562))) (q (q (w 0x363e39b89b30a06 0x34726c9c50316e1 0xe846c98ae90266 0x35bc036812d073e) (w 0x162444784c908ae 0x3ac17284a11632 0xab415880e501da 0x147c5cc4133961a)) (q (w 0x131427e8497032e 0x2bf441a87a90f16 0x2c3415a81330762 0x330a099c0eb0942) (w 0x41c2c4800d1966 0x2c6407280ed0942 0x179c2f681328b13 0x29f4345820c8267)))) (q (q (q (w 0x128460f85770f32 0x114427f87368bdb 0x1584262889f0abe 0x10bc2b1478b8942) (w 0x14946ab8ce9085f 0x26240068cb30f16 0x634250810710ca 0x14940368d6e94fb)) (q (w 0x29f444784c9025a 0x17b460f818d0942 0x39407682e50266 0x1c4c32341338bce) (w 0x18b44028b2f0cf6 0x1b4459186f51ac2 0x1fcc07f81070d92 0x15dc34585a90fe2))) (q (q (w 0x9246c745ed8942 0x13c432387130486 0xf6c20a89890da2 0x17b444784c907aa) (w 0x12842bb8d3b0d16 0x57a2f6c7ff0fe6 0x1d6c04580150a2e 0x5d405181370276)) (q (w 0x2c42a3878502f2 0x220c1008291100a 0xda419387070112 0xeac1bc83590676) (w 0x1e8c0c987ff0752 0x1afc5ae40b1815a 0xa4605684970c1a 0x80424c8add1475))))) (q (q (q (q (w 0x18b61ca8cb902ea 0x2cc40287850a8e 0x114422c845b15b6 0x1ff425084c51a7e) (w 0x1afc52e445b8326 0x14ac42188050bde 0xaac3ff87f3082a 0x201431687849477)) (q (w 0x114c22f852d0166 0x22422d851f1476 0x2c6405882ab126e 0x262436886dd0326) (w 0x484091810710ca 0x1ff43f980e101fe 0x1e8c3f882d90bda 0x179c07680e501d6))) (q (q (w 0x1a4a044c13305ca 0xe7444180b38be6 0x15d42e48601150a 0x19d43998d690c8e) (w 0x1fcc14888050a56 0x1e143fc87bf0ffe 0x28c257801e88b7 0x4dc4d6817301be)) (q (w 0xaac56e8bf30eb6 0x6243c2849908b6 0x11c026812d02fa 0xf4c22b8b191ade) (w 0x22444784c90a3e 0x12843fc85ed0ffa 0x39407680e105ca 0x179c07587a30fe6)))) (q (q (q (w 0x2b409987f105b2 0x116e1e084b88113 0x14843698ce9082a 0x223c264804d0a4a) (w 0x2240c68a7d025a 0x39409987f30ffe 0xb9425085e701da 0x349c2f08d4e8113)) (q (w 0x1c5a099c1e1154a 0x349c395820f160e 0x21fc0998d6f07be 0x34642778435078a) (w 0x115c60684bb097a 0x42444784a113aa 0xdfc1c08cea8267 0x1e645808aa51312))) (q (q (w 0x3b422b8d6e841f 0xe7c10e445f81ca 0x27a40ef806d0626 0x3b4072820f08be) (w 0x275422b8c0d0266 0x83e084888f0942 0xf140c4887f1625 0x228c68c84ef086a)) (q (w 0x115c60684bb097a 0x42444784a113aa 0x179e1bf8aa888bf 0x191c1688b631a6e) (w 0x1a2c20a84eb09e2 0x30342bb83db1a76 0x223c25089d508ae 0x117c07280ed0212))))))) (q (q (q (q (q (q (w 0x17b6044820f0ffe 0x275422b8c0d1add 0x3b4084888f0942 0x83c3ff845f01ca) (w 0x201222fc5ed0112 0xe043fc87850522 0x4b4189818d0312 0x1ff422f887f00aa)) (q (w 0x275410787bf0bda 0x22625080890212 0xa4631f83470e25 0x7ba1a0c3410e25) (w 0xd1e10d821f050e 0x1494094886519d1 0x117e25084bb0ab6 0x1b4c2f6c06d0255))) (q (q (w 0x15410d462d90ca 0x1a2e083806d0992 0xb4c0bf813501a5 0x1b6436980751572) (w 0xf1443f84150dd2 0x228c68c84ef086a 0x275422b84bb097a 0x1d6084888f0942)) (q (w 0x41c069c1031705 0x10d426281358762 0x1b7633c8ce682ff 0x1c5447087998eca) (w 0xac45748a3b8a06 0x86c10f83a103ba 0x2e0c014802f163a 0x29f621a83b107aa)))) (q (q (q (w 0x1bfc580c6790d25 0x1d546598b0d8bea 0xa1c37a86f90562 0x86c1a3821f0742) (w 0x5fc014802f163a 0x12ec25e843514fa 0x42425084c505ca 0x29f644781070206)) (q (w 0x6fc10e824103dd 0x330a0f7c3471a52 0x41c3688b2f1642 0xe241d14b138206) (w 0x6fc121824104d6 0x143c34a43a39a52 0x2c846a5835f0cf2 0x87c0ee85b50562))) (q (q (w 0x7bc58983a30436 0x1bd438d86f11966 0x48c36486d1001a 0xb9453e80ed0242) (w 0x41c08181090112 0x128426283b1111e 0xe8e1d78b8283bb 0x16cc3234a7d8206)) (q (w 0xd222d9c33d0dbe 0x1d9437286cf019a 0x190c31d86930bea 0x2ba451d845d0b72) (w 0x130c1d082b1073e 0x86c1d78181050e 0x2c74014802f043e 0x13bc563843514fa))))) (q (q (q (q (w 0x128425d8089097a 0xac458646e583ba 0x1be43aa8cb30742 0x42437283470dea) (w 0x86c1438b1d0206 0x29f4014802f043e 0x22456384bb086a 0x1b9625084bd05ca)) (q (w 0x218c3cb84990805 0x1c4039855b126a 0x4a41e9845700d2 0x10d437284c90256) (w 0x12f427783bf075e 0x77404484a10976 0xac41af86dc8dcb 0x32cc3b48cc31642))) (q (q (w 0x39436884a1001a 0xb94084810701da 0x19f42d983a68dbb 0x34a4590821b06fa) (w 0x14142d9c5311986 0x77427586dd0816 0x3465987470242 0x1b4437881ef0942)) (q (w 0x48c07286c90dea 0x42408386e501da 0x29f236ec2e50112 0x4842d94755820e) (w 0x7bc0068cb30e8e 0x1b2437a86d10de2 0xb9408481070246 0x102c206842d0ac6)))) (q (q (q (w 0x128436e84b90eaa 0x39407681dd0112 0x311a0f7c6e50242 0x20d464a85b38012) (w 0x2bf427e8c1f0a3e 0x1a2a0f7c1dd03de 0x1bcc44386d31a52 0x340df868a8dbb)) (q (w 0x1d561228cb30dde 0x86c33e85b70d4d 0x1bc46948b21073e 0x9ac35083a4961b) (w 0x35a42da81bf0c8e 0x1bc4586821d043e 0x2c3622b86d11ade 0x34a41cf86ed1af9))) (q (q (w 0x1a2c5e48265055a 0x115c0968b0d07b6 0x1d5436e87310992 0x16c419e86468e63) (w 0x220c33e86df074e 0x191a586c2b11642 0x28dc6b486a10b6a 0x35bc3788b0d0752)) (q (w 0x1cc403681270da2 0x1d543a88531024f 0x3b40728c3f0dba 0x132422b82e50112) (w 0x77427584a103de 0x115c3aa8ce90dca 0x30fc36e81dd0992 0x1b9407680e503de)))))) (q (q (q (q (q (w 0x1a8625082e50112 0x2c2c18981df1add 0x14c435081df8702 0x774264845709d6) (w 0x7bc61f86dd0ea2 0x22437280ed01ca 0x35ba398c4a105ca 0x33a44f4824b1ae6)) (q (w 0x1b7435087310ab6 0x22437280ed01ca 0x132422b8c3f05ca 0x1a860ee84a103de) (w 0x14c4398c40d1a81 0x132422b8126946f 0x3b40728c3f0eaa 0x115c3aa8a370942))) (q (q (w 0x30fc36e87510992 0x49e25080ed01ca 0x132422b8c3f03bd 0x104c39841df8942) (w 0x115c09381df0a62 0x1b743a881dd0992 0x3b407281ef187e 0x128417280890dca)) (q (w 0x158c21683c6824f 0x1b743938127031a 0x3b407281ef187e 0x12e417280890dca) (w 0x872093c4a10d42 0x2f20eec21b1a52 0x329404f8173029a 0x1f120efc78517ea)))) (q (q (q (w 0x4e4048826118a6 0xc0c0ac815f039e 0x191c2d8860883df 0xf0c20a876f05ae) (w 0x2b6c44684590526 0xb9459786750a06 0x12f421a87ff0fe6 0x42425084c50976)) (q (w 0x49c44781070206 0x26e4617875a8787 0x8040ff813717ea 0x32e42a38d6102ea) (w 0x64c1e18805072a 0x1fec33187bf0f46 0x1fc416c80ff0112 0x49c3fc888f0212))) (q (q (w 0xa45c143c3815a 0x6340c083c28d43 0x40c08386a1025e 0x10d43f98089111e) (w 0x49c25084bb097a 0x1fcc0448b828787 0x128425d84bd086a 0x1b9609381070206)) (q (w 0xb6433187bf03dd 0xe4452c41ef815a 0x12640ef81ef1372 0xa409781890f0a) (w 0x4243f886e50046 0x2243fd87bf01fe 0x128425d84fd097a 0x49c0c983c30a3e))))) (q (q (q (q (w 0xa449a41df815a 0x7be264812b08ae 0x156c372c029025d 0x128425e84bb08be) (w 0x77c51187a288bf 0x13bc0f7845f0ff2 0x1ffc3f980890786 0x128425d84bd086a)) (q (w 0x13bc0f741df824e 0x12ec25e8435111e 0x4c440243c38942 0x35bc2d48d610e63) (w 0x1fcc1e3840b086e 0x1c9c3f884b705b2 0x2b6a3aac4a1098a 0x1ffc3f984a11536))) (q (q (w 0xaac3ea875a8f8b 0x2c409b82a70fab 0x358410081750af6 0x20141ca8cb90a8e) (w 0xb6436887fb0f8a 0x64c3f986c50db6 0x13141e987a30ff2 0x1d5425c850f0942)) (q (w 0x1fe43f880e10942 0x4c429842a78f46 0x1d56205840d086e 0x1fcc3a884b71706) (w 0x4dc3ea80aa8f8b 0x5d40bc82010162 0x20141ca8cb91ac2 0x1fcc6a0844f0a5a)))) (q (q (q (w 0x1e8c3fc81930ffe 0x1f1425c850f0a3e 0x3fc07084a1054e 0x1b6c3f882d90da2) (w 0x158a058c7f30d8a 0x355c153cce9168e 0x2624058878b0a4a 0x41c090812310ca)) (q (w 0x1ffc3f984a10212 0x3ac07280ed0112 0x237a058c12703be 0x16742d1833903fe) (w 0x191c2bd82d70b9a 0xf6c27885790ffa 0x2e0c6a089350e42 0x1ffc3f984a1078e))) (q (q (w 0x115c1e987fb0f7e 0x15e605687f1077e 0xf6c3fe857b1799 0x1fcc5c186db808e) (w 0x15e418383d30ff6 0x15e63fd866305ca 0x98462981410eb5 0x1e140ff827d03a6)) (q (w 0x6242e6859d0b46 0x1343fe812d0af6 0x1d443648d3b008e 0x1efc3f987550e8e) (w 0x13241e9851f0cc6 0x506056842b077e 0x34f43aac5b70625 0x35bc3a385310702)))))))) (q (q (q (q (q (q (q (w 0x1b6c3e2c4570d92 0x15e420681410fe2 0xf4c44787fb0fe6 0x22425b84a10992) (w 0x3ac3d180e501da 0x50609380b103be 0x1c046b482431b05 0x14c433a8647122a)) (q (w 0x1b4c69d873500aa 0x105439b874b0ede 0x1fcc38c87170e66 0x13ac26484570ffe) (w 0xb940a084b90a1e 0x77c07280ed0112 0x49c25080b1111e 0x50621685628113))) (q (q (w 0x13436982a70829 0x2240c68521025a 0x39407687ff0fe6 0x1284264845703be) (w 0x22609380b1111e 0xbba058c8c51035 0xbb40da81278d1e 0x1afc2a38c9283bf)) (q (w 0x116456d881b0487 0x205440784150326 0x10d427e850303be 0xec431684bb097a) (w 0x223c08184a1098a 0x177c2f289a6854f 0x223c153817e8af3 0xa9e25084bb097a)))) (q (q (q (w 0x12ec50b81df0f49 0x223c0bf82a70942 0x5fe25084bb097a 0x206c4078bdb0f0d) (w 0xe7c1d0888d05de 0x2c7410f817d0312 0x13f40bf8029005e 0x5fe25084bb097a)) (q (w 0x206c32a8395189d 0x201c4078b130162 0x5fc07780ed102a 0x223c08480ff066e) (w 0x22425084c50762 0x29f40f7417f8cca 0xa9e1d78ac7102a 0x10d41d78ac701a5))) (q (q (w 0x34e25084bb097a 0x17942f182cf0c8d 0x34c09583c30d42 0x1fc20140d3854e) (w 0x2bbc3be8499054f 0x1ae40bc805d0156 0xe54461865505c2 0x113c296881b0162)) (q (w 0x147c07f8865082a 0x64c16a80ab902a 0x4cc40787a5100e 0xebc1df84ef03be) (w 0x128425d84bd086a 0x2240bf8337142e 0x2b1c06941338cca 0x12f421a83af09de))))) (q (q (q (q (w 0x22409984a10976 0x83466140d382fe 0x39407781070b12 0x1c4a099cb19041e) (w 0x191c34581df8da2 0x12e457a85870b22 0x128427584f11086 0x2c846c18530841b)) (q (w 0x221c3a5876f0562 0x1c6438b87331a76 0x132422b820d082a 0x12841078b190266) (w 0x3bc40a880901ca 0x19d449584148267 0x17d2106c52b0a5a 0x13ac27888431a6e))) (q (q (w 0x3bc36e876b081a 0xeda107c4a101ca 0x6a4170805d079a 0x2c446181790156) (w 0x102c22b84c901fe 0x64c1ca820f0a62 0x2044407895b0a3e 0x83440d83370ea2)) (q (w 0x128407281330dba 0x19940bf8809102a 0x34c0778089100e 0x275422b8a368157) (w 0x1d4440a820d0156 0x20240bf81330dba 0x34c072808901de 0x14b451d40ab8942)))) (q (q (q (w 0x230c15883a11036 0x144038815066e 0x10d40bf8b1d1a32 0x4ac07f83c50976) (w 0x86c10f828703b2 0x128407684bd005e 0x2ac03886650112 0x141d082ee800b)) (q (w 0x2c7425e802f043e 0x128405580ed00e2 0x2ae1e089d2800b 0x262440a81210f15) (w 0x40c0838ce501da 0x128426283b1111e 0x114466d834681a7 0x177c67486f51262))) (q (q (w 0xbb40da88650d92 0x41c0818109078a 0x12f426283b1111e 0x3bc25d850509fe) (w 0x1a844ca41338942 0x12ec25e85050266 0x41c1d880d301de 0x128444784c50206)) (q (w 0x219403686c681a7 0x14946ab84151312 0x117c07280ed0a42 0x2ac40480d3102a) (w 0x10b462f40ab8942 0x33a40bfc4b90267 0x39405586dd082a 0x202440a845f01da)))))) (q (q (q (q (q (w 0x34c29085250942 0x2312055c0050112 0x20a407f82c9066e 0x220462b81290c8e) (w 0x117c2ad85e50bc6 0x2ac60880ef0976 0x128400280d30a4e 0xbba002c6650112)) (q (w 0x2552055c3630372 0x220c35486ab09da 0x2314164896a81a7 0x219436880d28373) (w 0x10d407783c50156 0x4d2055c1070206 0xe744e740d3886a 0x34c01789c505de))) (q (q (w 0x201405586a1025e 0x1ffc3f983370372 0x3bc25d84bd086a 0x3fc25084c50fde) (w 0x4243f881070206 0x143328089111e 0x34e0268d8c8157 0x2194264812b0252)) (q (w 0x3fc0dc41358db2 0x115c29684c9100a 0x1d43f88135082a 0x10d43ff87f3078a) (w 0x13bc25084bb097a 0x3bc33283370156 0x83e00280890fde 0x1054432802f121d)))) (q (q (q (w 0x1fc40dc88050a5a 0x83c1e180ff0212 0x10d43ff87f3066e 0x13bc25084bb097a) (w 0x143f780ef0156 0x2ca044c6650112 0x1afc64940ab86d2 0x6e60c982428167)) (q (w 0x862107c4970801 0xd7c580421b837e 0xb5610085cc8487 0xbb63398b4d0641) (w 0x191a1a3c0251685 0x19a1b1c5e50bc6 0x1164399439f813e 0x18fc4e786a50682))) (q (q (w 0xcec354444f965a 0x11442b0445f8cfa 0x156e3068a8289db 0x1cda2c4c7330e79) (w 0x191a316c50f0a06 0x2c6c14889b30cfe 0x26243698d6f082a 0x360068cb30da2)) (q (w 0xa4618683450c8d 0x324a1a2c05d040d 0xec13d467f8326 0x6a40d3831e84f7) (w 0x1b6e30686b28d17 0x1b7634c84370be9 0x170239ec57b16c1 0x1c94378474b83c2))))) (q (q (q (q (w 0x42c55b46f1878e 0x1e2e0f083de8e4b 0x180432189250d6d 0x1d2e0f0874b0b7e) (w 0x9823eac57b0b39 0x2b43c64261815a 0x221e056894e8f1b 0x1b3246fc0ad1371)) (q (w 0x2b44b946cd815a 0x22fe05688be922b 0x23e2479c0ad11e5 0x2b454848f9815a) (w 0x253e0568a6c924b 0x6a00ac0ad0029 0x2b400f401b815a 0x25560568b8e803f))) (q (q (w 0x2d724b9c0ad17bd 0x2b45ee4995815a 0x274e0568b569373 0x119a51bc0ad17f9) (w 0x2b46514467815a 0x29b60568c369477 0x3572243c0ad090d 0x2b44d44a7d815a)) (q (w 0x2b605681609353 0x1f7a0b0c2d10521 0x69c3ed87ed0e7a 0x2a4633c8af08523) (w 0xc9254dc0150ef9 0xdfc3834ab7822e 0x4c416b8ac4958f 0x5400f8772958b)))) (q (q (q (w 0x122c23f8b9695df 0x7c00d877895e3 0x82c0024b01802a 0xf0469d8414800b) (w 0x12ec25c8afd01ca 0x22e2585c4a1013a 0xf0468e845708ba 0x2c3625084b915fa)) (q (w 0x77c37d824903d5 0x22e42dd83db0da2 0x17a40ef4b138aee 0x2c4c3058249051e) (w 0x12ec0658d3b0eee 0x142508647013a 0x25b440d45e98aee 0x7c00d8a9a8eef))) (q (q (w 0x2c4e2fc859e9537 0x6a40d28cc50fb5 0x7142fc85a09647 0x1f2e1ac87ca9687) (w 0x2d1e205840d0a61 0x2d3600a801f0eb5 0x309a5abcbd11249 0xe5c1304b5d872e)) (q (w 0xb6c47186b8971f 0x3bc4034b998caa 0x204c0728d3a9793 0x4345874bdd8942) (w 0xdfc39283a91312 0x2bd4602870697bf 0x1125efcbdf17fb 0x16440de4c278116))))))) (q (q (q (q (q (q (w 0xeac14483a6985f 0x32844034c3797fa 0x1a641ce88a6987f 0x1342644c479256) (w 0x394432812d0da6 0x1054627c4a1031a 0xb457e85210a4a 0x311a629c4a10972)) (q (w 0x311e25084b9086e 0x314a62bc63f05d1 0x22b425084b90266 0x314e19480888267) (w 0x245264ac81d1a39 0x125c35f8d330c1a 0x2d8c2f38d6e9947 0x132469b8af510fe))) (q (q (w 0x2aa46b745e78942 0x4b41ce831300aa 0x1c2439c45e78bce 0x191c1bf85870b6a) (w 0x16d606587251a4e 0x311c3a4874d17bd 0x102c01681090a62 0x1ce625084b9081a)) (q (w 0x13c46c98d370bcd 0x275408484571a3a 0x2aa6417874981ca 0x2c345efcca3104d) (w 0x64c39383c70afe 0x325422b84c910ca 0x12e4016881d0a3e 0x1e9c09988230942)))) (q (q (q (w 0x2f7a623c8ad01d6 0x207428f857f0bd2 0x2f7e09988230326 0x20940e48663143d) (w 0x364c2f7835917be 0x311c20784f11086 0x38417280eb0f4e 0x128425c83bf115a)) (q (w 0x115c4ea4a1f8112 0x179a623c4a117bf 0x34dc08484c90b6a 0x347427888431b26) (w 0x20740998a1f188e 0x22b425084b9005a 0x20740998aa915ea 0x22b425084b9005a))) (q (q (w 0xc0c32c85a28b6b 0x1fc40e4866306b2 0x10dc39c88250d32 0x4cc00285b50782) (w 0xefc45680e1103a 0x20922dac4a10972 0xba40d685910b42 0xd942f786950c7e)) (q (w 0x12e41df8807187e 0x1d222f3c4a10b6a 0x128425d84b9005a 0x179e40e81330bce) (w 0x179c21b8739187d 0x12e425d881d0266 0x21ea2dac4a10b6a 0x1c9c1e38b0d118a))))) (q (q (q (q (w 0x132407f88651982 0x2bf40998d1d08ae 0x22b425084b9005a 0x179e2da8c5305b2) (w 0xbec0e086bf146d 0x21cc42f869906b2 0x179c1e084371646 0x4cc28f80890d3e)) (q (w 0x128425c88ad01c2 0x179e2da8c5305b2 0xa52393c36b0f45 0x13c096839d0742) (w 0x13243038055009a 0x1c0408387711366 0x17a42c3864703be 0x12e40168af515fa))) (q (q (w 0x34dc34a82e50942 0x1d82027c8ad01ca 0x21cc46281170222 0xc1c04481c7009e) (w 0xd6417f866305f6 0x22b40708c530d2a 0x103c278884305b2 0x203a027c5b50bce)) (q (w 0x7e441d429581de 0x22e407f8813072a 0x347422b845d0992 0x2bf409983c101de) (w 0x1ddc04488ad0972 0x179e2da84a1009e 0x115c26481071705 0x2bf409980e51a3a)))) (q (q (q (w 0x22b425084b9005a 0x1d445a346078bce 0xf4c66c8bdd0e73 0x132443287388e93) (w 0x10dc65088110e92 0x16d409985e70c0e 0x128425c802d15fa 0x179e044804f115a)) (q (w 0x17a424b89731025 0x2bf42da83070a3e 0xa5425087770112 0x210c2f7840f0266) (w 0x179c27880ef0f86 0x348a099c04f115a 0x12841e98cd917ba 0x219469145e99022))) (q (q (w 0x3bc09985e90992 0x2242f3840f081a 0x12e40168afd0b6a 0x13e02788ad0942) (w 0x1644099cc570d29 0x179e37881bc8b6b 0xc022f4c1890efd 0x2d42303c1a9034a)) (q (w 0x64c2b746f18392 0x1d2607788108e73 0x1dca3b8c3971a59 0x1dca3bbc01d0026) (w 0x4e409b82610126 0x1dde3bb815f02b2 0x13a41dc0ed189d 0x27543d348438a0e)))))) (q (q (q (q (q (w 0x2aa60c980b2943f 0x287c4ea851f1046 0x13f42508d1d08ae 0x13c287881d09d6) (w 0x13f428f8aa8943f 0x13c2888a1e961b 0xb1411e4a1f9086 0x2d460e48c66968f)) (q (w 0x115c48b4b838cc6 0x237c44583ad1a3a 0xc7c07f811103e2 0xe5446281170d16) (w 0x13c044850f09d6 0x245a61fc2d918a6 0x3474462845701fe 0xb642758c3f0f52))) (q (q (w 0x13c288850f18a6 0x23e446f88e8987f 0x210c61f48e98726 0x143c68e4a1f943e) (w 0x13c61fc4eb0a0e 0x256a623c9df08ae 0x13ac68e4c4f8326 0x1ae035812c98af)) (q (w 0x203a62bcc57009d 0x14443d28843161a 0x2182421ca1f009e 0x190c65c85b903f2) (w 0x3fc1b282eb0592 0x30fc22b845d0992 0x128414a8c471046 0x1fe441a884305ca)))) (q (q (q (w 0x287e0278507000a 0x2c3615d82c104c1 0x4241e14c3f8472 0x1bac0de407580ea) (w 0x1a4c362859104da 0xbac177863f005e 0x3bc08381031002 0xd9448b81bd800a)) (q (w 0x210c2758d1d08ae 0x13c2878a1f0aae 0x1c72421c8431822 0x98250fc6630392) (w 0x251464ac3910716 0x22e40ec8873064a 0x3fc660887b0b82 0x1fb422b845d0992))) (q (q (w 0x206c6298d1f05b2 0x1440284eb0942 0x14443dd85070a1e 0x328e421882f009e) (w 0x128462b81bd18fd 0x13c2878507109a 0x311c651884306ca 0x157a027c843109a)) (q (w 0x1b9425e484390b2 0x1b96250883b10ca 0x1b942b0845119d1 0x223c26283b1031a) (w 0x114602784a11086 0xfc4235846d0d61 0x210e0e0871c9077 0x311e407869f10bd))))) (q (q (q (q (w 0x315e07f88cd1045 0x249263fc88f0d7e 0xd642a382fb0382 0x21645fe8c37050a) (w 0x14c36880e10112 0x128425c802d098a 0x244c45680c715fa 0x315c63f888f01fe)) (q (w 0x2166027888f08a2 0x19fa57ecc57111d 0x1afc3d3867f8a8e 0x13f428888cd17fb) (w 0x216457e888f01fe 0x24aa42cc451009e 0x1f9c2dd8d250c76 0x204c300802307aa))) (q (q (w 0x7dc0fc86b90efa 0x151c461839503b2 0x2c4262865505c2 0x223c07f81070206) (w 0x2164404880f100e 0x224228804f0942 0x1ec0cd8aee90b3 0x34cc28a86890466)) (q (w 0xefc0c986bf17fa 0x12ec25c80eb1436 0xf4c04486650982 0x23362a384a1098a) (w 0x233427e851117f9 0x204a466cc531046 0x183440886470aee 0x28bc35b8b430ce6)))) (q (q (q (w 0xefc0ef86bf1516 0x12ec25c8af501da 0x128426280530762 0x223c2a381030f86) (w 0x144455487a495fb 0x151c1ca8afd09fa 0x21644668333101e 0x224228804f0cca)) (q (w 0x23ba228c04f033a 0x15546a648598556 0xd940de48cd8a9a 0x11444478c11037b) (w 0x6c5a64451809e 0x2bbe00d8aee95fb 0x33a25a6ca1d0f75 0x1b960c6855f0dca))) (q (q (w 0xf042bb8c050019 0x21cc3168bab094e 0x484076869f1312 0x330443d884d01c2) (w 0x201407f881b05b2 0x28405e400d905e 0x54446f84990106 0x62434f8a1f0f3a)) (q (w 0xa41e2812f10e6 0x12ec21a85031262 0x1eec0c9800d097a 0x40c08387ed143a) (w 0x21ec1ea86e510d2 0x206c62982d91982 0x20bc002880501fe 0x223c25084c5033a))))))))) (q (q (q (q (q (q (q (q (w 0x6f4228804f109a 0x1144426804f111e 0x13e16c8cc0801b 0x54666086591015) (w 0x1de20dec28d03d9 0x219410644519016 0x1b960028074894f 0x8f2498c1f7156d)) (q (w 0xa3c0f64bab961a 0xe0469e83130b6e 0x1bec39783de97fb 0xa3c02a8c3783da) (w 0x132469e83130b6e 0x341c0852d0942 0xa3c61b4c57800a 0x1aac4e884590b6e))) (q (q (w 0x131402980050702 0x2746006888f0942 0x14d646f8c950a69 0x30de16c888b060a) (w 0x31fe08881170ef5 0x128425b83c50269 0x17cc0dd4ca3800a 0x12f42c9859701da)) (q (w 0x218458585771946 0x1bcc61b8c7f009e 0x128450e820d0f5e 0x20d4296852b000a) (w 0x2246238c530fae 0x2ff2585c00d0a4e 0x3b402a86c90dea 0x1b944ef8ab90626)))) (q (q (q (w 0x2c2c41183810212 0x342938005106a 0x39407686d28d93 0x22b465181ee9617) (w 0x13241d8820d0a56 0x3433a892b0942 0x24d457a8ac483df 0x7bc07280ed096e)) (q (w 0xec4106852d0a56 0x19d449584a10992 0xae452b4ac5801a 0x1e2446f80830142) (w 0x4b406c818902b2 0x13f4023804d023e 0x2b1425e84b91616 0xec410680890982))) (q (q (w 0x64c3e384a10992 0x1b240068a1d0f4e 0x191c065871294af 0x24d457a81310b0e) (w 0x1ccc33a802d096e 0x11461de845097fb 0x30da623c80b0f65 0x71c5268c470026)) (q (w 0x3940768d3b08a2 0x12845fe84b90a22 0xf4c1d8852d0a56 0x311e56284bc88a3) (w 0xec4106808908a2 0x19d449584a10992 0x295c08b8111001a 0x1dda52bca5718a6))))) (q (q (q (q (w 0xb1406080a111be 0x6243c480830932 0x13f4023804d025a 0x2b1425e84b91616) (w 0x13241d8820d0112 0x1e9c0c987c70942 0x2b16364800d143a 0x64c0ac8a6b11bd)) (q (w 0x11443d987df026e 0x1444585804707b6 0x12845fe84b909fa 0x1b24296852b0a3e) (w 0xec410686751256 0x224629804f001a 0x295c25084c9188e 0x33544134451958a))) (q (q (w 0x7242d185750af6 0xefc1e288250cc6 0x129c37e8b0b097a 0x3400284a1041a) (w 0x1bf6083881d0986 0x16ca52bc4510112 0x129c3d48c910326 0x3428f8a1d01da)) (q (w 0x23422d9c4510d92 0x237c0ac82fb0272 0x2c8c3d8819314d6 0xebc25383c50d3e) (w 0x22b425e8a1709fa 0x3428f84a10b66 0x314c22880ff0d92 0x315a228c08914ae)))) (q (q (q (w 0x114622885b38212 0x7be25081ef0979 0x2fbc04181f7168d 0x1b261e287b10f26) (w 0xd6434985ef0b41 0x62436481c9143e 0x21946298029025e 0x19d450b81ef0dfa)) (q (w 0x22b421a8415077e 0x12f41d7852d0a56 0x1b9400684a101c2 0x114407084bd075e) (w 0x2ff2044c0890942 0x114633a892b0942 0x140c20a80ed10c9 0x13141d886751256))) (q (q (w 0x223c25084bd0972 0x131456d8459001a 0x224364c00d0942 0x31c25b8b628dcb) (w 0x191c067844e8dfb 0x22b42818d650b62 0x24ac1c184590dfa 0x2cbc33a888d15b6)) (q (w 0x128426280530762 0x1b94227c00d111e 0x22604489d10112 0x180432383411509) (w 0xf4c40585cf0aea 0x1ccc5ee84c903f2 0x19d4495820d094e 0x14ac40388090942)))))) (q (q (q (q (q (w 0x12f407680e50a5a 0x3400287ef0942 0x24436644a78112 0x2d0c1628c950186) (w 0x1e1c04184990806 0x64c408812f0312 0x3fc3d28ca30052 0x7bc50b88ad026a)) (q (w 0x2024250820d08a2 0xefc293880f0f86 0x201c295852d094e 0x22400680050fde) (w 0x13b209ac6c90113 0x113c09a41ef831a 0x16cc4e840898112 0xb7c5d540898112))) (q (q (w 0x7e40a88cc107f6 0x5464418a84826b 0x113e3538d590749 0x224228c4a1181d) (w 0x32544cb8260894f 0x16ce57d83a489db 0xbbc2c8826d0be9 0x22425b83650d26)) (q (w 0x19d449587330ed2 0xebc006852b0a5a 0xbc61744a7894e 0xd9434982ef04da) (w 0x224253896c8d93 0x262431644a78942 0x12f425c80e701ea 0x18b437686c88dcb)))) (q (q (q (w 0x11643728675096e 0x3044262805315b6 0x3d46a246c98942 0x12ec66f845f01ce) (w 0x14c14986c9123a 0x304444784c515b6 0x142508675111a 0x362538089001a)) (q (w 0x342f085e518d5 0x44402788748113 0x8c0f587590b76 0x93465981df0df2) (w 0x21042f185e10496 0x39e41488150ffe 0x4a40c08c370f69 0x31408180e50eb2))) (q (q (w 0x336443a40c58fc6 0x2c1c1e983db10da 0x408381bb0992 0x91465980e70dde) (w 0x24c406288290ffe 0x128432386a706f2 0x1ffc2f185e10bca 0x2244148c53000a)) (q (w 0x21d2044c00d102a 0x17840ec81f90b76 0x1ffc65f80c58bc6 0xb640448881000a) (w 0x3440a882918a6 0x21b43318c2a8113 0x39e07084b70866 0x4ac43f80290f89))))) (q (q (q (q (w 0xd6428380e7097a 0x104c2ef86930d22 0x20544ef81091082 0xb4c16480050ffe) (w 0x178c25085e50c8e 0x2240ce8089001a 0x342ef85e5134e 0x3607f8cb8800b)) (q (w 0x6943e189390fd1 0xbfc4e185348113 0x212a073c2d90cc2 0x22220f5c1170222) (w 0x237c17d81c1192a 0x30dc07381eb14d6 0x104e54a8818848b 0x9142094433800a))) (q (q (w 0x384044851f0326 0x3ac3dc44a7800a 0x129c4ad8cf70a6b 0x3ac3d744a7800a) (w 0x219c40780e70d93 0x140708089094e 0x3641ab44a78a4e 0x19240e0884b04c2)) (q (w 0x237c34e82fb1116 0x21bc18f81f103ee 0x1a7616c888511d2 0x2a1a372c00519ee) (w 0x39c34e46ef8d7a 0x192435d86b48df3 0x2fac37ec0051032 0x1440c881b072a)))) (q (q (q (w 0x147c00280890df2 0x1da607587ba8df3 0x270c3b486bb146d 0x1416c85350cc2) (w 0x1be44ad851f01c2 0x140708089094e 0x9160c98244894f 0x299444488df02d9)) (q (w 0x151429d87cf0a2e 0x64c61b824503d6 0x2594433416d8112 0x1425380e102da) (w 0x39a122c0050a6a 0x82073c0050112 0xe4418f47938222 0x22b607f888e9083))) (q (q (w 0x2241228661110e 0x916253800501c2 0x203a209c0050826 0x129c20988d192ca) (w 0x25944344245848a 0x7c418f83930dca 0x1a7433082ff11be 0xeea209c2d9000a)) (q (w 0x129e2be865d01b6 0x219a372c5071331 0x140b688e999e6 0x325446f884282db) (w 0x7ac19148438722 0x3dc07c884b03ee 0x1416c816d1263 0x1450b87b882db))))))) (q (q (q (q (q (q (w 0x265e60e87b892db 0x5b6122816d12d9 0x1fa416c89310d39 0x9144b6800502da) (w 0x7c4421831e82db 0x1a7633082d911be 0x646798a250ef5 0x3e407b86610d3a)) (q (w 0x11dc2938d2e9263 0x894512840318fe 0x32545a083b9063e 0x70433082d9022e) (w 0x3e449889c91742 0x5b433080e701ee 0xc8c0d3884281cf 0x198416c80e7139a))) (q (q (w 0x1be420940e782da 0x25da209c0050112 0xeec18f865d03e2 0x45c64a8767077a) (w 0xb6434e89c90382 0x1a7607c80f70cc2 0x1a743f683950d15 0x27240e0894e8d3b)) (q (w 0x69c0fb88df0ece 0x3e434e8a650646 0xb64073841301ee 0x270c64a40e782da) (w 0x104e0b6866105b2 0x7c40fc88d9094d 0x71c20987dd063e 0xb6434f893905fe)))) (q (q (q (w 0x3252209c16d0cc2 0x8fa11ac31d046a 0x10841c683f11b0e 0x13042be865d115e) (w 0x1684315892e894f 0xd3448683768afb 0x198416c857d094e 0x10411a831f03f2)) (q (w 0x3c3d581c70066 0xb6420980d501f6 0x181a11ac0e702da 0x8d400e801301f6) (w 0x3ee073816d0cc2 0x1eba11ac6c10719 0x198460e8cf3144a 0x1eea1bbc0e702da))) (q (q (w 0x27341ca84a11446 0x5b4073837701f6 0x9cc11b40e7848a 0xc741a5837504f2) (w 0x5b6676880e81f7 0x1be44474375952a 0x39c219816c86ef 0x3fc1bb841381fe)) (q (w 0x20ec313840286ef 0x206c11f86bb0d66 0xcc020803f06ea 0xc7c0fb81f90efa) (w 0x1304324864f01f6 0x35407f80051032 0xdd635d838c81f7 0x3ec20984a79036))))) (q (q (q (q (w 0x39c002881906ee 0x3f401f871081f7 0x3f6073837701aa 0x1f0c32489cb1619) (w 0x104c512816c8827 0x1bf20b6c0051032 0x104e07f888f0a3e 0x104c55581a3101d)) (q (w 0xfc11f816d1036 0xc7418d877d0066 0xddc06a80fd03ee 0x91425080ff01f6) (w 0xfe00280e71032 0x203a07dc1350cdd 0x1440c8a9519e6 0x193c05840fd81ce))) (q (q (w 0xfc07e881b06ea 0xfe00280e71032 0x203c3a0851f1a25 0x192435d86ef0302) (w 0x20643d28c1d1036 0x307425340b1800a 0x2c400288190f4a 0x206201fc0e7007e)) (q (w 0x1401f832d0652 0x35402b811e807f 0x8da058c2fb0476 0x1fa417b88df0576) (w 0x2c34664823c81cf 0x82c09c80d901fb 0x20c5a341358fd2 0x564224809902db)))) (q (q (q (w 0xbe404cc13502aa 0x39c44580b10382 0xa740bb40e78326 0x25fc0734245853e) (w 0x20b41c080ff0982 0x39e0028997000a 0x302c17bc1890259 0x237c15d823d00d2)) (q (w 0xf4218dc7e90416 0x18c201831d999e 0x26406a811f1992 0x222c05881350382) (w 0x3fc10584970636 0x142bf84c10326 0xbfc12288de8163 0x47c16e80d501b2))) (q (q (w 0x282428f80b100c2 0x130407387e90326 0x144cb8005105a 0xfc07f8ced10ce) (w 0x18442e540b1800a 0x39e28a87ce81b3 0xc6c14f829d02f1 0x3f208fc7e911be)) (q (w 0x1fa41058139026e 0x8ec07b8cc881fb 0x4d6445820b05f6 0x112428a80a70f9d) (w 0x37c0aa81591096 0x37e0c9864d05f2 0x212c02f831d0d11 0x37c17f80f71992)))))) (q (q (q (q (q (w 0x5d4151839905b6 0x64c10580fd02e6 0x15fc26081351116 0x282428f811f0d36) (w 0x1441681930212 0x20b41c0810912fe 0x282c433405f800a 0x1401f882d00be)) (q (w 0x17e00289970162 0x39a058cbdf1a39 0x1afc0598d331612 0x9844bb8aa681bf) (w 0x1dc430d8b8681fb 0x91622b8530823f 0x37a08fc1f5023d 0x15fc17cc1930a8e))) (q (q (w 0xc6e002805f110a 0x332403283bf0d11 0x38407b820911fa 0x82c26082fb026a) (w 0x257c66941359116 0x2f141e989d4863b 0xc740e3895f06eb 0x1fa446f857f0942)) (q (w 0x33221bbc18d000a 0xb0417d823f01aa 0x262209c20b0382 0x89406a82a902c6) (w 0xaec18e83751992 0x104c07e83970c2a 0x143f4820b0942 0xddc44580ff0afe)))) (q (q (q (w 0x219c26084e7031a 0x1441680ff000a 0x4d44838ac88133 0x3f40e082c105f6) (w 0xbfa09ac88b0fd2 0xb7407b813719f2 0xaec0f9823c82c7 0x58c4258cc9026a)) (q (w 0x139c08483771116 0x219c260882d0416 0xfc18d8099000a 0x17e002805f110a) (w 0x1ee425085351445 0x17e02f80050133 0x1f3a09ac1810f71 0x14d425d42258a8a))) (q (q (w 0xc6e2a687ce8553 0xe04442854719c5 0x764150829d0626 0x1fa446f82bb046e) (w 0x8dc02c884a863b 0x222c58680f7047e 0x1fa418e8b3705f6 0x21c441680990392)) (q (w 0x20b4084800510ce 0xe5c5cc431d800a 0xbec18088df06e6 0x12ec2af80e10a3e) (w 0x33b44428099031a 0x72433187e90942 0x20b418e81090a0e 0x1402f8871007e))))) (q (q (q (q (w 0xc7603b8ade80bf 0xaa21bac2c905f9 0x3f2154c7b90a12 0x18042e5437791be) (w 0xde451744138d4e 0x15f602a8d6e894f 0x4a409580d313a9 0xf042cb40d38212)) (q (w 0x189e58584150b2f 0x17a315c0eb11f9 0xe0c4464689952a 0x1bbe67988228d3b) (w 0x1be666583fb010d 0xbec16d81c104c1 0x19ba37ec8df05fe 0x2c2c10647118df2))) (q (q (w 0x42444784a119e2 0x8343888860841b 0x198407086c90dfa 0x18942e7420d8fae) (w 0x1f760fd890707d6 0x210e06983c50979 0x12ec250862d0dae 0x1284447852d0416)) (q (w 0x33b442f820d0212 0xfc40e86ef0212 0xc72106c68900be 0x2fac434431d857e) (w 0x27bc33646ef8cc2 0xfc02f820d0cc2 0x19845f5887a915f 0x355c678898891b3)))) (q (q (q (w 0x141c34c45f18be2 0x23840d68596920f 0xd641af836905f6 0x149460185f1120e) (w 0x15dc25085070abe 0x1b4421386268b2f 0x15dc2cb824119e2 0x300c07680e501c2)) (q (w 0x1284283855f0a4a 0x1c42120c109031a 0x2fac3dd45978cc2 0x90446c85970dfa) (w 0x181c075881d0416 0x1bbc457866101c2 0xfc02f8689041a 0x9045f588728483))) (q (q (w 0x228c02f8661041a 0x1a2410686ef031a 0x252a106c8af00be 0x7243788a4d07fe) (w 0x90647d86610cde 0x7cc18888df06e9 0x1dec03d823b03b2 0x288c3d780f701f2)) (q (w 0x128441187d70212 0x198425081a301c2 0x9040708a950392 0x17e106805f007e) (w 0x8363b980f70f4d 0x90628a8517003d 0x203a1bac05f0865 0x17c2508375195e)))))))) (q (q (q (q (w 0x34ec26788128867 0x3b421983c1082a 0x157c0d1852501ca 0x2074250818d1806) (w 0x206c28380051032 0x4241ba880f19da 0x10ce02f803f100e 0x206c2198c631021)) (q (w 0x4241ba880f19da 0x17c40380051032 0x2c2c421405f807e 0x143c31684150dae) (w 0xdd6250810919e2 0x105436c8b0b01a5 0xdd425c83c1078a 0x33c4447852b0a5a))) (q (q (w 0x82c40e84a10212 0xcbc002803f105a 0x1a3c1a1437580be 0xe04227434386d2) (w 0x223c29680ed0686 0x128425e86750212 0xf1425b80d28687 0x1b5c37687750686)) (q (w 0x1284287862d0e66 0x424447852b0a5a 0x14197882d06ea 0xfc40e805f0416) (w 0x18240f2831281a7 0x19d41c081090d4e 0x10543998b0b0eea 0x128425c84bb0782)))) (q (q (q (w 0x223c295852d103a 0x1401f882d0212 0xdd4069805f065e 0x1402f832f10e2) (w 0x219c17c809881a7 0x34c002832f110a 0x26144b940d380be 0x6ec54b87e90bde)) (q (w 0x47c46f80fd04c6 0x10543768d3b10f2 0xaa43f4881d1aae 0x300c676888510e2) (w 0x147c0d180ed01ca 0x1284283855f0a4a 0x140c6882d0212 0xfc02f832f0416))) (q (q (w 0x144388b1901a6 0x2212069c05f065e 0xdc418140fd9552 0x17e442589a905ba) (w 0x167c1e683f50c3e 0x33c443c857b16a2 0x2624649856b008e 0x1284296862d0326)) (q (w 0x2640e486630212 0x394070851f09fa 0x3f424b800501da 0xcbc28f84fd0132) (w 0x141978867000a 0x23f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8121024599),(3,2576128490155799620174094440783916),(4,14563614787),(6,1148518522240155671),(8,1040455223477985427),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,7674638256168252850309),(28,8117414157133615939717),(31,824251647521382452),(39,8523224525002711048342),(47,6789162985743236915252),(53,17593662578695),(58,3911101593081581207572),(67,127006881996969),(68,824248351939559476),(76,136349911810135),(78,6778748933),(85,8188108845),(86,1040433780048076967),(88,20937491106743614927114551351960944695),(89,1148541614937571488),(90,8523710524),(91,262470492037476332793393266734),(98,824251651749404776),(100,10404378033821774479387),(102,1270064574820999191),(104,6174203923),(105,68915450200555163937857588),(108,127008761045158),(111,631424381849088776791628423288),(113,1823994134915096582),(115,74961702846348959168045176),(116,824256599484260375),(125,616567892562340394281326624918),(126,74961702850860252222439544),(135,1026920227353051177),(143,20919805249621927841794173650463724440304637894677),(147,490943490231140372),(152,8523710556),(153,50581561843748),(154,136349911810081),(158,9224371956933029240979),(160,436899746557763616),(161,981889732597473426),(162,9187550532427432124542),(168,1819524075828887596),(174,8228238752157111845004),(176,441397847418920998),(177,6936804533562567213203),(182,101166412513425),(191,53332488634445),(194,32988570296337),(205,140754602811568),(206,6308945975),(207,140204444541154),(208,1121530462130856105),(209,6510231572),(219,468429893160738821),(220,140202833838237),(222,10847144917140509089798),(223,10773348927599370608644),(234,810742502202318980),(235,1026915284316102788),(238,722988418703555085364703068164),(239,163425616602537183589726994436),(245,1116993323036344440),(246,10847144907794660253702),(247,53332622827591),(257,819750800968704134),(258,454896551270432809),(259,1035923583082487942),(260,1035927981531652230),(262,55012803184930330922893340),(263,123709555261636),(269,5922721126019523290836145675747332),(274,9150598493086273863800),(275,6174728260),(276,262463237744594295481530769412),(278,884827),(282,1121530462734835881),(288,1013431426018943123),(289,884795),(290,12913288357932669026375),(291,1013428127618597000),(295,38085074311363111413989420),(299,752167665607172197),(301,103915594285212),(302,34088820334630),(303,1103486374659940518),(304,102266259734690),(315,140753461969069),(317,98967322140813),(328,89618654216292),(330,123157382692885),(339,936857587298738309),(345,2150158271677774314969489413120046),(362,1040455772025577607),(363,15089697890763104739346),(374,75866884406893704238850142),(379,1476534280),(381,846777897163456660),(386,828761848849604741),(388,1153061709118447799),(389,140204444647640),(397,9408956492908831801464),(398,6383334645811997974663),(416,14905252968024146075666),(418,1035923583082487951),(419,468396903785209861),(425,1099002567986733211),(426,12950091770787864870978),(433,7181320242),(443,9408654724793481052317),(451,252559716987521837668862312452),(454,1153058410180567209),(463,7305658333200229924999),(465,3689691126247949647876),(470,80273342496835),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(481,3911160151422347165716),(483,1459221259950268420),(488,125358017388676),(492,572024229798330447),(494,1468220762757849094),(495,1468229558850871302),(504,1035945575865442438),(508,1121527164602957921),(520,15905554492),(521,8523413666837587509310),(522,15053020595190753755202),(524,923326993851793540),(526,572024229798355023),(527,932334193106534532),(529,6510116917),(530,986377388634980484),(531,14905203422929881440260),(532,119860593524899),(535,3837377684226439749664),(551,110621398517228526578942012),(552,5839028277),(557,55531511889997),(559,69825297096763),(560,38387453479846891496267846),(561,136905573982392),(562,9445804942310728138925),(563,9187519004480523124904),(579,1013429776952729733),(595,1153061709118447679),(600,119861130453138),(601,549493036850651186),(615,140204444541112),(616,569517405619501529370367164550),(630,549700692219197857197966205078),(631,6376087572),(652,15034196124),(654,6510329885),(666,136349911810069),(685,140203236565190),(700,876597),(702,30830486412040402689474564),(708,262474119626695511910847709250),(717,262474118076930293647676858374),(720,129757741613220),(723,130857387319462),(729,572024227046588463),(730,4021845122213212553269),(734,981902380337037398),(738,83017289097254),(750,745540),(755,30225949706237499448532996),(756,85771570913308),(757,1643872141999194156),(758,22541464928263),(762,1639370194458083372),(767,130307430383788),(771,1098979476296196244),(773,1648386740299874350),(782,1144045712428351662),(789,5839028253),(790,1783483732796751938),(798,2150170653798360943369593620054020),(831,1153061707440685213),(835,139654822838458),(837,104465954168995),(838,15089616805076205092868),(843,1148544913002389673),(846,8523595823),(847,1031424932129874068),(848,30225949706249592599814150),(854,53332488609824),(866,1751936540138848260),(867,6509740040),(868,123155772080149),(869,6174761028),(870,8301953676907440742550),(871,1751958533056086060),(872,1823994134176776196),(873,1842008532686258180),(874,7748447747163028619411),(877,1153061709118496958),(878,13429680096205456506924),(879,69826370846779),(880,663629),(881,25994340335139282386731012),(882,69825498636320),(883,3318043),(884,3350811),(886,3252517),(889,3350821),(891,262460819745340580137078677510),(892,1040450823283663017),(894,604170356437472921030434726036),(895,1769972931565568044),(896,14646976032994075500562),(897,1013430876867526816),(898,14757656497436332810258),(899,1819512527466643500),(900,1842030525603495980),(903,3221594144),(905,14905230450026009223186),(906,14352044320389790793794),(907,14499618272979467206722),(908,14794766178158820032578),(910,9002857885317668872356),(911,794704),(913,3252549),(914,47832917008403),(915,92369446215720),(916,1035953266741813289),(918,3252551),(919,3318087),(920,1144006671577350184),(921,14942340130748496445506),(922,218259904036963),(923,14610298737421724516418),(924,9445746397716005126301),(925,216060880781411),(926,140203236565158),(927,139654822838463),(928,6510329888),(929,3318097),(930,3837386693622704234528),(932,125356405981205),(933,633902377325937933076073472041),(934,3318111),(935,136351858475049),(937,269902968788186869195566759980),(938,4095641094161963606038),(939,3252585),(940,80273342496875),(941,756685010740740136),(944,1026900988382969956),(947,1143994578694602878),(948,139648446742549),(950,963850593599782998),(952,1148555359436914863),(953,819735405523927094),(955,4462595633270683776317297701994550),(956,1035908187637710950),(957,1008886589873487968),(958,810728206269186100),(960,1040449722765156487),(961,657604719426961424),(965,98530332310453589293457414),(966,8523251547150365327510),(969,6752210975541687255068),(972,14315123802946817974316),(975,130857387729111),(981,1121499673590669445),(987,1148548762702717136),(990,7674633757517434462344),(992,69825498677335),(994,15952663001182005323420496666931806212),(996,1067478470509592774),(997,73752924623199419241889884),(999,1117012568181407864),(1000,6510051376),(1002,1099008066954502340),(1004,1013406683718885509),(1006,1157552110176641159),(1008,544992186539229222),(1010,1153061708313141311),(1011,544996034964398118),(1013,544992186538844167),(1018,1031448024222597253),(1024,4563894325),(1029,1040455772025577641),(1035,8523726907),(1038,1491011),(1039,1153052361860325581),(1045,17613609726801645310645872814238875652),(1049,569517103277352646072343863432),(1051,12080873533),(1053,77380661420840224095264902),(1055,1071983720276615337),(1056,828762948696924326),(1058,1148544913740587177),(1059,1148544913941913769),(1061,1116972980930379896),(1063,4361173682034490242070852326752391),(1068,12819243040),(1074,1842020080779714564),(1079,855784546662424726),(1083,13221158932),(1087,47832446869511),(1089,1819524075560099884),(1091,73751264222569753256050836),(1092,855785096552554646),(1093,6936804533563372576901),(1094,8523595838),(1095,6308945942),(1096,6383316631413488566420),(1097,827469),(1098,1148555359906357345),(1099,1103494072113733764),(1100,4026982453),(1101,9408812373322977894598),(1102,3837386676579804168214),(1103,53332622811168),(1104,105007051751446),(1105,47832447057940),(1106,1153061708313116883),(1107,67624126308374),(1108,393245),(1109,51682885484599),(1110,10134208599),(1112,6936791011218812985484),(1113,123709488226454),(1114,1035932930072174726),(1115,1121530462130839721),(1116,495453140528439366),(1117,9408695258289840373902),(1118,311992929939422362203222278210),(1119,9445881510652762488994),(1120,92369446477864),(1121,1148519072331514006),(1122,1148519072331612310),(1123,127008761372838),(1124,1040450275608510614),(1125,968383332164452484),(1126,1148541065248735328),(1127,122060287959175),(1128,123157382676532),(1129,69827176415287),(1130,77077802650529023699435670),(1131,8412724170455587283040),(1133,1153045214430691488),(1134,30240126828564),(1135,851279847053607069),(1136,262470492037476332793191841836),(1137,1148549309102653602),(1138,314468810091802611547632033836),(1139,9002857885867424587923),(1140,1117015861414002775),(1141,828762948696719423),(1142,67102983902946036691419280),(1143,12818186272),(1144,118761014739080),(1145,105015844151461),(1146,118761685926023),(1147,1071983718196240553),(1148,1148522920622260386),(1149,140754199945385),(1150,5839028244),(1151,1013428677844189334),(1152,69825498669118),(1153,4026900497),(1154,37387422310420),(1156,1144045712428294318),(1157,1153052360450875589),(1159,3557064724),(1160,1153045214162182304),(1161,101166009729078),(1162,1153052361793077452),(1163,5839044630),(1164,32989040254996),(1165,454896551270359060),(1166,8523579452),(1167,69822679760934),(1168,9003029041896664555698),(1169,6174507059),(1170,9445881505701738938530),(1171,13540387581146570522690),(1172,274854729019115366590001463342),(1173,8187994189),(1174,69825297047590),(1175,140754199961781),(1177,17614360195764021198591594200123359236),(1178,262473514794756239832709087236),(1179,57181383041069),(1180,1121496924677243028),(1181,572010484829143110),(1182,53332488618001),(1183,69822679744544),(1184,4058752127206357917734),(1185,34088551882790),(1186,8449437548707872874653),(1187,3837386693623106936873),(1188,4685941425713019543593),(1190,314470321470415540720478142508),(1191,77075810226509984157679766),(1192,30240126844950),(1193,9224471039422762541239),(1194,77380661294716892325626013),(1195,3837377660034230853670),(1196,69825297080375),(1197,12080873493),(1198,6644334612),(1199,9194176534),(1200,9003029041897000100018),(1201,6510329948),(1202,794718),(1203,1826913),(1204,450613),(1205,3557179412),(1207,130855843790957),(1208,4026966052),(1209,77077728904088974469177506),(1210,1837529677708247086),(1211,1148555905367113890),(1212,25994783133581884581265412),(1213,51682885550135),(1214,120411020517526),(1215,91813382119446),(1216,10133700616),(1217,15905800284),(1219,9003042556540749824092),(1220,1787965337157812228),(1221,753717),(1222,391851654179504150),(1223,1121526064957112516),(1224,50581091942420),(1225,8523620405),(1226,9445881514500113580177),(1227,136349911867512),(1228,572010485164728352),(1229,10133700628),(1230,8187953229),(1231,486439340982190102),(1232,22542136033297),(1233,9999974468),(1234,9002857885867559002276),(1235,8188166197),(1237,3691421732),(1238,8301958157414907936913),(1239,98967321542696),(1240,794677),(1241,1783483730447679532),(1242,7248510996),(1243,7248511027),(1244,77077802713583267444236450),(1245,6174695484),(1246,6174572604),(1247,6510116893),(1248,9002857885867424759941),(1249,9002839869819446468756),(1250,3557179428),(1251,71333560125763489279221905),(1252,1121499673590669476),(1253,9224227824150620029085),(1254,1121500773102297238),(1255,69825297104947),(1257,8043748802220791185540),(1258,47834259308599),(1259,53331817111572),(1260,53332622442525),(1261,1148555359906676919),(1262,2287666511357753499685),(1263,5839044663),(1264,1148555359906652350),(1265,140203706245310),(1266,8188076061),(1267,122602056810528),(1268,30239321489415),(1269,62870636653085369849487502),(1270,50581561843732),(1272,130855843242033),(1273,468430992672546863),(1274,7674624745369370738828),(1275,68914527372429977790414868),(1276,9371909852130196578344),(1277,7748456756011550802067),(1278,140203706269883),(1279,9999974482),(1280,8188076092),(1281,32988100558865),(1282,73751522481490385890934932),(1283,53330475032593),(1284,8523595831),(1285,69825498636343),(1286,9445746397715198877729),(1287,6778429481),(1288,1144039658133823529),(1289,8187772957),(1290,140754200461537),(1292,140753461944496),(1293,100066027552789),(1294,712733),(1295,1031427681043259561),(1296,7674638264415596716168),(1297,5503164436),(1299,127008962560166),(1300,1040455223679320279),(1301,972895730301067411),(1302,1035950524204638342),(1303,1153061709118447806),(1304,8523317277),(1305,896317493198864519),(1306,32039596730626465721270276),(1308,1071983720276615343),(1309,9187519006129790566568),(1310,77379554463061318959366301),(1311,136904567357624),(1312,1040432681274720431),(1313,846777897163235461),(1314,127008760520775),(1315,1148544913472413864),(1316,127008760733831),(1317,1022420481855627428),(1318,1022418282630906004),(1319,140753462108336),(1320,9408852906269715513494),(1321,6789226075723526119559),(1322,8523224525002509566087),(1324,8191210148874247389329),(1325,936845490254913671),(1326,140753327890608),(1327,7248248861),(1328,8449437547608159715461),(1329,1076461478293684399),(1330,828762948898250902),(1331,495453140528439334),(1332,9408852906269715611798),(1334,9408654726442077364369),(1335,8301827554674377588872),(1336,66497856797758229383905413),(1337,468430992873930790),(1338,1071978770998018193),(1339,123709555261576),(1340,6494006103054195196039),(1341,10470203527),(1342,77078245444448234050519202),(1343,134155788370125),(1344,5503361053),(1345,130857387729094),(1346,8523726910),(1347,140754200305848),(1348,100066027610166),(1349,9445881505702812680354),(1350,126454307012669),(1351,9261364533069014925476),(1352,53881573171255),(1353,125355601207437),(1354,16711950520),(1356,32040260876464610472935428),(1357,981897982156111924),(1358,752158315597078564),(1359,1787965339640979460),(1360,4058752127208773836841),(1361,17594132267013),(1362,495452590638030889),(1365,1148554810553540792),(1366,118209647976595),(1367,855784546460942375),(1368,999917878961954951),(1369,279253416822448149),(1370,999917878961037335),(1371,855785096552431751),(1372,4161200147),(1373,9999892548),(1374,6510305348),(1375,69825498669088),(1376,4501460462632102674469),(1377,391851654649405462),(1379,14905446627756328017964),(1381,65289927304980064185040958),(1382,3837386691973973729321),(1383,69823657410009289765077124),(1384,1148536666665402575),(1385,1117015317564457080),(1386,62870636594536924620849285),(1387,69822679752751),(1388,999917878962176023),(1389,8523726942),(1390,7674638256169058181253),(1392,69826371133527),(1393,125907840303268),(1394,968383331761438748),(1395,6510215200),(1396,876604),(1397,876636),(1398,1153047412648550576),(1399,981897982156128310),(1400,1144038015041675390),(1401,972895730905170070),(1402,753723),(1403,74961075454361527884324984),(1404,1117010915222388856),(1405,69827176046639),(1406,981897982156013608),(1407,140204444418232),(1408,1035947774888738918),(1409,1148555359436914878),(1410,32039854998555396720312336),(1412,140203035205839),(1413,224854557237254),(1414,102266461036706),(1415,30239858483222),(1416,77379960255384546129690686),(1417,1099004218327802020),(1418,6174416941),(1419,468430992672219143),(1420,6980149325),(1421,468430992873758767),(1422,2751725573),(1423,486445941273698340),(1424,1819512527466668073),(1426,3837386691975785865248),(1427,1153061707843240112),(1428,486445941273698372),(1429,1040450275608494216),(1430,8523702366),(1431,8523595835),(1432,53803323994527483543601180),(1433,130857387704535),(1434,140203236540631),(1436,108864805675144),(1437,572024229395554336),(1438,999917328870326407),(1439,8523309088),(1440,108312969494662),(1441,125907236135081),(1442,3959873568),(1444,468429889805295621),(1445,140203236311206),(1446,139648446742615),(1447,968378385771675814),(1449,140753462198417),(1450,572024229395554366),(1451,9445881521098122952866),(1452,564563529583912254038936363153),(1453,932341890627543180),(1454,140754602934447),(1455,51682885427238),(1456,140203236540582),(1458,17614360195764928077450771906454241284),(1459,468430992873914404),(1460,69822209974304),(1461,127008761110703),(1462,1148548762098712766),(1463,140203236450472),(1464,6174761020),(1465,463926292258414633),(1466,55531511849020),(1467,490950090522591323),(1468,1148544913472413846),(1469,468400752277372945),(1470,136354073288824),(1471,8486529194685113376822),(1472,549496885678407762),(1473,1040457421158785193),(1474,544994935452770340),(1476,1148554809681100897),(1477,9445881514501657575622),(1478,9445881505701806047394),(1479,1148522920823586978),(1480,122408425186410819356295234),(1481,119688342092277903713206338),(1482,15503843494),(1483,1144034165945630846),(1484,77077212210584783945040034),(1485,1148536114828992690),(1486,1148536114828992693),(1487,53331481591825),(1488,1098981675520925859),(1489,9261364504478491115668),(1490,4161085457),(1491,999917328869679127),(1492,8523395679381877997718),(1494,8523620381),(1495,7674633752568625479820),(1496,4161011741),(1497,972891882479747205),(1498,118761014304901),(1499,7248511067),(1500,1040453574210543639),(1501,936844940499099788),(1502,118761685926095),(1503,118761216065669),(1504,972891882010058887),(1505,972895730971844743),(1506,1026939475584942212),(1507,1026939476256587974),(1508,100067638165525),(1509,1652879341253935148),(1510,8523413684433464918150),(1511,14966071328),(1512,140754603163823),(1513,490950090522591314),(1514,65289927304980062171529248),(1515,1148554809680076892),(1516,1468220762757849127),(1517,1148541614802862225),(1520,62870636653085369849487496),(1521,4021840609817492029444),(1522,32946918347689637716729917),(1523,1099004218327867565),(1524,1099008066954502308),(1525,140204444647608),(1526,1121526065091354820),(1528,6457112614906776092808),(1529,824251100920053800),(1530,6678478045741919027240),(1531,69520245219352135872135336),(1532,855785096552300583),(1533,1121527164602982497),(1535,1035925232349929606),(1536,8449437547608159789189),(1537,53332421566496),(1538,6174384160),(1539,1153045214564909216),(1540,1153045214564901024),(1541,1116968032187777040),(1542,5839020087),(1545,9224493560170953719986),(1546,1946337300),(1547,140203236565207),(1548,463901001544704022),(1549,6509797398),(1550,1040413),(1551,794691),(1552,6509740052),(1553,9187491980684071469264),(1554,77380661308244735987212496),(1555,59243416400319521383055493),(1556,1153045214564942039),(1558,9445746397716004733073),(1560,130857387704527),(1561,140203236540623),(1562,1153061709118496990),(1564,8449437547608025669798),(1565,441397847553171511),(1566,549493036112338997),(1567,6862949995027451101320),(1568,1153061707440578750),(1569,1153061708313141438),(1570,140754602811582),(1572,1013431976714764445),(1573,1013430876934693021),(1574,9445804952206936891567),(1575,123707139039253),(1576,1148541614467727510),(1578,972895731106570390),(1580,123153825849411),(1581,69823015346208),(1582,4161183776),(1583,6510313552),(1584,34087612186641),(1585,140204444524728),(1586,136904298922168),(1587,1099005318040944804),(1588,140754200338648),(1589,69827176546359),(1590,140204444647649),(1591,9445881507353825247377),(1592,999917878962176135),(1593,761199607497760904),(1594,136905574064344),(1595,136905574064343),(1596,9445746397716005191837),(1597,69822679760918),(1598,69824827285557),(1599,1008906931979452512),(1600,1153052360450580625),(1601,4161241117),(1602,1035953266741813315),(1603,1153061707239252158),(1604,118761685901447),(1605,507933),(1606,15101255815),(1607,8302034753247350726816),(1609,1153045214564941984),(1610,105015642783906),(1611,8302025743848535875744),(1612,8523374642),(1613,130857387614374),(1614,8302034753247350751389),(1615,8302034751047790600349),(1616,7248511029),(1619,7563957791726800871560),(1620,8486529173794392449040),(1621,129757741613093),(1622,53330475188253),(1624,130857387704455),(1626,999919528296767638),(1627,123709555245192),(1628,1148518522240155798),(1629,47834259382294),(1630,57430728687705873198104658),(1631,1148519072331612326),(1632,8523224525002509721750),(1635,8449437548707872800916),(1638,8818579613909079687364),(1640,73753182891143742128226472),(1642,727940178971584252433408524294),(1643,1153058408301519017),(1644,1040457421293019305),(1646,6510116924),(1648,391858251249369095),(1650,6510272532),(1654,69825498636310),(1655,1013431976379170966),(1656,463918595878076423),(1657,8523620439),(1658,999917328870719671),(1661,1564701),(1662,828762948495523990),(1663,6789217063577542893701),(1664,1013431976379072662),(1665,6510067760),(1666,127008962699430),(1667,468430988847120391),(1668,9408852909568585629841),(1669,1153051260938985617),(1670,2990417),(1671,9445746396616224669841),(1672,5839044627),(1674,33539064520742),(1675,3837386668333064380454),(1676,47832446959624),(1677,9371702663459204046949),(1679,76771438557433324471173196),(1680,999919528229519510),(1682,2150183030780791477478642004574212),(1683,47832447107091),(1685,14315123789751604518916),(1688,9408852905719624155286),(1689,9445746397714998100125),(1690,9445881507354093674656),(1691,8188035117),(1692,69826371084375),(1693,123616465476733269268643844),(1694,572017629976780822),(1697,2576128491667288936085707345477676),(1698,262463237744553761983627837444),(1699,76775497444674020832575662),(1700,130855843766437),(1702,1008926177124515936),(1703,262470492037476332790507159556),(1704,14905446626106859135008),(1705,4058752127205888016406),(1706,999917878961954963),(1707,119687567288493311217205314),(1708,1648378493358686257),(1709,4026966045),(1711,47832917008437),(1712,631418941572030871145016434838),(1713,12818587696),(1714,262474119257666047147430658054),(1715,136904567349432),(1716,14905212434527920979986),(1717,3837386668332997222408),(1718,130857387212871),(1719,30830486412040401280090116),(1720,9002826357370357186621),(1722,6308945990),(1723,47833453936695),(1724,4161183792),(1725,140203236532407),(1727,69825297244231),(1728,69824827506767),(1730,4161142801),(1732,14831730756),(1733,6174572597),(1736,855784546662424742),(1737,745532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c3cd8c0b18e5 0x6ec0c488a28377 0x47c18981d90392 0xcbc4168109103a) (w 0xe0407e411f800a 0x20b404c851f023e 0x13f4002832f10ce 0xaac605823881fb)) (q (w 0x82c1d383a50312 0x28240dc8884823f 0x20b404c84fd01fa 0x3f6002832f10ce) (w 0x7641648d71023d 0x7243318313061e 0xcbc08484a113fe 0x145430987ce823f))) (q (q (w 0x1afc0598d330d6e 0x64c44283790a3e 0xe04447800510ce 0x26408480fd023e) (w 0x2ce002832f105a 0x10dc32c8d710d31 0x12e41df89350b46 0x157c07080ed0a4a)) (q (w 0x6342838c030346 0x15fc40e84a10166 0xfc06981c90cc6 0x13f463c405f80be) (w 0x203c27285110f4a 0x1b0428f80051032 0x17c0028819101e 0xfc4038109111e)))) (q (q (q (w 0x1b0460340b380be 0x1440c84e50326 0x17c407895b0a3e 0x17c01f88071156) (w 0x2ce25080b30976 0x1af451786491429 0x2cc1bc83811036 0x1440c803f100e)) (q (w 0x19aa059c05f101e 0x141c05940d38d7a 0x34ec5c4881281fb 0x1440c845b082a) (w 0x149428f8ced1036 0x3b4072855f0a42 0x12840c681090346 0x6e65c68924823f))) (q (q (w 0x1aec25c83bf1686 0x1f0c40e811f1022 0x157c28f8ced1036 0x63408484a101fa) (w 0x17c40380051032 0x131201fc0b3007e 0x39a02fc3d50a5a 0xf242d040b38a2e)) (q (w 0x150c3e740e78bee 0x155418d40fd8a72 0x6ee1c185b2823f 0x173a0f2c3bf1575) (w 0x193c66042a98c02 0xf342d040fb81f6 0xc6e09b884a85f3 0x24121a1cc1d0f4d))))) (q (q (q (q (w 0x115c2be4375805e 0x1284264888f0622 0x15f644c88228867 0x16fa2cbca330771) (w 0x140c47045b38986 0x162c25e45f18a1e 0x17ae2f585f48b17 0x18e2304c391064d)) (q (w 0xcb45434627891a 0x1b5e2728c068d13 0x1f2452e46d98a8e 0x1bc654087a68ddf) (w 0x19b2388c65f0719 0x26c42be466d8cbe 0xfec11e457d86ca 0x353a3e7c1f91016))) (q (q (w 0x1b62421c3db07aa 0xf4c15446d98326 0x226605180c08553 0x982457c37b158d) (w 0xc9c32c82df01b2 0xcb407d48d9992a 0x241e041883281f7 0x33c2079c0f30f75)) (q (w 0x62c4d0410d821a 0x24c60da89aa921b 0x1ef24a5c10912a1 0x139441147bd8106) (w 0x25b654a880e92a3 0x168a4c2c0a504c1 0x17324d0c3cd03a6 0x175c42f49a980c2)))) (q (q (q (w 0x346c43949d18ff2 0x27fe30d85ca93df 0x285e40885d70fdd 0x20524a5c1e11295) (w 0x2b44ff4a25987a 0x1f2431c49ff84c2 0x18343078b96946f 0x29ae1c7826094af)) (q (w 0x13ea510c2bd1441 0x4fe3268649027e 0x2c7a54bc60f1861 0x32545fc4aa78ba6) (w 0x6043d74aa98432 0x1a941be894c9577 0xe3c5c74ac58d52 0x2b2664a8178958f))) (q (q (w 0x1e3256fc1930ae5 0x624097478d992a 0x1b40964b0780e6 0x2c8e0ff8608963f) (w 0xba230dc61b1471 0x13e425842e9835e 0xb7c4a9835701ba 0xd5e26f8a2881bb)) (q (w 0x13a258c5491a41 0x174c4a3404f8652 0x251e0ca8bda89f3 0x1b5a4a9c65f1429) (w 0x198c4d046d78d82 0xece1d98a349343 0x35ba514c5d51ad5 0xec43504a358762)))))) (q (q (q (q (q (w 0x1b6636086d88d43 0x221a37ec6070df9 0x144449148878c0e 0xebe1d78934966f) (w 0x210a49ac3b11ac9 0x79c68b48438762 0xbb632a82ec968f 0x10ca5a8c3b31a49)) (q (w 0xec43e24433981a 0x1a8602686a08f8b 0x356a18ec1910639 0x6a45cc436f86de) (w 0x2e1e28f86d696c7 0xc9a5c6c0ff1829 0x14ec1124b8f8caa 0x236607f88d8844b))) (q (q (w 0x13b664a8a5909d9 0x2966245847f0029 0x5d25ccc19d1059 0xf41e84bab8276) (w 0x257e4af840297b7 0xbda5eec18718b5 0x1a420142f780e6 0x2fbe07587a097bf)) (q (w 0x206a5fcc0eb0f45 0x15451a40f381e6 0x3b408489d50626 0x1ef25fec7250942) (w 0x17443fe47bd8936 0x2182603c7290ff6 0x21ea606c7f90baa 0x325a607c8050baa)))) (q (q (q (w 0x19641904c1188fe 0xf0c2968bfc9857 0x27fa1e1c19d0212 0x21ea5fecb0d08ca) (w 0x204a617c8730ba2 0x2182618c8110ba2 0x16b426248d791ae 0x30f608b8766986f)) (q (w 0x4b4292887f1469 0x6340ce810913aa 0x311e25080e501da 0x311c21685d10745) (w 0x27540968563009a 0x14072818d0212 0x128425d84b9005a 0x314e0c48128988f))) (q (q (w 0x1f7a62bc5d10f61 0x1fb2639c7db0ba2 0x2d860d381ab16c2 0x6c00f80150779) (w 0x196416f89fe98f3 0x325e08181289923 0xe7a651c883074d 0x8041f5811700f2)) (q (w 0x6a40d38322994b 0x32ce1568b68995f 0x2f23c6ccaf0f19 0x59e09d8167090e) (w 0x1514243c0a302f1 0x330e14c82609983 0x33161de83b91015 0x59a664c04d1469))))) (q (q (q (q (w 0x1c1a0b3c08b0326 0x340a665c35d06ce 0xb341754ccf855e 0x18046b68d76859b) (w 0x334e4bf81091a7a 0x337e1c08cdb8212 0x1bd425483630dfd 0x9ac19d81ed070e)) (q (w 0x2464146802710fe 0x23746af83111a32 0x424183881d0596 0x9ae041889883db) (w 0xcee32886730825 0x2c7a1c3c18d074d 0x4f400f4413820e 0x13242928cc8827b))) (q (q (w 0x27c05e4b1f898e 0x10f4234801a9993 0x25d6384897488d3 0x22ea671c5d110d9) (w 0xb2c60c48bb8142 0x2436084890c9833 0x2d72673c5391869 0x12042034ce98aaa)) (q (w 0x33c621483ba99d7 0x29aa67bc27711f1 0x2382535cc4519d2 0x332c6a84ce9851e) (w 0xdfc15683a899f3 0xaf41304cf999f2 0x2e865d087c29a27 0x64456e8a5b0eb5)))) (q (q (q (w 0x2a8e0388aa294b7 0x24d268bcb2d1101 0x131e26284c700a6 0x130e1e984c312bd) (w 0x1bea241c4831131 0x44461e46fb8e5e 0x10fc21e859c9133 0x257e24d8994887f)) (q (w 0x30ac61ec223064d 0x18143534d198cb2 0x38c6654d1b8706 0x332e32189f281c7) (w 0x16e204805b0801 0x5268ec117064d 0x15aa690c481091a 0x80468e4d2382fa))) (q (q (w 0x34a60fc8d909a4b 0x29242d3829b0471 0xb6c1db80ad04c2 0x1b3c3854d2d85ba) (w 0xe043f84d2f856e 0x137c26a4d3b900a 0x141c5754d3f8a7e 0x352e1ac8ae89a83)) (q (w 0x1afc61a86511669 0x356e440853f10ea 0x218a6aec329046d 0x215c6ad8d659a82) (w 0x34e27080d29ab7 0x2e6a6b5c11b14d1 0x137c4148d6b0cb6 0x35ae08d88289737))))))) (q (q (q (q (q (q (w 0x27943da4d6d90ae 0x17943f1894f128a 0x253c2bc8814929f 0x31446145799102) (w 0x177c5c281b50ffe 0xc8a062c5d11052 0x31440a82d904ae 0x17846b6857910da)) (q (w 0x356c5cd88631052 0x2052062c8571102 0x2a5443189b1173a 0x215c41480c510fa) (w 0x7c3ac40c59102 0x205212bc01b002a 0x137c4314579934e 0x1ffc2ea85b8929f))) (q (q (w 0x1784195832910fa 0x29441e985790bc6 0x218c2f285df129e 0x3146a08d6b1052) (w 0x3166ad888110ae 0x22ca4a7c18f1405 0x183c5414b858236 0x350632684d49737)) (q (w 0x7642e183e710e9 0x135c1e9865b064e 0x2a141bc811b09b6 0x31426f85e30bc2) (w 0x215c2a0882910ae 0x76c41540c59aca 0x356e2f789a69057 0x80a533c1e714cd)))) (q (q (q (w 0x35962e585c900ca 0xc9a616c1951859 0xf8426a4d6b80ca 0xeea6b6c53d09be) (w 0x35b45588d55177e 0x14f426f847f07c2 0xedc4e9820e9adb 0x137c00d801f002a)) (q (w 0x35c632b84d49adf 0x35ce08e8115076d 0x35f656d82a90989 0x9609680250251) (w 0x350e1b4835f1a85 0x22ac2928b9f0829 0xda41af82af0e12 0x360e60183a70752))) (q (q (w 0x361e6028af51365 0x363624d82c30185 0x4a409780491531 0x19439e4d8f813a) (w 0xf8c5cd40658ab6 0xba61b682e89737 0x1f0444f85010829 0xe2433a8b3b0a4e)) (q (w 0x63438486ff0e36 0x12401483b28713 0x4a409784bf0976 0x12c02685be8e37) (w 0x2c123f5c7eb025a 0x2bd405b4d91855e 0x2c3c1d44d95937a 0xb440258d44961f))))) (q (q (q (q (w 0xc3c1898025025a 0x1352025cab9161e 0x1af41844d978cb6 0x280e0c48a029b33) (w 0x31926cdc51f15b5 0x356c2d04d9d89c2 0xbbc17581ad0c7e 0x10f46a34d9f86ca)) (q (w 0x43c3fb443d882e 0x69c0d585cc9b43 0x36963e983e71b47 0x369e2a785491535) (w 0x1bfa6d4c5150851 0xf741d9872b02c2 0x2a9c134821882c3 0xb4437f4aa78362))) (q (q (w 0x182c58b876f0622 0x25e20b0c00502c2 0xc4c186804d019e 0x7845a389f31452) (w 0x25e632f830a8c17 0x14ba58bc5171b51 0xe0469e435586aa 0x323e28b8c8e9a7b)) (q (w 0x16a40d280e718e5 0x36ae22b88e09b53 0x5e4237847311a9 0x11ce25284ba88df) (w 0x1b7a6d6c9bb0975 0x2f642dc4daf870a 0x14045db4bd98b76 0x14444dd8a22976f)))) (q (q (q (w 0x304464784289447 0x46c65c4c118326 0x36ce08d89129b63 0x13b26dac4990e05) (w 0xda44574db78236 0x36ee1ac8a1e9b73 0x36f607280ed0da1 0x17226dfc08f02a9)) (q (w 0x1944340868317fa 0x2ff635f8c350c1a 0x1d162bb89f30e89 0x8126e0c0791991) (w 0x1d1447042059246 0x370e44c83229247 0x371608981190ecd 0xeaa4d4c9a91799))) (q (q (w 0x16626e3c26f04d2 0x11f22ccc6930c76 0x37262b1855f08a6 0x32d20c2c36b0309) (w 0x12146114dcb8a6e 0x367c2c788729847 0x1447e83bf05de 0x163e1b280ef110a)) (q (w 0x83a633c65f18cd 0x10e41d14dcd87ce 0x51c25f80d100da 0x3ac0948aa3025e) (w 0x15ec0a28a82828f 0x10e61b58c5a828b 0x158a551c6bf164d 0x1c1a593c5070dc2)))))) (q (q (q (q (q (w 0x189a62dccb31722 0xf8400a46278bf6 0x150440649d393a6 0x37461ca88069b9f) (w 0x201a6e9c2a504c1 0x46c1984dd58702 0x12142488a9a9baf 0x19ac325819e9bb3)) (q (w 0x37765df877c9bb7 0x18e431b827f1ba5 0xb444154dd38696 0x3786271830a9bbf) (w 0x2034250895b0975 0xf4c2e98a729bc7 0x78432f8d411022 0x2b6c52284c494e7))) (q (q (w 0x182e3058160948b 0x1f52576c48d15d9 0x44c3be4de58bee 0x37a630689da9bcf) (w 0x11dc24d893d0f0d 0x24f624b84fd101e 0x11fe23f83571535 0x374244dc8a51135)) (q (w 0x6346c14dd18212 0x91e24b82469b07 0x37ae2a585511535 0x2a6a6f6c18f0751) (w 0x33ae3e189d319d6 0xeba6f7c18d101d 0x12ec2168df1805a 0x37c425d4df38972)))) (q (q (q (w 0x274c26d4df58972 0x37e624c8c6e9bef 0x32026fdc11b1969 0x233c6f34c818936) (w 0x36da6fec51f09b6 0x1f456a4db78322 0x15c449e856c95ab 0x3b41d984b88adb)) (q (w 0xb8408a83228767 0x12842908df4927b 0x379e08c8de69beb 0x135a6ffc191106d) (w 0xb446744e019bce 0x1c542830f0626 0x2da003ca090a46 0x1aa456d829308be))) (q (q (w 0x14f454d40b78cea 0xe041c3445f8a6e 0x380e13383a899d3 0x12a05fc09f017d) (w 0x24dc4914e0584ce 0x23e461e83209247 0x238e4718a7c926f 0x15dc58d87eb1a89)) (q (w 0x17341fb8c669637 0x8c62bd822b0462 0x18dc35886831619 0xd2c1398cc2987b) (w 0xca467f893884e7 0x3702633c1c703f2 0xfac16a4cc3891e 0x198c2bd8be699ff))))) (q (q (q (q (w 0x248625789209b83 0xb6417f83190da9 0x28e415283268dab 0x29fc00f42a583fe) (w 0x15ec2e68a3988da 0xbfa703c4af0cc6 0xc5616c834b062a 0x167c2218a97003d)) (q (w 0x22241788e098b46 0x194c331857b01ba 0x36e25780db095a 0x36c18a8e070b95) (w 0x35e331857b01ae 0x1a142e68a390b95 0x15ec16c80d70cba 0xbd470440db8cc6))) (q (q (w 0x36c36a80d51112 0xd4c1a6868506a2 0xb642bd80d70cba 0x2f9c13040d78cc6) (w 0x74331857b03fe 0xbd458940db81ae 0x354152832304c2 0x35c00e866305b2)) (q (w 0xc0a06dc57b01b6 0x198c0e7859f04fe 0x98408882a481bb 0x7406b80db01ba) (w 0x33fa06bc2d90af6 0x26843bd40db8af6 0x35c2bd8ae119fe 0xda459388e0854b)))) (q (q (q (w 0xe0c34a85230a52 0x2a14283874106fa 0x215c4188851031a 0x1d9a152c675054a) (w 0x15ec1528cff1342 0x26841dc42a581ae 0x172c2e481a70402 0x183418ac0d70af6)) (q (w 0x10467f83b686a3 0x15ec0e780dd0b46 0x37606b866305b2 0x21427e851f1859) (w 0xa9420181310d4a 0x19d42f7861f0c42 0xee41db87670b3a 0x198c2bd80db198a))) (q (q (w 0xd4418a860101ae 0x245a06dc57b1342 0x368c1e98a8501d2 0x36c0d382910fa6) (w 0x16a42bf83150c02 0x198c5f340db85b2 0xa461f782d481d3 0xedc1e7860f0029)) (q (w 0x1dec2838130854b 0x106420f8a571ade 0x168c2ce81d30bde 0x3741308961054a) (w 0x17342e48da303fe 0xa4406b866305b2 0x36c1f3857b01b6 0x36e07c804481af)))))))) (q (q (q (q (q (q (q (w 0x37640c80051019 0x24a20ffc27b0899 0x1a9c145845d09d6 0x10ec57483a50d52) (w 0xd9448e8675134e 0xa9616f88f284f7 0x23820c2c2b50309 0xe9c34c82890862)) (q (w 0xa266028af50756 0x6f61ef86fb0379 0x1a4c227843b124d 0x1a542758675123a) (w 0x2a14446845d0cea 0x194434189fe85ab 0x184c1f0889a862b 0x14fc26f8569162e))) (q (q (w 0x168a1a8c6bf092e 0x31cc331830303ca 0x6940d480050942 0x31cc58d43538356) (w 0x3b418186630fb6 0x114c38d80e101ca 0x141c3a08ae7164e 0xd443eb8d03031a)) (q (w 0x1f0c01083530eda 0xd7c1b2836b06d2 0x4c0d4801d06b2 0x1f8c3e681a50032) (w 0xd4e34d8b610fbe 0x1afc4a3819b162d 0x6243eb80210f06 0xe9c155818d0302)))) (q (q (q (w 0x741bc8353074a 0xc0a1a9c0190026 0x12dc3e186630f96 0x6940d480e101de) (w 0x34220d5c3bf0356 0xa644bb43df832e 0xc4a257caa3186a 0x18860848d770b5e)) (q (w 0x2f2a1d9c3b3097d 0x1a4a342cd5915ae 0x1a961b483a504d2 0x5da36ac1090625) (w 0x151c46646fb8272 0x1f3635d8dda8f97 0x36d23edc1951981 0x137c6e64195832a))) (q (q (w 0x11be2aa846e8fc7 0x11fa466c2731ba5 0x153c44d447f8916 0x6f602a81bc8917) (w 0x13b244dc5e112e9 0x10a46b744ed8322 0x10f6221843c924f 0x2c3a4bac5d3154d)) (q (w 0x92c6c849ff86fe 0x28e60d48d2c8497 0x361a125c24b0565 0x17443f542b395d6) (w 0x2de59680b68fd7 0x2c6a144caeb0511 0x1a8448b4a578ba2 0x128425d84350256))))) (q (q (q (q (w 0x2894414443591fa 0xeba512c5e50bc6 0x10d4447800308ae 0x8440f64aa7922e) (w 0x3bc165831111ba 0x367a0f6c109000a 0x21de077821190ee 0x328409985ef1955)) (q (w 0x23761b283bf096e 0x23f40708d4b0605 0xf5c31684b8961f 0x219440e84a1122e) (w 0x1d5c3b180ed1616 0x16a42bf820b0bb2 0x28e458780d7103a 0x142bd89a101d2))) (q (q (w 0x198c0e48b83077e 0xf5e5c183bf11fa 0x2ff23b1c52d0e2d 0x88439e4a398a72) (w 0x7b441742219546 0x14ac3b141ed9036 0x201c33a819d1256 0x21dc3b1c81d102a)) (q (w 0x1d7c0fc81ed161f 0x16a42bf820b0bb2 0x1424b822107ae 0x18b42968d7c9627) (w 0x3bc4d588291322 0x1d8e250881d0ec6 0x33641e988d9122d 0x17643ab875f0ec6)))) (q (q (q (w 0x16a4002857f0416 0x23662c7881a8ec7 0x7141108b130ec6 0x125c33281a5035a) (w 0x211c46c422187ae 0x147c4bd8aee8ec7 0x2ff46198a3907a6 0x2d843b181ed0ab6)) (q (w 0xf5c2bd85a90cca 0x2c3a0f6c22101ce 0x17643af81ed07ae 0x16a4002857f0416) (w 0xde407f8cbc8443 0x128433a8a85122e 0x20fc1e9860107af 0x7b41108cd903f2))) (q (q (w 0x82c2ec875f0e76 0x7b62d4857f000a 0x24ac2f183b50b11 0x14b469c867507ae) (w 0x16a42bf84a1098a 0x172c3008a2707a6 0x7fc07342218af6 0x2bac6f841ff8bee)) (q (w 0xeba1dac4b90976 0x8443f78815163a 0xf5e0be8c4f11fa 0x162624b857f0ade) (w 0x2a121ebc57f07ad 0x245c6ac80ff11d6 0x191c49a82170592 0x401780290bb2)))))) (q (q (q (q (q (w 0xebc3ae87350ede 0x1438a87370e2e 0x633a892b0942 0x205a164c5df0af1) (w 0x3bc3828d691ab2 0x1dbc47e86470196 0x1c5c39980010e6a 0xcdc16487190e6e)) (q (w 0x13f41eb856b0012 0x147c295852d076a 0x76433a892b148a 0x199418380d70442) (w 0x16a42bf84970942 0x2f22000c1ed0af6 0x88647e800119be 0xf5e250857b1489))) (q (q (w 0x7643848267042d 0x35942e5833d050a 0x15e62f7861f016a 0x98c6a4860102a1) (w 0x191c2bc85a103aa 0xbc01485890bb2 0x13f43ae87350046 0x105439b8733075e)) (q (w 0x147c29583b50e2a 0x1411083bf07ae 0x15ec2d4857f092e 0x19d4495881d03da) (w 0x12846c08001144a 0x8861e48de4805f 0x32c1ebc3af11f9 0xcf422740038006)))) (q (q (q (w 0xc38285798682 0x1ccc39a876f0c8e 0x20a439b87190e2e 0x13a440e85a919be) (w 0x128433a892b1b02 0x178e68b84c68b13 0x2bbc1c082570785 0x162440e85a9152e)) (q (w 0xbc17286630442 0x62bd857f0002 0x364c1168be50d95 0xbe250840d0a06) (w 0x6c00a83b90ab5 0x2a5c12bcb97003e 0x16260008b610af6 0x18cc2e582971ac9))) (q (q (w 0x206c54087ba8e0b 0x7fc28b87050c1a 0xf242fb82210cc6 0x15ec24b84a10b12) (w 0x12ea2c4c00103da 0x18343db40f381e6 0x7fc27e851701e6 0x2a5c12b83c90bee)) (q (w 0x125c250858901ae 0x45b081ed0af6 0x1afc3408ce681e7 0x206c332858e83db) (w 0x35c00080f303da 0x18fc6708b0a83ff 0x143c4ce87510976 0x245c22b8d1f0a62))))) (q (q (q (q (w 0x21342508557033a 0x1ce212bc82f0212 0x95a2c4c5150a76 0x3cc27481ed03fe) (w 0x13a412b40018002 0xe6419c894c81e7 0xde41518a850d4a 0x19d440e817502e6)) (q (w 0x191c001834083ff 0x245c2d685ab150a 0x4ec43b81ff01fe 0x15fc002853b0326) (w 0x12846c08733104e 0x24ac40e882909d2 0x3cc50e87a70cea 0x17841e141ff8002))) (q (q (w 0x141c08c6b0c42 0x7fc1a0c6750547 0x3ce40e857f01e6 0x10d20ffc63f1339) (w 0xf6c69387c501da 0x245c0ce80050b5e 0x16243d943998212 0x15fc24b85570732)) (q (w 0x3cc35f84e90002 0x16243d343c3943a 0x3cc35f8497143a 0x36242b740f38786) (w 0x16841df83a902fa 0x17e452e82ab04e2 0x15e416b43c391f2 0x1dbc32388770006)))) (q (q (q (w 0x1cdc38b87330e6a 0x24ac6c082d7882a 0x21d441e887b0cea 0x13a4000857f0942) (w 0x1e6221ac0f3060e 0x178438a894d1a86 0x2464e45798c0a 0x36ec57440098f52)) (q (w 0x5422d5c7ff102a 0x16820a8c7330af2 0x7960e4869f03ca 0x1e1c16287bd1a8d) (w 0x74c17c457983ca 0x1fbc3c284ed17e6 0x5f42bc87bf0f46 0x240c05a85ef1b8e))) (q (q (w 0x16ac0a8826306d2 0x142ea857f10ee 0x360450e86751256 0x2d217cc51f0942) (w 0x287c0f283590bde 0x147c00482f883cb 0x3cc2108001092e 0xed427e8a1d086a)) (q (w 0x13a433a892b1b02 0x2b6a2bcc4a10afe 0x142bc85ab986e 0x251221ac4350942) (w 0x163c64a881b0652 0x14ec0c9813b02ea 0x2a9a2bcc7ed01fe 0x38425d84bd0a1e))))))) (q (q (q (q (q (q (w 0x15e42c7881b0d3e 0x12843328a1d0f76 0x303c07984e90afe 0x10d44408001000a) (w 0xde41a983c2886b 0x1afc34085390d6a 0x125c25080f3086a 0xf0e47c8a8a81e7)) (q (w 0x277c5e48211100d 0xf24117840307a6 0x95a108c0e70392 0x8be2bf86bf005e) (w 0x155c417839910f5 0x95e2bf802f0002 0x66c580839915dd 0x3cc000855704ae))) (q (q (w 0x8bc2bf802f15da 0x27fc31682b2886b 0x1e542ec81890eae 0x27541cc845710ea) (w 0x12840028109033a 0x23bc35b4399805e 0x1e2430985430312 0x155c12b839915de)) (q (w 0x15fc40e80f30002 0x10d415582c50422 0x210a108c22f092e 0x3b4072831103fe) (w 0xbc48b80750b5e 0x1ffc08484a1000a 0x8440ffc7f10ffa 0x84640e80010afe)))) (q (q (q (w 0x9aa0ffc81d03fd 0xda44814257858a 0x9ac0a88ac484d7 0x39c57782570f12) (w 0x21dc40381930392 0x20a440e80f3092e 0x36041da85110f4e 0x15fc01786751256)) (q (w 0x7fc15188270942 0x19d42bf881d0002 0x15fc1a041ff8422 0x1a440ed85f08423) (w 0x229c35283130672 0xde414c85ef04c2 0x76e35b862f04ee 0xf24699817d0985))) (q (q (w 0x76a14cc51f092e 0xa64580819b0c26 0x1ecc108822f181e 0x245c28f8457143a) (w 0x82c0798497033a 0x42443a881d0fbe 0x140ff85d5104e 0x39c58041db8002)) (q (w 0xf0c13b81cf0c26 0x1afc2a388771026 0x424b87df10f6 0x2bf20ffc1db01e6) (w 0x184c160827101ce 0x125c2fc827714ba 0x10a41a98c868423 0x175410883c31b52))))) (q (q (q (q (w 0xeac6dd881a8423 0xaac3ce81890b1e 0x8be3328a4f1902 0x206c50f88df1699) (w 0xa663f686650b1e 0xaec30b8aed172d 0x17e41608a5c8673 0xa6419c822e8683)) (q (w 0x17540ed80f3100a 0x23e2117c00503fe 0x151c108433986a6 0x7fc0ed80f3045e) (w 0xca461c40f3800a 0xa6440d82bb03e2 0x3cc35f88050b1e 0x1433281ff0baa))) (q (q (w 0x240c3c340f383b6 0xbe40a8825706d2 0x21dc40487a50326 0x144434d8001092e) (w 0x19d44958d81076a 0x76c0f2857f005e 0x1425080f30b56 0x19d40ed81e50592)) (q (w 0x204a0ffc0f30942 0x12840f281ff10ee 0x79607981db0002 0xbc43a883d05ad) (w 0x360433a892b0afe 0x22c06d41ff8942 0x2fcc1e6807f03a6 0xda4481878509da)))) (q (q (q (w 0x21dc0a887ef04c6 0x1ffc3f987a30a3e 0x7fc2ea85ab0f7e 0xc1c000800503ca) (w 0x36041da851103b6 0x3cc01786751256 0x2f7a000c4a10afe 0xf4c47e812b077e)) (q (w 0x20c65440f3922e 0x301c26184030312 0x348c096415187a6 0x2f6a0edc06907fe) (w 0xb143de80c3087a 0x6242b78ca90d7e 0x796603849702fa 0x2c2c51a8ce30829))) (q (q (w 0x76c0f2812d009a 0x12e427e85030a1e 0x3b40728151077e 0xec422b851f01e6) (w 0x125c2508917111e 0x10520a8c0050002 0x42443281df06c6 0x9344d381070206)) (q (w 0x219420a85df0bca 0x32a4162890683b7 0x1ec409781930312 0x23f41df83c50052) (w 0x301c24b84c101da 0xba0f2c0050002 0x14281822d16ee 0xca44628c2e805f)))))) (q (q (q (q (q (w 0x12ec3a4867505b2 0x301c2878893133a 0x30c46ad863883ff 0xc2443782c10ce6) (w 0x1afc1ca85470786 0x7fc0ed8d81185e 0x3fc0848b7f03ca 0x31cc24b84a102a2)) (q (w 0x40178c85180e 0x220a0a8ca1d000a 0x19d413d89a70be6 0x7fe2a38bfc83cb) (w 0xed4108cbd30261 0x9364858914845f 0x2d44d3835f0e25 0x25c46b442578cea))) (q (q (w 0x1a3c2fa826904da 0x1d94323800304ae 0x18b438a87330e6a 0x24ac117886d0546) (w 0x12840178d810cea 0x33c0794003800a 0xee2065cd690196 0x5642e4808b026e)) (q (w 0x191c5fa857502be 0x6243c280cb194a 0x18046ac83590752 0x2ac4418a85089e) (w 0x1dbc0f287f10fde 0x1c5c399819319be 0x175c3df87ff0f46 0x8bc27e80090006)))) (q (q (q (w 0x360449585e30a3e 0x12840178a1d0cea 0x16a40008497000a 0x1e9a079c69b02a2) (w 0x5f41e9880b0eee 0x11c14283a9122e 0xd646a18d5903b6 0x2a1407080ed1616)) (q (w 0x1dbc44188fd0b32 0x15d42c185850b02 0x191c20a87170e66 0x360450e85a906c6) (w 0x128410884fd1126 0x19d4055800519be 0x32c6ac8a8483b7 0x1ccc3b781e51106))) (q (q (w 0x12846c0802f0e2e 0x32e33a80ab1126 0xb2454283791a51 0x76c06585e11052) (w 0x36042f1867519be 0x1a6c01788930b52 0xca437e40cb8942 0x21e40580870c96)) (q (w 0x13f428f80090195 0x360410888930bc6 0x14250802f143a 0x1a6c0a885a9092e) (w 0x20e4001400981e6 0x5442d480010012 0x25dc14b85ca8007 0x67441240098ca2))))) (q (q (q (q (w 0x30d4359851f11f2 0x1afc55182770012 0x424b88730c1a 0x32e0a8800316c2) (w 0x2a8c00485471869 0x2d8424b860d0d7e 0x1f12079c1510006 0xc4c39280ed00aa)) (q (w 0x4240ce80751aee 0x155c1bc8c95105e 0x142eb815116c2 0x3cc017884d1102) (w 0x6720edc0cb0006 0x12842ab882f0162 0x224c017884d1102 0x2362058c0cb0006))) (q (q (w 0x27bc0ed80b11a52 0x4002866501e6 0x3572065c00302a2 0x7e42c7881b0382) (w 0x19944f780b10582 0xc0a88001000a 0x1afc13b40018196 0x54406580010c1a)) (q (w 0x151c1e14001892e 0x2c624284748007 0x2e6c1ab83c9124d 0x94412d40cb8fc6) (w 0x217c27c886081e7 0xcbc330846282a3 0x19dc275869483b7 0x8463608d0e83cb)))) (q (q (q (w 0x4bc09681051615 0x25c2fd844c845f 0x95e1328594812f 0x330a12dc3cd0b45) (w 0xfcc38242658122 0x2fa42bd85c90392 0x10ca13dc6630faa 0x36e41d442998b5e)) (q (w 0x228c6de8b211aa2 0x3b409542a38826 0x12745d742c980e2 0xbe6277835485af) (w 0x2b6a1a9c4571afd 0x17021b1c45508a6 0x1ad21ccc28d0526 0x372c28d43b182ca))) (q (q (w 0x1b0466b43f389c2 0x11045e3443389ca 0x78436a44358802 0x1342227c381087b) (w 0xcac44344559466 0x139435e8df88987 0x17540f0889c89a3 0x160664789d28af3)) (q (w 0x13ee09d851509f5 0x36322c1c359129d 0x16bc0de4585811e 0x42c6938725122e) (w 0x10b41d7410b800a 0x290446f40f181e2 0x2c7a1d7c2ff037b 0xb24610812d01ca))))))))) (q (q (q (q (q (q (q (q (w 0xb260c681090942 0x163e340854d0d69 0x26a22ccc32b0cdd 0x12ac2a584dd19ea) (w 0x17663248ba28b57 0xada2f1c2d90645 0x1a122f9c12f00de 0x19d4542835f16aa)) (q (w 0x33a449f82670702 0x12840bf4617831a 0x355c2af417f901a 0x202440a84131312) (w 0x3b4072817f031a 0x5fe40684a10976 0x17fa342c2b10e1d 0x1a72140c2810896))) (q (q (w 0x9dc257444b8a4e 0x18340f686b71bb2 0x2f02257c6bf0f86 0x141c0bf469f87d6) (w 0x1394382c80f02ff 0x5fc4b6470f89c6 0x1c4e260820b0662 0x163c16086271535)) (q (w 0x1f0c35d8c451516 0x282c40d83790e2b 0x1d0428f87130fde 0x28c2389c807031a) (w 0x2fda38cc7a5106e 0x1af44a9472594c6 0x18861c086208e6b 0x297239cc9df100d)))) (q (q (q (w 0x29dc3e4873b8466 0x25b42728953092e 0x1ce41e986c10aae 0x344a344c6c10d12) (w 0x19246cc47398586 0x1fbc38787498cd6 0x155c4b683310d82 0x64c51e475d8d12)) (q (w 0x1d8c4888a9a8ec7 0x206c38c81930b12 0x1fbc38784970eba 0x1ac2344c6c10d12) (w 0x64c2b6470f8c92 0x203427086c108be 0x108428d47198d12 0x1384360845f0ad2))) (q (q (w 0x108638c8689101a 0x13d448e83b11035 0x20dc1f984211536 0x15b42b484fd0e32) (w 0x1a2440684e108be 0x1cec65b43f38d82 0x15a2210c441088e 0x1b0427084210a82)) (q (w 0x1a244068d9d07e6 0x117e3448dce87e7 0x135a27ac65f18ed 0x31dc326845f1bae) (w 0x203427083f3152a 0x1c1a1f9c4970d12 0x17c4348445f9b7a 0xf3404084088adb))))) (q (q (q (q (w 0x1c660408bb28d13 0x19d41c08de71595 0xfa43be84ad1036 0x1cec2a98e008e77) (w 0x1cee1f4877d095a 0x369c119848d146d 0x2bfc32f8d41178a 0x234a3aec6bb0616)) (q (w 0x1d7440d86751bfa 0x37ac26a473b8e76 0x2efc4788d210956 0x23840f385c28ebb) (w 0x37fc3c3847b129a 0x1042bb813b02aa 0x102440889d3007a 0x1c7c23b86890e32))) (q (q (w 0x1e941ac83690a52 0x247457a855f1202 0x202440a87c313ca 0x203c28383810cea) (w 0xf9c40983d307e6 0xf639d80810eba 0x10600a8d210e31 0xfcc407818d0079)) (q (w 0x2b1c0e18c3e807b 0x152435a838f116a 0x19243268ad10082 0x1aec3e6830b15fe) (w 0x3c040803d1036 0x37ba01ec7c30e76 0x141c407404187e6 0x197c0d0438f87e6)))) (q (q (q (w 0xfcc5ea880e8b87 0x68408d864d071e 0xf601e88070082 0x147c020c3f311a1) (w 0xcc4539866e8343 0xf40d087ef060e 0xf2c6fd8cea8e77 0x1cec4038d550efa)) (q (w 0x204c1fb83e90342 0x35543be43f787ce 0xdc1e58cea8e77 0x19bc25583311ae6) (w 0xfdc6a084d509b6 0xde0d0803d0f86 0xdc20484770e3d 0x203a01bc3f3101e))) (q (q (w 0x157a1fbc3f30d8e 0xc2c215881b18b6 0x136c65a864d13a6 0x1a41fb80ff09ae) (w 0x1f0c57a8685006e 0x1fbc1c78809102a 0x203c0c6803d0342 0xfcc382403787e6)) (q (w 0x1b9440d403d806e 0x6341968aff0343 0xdc40683f3101e 0x20ca1c7c03d0fde) (w 0x20c162849b0322 0x378c40d87870f9a 0x201c3898a0b1b06 0x202440a8507071e)))))) (q (q (q (q (q (w 0xdc40683f3101e 0xf601e87ef077e 0x203c113c507044d 0xf401b880d07e6) (w 0xf60bf87ee806f 0xe3e0c3850d0ac5 0x8b21fbc5f91a15 0x14363b584150bea)) (q (w 0xde41ca86d5100d 0x16bc020851f0e2a 0x1fbc01f86e51036 0x20340c6881502fe) (w 0xfcc407803709c6 0x1c546e884c88083 0x5fc3f786e51036 0x1284020855f0a3e))) (q (q (w 0x141c271880d031a 0x1061f9880f006e 0x206a2d7c51f1711 0x141c49d86c797ae) (w 0xdc271880d0942 0x10440983f3101e 0x201c50586c68e0b 0x20341f9880f0a0e)) (q (w 0x104409803709c6 0xc7c35781a08d8f 0x23dc3258659071a 0x1b1c19681f91016) (w 0x104409870507a6 0x20340bf818d0fde 0xfcc407803709c6 0x1066e380b4806f)))) (q (q (q (w 0x227c1c48501016e 0x112c59d888d0abe 0x149c33a818d167e 0xc1c4048815016f) (w 0x23c4fa417f9036 0x2064000880e8343 0x23da0bfc17f006e 0x366c5d4438987ce)) (q (w 0xe24300811b07ce 0x206c0bf880d03f2 0xe3668288108713 0x1df466881d117d1) (w 0x2a6c32684ad0bee 0xa445cd85ab19ea 0x171c56d851f0af6 0x20343008811071a))) (q (q (w 0xe261c4881b02fe 0x1e7a19ec33d0e01 0x5fc40688110712 0x191c072833c8713) (w 0x161c67a849f0976 0x258c098851f1726 0x1f8c40785071402 0xc1c4048815077e)) (q (w 0x33d219ec8930cea 0xe3628384b9093e 0x11fc5158ab11bb9 0xe361c6880f09be) (w 0x137c23f8a2b1bb9 0x18042e7820111a2 0xcf41c6851f15b6 0x5fc1c4880d07ce))))) (q (q (q (q (w 0x44465c417f9036 0x8060fc817f05c2 0x7e467f86591971 0x30fa19ec11702fe) (w 0xcf43be81c30102 0x7e43e182550402 0xf4c265880c8403 0x29f447b851f09a6)) (q (w 0x324419380ff062a 0x1f0c10088f903f2 0x8060bf860d02fe 0xdc40c85d701b9) (w 0x2a6a19ec2010fde 0x18340f686bf103e 0x37d4339892a8713 0x131428f85250d72))) (q (q (w 0xf4c40784a10a0e 0x30cc306855b0712 0x15ec406817f102a 0x5fa19ec33d1022) (w 0xe5419e820116de 0x2dc407417f82fe 0x206440488150002 0x1d4c09840b7806e)) (q (w 0x2afc20e8b27180a 0x80633a818d0a0e 0x137c64686890e75 0x8044078541092e) (w 0x202440a80b7101a 0x1fbc2e88c31060e 0xdc40c88130baa 0xd041e140b782fe)))) (q (q (q (w 0x2af219ec6bf0a8e 0x3b445e822d17c6 0x3014229871b1bea 0x1d0438f8507164e) (w 0x206c19e880f031a 0x30c42e887ef016e 0x202440a87c30baa 0xdc40c817f1026)) (q (w 0x24dc327859c816f 0xcf62d08b431a32 0x15dc3f581df0c8d 0x5fc40983071012) (w 0x341a0efc0371032 0x1bcc58587ef037e 0x77c408850d067a 0x8b455e85ef077e))) (q (q (w 0x3b407286770946 0x114c57a871b117a 0x1c7c2838b27180a 0x20543e1818d0e82) (w 0x140bf88131012 0x206c1ca811b1032 0x77e01b80b701ba 0x1afc517865318a1)) (q (w 0x206c1ca81df101e 0xdc05b80dd0236 0xdc67780dc83bf 0xcdc22a433d901e) (w 0x1c643be43418cb6 0x13341a08c8d13a6 0x3764256817f0f86 0x340401b80dd0956))))))) (q (q (q (q (q (q (w 0x46c4078541067a 0x37601b80b701ba 0x224c59f841d1245 0x63455f86750402) (w 0x202440a8d030403 0x5fc40980dd016e 0x2054100433d83be 0x2dc0bf88131012)) (q (w 0x239205bc1df01ba 0x2dc1d5874106d2 0x6340ef8809102a 0x634593833d01ba) (w 0xa242b140b781ba 0xa1c14585c081bb 0x1a420bfc3990752 0x77e285855d0862))) (q (q (w 0x1a100c7090a19 0x201c4048737153e 0x20544b18523016e 0x148c4048753013a) (w 0x141c40a89630a52 0x12fc1c08ab2800f 0x2c9c4ce84370c8a 0x19d428380b7100e)) (q (w 0x1a54348826f000e 0x204a003c5070cea 0x20642ea8a17182e 0x1b3a19ec7ef006e) (w 0xf1c029872102fe 0x6345938c050746 0x141c57a8815018e 0x267469b816080a7)))) (q (q (q (w 0xdfc22c85b10c7e 0x354c18985790622 0x12ec25c834700a6 0x141c01b8819102a) (w 0x14e05b880703c2 0x19041888ba70b7d 0x182a063c645093e 0x2dcc3f0857712ea)) (q (w 0x14c1a383c1154a 0x78406384bb0972 0x202440a8a471026 0x201c2a985070982) (w 0xdc40c80b70fde 0xf601e881b067a 0xf2029c37f0d9d 0x3752003c80f000e))) (q (q (w 0x37b43c3403d816e 0x1b0c3188c810556 0x2a1430081310bde 0x1a6c0038507007a) (w 0x132a01ec80f006e 0x201c292810903de 0x1a320bfc80f016e 0x424096887f004a)) (q (w 0x7bc370841483df 0x1c1058809102a 0x201c4078c0302fe 0x2c2c20a41ef816e) (w 0x4a443f81ef08f6 0x202440a8c03025a 0x201c407810902fe 0x317c407818d016e))))) (q (q (q (q (w 0x5fe4078507101e 0x262428686430fd5 0x2bd4159870916ca 0x1c6c07280ed180a) (w 0x18043f38b5083df 0x206440488151372 0x1f0c4b98813006e 0x147c01e881b000e)) (q (w 0x79c4ff810511a2 0x17bc4b9881303de 0x22f407680e5045a 0x1c7c23b84530e36) (w 0x20543e18507164e 0xf440d80071012 0x634468851f02fe 0xdc40c880f100e))) (q (q (w 0x2ad41894007816e 0xe040f085d51292 0x5fe6b88b32807b 0x180401e881307ce) (w 0x203426f8a850a82 0x1c40383810002 0x1fbc01b8819016e 0x14fc455880c83df)) (q (w 0x1c05b88070a3e 0x7bc40d8007095e 0xd063f28006867b 0x206c35f860d067a) (w 0x34c219ec00703de 0x424566880d07a6 0xc34189864301fe 0x20642ea8341114a)))) (q (q (q (w 0x201c0f08547006e 0x129a1c4c007016e 0x20341868d310ca6 0x3fc08483d30c86) (w 0x18046a985c10b76 0x201c0f080070712 0xdc40c85d5016e 0x206c35f833d1026)) (q (w 0x7be00387ef03de 0x14fc35f87c31249 0x164104433d800e 0xb040e28237047e) (w 0x137c21a8568838b 0x30c445c83d3092e 0x206419e81c51022 0x7bc05b80370666))) (q (q (w 0x14fc30a86010d7e 0x20320e2c813000e 0xdc40c81c50002 0x36143c34037800e) (w 0x7bc5278c810556 0xdc00386bf0682 0x4c412185f0806f 0x17bc35286050c06)) (q (w 0x1e1a0e2c675150a 0xaac162893f0312 0xcf60f780b7100e 0xcf424b81c50c65) (w 0x204c0038809102a 0x206c05b88070702 0x1d546bb41c5806e 0x2a1219ec109150a)))))) (q (q (q (q (q (w 0x206c1c081c50c02 0xde05b8807006e 0x2bd428785031251 0x137c5dc41c58492) (w 0x71444d828f0626 0x1a942a0888d08ba 0x19d466d880d150a 0x201c40488150702)) (q (w 0xdc2d480b7000e 0x2dc0ff881a816f 0x1c3e181ef006e 0xde26f8580800f) (w 0x16e205bc3811509 0x150c2de41c588ae 0x3ac6d641ef8a72 0xd22124c51103ff))) (q (q (w 0xd0633e82d1070a 0x6440bb814f1775 0x137c0bf414f8142 0x26c4003417f87ce) (w 0x9960c882648693 0x131a169c2d31bbd 0x2a621c2c5271b02 0x119a1c4c507013a)) (q (w 0x14ec27d438d8c96 0xfce21b8be28787 0x32d2023c0470745 0x41431e444b8a92) (w 0x12942518029085a 0x27640948563025e 0x142407589d7137e 0x114c2b141838306)))) (q (q (q (w 0x115e3568d8e88ab 0x12ea23fc07f184d 0x111c2ff44a78be2 0x12be1f38bbe888f) (w 0x2642262c61d0c6d 0x442e44c781de 0x134e00087d2899b 0x16f227dc0010f59)) (q (w 0x15c192450b8002 0xee4200454380b2 0x45608e81151ae6 0x6c00f83b70801) (w 0x35b408a8dcb13a6 0x372c214455d89be 0x160629b8c288af3 0xbba2c3c00110a9))) (q (q (w 0x34342fa45ab84da 0x208a23ec43108fa 0x1c36085b19362 0x16f651f8c69065e) (w 0x180435d8ae1105d 0x31a42bd882307f2 0xfe663486c11042 0xfe21d1c0e50745)) (q (w 0x25441fcc5bd1476 0xfe627183f88b7b 0x6340cf86e5105d 0xfe4410857b0b7a) (w 0x1c4431287ce87f3 0x7a2dec57b065a 0x19d44d345bf9242 0x171e06b83488b83))))) (q (q (q (q (w 0xfe227bc4f70d0d 0x12b460945c78b8e 0x15ec1488b4105c2 0x16f62de85c28c17) (w 0x522e1c54d1755 0x18fc4d34625879e 0x1c2e088688c63 0x35c5f685ef09ca)) (q (w 0x21422e0c57b033e 0x17041df84e508a2 0x170627180d7000e 0x182c6b984f7159d) (w 0x17e44c7859f0086 0x15ec0cf865f04aa 0xb7c4b08d4c8087 0x10c66882610bee))) (q (q (w 0x15ec5b580d71736 0x197c2e08c750fae 0x15ec6ad8cd08087 0x114227bc0d7000e) (w 0x13dc2fc898f077e 0x21a402188510cea 0x35c003857b033e 0xfe432f85c118ea)) (q (w 0x16f441f40438b8e 0x15ca021c3f90086 0x43c19843f98926 0xcc6172833088a3) (w 0x1c221c6c38d08c5 0x18c4175449386d2 0x16f627e898a89ef 0x1a2e0c8df05fd)))) (q (q (q (w 0xb944d745c7821e 0x3842e08bf88c17 0x18c632b88c88b83 0x217a31ec0ef121d) (w 0x314a329c043141e 0x5b43c882e5052a 0x3ec07f832d03f2 0x194c3fc87d71046)) (q (w 0x194e63f882282db 0x6f43d780eb1719 0xb643eb86530f56 0x208c0b680070656) (w 0xd6451887ae837b 0x1eba329c7ab01f2 0x1dec07b8677983a 0x19844438a550ca6))) (q (q (w 0x21a40de82d90656 0x5b4003832b099e 0x145400a416d9046 0x10cc40241bd8a2e) (w 0x2b7a219c64b033e 0x19f63d3865389fa 0x5b2344c1130ee5 0x3bc003468d952a)) (q (w 0x262c32987a28d5b 0xbac17781b5166e 0x125c00383650d5a 0x1ec2356c6c109ca) (w 0xd94518898b0ca6 0x125c00380430d5a 0x10ca329c6c109ca 0x28543e686531422)))))))) (q (q (q (q (q (q (q (w 0x24bc003804309ca 0x1a34196816d0d82 0x28c433e898a8867 0x1984417800706ca) (w 0x125c2728a150f9a 0x5b60b686c10866 0x10ce240848d15dd 0x1dca329c0570d11)) (q (w 0x136432b84ad1492 0x10cc59584af0ca6 0x208427183e70a96 0x10cc1158b2a8ca7) (w 0x195c25589a9118e 0x136c6a084d50cde 0x208427183e70ca6 0x10ce679882e8457))) (q (q (w 0x8ae115816d1712 0x8ac28f896502d9 0x8ac49783488457 0x3bc097465382da) (w 0x1c4d8816c8cfb 0x1a364d885c68d13 0x1a343b68c670fed 0x14742938111022e)) (q (w 0x1ab6115816d0086 0x1abe293868d13f1 0x1ab465780fb0a3a 0xcac35d816d0086) (w 0x2592356c6530456 0x5b465780fb0d5e 0xcac32984630d76 0x1eb207dc0430456)))) (q (q (q (w 0x354676876d01f2 0x26643d640d581fe 0x22452088df031a 0x141c16c82e505fe) (w 0x22408b80d48113 0xcac23186ad01f6 0x226115816d0cca 0x224003899302d9)) (q (w 0x35608a88c88113 0x2243308993000d 0x19842cc408982da 0x456115868901f7) (w 0x68c07083af0ed1 0x1a34250800705b2 0x10c5b0822b1362 0x5b408a86670cd2))) (q (q (w 0x10e32986bb0112 0x1c16c8c671b85 0x10c40281f91362 0x1aec04481150cd2) (w 0x10e0b6822b0ca6 0x1eec07086f90df9 0x141c2508a1d0976 0x26c400384e510d2)) (q (w 0x198419784e510d2 0x139443489b1000e 0x25a4021408990ba 0x22da0b6c007022b) (w 0x2240b6822b8cc2 0x5b631184068113 0xc1c5138bcd00b2 0x21a21d7c57b0086))))) (q (q (q (q (w 0x16a436082c98592 0x217404488050086 0xb222ccc6610cd6 0x22440285a909ca) (w 0x2262cc804310ba 0x224164c969000d 0xb2c4b540898086 0x138c11583488b33)) (q (w 0x443b343498112 0x2bc45df840700f6 0x138c1a4886906ae 0x31da1a4c08907ce) (w 0xc1c1a484670c96 0x1142329c0890086 0x194c4348805060e 0x10c1838349071a))) (q (q (w 0x5b21a4c0890982 0x31a451f8a3b0462 0x138c1f38349028a 0x22602183070112) (w 0x1d9a0a2c27f0bfd 0x101a0b6c07f00f2 0x8c620285cf08d2 0x2221a4ca0b0111)) (q (w 0xb4c189438d899e 0xb4e183881d061e 0x2b1a228c5af0111 0x1f341a4446984ee) (w 0x16be07f897e8693 0xc1c271863108cd 0xe5c0bb46318086 0x237c6df43978142)))) (q (q (q (w 0x3dc09b839706ee 0x55404783768ca7 0xd240214667872e 0x18442df82608693) (w 0xb742368dc10442 0x10c183876d179a 0x15ec4d087d30cc2 0x11b41f583ae88db)) (q (w 0xd243fb810f17f6 0x1c330866b0456 0xd261d78a82821f 0xebe3308c7510a1) (w 0x9060de82410771 0x10d2236ca59177d 0xd245e346698692 0x4dc07b81568693))) (q (q (w 0x111431587af0322 0x19a41a4877b077e 0x277c1e98bbf0802 0xbdc3c8849b0d3e) (w 0x19ac11586c10ff2 0x43c1d781090cc2 0x12ba087c043000e 0x44c2a5877b1a42)) (q (w 0x195c26a86310232 0xf9c021830708ce 0x195c4b384d482af 0x8ac021830708ce) (w 0x31d40ab434987ce 0x1984115810f0692 0x54678410f800e 0x15c030823082af)))))) (q (q (q (q (q (w 0x8ae1b587ac80c3 0x30405e82750135 0x2f60cb83f88137 0x10a118c45d06a9) (w 0x1b5213ac67518d6 0x9d430085cb03b2 0x21440cf80890702 0x15ec087804309ca)) (q (w 0x351213ac10f09c6 0x32cc55c89e9163a 0xe04183881d167e 0xebe271810e8693) (w 0x183417b895f0f21 0x214408487d70d76 0x25fc2e743f98086 0x31ac1e983810c02))) (q (q (w 0xfe4044867513be 0x214402181090ff2 0x1c5c316845a87f3 0x14ac2ed875f0eae) (w 0xc1c40e8a090a5a 0xfc197838d0942 0x214442f83f90416 0x10c2d4866510c6)) (q (w 0x13941d78275000e 0x2eb43d6403f821e 0x180405b808884eb 0x10c2bd8bfb033e) (w 0x1f743b640b7807e 0x9d41ac888b11ce 0x23ec2678089123a 0x198405b8da1065e)))) (q (q (q (w 0x138c01f8507000e 0x11444b14089821e 0xfc02185071416 0x138c3fb403f8112) (w 0x2260808c208087 0x10e205bc2e30b7d 0x67e3d7810f8302 0x3532171c9b110a1)) (q (w 0x45401f438d8a96 0x1af447d82c8807f 0x30241d88a68822b 0xb2632686490a7e) (w 0x10841e8800f1075 0x30f42b48ccd086a 0x19241648547092e 0x25443e389530616))) (q (q (w 0x1af42ab803f022a 0x45635e8a87065a 0x214a164c32f000d 0x14ec00d432f8a82) (w 0x18e414d8908875f 0xebc1e48443049a 0xfc03d8cb714ee 0x45424b84e50d82)) (q (w 0xedc29d801e875f 0x297430e844304b2 0x10045df8233149e 0xfc1d78a2d14ee) (w 0x31dc54a8497022a 0x293a1d7c4e50d82 0x11ac2388a770466 0x139454a83af0763))))) (q (q (q (q (w 0x17fc52e43af8d82 0x2454484829b04a2 0x33321fcc497178e 0xa6c52e84430a82) (w 0xebc32f83f91212 0x139401f81150d82 0x8cc65b4439892e 0x8ce24b8637049a)) (q (w 0x187414d84390ddd 0xec41d7865f0466 0x2a5427286c1007e 0x15a2119c115092e) (w 0x319424b83f90842 0xebe272803f0d82 0xec6256811309ad 0x4543608953075d))) (q (q (w 0xb9c25941158466 0xb9e1c08c5c8467 0x14a1d7c1810bd1 0x145c05e405386f6) (w 0x108639c8030817b 0x1a1a21cc49d0f09 0x19cc4c1434d869a 0xed2222c6b10c6a)) (q (w 0x128449586910b1a 0x18fc14c831088a3 0x42c48b802d08a2 0x141c002822719ca) (w 0xa664e080068217 0x117a228c555090d 0x1c6a0f3c1e703d2 0x2fe44df85090282)))) (q (q (q (w 0x1d6a0a0c7ff0f46 0xd5c23641e9919e 0x19042c589c488b7 0x1fda22fc0ef0c86) (w 0x1044414467800a 0x11ae077871a8083 0x200a144c1e50511 0x28c2238c4e50002)) (q (w 0x308a243c7a30e4e 0x313435944af8a7a 0x19844d744b38c2a 0x6e2267c5071bc2) (w 0x264c40241b98aa6 0x253463544d5899e 0x24041b4835f0b17 0x1fc469d8507123a))) (q (q (w 0x1ff421587f301f6 0x133c4028675007e 0x130426a8043000e 0x42426187f089ab) (w 0xc2c40244c381fe 0x39442184c88b7f 0x130c25d8c0301da 0x1ffc0c689af0cc2)) (q (w 0x128401f87fd0856 0x132626a87f70a0e 0x3842f4cce50fed 0x18c61b289ec8c57) (w 0x132626a862b0991 0x112c57e854f1bed 0x13560c6899b0f7e 0x464243cbf5090d))))))) (q (q (q (w 0x136c1f684868c83 0x19044be8afd0aa2 0x26c400384d5100a 0x1a1f6c0e10992) (w 0x5240bc4487939a 0x10c1f6414982f6 0x1cc2021c62b0982 0x141c38f8431099e)) (q (w 0x2bf44e98af287db 0x162a26ac7bf12fa 0x19d4480891d06d2 0x2d1426788051a76) (w 0x1fcc26a811b0fe2 0x141c0c6803f0ffa 0xfb626483ed09c6 0x1ae216ec2dd000d))) (w 0xe4453189f90d02 0xcac16c85c10abe 0x1efc2f489af0cc2 0x99f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100485719),(1,9445881507351610359970),(2,8121024599),(3,1474612),(4,77078282337941328869294242),(6,1148518522240155671),(8,1040455223477985427),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,2147663877),(23,8120918103),(24,7674638256168252850309),(27,557140121105158535093331165341),(28,8117414157133615939717),(30,549710667369640007405794680873),(31,2040039),(32,14905541226988338380832),(33,1121488676192002088),(35,4981071301650388500484),(37,32038969469258819210313750),(39,1040432131384615062),(41,1751958533391704108),(45,118761216049287),(47,572013783364026447),(48,8523377665533124206727),(50,140203236565127),(53,17593662578695),(58,3911101593081581207572),(67,69822771817656272775520404),(68,53330005098515),(75,8117504253867792375965),(76,136349911810135),(77,515044717463179285298995593348),(78,6778748933),(85,8188108845),(86,1040433780048076967),(88,8781663611061588770958),(89,9150598491985956544632),(90,8523710524),(91,9003029034749436321939),(94,9445746394416463192209),(95,7674638256168252833927),(98,7181353014),(99,67103315556994605969236006),(100,10404378033821774479387),(101,127008962781399),(102,1270064574820999191),(104,6174203923),(105,1148554810553540823),(106,571993588077150698957176062084),(107,127008962437301),(108,127008761045158),(109,59244043621148172366184581),(110,29319845731931171890626592),(111,631424381849088776791628423288),(113,32038969464750270773895174),(115,15369609380),(116,125909249466541),(120,262473514794769751731102523413),(121,12685009052),(125,136903694672053),(126,9408956494009484279928),(133,299610809278993470603020009494),(134,463918595878346759),(135,8523276317),(138,16711950505),(143,1148554259388268664),(147,490943490231140372),(152,8523710556),(153,50581561843748),(154,136349911810081),(158,75566055071188231870718099),(159,9039904516195933970589),(160,6198808623639827906592),(161,981889732597473426),(162,130307430383805),(163,3689763178895728967709),(164,8191210138977971642510),(167,67103057689934427164221585),(168,69521647351997886754103337),(171,8043730788922128744582),(174,8228238752157111845004),(176,772468305686193598763437011856491556577094190860163399684),(177,6936804533562567213203),(179,68007870329103000978653317),(182,1143994579432841342),(191,1071983720008499415),(193,477434891244855325),(194,2751701009),(202,123709823836305),(205,140754602811568),(206,6308945975),(207,1008892086961569847),(208,7674624745370176069774),(209,6510231572),(213,125905020690453),(219,468429893160738821),(220,1153061706769203362),(221,69827176136751),(222,1013431426018943109),(223,10773348927599370608644),(226,4058752127208774164559),(234,810742502202318980),(235,1026915284316102788),(237,136903627546793),(238,722988418703555085364703068164),(239,67076719624269),(242,6376087612),(243,262474420603587151727434194965),(244,67103352950418050382856232),(245,1116993323036344440),(246,140203236532443),(247,9408852910117939150934),(255,6174507037),(256,262473514352025369366128607276),(257,819750800968704134),(258,454914143926263849),(259,1035923583082487942),(260,1035927981531652230),(262,55012803184930330922893340),(263,123709555261636),(264,9187491979584290947217),(269,5922721126019523290836145675747332),(272,134155922612429),(274,1117016417612955768),(275,6510272580),(276,262463237744594295481530769412),(277,117658213859389),(278,884827),(279,1842008535169499144),(280,274854728797776962301364633666),(281,36875853478957339491344421),(282,1121530462734835881),(288,68010231742054406217244806),(289,884795),(290,12913288357932669026375),(291,123709488136328),(292,491549),(293,262470492148165809932799000625),(294,1153052361793077445),(295,38085074311363111413989420),(299,3984965149814423953453),(301,1099004218327728261),(302,34088820334630),(303,1103486374659940518),(304,102266259734690),(306,112710479126663),(309,368657),(313,105016045478050),(314,963856090687873110),(315,140753461969069),(317,8781713155606768435381),(320,15906668685),(324,28715382781591460656939040),(328,1040455773166428295),(330,123157382692885),(332,9002857885867223064628),(337,32039744250525963526676512),(338,860288146155643045),(339,936857587298738309),(340,127004733988935),(345,217709476692000),(356,136901614182452),(358,32989308690452),(361,32038821863774984626946052),(362,4685950432362250092604),(363,8301823051074750234764),(366,12013690932),(369,123159664312373),(371,69822679785504),(372,29140413947945),(374,9261094287949012394078),(379,2751643665),(380,262472306053440095837630251028),(381,846777897163456660),(386,828761848849604741),(388,1153061709118447799),(389,140204444647640),(394,9408970008103478436002),(397,9150292210922579591288),(398,779215654804922503),(407,1026944425064693846),(408,101717040758837),(412,1148522920622260345),(413,1130530511204114494),(414,572013783363862583),(416,571990141984759834),(417,100066028150838),(418,1035923583082487951),(419,468396903785209861),(420,4685950406522250272800),(422,139654822838461),(424,1148541614467342493),(425,8523472967),(426,262472306053458114634320543810),(427,127008694296791),(433,8523489359),(439,434205),(442,270245117183557637),(443,9408654724793481052317),(450,314468810276279067181973127244),(451,6510067772),(452,3911164660520337965062),(454,8265145765950108827744),(455,6510215197),(459,9408839372927153684625),(460,468430990793498671),(463,7305658333200229924999),(465,3689691126248150974468),(470,80273342496835),(471,10470162465),(472,122060287959187),(473,3911124117678197342214),(474,3689763195391155224652),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(481,1126023616599310493),(483,1459221259950268420),(488,125358017388676),(491,262473514794796773329336434692),(492,572024229798330447),(494,1468220762757849094),(495,9408852909568585605265),(502,1121514515990323240),(504,1035945575865442438),(505,490947339595644932),(507,1153047412648288401),(508,77380624437278985355460812),(520,15905554492),(521,47831507533831),(522,15053020595190753755202),(524,923326993851793540),(526,572024229798355023),(527,932334193106534532),(528,62871005538427247334113413),(529,6510116917),(530,986377388634980484),(531,14905203422929881440260),(532,119860593524899),(535,3837377684226439749664),(537,1144014367420506166),(538,1026942225572561094),(540,1013424826398081040),(542,463918594536169513),(543,1099004218328096973),(546,77380661366792630117466204),(547,130307430523052),(549,1148538315999994006),(551,572013783363805225),(552,9408771827179080302737),(554,436901396831920160),(555,3911164660521277587476),(557,8523409190731657035909),(559,6778806325),(560,38387453479846891496267846),(561,136905573982392),(562,9445804942310728138925),(563,963862687355043880),(564,9445881514500113817762),(565,3911124117678197219360),(566,1013429777422925957),(567,9408807865323961450646),(568,1013429224444977192),(569,6174179347),(574,4021840612566875078672),(575,7231862353554629075077),(577,932341890627543176),(579,1121500773102043188),(581,77380661366789332052598982),(585,1842030525804920878),(595,262468074185792063139716890644),(599,9187491979584291397839),(600,1148538315932745878),(601,9445881521099062771887),(609,616567890717593910069376122903),(610,77380624437267988963786926),(611,6174449700),(612,1121509018432184360),(614,1144038014772559993),(615,41376724606019938705576043155256836128),(616,140204444491921),(617,123709420757113),(630,67102135271651103778979985),(631,6376087572),(634,136904567431383),(635,59377654865940),(636,463926291520200745),(637,1013427574372507676),(645,8302016735549635264633),(646,123314344760838651036319788),(652,15034196124),(654,6510329885),(666,136349911810069),(673,855785096552194183),(685,140203236565190),(686,68010010390135471145762948),(694,302090014493823442748239626284),(700,68010047315149916877381782),(702,15033876533),(704,1153045214430716119),(705,103910358720529),(706,779210707002597512),(707,1035951623715627110),(708,1153045214363517085),(711,140754602909886),(715,60150848751903525773131908),(716,3691421716),(717,262474118076930293647676858374),(720,129757741613220),(723,130857387319462),(725,490925348289355796),(727,91819354865719),(728,123157516566581),(729,31435871780664538833403927),(730,4021845122213212553269),(734,1810485),(735,9187577545774966226984),(736,4949363559935925765555207958495253),(737,9408825870374608806038),(738,83017289097254),(739,1026874047126208553),(748,1130504673687797908),(750,745540),(753,828762948898177174),(755,30225949706237499448532996),(756,963862685743906836),(757,32947139744644019507281964),(758,22541464928263),(760,32039965665502441817620524),(761,752682354924100121503320932357),(762,1639370194458083372),(767,130307430383788),(771,1098979476296196244),(772,824256600089084054),(773,92365151182888),(779,572015433638223927),(781,1148544913941913775),(782,1144045712428351662),(784,572014883949436983),(786,1031444175261311109),(787,140751247114413),(790,1783483732796751938),(792,6174449684),(798,434212),(809,631416522096983577911708770449),(819,42373645526096368761749253812720402577),(822,140754200338616),(827,123155772334176),(830,3557031944),(831,1153061707440685213),(834,3020234784),(837,104465954168995),(838,125350835830825),(843,1148544913002389673),(846,8523595823),(848,3689691127350883926025),(850,8187789357),(866,1751936540138848260),(868,123155772080149),(869,6174761028),(870,8301953676907440742550),(871,1751958533056086060),(872,1823994134176776196),(873,1842008532686258180),(874,47832917008422),(875,136904298971296),(876,140204444491933),(877,1153061709118496958),(878,13429680096205456506924),(879,69826370846779),(880,663629),(881,25994340335139282386731012),(882,69825498636320),(883,3318043),(884,3350811),(886,3252517),(888,819740899591766069),(889,3350821),(891,262460819745340580137078677510),(893,8191210155471317213326),(895,1769972931565568044),(896,14646976032994075500562),(897,1013430876867526816),(899,1819512527466643500),(900,1842030525603495980),(903,1153061708783010014),(909,3911124117678197047316),(910,9002857885317668872356),(911,794704),(913,3252549),(914,72241804080033096134967464),(915,92369446215720),(916,1035953266741813289),(918,3252551),(919,3318087),(921,14942340130748496445506),(922,140204444524769),(924,102266460979345),(926,140203236565158),(927,139654822838463),(928,6510329888),(929,3318097),(930,468430992873742368),(932,9445881520548568826039),(933,633902377325937933076073472041),(934,3318111),(935,136351858475049),(937,269902968788186869195566759980),(938,4095641094161963606038),(939,3252585),(940,80273342496875),(941,756685010740740136),(944,1026900988382969956),(945,9445746394416664912029),(947,1143994578694602878),(948,139648446742549),(950,963850593599782998),(952,1148555359436914863),(953,819735405523927094),(956,1035908187637710950),(957,1008886589873487968),(960,1040449722765156487),(961,657604719426961424),(965,98530332310453589293457414),(966,1040432681274671254),(969,6752210975541687255068),(975,130857387729111),(981,1121499673590669445),(992,69825498677335),(996,1067478470509592774),(997,140202699489376),(1000,6510051376),(1004,1013406683718885509),(1005,1013423728363749521),(1008,544992186539229222),(1009,127008694264004),(1011,544996034964398118),(1013,4464575992131244785671),(1018,1031448024222597253),(1024,4563894325),(1038,1491011),(1045,2150098843603716459575852614696964),(1049,569517103277352646072343863432),(1056,828762948696924326),(1058,1148544913740587177),(1061,1116972980930379896),(1063,4361173682034490242070852326752391),(1068,12819243040),(1074,1842020080779714564),(1079,855784546662424726),(1089,1819524075560099884),(1091,9002839870919159234708),(1092,855785096552554646),(1093,6936804533563372576901),(1094,8523595838),(1095,6308945942),(1096,6383316631413488566420),(1097,827469),(1098,1148555359906357345),(1099,1103494072113733764),(1100,1144014920800567422),(1101,4095636594410358423596),(1104,105007051751446),(1105,47832447057940),(1108,393245),(1110,10134208599),(1111,1819512527802261548),(1112,6936791011218812985484),(1113,123709488226454),(1116,495453140528439366),(1117,9408695258289840373905),(1118,311992929939422362203222278210),(1119,9445881510652762488994),(1120,92369446477864),(1121,1148519072331514006),(1122,1148519072331612310),(1125,968383332164452484),(1126,1153035866635477154),(1127,122060287959175),(1130,77077802650529023699435670),(1131,8486529217774857560160),(1133,1153045214430691488),(1134,125898712326165),(1135,851279847053607069),(1136,262470492037476332793191841836),(1137,77078245372370848803291298),(1138,314468810091802611547632033836),(1139,9002857885867424587923),(1140,1117015861414002775),(1142,67102983902946036691419280),(1145,105015844151461),(1146,118761685926023),(1147,1071983718196240553),(1149,140754199945385),(1150,5839028244),(1151,1013428677844189334),(1152,69825498669118),(1154,37387422310420),(1156,1144045712428294318),(1158,436896996302069777),(1160,1153045214162182304),(1161,101166009729078),(1162,1153052361793077452),(1163,5839044630),(1164,32989040254996),(1165,454896551270359060),(1166,8523579452),(1167,69822679760934),(1170,9445881505701738938530),(1172,274854729019115366590001463342),(1174,69825297047590),(1175,140754199961781),(1176,55529028624425),(1177,17614360195764021198591594200123359236),(1180,1121496924677243028),(1182,968375087236694163),(1183,69822679744544),(1184,4058752127206357917734),(1185,34088551882790),(1186,8449437548707872874653),(1187,140202833838225),(1188,4685941425713019543593),(1189,463918594066391081),(1190,314470321470415540720478142508),(1191,53330340814865),(1192,1121515616441466934),(1193,140754200338657),(1194,77380661294716892325626013),(1195,3837377660034230853670),(1196,69825297080375),(1197,12080873493),(1198,6644334612),(1200,9003029041897000100018),(1201,6510329948),(1202,794718),(1203,1826913),(1204,450613),(1207,130855843790957),(1210,463926289976598566),(1211,1148555905367113890),(1212,140204444524760),(1214,120411020517526),(1215,91813382119446),(1216,10133700616),(1217,15905800284),(1218,837764099563708551),(1219,9003042556540749824092),(1220,1787965337157812228),(1221,753717),(1222,391851654179504150),(1223,1121526064957112516),(1226,9445881514500113580177),(1227,136349911867512),(1228,572010485164728352),(1229,10133700628),(1230,8187953229),(1231,486439340982190102),(1232,125909249466501),(1233,9999974468),(1234,9002857885867559002276),(1235,8188166197),(1236,8523413684433464918167),(1237,3691421732),(1238,8301958157414907936913),(1239,98967321542696),(1240,794677),(1241,1783483730447679532),(1242,7248510996),(1243,7248511027),(1245,6174695484),(1246,6174572604),(1249,9002839869819446468756),(1250,3557179428),(1251,71333560125763489279221905),(1252,1121499673590669476),(1253,9224227824150620029085),(1255,69825297104947),(1256,8412724196295184293984),(1257,981902929958592674),(1260,53332622442525),(1261,1148555359906676919),(1262,2287666511357753499685),(1263,5839044663),(1264,1148555359906652350),(1265,140203706245310),(1266,8188076061),(1267,122602056810528),(1268,30239321489415),(1269,62870636653085369849487502),(1270,50581561843732),(1272,130855843242033),(1273,468430992672546863),(1275,68914527372429977790414868),(1276,9371909852130196578344),(1277,7748456756011550802067),(1278,140203706269883),(1279,30239724142614),(1280,8188076092),(1281,4026867729),(1282,73751522481490385890934932),(1283,53330475032593),(1284,8523595831),(1285,69825498636343),(1286,9445746397715198877729),(1287,6778429481),(1289,8187772957),(1292,140753461944496),(1293,100066027552789),(1294,712733),(1295,1031427681043259561),(1296,936844940499099784),(1297,4026769428),(1300,4464575966839121977352),(1301,972895730301067411),(1302,1035950524204638342),(1303,1153061709118447806),(1312,1040432681274720431),(1313,846777897163235461),(1315,1148544913472413864),(1317,1022420481855627428),(1318,1022418282630906004),(1320,9408852906269715513494),(1321,6789226075723526119559),(1322,8523224525002509566087),(1323,164714279950016639465063052577125869699076),(1325,62870636630565721706995752),(1326,140753327890608),(1327,7248248861),(1328,8449437547608159715461),(1330,828762948898250902),(1331,4058752127208975163439),(1333,1153061706232332450),(1334,9408654726442077364369),(1335,8301827554674377588872),(1336,66497856797758229383905413),(1338,1071978770998018193),(1340,6494006103054195196039),(1341,10470203527),(1343,134155788370125),(1346,8523726910),(1348,100066027610166),(1349,9445881505702812680354),(1350,126454307012669),(1351,9261364533069014925476),(1352,53881573171255),(1353,125355601207437),(1354,16711950520),(1355,15503999183),(1358,752158315597078564),(1359,1787965339640979460),(1360,4058752127208773836841),(1361,1148544913673683120),(1362,495452590638030889),(1364,3732416505116073471292965654962212),(1365,1148554810553540792),(1366,118209647976595),(1367,855784546460942375),(1368,999917878961954951),(1371,855785096552431751),(1372,4161200147),(1373,123155772080161),(1374,6510305348),(1375,69825498669088),(1376,4501460462632102674469),(1377,391851654649405462),(1378,314473646016437503046470615084),(1379,140200551743650),(1380,67102135271651103980306574),(1382,3837386691973973729321),(1385,1117015317564457080),(1386,62870636635070971340005509),(1387,69822679752751),(1388,999917878962176023),(1389,8523726942),(1390,7674638256169058181253),(1392,69826371133527),(1393,125907840303268),(1394,968383331761438748),(1395,6510215200),(1397,876636),(1398,140752857964720),(1402,753723),(1403,74961075454361527884324984),(1404,1117010915222388856),(1405,69827176046639),(1406,981897982156013608),(1409,1148555359436914878),(1410,32039854998555396720312336),(1411,2751627281),(1412,140203035205839),(1413,224854557237254),(1414,102266461036706),(1416,77379960255384546129690686),(1418,6174416941),(1419,1013431426018992285),(1420,6980149325),(1422,2751725573),(1424,1819512527466668073),(1425,1040432131183337622),(1426,3837386691975785865248),(1427,6510190624),(1428,486445941273698372),(1429,1040450275608494216),(1431,8523595835),(1432,53803323994527483543601180),(1434,140203236540631),(1436,108864805675144),(1437,572024229395554336),(1438,999917328870326407),(1439,8523309088),(1440,108312969494662),(1442,3959873568),(1443,468430989786751023),(1444,468429889805295621),(1445,140203236311206),(1446,139648446742615),(1447,968378385771675814),(1449,140753462198417),(1450,572024229395554366),(1451,9445881521098122952866),(1452,564563529583912254038936363153),(1453,932341890627543180),(1454,140754602934447),(1455,51682885427238),(1456,15503483006),(1457,9408839381174900383916),(1459,468430992873914404),(1460,69822209974304),(1461,127008761110703),(1462,1148548762098712766),(1464,6174761020),(1465,463926292258414633),(1466,55531511849020),(1468,1148544913472413846),(1469,468400752277372945),(1470,136354073288824),(1471,8486529194685113376822),(1472,549496885678407762),(1474,123709488226487),(1475,136904298463327),(1477,9445881514501657575622),(1479,1130507972356915350),(1480,122408425186410819356295234),(1481,119688342092277903713206338),(1482,15503843494),(1484,1116992771199844439),(1485,15504023759),(1486,1148536114828992693),(1487,53331481591825),(1488,1098981675520778292),(1490,4161085457),(1492,8523395679381877997718),(1496,4161011741),(1498,118761014304901),(1499,7248552027),(1501,936844940499099788),(1502,118761685926095),(1503,118761216065669),(1505,972895730971844743),(1507,1026939476256587974),(1511,14966071328),(1512,140754603163823),(1516,98531513050719486512644174),(1518,572010483016982557),(1520,62870636653085369849487496),(1521,4021840609817492029444),(1525,140204444647608),(1527,10940022805),(1528,6457112614906776092808),(1530,6678478045741919027240),(1531,69520245219352135872135336),(1532,92369446043669),(1535,1035925232349929606),(1536,8449437547608159789189),(1537,53332421566496),(1538,6174384160),(1539,1035953269896061033),(1540,1153045214564901024),(1541,1116968032187777040),(1542,8486511172590022500448),(1544,68010268698603397403926685),(1546,1946337300),(1547,140203236565207),(1548,463901001746030614),(1549,6509797398),(1550,1040413),(1551,794691),(1553,9187491980684071469263),(1554,77380661308244735987212496),(1555,59243416400319521383055493),(1556,1153045214564942039),(1557,1022421581367271574),(1559,9371981942711529709673),(1561,140203236540623),(1562,1153061709118496990),(1565,441397847553171511),(1568,1153061707440578750),(1569,1153061708313141438),(1570,140754602811582),(1571,544988887400505399),(1572,1013431976714764445),(1573,1013430876934693021),(1578,972895731106570390),(1579,8412417925680926089244),(1580,123153825849411),(1583,6510313552),(1584,34087612186641),(1585,140204444524728),(1588,140754200338648),(1589,69827176546359),(1590,140204444647649),(1591,9445881507353825247377),(1592,999917878962176135),(1593,1035953269560516713),(1595,136905574064343),(1596,124809201172684),(1597,69822679760918),(1598,69824827285557),(1599,1008906931979452512),(1601,4161241117),(1604,118761685901447),(1605,507933),(1606,15101255815),(1607,8302034751047588905117),(1609,1153045214564941984),(1610,105015642783906),(1611,47830903455763),(1612,8523374642),(1613,130857387614374),(1615,8302034751047790600349),(1616,7248511029),(1617,14905541226988136923168),(1619,7563957791726800871560),(1622,53330475188253),(1623,101167352012950),(1624,130857387704455),(1625,69822142816288),(1628,1148518522240155798),(1629,47834259382294),(1631,1148519072331612326),(1635,8449437548707872800916),(1636,7674566190327542120583),(1637,468430990323638319),(1638,8818579613909079687364),(1639,53330475081745),(1641,8522967767039405907990),(1642,727940178971584252433408524294),(1646,6510116924),(1647,127002116546615),(1650,6510272532),(1654,69825498636310),(1657,8523620439),(1658,999917328870719671),(1659,77380661366784932395278498),(1660,14905446623357140467741),(1661,1564701),(1662,828762948495523990),(1664,1013431976379072662),(1665,6510067760),(1666,127008962699430),(1667,468430988847120391),(1672,5839044627),(1674,33539064520742),(1677,69827176489007),(1678,855784546461073543),(1680,14631444613),(1682,1040435979809603719),(1683,47832447107091),(1684,1040435979809628329),(1685,14315123789751604518916),(1687,32038674262801896899411984),(1689,9445746397714998100125),(1690,9445881507354093674656),(1691,8188035117),(1693,1144014372185038888),(1694,69826370789398),(1695,1148541614467727558),(1696,1103503968993730758),(1700,130855843766437),(1702,1008926177124515936),(1703,262470492037476332790507159556),(1704,14905446626106859135008),(1706,999917878961954963),(1708,1648378493358686257),(1711,47832917008437),(1712,631418941572030871145016434838),(1713,12818587696),(1715,136904567349432),(1717,7342659925882862485639),(1718,1013428127551381666),(1722,6308945990),(1723,47833453936695),(1724,4161183792),(1725,140203236532407),(1729,32040113279987428408877073),(1733,6174572597),(1734,779210706197250184),(1737,745532),(1738,262471096943117010574292566062),(1739,999917878962077875),(1741,14966317166),(1743,125907235151892),(1746,15503482966),(1749,2150170653798176453410861072367660),(1750,6174507028),(1751,69826370822199),(1752,1148536114761842854),(1753,968375087236669494),(1755,67103315912816914985099409),(1758,222655533981702),(1760,127008962420909),(1762,1144032512986611838),(1764,12396648917279309037584),(1765,1013430327178879126),(1776,140204444647639),(1780,1148555359436914871),(1785,32040223982983064284962894),(1788,1153061707440652433),(1793,34088954470432),(1794,262463237892195274617109348374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde413181e70da9 0x1a0435d86b516ae 0x1fc46768b45100a 0x26bc26786610986) (w 0x1ffc3f98afd0bd2 0x1fdc01f87fd0f7e 0x12042348c448987 0x11a63df86130d76)) (q (w 0x130c23489f90abd 0xfb44b38507031a 0x3112021c4c90086 0x1eac00343ed8d76) (w 0x12063248a8e88d3 0x27aa261c3950b1d 0xdcc00344c9813e 0x7360e6800686e7))) (q (q (w 0x1a0e0c1c1000d 0xc0400342fd85fa 0xc1618280068603 0x1a267c889000d) (w 0xcac00342ff85fe 0xc0e18180068657 0x1a17dc2fb000d 0x222c00344d59162)) (q (w 0x17a644b80068b17 0x1a07cc0f9000d 0xbd400340f781ee 0x18ae330800685eb) (w 0x1a320c663000d 0x71c00342f385e6 0xca61948006838f 0x1a16cc2d9000d)))) (q (q (q (w 0xdc400342db85b6 0x7260e4800686e3 0x1a0e7c1cf000d 0xb9419b41d383a6) (w 0xcce1728332866f 0x1a0eac2e503a9 0x23ec00342f185e2 0x198e4d280068cc3)) (q (w 0x1a334c9c9000d 0x237c003466b910e 0x1a2649c80068d0f 0x1a34fc92f000d) (w 0x270c00346ad9486 0x1b1e50280068d5f 0x1a377ca65000d 0x292c00346f994c2))) (q (q (w 0x1c1652680068dfb 0x1a388caad000d 0x2e74003471392aa 0x1c5e5fa80068e2b) (w 0x1a38cc945000d 0x331c00347219802 0x1cde53680068e63 0x1a38ec71d000d)) (q (w 0xb9414a473b90de 0x1d765b18006852b 0x1a172c2e512b5 0xddc003404f809e) (w 0x58e0b1800686ef 0x1a3afca1f000d 0x83400346078c0e 0x1dbe4738006841b))))) (q (q (q (q (w 0x1a3bbc9a1000d 0x21c003477d9a52 0x36e06d8006810f 0x1a074c0e9000d) (w 0x35c00341db83b6 0x9ee13d800681af 0x1a2f1c5e3000d 0x3ec00345d98bb2)) (q (w 0x17062e0800681f7 0x1a3c3cdc1000d 0x199c00346538ca6 0x17b608285ec800f) (w 0x223212dc57b04b5 0x8c633a86a70462 0xbba333ca9f0255 0x11321bac0f506ea))) (q (q (w 0x1db23ccc0910792 0x1b423d2c1170222 0x137c59547ab8202 0xb6c1b883028f6f) (w 0x1f0e29f8c088f7b 0x124a382c7050b45 0xe5c343449386be 0x14541ef4007800e)) (q (w 0x372c00a43978a72 0x137c3fa803501ce 0x1f160c98d3287bf 0x1f1e18686431599) (w 0x95a3e6c62b18ed 0x13f40ca425784d2 0x1f3e06b85c684d3 0x1ee23e3c1e10f8d)))) (q (q (q (w 0x159426e47d589f6 0x10ec2fa456589b2 0x10ee1b28695134e 0x87a3eec3551589) (w 0x2f8c116421f80da 0x237466e47e5881a 0x1fb6283863106ca 0x15c62b880b90c6d)) (q (w 0x18de2c7861f13c1 0x100c02c8057064d 0x27f4054826080af 0x2a6309855508ea) (w 0x1682031c0631ad5 0x1ae23f7c5f9039e 0x15545b6461f8c3e 0x104620885a08aab))) (q (q (w 0x201e516861316d9 0xfc202bc06300ad 0x1cf443c4063900e 0x13da403c1d903c2) (w 0x13b43c2480986ca 0x202e3df826304d6 0x16b626085ad08cd 0x2b84406c0010ff1)) (q (w 0x1a8c2d68d74901f 0x149c40645ad901e 0xe9a2d6c5ad111a 0x1afc62040418082) (w 0x20360e783028d47 0x1bda407c0431005 0xd6c166405580aa 0x9ac21c862e859b)))))) (q (q (q (q (q (w 0x182c4d385f10bde 0x180c3fc86c10d3e 0x34ec1be80430c02 0x2234401867515b6) (w 0x1ffc3fb85ad0d3a 0x30a21adc69b0fe6 0x127c2b244398a82 0x1c9c215899d0d9a)) (q (w 0x17c4384891d0a1a 0x159633a87f30ffe 0x159469b880b1181 0xde433a85410872) (w 0x34ec08d837d0706 0x25943fc44398d36 0x2b6c30184390acb 0xd6e1ad857f111a))) (q (q (w 0x1e8c3938bf91445 0x16b629f8c288873 0x1a7647085f116e1 0x25943fc86bf0b59) (w 0x200a2d6c35b100a 0x16b43fb80010e6a 0xd6c40289650ff2 0x1a0425583c286b7)) (q (w 0x22c07c815e8787 0x1fdc00085648b5b 0x1592366c03f1006 0xd6c3fe86cd0196) (w 0x127c2e081a286b7 0x26a419a84dd0cb6 0x141c305864101ae 0xf9c06582a10ff2)))) (q (q (q (w 0x147c3df879f1a0a 0x32e01f857b06b6 0x131a2b2c4530a19 0xe9a093c0ef024e) (w 0x147c62444c79c06 0x14443d185070ff2 0xd6c28387f909be 0x1d1c38f852e8b83)) (q (w 0x1bfc205840d0862 0x2bd426087ff0bd6 0x1a54098826f1a36 0xd6c2bf86750b82) (w 0x2f62065c0cb0ffa 0x1a9c37f863b0e56 0x1c9c509440b8dbe 0x10fc4e945c18f46))) (q (q (w 0x168c01a84050812 0xf3425586570c9a 0x233c1dd44058f7e 0x147c3df84ad080a) (w 0x1c5c382440586b6 0x31c41e6864103a6 0x10e41ad851f080a 0x46c19a87f112d2)) (q (w 0x135c63881130eb6 0x19941ad851f080a 0x200c32f85be880b 0x1152202c0cb080a) (w 0x5063d181410a12 0x101426f871f0ff1 0x22f43f285dc887f 0x1fcc3ff8b27180a))))) (q (q (q (q (w 0x114c2ac84558afe 0x6342608023087e 0x101426f87f90196 0x11c3ad402386b6) (w 0x1c4436580e501da 0x1ffc23588bd0e36 0x156437084c10fe6 0x32c0c681410afe)) (q (w 0xd6c20284df0ff2 0x13fc28288bc808f 0x1fcc3ff80470ac6 0x1fe40c684c106b6) (w 0x8c20280cb09be 0x1fe4229871e8047 0x8c1ad840509be 0xed4370871e8047))) (q (q (w 0x1fe428384a10afe 0x149429087f70002 0x1fdc1ad80010ff2 0x1cd43fc40238046) (w 0x11e01188030086 0x10c3fc8193170d 0x17041ad80231006 0x8e02388050cea)) (q (w 0x1c1c023c6051509 0x29c03340cb9106 0x1e8c0a089d880cf 0x54c18140a7831a) (w 0xb643ad81d3008a 0x38407789fb0c82 0x10b438d40458046 0xfec0224141897e)))) (q (q (q (w 0x33d426b83f507d2 0x11ec3c240458236 0xaac0288a5b0766 0x34ec49f891f061e) (w 0x12d438880450fe2 0x191424f814101de 0x11dc28f85291be6 0x158c55f855f0fee)) (q (w 0x13f42bf87ff0f82 0x29c0c6869b0046 0x155c28c8022808b 0x13f422a855e80a3) (w 0x114c0a080ed0046 0x1ffc0c68c470abe 0x1fc4022802309fa 0x29e01184fd18be))) (q (q (w 0x1fcc22983650511 0x8c27e85630abe 0x1efc1bb4153831a 0xd6e4d183028513) (w 0xa243f781cf077e 0x143438482850d0e 0xb645938c0515ea 0x158c22981530c82)) (q (w 0x1efc3ff818d0abe 0x8c27e857f0fe6 0x29c0288045100a 0x1b044a94045901e) (w 0x1fe4000880300a3 0x145c2ae40a7808a 0x24746b68727037a 0x1efc63b8497066a))))))) (q (q (q (q (q (q (w 0x1143fc802309fa 0x54e32080a70fee 0x6f42f78bf91369 0xf340e98d6d0b42) (w 0xcd45588d550eb6 0x54c402853f01a6 0x137c01184fd0f7e 0x1143fc80a70fee)) (q (w 0x1c9c0ff40d38c82 0x145457e41538f46 0x1143fc80230a2e 0x8c27e815283ff) (w 0x137c08981e882a7 0x1143fc80a70fee 0x22cc29e8d970e42 0x145c28a81ff13a6))) (q (q (w 0x8c3df80d302a6 0x1fe405387f709be 0x13f43054045808a 0x3372011c0450046) (w 0x141c1b28ca10b6a 0x29e4c482b2808b 0x27422b87eb01ca 0x301c069c5770e8a)) (q (w 0x1ffc2a98a470ffa 0x63401187fb0fe6 0x340a0a9c0431006 0x2bd45c888830496) (w 0x2afc2b18893180a 0x1ffc0c6855f0a52 0x141c01187fb0fe6 0x2014283815283d3)))) (q (q (q (w 0xcd417f415383d2 0x247408d871706b2 0x350426d8d971316 0x1b5c27e8515006e) (w 0x150464681930e06 0x125c26f87bf100a 0x122a01bc1530ff2 0x2bf40f4c9d30c26)) (q (w 0x1afc2b485170a2a 0x137c24b80370a7e 0xde3df81530ff2 0x54e0768dbd084d) (w 0xfe20ffc68f097d 0xa2601f86c11612 0x14541fc85390ad1 0x2bf2159c4970836))) (q (q (w 0xacc3b180230512 0xfc0118471092e 0x1fdc00088030d82 0x14940854289806e) (w 0x1fc2085c109111e 0x1834339810b112a 0xe142c688050d22 0x174401788930972)) (q (w 0x141c4018467180e 0x128414487f90086 0x1fec3ff80370fee 0x212a011c4390046) (w 0xde011807d00ee 0xd8c301852d08c1 0x4740fe86088087 0xa26121856c80fb))))) (q (q (q (q (w 0x26d2159c75f0045 0x44419343358a0e 0x40408286c486c7 0xe16098882e8203) (w 0xece41180011041 0xed600a862515c5 0x8a1fdc3e71a7d 0x2bec5b44405822a)) (q (w 0x1ccc20a80410926 0x19d40c78b9f157e 0x63e11f80228083 0x8a100c99d0401) (w 0x2f841bb41c98392 0xbfa11fca210e6e 0x12213c6490caa 0x8ec011442d8baa))) (q (q (w 0x7641e98b4a8477 0x4245af84cb0873 0x10fe28f855310a2 0x98c1bf837b0451) (w 0x76405689430622 0x24640d682370056 0xb2c1b289c50666 0x2db459a402b807e)) (q (w 0x183421f8379015b 0x1dec24d8ad48453 0x1ebc3c887110f02 0xe9c641817d0312) (w 0x10fc4fe8b0d0452 0x2de2114c7d70c1a 0x183421f8c9b0b5e 0x1dec07c83028667)))) (q (q (q (w 0x195418a8cb10382 0xde45818b6d0c92 0xdac3d787110666 0x2c34015822906b2) (w 0x20d43eb886313fa 0xae411843f0c1a 0x172c1e981d91319 0xc4a114c1090b92)) (q (w 0x2db41bc8d770872 0x8a630681090452 0x208c21f802b10a2 0x37a218ac6970057) (w 0xcce01588450ca2 0xccc28f800d0995 0x169c1e9831510a2 0x183401581f911ee))) (q (q (w 0x1acc42c8a18801b 0x214400288668057 0x15ec00689d10aa6 0x19444ed803f10ce) (w 0x184464d400d8c1a 0xcce2a8838c862b 0x5e40ba809f0635 0xe3622e889a8637)) (q (w 0x18fc4e7843998d6 0x115601f8854887f 0x1a2c18f81f10d0d 0x81a230c32905b2) (w 0x36dc0bc8251013e 0x2ea128c3950aa6 0x3cc5fb40bb80fe 0xd12079c2d90532)))))) (q (q (q (q (q (w 0xe540bc873b0142 0xc1c1d78b310a8e 0x60434d817d05b2 0xd1416c8d60868b) (w 0xd1419488c4868b 0x3034002434585b2 0x944433885108cf 0xe5465c84870e76)) (q (w 0xd143d787d70f22 0x6340c4817d05b2 0x28405d42518302 0x22c08b8bff040e) (w 0x119c43340bb98fe 0xb6405d831f0656 0x2ee08d8851072a 0x2ec19484610b15))) (q (q (w 0x1ebc3c88c7f072a 0x28bc324871c8177 0x7c41bb86bf0382 0xca4230868b063e) (w 0x2bda1a2c39505b2 0x1c9439b80010656 0x251c24e8c43162e 0x1e0c3b686bf0d46)) (q (w 0xd161a2839505b2 0x1a8c3e2858f0029 0x4441a285470d7e 0x2ec1ca811b022e) (w 0x6240c6818104a2 0xcac555434582fa 0xd1408d87d50c56 0x6340c082510176)))) (q (q (q (w 0x35ec05dc17d0312 0x21444e8800484a3 0x35c01f818d10ce 0x9441ca877d0236) (w 0x63455d43458176 0x119e05d8d7b08c3 0x16b40e6844108fd 0x353426a877b01f2)) (q (w 0x6343c88451011e 0x69c1bb86870312 0x34945918cb90b86 0xb642338251072a) (w 0x2ee05d834502fa 0x7363c780010f35 0x1e92128c62b0cd5 0x43b643458002))) (q (q (w 0x1ab40b3815488a3 0x2eec34341558116 0x22c64a84cf02aa 0x59e3e980f9060a) (w 0x1db4233c0591991 0x3254343808f02c6 0x1e9426783230dde 0xb6400087d302ce)) (q (w 0x19940be81cd0932 0x165c68041678312 0x32bc2678c95060a 0x59c08d85410e22) (w 0x6343c8416785b2 0x1dec161884e88d7 0x3254182808f031a 0x46c3888caf099e))))) (q (q (q (q (w 0x624235817d05b2 0x2954606447182ce 0x58c3bd8005063a 0x1bbc64a8687060a) (w 0xc763eb82d9099e 0x235c4e883d3010d 0x3e437c8005122e 0xb6418e80ff18fe)) (q (w 0x11ac238818d10a2 0x29e2043c1670312 0x23c3bd866911e6 0xe2c07c80f70d0e) (w 0x94419186ef192a 0xb643eb8867090e 0x11ac043817d031a 0x2fc418f41678312))) (q (q (w 0x22c64a8687006a 0x3e435782ff0602 0x1f5c4338c7f0c56 0x6242358167031a) (w 0xd6043817d05b2 0xc605084990061 0xa5c0188a9503d5 0x59e16c8391063e)) (q (w 0x2fda0aac0f902a9 0x18ac11a865d0e7e 0x10941dd83bd007e 0xb64343815503d6) (w 0x1fa20aac111022e 0x5f40b38155152a 0x55601a80870176 0x59e0c48a950f35)))) (q (q (q (w 0x55601a808702aa 0x59e01a808702cd 0x19b41038a9308cd 0x19a424e86c1046a) (w 0x32bc19186ef0d0e 0x5f416c803f0c56 0x8d60b38155006a 0x150c11280911991)) (q (w 0x27c0d08c9509da 0x212a18ec49d0fd2 0x3254343830502c6 0x1fa418e84cf0722) (w 0xd40aa8167046a 0x13ea01ac17d010e 0x5c0a181730a82 0x26a043c09f022e))) (q (q (w 0xb64043841b14a6 0x126404f8117001e 0x11840be8181075e 0x29ec1284087806a) (w 0xd408b8087026a 0x13ea043c117099e 0x60423084cf0236 0x5fc103409b806a)) (q (w 0x18144b782888287 0x13c15f87b30932 0x2234300845d0286 0x15042f18675150a) (w 0xe441bc87b50f52 0x46c3d08c9504c6 0xebc3dd809b09f6 0xd423080bb0302)))))))) (q (q (q (q (q (q (q (w 0xcc537404f810e 0x32543638273011a 0x1e8416c829901e6 0xc8c37782068067) (w 0xfc019408d85b2 0xfc04687930c56 0x4d40c083af022a 0xd42308087009e)) (q (w 0x9a448e403382fa 0x14ba027c3af006b 0x180c14485eb081a 0x1a9c446874d0c0a) (w 0xd7c1b4839d0196 0x6043da87a9009e 0x1c02027c4c10cea 0x13bc4d9864701ca))) (q (q (w 0x223411886050946 0x19d41af839d0d4e 0x15dc44980ab006a 0x1ed43d483af009e) (w 0xd626086750302 0x2b940ca84df0869 0x127401a87b301ae 0xebc230818d060e)) (q (w 0x13ec0c080bb0f76 0xcac09a818108c2 0x55c26b40358066 0x22cc26f8c8f12fa) (w 0x1772027c541191a 0x1c440274087877e 0x13e0be80350236 0xc6c27683730b59)))) (q (q (q (w 0x16b4233884a811b 0x8940488bbb0d0e 0xc9c3ed80b3011a 0x56a046c49d05b2) (w 0x6845ad816b0166 0x3254343808f0586 0x23204dc49d0722 0x23604d85ad03d6)) (q (w 0x28416b80910449 0x32e24e8687029e 0x28c0f586fb0841 0x145c05982250fb6) (w 0x3dc0ac40f3893a 0x3cc0468143826e 0x2363cd809b0196 0x11441a2809f02e1))) (q (q (w 0x2fa04dc1430b5a 0x6a05fc451029a 0x1144065c1170fb6 0x1ce405f815f0122) (w 0x127404d813b0272 0x56a04dc1430b5a 0x23c161815f017e 0x16b40a1809b192a)) (q (w 0xeec32e409b893a 0x6c63c834d003e 0xc42a2853b0122 0xaf40a780a105ae) (w 0xbcc1b98687192a 0x5ca018c49d05b2 0xee205fc177062e 0x4dc09c80cb0842))))) (q (q (q (q (w 0x2c40d080bf192a 0x180428f850b0146 0x1a541ce8a85111a 0x145428b84cd0cea) (w 0x1274018809b09fa 0xcac01a8189011a 0x2ec027817d0066 0x624019832b039a)) (q (w 0x134c3f44031809e 0xcc195804f0062 0x2d42f78b528063 0x2b6c4468601073a) (w 0x21a40c4846b0d86 0xcc19580310176 0x4ec6a6404f831a 0x2c4417a8891092a))) (q (q (w 0x4c41ce85ef0506 0x2d6c1b98675123a 0x2360be82c3011e 0x27c00d84950341) (w 0x16b40ad877b0276 0xb0c5ad808d09fa 0x1c446db8373011e 0x13c28f86c30fae)) (q (w 0x5f401a818908d6 0xcac01880bb10d2 0x214201ac18d0066 0xc44338035000a) (w 0xd60c680330656 0xd44e880d71819 0xca40c6803110ce 0x14ba018c0330656)))) (q (q (q (w 0x14f4214403389de 0x22cc2bc40358a6e 0xd4c45c404f89be 0x19d459f87dd129a) (w 0x15ac35f817d0ece 0x9b42ee85411852 0xeb43ac8b670b26 0x125c26f8557077e)) (q (w 0x110421587610aee 0x3694639877907a2 0x1872046c3b70982 0x1b0412685690a7e) (w 0x105c220808d0fd2 0x13046d2825907a2 0x23624b84df076e 0x13c0be8bef1335))) (q (q (w 0x13e35f87c306a2 0x262c2f785e90b3d 0x64c010409b8262 0x26c27e85110ad6) (w 0xf2401a804f0ece 0xef426f8497011a 0x309201ac3b71682 0x1443f4404f8d7e)) (q (w 0xedc01a876d0002 0xb1c05c8406811b 0x45431c83f10ae6 0x139420b84410886) (w 0x1b0404683d1092e 0x1db400087e9007e 0xedc12c8253006a 0x8c5528772806b)))))) (q (q (q (q (q (w 0x18044d886610d3e 0x1de401a877b0c5e 0x76c011408d807e 0x149c3b6868d0137) (w 0x1d9c28389b10abe 0x1dec0c6808d0d76 0x110c2468761006a 0x13e42e3408d87a2)) (q (w 0x1fac0a983888163 0x9b42bb818d164a 0x2d9c59480b10846 0x1d646d2877918e6) (w 0x1d841db83bf075a 0xd43bd808d1096 0x1dec1df8226811b 0x31ca046c08d006a))) (q (q (w 0xd641ad40b19b4a 0x337205dc9bd0173 0x362c05cc5070172 0x190205fc1a90a0e) (w 0x2d041df80bf0846 0xedc04680350ef6 0x23629f81ee806b 0xcca065c11b0f49)) (q (w 0x62423540f38a82 0x53635f8d34822b 0x10820a9cb170481 0x177c2f541558026) (w 0x58e340863682af 0x24a20b3c60514cd 0x177c3a9416b8bc2 0x5de00e865282e7)))) (q (q (q (w 0x1a0bfc6750375 0x12742b840078322 0x10e1ea8042832b 0x8a0d4c5770fd5) (w 0xb0401141bb857e 0x70e0e1802283b7 0x8a0e0c1c10045 0xb1401141ef865a)) (q (w 0x90615d8022846b 0x8a128c2b90045 0x1dc01140838106 0x1ee03d802280ef) (w 0x8a0e3c1c70045 0x7c401142538652 0x7ce0f9802283e3 0x8a0fac1f50045))) (q (q (w 0x7e401141fb83f6 0x72e0e5802283f3 0x8a040c0810045 0x7dc01142238446) (w 0x966164802283ef 0x8a11bc2370045 0x8e4011423d847a 0x80e10582028047)) (q (w 0x75a103c20b040d 0x82c0ea41d78416 0x8e610582c683ab 0xcda042c20b0109) (w 0x82c19842838416 0xea470283a68417 0x80c6cd8cf48513 0x17243b386010542))))) (q (q (q (q (w 0xef4150c55b0b9a 0x3ca15cc3bb0772 0xee467a851f12ca 0x55a15dc4190776) (w 0x2804149869104de 0x22340ef89590a0e 0x19d428f80f315b6 0x5cc063899c8527)) (q (w 0x1074291869104de 0x19d42bf85071402 0x83e26f820e818f 0x78414980c71411) (w 0x15fc1d682bb0ee6 0x83c6a682b90ef2 0x107c21280350772 0x17bc4db40c78832))) (q (q (w 0x78432083110b3a 0x33d407f87731832 0x31c3b3855309ba 0x1de41078d4d0a0e) (w 0xee401a83bd0572 0x107c21284190776 0x19040e485a2818f 0xef401a87ed04df)) (q (w 0xae64b487728527 0x9bc14980f319ea 0xee401a83bd018e 0x1dea063c4190776) (w 0xa4c1dc8035041e 0x1754150877881e7 0xee41de80c701e6 0x18a420040c78776)))) (q (q (q (w 0x212c4c784e318d2 0xee401a83bd018e 0x168c13e81d4818f 0x1372079c65f131e) (w 0x147c1dc83bb1302 0x11dc20180690e82 0x10941078d4d0ac6 0xd41dc8419083e)) (q (w 0xa4e0418b3884fb 0x1e0c0c5850704f9 0xd41078d4d0526 0x107c21284190772) (w 0x80e14e8202841f 0x9f62ad81310ecd 0xb2c3b982831b65 0x31c079836505d6))) (q (q (w 0xef401a8a0f0ec2 0x3bc6cf40f381de 0x2c41074293806a 0xee42e440b18982) (w 0x1d9c1de860d16c2 0x16440ff8800853b 0x2d2093c0ef024e 0x1d9c33a81310466)) (q (w 0xcd43bd820f06a2 0x16541b785930042 0x3bc058845f024e 0x49e149876101e6) (w 0x138433881ef0571 0x3cc4d8877b0d82 0x328a079c1271096 0x1d9a093c18904d6))))))) (q (q (q (q (q (q (w 0x6241c0878309a2 0x1db407788a31abe 0x7fe4d8877b01e6 0x7fc3b981ef1529) (w 0x1dea0ffc9b10ef6 0x3cc3b680011362 0x65651681948467 0x13942048ccd0802)) (q (w 0x1dec3c186c1092e 0xfc0ff89b1160e 0x3cc07782331096 0x65404241ff806a) (w 0x9642048ccd0802 0xd454a849709ca 0x1304360803f03fe 0x2fac3728766810b))) (q (q (w 0x6340ff862b0656 0xa8a0cac0850ef6 0x964119c18d168a 0x1dcc505876717d6) (w 0xeb4042877b032a 0x212c0ff862b0eb2 0x1db40ff809a810b 0x168a04dc84b010a)) (q (w 0xef401a80c7034a 0x1db40ff884b0c56 0x1f343bd4195810a 0x1db404d81950b8e) (w 0x2160ff884b010a 0xee40a985411821 0x23fc26f8dcb1166 0x3fc09780eb0042)))) (q (q (q (w 0x34ba010c4df025a 0xd4123409b95f6 0x1022010c02100d2 0x1afc3b3803d0106) (w 0x1f8c26f8c090ef2 0xc43b9817d006a 0x1e0c24e808503fe 0x8601085410312)) (q (w 0xc4c168828f087d 0x79406e403d861e 0x244a06ec56308a6 0xc1c260820f0196) (w 0x3841ac8dac81d7 0x190406386071742 0x141c26080eb0b8e 0x3ae010877b03fe))) (q (q (w 0x16942f781ab0669 0x190406381a5017e 0xd407582530b8e 0x1dec26081ff077a) (w 0x19943a740bf8042 0x22f2075c085017e 0x29a0cacbb70262 0xa72053c1a90e8a)) (q (w 0x39405387790c2e 0x2c404e818d08ae 0xeb4075826f0ec2 0x141c1de80350eb2) (w 0x1dec05f877303fe 0x29a05fc0850042 0x1e0c0c5845701ca 0x69c11d87790106))))) (q (q (q (q (w 0x2741078da5034a 0xeb43b085c70162 0x7fc28384c10eb2 0x2fc04280210ef6) (w 0x63406e855e8163 0x19040638ba106b2 0x1dec28380bf0162 0x2c60ff83ad0042)) (q (w 0x17bc3bc83b904f9 0x168c2ce85d5034a 0xef401a864104de 0x1dec283800503fe) (w 0x2c43b680850002 0x1de4679829c806b 0x1dec01a87610ba2 0x1db404280050002))) (q (q (w 0x2ac01e40358162 0xf633a838118d6 0x22c11a819714dd 0xe5423788ec8117) (w 0x1b42058c11b1972 0x135a05fcdbd08e6 0x2b4c063c4dd07ea 0xf3457c85a10792)) (q (w 0x90413040eb8b42 0x141c65041a583b6 0xb9c0be8c08834f 0x31dc3158a090a3e) (w 0x138425741ab8d82 0x7fe04f820683cb 0x2c2123c0b510b9 0x69431940b18aa6)))) (q (q (q (w 0x35342a784da84fb 0xa4e22587d713a6 0x217a150c3791605 0xfc43385d70ab6) (w 0xfac0fd85ce8547 0x136c089877a8573 0x7bc3374113919e 0x32540b781a08577)) (q (w 0xc8c152823c82df 0x76c0c742a5864a 0xb840fb8084857f 0x212160c8c51186) (w 0x5e409b8139130a 0xac4554408582ea 0x1cc2162c263035e 0x7e411e42c78392))) (q (q (w 0x30cc4f18d4c847b 0x21842bd860d01ce 0x175c2ea81ad10be 0x972164c21d042e) (w 0x9761588b21115e 0x7640f0873d10c1 0x31fc64a84ce85af 0xb9e3eb81c70382)) (q (w 0x7dc03d82a50475 0xc7c1398236854b 0x11e1c1804685e7 0x22e456d89f31b55) (w 0x19d42bb894d0d4e 0x70e0e1802285eb 0x63a15cc60d0571 0x7cc02c82610382)))))) (q (q (q (q (q (w 0x3660fa80d880b3 0x18e20f9c1e11281 0x1682187c5f903b6 0x9dc00443118392) (w 0xc5e30680099546 0x17f40e883cf0901 0x16602c823683a3 0x7c00d80150069)) (q (w 0x6e05081fe802b 0x94c0fb811d0bc5 0x4760028820803f 0x520ffc2530e29) (w 0xfca18dc46f0b86 0x8b407280ed014e 0x2b1c30f43298bba 0xc443f786510372))) (q (q (w 0x26da188c55304de 0xabc143830d08fa 0x1434384837f0752 0x2c9c602856308a6) (w 0x2bac57a8c1f0abe 0x79c18942878a0e 0x163c00a41e78242 0xcb635f86a3055f)) (q (w 0xcc63d38a891445 0x1112199c0a30029 0x6401043358c26 0x179a010c01d0026) (w 0x2414287826d0b22 0x262c404837505de 0x1c0a19bc0ef06ca 0x55c4044345892e)))) (q (q (q (w 0x141c06e434d859a 0x1fb443543518e82 0xf346134375808a 0xbac665824e8713) (w 0xdac12442cd859a 0x22f21d6c7af0493 0x1b8460281410652 0x317c0c6874108a6)) (q (w 0x207441183298a0e 0xafa1d7c005018a 0x7fc1d742bf8382 0x209a1d7c3370d36) (w 0xebe19b83af03fe 0x1ddc01a8119018d 0x196432d82dd04de 0x2a607480a8818f))) (q (q (w 0x45424d8083047d 0x1f92137c17d08c2 0x22f40a085dd005a 0x1d045938c0508a6) (w 0x1a6c0c6802d8e3e 0x2bac183881d000a 0x25406d43b78a0e 0x100c46589d3038e)) (q (w 0x1ec0408034812b 0x2a34388809500f7 0x177405383bf0fbe 0x37445e80e509d2) (w 0x27422b847708a6 0x224c0c6871f0e82 0x1a6c2838aeb076e 0x256183881d000a))))) (q (q (q (q (w 0x12c432b80a91a99 0x44c08c83fd09ba 0x1ebc38888cb041e 0xefc1e680bb0a22) (w 0x39c2a98311018e 0x2a63eb81c90c82 0x4a415b806f153d 0x1b3c6de870b025e)) (q (w 0xdec12b87071366 0xc1c40e83a70756 0xa40138b668177 0x36f40978129153e) (w 0xda41af87071366 0x20743a281a90176 0x9bc05dc577060e 0x1f5c43080a910be))) (q (q (w 0xebc19b809510c6 0x31c1df80b8812b 0x2e60e486410622 0x215c418832910a1) (w 0x1434d809510aa 0xefc32c835a812b 0x31e32085a10b3e 0x31a06dca1b0661)) (q (w 0x7a400a41138bde 0x137c01085170a2a 0x7a629f86bf1852 0x2ec0dc830f0f61) (w 0x36c57582490f66 0x13f40be81e903fe 0x125c35f8c290f86 0x25419b853f0042)))) (q (q (q (w 0x1f541158a5e8043 0x7c434340bb8cca 0xb640e482b305e6 0x184c13b40db84a6) (w 0x1f142c48377002a 0x125c269854716ba 0x9243ea420f8d7e 0x199404a8021041e)) (q (w 0x2e40544021866e 0x141c01640958aa6 0x235c436818d005b 0x256260869b012a) (w 0x22f40ca858d0bb9 0x141c2af871f08a6 0x224c46b8875031a 0x207404a857f0ba2))) (q (q (w 0x840ff84c10d36 0x6401a4095866e 0x63a009c01d0026 0xeac09782ab00d2) (w 0xb1c1ac80e10033 0x7612981c90566 0x68a04ac0130129 0x25f2054c5071376)) (q (w 0x189c28d832d02ca 0x30a43e181b903b6 0x14fc00986bf03d2 0x311a04ac09509be) (w 0x218442a80b98a0e 0x26f41df8410832b 0x83e288836b03ff 0x42a12bc5d110a5))))))))) (q (q (q (q (q (q (q (q (w 0x95c42a410b805e 0x95e46b8b7f0216 0xbc3a084531be5 0x141c0c6871f0942) (w 0x9be41488231042 0x14c2143c18d050d 0xf6c1ea8b0b0ea2 0x6744ef8075005e)) (q (w 0x654143886310a2 0x207412b857f04de 0x272c47141958d36 0x109c17d81c10672) (w 0x114c1ac814101c2 0x1d04573851f01ba 0x235c2838c1f15d6 0xb64129803101b6))) (q (q (w 0x4c0108337032a 0x1b2403a40db812a 0x9bc143886310a2 0x1d612b881d0afe) (w 0x2a3200ec0310039 0x1d0406e836b18ae 0x7446b8507183e 0xcdc06d80750062)) (q (w 0x7fa00ec0950042 0xddc3ea822b0a22 0xc3c073808d16ba 0x214c24b86bf0392) (w 0x7400085870ba2 0x19940108013012a 0xd64089401d866e 0x12b403083ba8043)))) (q (q (q (w 0xf9c1fd8a5108da 0x52030c4df06ae 0xbcc33140758922 0x172c14e864b038e) (w 0x94c0fc893d003e 0xa64106408d85b2 0x3e4106409585fe 0x1a1c04a82230606)) (q (w 0x2c0c1bc8c8b0f4e 0x192c32c87410a3e 0x326c59a81f50ca2 0x234411818d0572) (w 0x74009869b0c1a 0xb6c17e408d866e 0x22bc05783a8812b 0x11e420a8733045e))) (q (q (w 0x2be0c68307103a 0x64404781bb0185 0x2be23d80ae8187 0x36e06c86510ee1) (w 0x90468189770541 0x17bc31982ab03b6 0x147c22988bd045a 0x1c7c2af8b2708ee)) (q (w 0xc1c40e869b031a 0x3762838aeb0c1a 0x2de45b680ff1141 0x326c59a81d90aa6) (w 0x23600e808d0c1a 0x94c089c1f9197d 0x2dc14e419585b2 0x96c06c8c3304c2))))) (q (q (q (q (w 0x1e1c0e486410442 0x2de15c869b0af6 0x92c3398d631605 0x224c5c0851f06be) (w 0x2b9c3a0835108a6 0x2dc412802f031a 0x47441488210942 0x740098195103a)) (q (w 0x366283808d066e 0x4c06c810b01b9 0x147c11440d9803a 0x21440ca8823033a) (w 0xcdc00e808d01b2 0x1dc08c839e811b 0x2da03bc3ef03f6 0x56c05d40b78026))) (q (q (w 0x17bc000802b02fa 0xd2c35f84910c5e 0x111c36d8281069e 0x9dc18b862f034a) (w 0x2c2400a84911432 0x7b435f8061016e 0xcdc00e80130c1a 0x694232401d811a)) (q (w 0x151c4fe88bf1716 0xae35f81ed0c1a 0x2802046c0a1040d 0xc0a050c3610cf2) (w 0x203205bc0f914e2 0x258206cc64106e6 0x1fc1c440dd85b6 0x1bac0ee411983a6)))) (q (q (q (w 0x4061a381010246 0x1a046c08d02e1 0x12f2003c54d0276 0x305c42f4123878e) (w 0x5c62ea85d710c2 0x1140d381af07e5 0x3d44dd84b90266 0x3d61b2850713da)) (q (w 0x72099cc171049 0x74407940f581ea 0x2c0c032861b12ee 0x217c0ec895681e7) (w 0x3ce58180f3171e 0xa0c14a82c50599 0xc6c09b80f310c2 0x19941d5817d02ea))) (q (q (w 0xd941bc80130d36 0x741b787af10c6 0x3d4411811b0aa6 0x17545bc886081e7) (w 0x742a9811b01e6 0x367a079c0f51046 0x175c47e885f077e 0x3cc428800501de)) (q (w 0x209a079c01d01ea 0x1bcc10d40f58266 0x114c127850d051a 0x1d042bf8369164e) (w 0x1f440c68b1d15ce 0x2bd460f80c50d1a 0x7434d81338a0e 0x3620cac0f30982)))))) (q (q (q (q (q (w 0x81c1bb805d0292 0x154c08d8db1050a 0xda41af8a8d049e 0xc41d587cf0d1a) (w 0x17542eb80f505b2 0x1a6c26080c5032a 0x3cc00e83790026 0x65653f801481eb)) (q (w 0x15ec32089e307c6 0x209c412860d0ab6 0x7408e85d50bae 0x1a6c0028132823b) (w 0xefc3f74133803a 0x93c1428377044e 0x1ca442a8875151a 0x742ea80130d36))) (q (q (w 0x339459383a28377 0x1f3c58e8413044e 0xd7c09985d70376 0x47401883ab06d2) (w 0x3cc00e837901ea 0x218406b885e81eb 0x644264411d8bae 0x1e44103849b0e72)) (q (w 0x154c10e807316f2 0x472099c25503b2 0x4cc1bb411d8baa 0x93c08d8db1050a) (w 0x1ebc08e800510a2 0xeac1b5836906be 0x218c41182d90062 0x4c34d80f301ea)))) (q (q (q (w 0x10dc0ab40f3803a 0x69c66e82e901eb 0x1161b282cb008a 0x3372099c0531a55) (w 0x158a0ddc5070dba 0xe74593855f0aca 0x14c38487650376 0xdfc1bd8307103a)) (q (w 0x5820e8c50715d6 0x15dc3f08975036e 0x5860f08aa516e6 0x1f442bf836903a1) (w 0xdfc02284c10b8e 0x83600e80f306f6 0x175c0e883690fa1 0x7442bf85c68437))) (q (q (w 0x141bd837f008a 0xddc0ec88ba83a3 0x9b43d687370432 0x253c34c81870f1e) (w 0x7441318369180a 0x8341bc8013000a 0xdec1bf80450a0e 0x7410d801d01e6)) (q (w 0x2a84430404581e6 0x18ec35c8b030c02 0x143c0ab41d18ce6 0x4ca106c6950d26) (w 0xb5c1648219004e 0x741bc885f0876 0x14e43180530eca 0x2b6430860d0159))))) (q (q (q (q (w 0x207434e821b96e6 0x218c1bf837b060e 0x154c0e880531632 0x3cc00e8379008a) (w 0x74410d8052844f 0x7402283790aa6 0x324279421b81e6 0x14cc2f888e10946)) (q (w 0x1a6c113836b0436 0xdfc1bd8307103a 0x218c457874d0dce 0x154c0e880531632) (w 0x741bc804510a2 0x74428817101e6 0xbc1224053808a 0x1d34029819d13be))) (q (q (w 0x114431869b115e 0xb5c10c402f81e6 0x2ac349885f04da 0x14428855303a2) (w 0x2142029c369003a 0xa8c60b83d313be 0x17542eb886110be 0x14c01740c9803a)) (q (w 0xde407980450192 0xeac5068694805f 0x1a4427e8c28808b 0x1bcc3b585f500a7) (w 0x86410e8027037e 0xd941af824f051a 0x31400e869b008a 0x124421586730002)))) (q (q (q (w 0x14fc35a8681002a 0xbc1bc86a30d7e 0x5c63e28a8c81e7 0xd7c127828d0fce) (w 0x124400080c5008a 0x1804306801501e6 0x1ad435b86730d02 0x1a8c35f869b0a7e)) (q (w 0x112079c379005e 0x1f1424886730456 0xde42a3832d0612 0x208401786bf0002) (w 0x3ce017800101e6 0x1afc30680090db5 0x55c0294009892e 0x2a940b840538856))) (q (q (w 0x54248804500a6 0x180430686730d02 0x1afc29f86b70d6a 0x4ca022c01d0d46) (w 0x190c01389330b32 0x16ec5528219009a 0x161c51481e10e96 0x151c62186010c1a)) (q (w 0xdec1bf804510ae 0xc1c40e86bf06f2 0xbc00080f3003a 0x19443408194804f) (w 0x18435a87290c92 0x1afc00e80130a7e 0x242c340458d46 0x7400985d5008a))))))) (q (q (q (q (q (q (w 0x1afc29f8a8a8013 0x98c35f8002808b 0xde40178009004e 0xddc05d40038026) (w 0x78410c81af04da 0x151c5ae88bf0b0e 0x98c02280030766 0x435f8009004e)) (q (w 0x4c1bc802f0aae 0x6344114003803a 0xea41d283650062 0xc68140278006) (w 0xf4c07f88d4805f 0x7cc3e383130c02 0x7401780ad03c2 0x1162a980270006))) (q (q (w 0x13639e80650405 0x28a40f081250625 0xb4c092821c80a7 0x217c55c8b491056) (w 0x1140298861009a 0x218c1d48307103a 0xc00e83a506be 0x2142022c02f004e)) (q (w 0x1400180451a06 0xc1b483a4808b 0xc41d44045808a 0x1ad4340801480cb) (w 0x2b629f86bf0d46 0x11143a788f305f9 0x1c3c27e86550d06 0x1214309814d0d62)))) (q (q (q (w 0x34cc05683c3002a 0x5f401883591512 0x1afc33283a9074a 0x1146bc853f003a) (w 0x1941d940bb8006 0x155c0018d790176 0x5f43e14065808a 0xc35f80bb8752)) (q (w 0x194454b40f3808a 0x161c0f68c350a16 0x5f435f8d3300a6 0x141d283a90456) (w 0x114032801d01e6 0x11602285470006 0x55a029c04d1049 0x322032c9b7133a))) (q (q (w 0x9e0138045005e 0x742ea8395104d 0xbe01380450012 0x1834029849719ed) (w 0x742eb8013005e 0x9c02280090d7e 0xc05d8586805f 0x11400e86bf0baa)) (q (w 0x1344294003804e 0xbc183800300c2 0x175c01380010012 0xe00e8013008a) (w 0x2840d380f519b9 0x143c1a6400986ca 0x15fc00482951316 0x7400182b1055a))))) (q (q (q (q (w 0x2b7404f80348013 0x6446db80278342 0x3722017c49b0e22 0x1d940dd83a1164e) (w 0x2bd438386cf0e86 0x154c01740458a0e 0x1e4415583ad0026 0xab41588045005f)) (q (w 0xc00e82b50afe 0xac400480451046 0xc00e82b5055a 0x262bf8005018a) (w 0x2c843a1818d1b91 0x141c0228af51126 0xab415a8005018a 0x12dc17740538562))) (q (q (w 0xd940a881b5040a 0xad4017409f90be 0x208c04f8003003a 0x24001801d00a6) (w 0x1142bf868c8013 0xad415682b1005f 0x14062800910a2 0x112004c003003a)) (q (w 0x11615a82ad0562 0x175c430805390ea 0xc00e80090baa 0x1b446de80888013) (w 0xba044c307103a 0x2bac00282b5055a 0x740018507162a 0x19141688064805f)))) (q (q (q (w 0x154c0e840658c7e 0xde41bd839b041a 0x17c4032409f8562 0x1f1c186845905a2) (w 0xc1c40e809f03e6 0xac45a381e110c6 0x194449816080cb 0x218c4308851168e)) (q (w 0xc34d8005005e 0x322032c01d0012 0x1942ea85d700a6 0x26001801d0012) (w 0x2144004800d1669 0x2772006c005005e 0x26ac1b28931013e 0x144288003055a))) (q (q (w 0xbc0068823003a 0x1a042a48b0280a7 0x13413d85f7002a 0x26ca026c60d1736) (w 0x90c10984b70cce 0x6dc2f785950b26 0x2cd424d85750c66 0x218c41a860d0556)) (q (w 0xad43c882b1055a 0x13442f88230006 0x14428800d00a6 0x196017801d0012) (w 0x6dc2f78a9f133d 0x126c0ec85750c66 0x2bd44d98c9b166a 0x14c026885f00ca)))))) (q (q (q (q (q (w 0xac43c8800d1046 0x218c42882b5055a 0x74002802f106a 0x2430680030556) (w 0x141c57580448013 0x7400180090bae 0x208c31e811c801b 0x2410a800d0192)) (q (w 0x52004c003003a 0x1dfa006c4fd066a 0x125c26f8c6f0492 0x7415a86bf03d2) (w 0x32017c0090006 0x1afc1558c931a66 0x7341cb8197093a 0x7415a8665005e))) (q (q (w 0x13ec2a380090006 0xe004802f0492 0x63a004c1c90045 0x182006c0810396) (w 0x10404d401d8026 0xccc060402f967e 0x13611a8191194e 0x17942f08c6b0189)) (q (w 0x186244801480a7 0x28c0d085511591 0x4c0c8811b0912 0x26e3008c9a80cb) (w 0x2df4605804d0f35 0x27e145889a809b 0x325413082df0641 0x242413e40a18026)))) (q (q (q (w 0xe2c64a848d0bf6 0x25f419080150722 0x193432784d918aa 0xfc0f782bb0236) (w 0x5205dc01309c6 0x1b042c040c18a96 0x5424887628193 0x3ce0f286c10192)) (q (w 0x31a203ac0c900e9 0x5bc5a740c989c6 0x81c01a8d5505c2 0x2445da82651776) (w 0x126c0328191002a 0xfc08d897d0026 0x2c1c3c889691046 0x2ea032c4e3052a))) (q (q (w 0x166441140bb8d36 0x2ee03282950176 0x64404780831b19 0x138c313829281eb) (w 0x3d408a812901fe 0x1aec14a81b903b6 0x19405d88690026 0x13f407940658a0e)) (q (w 0x1eba032c06509c2 0x13d44fb40bb8a22 0x1d2079c51106ca 0x1af429f85691846) (w 0xb94079407589c2 0x6ac3d340f38176 0x1384360867103de 0x13f403a85110f76))))) (q (q (q (q (w 0x19428380bb01e6 0x141c625886680cb 0x219c26f806509fa 0x5203ac0650a0e) (w 0x14443dc40bb8122 0x13a032c06500ea 0x7dc191404f892e 0x3ce04081c280eb)) (q (w 0x52068c0d10dc5 0x3d626f88b31b96 0x1a1a092c01304c1 0x4c49241338026) (w 0x5460098712829b 0x274a0b0c0131329 0x4c39b416f8026 0x63e0098c9482e3))) (q (q (w 0x13b20cac01306ed 0x4c6db419d8026 0x6ae00988cc834f 0x9ca0d7c013158d) (w 0x4c39c41bb8026 0x35600980d48387 0x232a0dcc0130371 0x4c11f41cb8026)) (q (w 0x7960098a6a83a3 0x692042c0130109 0x4c02c41a58026 0x7b6009831080b3) (w 0x1a015c0130055 0xf9c22d40078026 0x7ce161819c8027 0x5e2032c0651315)))) (q (q (q (w 0x1aa00dc3190036 0x1f14196406b8316 0x22a0c5c6bf072a 0xde08881eb006e) (w 0xd320b5c16b15b5 0x14ec0ce41b5836a 0x8161b787b88407 0x12f2109c91b10e1)) (q (w 0x19f409488650052 0x143c20a84a101de 0x120443840299316 0x4f413f8279078a) (w 0x4dc04b815b097a 0x36345ad8af707fe 0x20b40ce808f0586 0x3bc07f810910ca))) (q (q (w 0x15ac28784150942 0x6243cd898b09fa 0x125c28f81930052 0x14ac296852710ce) (w 0x21f4032885b040a 0x7ac0ba42159092 0x22c09d882d031e 0x1e6c0268c7d0186)) (q (w 0x1a429580290312 0x3bc29682150256 0x219c24b851f0326 0x194102885b0a4e) (w 0xbaa045c84910fa 0x1b40388989059e 0x18b410a812b0116 0x212429680ef1316)))))))) (q (q (q (q (q (q (w 0x1941b2885b10fa 0x228c0c5882c8117 0x194102851f10b6 0x26c4433808b110a) (w 0x16f42b7412b81de 0x219c35f849702fa 0x147c04588851362 0x8d457b408b8256)) (q (w 0x1b44093412b8936 0x80a037c36500de 0x1e6c24b804d0186 0x26cc131878c809b) (w 0xc9418e8989040e 0x2884026828300e2 0x4bc034806f0f36 0x4a464b80ff020e))) (q (q (w 0x216c24b887d1092 0x219c102819300ca 0xde448c882d1362 0xd941d3837d0706) (w 0xdc026406f910a 0x4f201bc79b1816 0x2d6c1ff809705da 0x23c1618d8d15ee)) (q (w 0x13f424b819d0ad6 0xdc14181931316 0x20b403781890f36 0x26c4433808b1412) (w 0x1e62026c885040a 0x13411282130bee 0x125c1b2898b09fa 0x282441680370f36)))) (q (q (q (w 0x22c0378189110a 0x22b410289b110ce 0xde045806510b6 0x216c2a3818b1731) (w 0x219c102808b00ca 0x19a01bc0371362 0x3bc01b404d87ca 0x130c31189e2806f)) (q (w 0x1be2a3818a80cf 0x2182045c9b110d1 0x44401a409786ea 0x49e16081170582) (w 0x2a540f789691041 0x4ee032803705c6 0x1b044a9891b10a5 0x3bc09d836505c6))) (q (q (w 0x100a09dc03700ca 0x20400a83f10796 0x49c69083ed001e 0x7bc01f84c3072a) (w 0x62e4a888da82eb 0x13f44b487a70326 0x26c401b8c1d1316 0x1b6437842038afa)) (q (w 0x20bc2be84a1006e 0x80e101813b12d2 0x20d4431805f0051 0x26c4250803f012e) (w 0x4ec4c58503006e 0xdc10181ef152a 0x5d60ba886880bf 0xdc10189b100ca))))) (q (q (q (q (w 0x80c0f78a9500be 0x120c262405f806e 0x126c04182351442 0x2a540be803f022a) (w 0xdc10181ef0d36 0x2a540ba405f80be 0x26c410181ef00be 0x15f202fc03700ca)) (q (w 0x5d601b805f0d82 0xa2101c03f012d 0x218c4c585030086 0x1b0410189b1106a) (w 0xa609d803700be 0x30c5108c7f0141 0x8d424d808315ba 0x5f40c68461022a))) (q (q (w 0x7bc02f86c10052 0x1b04045803702ea 0xa601b805f0d76 0x82c01f8a95012d) (w 0x4ea021c029006e 0x16c402180291296 0xa401b820b152a 0x17e679813a8087)) (q (w 0x22e27281930421 0xfc04b87b30f2a 0x13f45838c1d006e 0xa4077836513da) (w 0x5d629683d8812f 0x6ce1b281b305dd 0x27b4281850f07ad 0x246c0d980ef06ca)))) (q (q (q (w 0x3bc1b2867502ea 0x25e09d80970052 0x218c3da808b0f2d 0x2c1c4f684fd012e) (w 0x17c0148037183a 0x75202fc36501de 0xf2416183f1054e 0x54576826501ce)) (q (w 0x1941ca83ed0986 0x1aec0218029007e 0x8e2032c49b006e 0x17dc13886510966) (w 0x19457680e714fe 0x5424680290cbe 0x1aec261839507da 0x1d22032c043006e))) (q (q (w 0x254c439408b89ca 0xa4434891b0d82 0xd94077805f006e 0xec226405f9362) (w 0xf2428c827103aa 0x17dc0328aed01ce 0x1234045891b10be 0xe5426183ed002a)) (q (w 0xd9407780430052 0xdc02f86bb1362 0xde48880148053 0xee200805b07e1) (w 0x10e2dc80550b75 0x21ea02ac1f1063d 0xc417405b8006 0x1784570886280bf)))))) (q (q (q (q (q (w 0x22e001886880cb 0x213204bc0031101 0x16ac27b413b8006 0xa4401a417586da) (w 0x1edc008807a8367 0x1552008c4df092e 0x2d3a0eacc330c32 0x123c03041ef831e)) (q (w 0x80e1bc8ba480c3 0x102c355863b0389 0x7161c0805318d6 0x10c66a860307b9) (w 0x1bfc37a87070e5e 0x81656e80348087 0x3d2105c0030f75 0x6d2108c11b191e))) (q (q (w 0x143c0ba82ef02fe 0xcdc1b280ef0c62 0x1e74134863082eb 0xa45838003099a) (w 0x3be0ba833701de 0x22a0bfc0e70029 0x5d401480ef1362 0x3be08d80f48053)) (q (w 0x18720bac2e106c5 0x54c09e41b58536 0x143c281823082a7 0x8561bc8aae8427) (w 0x340a06ec02901b9 0x6343528b55005e 0x19d4183881d0702 0x2cfc21c8a08805f)))) (q (q (q (w 0x1e2a10dc6751966 0x12a46938d111976 0xc1c40e872d1312 0x10c40b942278212) (w 0x8a6307801482e7 0x247405a851302ad 0x2a2415882ad167e 0x55e3d388a90302)) (q (w 0x8dc11d81bb0a85 0x6ee01481f704a6 0xa416c81fd1a39 0x7fc010813083fb) (w 0x196406c40218052 0x12e20ffc02901d2 0x141c2508ce501e2 0x61c60185070ac6))) (q (q (w 0xd2078c51d0a4a 0x14c017418783f6 0xbc440802c805f 0xb60c680030afe) (w 0xb402f85070041 0xb601481c9103a 0xbe00180b90865 0x36bc0f08b3b1ab1)) (q (w 0xe9c590825d067e 0x6341c08053127e 0x2cf401a40b98eea 0xbfc0e9865b1b8a) (w 0x114c0a080e105f6 0x141c2af85630a3e 0x354410583590e22 0x2e442e88810306))))) (w 0x19044f48b1d0112 0x1d3c0c68003103a 0x226014802f005a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15100485719),(1,2089081),(2,8121024599),(3,9408825852231861542964),(4,8449401510561984184360),(6,1031425481549848616),(8,127008694263848),(9,1040455223477985413),(10,14631420108),(12,6789140442452037206036),(13,4665503911648129457602633107906601),(14,140203236532439),(15,968374534258720808),(16,125905088274524),(17,792724804889280552),(18,2147663877),(19,62870636653085369849495697),(20,53),(21,140203236532264),(22,8449428507418119815208),(23,100063679094871),(24,12281348129),(25,12913153249393488019476),(26,9798992004),(27,9445746395516713402528),(28,8117414157133615939717),(29,8486475169087610273988),(30,572013234547515414),(31,2040039),(32,4685950429614276362257),(33,1416241617112322323451350796071661005269434374),(34,477436542592622633),(35,8523669551),(37,32038969469258819210313750),(38,932336392398241927),(39,1148541614803321047),(40,16711983329),(41,8523702358),(42,7010591510958326538280),(43,7674728344656025108615),(44,56221839806623085169639464),(45,126452293902438),(47,100064014835766),(48,14631444625),(49,77077507525141292794757254),(50,123153826013271),(51,1148538315530027191),(53,53327790481415),(55,140202833535133),(58,6789226075723526103080),(59,1040449721154461736),(61,9799016488),(62,968374537145409671),(64,9195003944),(65,9731907624),(66,549702807765541160559204925560),(67,1613915),(68,9150616484938284539959),(69,123153759019104),(70,4665424676533369262663500282511401),(74,9002857887516893413428),(75,8456708203),(76,136349911810135),(77,127008022773871),(78,6778748933),(79,4095636594410358448172),(80,828762948428464278),(83,2454429084703589992141838750990340),(84,6510051348),(85,8188108845),(86,1148541614467678398),(87,32040113293506473158344721),(88,9408807852129016610960),(89,9150598491985956544632),(90,8523710524),(91,604181237028121879175312220212),(93,981897979001708685),(94,9445746394416463192209),(95,1824008431049162756),(96,122609976590540),(97,7674624743720103247912),(98,7181353014),(99,8707894630470675824692),(100,140754200338647),(101,100615448461398),(102,1270064574820999191),(104,27808466988384412825075716),(105,2454434036766052416092333582860320),(106,69823436044574059931295876),(107,127008962437172),(108,8449410521610939695156),(109,1148544913472086056),(110,1099002568590942395),(111,631424381849088776791628423288),(113,32038969464750270773895174),(115,15369609380),(116,125909249400884),(117,74962108710752326002180216),(119,123709488201911),(120,477436542592933917),(121,792728653314170920),(122,123709488201878),(123,86321663205428),(124,86321663090740),(125,136903694671924),(126,9408956494009484279928),(128,2109618206736936199844706553880597),(133,544988887064698920),(134,463918595878346759),(135,8523276317),(137,9408879910273146044456),(138,15033565217),(140,8449315932274064138292),(142,67706597951743497194602537),(143,1148554259388268664),(145,11953940564811603673092),(146,12483674284),(147,9408668240537480790056),(149,9150292205975515365416),(152,8523710556),(153,103915527053364),(154,136349911810081),(157,8456708163),(158,75566055071188231870718099),(159,9039904516195933970589),(160,3911124119327598706708),(161,8117414157133615882292),(162,130307430383805),(163,3689763178895728967709),(164,8191210138977971642510),(166,1153061707238981804),(167,67103057689934427164221585),(168,9445881505702745448500),(169,5071159541033579993124540886704262),(170,7674683292164526555269),(171,6715317474197846278185),(174,8228238752157111845004),(176,1153061708313002129),(177,140203639136446),(179,4685941425715099918383),(181,314467601055280015578245906478),(182,1143994579432841342),(183,119861197504711),(184,1148515222295814196),(185,32946918338681888840368172),(186,104465886920851),(187,77077212075463598836686900),(191,125908712800420),(193,477434891244855325),(194,2751701009),(195,1040423332942479400),(197,633900564048411436568093130806),(199,12819292332),(202,1148513574035103796),(205,140754602811568),(206,8191178622027387027601),(207,1008892086961569847),(208,7674624745370176069774),(209,6510231572),(210,12483698728),(211,8191322743263783526545),(212,544992186538917895),(213,140751448563901),(215,17114325164),(217,8523413693779380682884),(218,1144045712428351665),(219,468429893160738821),(220,140754602877100),(221,851280945893924904),(222,1013431426018943109),(223,10773348927599370608644),(224,95118829191208),(225,12483698833),(226,314470019275912677502579228716),(227,90718635196456),(228,125905154768936),(229,118210855846020),(230,1117016417008484368),(231,125905692565556),(232,77076695566629534834950196),(233,125905155432500),(234,140203236384958),(235,1026915284114505769),(237,11879686184),(238,722988418703555085364703068164),(239,67076719624269),(242,140754602811564),(243,2150190453584733534420577133273109),(244,140202833797277),(245,1116993323036344440),(246,9408870920117192917032),(247,968374537145385126),(248,100617059360808),(249,8191178624776166097041),(250,127005338427432),(251,100616522227752),(252,127005875298344),(254,104465886994567),(255,125905692500116),(256,2474716445160003400050719716655148),(257,12818128913),(258,62870636594536924688031878),(259,1035923583015108649),(260,1035927981531652230),(261,85770363674652),(262,4501455946937109168172),(263,15369273373),(264,68010268680587347412385949),(265,38387305914904800012025918),(266,824256598410518567),(269,4685932392123740790816),(271,468400752277356551),(272,134155922612429),(273,101716034101288),(274,1117016417612955768),(275,14647106637932286492676),(276,131407143452876),(278,884827),(280,314468810054886610900305330238),(281,3911146640623465324585),(282,11879456808),(283,828759099600830504),(286,8523224525002375233576),(289,884795),(291,1144031960344739900),(292,29),(293,262470492148165809932799000625),(294,1153052361793077445),(295,38085074311363111413989420),(296,97318524297256),(297,101717106917416),(300,136901613223976),(303,1103486374659940518),(309,368657),(314,963856090687873110),(317,8781713155606768435252),(320,15906668685),(324,3911007015290383106070),(332,9002857885867223064628),(338,828762946817548328),(340,127004733988935),(343,1153061706165485758),(345,1031427681042202664),(348,140203235794984),(351,828757448319205416),(355,8449437548705657290792),(361,32038821863774984626946052),(362,4685950432362250092604),(364,12282388532),(365,12550823988),(366,12013690932),(371,67706635124487806859509800),(376,103916265316404),(378,21103644626026188297274718012517597228),(379,2751643665),(380,262472306053440095837630251028),(381,846777896022474804),(383,9002857885867223187508),(384,9002839868169239298100),(385,9002857882567748780084),(386,828757449729155124),(388,1153061709118447799),(389,140204444647640),(391,1153047412648288296),(394,127008022847654),(405,136901614297140),(406,140202833707198),(407,1026944425064693846),(413,1130530511204114494),(414,572013783363862583),(416,571990141984759834),(417,100066028150838),(418,123709823836320),(420,4685950406522250272800),(425,8523472967),(426,262472306053458114634320543810),(440,103916399468596),(441,103915459944500),(450,1144014368158744630),(451,6510067772),(454,4095636603756207259692),(455,6510215197),(460,468430990793498671),(470,15033663584),(472,122060287959187),(473,963870383936372790),(474,1031444175261040773),(495,8449622213886458642565),(502,140204444344510),(505,490947339595644932),(507,1153047412648288401),(508,77380624437278985355460812),(514,16711950376),(522,15053020595190753755202),(534,66527366406185),(535,3837377684226439749664),(538,1026942225572561094),(542,463918594536169513),(551,572013783363805225),(554,136903559790678),(560,15033663521),(561,136905573982392),(564,1121499673590276148),(579,1121500773102043188),(595,262468074185792063139716890644),(611,4161118240),(614,1144038014772559993),(615,855785096552300596),(618,6936696433976699617332),(634,136904567431383),(637,1013427574372507676),(646,123314344760838651036319788),(654,6510329885),(666,136349911810069),(705,103910358720529),(706,779210707002597512),(707,1035951623715627110),(708,1153045214363517085),(711,140754602909886),(717,262474118076930293647676858374),(720,129757741613220),(726,66497856775238581174181940),(729,31435871780664538833403927),(738,83017289097254),(748,1130504672546816052),(753,828762947891413044),(758,30239321391111),(760,32039965665502441817620524),(761,752682354924100121503320932357),(767,130307430383788),(784,572014883949436983),(787,140751247114413),(789,16712114228),(800,16443547700),(820,1121499673590530100),(821,9002839870917078843444),(822,140754200338616),(827,123155772334176),(831,1153061707440685213),(834,3020234784),(836,1121496923536261172),(838,125350835830825),(847,140754199961652),(848,3689691127350883926025),(849,140202833731774),(850,8187789357),(855,9002839868169843277876),(868,123155772080149),(871,1751958533056086060),(872,1823994134176776196),(873,1842008532686258180),(874,47832917008422),(882,69825498636320),(884,3350811),(886,3252517),(887,828762948495392820),(889,3350821),(893,8191210155471317213326),(894,1022420481855488052),(896,14646976032994075500562),(899,1819512527466643500),(904,118208037281844),(906,1148536114828992564),(908,8449437548707335872564),(911,794704),(912,8449437545957482864692),(913,3252549),(921,14942340130748496445506),(928,6510329888),(930,468430992873742368),(934,3318111),(935,136351858475049),(938,4095641094161963606038),(939,3252585),(942,9408839381174766108724),(945,9445746394416664912029),(948,139648446742549),(951,9002857885865813893172),(955,125909249073204),(963,127008962355252),(981,14942159967518256578564),(990,9002853371271070253108),(992,69825498677335),(996,1067478470509592774),(997,140202699489376),(998,136904298913844),(1002,1117016417008582684),(1004,1013406683718885509),(1015,125907236134964),(1018,1031448024222597253),(1027,77078171616883458881953831),(1038,1491011),(1049,569517103277352646072343863432),(1056,828762948696924326),(1089,1819524075560099884),(1094,8523595838),(1095,6308945942),(1097,827469),(1100,1144014920800567422),(1101,4095636594410358423596),(1108,393245),(1111,1819512527802261548),(1118,311992929939422362203222278210),(1127,122060287959175),(1131,8486529217774857560160),(1136,262470492037476332793191841836),(1138,314468810091802611547632033836),(1140,1117015861414002775),(1146,118761685926023),(1152,69825498669118),(1158,436896996302069777),(1162,1153052361793077452),(1163,5839044630),(1166,8523579452),(1167,69822679760934),(1174,69825297047590),(1183,69822679744544),(1188,4685941425713019543593),(1190,314470321470415540720478142508),(1191,53330340814865),(1192,1121515616441466934),(1193,140754200338657),(1196,69825297080375),(1198,6644334612),(1201,6510329948),(1212,140204444524760),(1214,120411020517526),(1215,91813382119446),(1217,15905800284),(1219,9003042556540749824092),(1220,1787965337157812228),(1227,136349911867512),(1228,572010485164728352),(1230,8187953229),(1238,8301958157414907936913),(1241,1783483730447679532),(1251,71333560125763489279221905),(1263,5839044663),(1265,140203706245310),(1266,8188076061),(1267,122602056810528),(1268,30239321489415),(1272,130855843242033),(1278,140203706269883),(1279,30239724142614),(1281,4026867729),(1283,53330475032593),(1284,8523595831),(1293,100066027552789),(1294,712733),(1296,936844940499099784),(1301,972895730301067411),(1312,1040432681274720431),(1323,164714279950016639465063052577125869699076),(1326,140753327890608),(1338,1071978770998018193),(1341,10470203527),(1343,134155788370125),(1346,8523726910),(1348,100066027610166),(1350,126454307012669),(1352,53881573171255),(1354,16711950520),(1358,752158315597078564),(1359,1787965339640979460),(1371,855785096552431751),(1372,4161200147),(1374,6510305348),(1375,69825498669088),(1376,4501460462632102674469),(1377,391851654649405462),(1387,69822679752751),(1388,999917878962176023),(1389,8523726942),(1394,968383331761438748),(1395,6510215200),(1397,876636),(1402,753723),(1403,74961075454361527884324984),(1404,1117010915222388856),(1409,1148555359436914878),(1410,32039854998555396720312336),(1411,2751627281),(1420,6980149325),(1422,2751725573),(1427,6510190624),(1431,8523595835),(1434,140203236540631),(1437,572024229395554336),(1439,8523309088),(1440,108312969494662),(1442,3959873568),(1446,139648446742615),(1447,968378385771675814),(1450,572024229395554366),(1452,564563529583912254038936363153),(1454,140754602934447),(1459,468430992873914404),(1461,127008761110703),(1466,55531511849020),(1469,468400752277372945),(1470,136354073288824),(1471,8486529194685113376822),(1474,123709488226487),(1480,122408425186410819356295234),(1481,119688342092277903713206338),(1482,15503843494),(1485,15504023759),(1487,53331481591825),(1490,4161085457),(1492,8523395679381877997718),(1496,4161011741),(1501,936844940499099788),(1502,118761685926095),(1503,118761216065669),(1505,972895730971844743),(1507,1026939476256587974),(1511,14966071328),(1512,140754603163823),(1518,572010483016982557),(1525,140204444647608),(1537,53332421566496),(1540,1153045214564901024),(1541,1116968032187777040),(1546,1946337300),(1549,6509797398),(1550,1040413),(1551,794691),(1557,1022421581367271574),(1559,9371981942711529709673),(1565,441397847553171511),(1580,123153825849411),(1584,34087612186641),(1585,140204444524728),(1589,69827176546359),(1590,140204444647649),(1595,136905574064343),(1597,69822679760918),(1599,1008906931979452512),(1604,118761685901447),(1605,507933),(1606,15101255815),(1607,8302034751047588905117),(1609,1153045214564941984),(1612,8523374642),(1613,130857387614374),(1615,8302034751047790600349),(1619,7563957791726800871560),(1622,53330475188253),(1625,69822142816288),(1639,53330475081745),(1641,8522967767039405907990),(1647,127002116546615),(1657,8523620439),(1660,14905446623357140467741),(1661,1564701),(1662,828762948495523990),(1665,6510067760),(1667,468430988847120391),(1674,33539064520742),(1682,1040435979809603719),(1694,69826370789398),(1696,1103503968993730758),(1700,130855843766437),(1703,262470492037476332790507159556),(1706,999917878961954963),(1715,136904567349432),(1723,47833453936695),(1729,32040113279987428408877073),(1737,745532),(1738,262471096943117010574292566062),(1739,999917878962077875),(1751,69826370822199),(1752,1148536114761842854),(1758,222655533981702),(1762,1144032512986611838),(1776,140204444647639),(1788,1153061707440652433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753081 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a1459383f31b29 0x32cc414881d070a 0x157c2948abf163a 0x22402f8507031a) (w 0xbc001857f005a 0x36f438682b6805b 0x158c2948141015e 0x99c08285070abe)) (q (w 0x2afc14483a715ae 0x6341c08053127e 0x158c2918172805f 0x31a044cb3b0abe) (w 0x24741ac80291306 0x2be01486750392 0x2ba05cc6fd130d 0x184c23a40af8a0e))) (q (q (w 0x72c00a804d00ba 0x1ec2748af9006a 0x7b438888bd079a 0x147c442887d0982) (w 0x13601481c901ce 0x360c399826b115d 0x2e7c026885b0a42 0x1c7c229847710fa)) (q (w 0x2bc283818d0abe 0xa40c881d0809b 0x1343cd8c0b018f 0x1c7c23b80af110a) (w 0x3ae32b80ea809b 0x63448e83690691 0xa432080b882e7 0x2940a482fe8173)))) (q (q (q (w 0x6bc01a8af90eba 0x2e40e781d3032a 0x21f426088bd09e2 0x19043b7851f110a) (w 0x243442d40a58052 0x160c05240b9905a 0x114c40e8b9f0172 0x1d3c283818d0abe)) (q (w 0x2bda052c02d0e3e 0x1e6c0b8819102ee 0x157c23b851f014a 0x5cc442818d0e3e) (w 0x2074026887d0a0e 0x136014802d105a 0x1ee429a836b0151 0xb6016804d014b))) (q (q (w 0xd44678c890181 0xa43208a7f0eee 0x6bc0f282ae809b 0xa43208a7f01d2) (w 0x2e62fc89c68153 0x74c1da85c512f9 0x195c47a8bbd006a 0x252060c029009a)) (q (w 0xd204ac02906e2 0xc04006805905ba 0x12ec04a80e1034a 0x217450e84a10f76) (w 0x9645f58d67015e 0xa428386410392 0x141c5758172801b 0x1fc501879c80b3))))) (q (q (q (q (w 0xf34181840906b2 0xd432c81d301f2 0x233c3208711009a 0x195c56c40af8052) (w 0xec43b4804d0252 0x11dc28f84e3015e 0x8cc38f874110ba 0x3402c818d1102)) (q (w 0x1ad4101878e80b3 0x2a40a6865107ee 0x1d0423b851f16ba 0x1aec006818d0e3e) (w 0xa432080591bc2 0xc0c1fe81aa801b 0x53435a81cf0fde 0x2a45ae86510cb2))) (q (q (w 0x258c25d851f01c2 0x25e435d800d0942 0xa4283864100b2 0x6543288bd0801b) (w 0x208202cc0290152 0x2fac6b3882f1332 0x141c016864104b2 0x1fc3c440af8052)) (q (w 0xd643148a030812 0x3e41e683030b42 0x195c47a803503a6 0x1904388804d0cb2) (w 0xa401684e30192 0x3a629481408193 0x1e9c50d851d071e 0x19046f0882f0192)))) (q (q (q (w 0x63405785071052 0xa4016881d001a 0xfdc03987888193 0x7fc1fe80e1025e) (w 0x25e435d80590fde 0x3c43d38cf3105e 0x63405780c91042 0x20742bf800d1052)) (q (w 0x462006c029005a 0x1fc01a402d8052 0x2bac119407980f2 0xa41b9407f8a0e) (w 0x3260148300815f 0x133a08cc0290609 0xa417f41718052 0x6ae014830282e7))) (q (q (w 0x13520d7c02905f5 0xa416e41d18052 0x7b6014862a83cb 0xb620fdc0290c81) (w 0xa416d41ff8052 0x6fe01481be8407 0x74a0e7c029039d 0xa417841d38052)) (q (w 0x8be01486688457 0x19aa11cc029090d 0xa4099423b8052 0x8fe01486888267) (w 0x1a7a120c02908d1 0xa435742458052 0x95e01486ee84ab 0x1c0212dc0290e21)))))) (q (q (q (q (q (w 0xa40a8425d8052 0x986014829882a3 0x1c62132c0290e29 0xa439042698052) (w 0x77601481dc84db 0x1dba0cac0290329 0xa43bb426f8052 0x35e01480d684e3)) (q (w 0x178a139c02904f5 0xa42ec42778052 0x3ee01480fa84f3 0x3da13dc0290f0d) (w 0xa419540f78052 0x5de014817684fb 0x16b207cc02901f1 0xa43de427f8052))) (q (q (w 0xa1e01487cc8507 0x72212cc02904b1 0xa40e341c98052 0x50e0148142838f) (w 0x94a018c0290061 0xa40e042538052 0xa2e01482b28383 0xafa148c029058d)) (q (w 0xa417342938052 0x7e014801e852b 0x36208ec0290239 0xa405b40d98052) (w 0x4060148100816f 0x22003c029000d 0x79402640098052 0x802014c4df0cb2)))) (q (q (q (w 0xd4c352864505a2 0x25241c0891f008e 0x1362ea867503c2 0x37606e82850249) (w 0x2a141af83690719 0x23820f2c2d5111a 0x90c00a850f01ba 0x17dc22e8131045a)) (q (w 0x9cc3528a090bde 0x7ec1c08a850c02 0x19d413d857b103a 0x140c1aa40dd9736) (w 0x72422e80210a1e 0x15fc0268a0918d6 0x130433a8863103a 0x806006800310d2))) (q (q (w 0x19141688101094d 0x12080c30d0626 0x21a410088510c42 0x372100c00d0006) (w 0x21a4100886110c6 0x2142116c00d0006 0x804430822d19be 0x806006800310d2)) (q (w 0x302116c2591acd 0x8b40f084e304b6 0x341c0803f10c2 0x3410088670cee) (w 0x3046f088688183 0x34100886703f6 0xe044bf82368183 0x2fac04a8869034a))))) (q (q (q (q (w 0x4240fd81c904b2 0x163c0e7817e845b 0x1aec1bc805907da 0x78422788690626) (w 0x218450e87af045a 0x21440068109007e 0x3410088670182 0x3063fa803480b3)) (q (w 0x137c12d8c8d00f6 0x19ec27586a882ff 0x178410980208403 0xe04006881d150a) (w 0x8b626081c90427 0x7240bf820f0415 0x3d40b280ac82ff 0x14fc35f80e71812))) (q (q (w 0x13d4116817f110a 0xd2056c1c900b2 0x1e406040f581f2 0x1e5412d84df191a) (w 0x86c0c081890f66 0x178435280dd009a 0xe0440e857f150a 0x13602c80ad0cea)) (q (w 0x96c01a802904d9 0x265c27a874f191a 0x16427a80ad009a 0x14540b78bbe8053) (w 0x32341a28c8f006a 0x96c2a0849709be 0x924105804d8326 0x3060148059015b)))) (q (q (q (w 0x2a40e785f901d5 0x1afc27a80a98372 0x13d401480c1110a 0x11c080402980b2) (w 0x1a942f081e10baa 0x2a14504845d0cea 0x54c01a40c18702 0x173c19d8b9507d6)) (q (w 0x4844ce82f881bb 0x3ae48f83130c8a 0x161c11080dd03b2 0xd240c084fb0182) (w 0x15fc10981d30392 0x1804000800d03f6 0x19d4352881d0bc2 0x2a14504845d0a3e))) (q (q (w 0x16400184cd0702 0x69400440dd8052 0x4b407080690506 0x7240fd81d90252) (w 0x8d400441018212 0x4040c4879b1816 0x265c1c086d503b2 0xa406e840510b6)) (q (w 0x25fc2e6400980b2 0xf4c21e88790af6 0xe0442d810913be 0x14401480dd0012) (w 0x2d740ca400980b2 0x287418787d50203 0x216c44280fd0d7e 0x72424b840501ce))))))) (q (q (q (q (q (q (w 0x1a8c059867e81fb 0x1f5418986bf06f2 0x22140848807143a 0x2402880fd10b6) (w 0x2602c802901ba 0xa654285e10461 0x143c281835502d5 0x16602687a680a3)) (q (w 0x208c0e480210a22 0x49206ec009001a 0x1340ab40fd8506 0x3441180dd0afe) (w 0x78c0ee40dd8012 0x3b407286f30da6 0x64c2c4803682a7 0x62c24b8517006f))) (q (q (w 0x208c0c986c112a2 0x3741d9882d0686 0x20b206ec00d0012 0x20bc00186bf12a6) (w 0x34004882301ba 0x1ba40668c7a8013 0x1054168835f0682 0x115442d400d91c2)) (q (w 0x3760a18034819b 0x21720abc08b10cd 0x21a20b2c85b0006 0xda0b5c0030002) (w 0x72400c40378ec6 0xa44070828b06b2 0x66004803104a6 0x4c20bfc27d1acd)))) (q (q (q (w 0x142406840898112 0xc1c03680711836 0xd2038c0190012 0x150464683df1aaa) (w 0x34626f8b850236 0x307c33a85070111 0x129428781228113 0x48e6de86d1017e)) (q (w 0x20d4430811d1a0e 0x6400480d70afe 0x2c9c5c887408263 0x2c740df8131183e) (w 0x26cc38386ed0e46 0x15fc3428b3f1966 0xc1c26080c50062 0x48a098c0190012))) (q (q (w 0xe6c0f241238afe 0x1c1c0918d07043e 0x26cc37681bf0e46 0x2c7418384c1018a) (w 0x1a1433a857f041a 0x240188cb3167e 0x97464c41898032 0x32cc4d981890016)) (q (w 0x640188b3f0d0a 0x2418384c1018a 0x17540268a8c8017 0x19d42bf820d0016) (w 0x35c3428cb30262 0x2400c8031167e 0x54c35083988017 0x14340728abd049e))))) (q (q (q (q (w 0x114c0a088bd1a06 0x1c7c3a0804515ea 0x3142bf8507164e 0x16c2ea813b060e) (w 0x35c00586850982 0x11600480310032 0x82c022804d02ad 0x2e2005c00b0492)) (q (w 0xad43cd81a7039e 0x2c00c80090556 0x1ee428f83590752 0xc44f2855f123a) (w 0x219c00485070cea 0x64429a40458016 0x147c29481410036 0xad43cd855f0ac6))) (q (q (w 0xc1c26080c50062 0xde41908b4f0032 0x141c08d81ff008a 0x24005886701ae) (w 0x4c60d680208173 0x6c03881910f71 0x4c410b80730f36 0x2e400c88490982)) (q (w 0x2d3c0ec811b0642 0xde406b88670a0e 0x240ff800b008a 0x240188867179e) (w 0x11600480d10016 0xc42bf836b028d 0x1c600c85070012 0xe546d885530035)))) (q (q (q (w 0xad43cd819104ca 0x2400c80d703fe 0x340c0058045110a 0x2c43380710f72) (w 0xac457a824e80e3 0xc1c26080c5055a 0x644338507008a 0x2e6005800900e2)) (q (w 0x65402e814901b1 0x2406b81ff040e 0x52c0d5405d8032 0xd40a4817b03a6) (w 0x96c02e807d053e 0x46c0fd80b10332 0x154c00481ff1b62 0x64445487b880fb))) (q (q (w 0x36c42a9807d0036 0x1c41bc80b904ca 0x2400c80d703fe 0x1c60058045110a) (w 0x7fc07080d90a69 0x1afc054407d8012 0x2c022888500e2 0x74c07c81aa8017)) (q (w 0x240bf800a808b 0x81c1348a7a8017 0x2212038c257031e 0x2406b887b085a) (w 0x318c42e40a98032 0x48a058c00904fa 0x1bb439181bf1a0e 0x1a1459f89b30e0e)))))) (q (q (q (q (q (w 0x5942ea8cb3163a 0x314018857f10b6 0x2c06b88551062 0x2e600c8009060e) (w 0x8e419180710475 0x6406b81ff03f6 0x82038c00904fa 0x141c03880cb03a6)) (q (w 0x2c433686c110a2 0x2c00480b904fa 0x1a14044811c8043 0x24018857f000a) (w 0x8447480210032 0x2160c980848113 0xf2428b805701b9 0x15e0c9800903fe))) (q (q (w 0x2140e6807d160d 0x35c02b82250036 0x7fc19381930016 0x11200dc0190012) (w 0x11600481ff03f6 0x3dc3cd82c315ed 0xde40c780d9174a 0x15e00c800903fe)) (q (w 0x5e200dc0450035 0x4cc073829f044a 0x7fc193801b0456 0x6e24b81930012) (w 0x1140e683591405 0x6c0f580f9005a 0x64004849700ae 0x29fc11240198016)))) (q (q (q (w 0x9a40f580851856 0x125c00c805704da 0x265c00481ff03f6 0x6601080890002) (w 0x6e1ca806716f9 0x4dc2fb811f02f5 0xa5c14f80350c66 0xc9c001861503fa)) (q (w 0xb6004839503fe 0x1740e780e7023d 0x7fc1938003032a 0x2efa022c009072a) (w 0xb402bc27100c6 0xe5406b804503fa 0xb600480030036 0xb408b805703d5))) (q (q (w 0x15fc07887b90036 0x241ca887d01ae 0xc433800b09ce 0x2e01080190152) (w 0xcb4184865114fd 0x2a41ca800b0d7e 0x8400481fb0032 0x287413687ae8017)) (q (w 0x1b04372807118fe 0x9f401881ff0cda 0x6601080090016 0x226450e826d0f75) (w 0x840ff8c6300e2 0x64004800b04fa 0x1c2c07185f28013 0x26cc3678105153e))))) (q (q (q (q (w 0x14c133835d0096 0xe0449f83a715ae 0x2a145aa809e8017 0x9840eb40198cea) (w 0xb60e380c88043 0x92a022c505085d 0x19d438f835f16aa 0x2afc0298d03070e)) (q (w 0x1a340178825008a 0x12e004818d103a 0x141c4b180ab11c9 0x634022804b0cea) (w 0x2074346802f104a 0x62022c00900a6 0x340c1d3826706be 0x224c4724019831a))) (q (q (w 0x6433a87410156 0x63402980450ba2 0x2074346802f104a 0xf045b340198012) (w 0x128c0118355035a 0x34544ac8c3b03b2 0x17c404e40238aee 0x714301802314ae)) (q (w 0x131c1d380531572 0x24fc56b82ab0702 0x36bc0ec809a8047 0x8c0f240459a2a) (w 0x1ebc56b825b00f6 0x217c029800b127e 0x18e2011c0090702 0x329c36185850bfe)))) (q (q (q (w 0x96c11a80790936 0x8c0be8461022a 0x64411881d0d36 0x131c1a440238012) (w 0x8404a404b8702 0xb4a010c0090406 0x117417c80ed0242 0x28240558a851126)) (q (w 0x2074011804b0cea 0x64411838110be 0xca011c00900a6 0x1d346de8a8508ba) (w 0x1142cd8707125a 0xa2456b8267020a 0x14c1c0893f074e 0x126c03b82048067))) (q (q (w 0x118408a825b046a 0x17442eb803302fa 0x217c40e802311ae 0x6600480191046) (w 0x1c7c23d824b0751 0x634480891d06be 0x1e6c4b185290702 0x21f4283825b0256)) (q (w 0x8e433881d105a 0x1d5c353894d0bb5 0xd7c38f847b1726 0x240433a891d06d2) (w 0x2382019c9630702 0x6341ae8045973e 0x1c2c15b404b86ce 0xea456b86cf0096)))))))) (q (q (q (q (q (q (q (w 0x14a45ee835d06ce 0x240401187b90a3a 0x219c1c0868d031a 0x207400c882d10fa) (w 0x4640c740198012 0x46c12d8321006a 0x7e00f825303fe 0x3842af80e90ac5)) (q (w 0x7041ac81af0a0e 0xc841bc818f074e 0x7fc34682530236 0x640188307018a) (w 0xd7402140238012 0xe9c3a284c70aee 0x7e41bc88d710c2 0x3fc02482770642))) (q (q (w 0x1ebc3648129025e 0x3140ff8253003e 0x2442f8031060e 0x6c454e81ee8093) (w 0x12e0ff82630562 0x12940678ac10979 0x1b46de89890252 0x18d2029c21d0432)) (q (w 0x1e4405a85ef0936 0x14c15582b50736 0xde4300832703b2 0x19d44468adb0d86) (w 0x46c02587071366 0x20d442f81ff165e 0xc46598b1d023a 0x69a02bc0090d36)))) (q (q (q (w 0x1e4424d8191004e 0x9e12d82ab056a 0x9c1d4821500a5 0x19d459f87071366) (w 0x15c28f811b0096 0x217c18380c503fe 0x32cc58e811d106a 0x6401180310092)) (q (w 0x8e01183ad0012 0x219c346801f0149 0x6600480190046 0x2144418868d005d) (w 0x2c12011c0090032 0x224c5738b3b0082 0x20840188abf0cea 0x214c42b88510046))) (q (q (w 0x6600480191062 0x3d2011c1f50629 0x25740db402781ee 0x2c64470402f878a) (w 0x7b4231404982ce 0x64029c2590097 0x20cc6538b5880af 0x1760c882350936)) (q (w 0x12403d80330f1e 0xd641af836904de 0x2404446891d0a52 0x7b401f83810a0e) (w 0x214c42b883104b2 0x2400c8665019a 0x32c0c782388067 0x12611782410382))))) (q (q (q (q (w 0x12409981f11081 0x15c019882103fe 0x9d2019c01904b2 0x2142019c03300ae) (w 0xce019801900a6 0x12601980090d19 0x15e3c8811518c1 0x16140138b4101f9)) (q (w 0x1e45e18a210812 0x96c0f684e30936 0x208c1c080570322 0xcc00c804904fa) (w 0x1240cf80190096 0x208c13e804a80af 0x6600c804900ae 0xcc00c868d10a1))) (q (q (w 0x7c467e40198012 0x7dc55b403384a6 0x1404582404984a6 0x2cec3e085610082) (w 0x6340ef8c5900ca 0x10633a80190a4e 0x34f456187550079 0x10442f81090702)) (q (w 0x223201ec0090032 0xc8c1bc81d90b66 0x9f40ff80ff0472 0x27a401282268097) (w 0xaa454240258212 0xc8c1bc80ff122e 0x235c12981f9063e 0x7fc00c8005023a)))) (q (q (q (w 0x24020803d1046 0x307401387ae80af 0xa5411f822f0376 0x208c02b886704fa) (w 0x4ca031c041007a 0x5cc24d818f029e 0x1cc070879104aa 0x1ebc28f812d0252)) (q (w 0x7fc0258a1d111e 0xc42bb827d03da 0x174c00c803d1046 0x219c01f886100c6) (w 0x24020885f00ae 0x2f1c1f081bc8033 0x96c64f8345006a 0x323424b84df0326))) (q (q (w 0x604005403d8012 0x304197803d0f62 0x2442980191072 0xa3c07583a88017) (w 0xe0400c855715ae 0x19d46358a0908ba 0x14457a889a807b 0x20e40058557007a)) (q (w 0x11741c086a510da 0x19d400c8c6b1412 0xa1c438400b8012 0x2442980190016) (w 0x1ec464f80ee8017 0x137c24b8249065e 0x2441288530032 0xb4444d400b8016)))))) (q (q (q (q (q (w 0x31ec296828f0b6e 0x35dc63586a50626 0x19d41c081091412 0x400c40418016) (w 0x2a52005c00b0003 0x104412804b84fa 0x2400588710032 0x2a440f380a68017)) (q (w 0x128c100857701da 0x224c00681e505f2 0x642ab8c8b007a 0x2a142f0888d08ba) (w 0x19d43528307103a 0x361c0800b1572 0x103c6c9835f1135 0x224c01e86a50052))) (q (q (w 0x642ab8a850bc2 0xc1c40e83810016 0x2c00685d10cea 0x1ec14980a0801b) (w 0x150408d83b10066 0x137c124805904a6 0x5ca014c00d0032 0x5bc1ac8d411b2e)) (q (w 0xd1427e8515123a 0x32340c98027193e 0x19943a787a70a82 0xf600c849709be) (w 0x6a417a8503017d 0x195c0d940419126 0x4c1f380d51456 0x102009c49709be)))) (q (q (q (w 0x136c64f8ae50f52 0x1c1c2a0811b01de 0xc459f8cb3163a 0x137c24b8249007a) (w 0x19d405580c50032 0xa6006800b0052 0xf6004801116fd 0x7c0b88cfb0f65)) (q (w 0xf412980130236 0xa42e885d70032 0x10a009c00d0016 0x2cfc2bb80470352) (w 0xe2014c6750156 0x4cc0658169037a 0x29045ca8323063e 0x64c014885503f2))) (q (q (w 0x7fc42b80190f5a 0x92441082530062 0x91c1ac815c8053 0x180431785ef0502) (w 0x1a6c649851f15b6 0xe600480190326 0xe428b82291229 0xe600480190b12)) (q (w 0x24c092864b16d5 0x57c01a8139016e 0x9c0ff814302b2 0xeac30889f0806b) (w 0xf61ac8133016a 0x145c21a83e30029 0xf401a85670a2a 0xde469280270072))))) (q (q (q (q (w 0x2c74020885503ca 0x125c0ff88310326 0xa465987070032 0x2cfc42b86750156) (w 0x3441080310016 0x1eb2014c0090026 0xa600980290492 0xea403482ab0479)) (q (w 0xc8c07f8031025a 0x94c0fc831f06f2 0x175c42a803583fe 0x208400580290ba2) (w 0x265a006c013001a 0xa1c0068019009a 0x137c10840138032 0xda014c1930a82))) (q (q (w 0x216c36084e5092e 0xde00c8013001a 0x208401b810f0f59 0x64006885b0096) (w 0x6000800d8026 0xe043dc81351761 0xde66988788027 0xdc00683810679)) (q (w 0x3401bc3810212 0xe60008253105a 0xde0068001006d 0x6bc0b881c703d5) (w 0xb201ec049004e 0xcc0f881eb04be 0x12401e80270266 0x1d4013402d83fe)))) (q (q (q (w 0x2bc08c81af03d6 0x7fc016818f0382 0xe44cb8037105a 0x9e409e402d8002) (w 0x4dc05789ad03ae 0x1f6457b80f70286 0xce00480b30326 0x840ad813f0175)) (q (w 0x70c16181330272 0x29d40598033057a 0x31ac3cd851f0c02 0x125c17b8a0907a6) (w 0x19d4009819313be 0x42401680190e9e 0x4e0068001105a 0x50c0f581f315ed))) (q (q (w 0xe440a7402184fe 0x5540f540338266 0x6840c7819d0df6 0xcc01080b30146) (w 0x2e943cd888d0a3e 0x6424b89970326 0x40c58e86d08043 0x1b46de4037820e)) (q (w 0x220c01b812d0252 0x2c00686750156 0x212400980310042 0x6016800110fa) (w 0x110c12681b514b9 0x125c1fc84170076 0x34260869b09ca 0x6400086c1007e))))))) (q (q (q (q (q (q (w 0xc43940018012 0x2443880010012 0x30c12881948017 0x174428380d2801b) (w 0x2c04b881d031a 0x2b40b240138002 0x4e00080130116 0x1aa00cc37f199d)) (q (w 0x141c04e80bf153e 0x2d1400c89b30e0e 0x4ac3cd826b031a 0x216c43e881d04b6) (w 0x660058013105a 0x55a006c00d15ed 0x216c442801903d2 0x3ca00cc0010026))) (q (q (w 0x2d740e581db0412 0x10d41f483b10372 0x14fc35f8497009e 0x2940ab800909be) (w 0x216c44285a90032 0x12009c0010026 0x66009800b0ba2 0x112010c4a10219)) (q (w 0xb61bf818d06d2 0xb40108b751a9d 0x3b45a28c031b06 0x14940c681a301ca) (w 0x86250850712c6 0x1c0bb80610019 0x843cd8c0b0322 0x68c4b180e10a3e)))) (q (q (q (w 0x221443e881d0a0e 0x4c50e87b90942 0x400c800b105a 0x2406f88848017) (w 0x219c2a381930002 0x221450e87b90016 0x2e00080130032 0x94c0ff839300a9)) (q (w 0x92400f820a801b 0xc617800510ba 0x24000800b0b52 0x9c09981ae8027) (w 0x94c13281648033 0x4009800b110a 0x22141298126803f 0xb6000800b0026))) (q (q (w 0x3c0e380190131 0x2214129800d005a 0x400f800b0026 0x96c0c38ba88017) (w 0x60c3a0820b0a3e 0x441f38157031a 0x2c43d8dc50002 0x36000888110ba)) (q (w 0x114c20180871179 0x6343a08ae708ee 0x20400883e702ae 0x2174005887b1102) (w 0x21cc449800d0002 0x20bc40e80090002 0x42c0b5400d8002 0x4417800d0002))))) (q (q (q (q (w 0x88c0d5400d8006 0x1964099802702e6 0x8c15c8c9b0c96 0x2c43c860d166a) (w 0x4006888510b6 0x21e400e8157014a 0x3442d88850016 0xde46c1400f8002)) (q (w 0x5400381630f36 0x18cc2fd87c907c6 0x139c43e8ae708ee 0x38450e87b90aae) (w 0x63425084c10346 0x2444288790c1a 0x27f40ca81a50002 0x1ee4442860d01b6))) (q (q (w 0x141c4b1851f143a 0x21e440e882d001e 0x1e000800b001a 0x2214005802b10f1) (w 0x4006800710ce 0xd4000805a800f 0x21e2006c0070016 0x94c00688850226)) (q (w 0x4005800703fe 0x1e74041805c800f 0x217450e80210f76 0x21cc440881d00a6) (w 0x20bc003803f10f6 0x9645f580010012 0x21a2005c00703da 0x7b45f58001152a)))) (q (q (q (w 0x2e003800b04b2 0x7b411d82a5004d 0x36003800b04b2 0x226401381c7047d) (w 0x2c003800d022e 0x14c42e8b4d0002 0x7b45f58001000e 0x31a003c00704b2)) (q (w 0x26ca005c49b00f2 0x2d144ff80250d0a 0x1c3468109031a 0x3600088810012) (w 0x3e00382b516f5 0x24003890d0d19 0x434681568023 0x20ba009c0070012))) (q (q (w 0x14009401981f6 0x444288730bae 0x33e200ec009000e 0x30542f681810f56) (w 0x22043b4820b005e 0x1c43985d7109a 0x7200fc0090002 0x17c0b2801f009a)) (q (w 0x221443985d7000a 0x7e00480070002 0x401482490415 0x140b2801d003e) (w 0x1c43988850bae 0x50a002c0090002 0x4a00ec1d10892 0x219c424887d0466)))))) (q (q (q (q (q (w 0x1c0028003105a 0x745dd81328027 0x1d14127401d8122 0x1a144a78a0706be) (w 0x23200fc001000e 0x5c0ba81370222 0x1c1ca800b0322 0x5c00f879a802f)) (q (w 0xc4183887d10f2 0x5e004800310e2 0xd7c127828d001d 0x4003894f140e) (w 0x2c0c8801c8043 0x74010879a803b 0x18344f181d5002a 0x1a14183887d002e))) (q (q (w 0xc1ca801b0062 0x279c5814017800e 0x6546a481ab0c92 0xd641af824f050a) (w 0x1a14183894f140e 0x7fc69280270a0e 0x75400a801d0f36 0x174c43c860d13c6)) (q (w 0xc400d8395002e 0x219c00980a510fa 0x1c002800310e2 0x1e6a009c0090002) (w 0x1afc3dc8df9030a 0x1c26f800303d2 0x2a00bc0050026 0x65c2a3801b82ee)))) (q (q (q (w 0x28743ea82f7039a 0xc41681650212 0x1f52001c001000e 0xc0b2806f143a) (w 0x40028013002e 0x1c260868c8007 0x31dc43440058012 0xc00081ed000a)) (q (w 0xc0f68de0800b 0x174c00f4005800a 0x5e00380310027 0x9bc0eb816d0b09) (w 0x644019822f0482 0x424d827d03da 0x2d3200fc009000e 0x2f3c00f40218002))) (q (q (w 0xc400b879d0042 0x2174434800d105e 0xfc440887310f6 0x240008003000a) (w 0x217c1198852801b 0x24003800510da 0x1c03f868c802f 0x744005401f8012)) (q (w 0x1e44047800b8322 0x7c007810102a2 0x91440e80170ba6 0x784001800d0d76) (w 0x64400d4021800e 0x1e44246801c8037 0xeb4010800f0f96 0x5c2e981e1003e))))) (q (q (q (w 0x3435d8245103a 0x1eca00bc0070006 0x28743ca851f0036 0x334283801112c6) (w 0x199401f801710c2 0x46001800d000a 0x32b2009c013000d 0xde400587a71512)) (q (w 0x5414081450b1e 0xb0c0cd86390c4e 0x532005c0090936 0x5840058615179e) (w 0x63400987890936 0x20a44128823104e 0x1aec01f82450022 0x2e0048003001a))) (q (q (w 0x140f68c6d10b9 0x16000800b0006 0xc0f68c6d10e5 0x3600080090016) (w 0x3c3dd80bd0f39 0x139418583f9143a 0x78400281ed007e 0xc360800d0ba6)) (q (w 0x1c00480010016 0xc0f68c6c800b 0x1443d80078016 0x160008003007e) (w 0xc27280070031 0x280010016 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h12 h28 h32 h42 h44 h58 h59 h62 h64 h76 h79 h100 h106 h116 h120 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2753081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4029,(R u1 Z3 1),(R u1 Z3 1)⟩,Z982,(R (R u100 Z1865 100) u116 116),Z2806⟩,⟨⟨(R u100 Z183 100),Z4160,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1112 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z3143 121)⟩,⟨(R u12 Z515 12),Z1338,(R u62 Z2332 62),Z3519⟩,⟨(R u32 (R u12 Z789 12) 32),(R u32 Z1560 32),Z2542,Z3898⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1016,(R u101 Z1895 101),(R u120 Z2888 120)⟩,⟨(R u79 Z334 79),(R u85 Z1168 85),(R u57 (R u42 Z2067 42) 57),Z3227⟩,⟨(R u12 Z566 12),(R Z1390 u123 123),Z2383,Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 Z1620 32),(R Z2590 u116 116),Z3942⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4091,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨Z404,(R u120 Z1221 120),Z2170,(R u120 Z3307 120)⟩,⟨(R u79 Z656 79),(R u21 Z1458 21),(R u79 Z2415 79),Z3691⟩,⟨Z920,(R u42 Z1729 42),(R (R Z2619 u59 59) u179 179),Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1974 37),(R u121 Z2976 121)⟩,⟨Z459,(R u121 Z1277 121),Z2255,Z3425⟩,⟨(R u79 Z754 79),(R u62 Z1507 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3795⟩,⟨Z945,(R u100 Z1796 100),(R u37 (R u21 Z2716 21) 37),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4036,(R u1 Z11 1),(R u1 Z11 1)⟩,Z988,(R (R u100 Z1870 100) u116 116),(R Z2829 u56 56)⟩,⟨(R Z272 u5 5),(R u21 Z1131 21),(R u120 Z2047 120),(R u62 Z3166 62)⟩,⟨(R u12 Z522 12),Z1355,(R u42 Z2342 42),Z3525⟩,⟨(R u32 (R u12 Z794 12) 32),(R Z1579 u15 15),Z2548,Z3902⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4059,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,(R u101 (R Z1904 u69 69) 101),(R u120 Z2899 120)⟩,⟨(R u79 Z346 79),Z1180,(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1422,Z2390,Z3642⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2594,Z3947⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4097,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1050 21),(R u101 Z1940 101),(R u121 Z2931 121)⟩,⟨(R u1 Z411 1),Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨Z698,(R Z1470 u157 157),Z2420,Z3753⟩,⟨Z924,(R u100 Z1750 100),(R (R Z2641 u116 116) u123 123),Z3989⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1987 101),Z3097⟩,⟨(R u12 Z470 12),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,Z3449⟩,⟨(R u79 Z762 79),(R u62 (R u32 Z1515 32) 62),Z2482,Z3816⟩,⟨Z956,(R u100 Z1800 100),(R u101 (R u85 Z2742 85) 101),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,Z993,(R u37 Z1882 37),(R u120 Z2839 120)⟩,⟨Z288,(R u21 Z1143 21),(R u120 Z2051 120),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z550 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u62 (R u42 Z2348 42) 62),Z3555⟩,⟨(R u79 Z805 79),(R u79 Z1596 79),Z2560,Z3909⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1029,(R u37 Z1908 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨(R Z374 u136 136),(R u32 Z1193 32),(R Z2112 u106 106),(R Z3258 u123 123)⟩,⟨(R (R Z639 u5 5) u15 15),(R (R Z1441 u76 76) u96 96),(R Z2406 u15 15),Z3651⟩,⟨Z896,(R u37 (R u1 Z1672 1) 37),Z2606,Z3953⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨(R u1 Z421 1),(R u57 Z1248 57),Z2211,Z3325⟩,⟨Z714,(R u85 Z1488 85),(R u79 Z2426 79),Z3757⟩,⟨Z928,(R Z1763 u106 106),Z2649,Z3997⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4145,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R (R Z3103 u116 116) u123 123)⟩,⟨(R u42 Z477 42),Z1325,(R u37 Z2290 37),Z3495⟩,⟨(R u79 Z771 79),Z1532,Z2486,Z3821⟩,⟨Z967,Z1817,(R u62 Z2770 62),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4047,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1890 101),Z2849⟩,⟨(R Z296 u69 69),(R u85 Z1157 85),(R u100 Z2055 100),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z556 79),Z1375,(R (R Z2378 u106 106) u126 126),Z3561⟩,⟨(R (R Z829 u76 76) u96 96),(R Z1601 u96 96),(R (R Z2566 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4087,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1038 u116 116),(R u37 Z1912 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨Z396,Z1214,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R Z3263 u123 123)⟩,⟨(R u79 Z647 79),Z1447,Z2411,Z3666⟩,⟨Z901,(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u59 59) u179 179),Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨(R u65 Z443 65),(R u121 Z1265 121),(R Z2220 u123 123),Z3359⟩,⟨Z720,Z1500,Z2437,Z3773⟩,⟨Z936,Z1784,(R (R Z2670 u36 36) u56 56),Z4001⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4151,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1107 85),Z2020,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z502,Z1334,(R u101 Z2320 101),Z3503⟩,⟨(R u79 Z775 79),Z1553,Z2511,Z3854⟩,⟨Z971,(R u100 Z1849 100),(R u120 Z2792 120),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4031,(R u1 Z5 1),(R u1 Z5 1)⟩,Z983,(R (R u100 Z1867 100) u116 116),Z2823⟩,⟨⟨(R u100 Z186 100),Z4161,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1128,(R u100 Z2044 100),(R u121 Z3144 121)⟩,⟨(R u12 Z516 12),Z1339,(R u62 (R u42 Z2335 42) 62),Z3521⟩,⟨(R u12 Z790 12),(R u32 Z1562 32),Z2544,Z3899⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,Z1017,(R u101 Z1896 101),(R u120 Z2893 120)⟩,⟨(R u79 Z335 79),(R u85 Z1169 85),(R u57 (R u42 Z2070 42) 57),Z3231⟩,⟨(R u12 Z567 12),(R Z1391 u123 123),Z2385,Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2591 u116 116),Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨Z405,(R u120 Z1224 120),Z2188,(R (R Z3313 u96 96) u126 126)⟩,⟨(R Z669 u69 69),(R u21 Z1461 21),Z2416,Z3694⟩,⟨Z921,(R u42 Z1730 42),(R (R Z2620 u59 59) u179 179),Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4135,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R Z1983 u167 167),(R u121 Z2981 121)⟩,⟨(R u12 Z460 12),(R u121 Z1280 121),(R u100 Z2257 100),Z3427⟩,⟨(R u79 Z755 79),(R u32 Z1511 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3800⟩,⟨Z946,(R u100 Z1797 100),(R u37 (R u21 Z2719 21) 37),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4037,(R u1 Z16 1),(R u1 Z16 1)⟩,Z989,(R u37 Z1873 37),(R Z2830 u56 56)⟩,⟨Z284,(R u21 Z1133 21),(R u100 Z2048 100),(R u62 Z3167 62)⟩,⟨Z528,Z1358,(R u62 Z2343 62),Z3545⟩,⟨(R u12 Z795 12),(R u79 Z1591 79),Z2551,Z3904⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,Z1905,(R u120 Z2900 120)⟩,⟨(R Z349 u69 69),Z1182,(R u121 Z2102 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1424,Z2394,Z3644⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2597,Z3948⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1052 21),(R u101 Z1941 101),(R u121 Z2932 121)⟩,⟨(R u1 Z414 1),(R u57 Z1239 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨Z700,(R u85 Z1475 85),(R u79 Z2421 79),Z3754⟩,⟨Z925,(R u100 Z1751 100),(R (R Z2642 u116 116) u123 123),Z3990⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4141,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R (R Z3099 u116 116) u123 123)⟩,⟨(R u42 (R u12 Z472 12) 42),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3488⟩,⟨(R u79 Z764 79),(R u62 (R u32 Z1516 32) 62),Z2483,Z3817⟩,⟨Z957,(R u100 Z1801 100),(R u101 (R u85 Z2745 85) 101),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R u37 Z1885 37),(R u120 Z2840 120)⟩,⟨Z290,(R u21 Z1144 21),Z2052,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z551 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2349 62),Z3557⟩,⟨(R u79 Z807 79),Z1597,(R (R Z2562 u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1032,(R u37 Z1909 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R Z375 u136 136),(R u32 Z1196 32),(R u42 Z2122 42),(R Z3259 u123 123)⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z1443 u76 76) u96 96),(R Z2407 u15 15),Z3661⟩,⟨Z897,(R u37 (R u1 Z1677 1) 37),Z2607,Z3954⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1061 85),(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨(R Z429 u137 137),(R u57 Z1251 57),Z2214,Z3327⟩,⟨Z717,(R u85 Z1490 85),(R u79 Z2427 79),Z3765⟩,⟨Z929,Z1765,Z2651,Z3998⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4147,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1104 85),(R u101 Z2000 101),Z3105⟩,⟨(R u42 Z478 42),Z1327,(R Z2299 u173 173),Z3496⟩,⟨(R u79 Z772 79),Z1543,Z2487,Z3823⟩,⟨Z968,(R u100 Z1845 100),(R u62 Z2771 62),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4049,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1891 101),Z2850⟩,⟨(R Z298 u69 69),(R u85 Z1159 85),(R u120 (R u100 Z2056 100) 120),Z3211⟩,⟨(R u79 Z557 79),Z1381,(R (R Z2380 u106 106) u126 126),Z3608⟩,⟨Z830,(R u32 Z1608 32),(R (R Z2567 u58 58) u178 178),Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1039 u116 116),(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨Z400,(R u120 Z1215 120),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u120 Z3295 120)⟩,⟨(R u79 Z648 79),(R u21 Z1449 21),(R u79 Z2412 79),Z3668⟩,⟨Z904,(R u101 (R u65 Z1703 65) 101),(R (R Z2616 u59 59) u179 179),Z3960⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u37 Z1971 37),(R u121 Z2944 121)⟩,⟨(R u65 Z447 65),(R u121 Z1268 121),(R Z2221 u123 123),Z3372⟩,⟨Z721,(R u32 Z1501 32),Z2439,Z3774⟩,⟨Z941,Z1785,(R (R Z2672 u36 36) u56 56),Z4002⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4153,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1108 85),Z2026,(R u57 Z3117 57)⟩,⟨(R (R Z507 u76 76) u106 106),Z1335,Z2325,Z3505⟩,⟨(R u79 Z776 79),(R u32 Z1554 32),(R u121 Z2516 121),Z3866⟩,⟨Z972,(R u100 Z1853 100),(R u120 Z2795 120),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4033,(R u1 Z7 1),(R u1 Z7 1)⟩,Z984,(R (R u100 Z1868 100) u116 116),Z2824⟩,⟨⟨(R Z188 u76 76),Z4166,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1129,(R u120 Z2045 120),(R u121 Z3150 121)⟩,⟨(R u12 Z520 12),Z1340,(R u42 Z2340 42),Z3522⟩,⟨(R u32 Z791 32),Z1566,Z2545,Z3900⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4057,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,(R u101 Z1898 101),(R u120 Z2894 120)⟩,⟨(R u79 Z343 79),(R u85 Z1170 85),(R u57 (R u42 Z2074 42) 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z570 12),(R Z1392 u123 123),Z2387,Z3639⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2592,Z3944⟩⟩,⟨⟨⟨Z87,Z4093,Z87,Z87⟩,(R u21 Z1048 21),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨Z406,(R u120 Z1227 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317⟩,⟨Z671,(R u21 Z1462 21),(R u79 Z2417 79),Z3696⟩,⟨Z922,(R u42 Z1732 42),Z2636,Z3985⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u101 Z1985 101),Z3052⟩,⟨(R u42 (R u12 Z463 12) 42),Z1288,(R u100 Z2266 100),Z3441⟩,⟨(R u79 Z756 79),(R u62 (R u32 Z1513 32) 62),Z2467,Z3810⟩,⟨Z953,(R u100 Z1798 100),(R u37 (R u21 Z2720 21) 37),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4040,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,(R u37 Z1875 37),(R u120 Z2837 120)⟩,⟨Z285,(R u21 Z1140 21),(R u120 (R u100 Z2049 100) 120),(R u62 Z3168 62)⟩,⟨Z532,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 Z2345 62),Z3550⟩,⟨(R u32 (R u12 Z796 12) 32),Z1592,Z2553,Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1026,(R u37 Z1906 37),(R u120 Z2905 120)⟩,⟨Z353,(R u32 Z1187 32),(R u121 Z2106 121),Z3239⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1429,Z2399,Z3645⟩,⟨Z883,Z1659,Z2600,Z3951⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4101,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1057 21),Z1957,(R u121 Z2933 121)⟩,⟨(R u1 Z417 1),(R u57 Z1242 57),Z2198,Z3322⟩,⟨Z702,(R u85 Z1482 85),(R u79 Z2424 79),Z3755⟩,⟨Z926,(R u100 Z1754 100),(R (R Z2644 u116 116) u123 123),Z3991⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4142,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R (R Z3100 u116 116) u123 123)⟩,⟨(R u42 (R u12 Z474 12) 42),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3491⟩,⟨(R u79 Z766 79),(R u62 Z1518 62),Z2484,Z3818⟩,⟨Z959,Z1809,(R u101 (R u85 Z2746 85) 101),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R u37 (R Z1888 u5 5) 37),(R u120 Z2841 120)⟩,⟨Z291,(R Z1154 u151 151),(R u120 Z2053 120),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z554,Z1372,Z2359,Z3559⟩,⟨(R u79 Z812 79),(R u79 Z1598 79),(R (R Z2563 u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1036,(R u37 Z1910 37),(R u120 Z2909 120)⟩,⟨Z382,(R u32 Z1199 32),(R u42 Z2126 42),(R Z3260 u123 123)⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1445 u76 76) u96 96),(R Z2408 u15 15),Z3663⟩,⟨Z898,(R u37 (R u1 Z1678 1) 37),Z2610,Z3955⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨(R u65 Z434 65),(R u57 Z1254 57),(R Z2217 u123 123),Z3328⟩,⟨Z718,(R u85 Z1493 85),(R u79 Z2428 79),Z3767⟩,⟨Z930,Z1782,Z2656,Z3999⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4148,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1105 85),Z2009,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u42 Z479 42),Z1328,(R u101 Z2310 101),Z3500⟩,⟨(R u79 Z773 79),(R (R Z1548 u96 96) u126 126),Z2488,Z3824⟩,⟨Z969,(R u100 Z1846 100),(R Z2776 u56 56),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1892 101),Z2858⟩,⟨Z306,(R u85 Z1166 85),(R u120 Z2057 120),Z3225⟩,⟨Z558,Z1384,(R (R Z2381 u106 106) u126 126),Z3610⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1609 32),(R Z2588 u116 116),Z3917⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1040 u116 116),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨Z401,(R u120 Z1218 120),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3296⟩,⟨Z651,(R u21 Z1452 21),Z2413,Z3670⟩,⟨Z906,(R u101 (R u65 Z1704 65) 101),(R Z2617 u179 179),Z3981⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R u37 Z1972 37),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u65 Z450 65),(R u121 Z1271 121),(R Z2222 u123 123),Z3375⟩,⟨Z722,(R u32 Z1503 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3793⟩,⟨Z943,(R Z1787 u36 36),Z2700,Z4003⟩⟩,⟨⟨⟨Z179,Z4156,Z179,Z179⟩,(R u85 Z1109 85),(R (R Z2034 u36 36) u56 56),(R u57 Z3118 57)⟩,⟨(R (R Z509 u76 76) u106 106),Z1336,Z2329,Z3506⟩,⟨Z777,(R u32 Z1557 32),Z2537,Z3868⟩,⟨Z979,(R u100 Z1855 100),Z2798,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4034,(R u1 Z10 1),(R u1 Z10 1)⟩,Z985,(R (R u100 Z1869 100) u116 116),(R Z2827 u56 56)⟩,⟨(R Z270 u5 5),(R u21 Z1130 21),Z2046,(R Z3155 u126 126)⟩,⟨(R u12 Z521 12),Z1341,(R u62 (R u42 Z2341 42) 62),Z3524⟩,⟨(R u32 Z793 32),Z1571,Z2547,Z3901⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4058,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,(R u101 Z1901 101),(R u120 Z2895 120)⟩,⟨(R u79 Z344 79),(R u85 Z1171 85),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z576 12),(R Z1393 u123 123),Z2388,Z3641⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2593 u116 116),Z3945⟩⟩,⟨⟨⟨Z88,Z4094,Z88,Z88⟩,(R u21 Z1049 21),(R u101 Z1939 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z408 1),(R Z1229 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318⟩,⟨(R Z697 u142 142),(R u21 Z1464 21),(R u79 Z2418 79),Z3752⟩,⟨Z923,(R Z1735 u36 36),Z2639,Z3986⟩⟩,⟨⟨⟨Z139,Z4138,Z139,Z139⟩,(R u21 Z1078 21),(R u101 Z1986 101),Z3090⟩,⟨(R u42 Z469 42),Z1293,(R (R Z2272 u76 76) u106 106),Z3447⟩,⟨(R u79 Z761 79),(R u32 Z1514 32),Z2473,Z3811⟩,⟨Z954,(R u100 Z1799 100),(R u101 (R u85 Z2736 85) 101),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,(R u37 Z1879 37),(R u120 Z2838 120)⟩,⟨Z287,(R u21 Z1142 21),(R u100 Z2050 100),(R u62 Z3178 62)⟩,⟨(R Z538 u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 (R u42 Z2346 42) 62),Z3553⟩,⟨(R u32 Z797 32),(R u79 Z1595 79),Z2557,Z3908⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,(R u37 Z1907 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨Z372,(R u32 Z1190 32),(R u121 Z2109 121),Z3246⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1435,(R Z2404 u15 15),Z3649⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),Z2604,Z3952⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4102,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u121 Z2934 121)⟩,⟨(R u1 Z420 1),(R u57 Z1245 57),Z2201,Z3323⟩,⟨Z705,(R u85 Z1487 85),Z2425,Z3756⟩,⟨Z927,Z1757,(R (R Z2645 u116 116) u123 123),Z3992⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4143,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R (R Z3102 u116 116) u123 123)⟩,⟨(R u42 (R u12 Z475 12) 42),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3493⟩,⟨(R u79 Z770 79),(R u62 Z1519 62),Z2485,Z3820⟩,⟨Z962,Z1811,Z2753,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1889 101),(R u120 Z2842 120)⟩,⟨Z293,(R u85 Z1156 85),(R u120 (R u100 Z2054 100) 120),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u79 Z555 79),Z1373,Z2370,Z3560⟩,⟨Z818,(R u79 Z1599 79),(R (R Z2565 u58 58) u178 178),Z3912⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1037 u116 116),(R u37 Z1911 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨Z385,(R Z1205 u56 56),(R u42 Z2135 42),(R Z3262 u123 123)⟩,⟨(R u79 Z645 79),(R (R Z1446 u76 76) u96 96),Z2409,Z3665⟩,⟨Z899,(R u101 (R u65 Z1692 65) 101),Z2613,Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨(R u65 Z441 65),Z1256,(R Z2219 u123 123),Z3353⟩,⟨Z719,Z1496,Z2435,Z3769⟩,⟨Z932,Z1783,Z2662,Z4000⟩⟩,⟨⟨⟨Z173,Z4149,Z173,Z173⟩,(R u85 Z1106 85),Z2011,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z491,Z1332,(R u101 Z2316 101),Z3501⟩,⟨(R u79 Z774 79),(R (R Z1550 u96 96) u126 126),(R u57 Z2490 57),Z3825⟩,⟨Z970,(R u100 Z1848 100),(R u120 Z2791 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1894 101),(R u120 Z2887 120)⟩,⟨(R u79 Z331 79),(R u85 Z1167 85),Z2064,Z3226⟩,⟨(R Z562 u76 76),(R Z1389 u123 123),Z2382,Z3613⟩,⟨(R u21 (R u1 Z842 1) 21),(R u32 Z1614 32),(R Z2589 u116 116),Z3941⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4090,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1041 u116 116),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨Z403,Z1220,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u120 Z3298 120)⟩,⟨Z654,(R u21 Z1456 21),Z2414,Z3689⟩,⟨Z908,Z1712,(R (R Z2618 u59 59) u179 179),Z3982⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4133,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1073 85),(R u37 Z1973 37),(R u121 Z2974 121)⟩,⟨Z455,(R u121 Z1274 121),(R u100 Z2254 100),Z3380⟩,⟨Z723,(R u62 (R u32 Z1504 32) 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3794⟩,⟨Z944,(R Z1788 u36 36),(R u37 (R u21 Z2710 21) 37),Z4004⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4157,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1111 85),(R u100 Z2042 100),(R u57 Z3124 57)⟩,⟨Z512,Z1337,(R u42 Z2330 42),Z3517⟩,⟨(R u12 Z788 12),(R u32 Z1558 32),Z2541,Z3896⟩,⟨Z980,(R u100 Z1859 100),(R Z2804 u126 126),Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
