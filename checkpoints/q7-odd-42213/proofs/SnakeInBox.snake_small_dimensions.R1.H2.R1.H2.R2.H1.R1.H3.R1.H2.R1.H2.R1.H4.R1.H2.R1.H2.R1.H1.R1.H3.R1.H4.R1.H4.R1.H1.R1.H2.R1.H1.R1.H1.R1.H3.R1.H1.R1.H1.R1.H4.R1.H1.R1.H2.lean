import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2503408 : Store4 := (node (node (node (node (node (lf 57349) (lf 62126769446959) (lf 9076798002144061571222) (lf 8523825262)) (node (lf 13892968591) (lf 4094124083) (lf 17114587355) (lf 3195179)) (node (lf 155037179535378) (lf 125907840311429) (lf 132506789388457) (lf 117657408552976)) (node (lf 819750800968704134) (lf 13893165199) (lf 141303419363561) (lf 123159664394326))) (node (node (lf 11074117765) (lf 132504104607919) (lf 6376087635) (lf 141304359002353)) (node (lf 696339) (lf 139101174472891) (lf 141302345441489) (lf 3293509)) (node (lf 1297089471455625232) (lf 117661570228358) (lf 13429788191944442740780) (lf 131951596797976)) (node (lf 8560081976655523119240) (lf 132506252353743) (lf 2023651) (lf 138553901154406))) (node (node (lf 11208417415) (lf 450611) (lf 12839492372788973043788) (lf 3195139)) (node (lf 10256777044238822162438) (lf 12819292335) (lf 59930162274341) (lf 3195229)) (node (lf 6778331173) (lf 1794255) (lf 62129856897071) (lf 116559507521576)) (node (lf 4094009381) (lf 12470404365078758055954) (lf 1144050110474928310) (lf 4094009381))) (node (node (lf 2751668233) (lf 3691298838) (lf 69825364451415) (lf 3195163)) (node (lf 1253401) (lf 9445602264933595545760) (lf 60480052543526) (lf 3342701)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 140203773452463) (lf 139650191573046)) (node (lf 7449468967) (lf 118761551708356) (lf 68727732019261) (lf 7449468967)))) (node (node (node (lf 1204357) (lf 62125695672361) (lf 123709622509781) (lf 141304358953199)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 1843297) (lf 3178801)) (node (lf 14966841505) (lf 1630279) (lf 131957033566376) (lf 131951059927056)) (node (lf 22542605918217) (lf 1712209) (lf 8892402629997261095088) (lf 138552827412566))) (node (node (lf 1105927) (lf 132503030833321) (lf 14967070875) (lf 141304358904001)) (node (lf 696325) (lf 106115691405495) (lf 9445746397716005191840) (lf 3293511)) (node (lf 15100813465) (lf 4765294601) (lf 139104396091597) (lf 1490998)) (node (lf 385069) (lf 123709085556881) (lf 2056403) (lf 139654889193596))) (node (node (lf 1122313) (lf 3691405331) (lf 123709890928845) (lf 3293443)) (node (lf 10268893319) (lf 1581121) (lf 59380406452260) (lf 3342685)) (node (lf 6778298373) (lf 6241787981) (lf 69826438291503) (lf 126455112319016)) (node (lf 12685025453) (lf 14698602707) (lf 8389615675) (lf 12685025453))) (node (node (lf 84122371432581) (lf 9076653869361651925142) (lf 12913288357382577635406) (lf 3244321)) (node (lf 2214797321) (lf 1613893) (lf 131407277777063) (lf 3285391)) (node (lf 56628003266567) (lf 7449747535) (lf 1144045712428351662) (lf 125357211287616)) (node (lf 16040468655) (lf 52232641470535) (lf 68727664771132) (lf 16040468655)))) (node (node (node (lf 73733) (lf 62125695639569) (lf 123159866687700) (lf 140204578824383)) (node (lf 7674638256168252833928) (lf 4362575931) (lf 53332555735073) (lf 3326257)) (node (lf 999903581619536014) (lf 6912925767) (lf 62129722662957) (lf 92369177608216)) (node (lf 22542538801160) (lf 6510223437) (lf 1007715) (lf 131956428636256))) (node (node (lf 2617434119) (lf 106114751733905) (lf 68725987057755) (lf 141304224555201)) (node (lf 47830433718291) (lf 12953575607) (lf 1859683) (lf 3244363)) (node (lf 106113677861009) (lf 5369282568) (lf 139104127590573) (lf 1835104)) (node (lf 1433773) (lf 1080987069898670224) (lf 1728691) (lf 1433773))) (node (node (lf 1677795335) (lf 499763) (lf 1135030266232520908) (lf 3178761)) (node (lf 118207768879239) (lf 4362469408) (lf 1044961022799544484) (lf 3342687)) (node (lf 125905424130181) (lf 7315628109) (lf 13503584176538181550126) (lf 105565330604086)) (node (lf 15906218149) (lf 6241820755) (lf 13946306041455445753914) (lf 15906218149))) (node (node (lf 95117487743109) (lf 106115288719529) (lf 123710025162959) (lf 3309861)) (node (lf 119309428072601) (lf 6778691653) (lf 9076870068535266394278) (lf 3219847)) (node (lf 10847144912193109417990) (lf 7449862223) (lf 62129856716849) (lf 139650862661696)) (node (lf 12819226767) (lf 51682885648454) (lf 1153060609606910172) (lf 12819226767)))) (node (node (node (lf 4630814725) (lf 106114751783081) (lf 1794139) (lf 9445881521099733975230)) (node (lf 679955) (lf 8389140541) (lf 53332488618016) (lf 3350935)) (node (lf 53328528744465) (lf 56630687883271) (lf 68726792429645) (lf 117657945423896)) (node (lf 128105521160359) (lf 6510223377) (lf 811059) (lf 131956697071716))) (node (node (lf 11208302727) (lf 8855301943827497320616) (lf 68725987057741) (lf 1157564758318907584)) (node (lf 47832446984211) (lf 17114341567) (lf 1876069) (lf 3211601)) (node (lf 1351717) (lf 745551) (lf 1135037413527748780) (lf 2064508)) (node (lf 1417261) (lf 6107603027) (lf 17114783927) (lf 1417261))) (node (node (lf 1677795333) (lf 1499191) (lf 69825498701915) (lf 3227925)) (node (lf 12282159239) (lf 106115557105825) (lf 61029808365607) (lf 3342691)) (node (lf 1368103) (lf 14832738501) (lf 140203907735759) (lf 125356540198966)) (node (lf 1433647) (lf 121510599237843) (lf 17114816731) (lf 1433647))) (node (node (lf 13892722831) (lf 105565532897448) (lf 15101321423) (lf 3227943)) (node (lf 972878685320454294) (lf 46734412128261) (lf 9076870067985174806694) (lf 92368640737296)) (node (lf 127005875314855) (lf 14966989007) (lf 508967238280806448) (lf 126458065109076)) (node (lf 1450033) (lf 119311441649815) (lf 1153060608667254972) (lf 1450033))))) (node (node (node (node (lf 155653) (lf 62125695688721) (lf 9076770979996205891734) (lf 8523825246)) (node (lf 927837190414786694) (lf 8254890043) (lf 140202699579599) (lf 3244331)) (node (lf 14698373275) (lf 125908377182341) (lf 131957033582820) (lf 123154966773776)) (node (lf 1035923583082487942) (lf 16040845519) (lf 132507057660081) (lf 125358687682646))) (node (node (lf 13221601413) (lf 132503030849681) (lf 8255168603) (lf 141304359002337)) (node (lf 204805) (lf 139101174472877) (lf 141302345441441) (lf 3342661)) (node (lf 1297089473536073744) (lf 126457663250566) (lf 139104396091621) (lf 138548666662936)) (node (lf 8560118005452542083208) (lf 123709085573265) (lf 2023635) (lf 139653412798566))) (node (node (lf 13355901063) (lf 483379) (lf 123709890978005) (lf 3227907)) (node (lf 10268893331) (lf 140200551833775) (lf 59380406698052) (lf 3244381)) (node (lf 55528088969221) (lf 14631420108) (lf 69826572574799) (lf 117659019165736)) (node (lf 7315234853) (lf 14430150867) (lf 2056315) (lf 7315234853))) (node (node (lf 79790579942186610048679940) (lf 100617327796375) (lf 69825364418639) (lf 3244315)) (node (lf 2214797335) (lf 9445602264933595480224) (lf 56631426072614) (lf 3162479)) (node (lf 56628540153895) (lf 1695823) (lf 140203773255855) (lf 116561118134336)) (node (lf 495422350444249102) (lf 120960574963908) (lf 68726792364093) (lf 495422350444249102)))) (node (node (node (lf 1204359) (lf 62126769446957) (lf 119311441764505) (lf 141304358887647)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 53332690051153) (lf 3211569)) (node (lf 855771900466610318) (lf 5839118407) (lf 1941613) (lf 138548129792016)) (node (lf 26940786663433) (lf 6510223439) (lf 9445818464107209818288) (lf 139652339056726))) (node (node (lf 1543577607) (lf 106114751766673) (lf 9224371956933029675162) (lf 141304358772929)) (node (lf 1243039678253383684) (lf 12953575611) (lf 9445746397716005126304) (lf 3342663)) (node (lf 12953329809) (lf 5436399625) (lf 139104396091565) (lf 1572928)) (node (lf 483373) (lf 132505178579089) (lf 2056371) (lf 483373))) (node (node (lf 22541129293831) (lf 12550856883) (lf 139103322218709) (lf 3318163)) (node (lf 12282175639) (lf 35738221944865) (lf 130307766132933) (lf 3211615)) (node (lf 10773348923201055662084) (lf 7315529805) (lf 13503584177088541540430) (lf 131952670539816)) (node (lf 15906250925) (lf 14430134419) (lf 8523833435) (lf 15906250925))) (node (node (lf 92918464454789) (lf 9076626847213796245654) (lf 123710025195735) (lf 3326241)) (node (lf 17593863946248) (lf 5704884293) (lf 128108608413863) (lf 3342703)) (node (lf 56628540137479) (lf 6375989319) (lf 1974385) (lf 126456722931776)) (node (lf 12819226791) (lf 52232641470487) (lf 68726725247036) (lf 12819226791)))) (node (node (node (lf 4630585349) (lf 62126769446929) (lf 119311374647448) (lf 140203773386943)) (node (lf 1204243) (lf 68723839311931) (lf 53332622934096) (lf 3178813)) (node (lf 999903581216882830) (lf 5839052807) (lf 68727060930637) (lf 100065759117336)) (node (lf 26391030841352) (lf 7583965261) (lf 1007699) (lf 138553498501216))) (node (node (lf 4764917767) (lf 132504104607913) (lf 68725718605909) (lf 141303419248833)) (node (lf 30238247673863) (lf 140200686117047) (lf 6913040483) (lf 3260747)) (node (lf 123705863905425) (lf 5369266184) (lf 130307497500845) (lf 1867876)) (node (lf 1532077) (lf 1080987069898653840) (lf 1126035161941164210) (lf 1532077))) (node (node (lf 2751537159) (lf 417829) (lf 1135028616763703500) (lf 3211529)) (node (lf 118209782161559) (lf 35738154827808) (lf 1062975421309026468) (lf 3162467)) (node (lf 125905692565637) (lf 14027432133) (lf 140203907735783) (lf 116560447045686)) (node (lf 12684992653) (lf 5704933445) (lf 17114833147) (lf 12684992653))) (node (node (lf 112161729912964) (lf 106115288719513) (lf 140202833862871) (lf 3326245)) (node (lf 119309428007049) (lf 5704818693) (lf 8781695141208057757862) (lf 3342715)) (node (lf 100617059377319) (lf 7449731087) (lf 62129722499121) (lf 117661971955796)) (node (lf 16040583343) (lf 51682885648406) (lf 1153060609606910140) (lf 16040583343)))) (node (node (node (lf 9463472261) (lf 97318524493969) (lf 6376104027) (lf 9445881521099197104318)) (node (lf 12013756563) (lf 68723839311917) (lf 141302345490649) (lf 3178821)) (node (lf 53330676293657) (lf 12027736550504854511622) (lf 68726792429613) (lf 123155503644696)) (node (lf 101716168319113) (lf 7583965201) (lf 679987) (lf 138553766936676))) (node (node (lf 13355786375) (lf 8855301943827497287824) (lf 68725718556749) (lf 1157563658807279808)) (node (lf 47832446984199) (lf 12819325111) (lf 59930162520133) (lf 3162451)) (node (lf 3020234789) (lf 181425459019852) (lf 1957999) (lf 2080894)) (node (lf 3288703013) (lf 5704933395) (lf 16577781975) (lf 3288703013))) (node (node (lf 2751537157) (lf 3691397158) (lf 53332690001999) (lf 3326229)) (node (lf 14429642887) (lf 141300197728433) (lf 56631493189671) (lf 3178861)) (node (lf 30239724216359) (lf 15906480325) (lf 140203907735727) (lf 126456051843126)) (node (lf 3288719399) (lf 121510599237829) (lf 17114816699) (lf 3288719399))) (node (node (lf 113811198713999) (lf 101717040758936) (lf 17114603743) (lf 3309863)) (node (lf 972878684850667656) (lf 11953940565911115702276) (lf 132506789404901) (lf 100065222246416)) (node (lf 127005875364007) (lf 16040730831) (lf 62129789599792) (lf 131955623329876)) (node (lf 35737416622121) (lf 118211661586583) (lf 2089087) (lf 35737416622121))))) (node (node (node (node (lf 141838207991812) (lf 35737416605737) (lf 9076798002144061472918) (lf 8523726942)) (node (lf 26940249612297) (lf 549472143847866394) (lf 17114587351) (lf 3309867)) (node (lf 119859250946194) (lf 116561924366468) (lf 128108541542568) (lf 125353990062096)) (node (lf 1384489) (lf 14966972559) (lf 9445818464107210014928) (lf 126458199326806))) (node (node (lf 13221798021) (lf 106114751766697) (lf 6376087579) (lf 141304359002305)) (node (lf 5704458245) (lf 105565801365676) (lf 9445746397716005191888) (lf 3162439)) (node (lf 10805780625) (lf 126458200121478) (lf 132507057823949) (lf 139648178307096)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 2023603) (lf 138554572243056))) (node (node (lf 13356032135) (lf 417811) (lf 139103322218715) (lf 3252619)) (node (lf 100615582834835) (lf 17114325175) (lf 59380406698020) (lf 3277149)) (node (lf 3020201989) (lf 1679437) (lf 69826572574767) (lf 123156577386536)) (node (lf 7315365933) (lf 14698586323) (lf 8523849851) (lf 7315365933))) (node (node (lf 84122371432583) (lf 7010591510958326464662) (lf 12913153249393756520526) (lf 3178785)) (node (lf 1677910025) (lf 9445602264933327044768) (lf 60480052314150) (lf 3211631)) (node (lf 56627600613383) (lf 5436465223) (lf 1080995317645164718) (lf 117660629778496)) (node (lf 11879702695) (lf 120960776315076) (lf 68727664902236) (lf 11879702695)))) (node (node (node (lf 9798992004) (lf 35737416572945) (lf 123709622509721) (lf 141304358887615)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 53332690051105) (lf 3244337)) (node (lf 999887088542466190) (lf 6912860231) (lf 68727060930661) (lf 139647641436176)) (node (lf 26940786647049) (lf 7583965263) (lf 9445818464106941382832) (lf 125359358771296))) (node (node (lf 2617319431) (lf 132504104607917) (lf 1810525) (lf 141304224686305)) (node (lf 1237015) (lf 140200686117051) (lf 9445746397715736690848) (lf 3162443)) (node (lf 15100813457) (lf 5369282628) (lf 132507057627309) (lf 1736788)) (node (lf 483375) (lf 132506252353681) (lf 1859795) (lf 483375))) (node (node (lf 1140924423) (lf 12282388627) (lf 139103322218701) (lf 3326211)) (node (lf 14429659287) (lf 4362567728) (lf 1062977070778040516) (lf 3244383)) (node (lf 95119098552453) (lf 6241755205) (lf 13503521126143398363182) (lf 138549740404776)) (node (lf 12684992677) (lf 981902380739747986) (lf 8523833403) (lf 12684992677))) (node (node (lf 92919001325701) (lf 9076653869361651826838) (lf 140202833862875) (lf 3178789)) (node (lf 119309428007063) (lf 6778626117) (lf 131407143297191) (lf 3252619)) (node (lf 10846928735012546469894) (lf 7449731143) (lf 62129856946257) (lf 131954281152576)) (node (lf 11745419407) (lf 47834326425623) (lf 139105067180221) (lf 11745419407)))) (node (node (node (lf 303109) (lf 91880723694654925561987088) (lf 123159866687640) (lf 9445881521099734106334)) (node (lf 188435) (lf 8389107771) (lf 53332622934048) (lf 3244349)) (node (lf 1318945) (lf 6912794631) (lf 68727060930605) (lf 105563317338136)) (node (lf 26391030824968) (lf 62128917192781) (lf 1007667) (lf 139653010145376))) (node (node (lf 4765048839) (lf 132503030800529) (lf 53332555767885) (lf 1157564759124345056)) (node (lf 47830433718279) (lf 12953575599) (lf 194620404039779) (lf 3293515)) (node (lf 123708011454617) (lf 647245) (lf 1080994217999302828) (lf 1884262)) (node (lf 1532079) (lf 1728595) (lf 17114783975) (lf 1532079))) (node (node (lf 1140924421) (lf 499749) (lf 1826911) (lf 3293449)) (node (lf 14429642899) (lf 106115691421881) (lf 1062977070777794724) (lf 3228003)) (node (lf 94569275629700) (lf 14832771277) (lf 132507192058063) (lf 117659958689846)) (node (lf 15906349229) (lf 6241820741) (lf 16980599003) (lf 15906349229))) (node (node (lf 9731956871) (lf 101717107875993) (lf 15101321431) (lf 3162407)) (node (lf 828750302635278472) (lf 6778560517) (lf 9076843046387410583718) (lf 83572547584016)) (node (lf 127005338443943) (lf 4058707078566841466894) (lf 62129789829200) (lf 123159530176596)) (node (lf 16040452239) (lf 47834259308566) (lf 1153060609606779068) (lf 16040452239)))) (node (node (node (lf 11074084997) (lf 132503030849705) (lf 6241869907) (lf 9445881518900173848766)) (node (lf 204819) (lf 8389107757) (lf 141302345490593) (lf 3195205)) (node (lf 53330676293649) (lf 127008023109831) (lf 13429734148748914294828) (lf 125354526933016)) (node (lf 6789194545579406164104) (lf 62128917192721) (lf 67076786634802) (lf 139653278580836))) (node (node (lf 11208351879) (lf 8855301943827363070096) (lf 12839366271999406669900) (lf 3162371)) (node (lf 10256632912558071889926) (lf 140200551866551) (lf 59930162520101) (lf 3277139)) (node (lf 55528357437477) (lf 1695949) (lf 69826572574823) (lf 100066832859176)) (node (lf 4094042157) (lf 6107619411) (lf 16577781943) (lf 4094042157))) (node (node (lf 1677860873) (lf 3691397142) (lf 69825498701911) (lf 3277079)) (node (lf 14429905047) (lf 7121298999747529801888) (lf 61029808136231) (lf 3244397)) (node (lf 25841275035655) (lf 13758931085) (lf 132507191861423) (lf 131953610063926)) (node (lf 7449485359) (lf 990910679573217476) (lf 2072701) (lf 7449485359))) (node (node (lf 11745222791) (lf 105565532782744) (lf 140202699612375) (lf 3326247)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 128108608659625) (lf 105562780467216)) (node (lf 127005338427527) (lf 14966972615) (lf 62129655382064) (lf 138552693194836)) (node (lf 26941189333009) (lf 9076798002144061571270) (lf 69827243663455) (lf 26941189333009))))) (node (node (node (node (lf 1106053) (lf 26941055115281) (lf 9076798001593970114710) (lf 141304358985967)) (node (lf 114910844559503) (lf 12819341499) (lf 17114587343) (lf 3326251)) (node (lf 12819112087) (lf 125358017388676) (lf 131957033582760) (lf 126453501706256)) (node (lf 26940786663461) (lf 16040714383) (lf 9445818464107210014896) (lf 131955757547606))) (node (node (lf 882795696314450053) (lf 97318390276241) (lf 14967087323) (lf 141304358904033)) (node (lf 696345) (lf 138551150198956) (lf 8302034753247350751392) (lf 3211591)) (node (lf 12953329817) (lf 5436399685) (lf 132507057823917) (lf 1376296)) (node (lf 8560118009301034107016) (lf 132506252353741) (lf 2056419) (lf 139654083887216))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 139103053766869) (lf 3260675)) (node (lf 118207768879251) (lf 17114325167) (lf 55531914428452) (lf 3293533)) (node (lf 6778363941) (lf 5436448837) (lf 69826438291535) (lf 125355600674856)) (node (lf 11879686309) (lf 14295916691) (lf 8389615707) (lf 11879686309))) (node (node (lf 92919001325703) (lf 9076653869361651925158) (lf 12913288357932669026382) (lf 3211553)) (node (lf 18143619768329) (lf 9445602263833815416992) (lf 131407277777095) (lf 3244399)) (node (lf 56628540203047) (lf 6376005711) (lf 1144046262788145326) (lf 123158187999296)) (node (lf 12819243183) (lf 1761367) (lf 68727664902204) (lf 12819243183)))) (node (node (node (lf 1089541) (lf 62126769446953) (lf 123709622493337) (lf 141304358756543)) (node (lf 7674638256168252850312) (lf 1548349) (lf 53332689952801) (lf 3309873)) (node (lf 999903581619568790) (lf 5302181895) (lf 62129722662989) (lf 1245208)) (node (lf 26391030841380) (lf 62128917192783) (lf 9445818463007429755056) (lf 126458870415456))) (node (node (lf 4764803079) (lf 132503030833297) (lf 53332555817045) (lf 141304224686273)) (node (lf 30238247673875) (lf 106115691372719) (lf 9445746396616225063072) (lf 3195211)) (node (lf 15101075617) (lf 4698177544) (lf 139104127590605) (lf 1753174)) (node (lf 163831125229612) (lf 1080978823360118928) (lf 1859763) (lf 163831125229612))) (node (node (lf 22541666164743) (lf 102266796662930) (lf 139103053717709) (lf 3350935)) (node (lf 100615582834823) (lf 4362567712) (lf 1062977070778040484) (lf 3318163)) (node (lf 125905692598437) (lf 7315497029) (lf 13503584177088541343790) (lf 139649252048936)) (node (lf 11611185293) (lf 1744981) (lf 8255135803) (lf 11611185293))) (node (node (lf 92919001391241) (lf 9076653868811560468630) (lf 15101321435) (lf 3227941)) (node (lf 119307817394313) (lf 5167947781) (lf 9076870068535266394310) (lf 3187075)) (node (lf 10847144907794660253702) (lf 5302181903) (lf 62129856946225) (lf 138551351017536)) (node (lf 16040452263) (lf 52232641372183) (lf 139104127525053) (lf 16040452263)))) (node (node (node (lf 565253) (lf 91882494649641645491191824) (lf 123159866671256) (lf 9445881521099734106302)) (node (lf 417811) (lf 4362575917) (lf 53332622835744) (lf 3309885)) (node (lf 35736342700049) (lf 56630687948871) (lf 62129722466349) (lf 116558433779736)) (node (lf 92919941079177) (lf 7584096337) (lf 811091) (lf 126459138850916))) (node (node (lf 10134560903) (lf 132504104607889) (lf 68725987057749) (lf 1157564759124345024)) (node (lf 47832447000599) (lf 140200686117039) (lf 15504023779) (lf 3342667)) (node (lf 123708011454609) (lf 745549) (lf 1135039063399170220) (lf 1966192)) (node (lf 12483674284) (lf 5839167571) (lf 17114783959) (lf 12483674284))) (node (node (lf 22541666164741) (lf 4026941476) (lf 53332690034775) (lf 3178773)) (node (lf 118209782145171) (lf 106115691421873) (lf 1892455) (lf 3309923)) (node (lf 125355869642884) (lf 15906513101) (lf 132507192058031) (lf 123157516910646)) (node (lf 15906218125) (lf 50583239802948) (lf 16980598971) (lf 15906218125))) (node (node (lf 11745239183) (lf 106115288604825) (lf 140202833862863) (lf 3211559)) (node (lf 972865490711134344) (lf 55531042086981) (lf 9076870068535266164902) (lf 1179664)) (node (lf 100616656707719) (lf 14027448519) (lf 62129789829168) (lf 125358553464916)) (node (lf 8781505959783715618958) (lf 51682885550102) (lf 1139548160517701820) (lf 8781505959783715618958)))) (node (node (node (lf 13221568645) (lf 106114751783057) (lf 8255152219) (lf 9408965512754617893054)) (node (lf 5704458259) (lf 11658900736126696767532) (lf 141302345474265) (lf 3227973)) (node (lf 1297071879269580816) (lf 127008023044231) (lf 13429788193594314162220) (lf 126454038577176)) (node (lf 8560118009301034123428) (lf 101553901350691461298487312) (lf 2056439) (lf 131956831289446))) (node (node (lf 13355835527) (lf 1466419) (lf 12839492374438441861196) (lf 3187075)) (node (lf 10256777027746147745798) (lf 17114325179) (lf 55531981545509) (lf 3178845)) (node (lf 2751766533) (lf 1794253) (lf 62129856897103) (lf 105564391079976)) (node (lf 7315267629) (lf 5839151123) (lf 16577650871) (lf 7315267629))) (node (node (lf 2751602697) (lf 30239925518358) (lf 69825498701903) (lf 3293463)) (node (lf 118209782145159) (lf 9445602264933595545776) (lf 60480052543558) (lf 3309933)) (node (lf 56628003282983) (lf 15906611405) (lf 140203773452495) (lf 138550679928886)) (node (lf 3154436111) (lf 120960776315090) (lf 68727732019293) (lf 3154436111))) (node (node (lf 13892706439) (lf 1531963) (lf 14967070935) (lf 3162411)) (node (lf 972878685320454280) (lf 117111747289221) (lf 132506789404841) (lf 116557896908816)) (node (lf 127005875298439) (lf 16040714439) (lf 132507192107217) (lf 139652204838996)) (node (lf 62125695688745) (lf 8191327264458147414166) (lf 69827176546398) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9b23d5c31107e1 0x180a132c2650b4a 0xedc1f9426d8b8a 0x17942c983d68f5b) (w 0xab415b81b68f5f 0x1ec62c98602855b 0xff23d9c62b095d 0x97a3dac5b70906)) (q (w 0xfda3dbc4e30b32 0x56c12d47b98622 0x1a0c0a581af0f77 0x190c31f86450cda) (w 0x20a3dec0050c7a 0x16bc27847bf83ea 0x16a430a47c18b4a 0xf141ef47c38b46))) (q (q (w 0x1f1e2ca825c8f8b 0xf7a3e4c59b07e5 0x9723e5c5f10b52 0x174c2f847cd8482) (w 0x1f462db84008f9f 0x17142f447d3819a 0x30c064800c8fab 0xffc2d184048faf)) (q (w 0x934125810487ff 0x1c5431287ce880b 0x1c723ecc7250e46 0x4bc3b747db8a46) (w 0xad40db47dd8f26 0x12cc26f42ab8556 0x174c31285f48fbf 0x1da429187ce8fc3)))) (q (q (q (w 0x1f8e3b787710eda 0x1c8c39087db0fb1 0x1f6e37886ae8fb3 0x12a23f2c5d30be9) (w 0x4bc23d87e78c56 0x1fae16381b68fd3 0x42a3f6c2c504c9 0x165c26347ef858a)) (q (w 0x16e416282688fe3 0x1cfc13a87508fe7 0x9cc13b873c8feb 0x9c438a47f58fea) (w 0x1fde3fa87130e22 0x17fa3fcc5bf04d1 0x11d420047fb8b8a 0x1ffe2c985fe8ffb))) (q (q (w 0x1714300480187e2 0x20162e985f29007 0x1982403c6230fc9 0x6da330c6cb0de2) (w 0x9dc3934809844a 0x96a406c72b1017 0x148c2fc41df83be 0x192e325865e901f)) (q (w 0xcec34286cf0d69 0x156c0db465f835e 0x204e15082a31023 0xdbe1b783731001) (w 0xdce09382b905c9 0x1a1e0d7864f0d0d 0x9a240ac3c307bd 0x5dc13248178b72))))) (q (q (q (q (w 0x206e15c81109033 0x6da40ec599098d 0x12143e9481f8bae 0x208613a87288fa7) (w 0x71c0db48238e4e 0x209e29485f8904b 0x1d8a414c2bd036d 0x17e2415c775026a)) (q (w 0x172c301482d8a16 0x168c2d8826a905f 0x20ce2ea842a9063 0x12b2342c685035d) (w 0x181241ac12908f6 0xd641a148378a7a 0x12cc29e84de9073 0x4bc23d881a9077))) (q (q (w 0x33c062800c9037 0x20fe10982d2907b 0x210619d87db0dc9 0xba419648438a9a) (w 0x211e2ca8602908b 0x174c30a484984b6 0x1bd602f86f49097 0x1a0c426c6ed0c85)) (q (w 0x74429b484f800a 0x1ac2428c4cd09a2 0x213619d8005109a 0x95a429c5ab0c3d) (w 0x164426248558482 0x216622e83f090af 0x193242dc24104b5 0x165c261464d8c9e)))) (q (q (q (w 0x92c2d9464f87ae 0x217e0a0818e90bb 0xfc2430c24b036d 0x17142f24863876e) (w 0x219e0a084c690cb 0x21a63ac850d0eb9 0xd0a435c3970931 0x16342c383770a5a)) (q (w 0x16340e5858490db 0x14e62c2853910df 0x3aa438c5db036d 0xbc41eb4873815a) (w 0x21de1c4849890eb 0x190e32286430009 0x17a2322c061065d 0x1a1c37548798532))) (q (q (w 0x21f6178875890f7 0x9a243fc34f0bc9 0x6da440c17b10c2 0xe5c198488382ea) (w 0x6ba443c061110b 0xe6424c484f909e 0x222e1cb832c9113 0x96a341c683035d)) (q (w 0x1644261488d8b32 0x1ac6358833a911f 0xf5c448c5930bd1 0x2256178832c9127) (w 0x93a44bc20f10bd 0x14c4267409b8136 0x226e08d872a9133 0x1244ec43507ad)))))) (q (q (q (q (q (w 0xfda31ec63f0c7a 0x2cc075463f815a 0x22862e98616913f 0x1342451c42d07bd) (w 0x14342f248a58606 0x22a6162861e914f 0x17a2455c1410321 0xc0c1f248ad8b2a)) (q (w 0x22c603088aa915f 0x22ce3a1845d0e9d 0x22d61e3824d0b65 0x1cfa45bc2bf0c3d) (w 0x125a45cc75102f2 0x1a404448bb822a 0x22fe037808e917b 0x1002460c0490661))) (q (q (w 0xa742f348c38786 0x1f6c36548c58a2a 0x176c45b47db8676 0x231e0f68082916f) (w 0x1bea464c20d05a5 0x8d445f48cb8426 0x233617483e4917f 0xb3a467c3c307c1)) (q (w 0x166426248d1822a 0x16341ab858691a7 0x235e030819291ab 0xfd446cc59709bd) (w 0xb9c11582ac91b7 0xe6c19848dd85c2 0x238603b808e91bf 0x6da471c53d0bfd)))) (q (q (q (w 0x11c41fe48e58ac2 0x35c1e5840291cf 0x11cc30c48e98b7e 0x1862475c5bf0566) (w 0x12cc27048ed88f6 0x1a76378869c91df 0x23c6021804504d5 0x159a229c4530949)) (q (w 0x152432f48f386fe 0x165c27148f58a8e 0x23e625b84f091ef 0x15ea47dc59109bd) (w 0x8b415548fd8656 0x12b247fc2e105ce 0x11c425649018742 0x14342f349038742))) (q (q (w 0x241e18484f8920b 0x143426449098a76 0x243621683e49217 0x17c487c39b0665) (w 0xb9c11582aa9223 0x1dc0fb491385c2 0xabc11681b680ef 0x245617082e70552)) (q (w 0x245e259831109c5 0x17fa48cc8f707e9 0x10b43ea491b8a76 0x247e18484e2923b) (w 0x24862dc82b304cd 0x131a491c4091185 0x18ac475492585d2 0xc4447b83f091d7))))) (q (q (q (q (w 0x249e29185f291ef 0x2092494c31107e9 0xec27a482583ce 0x24b629e87fa9257) (w 0xcca497c5b509e9 0x1934002493185d2 0x13ec2dd84f48c9b 0x72c2694933896e)) (q (w 0x24de02f8332926b 0x9aa49cc39b0af9 0xc44272493b82fe 0x20a61618828927b) (w 0x15da49fc4730fa1 0x14ec30f49418a7a 0x83c10687089287 0x9940f68110928b))) (q (q (w 0x79413249478582 0x252e25984e29293 0x1e924a6c8710c2d 0xb924a7c70b0422) (w 0xf7a4a8c12f0556 0x7a443849538896 0xa8c15081b692ab 0x255c0f488a092af)) (q (w 0x256e25b84ee92b3 0x2526157894905c9 0x21c24aec2b104c9 0x257e30e86190ab6) (w 0x16d42a988b70fd6 0x25862d384d28fd7 0x21c40db82bf0c31 0x186c2cf861c92c7)))) (q (q (q (w 0x18761c387be8c37 0x26a3dfc03d118d 0x102c467409b851a 0x22062de8880851b) (w 0xdba463c12b1225 0xb6c4ac436f88c6 0x1926324800485b7 0x12320c6410009)) (q (w 0x19fc0d740058c8e 0x6be34081ae8c8f 0xcea33fc6ad0675 0x1acc19d46818d5e) (w 0x1abe35a833a8d5b 0xf0219dc6b70675 0x1aec1e046b38d7a 0x1ad636a84b48783))) (q (q (w 0x12d235bc6d90969 0x1b4c25a46bb8dae 0x174637985d0896b 0x1a9233ac6ef0ce9) (w 0x1bbc37146a58dde 0x191e37786468d7b 0xf0233fc6ef0cfd 0x1bbc25a43c18dde)) (q (w 0x1b0637886c0896b 0x6ba320c6f10c81 0x1bc434041af8de2 0x196637686588d03) (w 0x19e2337c6ed0cdd 0x1bb434f46798dda 0x1ad637686b48d3f 0x1ab2002c6e90009))))))) (q (q (q (q (q (q (w 0x1b3c32a46ad8dd2 0x1a8636786a08cab 0x1b1a354c6cf0d51 0x1b3c32446c78d9e) (w 0x1abe36786ae8c93 0x19f2339c6990ce5 0x1a6432d467d8d32 0x19ae34c866a8cb7)) (q (w 0x992348c6990d21 0xb5c16d46999102 0xb6e0a084c885af 0x1b3e0a0881d04ad) (w 0x1ce2369c4770685 0x16f427a46d58532 0xa9236cc1790daf 0x17c42c785d70452))) (q (q (w 0x1b8e28085230bf2 0x1ba629283a70b09 0x17d2369c46d0da5 0x1bbe29a86ed83aa) (w 0x190a378c829102d 0xfdc1df86f38626 0x1bbc2f8481d87e6 0x186c0e489548ddf)) (q (w 0xb9417086191103 0x244e2db84850572 0xb924aac14104ad 0xb5e4ab82d7056e) (w 0xf8a4acc2af05c9 0xb5c170496585d2 0x24142ca895485af 0x13e429d860092cf)))) (q (q (q (w 0x21aa4b4c5a70b86 0x16442f2496b8236 0xee4426496d898a 0xe5c199496f8776) (w 0x17d40e5881e92e3 0x594427481f8bf2 0x174c30c497382be 0x4e40ac818e92eb)) (q (w 0x8ac10f81b692ef 0x8ae0578642843f 0xcea4bcc459105d 0x15d24bdc38f072a) (w 0x1974060497d8a1e 0x170c2fa40c1800a 0x2606301842d12ff 0x19724c1c12b0e09))) (q (q (w 0x189439d4985800a 0x1abc36f8520930f 0x27c059864c9313 0x19324c5c0eb014a) (w 0x27c4c58057009e 0x2636124825c9317 0x56c341498f815e 0x264e21783d69323)) (q (w 0x265621784590929 0x16dc4cbc48512e9 0x266e402873a9333 0x20b24cec5b712e9) (w 0xae43b0499f885a 0x174c39d49a18562 0x9724d2c5f51347 0x35400649a78b36))))) (q (q (q (q (w 0xae44ce49a981b6 0x11024d5c625090a 0x106c4d6c67f0d7e 0x26c62ca825a935f) (w 0x25d24d9c16104bd 0x142c2ba49b58c4a 0x26e615c82e2936f 0x1caa4ddc7e10e75)) (q (w 0x2cc11549bd841e 0x3aa4dfc25f0457 0x14f42ba49c180c2 0x271615882e49387) (w 0xb424e3c5c51209 0x91c2ce49c98236 0x27362e485e89397 0x187a338c6490ce1))) (q (q (w 0x77430049cf8b6e 0x274e0ee860493a3 0x147a4eac6810d71 0x6fc4ebc67f0db6) (w 0x276e09c819093b3 0x26c60ed89b113a1 0x277610b86470d11 0x96a4efc1bf0a3d)) (q (w 0xb0403b49e1848e 0x212a4f1c55702f6 0xb144ba49e58c42 0x27a632686aa93cf) (w 0xb3a4f5c6211339 0x166427149ed851e 0x37c06b800c93df 0x1a46348833a93e3)))) (q (q (q (w 0x17aa4f9c1db04c1 0xa4c4e649f5837a 0xd1c44785e493ef 0x1a8434749f98a32) (w 0x27f601984e293f7 0x13124ffc5530f41 0xdc426f4a018966 0xc44fe4a0386d6)) (q (w 0x16dc242861893fb 0x1d44502c5d3058a 0x277a503c76f0ee2 0x12143d449df8696) (w 0x282e2a9858c9413 0xb7a506c4b30985 0xd442644a0f8566 0x17343014a11869a))) (q (q (w 0x28562c886029427 0x285e31086250ed9 0x285c3b8862f0f4d 0x1dbc31487a8942f) (w 0x130a50bca170f4a 0x154c30d4a1986a2 0x287631087369437 0xf8a50fc4b313f9)) (q (w 0x18844cb4a218786 0x18419849978b6e 0x125c1b485fe9447 0x6f42f34a2588be) (w 0x12f42ce4a278a36 0x223c2f344bd8bbe 0x28a61c583308bbf 0x289e28d8857144d)))))) (q (q (q (q (q (w 0x642515c04f113d 0xd3c19d4a2d802a 0x27d60df89f4945f 0x186430f85530c75) (w 0x50c02b81949463 0x28ce301873a80af 0x28d63ae82370df5 0x162a51bc6e70a99)) (q (w 0x17343004a39845e 0x11461ac84509477 0x28e251ec5591095 0x18a439d4a398a76) (w 0x1f9631087e4947f 0x1ebe1a3834b0f5d 0x290635786df0a39 0x17a2521c6eb0a99))) (q (q (w 0xa4c1674a458b8e 0x7ec1028684948f 0x155c0bd84f09493 0x29362d3861e9497) (w 0x101a527c8290c31 0x284c32f4a518786 0xaee15d81b694a7 0x257a52ac84704b9)) (q (w 0x253252bc629055a 0x18a41168221055a 0x8dc09582e2929b 0x296e1da83d694b3) (w 0xf7c1f08359060d 0x297e2eb85f294bb 0xf82530c2e9065d 0x13ba41cc3df1072)))) (q (q (q (w 0x257a531c6150b4e 0x247c2034a65858e 0x117c22c86ae923f 0x117c22c86b094cf) (w 0x11a620d846894d3 0x1fca1dcc3b91325 0x14342be499381ba 0x29b61bf861e94d7)) (q (w 0x29be1168221036d 0x101a538c399092d 0x1d7a539c0ad0612 0x14343274a75886e) (w 0x7cc2b2464f886e 0x9824cec99d1096 0x3253bc3ff015a 0x156429c4a798796))) (q (q (w 0x14a422787ce8a73 0xcb41b5849694f7 0x1440754a7d8716 0x27ce4f982d094ff) (w 0x146617685190985 0x2a06114821d036d 0x125a541c35b060d 0x59c12d4a859406)) (q (w 0x2a260b5825e950f 0x1a1434186490456 0xda41b284de9517 0x153a542ca85151b) (w 0x11f41fe4a8f8dca 0x187c29d84e09523 0x2a4e2f485c30b22 0xc8a54ac2990bcd))))) (q (q (q (q (w 0x2a662738a9786fe 0x2a6e32386db0a39 0x2a76002865d0179 0x1ca54fc11914e1) (w 0x6e046808f0036 0x43c08681f10105 0x2a862dc88a080e7 0xf92551c62d0be1)) (q (w 0x148c2f84aa58896 0x25244ab82e0954f 0xb5a554c0cb0562 0x256216bc2b30b72) (w 0x2454150895714de 0x24ee2de893a9557 0xbc4556c50d0bbd 0x16d42a9894c955f))) (q (q (w 0x11c401d8322929b 0x1ff2558c4010806 0x24aa3fec40d019a 0xa64556492b8072) (w 0x2ace28584c2955b 0xb5a55ac0d30801 0x189445042d78c4a 0x2aae3178aaa956f)) (q (w 0xc8a55cc397092d 0x2aee201840106fa 0xcb255ec0c30019 0xdc07f4abf8622) (w 0x187430f4ac181f2 0x15142e6865e8c3b 0xfc4302860306da 0x2b1604181109587)))) (q (q (q (w 0x22da30ec5ab0c39 0x10dc3ea4ac78a76 0x2b2e1cb84929593 0x100a566c4b7099d) (w 0x7e42bb4acf8786 0x2c405a864c95a3 0x1ac419d881d15a7 0xdbe1b7837495ab)) (q (w 0xf721bac5430616 0x87c16e4ad785d2 0x4140894ad98256 0x2b7602e890e95b7) (w 0x237a56fc44b0bf1 0x2dc1fa48df80ba 0x2b8e25b85b295c3 0x186a572c1290951))) (q (q (w 0x7d40884ae78ab6 0xf7a575c61b15d3 0xeb42554aed881e 0x154c30a4aef8c5a) (w 0x102c3e94af18b6a 0xe841a147d38786 0x2bd623b861a95e7 0x16ec2014af78ab2)) (q (w 0x2bee09380f895f3 0x186a57ec47b0c35 0x2c062ac8aff890e 0x14c42e982a30be5) (w 0x10041be84029607 0x2c1608d84948807 0x2c1e092806f01e9 0x2c261ef835907c1)))))))) (q (q (q (q (q (q (q (w 0xf92585c20d05a1 0x10c2004b0d8892 0x1740754b0f87fa 0x2c4e22e826c9623) (w 0x2c3a58ac15904c1 0x12a258bc59f0b52 0x200a58cc631026a 0x11ec2554b1b8a7a)) (q (w 0x2c7e119858e963b 0x297a590c129095d 0x12dc2684a5f8a46 0x20ce23588329647) (w 0x2c9623685d90855 0x2c9e1bc837b0c35 0xd5c1ee85a90be1 0x4d42564b2986a6))) (q (q (w 0x84c1cd857a9657 0x2cbe1e48b0e965b 0x95a598c20f0af5 0x15742c34b338532) (w 0x2cde0c28504966b 0xff259cc0cd01ed 0x10dc1eb4b3b8646 0x2cfe2058814967b)) (q (w 0x10025a0c3c90801 0x15f223fc3c908fe 0x9ba5a1c5f70a16 0xe242554b45858a) (w 0x2d26316880e968f 0x2aaa5a5c5bf04dd 0x18842f84b4d84e6 0x153a5a7c5d30a46)))) (q (q (q (w 0x16e44544b5183c2 0x2d4e15982649153 0x1f3a1eec44b07b9 0x9aa5aac44b0c46) (w 0x16fc4614b5782f2 0x2d6622a84a69187 0x2d6e2dc853b1141 0x55251ec4771479)) (q (w 0x16e45a241cf839e 0x56429d8853168b 0xb3a429c4e309be 0xe8429c4b5d8532) (w 0x29e229cc627067a 0x16ec1ff8401063e 0x2d7e0f4856694f3 0x99a404c2191011))) (q (q (w 0x16d42774b618b7a 0xd4420d833a96c7 0x21762de885c96cb 0x2d9e2a985b509ed) (w 0x5b25b4c02502a9 0x2dae26f84e303c2 0x125a5b6c4b70db1 0x244a5b7c33101ce)) (q (w 0x1932489c62b025e 0x224a5b8c0a10152 0x75c0464b73886e 0xf244194b758396) (w 0xa2c0824833888a 0x2a864148aa096ef 0x17c40ea8287036d 0x19345b24b798bea))))) (q (q (q (q (w 0x95c2f485e7002a 0x2df6065826496f7 0xf262db83c91521 0x17a2548cb770219) (w 0x104407c4b7f853a 0x34c20683fe9703 0x2db627e8b6c9707 0x19bc05d89b30295)) (q (w 0x2e1634286830c92 0x15925c3c1c30bd5 0x95a5c4c1f5070e 0xfd25c3c29d170e) (w 0x2e2e05d825f006a 0x16725c6c3530b11 0x11cc5c14b8f8b8e 0x23e60bd88f89723))) (q (q (w 0xb825c9c7ff07e5 0x16d44504b95824e 0xa3c2fb4b978aa6 0x15f4169842d0a16) (w 0x84c1ce811d0932 0x2e6e1a7832c9733 0x186a5cec6ad0d65 0x101a5cfc53b08aa)) (q (w 0x10025d0c61f0b52 0x4d41724ba38b52 0xc9e1938492974b 0xc825d3c8410a9d) (w 0x3d25d4c4f106fe 0x15d25d5c0cf00ce 0x2ea436c4bad8a76 0x20b6147882c9753)))) (q (q (q (w 0x2e525d7c0cb01e9 0x86c4704b9584ee 0x23861bc84ae8437 0x11025d8c5cb0b39) (w 0x11745824bb38692 0xd942c98858960b 0x16f447c4bb5944a 0xfdc4848b9291f3)) (q (w 0x99413380ad0b5e 0x14d2133c45d0b7a 0x46c1694bb78396 0x267e147899e9773) (w 0x163a5ddc0250609 0x12b25dec529074e 0x254a5dfc133075a 0x18625e0c3c30812))) (q (q (w 0x15cc4ef4bc38b86 0x2c0e3128b0293bf 0x2ca25cbc621172d 0x9d45d54b2986aa) (w 0x1f1622387c49757 0x26723f1ca170fc5 0x167c4b4499d8b6e 0x289e0dd8a2692d3)) (q (w 0x28c21bac46306e9 0x6c411e4a318b6a 0xcf41d8423b8476 0x168427b423d8766) (w 0xd244fc43b189e6 0x13ce21d87ae8767 0xcea1bac38d06e9 0x219a27bc42f086a)))))) (q (q (q (q (q (w 0x18437a47af8966 0x219e06e87508deb 0x1b3c43a899f05b5 0x27e60b1885a933f) (w 0x2f160b2804f0321 0x163a5e3c6231095 0x97a5e4c52b045e 0xd645dd4bcb82c6)) (q (w 0x2f365b884f69777 0xc441df80b107e9 0x279e2dc89e68163 0x13825e7c28104b5) (w 0x2f460ee888d911a 0x12cc5e9c31109bd 0x2f5e1da896497ab 0x16ca5ecc3f1065a))) (q (q (w 0xd0a5edc5d30b72 0x257a5eec445089a 0x212c2ad81d516f2 0x17c4294834308da) (w 0x174c51e8bdd100e 0x11cc2068bbe97bf 0xfd401884e4977f 0x193435d83130a7a)) (q (w 0x165c1ba833b0d5e 0x2f8e016816c97c3 0x2f9603381770345 0x2f9e34086cb08cd) (w 0x130a5f4c42d0931 0x2fae2cb82ed0a1e 0x92605c824904bd 0x2fb621d887f07ad)))) (q (q (q (w 0xcc25f7c1e10aa1 0x2fc6185886306ce 0x2fce207813501fd 0xd0a5fac80905c9) (w 0x2fe62438bf78902 0x181e30486070b65 0x2412304c5610c3d 0x239427c485790ae)) (q (w 0x238425448e58b6a 0x2fee21b849291c3 0x2ff62db8473080d 0x2ffe20e84210925) (w 0x30060ed81e10af5 0x2622601c2b911d9 0x30162ba857b037e 0x2fa359c4210d65))) (q (q (w 0x2fe12e825b0062 0x301e01b803b07fd 0x2423a80d514f1 0xd3c288865e9813) (w 0x17fa263c4c7098a 0x1802605c5cb08c2 0x118c32f47c78f8e 0xe8c1a14c0d88c2)) (q (w 0x188c4f343a98752 0x30462d683e2981f 0x304e24b83490929 0x305638f806f0e0d) (w 0x305e2a185470f3d 0x3066324867b02dd 0x306e39182750ebd 0x30765d986ad0d89))))) (q (q (q (q (w 0x27f4324867b02d9 0xc54271467b812a 0x30863e0826a983f 0x12dc0bc84fd09e1) (w 0x30961cc870a9847 0x52a613cb710675 0x19e40b646718ce2 0xe5c2bd416d8d06)) (q (w 0xe2c185832c9853 0x109e21383429857 0xf2c2df80d70801 0x204e4098ab6985b) (w 0x1cb2617c5ab0be1 0x301c07b4c31814e 0x9cc1344c0781a2 0x30ce2d885a301a6))) (q (q (w 0x10f2461c0d31185 0x19c261ac67f0d7e 0xb8a338c257002a 0x15d261bc1d50396) (w 0x30e62a185ff06ce 0xc4c0b4854909c9 0xcec3588b710d6a 0xc2c1f841698cbe)) (q (w 0x2dc435b4c3b88c6 0xa9261ec3110626 0x95a61fc1b1036a 0x115c3584c41828e) (w 0x7742a64c4388b6 0x1bc40b98860988b 0x20a430f486184ca 0x3126175884c988f)))) (q (q (q (w 0x241a5abc5bd16ad 0x2dc12e4c4b82b2 0x60427c4c4d8482 0x31462de8c22989f) (w 0x13c2629c03b0641 0x5040ca4c5589f6 0x31660b1891698af 0x96a62dc0d304d5)) (q (w 0x145432f44d989b2 0x317e2da861698bb 0x18fa630c0611261 0x16f427c826f0612) (w 0x133c5b484cc8c7f 0x318e1df859c96d3 0x2ada632c0b907e5 0x34c07e4ab78b6a))) (q (q (w 0x31a654e83f498cf 0x31ae05b89a715c1 0x3102636c8310801 0x31be0b68c41852e) (w 0xf8a5bec27516f9 0x7142624925924a 0x3741324c718382 0xa4414b868698e7)) (q (w 0x90c122897298eb 0x31e606e83fe98ef 0x27be0b189ef04b5 0x65263dc2f10f5d) (w 0x2ec48c4c7d827e 0x10cc2f249198632 0x34c1324c7f8b8e 0x320e06683fe9903))))))) (q (q (q (q (q (q (w 0x2a72642c0610329 0x1141914c878142 0x322e09c82569913 0x2802646c25505a5) (w 0x32462868c8f8282 0xfda649c5c50bcd 0x32561cb831116de 0x124a64bc45d1571)) (q (w 0x197a64cc39708ba 0x3e264dc5110a1e 0x243264ec129019a 0xfc1914c9f85d2) (w 0x328e21884929943 0x95a652c09d1099 0x151c2ff4ca78486 0x1a8c17d4ca988be))) (q (q (w 0x289c4274cab8c9a 0x4f41028194995b 0x27564ea839e827b 0x32be0b283191295) (w 0xe44199834d0931 0xbb450c84989963 0x1841994a198722 0x1a0c0b086429967)) (q (w 0x32d610782cc82c3 0x32de2e3841b0bc9 0x125424b843112f5 0x172414a85e69973) (w 0x32f62a286829977 0xb3265fc0430641 0x6fc2ba420b8416 0x46c5ae4cc18af6)))) (q (q (q (w 0x1ab4362843e9987 0x331621a84988d8b 0x15f2663c1af0ced 0xd242ba4cc98692) (w 0xcb2665c5130bca 0x248a666c36706d6 0x331c0b74ccf81ba 0x333e2df8cce998f)) (q (w 0x2fb23dfc7bf0221 0x8341664bed876e 0x334e03280f699a3 0x32624e2c2731389) (w 0xbc43674cd5885a 0x33662c884e099af 0x336e3238693053d 0x246266ec0bb0c85))) (q (q (w 0x59460f491982d6 0x216c0c38256983f 0x2fa0c3c241059a 0x7142be4985930a) (w 0x1fc617887f099bf 0x216a585c11d1615 0x2a43214ce182b2 0xdc41b3857a99c7)) (q (w 0x303e23d8c0e99cb 0x25d2673c0190329 0xc641fa4ce98c46 0x284a675cad30c9a) (w 0x1672676c33b08c2 0xdb43fd4cef883e 0x154c2da884a99e3 0xce619c843e99e7))))) (q (q (q (q (w 0x11ec16286270c35 0xb145cb4cf58aa6 0x16443004cf78e76 0x33ee2198a4499f3) (w 0x1dc267ec2f707ad 0x33fe3b38751181e 0x6440ca81db02e1 0x340e01a81909a03)) (q (w 0x3402682c5c90bcd 0xd3c1eb4d078cfa 0x268e4d18aa69a13 0x187a685c2eb0675) (w 0x342c1eb4bad975a 0x343e0de8cda9a1b 0x118c2e28bed0675 0x46c24c4d1188c2))) (q (q (w 0x345660787129a27 0xd0a68bc0a70e1d 0xa4c6824d1988da 0xbcc185884c9a0b) (w 0x2d4e1398b529a37 0x9a2673c01319cd 0x13d268ec2730566 0xabc0db4d1f82fe)) (q (w 0x348613482af8552 0x31f2516c0111459 0x1940234d238022 0x19dc6804d2580ea) (w 0x34a613687389a4f 0x34ae1b2836d0ae9 0x1a0a696c0331539 0x2a464341fd83fa)))) (q (q (q (w 0x34c614b82cc9a5f 0x190c32486831492 0xdb42e5833a9a67 0x65269ac6050c06) (w 0xb0415d4d37837e 0xa7a69cc6990577 0x34ee26486cf038a 0xedc1f88033190d)) (q (w 0x2ec2643c0a90f5a 0xbc41758d1b187a 0x34ca5d8c0a1076e 0x1cac509885b02b6) (w 0x1eb41db83f10066 0x29c69780a10152 0x1eb41db83f10066 0x34861398d209a67))) (q (q (w 0x1e6269ec2b105c1 0x181269fc759169a 0xc446804d418a8a 0x2a454e4d438652) (w 0x351e178899e9a8b 0x1ef26a4c2411761 0x16723dec2410276 0x63c0b186b712fe)) (q (w 0x95c147829f037a 0xf5c2168a130f7a 0x321c1208d471a92 0x2845b886430d2a) (w 0xcc05386310152 0x17743d683b707e2 0x1ef24bfcd330592 0x25fc39847bd8282)))))) (q (q (q (q (q (w 0x34ce0198d2e92ff 0x34a2023c075008d 0x10d464c407592fe 0x34d40ad836d0a9a) (w 0x1bac4fc885b0c0a 0xcc0538c8716e2 0x1d43d683b707e2 0x64c0f0857880eb)) (q (w 0x12dc5b1457983fe 0xd0a4bfc4fb0aa6 0x4fc54e4c87874e 0x34762dc8d1c9a53) (w 0x16726a4c6af0d75 0x16e41374d4b8d76 0x353e13980f89a9b 0x354610481ff0d05))) (q (q (w 0x354e21d84330d61 0x1cd20fec20703f9 0x81e29184d3096e 0xce2653c295194d) (w 0x29c6a24339866a 0xedc1f88033012a 0x25454e4d458f5a 0x355e1f880331aab)) (q (w 0xc4419d867d02e1 0x62419941718616 0x107c21f834910b6 0x50461e859d1ab3) (w 0xf543648241076e 0x26464c8818e9ab7 0x29240ad81df03c5 0xbac68d85cf170a)))) (q (q (q (w 0x356c61e83d70b3a 0xedc18583110a96 0x90432686eb0c92 0x17422a5c13b0282) (w 0x356e20f85d18506 0x63a6aec5ef09a5 0x95465a4d5f82b6 0x2e405d80a90a96)) (q (w 0xa4452489908a97 0x26461208257052e 0x354c2f58d090675 0x264412a854b19f6) (w 0x1924321864d076e 0xc2c05c80bb0152 0x1b241ea8d588a97 0x34260ad885a9323))) (q (q (w 0xbac19d85cf170a 0xedc09d899107ae 0x6522e7c30b0482 0xa7c1eb81bd0652) (w 0x173c12b82831ab6 0x3432141c241076e 0x16741418d530b8e 0x1a541db8241187a)) (q (w 0x23f40ca42838616 0x62c4ef83328b9f 0x6b45e785510b9e 0x28440e28d3b0a3e) (w 0x21d466b82db1aa6 0x152c141814105e2 0x1b841db830b0622 0x190c34a864d0dd6))))) (q (q (q (q (w 0x6b605c80bb0152 0xfc2141c34f0bd5 0xedc6a287ad035a 0xc9c1eb407580ea) (w 0x6b41858bcc835b 0xedc3d683f10066 0x1da469f871c835b 0x1d60d68074864f)) (q (w 0x14c42dc882912e9 0x174c55385f10eba 0x188c31087908a97 0x1e6431089e68b9f) (w 0x28742a546958eb2 0x115421688fd8d2a 0xbac1898d1a9323 0x14ec26f820693bf))) (q (q (w 0xe24269858b0962 0x64419881f90272 0x2a74018802b0326 0x350a103c52307de) (w 0x19042ce867704a6 0x277c61e83130846 0x2a41db820707ea 0x1ccc39b82e90142)) (q (w 0x277c1fa4b858b9e 0xba41db8621040e 0x115c34a8737040f 0xedc4c883d7170a) (w 0x1ce405080a908aa 0xd0a4c8c0a700ea 0x264439d4b858baa 0x2f364f387569323)))) (q (q (q (w 0x1d725e7c02f1a05 0x173c6a34cd793ce 0x33cc3ad4d03876e 0x310c3218caf13ce) (w 0xedc310899f05ee 0x2a4681873708aa 0xac0c8499f8142 0x1d44cf873899e7)) (q (w 0xfd40188cf2933f 0x267c39d4bcf979e 0x33441cf49919322 0x14c5e7833104aa) (w 0x1a045b886b913be 0x267e05083b70676 0xb34167820d0241 0xbac4cf4cf384aa))) (q (q (w 0xe845c28aa6933f 0x4a457784ab0e0a 0x1d422a89370c5a 0x1cc41db83d7085a) (w 0x1b141a283490e1e 0x1184231899f07ae 0x29c4c8807508ba 0x267e39c8737076e)) (q (w 0x340e19d8a1119f9 0x2f3c05480a10c9a 0x1184231899f0282 0x267e03a83b71322) (w 0x25d4686c5b90e51 0x115467f89a10e76 0x335a68dca170e72 0x1a5421683d7040e))))))))) (q (q (q (q (q (q (q (q (w 0x1ce422a83b711fa 0x28439d8d1b08ae 0x1d9a103ca170152 0x2aa234ac62d0c5e) (w 0x2e1247ec63104e6 0x2a9c554c3a70742 0x1c3c09483270956 0x27f439a43278e62)) (q (w 0x4e426984b1096e 0x277c5b883f5179e 0xedc39985230676 0xf5c17582e90142) (w 0xedc34a8327085a 0x118423187390e6e 0x81e22a820708ba 0x264423084631a05))) (q (q (w 0x81c0a08bcf16e2 0x1d405383b7133e 0xc9e1a7857c840f 0x1b1636283511991) (w 0x1e524c8cd150e49 0x303c394499f979a 0x73a5c2c99f0e76 0x188c39d40218042)) (q (w 0x73e22a8b850e62 0x1b16672841b0d89 0xcea0e7c1cf0e71 0x2622193c97b064e) (w 0x123c2be8b85869e 0x2f3c09d825505a6 0x83c672832716e2 0x2f3a5e6c457076e)))) (q (q (q (w 0x12345b882d304aa 0x33945e683d709ee 0x26225e6c3b7041e 0x33942be834f1a62) (w 0x33cc5e74cc9841e 0xd1c19d866b16e2 0x73c1eb84611992 0x83c6728bcd0d8a)) (q (w 0x81c03a80a7076e 0x16e415989b4839f 0x33263ac8769179b 0x26d266bc6310f29) (w 0x188c3b349b59a1a 0x335c3b84cf38c4a 0x279c3a84cd799e6 0x33cc4d089b499e7))) (q (q (w 0x26d4312872a936b 0x1d439c84550e76 0x173460649b5839e 0x94c0c9859d03fe) (w 0x2f3c02980310276 0xcec4ef8b7107ea 0x118c23083b717c2 0x2e02681c0a10152)) (q (w 0x9cc4e286310196 0x27160fc8729024e 0x340c1a3834f0afa 0x1b125c0c3e7079e) (w 0x1c3c5c083d7138a 0xedc1f383cf0e56 0x1d422e81cf014e 0x64a362c207136a))))) (q (q (q (q (w 0x3d40248069129e 0x16f4134824d001a 0x56401e81ed0306 0x9cc15882650222) (w 0x1c8c3af80cb0fba 0x26d422e86c50ede 0x1d422a80a7039e 0x19320e7c2070ad6)) (q (w 0xdac6344207848a 0x106c621843e8d8b 0x1b2417883d71422 0x2a40508b710c86) (w 0xedc0e78141179e 0x2e41fa41cf80ea 0x16744fc86ba8fbb 0x253e1db82410846))) (q (q (w 0x1adc12b85d10b39 0xcc442d81630312 0x904233836b06ce 0x19245b8894f0da2) (w 0x342a0c4c3b70142 0x2dc40c4846108c6 0x9741f7832c8313 0xf5c20d843f0692)) (q (w 0x1d45b886c90312 0xedc1208b8b0152 0xbac1eb4189839e 0x62422d8c4309ee) (w 0x1d40508b710c86 0xedc1208b8b0152 0x16d439a4189839e 0x284420d843e8ba3)))) (q (q (q (w 0x1b240a083b710ea 0x13dc67e443f96e2 0x190c21f845b1886 0x2e2c0c480a116e2) (w 0xedc0e782410152 0x339428e418980ea 0xfd221fc33b039f 0x190433b8a9d1a86)) (q (w 0x2a41db8253179e 0x1b146a949b58142 0x2a41db8bcf0c86 0x26d41eb86c58142) (w 0x10fa4dac3b704a6 0x33ec5c385eb069e 0x1b8414c89f71492 0x30f4211859c887f))) (q (q (w 0x2a454e83f513be 0x31524e2c3b70142 0x2e062da84b70aa6 0x31562dc82b30c31) (w 0xcc24dac9b51389 0xdac1b383f50056 0xa0c1db89c597ce 0x2f3c12a87d519f6)) (q (w 0x6241db83d5136a 0x1472634c0a700ea 0xc4c02986df110a 0x115c2f5834f0d5e) (w 0x4ec12a8c6908b6 0x6241ea89b5179e 0x26d61db80a700ea 0x19741b580bd07e9)))))) (q (q (q (q (q (w 0xedc5b880050676 0xcba634c0a10152 0x31a467ec31300a6 0x26d41eb841b0876) (w 0xedc0c48075014e 0x5043628874936b 0x1d405383b7136a 0x58c27246c58312)) (q (w 0xf546668d52936b 0x9045c580a10c86 0x253a681c0a9076e 0x2e2c05480a10c92) (w 0x1a124a7c3b70482 0x95414a81fd1abe 0x12645c385eb023e 0xcec2338347069e))) (q (q (w 0x17aa0fec6d10482 0x95c09d818d039e 0x1a120e7c3350482 0x73c14e8d0b9a12) (w 0x26d435b859d0b92 0xdac1b383710662 0xf5c21f894f03fa 0x1b8468886651a06)) (q (w 0x2dc431e86490c86 0x62403a80a70142 0xedc1208b8b0152 0x192468540758d8a) (w 0x95c0508295053a 0x2a45c580750282 0xedc0c486c50482 0x17f429e8d4a80eb)))) (q (q (q (w 0x73e2d384cc8313 0x7f62da8561178d 0x263221fc4fb0999 0x4419946c58172) (w 0x26362988154929f 0x10fa681c20f0af9 0x7742a8443f896e 0x15f2685c5750afa)) (q (w 0x34362ba855103fe 0x344605d831307e9 0x2af65608abd01f1 0x1c6a4e5c5c91395) (w 0x1cc268ac127025e 0x230407a4d1b826a 0x34ee09082d29183 0x200a03ac18500e9))) (q (q (w 0x15c41994d3f83c2 0x32c09480f88ae3 0x293e2dc8a4e9a87 0x352e395812b0ded) (w 0x90417b8b8b184d 0xbde1db8723167a 0x2dc259ec0750e4d 0x4bc3984b8b9a22)) (q (w 0xb9c11282ac984f 0x1341984d5985c2 0x356e036800c809b 0xdca6afcb870ce1) (w 0x1cdc314823304ee 0x356a6b0cd17167a 0x3e407f8ac10186 0x30e08a83cf0822))))) (q (q (q (q (w 0x21aa101c203023d 0x9dc1f384890186 0x30e6b08d17167a 0x9dc6ac862b0e61) (w 0xfd405688c09583 0xd3c5f3836b06ce 0xf5c2f485eb0846 0xedc560828f04ee)) (q (w 0x2cf40618d1b0e72 0x149c26a40c39a2e 0x1cea460c501029e 0xb1443040c38186) (w 0x1862560c0cb10c3 0x32c16287f30b56 0x80c3414d1b8b72 0x30c39542038cd2))) (q (q (w 0x16e4414895e8187 0x2c1c30e81109ab7 0x2eac06582c50fe6 0x1504272461d8b72) (w 0x2eae61e86bb02ce 0xcde19a833708cd 0xdcc6ac82a11011 0x358613b8625024e)) (q (w 0xa8c15082ad17e9 0x2cf26acc6251ab2 0x30e0618d171ac2 0xb9c17082a91011) (w 0x255c40489588553 0x1cea154c2a90542 0x2b9a061c72b0186 0x2a440884809858e)))) (q (q (q (w 0x1c4a03fc0c900fe 0xedc5c540c9814e 0xd1c19d80c912b3 0x357a5c5c45708b6) (w 0xa6468880a10482 0x2e2c689872305ee 0x115c22d80750192 0x1352064c3b707ae)) (q (w 0x17a428585951916 0x2e2e4fe8b6a85ef 0x2e1c33784c10295 0xd3c2ca8c4304ae) (w 0x1d3414c85eb0bd2 0x358e5ae87389abf 0x25643944d65891e 0x115c22d833b1acf))) (q (q (w 0x35ae14c85ea9ad3 0x35ac39c4d6d8ebe 0xedc1eb8d69069e 0x359424c81150c3a) (w 0x5c22a80751abe 0x30c68b83b707ae 0x95c260851c9acb 0xa642f48595170e)) (q (w 0x9d40708c1b1ada 0xcec35786df12b2 0x5c6af845708b6 0x1d406183b707ae) (w 0x345c6b282eb1837 0x1224164863b0ad6 0x35a606183b707ae 0x3ac326802f07e9))))))) (q (q (q (q (q (q (w 0xedc08d809f15a6 0x35c62ca82569adf 0x143428a85e90296 0x1d7c6b6875d0532) (w 0x21e43914d7392b2 0x19bc2b58d7290f3 0x1d4621833b1836 0xf5c00b845708b6)) (q (w 0xbac06180c9076e 0x3266b283b707ae 0x344c6b783470675 0x306e1db83d7002e) (w 0x1d844ac8a2f1ad5 0xedc1eb80c90f52 0x326061845b08ae 0x2f0a517cd650e75))) (q (q (w 0x21e41628d690b72 0x115c60d84550e4a 0x21e606480c308b6 0x357c43c8275145d) (w 0xedc1eb80170192 0x2c8a064c0c300ea 0x13f43ad487989fa 0xdac1b884d509be)) (q (w 0x4e42608be70eb2 0x33ec2ca859104ae 0x35b414c850b0bd2 0xba406480750e7a) (w 0x28be1db80c307ae 0x2e1c12b84c10ce1 0x34441208d6b0532 0x2c8e1db83d70142)))) (q (q (q (w 0x28be0618075145e 0xf5c517834f1ad5 0xb32517c3b70186 0x2f0e12b86710376) (w 0x2f0a60dc3ef04b9 0xa5c3424d138482 0x28bc39c4d5f8522 0x35960728330945f)) (q (w 0x13046b4cd710bd1 0x33ec4e28c689adb 0x3846b58299069e 0x30c1db83d71a2e) (w 0x1ce451782590192 0x140429184d48193 0x28be2978342938b 0x186c6b7cb890221))) (q (q (w 0x258c0db85b5057e 0x2bae1638aea9ae7 0x18226bac0a70e41 0xcea304c5b5058e) (w 0xbac22b845b12b2 0x35de1db83d70e52 0x35e61db88750e65 0x33945f8821300c5)) (q (w 0x2bac6b9421380ea 0x2fc6094873095d7 0x344c14882970d05 0x2f9c211859d1756) (w 0xcdc32180750426 0x194412089590da2 0xedc68886490c7a 0xa3c64542138142))))) (q (q (q (q (w 0x173c39b8927138a 0x12e41208b3d0426 0x174c6bb87291af2 0xf5c00b82e90192) (w 0x345c07083b70186 0x28744f340c38e76 0x49437b421388aa 0x45424c839d066f)) (q (w 0x208c30e87268847 0x84c211825908aa 0x1872109c0751a2e 0x1d43a2827517e2) (w 0x84c68b8c0f08aa 0x30e39d80c30192 0x1cc2064c0cf1031 0x13da109c0c3086e))) (q (q (w 0x108e061845b1ace 0x1ce42e7cd610e55 0x1cd44778c048ca3 0x1cdc0ac81790a76) (w 0xb1431087ed0c3e 0x208c2e989e70196 0x108c2dc87270e72 0x122c21a84f712b2)) (q (w 0x106c22a807508b6 0x108e68b82130186 0x2e242b2834115b5 0x6cc0bc824d1033) (w 0x1fb43f9861f0362 0x32c1628ac10c42 0x9d42dc85d3133e 0x1d1468b84550eae)))) (q (q (q (w 0x84c211879300ea 0x119c5b886d091df 0x256436446d18836 0xedc68886d10672) (w 0x84c21188ef0673 0x2f3438a42138186 0x1caa211c7130e46 0xbc36848ef826a)) (q (w 0x1b466668333065a 0x1ca409484550c39 0x84c03a88230e4e 0x303c39e461d9a2e) (w 0x35643af49598e9a 0xf54368499f8ea2 0x10ec20d8be706ce 0xce410980c30912))) (q (q (w 0x187410984890186 0x84e2598b6a8187 0x1cea19ccb6d0f45 0x19dc10940c38186) (w 0x18760e685f88427 0x23b20d6c0c30359 0xc4439a46d18b56 0x2dae0fc82d0967b)) (q (w 0x2eae31186270f49 0x354a645c0e11a5d 0x190c6458b230616 0xcc03a80950152) (w 0x322e0d687309647 0x21d43998b6d0e69 0xc2c18986431aa6 0xfc41db83090622)))))) (q (q (q (q (q (w 0x1d41db87290e4e 0x333605480a10186 0x21d44ef8c3d171d 0xfc41858d5307ae) (w 0x33341208d110c86 0x2a405080c3076e 0x21d4328872690eb 0x1bda328cd1700ea)) (q (w 0x38469948758266 0x30f65f7885a971f 0xb42666c16f10b5 0x216c666812103b6) (w 0x30f45788737165a 0x11ec188830b0e6a 0x2e3c39c85d30c46 0x190437586670cee))) (q (q (w 0x1d405080a916e2 0xfc4591803301c2 0x194406187ad076e 0x1cec0d68c8b1a2e) (w 0x4862a0857a8187 0x6b65ab85af0db1 0x1d5a328c50b0989 0x4bc1544b23825e)) (q (w 0x8941554b8f8c62 0x19325cacb9505ce 0x441974c3d801e 0xbcc6244c8b85e6) (w 0x15341c9894e9893 0x1a0432086eb05f2 0x7840b786770cfa 0x21242e5836d09ba)))) (q (q (q (w 0x1d430180b90c0a 0x1eb41db83f10066 0x151430042f98186 0xfd4015832e8cfb) (w 0xaec5be47ad8626 0x2db44798c22929f 0x1245d74c238b7a 0x31a45f883490666)) (q (w 0x118422e83b70f5a 0x2ebe07082750186 0x1ca2634c57f0761 0xedc1eb8d17175e) (w 0x33365f880f4975f 0xb32689c1c304ad 0x12aa622c601188a 0x1c9a697c62d0742))) (q (q (w 0xf545d7c075175e 0x35664e882cc9a67 0x2fb443284bb02d1 0x94414e82950b3a) (w 0x30c1db85c50faa 0x27140cb894e82d3 0x1ce439987371182 0x308c60a419785d2)) (q (w 0x2f841cd89fd0e0a 0xfd419881970ad6 0x2dc458389df0092 0x17ec1db80a1199a) (w 0x32c4a380e10186 0xbac17982750252 0x1154175833b05e2 0x2ebc699816908ba))))) (q (q (q (q (w 0x1cc4061846108c6 0x5a639480c308ba 0x345a0cbc5450aed 0xb04574416982d2) (w 0xbce36c84f111e6 0x1d603a81690e4d 0x5a605080a9109d 0x35120d6c4ff0359)) (q (w 0x2aac39b407580ea 0x140429181ce8db3 0x11e41a141cf954e 0x27161208c1a928f) (w 0xcec1a4c3490659 0x322c05c864d1892 0xedc68889c507ea 0x30c231846100ea))) (q (q (w 0x277c17c807493bf 0x11842318c4885f3 0x28468883d70186 0x277e03a83b705f2) (w 0xf5c4ef8bb110c5 0xedc688824105f2 0xb8a03ac0750186 0x23cc27840c394de)) (q (w 0x4400b897085f3 0x218e22a8942876f 0x2262479cc530349 0x155c2784943829e) (w 0x222608e888893bf 0x162a574c4791a5d 0xd2c1964baf8aba 0x2f863168aa69763)))) (q (q (q (w 0x229a5f6c6231141 0x190c621488f911e 0x17c41ab8b20982b 0x27440cb4b218dde) (w 0x31762898c5c832f 0x4bc4a881cd05cd 0x55e00381569917 0x258a666cc011831)) (q (w 0x16d45e3496394ca 0x2a044794a658abe 0x6b412587c106fe 0xec20d6c17916ae) (w 0xc4441d48f38a76 0x35162af83209a67 0x359e0888b890c3d 0x5e4628860d04c9))) (q (q (w 0x35de189884c9ae7 0x97a6bcc8f10019 0x45c41f4d7b82b2 0x35f6160826e907f) (w 0x310a6bfc3a7095d 0xc244794d818cf2 0x53c113819c91e7 0x13e24a7c06f129e)) (q (w 0xaac5fa4d838642 0x49c5ca82a30542 0x92c4ef81b6972b 0x16f415d826f0b5e) (w 0x2f8455486e297eb 0x2aa61cc83308dc7 0x361605a831911b5 0x24da3dec13f0f79)))))))) (q (q (q (q (q (q (q (w 0x2c0c1564d878732 0xab42b086169b13 0x174c151873512ae 0x363602f88849b17) (w 0x174c30b838312e9 0x65433c8d509b1f 0x7bc1324d919a02 0x2e5c29588289b27)) (q (w 0x365e0e681549b2b 0x134269ec1271a79 0x2e524c6c4cd131a 0x158455b4b9584ee) (w 0x36662b084f0956f 0x25226cdc62f0e6d 0x23e24a4c1270196 0xbe427a4d9d83d2))) (q (q (w 0x42c237840485f3 0xab455b44058222 0x2e3a55bc9570546 0xaac0614b8f84e2) (w 0x367e29483428187 0xaa61388c270551 0x1e32213c35f084d 0x5e41334da1971e)) (q (w 0x29ba6d1c2b104e2 0x220c6cc4da594be 0x163a6ccc5b5036e 0x5fc0064da78a52) (w 0x36ae29581b69b53 0x161a6d6c2bf036d 0x30826d7c52b0392 0x7942c64c218b7a)))) (q (q (q (w 0x6dc15d826f03de 0x36ce0e684ce9b63 0xec26dac15911e5 0x2b326dbc53b02b2) (w 0x15944504acd89f6 0x36ee06580fc9b73 0x279a6dec6491abd 0x169c5b44dbf97f2)) (q (w 0xd2c4c44dc18be2 0x13e02780ea9b87 0x36e26e2c3570ddd 0xa1c1524db99b1e) (w 0x37266c78d189b8f 0x35f26e2cdc50be1 0x187444c4d7d82f6 0x14c442461d8a62))) (q (q (w 0x372e1008d5e9133 0x22a247cc56111f1 0x35be16280cb1ade 0x35f26e6c13b04ad) (w 0x14c0c94d7d8b7a 0x1f40fa8d829b9f 0x102c461407d8102 0x32613a80c88103)) (q (w 0x28f20fac27517c9 0x189c5df48c38c46 0x2efe3158c02947b 0x292a5dec62d1779) (w 0x16e46234a4b8b7a 0x300e2df8c6c97cb 0x362a560c2751581 0x18845ef4c478c4a))))) (q (q (q (q (w 0x1fe005807e97bf 0x1f24a7c275129d 0x59c5e8407d83da 0x6b627f81ac97a3) (w 0xb5a0b8c31302e1 0x103464e4c6d84e6 0x1fe1a0807e993b 0x7f64ba81fd16f1)) (q (w 0x23da4bac20f11ad 0xddc2774d8382b2 0x374602d884c9b17 0x175c6d54dd38726) (w 0x13526d5c5f50bf2 0x11145904dd5860a 0x2edc1734b218baa 0x16f41794bb78be6))) (q (q (w 0x16ac13742f382f2 0xdfc65f4dd78b3e 0x32fe6288b6d035a 0xcba6ecc1c50aed) (w 0x15426e9c32d1ba6 0x46c387487b90f6 0x37761cb87369bb7 0x377e5bc81e70b19)) (q (w 0x18126f0c1e70c35 0x117442c88491b6a 0x37961a983049bc7 0xd0c23684450a95) (w 0x11bc254454b8c46 0x188439d4de7888a 0x16842d782689bd3 0x2b340e68b689bd7)))) (q (q (q (w 0x9d44304b69896e 0xec429d860490c3 0x37b622e88590612 0xfca0d6c2750359) (w 0x11746f188591a5a 0x37be5a7873a9a5b 0x37c606582751bd5 0xb4c0fc88770b1d)) (q (w 0x1134461834290ef 0xa443384df3888a 0x2d41f94df58356 0x2ca659483429bef) (w 0x379e6f384af11c2 0x13ec2918b691691 0xe8e1d184a69bf3 0x37ee223844f0685))) (q (q (w 0x1f826fec2b31b1d 0x1bb43e74ab7956e 0x278c4ab46ed8ba6 0x1bdc39b823705c6) (w 0xa4452449e38562 0x38065e78a9c9bff 0xb42701c1fb05a1 0x1cea6e5c2cf1b96)) (q (w 0x3402702c731181e 0x19943208675027e 0x1d439646758cce 0x381e03c81109a03) (w 0x382629782fd09a5 0x17d440f817b1bad 0x6ec2be481f85c6 0x79c0db4e0b8386)))))) (q (q (q (q (q (w 0x5e42de8ba883cf 0x38362d883de9753 0x10b43988b050e75 0x11743d88dec9c1f) (w 0x3846225872c9bdb 0x325a709c5a716f1 0x2fac3584c978236 0x2fae1f9881d077a)) (q (w 0x7f2133c2b104cd 0x174c2da862308f6 0x38563248dca83fb 0x385e414824b04dd) (w 0x2d0e14782cb1685 0x363a70cc7b107e5 0x111c22783430572 0x23cc5c94e1b956e))) (q (q (w 0x38762258ab691e7 0x2ec12f803507ed 0x388630e8dc09c3f 0xb3c16680e90ae1) (w 0x2b7c28584c904aa 0xc24197457185d2 0x5e4167896901d2 0xea41d749698e52)) (q (w 0x15c414789689c47 0x170c1f1860105d2 0x12aa2b8c44b0b52 0x1bbc147835711a2) (w 0x112c2b885f50be2 0x1cac39b84550972 0x23460bc87288ae3 0x15fc0d08c530761)))) (q (q (q (w 0x13fc2558d2f0b06 0xd0c5408bbc8aff 0x175c2ea84f10aaa 0x160e27f859f0b4e) (w 0x2fd437b80ad1621 0x25a608a8729025a 0x75412b81390afe 0x160c2fa85f1051e)) (q (w 0xf9c2b884ff11a2 0x24922b8c44b08aa 0x13e2712c44b0b52 0xb3c3954e2786f6) (w 0x38946e284ab022a 0x389625c844b08aa 0x34bc2bf81570641 0x25a427f84ab18d2))) (q (q (w 0x160c2fa85f103aa 0x94c71284ff11a2 0xf9c2b8859904a2 0x55e25c844b08aa) (w 0x308a2b8c3770685 0xbca2bfc729187e 0x12dc5b68ba90086 0x15fc2fa42f389fa)) (q (w 0x13c41bf83428aff 0xf8c44182fd09ea 0x167c2d485d70baa 0x18742bf84fd096e) (w 0x17ec39984b709fa 0x1b8c399457f8896 0x1cc40ab844b0afe 0x170c48d863e82af))))) (q (q (q (q (w 0x18fa2c1c5a70b56 0xa942b38c110496 0x75461f833d06b6 0x160c2fa85f10dde) (w 0x170c5bc45838bf6 0x5e42c182c10c06 0x170c30142c18e52 0x112c25c82c08b07)) (q (w 0xc2429d88008583 0x15fa30ecb6d18a2 0x23cc1fb42c18582 0x17c42958bf5015a) (w 0x13fc46887290b06 0x55c398844b0582 0x65412a82cc82af 0x1cac39b820f00c2))) (q (q (w 0x4b457742c18e4e 0x65410686f70aff 0x1cac399814100c2 0xb046fc863f8e4e) (w 0xb4a371c44b08aa 0x65412a8e1901c6 0x1cac39b820f00c2 0xbf41a148018e4e)) (q (w 0x14a42c185f09107 0x18fc23c846f0686 0x1b8c400844b1bf2 0x1d439681570e62) (w 0x18fe55c873682af 0x37b2371c45d1136 0x13fc394880182f2 0x1cca468c1570dc6)))) (q (q (q (w 0xba4285852305b6 0x23ce20a83e50f96 0xf9c393872b1c1e 0xb3a48dc4890bf6) (w 0x246c37149698236 0x20020abc15711a2 0x55c39646e389fe 0x38c70a415780ea)) (q (w 0x234604e80a3016a 0x246e30e8beb0e65 0xccc19882ed1aed 0xfd45eb832e95df) (w 0xe4c19d864d0626 0x3a4179873315de 0x28c2fd83e7022a 0x1922179c737013a))) (q (q (w 0xbcc6e580eb00a2 0x234448d845508c2 0x28c395873706ea 0xbce03a8e11013a) (w 0x2e4c40e836d146d 0xbcc39448d187ee 0xbce0ab85fb0c72 0xb0248dc3030019)) (q (w 0x1cc2160cd0105e6 0x55e0ab82c10c5a 0x304c1c5897915a9 0x28c22e889b092e) (w 0xaa4394415782ae 0xd3c10889388553 0x190c33a86b10246 0x288c1f7831301d6))))))) (q (q (q (q (q (q (w 0x309c25583891966 0x184164845508c2 0xe4c630412386ea 0xed41de86b107c6) (w 0x1012160c3f3103a 0x255c6be85af00fa 0x2b461382b1103e 0x38441ba81230582)) (q (w 0xf9c39387310e6e 0xaa42de84d700ea 0x55c04e80a30e52 0x309c5a38aee80fb) (w 0x48e22a846108c6 0x2d4179c6411a4d 0x6540ed812311a2 0x1ccc03081411156))) (q (q (w 0x1c9c3988e111bf2 0x28c2b584d700ea 0x55c03e82a9013a 0x48e6d1872880fb) (w 0x3264071842d0581 0x1cdc22e8ab906ea 0xaa609180a30e4e 0x23ca160c15700fa)) (q (w 0x278a202c48907ce 0x10b424a81150232 0x11743948727080a 0x1f4160856b0246) (w 0x1f603a872d02ae 0x55c03e86310e61 0xb0607483328247 0xbea154c62f0551)))) (q (q (q (w 0xaa439644058d36 0x55c03e80750246 0x48e1a3832e80fb 0x29fa027c0b5009d) (w 0x313403e4157816a 0x1ca4400873080fb 0x19d664681948553 0x200639d8e1d0e61)) (q (w 0x7f240ece050e51 0x1f439d87310896 0x342a0fec0750e5a 0x1cea40fc6e516ca) (w 0x193440f48d180fa 0xba41da87ad0c82 0x105422d83e507be 0xf9c1cb896b1572))) (q (q (w 0x2adc395889b0912 0x1cdc04e80a309ae 0x207e62687288f5b 0xd0c2af84871152) (w 0x174c3d68447089e 0x1cb4468807d03fa 0x1f467b41fd80ea 0x22a203ec81f03fa)) (q (w 0xa2415241fd8a76 0x8c00f80888f5b 0x13ba479c30711a3 0x1c3a0ccc4f90332) (w 0xe6c026407d80fa 0x11841de83f2809b 0xef46ab8e189273 0x195c05549e388c2))))) (q (q (q (q (w 0x145c65e46578c7a 0x35441c9857d0af6 0x5412b45178d62 0xefc6324a378cae) (w 0x35541df83f294ff 0x189470d4aef8cae 0x2d1e2da80750e2e 0x350a484c90907e1)) (q (w 0xe142534b6584ea 0x8c1d48343117a 0xf7c1e283e505fe 0x20f46694385881e) (w 0x1bdc43a8385001a 0x1cdc5b287271222 0xf9417483df078e 0x1f4398844b081e))) (q (q (w 0x1ec44848604870b 0x3dc00f800c917b 0x103c4a983c7154a 0x3e431882789213) (w 0x24ac28484cb0f96 0x112c07b890900ce 0x254c2d685a3154a 0x1f41c28129081e)) (q (w 0xdec0cc82788997 0x3400f834301fe 0x115418484a706a6 0x4a416483f307ea) (w 0x168c55280ad0896 0xf141e385ad076a 0x7e03e840f12a6 0x3fe1a9837b0685)))) (q (q (q (w 0xfcc22a8129094d 0x10c02084f901fe 0xed42d683c5003e 0xe144a98aa50b46) (w 0x2b403e840f0896 0x564713401f8996 0xd4c120825f0686 0xc2458c84a70ea2)) (q (w 0x2b41f983f508aa 0x168c552844b0252 0x254c1e285ad076a 0x1f41c2801f081e) (w 0x2d0c166401f8996 0x66605d89b281ff 0x97430183eb0311 0x1ef432485cd1476))) (q (q (w 0x1cc20c4c2410332 0x1f14643401f803e 0x103c22584af11c2 0x132e09483858c5a) (w 0x6da00fc07d003e 0x16ac2eb852b1afa 0x2552484c5f50bf2 0x26ce0a088d391a6)) (q (w 0x2a9c2f8878d0a16 0x2ea64b286ce9687 0x278c61d8bcf1099 0x166c122801705da) (w 0x21360a089550d9e 0x290a466c8cd0d9d 0xabc34c49e38d0e 0x290e0938b4c855f)))))) (q (q (q (q (q (w 0x30a5a6c241146d 0x17d42fc85d70a56 0x1cb400f87308187 0x9cc69e4bd780ea) (w 0x3046120895497eb 0x1fb2611c5b91bf9 0x9045e54c618196 0xd0c22387e098cb)) (q (w 0x31a62ad855912ae 0xae46348bf90c35 0x40c1524c6994f6 0x111c21586ed0bea) (w 0x2c0430c83430b46 0x40e2e98a7b17f2 0xba4646c389157d 0x1f0c1f081c90b16))) (q (q (w 0xd0c2958559100a 0x2de415f8447036e 0x1dac5fc88090206 0xafe53d85d318d2) (w 0xf865788a7b17f1 0x2da265ec2bf0ba6 0x313a5b4c52309f6 0x169c1bc837700fe)) (q (w 0x14ac2f9858b0b3e 0x49c17182ab056a 0x23da03fc5551486 0x2dc63242b582c6) (w 0x334e4b282da989f 0x24961da85971249 0x204e15182ad1025 0x162a67bc59b0f55)))) (q (q (q (w 0xde61bc852b0392 0x2de2680c39d0e09 0x2772163c5d3058e 0x17544414d0b83b6) (w 0x13d20e7caa7039e 0x1745544d279af6 0x1bbc1ad83e49553 0x1e3a69ec5d30f9e)) (q (w 0x35463a2878d191e 0x2d0a6abc1350709 0xb6a5a1cba90b52 0x142c6694d7785d2) (w 0x17d42fc8cd38b52 0x2a8a5a1cb43051e 0x25542d485990ca2 0x19460a0844b1752))) (q (q (w 0xa3c56f8cd30be9 0x1ccc328c44b0ca2 0x34bc1c1858a99a7 0x368e0978d7b8742) (w 0xb666d182d915d1 0xa844ab8a6f175d 0xf8c16c888294df 0x2a841bc884a85b3)) (q (w 0x2c921bcc5590b72 0xf14225874f0f5a 0x103c627871c975f 0x16d43ac87970f8a) (w 0x19443ce8bdf0b72 0x11b45784baf975e 0x2ebe2958bae97bf 0x16d430d85051bbd))))) (q (q (q (q (w 0x112c46184770ab2 0x19443a748c38742 0xd0c4618da38f3a 0x17b62f68529175e) (w 0x17b422587cf1b45 0x1c3409983848bdb 0xcbc030805f0e4a 0x1e8c18883e305d2)) (q (w 0x16a46fc8b4f0e9e 0x20221c2c44b154e 0x345457448c3890e 0x36ae4ab8daa975f) (w 0x6da6efc2b91601 0x175c4a18a81166a 0x2cd628085230b4e 0xec215bc2b715e9))) (q (q (w 0x16cc2e084ff02ea 0x1c258824f0642 0xba418384c30012 0xf14551850b07c6) (w 0x6d4225833f0baa 0x14a41d3858a800f 0x1e11980070686 0x3134004cbd50e3d)) (q (w 0xf9c003853b0aae 0x17ec2258dab1aae 0x2e3c394873304b2 0x93e5918ae8800f) (w 0x103c3e28d9f0f95 0x20240db43078896 0xf142368b250512 0x201c3768343067f)))) (q (q (q (w 0x112c183872514f6 0x1bb419f8806860f 0xcfe53d83430896 0x14ac23787ad0855) (w 0x17541e28aa30bea 0x2f543d145c18896 0x2ef42c584ff0a76 0xe9c55185d71502)) (q (w 0x1e742e083430a52 0x1daa19fc44b067e 0x19e437345c197aa 0x11dc163861a8f5b) (w 0x186a3e2c7250ab2 0x156437684771b8e 0x1f2e39d844b100e 0x374a404cb35039d))) (q (q (w 0x26d4124853f12ca 0xc4412081630332 0x1eac2cb8bd292cb 0x2a0629d8afe936b) (w 0x1eca57fcb9f11b5 0x1c723d9c40f026a 0x1c9a591c711191e 0x323c3994b25989e)) (q (w 0x17745918b2512b2 0x2cd65a3871e9647 0x2c8c5a3c8010e69 0x1ecc5aa850b0bf6) (w 0x1ece22585d31b8a 0x2c8e225840f1a79 0x313c3ec840f1631 0x152c55b846d0f3e)))))))))) (q (q (q (q (q (q (w 0x17ec2ee874b0686 0xb245aa852f0972 0x346458c454b8896 0x2d54297844b081e) (w 0x108c4b28b348fb3 0x108e16485dd0e22 0x108c3948b25168d 0x152c5e6844b0bf6)) (q (w 0x28bc1e2846d0832 0x2bb2211cb550fb2 0x2ca22a5c44b078a 0x103c09a84af1642) (w 0x4d447047d98896 0x158c15b4965881e 0xade225880712ae 0x12941bd87c315d9))) (q (q (w 0x24a2517c477081e 0xf8c4008735076a 0x1bbc1ad85fb016e 0x20065aa85d30896) (w 0x1c3c4008b8f0e51 0x2bb65c787609003 0xd0a58cc40f1069 0x186a2a5c54b145e)) (q (w 0x28be61f8dc70aca 0x36622d1c5a307c5 0x25943ec4b2189fa 0x355c3b547d98896) (w 0x16a44a94b258e3e 0x283a4a9c44b1b8a 0x31c44eb4a0f84e2 0x1ebc4aa8a0105da)))) (q (q (q (w 0x2992594c4b30282 0x204c5074a6588ee 0x255a507c5b90466 0x168c45042218442) (w 0x17bc26182c705d2 0x371c59342c78a16 0xb1c3e785851bf6 0x230c6d642c79b5e)) (q (w 0x17d42958dfb1602 0x2f5429d82c7100a 0x1d1a163c5d30966 0x141463482c713f2) (w 0x280c2a742c789ae 0x2f543d586e502be 0x25c00b8641122e 0x201414789550b36))) (q (q (w 0x32bc3d78a010a16 0x25e25985fb0282 0x1cf41628b5b17a9 0x1d6204bc56b012e) (w 0x29ec16380971b7e 0x174c1f08734812f 0x1ec43d54097812e 0xf9c3a788b3058f)) (q (w 0x348a1f0c9f90e8a 0x284c53f86571a1e 0x9040cc845d1a12 0x1c9c4aa873b0b47) (w 0x177439a807d01c2 0x1e3a2f7c24100ea 0x17be1f085ef17ae 0x166c1de85471651))))) (q (q (q (q (w 0x1a02461c7ab17aa 0x1c4433b8b6f0722 0x290c5c583bd0a8e 0xc443dc87ab17aa) (w 0x1cf43a7873f1166 0x230a459c4b307ce 0x15ac2ee873b08ba 0x290c03e48b39166)) (q (w 0x1d2439e873f1407 0x1e8c50187609603 0x28d403f4a038ee2 0x113c24983430732) (w 0xa3c061842d088e 0x3845218127109a 0x2c042b5873500fa 0x22cc3958a0308ba))) (q (q (w 0xcec1038b2880ff 0x230c1a782f508c2 0x1e3c6a887af195e 0x37ec3ca8bd706c6) (w 0x17bc03f87451686 0x1ccc04b856b0bba 0xdb40f089e280ff 0x284c3d8860510b2)) (q (w 0x310439d845d10b6 0x442103c24107c2 0xd0c15d810b0852 0xe9411780870756) (w 0x1c9438680cb024a 0xe240ca8a2300be 0x142c2c3858503f2 0xc445ea8a010a76)))) (q (q (q (w 0x21e3a787610282 0x152450f859b18dd 0x245c5ea87b90f56 0x21c22e88c31426) (w 0x15ac2ee84d70a0a 0xa3c11f8954810f 0x63c0f0865e8577 0xe4416589790c0a)) (q (w 0x37ec249849506c6 0x1ca40658909085a 0x3844268297051e 0x1174509873500fa) (w 0x21c39d87270282 0x1fc04b856b040e 0x6a03fc7330e62 0x4f2043c1b10446))) (q (q (w 0x1b9432081af00b6 0x212461d81e10a9a 0x29fc05d87b10c0a 0x25e5098c5914aa) (w 0x174c5788c690ed5 0xa3c28588d2840f 0x174c0a085f50f9e 0xd8e1e283428447)) (q (w 0x1cec1f0c9e70e51 0x10a66fd873b090e 0x6540168d2315dd 0x3234537458590be) (w 0x1d242f7c2e91106 0x16a42ea8b6907c6 0x21362918aa7101e 0x2da41f185ef0f45)))))) (w 0x2a9c40785a90baa 0x15ac2ee87e3169e 0x2f7c5230972 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(3,348491185451032967698879480630982374056023),(4,8486186881529672294424),(13,62871669684270893737582734),(15,9335092956520308801623),(16,11275640973),(35,7305658333200229924999),(38,62127104729095),(39,391835709717291015),(43,454889953395154949),(57,67102983767830900373586054),(58,712789),(59,8781505959783715618961),(62,139103724306519),(63,633901773564562913446293995607),(64,999917329071923353),(67,72845455396146612939137166),(75,314470623628101488528689913897),(77,12215279771),(88,56630687506451),(95,10256777044790389964818),(96,3173083187703512612868),(97,77380587593326033643208864),(100,855784545856987271),(127,626473225859204676597299150881),(129,77380661434357070224163006),(144,508963388110798895),(145,44535388880904),(158,454899299512557576),(171,47830903496711),(176,143617668984422448746939432964),(180,382837857251065862),(182,17531416839961858464342022),(184,27204041017110589860069415),(195,35738154885161),(196,2576145824338996111338504921956356),(203,572024230469533743),(204,391843407506776071),(214,72846303991414398502772886),(215,216057927548972),(231,633901773564567414846898421929),(239,30239925592079),(243,105015844151468),(250,8560113501852780404871),(254,1148555358832615535),(257,980482665629869768148489871384),(259,633902378470253124225554235456),(261,62126769537069),(265,118478530806414892184436742),(269,7674633757517434462344),(271,106115355779217),(272,1139543209829441713),(273,9445881522747255595049),(277,1787959290313760772),(285,1080969475564830864),(286,131956429430928),(292,47832447107091),(295,5132046384833003023617717185544246),(306,855785096552431766),(307,571986635609868161985987485783),(310,8523849822),(321,563000536124137532),(326,118211795779737),(340,70126220942309779732881462),(341,12953575596),(342,140200686117036),(343,8523265057949247438998),(346,463922444504588329),(347,77380661434348274131263681),(349,103915862138921),(351,5192928284428313629686194032533568),(352,43985028784153),(355,69825901346903),(363,9408978994412817670304),(364,2854839791215024340573197527055733522372763837),(365,59380406452265),(377,252556090025577527100190015492),(379,70126147029208504864571452),(380,628947897750361596845895303334),(387,633901773564549396599627825176),(403,123314603001751481291939888),(411,10805780496),(412,76775239046128054444212326),(413,224306412503116),(415,348491185451032967698879480630432618233943),(420,51132458647620),(433,117112150016204),(439,38387453479846891496267846),(441,9445881489759491457177),(442,69826572378191),(444,77380661434357069821485239),(450,5192923329040936284943787458805847),(465,68010268698602297288294545),(468,123709689569425),(472,1071984270166769830),(473,68726255394893),(475,7584096261),(476,53332421550148),(480,14351972260597132320786),(484,1148538315999994054),(494,9335065929974743187652),(496,1153061709319749686),(511,999917878962077846),(513,9076770979996205965462),(514,14315123807345938309124),(529,347130055963069280121452882537857780809815),(531,130307094978766),(532,9445872497955345252406),(543,1085497268072390852),(552,1135030266232520901),(553,5192920848324896149784143857320140),(564,12913288357382778961998),(575,1108005919353659542),(602,213861857525859),(606,37782953708079925550268453),(611,279804977871408416812245041188),(613,1139543211977121945),(620,499956190131183666),(633,68725181653069),(635,1837521980522930254),(651,119688342123799251673104425),(652,68726255534157),(668,77078319244940828349309135),(677,633902378470181065532005515417),(696,119860794851527),(700,4169450593401734242312),(703,9335137992517187502225),(705,16845365342),(706,2048756128993440237153692078604312),(721,21104009692063057146762166354242248728),(736,8486367025514767114304),(743,1148557004543041600),(744,17114783846),(751,563009333827764284),(758,348491185451032967698879417578388500496471),(759,42540427911503349861792066125441982528),(771,9482775003198496850098),(772,1148555359436914863),(781,1153061708313116862),(782,69823915515782242878865495),(798,213856219611140),(799,131947905663008),(800,216055242866692),(801,218254266122244),(802,38487470710809),(803,213858904293420),(804,222652312633348),(805,3318039),(806,224851335888900),(807,4612194980717128228932),(808,77380587593328783763742761),(810,3318025),(811,378315564046663684),(812,3252501),(813,3350805),(815,3320765255823988736044),(816,2875675),(821,3350817),(823,3252517),(824,30225359324858747822686214),(825,3350821),(826,292760366809874440),(828,3252519),(829,255045268767824442580340498436),(830,69827176570927),(831,213861052039244),(832,216060075294796),(833,217707194990636),(834,222105241501740),(835,224854020571180),(840,167681563672652),(842,1157564208629153856),(844,8523251547150365327510),(846,3219781),(847,3252549),(848,3318085),(850,3187015),(852,3318087),(854,220458121805900),(855,222657145061452),(856,217709342736460),(857,14757823148216879308818),(858,218259904036963),(859,224307217989731),(861,222108194734179),(862,3187055),(864,3219805),(866,5838921747),(867,3318109),(871,55529901097001),(872,9445881518899301171379),(873,140202833862860),(874,16911966269),(875,8560329705973257527462),(876,9334921797192467611760),(881,72846303851795110653861975),(884,77380144857964065217847501),(886,1153061709319733421),(887,77380587633869427754893516),(888,9408668240540568223894),(889,1787976885586771972),(890,83572547723273),(981,56631157776466),(982,3006759),(983,56631627382825),(984,8523595859),(985,348491518001450540639747718890650273054807),(986,9408812373322977894598),(987,463909248217432086),(988,56631157776406),(989,30239925592105),(990,2140070033072284909574),(991,67102983902946036691419280),(992,1071984270166614182),(993,1153061708313116883),(994,5192923329040788688469900036915224),(995,69826370789398),(996,51682885394454),(997,633901773564549396599695474814),(998,450582),(999,1153061709319864540),(1000,9408839395470833500310),(1001,140202162692249),(1002,69827377725500),(1003,10268893316),(1004,633901773527669425848630911129),(1005,192970331111500),(1006,391858252256043027),(1007,60480052568134),(1008,1148557007965921468),(1009,66498004196050639363276864),(1010,1148557009375428796),(1011,77077323035185857238147232),(1012,1148541614803321025),(1013,9445881516150925017260),(1014,1148519072331514006),(1015,9408663724294946341006),(1016,55531042136100),(1017,1148519072331612310),(1018,833250047998476328),(1019,833201119059836952),(1020,7932955736791659724950),(1021,69827377872990),(1022,1108009217821393049),(1023,69826371108947),(1024,2854842515467882828920813313152207590378963031),(1025,8523849838),(1026,1153061709319864508),(1027,1148557008301686972),(1028,633901773933556344464890044585),(1029,106115288473640),(1030,101715093749800),(1032,1148550412171165868),(1033,9408979023553701093565),(1034,120960776331477),(1035,9408695262688423854230),(1036,4868370109736605151514842136494226),(1037,1148541612990840974),(1038,139096677417014),(1039,12214525977),(1040,101716168220726),(1041,101715093667880),(1042,105015844151461),(1043,9445872508950931939516),(1044,140200551833772),(1045,7822144650911939199040),(1046,1153060607592603709),(1047,8523595867),(1048,950360688727212182),(1049,1139534415481462938),(1050,9445881507353825247385),(1051,69826572509278),(1052,981903480318476494),(1053,572019281996062790),(1054,100615582834820),(1055,508942496047505425),(1056,201766424133708),(1057,33854018585810625662386222),(1058,13221101638),(1059,8523595827),(1060,69825297047590),(1061,9445881522749001547998),(1062,42540427911503349861792079872155901992),(1063,2140029502323630850052),(1064,76171182117838041390874820),(1065,5172623582532897940802930366758982),(1066,4026982436),(1067,4612194984565687156772),(1068,572010484829143110),(1069,450598),(1070,9224412492627606724791),(1071,55528558764070),(1072,9408663730893022765206),(1073,9408965512751395758175),(1074,69827377856604),(1075,968379483134885942),(1076,8855464076159572877366),(1077,62128917282848),(1078,633898146676441616215547707565),(1079,9445818464106941382829),(1080,140204578291884),(1081,83015275585544),(1082,123705863905296),(1083,5192893616968946265236065999093792),(1084,1040457421158686884),(1085,38085258954455229361668140),(1086,1026920776303419446),(1087,563017029805252677),(1088,77380661425339424065429681),(1089,1031444175731146949),(1090,62128917102600),(1091,508960088904769561),(1092,53332488495121),(1093,62128917102660),(1094,60480052191270),(1095,4612194984565687418948),(1096,68725651431484),(1097,563000536661000252),(1098,55531042111558),(1099,508962287592480806),(1100,508960088904769543),(1101,105559626096665),(1102,436895898602676292),(1103,247715573369208839),(1104,9445881522749001547966),(1105,118761551708253),(1106,8560320698775009263749),(1107,563017031214735452),(1108,1148555359906676919),(1109,55528088977416),(1110,68725651243059),(1111,1031445275444158597),(1112,55528088977433),(1114,9224480046622218576019),(1115,1148553160883421371),(1116,8523260544995784310824),(1117,88517196365904),(1118,74357461319966531831709783),(1119,72845455238512379174199438),(1120,1085493417432424617),(1121,314474250811429242132998316073),(1122,68727664943149),(1123,1153027620096901265),(1124,292766963879641105),(1125,6715263423303387627569),(1126,8117540287056481583145),(1127,118761685950660),(1128,7674732831760427630725),(1130,9445818464106941358256),(1131,26391030841369),(1132,60480052420678),(1133,495452589698629654),(1134,77380661164111953577377937),(1135,62127104794641),(1136,9445746396616225054880),(1137,572024230469492830),(1138,77077544414117043620905126),(1139,74357239914028594649227462),(1140,972895730301067411),(1141,9408965501208202059959),(1142,9445881521099733999806),(1143,123705863905344),(1144,9076694401758298259591),(1145,68916446482411162749247630),(1146,38387490413869084560539692),(1147,56631157776422),(1148,9408884439714383716527),(1149,67627347927110),(1150,9335065917328345792665),(1151,9445818439364976771232),(1152,77380144799411771631329440),(1153,77380144799408473029337248),(1154,563017031214735420),(1155,9076870067985174544455),(1157,563012082606833700),(1158,118761551593565),(1159,62126970511368),(1160,62126970707985),(1161,1148541614467588280),(1162,77380144655277889710121120),(1163,56631627538470),(1164,56630687752199),(1165,1031441425877844102),(1166,121504558719036),(1167,609133602644441497256705409062),(1168,9408708773487305965734),(1169,9076811516241478590614),(1170,990909022788542500),(1171,9445872513900143747260),(1172,56630687973398),(1173,9076843046387410083975),(1174,572025879736934494),(1175,9408884439714182512806),(1176,13221101576),(1177,8892371100950437871782),(1178,8449626707038779580580),(1179,43985028849681),(1180,69825095983126),(1181,8523224525002509566087),(1182,60480052453414),(1183,9408852906269715611798),(1184,572019282331623472),(1185,9335097462319832473769),(1186,1080943079768596521),(1187,123710025187532),(1188,9445602261634725044377),(1189,56631627399206),(1190,1148550411634352305),(1191,8449433037410657312913),(1192,9445746381770670342316),(1193,633901773527669425848832401617),(1194,55529364144169),(1195,139101174472878),(1196,9408852879875328360488),(1197,9076870068535266418886),(1198,869295895434543254),(1199,77380661402831873436532908),(1200,1130533264211607716),(1201,9445881518900375175340),(1202,77379554481078466382405785),(1203,563012082606768169),(1204,53330676514841),(1205,508960090381361177),(1206,563009333827960868),(1207,3136320334185749331972),(1208,62128917086216),(1209,31131979875570177766735876),(1210,508942494772543513),(1211,91820294275113),(1212,8523620443),(1213,1837530776884428881),(1214,508967237811044429),(1215,1148550411634647238),(1216,9445872479807631769693),(1217,1026926828717899792),(1218,25993934488755812022927364),(1219,141304224292990),(1220,37480722248671019093557292),(1221,15089819488502061203481),(1222,76473118411324069168611460),(1223,3691192339),(1224,9335065894784531349528),(1225,1148536114828992690),(1226,572010485097603104),(1227,1148557009375387838),(1228,1153061709319692478),(1229,1153060608666992766),(1230,633902378470248625024578281678),(1231,631405037338622252277144485942),(1232,106115690905654),(1233,9445872508951536042110),(1234,1153060607593250942),(1235,5570486294),(1236,14429642884),(1237,140204712845505),(1238,4575211414528975290444),(1239,4575220423377497473100),(1240,69822679752751),(1241,59380406386729),(1242,60480052510807),(1243,130299712094288),(1244,9445881489759759892640),(1245,1139531664957341822),(1246,105560699969577),(1247,14646962519995230396420),(1248,22542136057878),(1249,572019282331623504),(1250,52232641372215),(1251,572025879736918076),(1252,53330676416537),(1253,563003834994483255),(1254,68725651243067),(1255,9408965508355497582782),(1256,69827176046639),(1257,69825296998447),(1258,33853465129440271045066768),(1259,37480832969667857997201452),(1260,37480832969667857997201457),(1261,90712461066248),(1262,33852284393686771224117264),(1263,74357830281905344559308966),(1264,3959873574),(1265,33854018585804027250196524),(1266,9408979023553701462238),(1267,1153061709319749815),(1268,179771359150084),(1269,9408979020803647135934),(1270,12684107808),(1271,56629546901545),(1272,118209782145156),(1273,292764215503224854),(1274,68725651152941),(1275,68725651284027),(1276,6912663593),(1277,2662705),(1278,56631425687559),(1279,9408974517205159870566),(1280,59380540940324),(1282,1153061709319692471),(1283,77379185420048368298098742),(1284,1135029716073300092),(1285,77380661380308928101482672),(1286,59380540940356),(1287,77380661434357068881911977),(1288,55531578957860),(1289,8523595835),(1290,8523636830),(1291,1157494381789184064),(1292,454917444944371744),(1293,9445881516150925017278),(1294,141304359002224),(1295,56631627014151),(1296,120960709206212),(1297,43985163067417),(1298,572024229395554336),(1299,68726255132717),(1300,53331616120840),(1301,247720521641435143),(1302,2751774725),(1303,5192928280498898851534731619049644),(1304,631425591586592153365460287678),(1305,17046650974),(1307,3099323247850248355846),(1308,77380144848943668064821359),(1309,8523726907),(1310,9408924968811555397777),(1311,141303418986622),(1312,33853944789827131569438764),(1313,1139543209829392537),(1314,68725651497020),(1315,68723839295520),(1316,1819489987478298665),(1317,8892375605650314944687),(1318,9408947493957323702462),(1319,9445881521098123042988),(1320,9076798001594171441302),(1321,38386863166017186210103340),(1322,69825297047574),(1323,9408947495606255362220),(1324,9445818439365111021713),(1325,116004651442244),(1326,1026939476592181380),(1327,9445872508951535780027),(1328,13221019656),(1329,633902378211985201893505482950),(1330,1148557008704381135),(1331,1824027674583752780),(1332,1783495277937418316),(1333,563012082606932016),(1334,77078245480477032680317118),(1335,633901773564598933446817489085),(1336,53332622442513),(1337,9076798001593969074199),(1338,9297978721614351212598),(1339,8191327264457340936230),(1340,8523395679932774531204),(1341,9445881522748665798861),(1342,53331616104480),(1343,51682885427219),(1344,1153061706232479855),(1345,130307430326404),(1346,463924644199129120),(1347,56628540227631),(1348,463901001544548359),(1349,2089231806845254059076751080964100),(1350,56631426162767),(1351,14462814868921438027822),(1352,67103426629303556386209934),(1353,5172623582532897679568312717508646),(1354,68727664902209),(1355,131407076188294),(1356,131407277514886),(1357,33853944789819433645621292),(1358,1992356458997280194564),(1359,53332622385169),(1360,9445881522748464226476),(1361,9335178533710866424028),(1362,1139534415280120004),(1363,9445872513900143747292),(1364,53331011772433),(1365,9335137974922451017888),(1366,563012082606833729),(1367,563012082606972988),(1368,609136020865042665328319053961),(1369,130298906689604),(1370,74357129233564152391721113),(1371,1148557008704340161),(1372,62128917299232),(1373,74357424381469331744276614),(1374,972878685320454276),(1375,56630687957060),(1376,1148518521837527193),(1377,314470925601283960756681408556),(1378,549707644132965457773498335366),(1379,1148553159809392751),(1380,572025878663045180),(1381,62128917299292),(1382,1085497268072390820),(1383,9076770979996407218326),(1384,97314363261036),(1385,1842020078028251140),(1386,28413077566733106960080900),(1387,990910679573217349),(1388,7121298999747664085137),(1389,67103426624814250410000526),(1390,62126970576913),(1391,9445872506202488479932),(1392,391858252256043033),(1393,9224480049372071608498),(1394,9445746397716005191833),(1395,9445881516150320775343),(1396,9335137992517053178016),(1397,77380661375799826956157078),(1398,76776124611446279999832118),(1399,28412966872744668191309828),(1400,9445881521099398504670),(1401,1085491219885859020),(1402,9445881514501254799550),(1403,9445881516150522241214),(1404,8523368657784919343254),(1405,972883634733392022),(1406,1153061708313141438),(1407,633902376145341804362129260566),(1409,1148557008569901229),(1410,4685909894469454929945),(1411,828755250437603473),(1412,118761551708365),(1413,53330676359185),(1414,1013428677710028996),(1415,9076798002144061571207),(1416,17593863946257),(1417,69827377766487),(1418,11207630870),(1419,1130525566757953671),(1420,9445881507353623920793),(1421,69827377897575),(1422,9445881507354093682848),(1423,77380144848956864553558185),(1424,77077544427643235665805481),(1425,633902378470248623925267964057),(1426,626470506145549901434118995992),(1427,1153061706366836926),(1429,77379554490087314971697305),(1430,62129789476881),(1431,9076798003793396162695),(1432,508967236401635369),(1433,68723839221796),(1435,128108541542441),(1436,972895727750684808),(1437,609136020754362200886062203014),(1438,15435751495),(1439,120960709206169),(1440,9076798003793396162710),(1442,1148518522240155798),(1444,9335137994716412084412),(1445,7932955736241568268438),(1446,3099323250599027425286),(1447,1148557009375502556),(1448,13503584177088541343783),(1449,9408708772936409096342),(1450,1148557009039925461),(1451,8523224525002509721750),(1452,8302025743848535490655),(1454,8389140512),(1455,1144046262788145329),(1456,8523251547150365376678),(1457,9408911461862038323398),(1458,1013428675696468121),(1459,9408924972660920205478),(1460,9335137995816191893672),(1461,11878801440),(1462,1040457421293019305),(1464,27448221702),(1465,563003285440069692),(1466,8744693534779314937998),(1467,119859586490514),(1468,9445872513898734149806),(1469,309521885564076002679063724038),(1470,855784545857093785),(1471,68727664771117),(1472,1148550411634647206),(1473,8302034750497363517593),(1474,37480722248671019093499948),(1475,68725651161133),(1476,131957436235919),(1477,88859848212345678522023959),(1478,72846562344937562689806512),(1479,1139534413736370345),(1480,9408852905718818726041),(1481,572017632124526614),(1482,1153060605781155993),(1483,1148557009375518910),(1484,9335178463332792803345),(1485,59928753053766),(1486,27204004159657838140555282),(1488,631423777755100336306609701014),(1489,9261373532570816012438),(1490,77379554359468630516039833),(1491,38085295888482371839295534),(1492,8117526774608332029993),(1493,1157565307067269232),(1494,631424986976067842365536960592),(1495,626470505961059939406458912792),(1496,59928551669828),(1497,12839492372788973043793),(1498,4685909891720273322016),(1499,42540427933789595410040237834620043424),(1500,436884902009765913),(1501,121510263562405),(1503,1148555360443572417),(1504,139103322169557),(1505,30225543837338779726790662),(1506,463893304023654407),(1507,9408979023553500029150),(1508,77380587593332631719485585),(1509,463901001544704022),(1510,1148557008100139191),(1511,391858250309730311),(1512,56628540219439),(1513,60480052543575),(1514,60480052568151),(1515,139103723847767),(1516,8117526710835718258758),(1517,9408979012556504359090),(1518,139103322218702),(1519,77380661420846272550281435),(1520,9335178533710396661980),(1521,10846928735012546469897),(1522,9408965508355497320620),(1523,4649011904371877331020),(1524,121502545084448),(1525,34155881069802362478182404),(1526,9408979023553500029118),(1527,13503584176538181550119),(1528,10805780576),(1529,8301994206005149507720),(1530,1153027620096893081),(1531,140202699505868),(1532,17114587340),(1533,563003286044188752),(1534,9408852905719624155286),(1535,53332421533776),(1536,62127776063527),(1537,67103352950426848959185046),(1538,307043285955912527111399260236),(1539,8191327264454791602311),(1540,1040455223477985427),(1541,69826371084375),(1542,38386900045993434027507756),(1543,140204712927415),(1544,55529364185129),(1545,53332622811168),(1546,29319956398883712532529156),(1547,1080990362929848399),(1548,30829305680793252013326340),(1549,427889798121185330),(1550,37480131907821365780660300),(1551,56631425835015),(1552,71939646596753318401589398),(1553,9445881522746383933623),(1554,1134986279256858705),(1555,12953329760),(1556,62129789739056),(1557,53332153065540),(1558,999917878961954963),(1559,1153060608667254963),(1560,1736729),(1561,7933050317332106633369),(1562,3542193746401240399948),(1563,9445800424966601416864),(1564,572024230469533775),(1565,69824827506767),(1566,224859053506566),(1567,12886450351),(1568,55529699688493),(1569,1783478785128718412),(1570,906210496653181138926179983420),(1571,9408979023550479835238),(1572,3320796782121629925382),(1573,9076870067985173766183),(1574,5838921753),(1575,463918594066292761),(1576,1071983720276615337),(1577,117661570228361),(1578,9445881521098123124919),(1579,55528558764040),(1581,74356870835014338048475289),(1582,37783101318059662709833774),(1583,9445881521099197178046),(1584,1148519072331514009),(1585,549493036447842323),(1586,56628540153878),(1587,65289927187904618030112904),(1588,9445881522748665798849),(1589,47833453879321),(1590,9408978994412750373017),(1593,968378385838825638),(1594,224854490456110),(1595,3800258986957171122180),(1596,999917878962077879),(1597,56631627522089),(1598,26391030595589),(1599,68726725238869),(1600,7932955736791659626649),(1601,999917878962077849),(1602,26391030824985),(1603,1085491219885859022),(1604,126457663250599),(1605,9445746381770670342309),(1608,563012082741321769),(1609,69827377856572),(1610,4169428084752600719385),(1611,4685981954812271927321),(1612,572019281593335895),(1613,34156176249234388490338350),(1614,123709488038041),(1615,118761550749765),(1616,126457663250575),(1617,563003286044237904),(1618,3320765255821773815812),(1619,8389091364),(1620,572024229798355023),(1621,30226244885681618611650564),(1622,309515537338333352333466976260),(1623,463926292795170823),(1624,53331481591816),(1625,43985028849689),(1626,62126769537065),(1627,68726725271643),(1628,15053106176229332729888),(1629,8389492795),(1630,633902378470253120927019229248),(1631,72846304058985436350439593),(1632,62129789599789),(1633,68725986828313),(1634,436895898468458528),(1635,30829748429675369062522886),(1636,77078356079876674463203382),(1637,563017031214809165),(1638,279805279438555332391464910852),(1639,1013431976379195575),(1640,35738154770449),(1641,77380587593330433837408297),(1642,995365344221339735),(1643,1157564200911634496),(1644,67627347927078),(1645,4575080794195117850668),(1646,14647106637931078631428),(1647,508950742452011053),(1648,1368119),(1649,218258762514438),(1650,62128782958640),(1651,37936372719621),(1652,9408979023552627589310),(1653,123616465476733266517180420),(1654,15053115169133661093947),(1655,441403896880578610),(1656,572025878461669447),(1657,77380661434346623453364278),(1658,1148550411634614455),(1659,56631157776435),(1660,8523726947),(1661,68725584339004),(1662,47833319546887),(1663,9334917261701163778102),(1664,8412363878087015538769),(1665,508966136890007593),(1666,68726725025851),(1667,123616428434603792144596998),(1668,3691372585),(1669,33852284393686771089858576),(1670,906210194089666827543739220009),(1671,4575080794195117875246),(1672,47834259185671),(1673,59927410655277),(1674,106113677393944),(1675,1245269),(1676,1148541615004565708),(1677,9445881505702410117273),(1678,9408708772937214402710),(1679,74357498236005667501957255),(1680,74356059173768746019004566),(1681,3221561349),(1682,7305658334849832984711),(1683,609136625549358428167443202070),(1684,16322011364457919937658886),(1685,62129655373895),(1686,4706090994732311217015790812413956),(1687,76473450434700800018735264),(1688,4362469421),(1689,572019281996062807),(1690,1837538473264382023),(1691,490917101146767368),(1692,1040432681274671254),(1693,87046201079882417162092560),(1695,69827377356839),(1696,69826572435503),(1697,1013428675763691673),(1698,9408915964910768808070),(1699,9445872431976057290793),(1700,3763586205431351590988),(1701,10805051408),(1702,9408695262138332397718),(1703,7969862735186661417110),(1705,1783494178157273166),(1706,243207575561093124),(1707,9335137992516583301273),(1708,572024227247915055),(1709,9445881516150320717996),(1710,76473007717346079250292900),(1711,222105711386670),(1712,1148557006153785497),(1713,16911966240),(1714,43985162936343),(1715,5172633493308612027649046307143830),(1716,68725651243044),(1717,68726725247041),(1718,4612176966318283071548),(1719,631424986754742959874925396121),(1720,8254881828),(1721,636378257737113081443870122134),(1722,131951596798037),(1723,108309143920681),(1724,74356280539203979342659716),(1725,5192923329041194539364670300881056),(1726,1040432131183337622),(1727,77380144799410672119685280),(1728,1328615222764298316),(1729,91816133902423),(1730,495452589698260999),(1731,53330877685777),(1732,1148557008569901247),(1733,74357719601440902302277839),(1734,508960088904769553),(1735,9445881522749001294014),(1736,279805278626961644643747430406),(1737,8818399452329718177942),(1738,9408979020804653899959),(1739,103915124465796),(1740,77077581330138582339649705),(1741,141304224292976),(1742,8560329707621518287023),(1744,76472970675218251594367072),(1745,5192925808548235049923392782532734),(1746,77380587593330981445533873),(1747,77380587593332631719747760),(1748,1040432130444902532),(1752,42540285934637030551620362757423333526),(1753,8707908163813707849901),(1754,1044962114592628775),(1755,1044962120431427623),(1756,633902378470275652120437309614),(1757,7969822202790015082632),(1758,2398351474449486757892),(1760,633901773380113489856956825768),(1761,37480722248671019294900268),(1762,77380587633869427754893521),(1763,105565935607980),(1764,633902378470275643873630453950),(1765,222108932644896),(1766,32988704645161),(1767,26391030841351),(1768,27203708975700767997501446),(1770,71335183677954199131553924),(1771,1130507972356915350),(1772,508967235126427693),(1773,83569393803297),(1774,16106922065),(1775,1153061708514320577),(1776,9445881514501053227183),(1777,70126220505421030774947895),(1778,116562259910788),(1779,77380587521268441148989600),(1780,141304224686206),(1781,1022421581367271574),(1782,8560329672983143260247),(1783,1139543212245614718),(1784,1022421581300048025),(1785,9408979023553701355741),(1786,30225543832835180099420166),(1787,423386199231766535),(1789,139103053717710),(1791,1819489987679625257),(1792,1764772674006149489202814628544516),(1793,35737282355232),(1795,8191286718314249896081),(1796,9335083949870810767524),(1797,62127776047141),(1798,120960776315059),(1801,9445872501254350430382),(1802,4169256912227531800580),(1803,77078097640790622163222678),(1804,69825297309718),(1807,423386197420032007),(1808,633901773380113489857359872168),(1809,8855450585157538005196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2503408,get4 s2503408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2503408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81e22a89f9040d 0x81c407cc6919e5 0xad43b5420788aa 0x4e46ae85a11026) (w 0x1d44147824104ae 0xf6c634834306f2 0x20141038b69057e 0x1cec22784470a46)) (q (w 0x160c55342078bde 0x1ef215ac20708ba 0x29fc12b81991426 0x29bc6fd42bf8482) (w 0x14ec6d2858a86f3 0xde449385c30bfe 0x6a1bcc45d0a46 0x42a046c08d03a6))) (q (q (w 0x28e42ff410b8512 0x249c52f85c3036e 0xe241bc872a83a7 0x117415a842d0926) (w 0x81e03f8727040e 0x268c144c45d0c05 0x10a215acaa70b86 0x2da4393873513f2)) (q (w 0xde6291899b056a 0xa946e380cb0215 0x23415f822f0e52 0x1e404381d3051e) (w 0x1c9c6fd870f0dee 0x12541c48115023a 0xde422e8b050926 0x113c21682c90a46)))) (q (q (q (w 0x1cc403f8207056a 0xa3c4d9873280ff 0x2522043c7270a16 0x2ea43a7408d84e6) (w 0x5f4190410b8f3a 0x1d2428484f109de 0x1d2c39f88e312ae 0x2ea4399417d87ce)) (q (w 0x14ec0be81d3851e 0x170c085845d0bfe 0x17c42cf85a70b52 0x1fc14780870f9e) (w 0x16a40e98726810f 0x1fc043833d0dde 0x87c03d801a810f 0xab42b1861a80f7))) (q (q (w 0x131a085c2a312ae 0x255c2cc824303b2 0x1e743d3814112aa 0x5f614783430216) (w 0x1dc44aa824119e5 0x116c22b817d0ed2 0x5f6147845508ba 0x1cec085c4870215)) (q (w 0x5c70041d38686 0x166c12287c901c6 0xafc367814112aa 0xa8403d895683b3) (w 0x7643cc8d010546 0xe2439581d30686 0x5f424a8493022a 0x111c2278727051e))))) (q (q (q (q (w 0x1ee03f8087085a 0x30da043c1151371 0x45440285350572 0xb8a0bec4950e76) (w 0xb7a0e9c2b9024e 0x74a0ecc1d304f6 0x2edc29a827b0396 0x4542e98805179a)) (q (w 0x11546ee84990e76 0x26ec227842d02fa 0x170c144417d8e56 0x1fc03d817d0bea) (w 0x81e0a084c483a7 0x81c3cc83951585 0x17cc28585350372 0x25e43d885c30b22))) (q (q (w 0x1cda103c45d0c06 0xa2603e87350a7a 0x113c22e82070925 0x5f439381d3085a) (w 0x1e9a03dc07f00f6 0x340a0bec7990446 0x1cda0e9c50b072e 0x1fc03d8727196a)) (q (w 0x83c1684207851e 0xab63938737054b 0x14d403c838916e9 0xd7c37b8dfb1a06) (w 0x174c40285f50a16 0x45408e87370e76 0x17e2156c727055a 0x1cdc0e9ccd503a6)))) (q (q (q (w 0x1ec1038727055a 0x1fc39b407b80fe 0x1d445fc8a4e840f 0x58c1248656855b) (w 0x9261208199189e 0xad639585d1188d 0xad40b18a2d0491 0x29fc32b424980ea)) (q (w 0x293c6118bf6856b 0xab437685d30e52 0x14bc37685d30492 0x37ea124c73b0f9e) (w 0x92439d872b0216 0xb8a085c72700f6 0x186c095853b15a2 0x12541ce84550df2))) (q (q (w 0x2a042bb42498932 0x92404382ad83f2 0x1f84285842d1bf6 0x1cfc3a78d89100a) (w 0x7e40ec40878e96 0xae430d853b0aee 0x1cdc395849508aa 0x174c24a8455149e)) (q (w 0x1e7c0568bca83b3 0x16d42438aeb0482 0x36246118d8f0eba 0x92608a876d0686) (w 0x37ec6c482ad05c5 0x174c2fa88050a16 0x764124872b022a 0x14c4285807f010e)))))) (q (q (q (q (q (w 0x10b403d88050a5e 0x42c2e985f5088e 0x238c39a40878e76 0x307404685cb00fa) (w 0xafc03a85dd0e52 0x2ed46098495051e 0x1cdc4ab845d092e 0x4c413982e48217)) (q (w 0x42e085872683b3 0x2364ab808d0e51 0x95c071813f1aa9 0x2e4c2ca859113fa) (w 0xa2403e87350bfe 0x236147845d011a 0x232124c0cb12b9 0x1c9c147845d057e))) (q (q (w 0x1cac03f80870216 0x238c2c987aa811b 0x11742d182be8217 0x11744c08c988513) (w 0x234043807f0e6e 0x23644d8714810f 0x1c9c107828f0599 0x3782156c087040e)) (q (w 0x6a0f4c23903d2 0x14c40f48d030712 0x1e440284870a16 0x113c6fd86f70e76) (w 0x45408e89a50592 0x1ec03f8727054a 0x6e10382ad010e 0x81c00d81d30e4d)))) (q (q (q (w 0x6e3988087055a 0x250428585071b81 0x28c324407b89ae 0x18bc395407f9abe) (w 0x2b62043c4890036 0x90c4aa41d38366 0x195c02d8d9083d3 0x24941f98bcf012a)) (q (w 0x33540a080e100ea 0x177414488371426 0x189439d80e100ea 0x122400d872b0e6e) (w 0x1caa103c0870e4e 0x81c11cc45d130e 0x81e244801b0e66 0xa2624489870035))) (q (q (w 0x50c02b89d90991 0x50e56a805785ea 0x3262152c0870e6d 0xa9403a85dd135a) (w 0x191c35f42ad8512 0x11040ff82090b9a 0x150c249857b0bfe 0x1d42ee82ad071e)) (q (w 0xab615282890e4e 0x32ca144c9790511 0xab41ca8493069a 0x81c152870f0512) (w 0x6c11c872b0e4e 0x5042c242078912 0x1cec50980971492 0x1c9c10380750d5e))))) (q (q (q (q (w 0x6c310856b01c2 0x25e46f440978912 0x25e244801b012e 0xd34144ca150985) (w 0xd1c14442a586a2 0x37a415284930696 0x25e244801b012e 0x124c216830b17b1)) (q (w 0x1ffc42c42a5812e 0x1cec152836506d2 0x122400d8621012e 0x1cdc10780fe812f) (w 0x124c21684970ba6 0x6c16486391bba 0x1c9c10380970912 0xa9622e8de8812f))) (q (q (w 0x300464d8d5f03d1 0x1abc39b8d03112e 0x25c152845708b6 0x1c9c10384890036) (w 0xab62878d0283d3 0x25c15281e90e6e 0x122400d82070e4e 0x6c1528ddc83d3)) (q (w 0x25e04b81e90912 0x7a619d8ad31381 0x1c9c2ee81430e1d 0x28ca0a1c56b012e) (w 0x50c24a82bf883e 0xde6244801b0c42 0xde408d89790e49 0x188404b82070286)))) (q (q (q (w 0x1cea0a1c4890036 0x6c3108497176a 0x81c6ed81430912 0x376c6094143812e) (w 0x50e04b82070286 0x1cea02bc05703d1 0x18840a181e988ba 0x1cdc0a1c4890036)) (q (w 0xde46ed8ab886f3 0xab21bcc207012e 0x46c02b42ad872a 0x26b443540578e42) (w 0x50c22d809700ae 0xde422b8727040e 0x25c6ed85dd00ea 0xab439b4057840e))) (q (q (w 0x81c393814300ae 0x16c17d40578e66 0x25e1cb8885065a 0x34342a881a91311) (w 0x1a6c37280970622 0xe5c602867f0d02 0x8e4043863e812f 0x1a62043c4890036)) (q (w 0x50e13982b103a6 0x16c3218669023d 0xd3467e89711222 0x6a61de83bf135a) (w 0x134c26a84b70a0d 0x654174850b0272 0x84402f89370afa 0x16c4248d5483a7))))))) (q (q (q (q (q (q (w 0xd342be89710316 0xfc418989ad06a2 0x124c1ba81a907e6 0x177403a80e1072e) (w 0x21c6cd873b12f2 0x122400d86250e4e 0x122400d862503d2 0x2b1c0db41a98e56)) (q (w 0x16d428585310aea 0xcba103c5d30c12 0x1eac18883b515ae 0x12246cd801a8473) (w 0xd344bc89ac855b 0x1cec1ba870f1966 0xe5c03a85dd0926 0x122400d86250e4e))) (q (q (w 0x6c31282ad03d2 0x6a404684890352 0x4e45664087810e 0x165c5c583f6811b) (w 0x6a0d4c7ab0622 0x3072156c489143a 0x1d42ee838b057e 0xab424b84951826)) (q (w 0x2ae4156c2ad03d2 0xd446818726857f 0x17741cb8499135a 0xafc22d845700ea) (w 0xb4a156c087055a 0x14c31e42bf928a 0xfc41988013077e 0x11041858c2b0d7e)))) (q (q (q (w 0x36a46f64379935a 0x34b439483030126 0x12dc1f68de3099a 0x1cec39a8e1909f6) (w 0xcb4199805b0622 0x17742498379069a 0x21c156811b00ea 0x188402b85230e4e)) (q (w 0x652049c4890036 0xc441958735011a 0x2343d883f0811b 0x1abc39d8a131492) (w 0x21c049838b0722 0x188402b85230e4e 0xd0a046c4890036 0x172c5194093874a))) (q (q (w 0x6c310808d0e76 0x3fa046c7370912 0x83c1cb8493085a 0x2342b586390ba6) (w 0xb24244801b0e4e 0x13e2046c087055a 0x1cd425b85b5162a 0x1ca418483ef0622)) (q (w 0x14ec1a788a9065a 0x1cdc5988d03012e 0x117422a84b90e4e 0x1d42ee845708b6) (w 0x123c15286390ba6 0xb2402b82ad011a 0x6e244801b010e 0x15e00d862f1729))))) (q (q (q (q (w 0x21e4c38b950035 0x195c17a801112e1 0x38403a87370e66 0x90470f805714fe) (w 0x1d643718796811b 0x3fe4c38b94812f 0x99a0f8c1f112ad 0x42c394873502f2)) (q (w 0x21c00d873704ee 0x28da043c08d00ae 0x174c046c5f5051e 0x1d41208e1f0e76) (w 0x12542168a7f01c2 0x1d404642679bd2 0x22fa046c5d30482 0x37ec37b827780f2))) (q (q (w 0x10b424983890732 0x29fc070801b011a 0x90470f8267022a 0x1532046c73b0c42) (w 0x1eac61d816f0f5a 0x18143d880bb03c2 0x6c0c28a551092 0x2eca046c08d0ad6)) (q (w 0x6a41de86770d82 0x2b0439442678f56 0x1cec31084290dda 0x1ee2152c08d0036) (w 0x32a435842ad815a 0x6a42c983bd0cf2 0x25405e41a98f56 0x1ec41f983f10066)))) (q (q (q (w 0x2f641786ad0cba 0xbd41df802b1539 0x30ac61d83f70662 0x25c05e838b0616) (w 0x25a05ec1850352 0xd3419683110512 0x2f41c8849306a2 0x23400d82a501c2)) (q (w 0x2c1a05ec63f012f 0xc2c5f541a98196 0xa961db86568513 0x38403a8bd90626) (w 0xe5c249842d14fe 0x6a04bc0970e6e 0x6a437b43799042 0xde408e81a98e52))) (q (q (w 0x21c04b872b0036 0x18bc58f4087817a 0x86c03c8568812f 0x1624092806f117e) (w 0x15e02b872a80f3 0x156411a86210b19 0x37ec37b873b074a 0x1cda05ec5011bde)) (q (w 0x29fc0708075054a 0x2361208e1f011a 0x6b63b081ad0f45 0x107c1f980ad0c06) (w 0x10b45a789ad077a 0x1254609838b04ce 0x1d41f385dd092e 0x360c39a421b830a)))))) (q (q (q (q (q (w 0x1ca437b82a9129e 0x47405e85010912 0x21c00d821b00ae 0x2f639b8057811a) (w 0x1cec085861d0e69 0x86e394872b18da 0x2f2152c3390ec1 0x18fc08a80870436)) (q (w 0x21e00d808d00ae 0x2f60c288230351 0x18fc04381a9823a 0x15e00d808d00ae) (w 0x73a043cab90ed9 0x161c1c4837b17d2 0x14043178233012e 0x8d403c408d8a46))) (q (q (w 0x25e05c8cdc80f3 0x3fa0e7c02d0c85 0x1cac00d805708ba 0x1cec4f687e481ff) (w 0x3fe02b80ff08ba 0x1bdc6fd833704ed 0x10b424c83890732 0xcb207fc01b01fe)) (q (w 0x26b4176821b938a 0x1ccc24c845708b6 0x377402b80750bba 0x78454740ff81fe) (w 0x9de5ea89170d02 0x32f46e383db1181 0x285c3b88103100a 0x117400d85dd0fc6)))) (q (q (q (w 0x40e291856b0972 0x249c216828f10ed 0x148c2e98b4f0c42 0x234081873b0553) (w 0x15c22e801b0a02 0x4c17d408d81fe 0x97a081c331065a 0x40c1f7831117de)) (q (w 0x1a0434f86e5180a 0x115c22d845d1886 0x13f44974339872e 0x97c3cf8159096e) (w 0xcb418483ef0622 0x115c22d89ad069a 0x86a1bcc4990482 0x86e1208339069a))) (q (q (w 0x377425c849906f2 0x3fc04680750bba 0x126219cc01b00ae 0xce43d383970436) (w 0x117403a85dd011a 0x23607f84b900ae 0x3fe22a8621101d 0x2df429d88b90b81)) (q (w 0x35843a882c51152 0x86e0c285d31992 0x5640bc89170f45 0x1d843ce89a116fa) (w 0x115400d821b0ee2 0xf8210dc05708ba 0x36045f143398c42 0x12cc2a083311432))))) (q (q (q (q (w 0xe5c1888bd5122e 0x5e45ea879e86f3 0xb144548b7d0a76 0x1ca21c7c75d0f32) (w 0x174c287857503fa 0x1d42ee89ad072e 0x15c22b845b08aa 0xe761cb8499011a)) (q (w 0x4945be81791add 0xe743ac8705058a 0x6c19c838f1732 0x23410d805708aa) (w 0x12cc50c438f8ba6 0xf9c2b581ad04ee 0x6c42d58b78873b 0x5e469c8b5716fa))) (q (q (w 0xde424c87a3085a 0xe743d38639072e 0x1d843ce82750196 0x122410d82c9071e) (w 0x116c22e801b030a 0xde6046805708ae 0xe3e081869f1885 0x33ca1cec32d069a)) (q (w 0xaa628086210552 0x37c426988b51235 0x16e40a785310192 0x174c3ae8ac1058a) (w 0x173c5cc80bc8193 0x358415480c90ba6 0x2341bc805708aa 0xe7424c40bd8036)))) (q (q (q (w 0xe6403c870c8193 0x6b418880c90712 0x1d42808523197e 0x1d8406582750972) (w 0xa9203cc3e708ba 0x1e9a0d6c3090622 0x1d403c80c9072e 0x2f422e81ad0972)) (q (w 0x15c00d808d06f2 0x1b140e7825e80f3 0xbd41768c43012e 0x123c60d832d0662) (w 0x1ccc120805700f2 0x2f61df87dc811b 0x32618889190cae 0x18c32980bd0c81))) (q (q (w 0xc241f78d26817b 0xcc400980c8835b 0x1cd20e7c311065a 0xa962e9862115e2) (w 0xba426682070e6d 0x13f42da81ad065a 0x73c1528735096e 0x38400d80750482)) (q (w 0x15c03c848f08aa 0x4c05e408d811a 0xc4448c832d0662 0x1174046873a8027) (w 0x32c6b9408d80ae 0x3fc4cf8d6f13ce 0x6142ee87f50436 0x45402b84550036)))))))) (q (q (q (q (q (q (q (w 0x6a42e9808d00f2 0x1cec04680790036 0x31aa02bc05708ba 0x1c3c39a80798622) (w 0x26b2046c05700fa 0x193205ec57506a2 0x1c3a07fc0a3013a 0x2f424c41a980ae)) (q (w 0x165c1f484de817b 0x1cac13882d6835b 0x81e0468728839f 0x23424b82670929) (w 0x177403a801b030a 0x86e02b807d0e6a 0x2f622b845b0179 0x99e051809d19d5))) (q (q (w 0x99c22b897b0179 0x23419c40bd835a 0x6b639b821b08aa 0x6b60d681e90435) (w 0x174c22a88a90e51 0x86c0d680bd0a76 0x177403a808d0352 0x1f439a821b03d2)) (q (w 0x73c00d408d80ae 0x6a4046811b022a 0x45436c40bd840e 0x46c00d872b04e2) (w 0x6b610381a9011a 0x2f40d688370e75 0x1cec08a81ce817b 0x2f439a41ad88ba)))) (q (q (q (w 0x15c00d807d035a 0x81c0d4808d0236 0xd5c1a984cc8037 0x1cfc328876880af) (w 0x1c72046c6951aae 0x23405ec7110ca2 0x27e43ab408d8d2a 0x2f20d4c78f0e8a)) (q (w 0x313439e40bd8c5a 0x1e5c6278758835b 0x132c05e81ad0ca2 0x6a600d81a90c5a) (w 0x1d143ab831113dd 0x1cfa0e7c01b0f1e 0x3846ab8b2513f2 0x27e438841e9839e))) (q (q (w 0x7a60e781e9164a 0x1daa103c84d0e7d 0x2ba4441421b98ca 0x86c133c12f07c6) (w 0x17540f480b7040e 0x112c2918aa30b52 0x7a60e7862d0352 0x2b7c0f482d90ea1)) (q (w 0x2a8c2d485d50c5a 0x73c22581a90a46 0x7e408a8d7a83d3 0x81e31682cd059e) (w 0x220a10dc3110c89 0x17540f483e3040e 0x2b7c551828f0b52 0x148c0e7844b0c5a))))) (q (q (q (q (w 0x6c39841a98352 0x27f46948256839f 0x1ee42cd8597077e 0x83463e41e98f56) (w 0x1ae434f839f05f6 0xcc41a386810d62 0x118c2308207865e 0x16a42ea82d8854b)) (q (w 0x1c542918b4917c2 0x18b4225801b011a 0x1c9c3168cd2811b 0x16a413342a9839e) (w 0x99e2258be10baa 0xc440308a6107c5 0x1c9c1548be10b52 0x73c22584cb011a))) (q (q (w 0x1dac13382a8811b 0x81a046c1cf011a 0x1eac2cb83bd151a 0x1845118207854a) (w 0x1d432885ed0622 0xb24316856b0036 0x23426580bd0e4e 0x19443cb4267839e)) (q (w 0xa9415642a98c5a 0xc4403083a11b62 0x6c03a86510686 0x17546d1862d0ad6) (w 0x14ac2cf85ab0bae 0x2b7c40385f50a52 0x1c9c05e82a904ce 0x132c316844b0a0a)))) (q (q (q (w 0x2f60e781a9011a 0x2ba402e812d0df1 0xf8c1748883065e 0x16a43a487110622) (w 0x99e2258be10baa 0x220c697812d0de9 0xf8c1888455054a 0x6c03a871f03d2)) (q (w 0x2d2414784b90ad6 0x112c5f085d50b52 0x1cd4174821a83d3 0x16a413381e907c6) (w 0x132c05e8be1070a 0x18b422581a904b2 0x33b2046c08d039e 0xbd454689730c9a))) (q (q (w 0x12cc6578917027a 0x288c39980bd868e 0xc4403080b10436 0x6a6097873e827b) (w 0x1d1c3d98d330e9d 0x7a63a586310036 0x12a43a784550215 0x4d44b2840f0846)) (q (w 0x18c43a5844b0036 0x31ac4ac426783d2 0x26dc71042a58bba 0xaa625584b10712) (w 0x14f422a8bd30352 0x1c44152874f0216 0xc4431881e904ce 0x141c3a4873f0e96)))))) (q (q (q (q (q (w 0x6a60e7844b011a 0x1c943908d330e39 0x7a600d87b30fb2 0x1da469982230ee1) (w 0x260c25542678eda 0x1cec0858d3308aa 0x288c1c487370736 0xc4413387b303d2)) (q (w 0x23439a844b0036 0xf720f4c1a9039e 0xcb43d582e9076a 0x12bc254838908aa) (w 0xc442258135081e 0x6c15b842284cf 0x2f4c68a82a8855b 0x1cec085853d08aa))) (q (q (w 0x112c00d82670e42 0x30f44c642a9855a 0x139425881650676 0xba41a3837517a6) (w 0xc4410d80b11446 0x1cdc15bc53d1816 0xaa615682a90e76 0xab65aa852f0a95)) (q (w 0x115457242d78896 0xb5c3b882d98216 0x33fa19cc44b081e 0xce438a8c4f056e) (w 0x1cd400d82a90eda 0x73c046850703d2 0x21144c641e98352 0x4a425388af0712)))) (q (q (q (w 0x12c415b8715081e 0x11546998bd30ed2 0x1db429e83110216 0x7a43188cd70ed6) (w 0x234283801b0352 0x2f4a0d4c1cf0896 0x1c420f4c53d19f2 0x371455081ad1632)) (q (w 0x1d3c29d85d30dda 0x1d2c3a38d3317aa 0x6b60e7808d0896 0x115411c805f10e9) (w 0x103c4a984af094a 0x88c39242a98896 0xaa438e87211a66 0x2f40be42238896))) (q (q (w 0x50417d40bd8f32 0x59400c864d0d46 0x2f41078193032a 0x2c410d8a23068e) (w 0x88c03a831100c2 0x73c225808d035a 0x313c40e40198352 0xb643a740bd827a)) (q (w 0x1d2c388840f05ae 0x4a46f3413d8896 0x370a0bec40f0896 0x25045988c0b0372) (w 0x264429e837500f6 0x5f4390820f13f2 0x12e422585dd027a 0x4f60f4874e80f7))))) (q (q (q (q (w 0x5f6188874b054a 0x1d7460782070f4d 0x32aa0d6c31100ea 0x654103c165027e) (w 0xd1c0d6820f11ae 0x313c030821b1446 0x1d418880b102fa 0x6403d84b90036)) (q (w 0x6604681cf0352 0x1d3a03dcad30d45 0x5f63a587471076 0x11844ec8d3113ad) (w 0x230c50082ed182e 0x1e9c0a087af17aa 0xba455241ad8f32 0x1c943ce840f0f5e))) (q (q (w 0xe2420784a68447 0x2cc438e84550252 0x88c29e8d330216 0x2f422585dd035a) (w 0x6a400d831102fa 0x73c04680190c46 0x42e09e874a817b 0xe240998b590f55)) (q (w 0x2f4c598870d0b2e 0x16b41ee413d965a 0xcb428582e9099a 0x27f46e8417d9a06) (w 0x8e42cb83bd077e 0x129c22a87ab0f72 0xe4c1cd870d0266 0x4f429f817d0712)))) (q (q (q (w 0x4f6188844b081e 0x235c0ca8393040d 0x2c4030821b1446 0x4f4392417d8622) (w 0x1d43d3820f02fa 0x71469d413d8972 0xd2c19d89890cd6 0x5f45968c0b1662)) (q (w 0x83c1ba853d1282 0x1774085813d0e6e 0x12e4311801b00ea 0x2342838019017a) (w 0x6639a81a9039e 0x1f62046c6231645 0x36413740bd8c62 0xae468c861a8217))) (q (q (w 0x112c3e2872514f6 0x4f45d78006827b 0x2f5429d844b0036 0x1c7438a801b0d2a) (w 0x4f60e780190996 0x4f40e780bd0e55 0x2629e8008817b 0x1c5431888010e4a)) (q (w 0x4f405e871d0e42 0x2f600c801b039e 0x31345768a0f0e51 0x1c5c7824e827b) (w 0x4f4626844b0036 0x1a540e780bd0032 0x1d72003c72b0036 0x2bb45c7813d9a66))))))) (q (q (q (q (q (q (w 0x73c3188801189a 0x236a0bec01b01c2 0xc446d08759016e 0x5f43cc879d0a7a) (w 0x6c0e786311002 0x1c05e801901c2 0xfac2ce40078e56 0x12cc5ea82c70bfa)) (q (w 0x5f64d38928817b 0x6a641d83ef106d 0x132c39d87cd0e6e 0x6b60e784cb011a) (w 0x18142c883ef09bd 0x1e7429e87c70c02 0x6b4265808d0f32 0x1f2c18341ad839e))) (q (q (w 0x2f43e642078c5a 0x1c741648241040e 0x1bbc19e8a2e817b 0x188c40386ed08f6) (w 0x1f32103c44b0ba6 0xb2410387250352 0x6b405e87210e3a 0x1c3a05ec007039e)) (q (w 0x350a0d4c1cf0996 0x2343b08275081e 0x6a405e81cf0032 0x20a461f8db8811b) (w 0x188c2dc88070dda 0xb2404687130e4a 0x2f40e7844b000e 0x2d9409e408d8352)))) (q (q (q (w 0x6ec4a0413d881e 0x4f45b28758835b 0x24390413d881e 0x6a4046813d0e3a) (w 0x260e78019017a 0x18b416487cb067d 0x23600c8007039e 0x45c02e867b01d5)) (q (w 0x2f400b832e817b 0x11542bf86f700ba 0x2f5416389170a92 0x614259844b0622) (w 0x1c0e7808d00f2 0x1e39980190012 0x23605a831907ed 0x2072004c0790011))) (q (q (w 0x1cda004c0090036 0x1c00487331a66 0x112c4048be0800f 0x95c00a80c88013) (w 0x188c15640bd8482 0xa3c05e40c98896 0x4f62258075100e 0x1c4c2dc8dc90c31)) (q (w 0x2d54311852f0192 0x20a438941a98ba6 0x324298813d0352 0x1c0e7873b16aa) (w 0x4f62c88bd28193 0x2e5431781e90f21 0x6400d87670e36 0x1a5400441a98192))))) (q (q (q (q (w 0x1db43188266840f 0x64003820703d2 0x7a439042238036 0x6a410382230473) (w 0x32400380190036 0x2631680088353 0x303419682ef0c91 0x115425383891abe)) (q (w 0x9045438311058e 0x37d414b86c51232 0x246436281291786 0x208407e42078482) (w 0xf741da8929015a 0xcc4196804905d2 0xb1c22a84a70712 0x4a4207844b0622))) (q (q (w 0x103c2258185040e 0x73c0d480c90972 0x2411c8019000e 0x3240038019039e) (w 0xbbc02c832e8193 0x119c5f386cb0c82 0x236c1fb83bd06e2 0xc4405b891915c2)) (q (w 0x6a600d881d0162 0x240d481e90e6d 0x32400c8007039e 0xc82004c735000f) (w 0x6627784f1008a 0x7a064c28907ed 0x260e780090036 0x195a00dc17f0215)))) (q (q (q (w 0x474538401f812a 0x6a608e86f68217 0x5240d7829104ad 0x31040b78c190cee) (w 0x216c362825d0176 0xdfc2b241498482 0x101c0f784ed02df 0x186430d85a91bae)) (q (w 0xbc432741cf8b72 0x13bc43681b683d3 0x169c2ec85db1496 0x18a42a9894d18be) (w 0x322413241ef8566 0x88e21b85e8840f 0xff211cc62316f1 0x2322127c3c30812))) (q (q (w 0xf2c5584267823a 0xa962aa895a8513 0x190a154c3c3082d 0x56c0b042ad8146) (w 0x190c6a9865682c3 0x11bc22184a6856f 0xb6623c83a285af 0x1472183c0d304dd)) (q (w 0x165c1f84319869e 0x15da19cca8d06ce 0x5844df433f8a1a 0xd5e120809d0146) (w 0x1cb21bcc6231339 0xe7603a83858012 0xe7e3b180090ec9 0xe8e0758a730661)))))) (q (q (q (q (q (w 0x9ba1dac0750e5d 0xa8c2fc43dd808a 0x11b462a43e18a56 0xfb65e0872e87d3) (w 0x18445581db0329 0xfb439643ef8282 0xbc45064385870a 0xe1668b838487ef)) (q (w 0xe161c2813511f9 0x320a20fc5b7178d 0x4d431884ad0ae2 0x108e206844d088a) (w 0x113421184710685 0x11d42544423888a 0x18c420681350846 0x117c2a186048847))) (q (q (w 0xc961fc83248853 0xfe62af831d16c5 0x111628a850d0ce1 0x1d9a225c01101d5) (w 0x11cc6744087810e 0x174c31c44678b6e 0xaaa23cc5f90bee 0xac43fc44af8546)) (q (w 0x25fc0228b80898f 0x141614e8dcc8997 0x2bba287c5b11611 0xbc27142b5856a) (w 0x14d650f80eb005a 0x3ac123802d109d 0x27cc12e82610896 0x1d43a9444b931e)))) (q (q (q (w 0x1d43b245418eaa 0x74a2a8c39f0a97 0x1b8429041d38736 0xe544be45218d0e) (w 0xef423087aa872b 0x1d400487748ac7 0x15c614c82cc8acb 0x12b22bfc5231599)) (q (w 0x106c1f84583881a 0xd341a44585877a 0x167e1a88c348693 0x107a2d1c7db08c9) (w 0x10b42f5441f88e6 0x170617484c107ca 0x173e2e98621124d 0x26122e8c2991591))) (q (q (w 0x175e12080a10152 0x16dc1c083871741 0x28467143878222 0x5ac18a84e48bdb) (w 0x1cc1c0810c8bdf 0xc8c203407387fe 0x18ac2398582821b 0x3a44988a208b07)) (q (w 0x17f631d86168beb 0x12a230ec4731245 0x18fe23586318886 0x37da327c0dd1689) (w 0x10f432483bd08c2 0x1b1c05180a7013a 0x18ac0978b1c8ca3 0x374158826e8ca7))))) (q (q (q (q (w 0x294324465d8b7e 0x1714453409f813e 0x71e0e38934814b 0x13e427781790a11) (w 0xef465b83f08cd7 0xe5c22b84928cef 0x19ee09a87e68cf3 0x3234ac59307e9)) (q (w 0x1902032c06900ca 0x22b44aa4069813a 0x1ae63f883d68d5b 0x1262360c30b0d5d) (w 0x1b661c886cb8872 0x30a2152c31d0549 0x941f246e3841e 0x1bbe10785708ddb))) (q (q (w 0x3aa37ac2411665 0xab237cc0510062 0x1841d142ad813a 0x16ec18e88e68e1b) (w 0xf0c22183de8e23 0x1cf62248d7e8e4b 0x240c39e863f0685 0x7140df82d28c7f)) (q (w 0x1d16028889e8e7f 0x58236bc4b70dad 0x141404e80a3052a 0x1d1e120825f10aa) (w 0xe4c35882b71489 0xbea3a4c643071a 0x11ac5a0474f868e 0x1e5e3138a0a88d7)))) (q (q (q (w 0x13ce21b84f30931 0x369a3cfc2fd1619 0x26a453c47ad8756 0x18fe204863e8f63) (w 0x2acc2c3412f825e 0x1ef659384ac8f67 0xa92104c2090af9 0x149421f42a58b76)) (q (w 0xf2459783228f8b 0x3742df84068793 0x16402886428f8f 0x1f2e2df8ab48f93) (w 0x1f3e4bf84cb0641 0x1ed23ecc62915e1 0x1ed61bd83770f86 0x2a223edc69f0205))) (q (q (w 0x25dc26747dd93fa 0x16c413184068fc3 0xde6239837884c7 0x120c3f1c5b713c9) (w 0xbac44e47e58ab2 0xa9627d82a48fcf 0xe2c2ff836d0659 0xbc18d436d88be)) (q (w 0x124a18dc32d0666 0x2e723f8c45f0716 0x15a204cc4210132 0x10862c4858f0c52) (w 0x2be23fac5b714ad 0x35c13547f9863e 0x10023ffc5bf049a 0x70426448018b76))))))))) (q (q (q (q (q (q (q (q (w 0x13264e982d08383 0x25a4403c1bd05a1 0x2c42225c11b0896 0xae45d648098232) (w 0x204e3148a1a901f 0x18645bc81f31095 0x2086310881d8ba6 0x1ac2408c81117c9)) (q (w 0x7cc2b348238f92 0x12dc27e894283e7 0x8c1ae83048acf 0x1a605180688047) (w 0x79a19cc3650671 0x9b20f3c2870392 0xdf4536436588c2 0x1d43ba483b8642))) (q (q (w 0x1e2c03a877e908b 0x16f418f8d1e9093 0x21de3ff800c909b 0x17da442c0750f0d) (w 0x16f400d444f889e 0x225e06f893a8037 0x1c6244ec4fd0e4d 0x22ae38b889f80ea)) (q (w 0x1d0a456c3b50e59 0x17da457c74100ea 0x357224fc5f3093e 0x20742f983591b2e) (w 0x14bc2e986130c1a 0x38246cb844e9167 0x22cc27c831f079a 0x2f6c13788290ace)))) (q (q (q (w 0x174c0bf84b70b7a 0x113c20848b58a5e 0xd6411c444f893e 0x365c70484d30822) (w 0xb0c4148567089e 0x8e629785d3096e 0x38242738bed0821 0x127e29784b7099e)) (q (w 0x2c822b3c5d3089d 0x127c2b38d97039a 0x12dc2de831f0472 0x182c20341cd8a5e) (w 0x8e62e985f3089e 0xd642f8860b021d 0x8e46cb84d3020a 0x2c0c132827d01e2))) (q (q (w 0x2db427c88e51166 0x22d42d8824b039a 0x174c0bf84b70b7a 0x1052087c3430a5e) (w 0x33c06f841316aa 0x43e1a1852f021e 0x12845a282c50da1 0x1cc20e6c44906c2)) (q (w 0x454510842d092a 0x182c132827d05c6 0xf0c20384550c26 0x16f427c81cd082a) (w 0x12dc269802102fe 0x1b5439541cd96da 0x8fc159823984ae 0x5fc078893b04ca))))) (q (q (q (q (w 0x9cc15982dc889f 0x16cc308826e893f 0x16ce11f82388acf 0xf64227849f0ace) (w 0xf660bf85bd09f2 0xf641b08d250479 0x5540e381cd081e 0x134c09c8d970042)) (q (w 0x12dc5b683431106 0x3408780d902fe 0x104c5fe84168043 0x9bc13285b104e6) (w 0x20c45fe41c78566 0x736209841704fa 0x1d0c3c486ef0ec9 0x184c203823d8f0e))) (q (q (w 0x5fc0e382651062 0x11c38043618b7a 0x2e443c38765165a 0x1d2459843d980ea) (w 0x540508253088a 0x111614c8d690bd6 0x111421b80470e05 0xc62023c029165a)) (q (w 0x17ac5b8813b0dc2 0x1e4421b8b731ad2 0xa414c80470e96 0x1b8c3c9402981c2) (w 0x1cac01487a50e9a 0x1d41b080f307b2 0x73427c853b0972 0x2db425b85bd038e)))) (q (q (q (w 0x1bfa014c00d02fe 0x1dec3b18b2d1a4a 0x840e381cd0052 0x14ec5b6810f01b2) (w 0x5fc25b85bd09f2 0x92c00d4021801a 0x8429981b71052 0x12dc2de84f90ac2)) (q (w 0x6e006834302fe 0x14cc010c8830999 0x139c2b081b70826 0x375c13786170496) (w 0x12dc2de82b30c56 0x11e70b81b68053 0x13f443c88f9029e 0x9f43f640d98b7a))) (q (q (w 0xa4209888301b2 0x5fc1a1831f0086 0xc7c20a800d0036 0x1fba014c00d0036) (w 0x5540d98105089e 0xfc021810f0272 0x3ce014800d0036 0x1a646eb82730bf9)) (q (w 0x134429984e71052 0x220c20780f309a6 0xd0c0bf84b70b7a 0x3400d8043021e) (w 0x113c25540f38052 0x133c6f283590272 0x184c3068533099a 0x104402182651052)))))) (q (q (q (q (q (w 0x12dc0bf84f1063e 0x4e411c41c78b7a 0x92c0db8533099e 0x9cc2b384b7047e) (w 0x16f447c84f1038e 0x43c1a1817f096e 0xc7c07983cd0086 0x71e006801b0052)) (q (w 0x1dec3b186ef0ef9 0x126c30b41cd8e82 0x8f211ccdd70c3e 0x8e415981cd00ea) (w 0x3cc20881c709ce 0xc7c087817f0b7a 0x3ce006801b0086 0x13f4430814f03e9))) (q (q (w 0x10c01480f3021f 0x2b6a00dc00d0036 0x2d12014c2c508f6 0x10c09c817f0b66) (w 0xd642fb40f3801a 0x365c07985d3131a 0x10c5a9810f096e 0x341a1853302fe)) (q (w 0x12dc1a18533099e 0x5fc2de88f9008e 0x3da023c00d0086 0x379404440f3893a) (w 0x382409284d30046 0x8ec079863b0a5e 0x185c12581b703ee 0x20a46eb826f0c3e)))) (q (q (q (w 0xd0c25b85bd02aa 0x43c01f803b0036 0x340bf804316a6 0x1542011c04709ce) (w 0x22c07b8115057e 0x22bc23c828f0392 0xbf41a9835906ba 0x12545f840898a66)) (q (w 0x17dc21680f7022a 0x188c04484d31b2e 0xec18f801b096e 0x14cc5a9810f007e) (w 0x187c22a83430046 0x10c0bf8dd70c2e 0x11c27385bd001a 0x224014863a8113))) (q (q (w 0xfc2de8dd70c2e 0x139c0bf804316a6 0x3401181b3008e 0xc7c4564023858a) (w 0xacc13e4029801a 0xa4287826f1af2 0x6c1a1817f0b7a 0x6e011800d0086)) (q (w 0x3662011c88301b1 0xd6c12584cf029e 0x12dc2de80d90ace 0x8c1e68c5109fa) (w 0x5fc18f80430036 0x210a00dc00d0686 0x7742b783710836 0xd4416686030c02))))) (q (q (q (q (w 0xa643ea85c5152a 0xa612588248047 0x15fa01fc12905ad 0x11e291843f1776) (w 0x179c62283511081 0x17a420d85c50faa 0x200c13683710b8a 0x22e2cd8d108113)) (q (w 0x3664a58b510fbd 0x1872079c0e3059d 0x12c4483410f8b6e 0x21941778bb082ab) (w 0x23d434283490c92 0x13644e5417f8a92 0x11840bf83eb048e 0xc4413686c502fa))) (q (q (w 0xd2c5cd417d9232 0x377a0bfc34910ca 0x135c00341c78c52 0x7360218324800f) (w 0x160a0fac475199d 0x17641f441f7826a 0x8ee06e84c68473 0x1c9211ec5bf060d)) (q (w 0x120c3da423f8812 0x7be2dc81ee848f 0x50a137c487070d 0xbc435c41438196) (w 0xb5e2de866a857f 0x1c8a0e9c18503a5 0xbdc6b542ef814e 0xbde14c82e907aa)))) (q (q (q (w 0xc1e31385d917bd 0x169c43881e509e1 0x35242ce41e58b6a 0x324c0e18854864b) (w 0x10f4432434b853a 0xd6633f86bf18ba 0xd6e2e3841b0bd1 0x4321aec3911989)) (q (w 0x4362df800b01ae 0x321b0c54b0ec5 0xa0412e438781a2 0x16dc2398b0e8503) (w 0x1d40048778879b 0xdac67843d98f0a 0xda41b387fa87d3 0x1cb4003873886d3))) (q (q (w 0xcc43a7832e800f 0x104e237863087d7 0x1eda222c5ab0fe5 0x120430c444f82c6) (w 0xc2453b44618bb2 0x1174163446f93de 0x31c1e5893e858f 0x2cc03f4481881a)) (q (w 0x263c16889b10896 0x275203fc11b12d2 0x1b2a059c4330876 0x116c22b833b12f6) (w 0xae440944339972 0x124c431857a8897 0x1f2409183308937 0x153c37286e70d02))))))) (q (q (q (q (q (q (w 0x127624286148247 0xcca24fcd2b07e1 0x28a21d9c2ed0766 0xbfc1f244c78616) (w 0x55e0ab864c85ff 0x1b8419d851d18fd 0xc742388b8289b3 0x8e6315823888e3)) (q (w 0x139e0db887110b9 0x31e20e7c0dd039d 0x13b430f44fd890a 0x174c31d450f880e) (w 0x152e19c833a8a5f 0x159e41087e51bf5 0x10e419887c91885 0x13922b7c96b072e))) (q (q (w 0x214a272c1db03ba 0x145410445838b72 0x16ce0e387ce8a2b 0x1622042c0850429) (w 0x116462e45f18a4a 0x11be0b1846e8bfb 0x2402305c3811941 0xd3443f460d88ee)) (q (w 0x184e2218af28c23 0x1da30bc0090e71 0x176430c40778aae 0x22c0cc461d8b6a) (w 0x3e403782788117 0x1b14055463181ee 0x1a661cb8bfa8cd7 0x1fe217fc44905fd)))) (q (q (q (w 0x2f440f140d181a2 0x59e0ef854902ce 0x77e00480750ef5 0x1d1a0f1c2951399) (w 0x10b435646b98282 0x178c6bb83e48d97 0x11f45a043e5885a 0x91463145e38b6e)) (q (w 0x1b8e2398d5a8da3 0xde01c803704c9 0xb7201cc1d51b65 0xac40658d39045a) (w 0x339c4b941d584e6 0x1c0e65d865e8dcf 0x1e02392c4370e59 0x15943c04741908a))) (q (q (w 0x1d1e05387728e87 0x1cba3a4cd170e2d 0x28c652474b873a 0x1d3e04e86708e9b) (w 0x1ed639080a70ef5 0x18723dbc3010685 0x2740ab461d88da 0x299c6e541578146)) (q (w 0x5041f2896c8fbf 0x1fbe053876287cb 0x23323fcca111869 0x55c19d46cb8d96) (w 0x125c60984310716 0x143442b4157892a 0x1fbe3f787148ff7 0xec237cc6f905e5))))) (q (q (q (q (w 0x223a1d8c555063a 0x76c0a445558a1a 0x1c0e46287029043 0x1f3442d80310bad) (w 0x20962af8af48baf 0x29e21c3c38714f1 0x1fea063c387018e 0xe1e28685df0b82)) (q (w 0x168a3fdc9af092d 0x120c42545a38b96 0xe6438448418abe 0x210e22b8ca28e13) (w 0x2d9a422cdfb156d 0xd5c341485382b2 0x2dc12f815b06af 0x19fc202415b8482))) (q (q (w 0xa7468985e684bf 0x904282815a880b 0x904282835682b7 0xd0419e845286af) (w 0x1434289810288a7 0x21760668afa90af 0x381a154c2a907fd 0x8841704487890e)) (q (w 0x30d4052422185ca 0x15144e9857a90c3 0x21e6245860290c7 0x10fa43fc5c90da1) (w 0x12144b1488f9106 0x208e0588822915f 0xd061a0847d0791 0x10121e4c4310929)))) (q (q (q (w 0x103c17f48b38b36 0x15144e8857a85ff 0x90c4e3874e916b 0x22fe2e288c5052a) (w 0x35c21f0c62f07c1 0x1cfc1698a950376 0xe5c28a48c1852e 0xcca1acc65f06b2)) (q (w 0x19f2461c6110726 0x1adc36848c98b8a 0x14f4104868705b6 0x190c3088ccb0726) (w 0x232462e851706b2 0x16c02983750b8a 0x18ac123420986ca 0x10341a042db83ee))) (q (q (w 0x74e2b581d286b3 0x145e0c98c4b0661 0x14942c7835309a9 0xacc31587bc86a7) (w 0x14bc30d44d588ee 0x2942292c5b50c3e 0x11f430a452f8b6e 0x1ac230ac5b70bb2)) (q (w 0x28c07186431826 0x1e240fa875e8da3 0xe7a3dec77d0f26 0xe161c2876303ea) (w 0xe143a98bc10ea9 0x34da1c2c7bd0e62 0xd5433d439f8276 0x101a0fbc47303ee)))))) (q (q (q (q (q (w 0x18bc1104355819a 0x23261a8851c8cf7 0x17f2466ca250cbd 0x12bc47f45fd916a) (w 0x2972110c62f0442 0x79c2c344af878e 0xbdc5b941e79142 0x78442d42f78532)) (q (w 0x234e0ff857b1143 0x329c65d81411191 0x75c01348c98356 0x1cba013c15309a6) (w 0x7fc09041d78012 0xf7602183dc8243 0xfc2269c5a11499 0x116c29f831711b2))) (q (q (w 0x16863138af687e3 0x233246cc02f0c99 0x10e421881bf148e 0x2a5408d8d5905a6) (w 0x6fe2e282990faa 0x2152466c8a10c01 0xd9c26c48e78376 0x13661cb857486cf)) (q (w 0x175a3e5c40d0f95 0x300466c48fd814e 0xcb247fc53d116a 0xb3a480c2eb0722) (w 0x76c66c4807900e 0x1524401490393a2 0xf2c06b84068a93 0xc43e640d78b7e)))) (q (q (q (w 0x804672490790b6 0x1b841c5851d0926 0x19b433986470cfe 0x35a43f38d6b0296) (w 0x88c2c985c70b92 0x242605482990972 0x2424488c595170d 0x27a2484c2990446)) (q (w 0xc6c1dd802f0152 0xbac3f3890112e2 0x35b45b9402f872e 0xeee21b82991ad6) (w 0xafa0e0c1c50381 0x21e418d41c584aa 0xfdc26186a70b22 0xfde21a89d70d02))) (q (q (w 0xc3c28f85ed0db9 0xe2c2c8832d0986 0xc3e21a83f706da 0x22b21fbc44d104d) (w 0x30c43a444238846 0xfb2211c423089b 0x362a211c4230012 0x2543e644c386f6)) (q (w 0x1d261df89288a3f 0x3b61fe80ed080d 0x1f6e35889d50fb5 0xda42a3846306dd) (w 0xdbe14c8aae86d3 0x27da3f3c8a30bd1 0x4446c482787aa 0x126a008c333065a))))) (q (q (q (q (w 0xfec6a6449b90e2 0x21e653a875287f7 0x13d2392c7250e71 0x1c02451c4f11a8a) (w 0x30237fc6ff00ea 0x4ac17248d98066 0x102c42e421f843e 0x69e0d387269237)) (q (w 0x1c9a384c3970e11 0x68c393406780ce 0x230c360832e8347 0x195c342805b002e) (w 0xef45a682950f76 0x14140cc8593077e 0x171c35746c18482 0x1adc18583930b3a))) (q (q (w 0x58c19783331216 0x242e02d8a2d002e 0x178435783931a19 0x1fe2491c5c50b8e) (w 0x1adc28688a7196e 0x24a41b589230b3a 0x190c04b8a7f07ea 0x1a1434386eb1216)) (q (w 0x1eec42a8ca70d06 0xdae12085050332 0x120c1fc85a70fb1 0x120e242844a87eb) (w 0x214a3ecc3d10979 0x2dc63582610612 0x1fe6410885a816f 0x3202410cb6b11a9)))) (q (q (q (w 0x714367485384e6 0x7166a382f107a2 0xf462e985b70939 0x12767018c75059d) (w 0x278a16dc40d05b5 0x144c4e148a786e2 0x7e00a801e9217 0x24963e68923920e)) (q (w 0xfda493cddb0e61 0x242a043f78c5a 0xd6c1e4462d8eaa 0xf8e6fd83e28793) (w 0x1a131c5a504c5 0x16d4420400780ea 0xd062db83408b4b 0x7da16cc12d05b1))) (q (q (w 0xf2c08641f7881a 0x75609381d4821b 0xd62371c6270dc5 0x16dc45743598b6e) (w 0x22be0ee89029083 0x143a451c5b51145 0x10dc059450f8b6a 0x79e31081e68167)) (q (w 0x14d218bc31706d1 0xf9436543698966 0x896112872687cb 0x1c9a113c2270e4d) (w 0x53439342298452 0x86610c8726829b 0x1c9a118c2310e4d 0x140439342338466)))))))) (q (q (q (q (q (q (q (w 0x13fe27f87268a03 0x1c9a138c2710e4d 0x8743934235846a 0x1be0378726843b) (w 0x1c9a036c06d0e4d 0x9d4393406b80d6 0x5ce0b9872684eb 0x1c9a0bac1750e4d)) (q (w 0x53c393417982f2 0x5460a88726829f 0x1c9a0cdc19b0e4d 0x67c393417782ee) (w 0x6760ce8726833f 0x1c9a0d2c1a50e4d 0x6140c041a18342 0x60e0c281828303))) (q (q (w 0x141a284c1850a11 0x61413e4507830a 0x9ee0c2827a84fb 0x324a0c2c18504f1) (w 0x69213cc29d073e 0x5e427a45358466 0x1c9e0bb800c89eb 0x195a143c287054d)) (q (w 0x7ac0c042a7979e 0xafc12a8b729207 0x13d2497c2f1086e 0xc465644f58b7a) (w 0x22c41f78c57194e 0x1ae2018c0610282 0x289c68546b981c6 0xb920cac1950322)))) (q (q (q (w 0x33ac37542e584e2 0xc4413b80d9077a 0x53c0d040d98162 0x740cd88768343) (w 0x9d40368876803b 0x14d613885348337 0x21de2df827518b5 0x2d14162826f0f7d)) (q (w 0x1ac048426f81ba 0xbca035c071044e 0x16ac2874071979e 0x2466198b531a3a) (w 0x34088806b0105 0xdfc13e84a1063e 0x1f2c20087c70946 0x28c4476861f09ce))) (q (q (w 0x16bc2d8824d0c12 0x16f43f68d4d1bae 0x9f41344083858a 0xb142de850f0b56) (w 0x2eaa179c08302f2 0x16a451888ed12ea 0xb142de872305e6 0x1dbc041817902b2)) (q (w 0x187c2768b8285e7 0x1622250c5bd1462 0x9bc117852d0756 0xc7407885250686) (w 0x1f1c13484ed09d6 0x176443887cb0802 0xbcc25085a90b56 0x16f4162808302f6))))) (q (q (q (q (w 0x13e40c084fe8107 0x2bc42a985a709de 0x5ee1e987ae81e3 0x606114821d036d) (w 0x4442d4860b06a9 0x35aa117c4851ace 0x9c4490426f886e 0x1a8c1f542f382f2)) (q (w 0x1a8c1c6810286ab 0x1443e4864d0d62 0x1b45f943d380b2 0x13ae0628d4e8947) (w 0xde6dd80370019 0x1f61f3807d07b1 0x2b413585af1179 0x13b62de81791c32))) (q (q (w 0x13be6dd80670019 0x67a292c0150295 0x5340ce458982a2 0xf9628683e48f7f) (w 0x22f60bb80df04c9 0xf0c5678403040d 0xa5c10542078b7e 0xb9615982e48417)) (q (w 0x81a365c2990d95 0x5dc5a9420781a6 0x8cc1b94177819e 0x2292476c80b0c52) (w 0x227425b88a582a2 0xdf61be8c889243 0x1e4a498c1790335 0xa40d245658aca)))) (q (q (q (w 0x6da014c26504d6 0x20a4125826502e6 0xd1c4ea46f18de2 0x5f60be8802926b) (w 0x1b1454387f91785 0x9040c38907059a 0x5e427f81a48ff3 0xcfc0f0885e926f)) (q (w 0x93468e433f83fe 0x89403687be9277 0x16c412684e7001a 0xbcc0bb81790b5e) (w 0x1b041b547bf9016 0x145443d857486d7 0x24fe34f82fa8d83 0x16ac2d7883b11c9))) (q (q (w 0x5dc0bc81b1036a 0xacc2da87bf05e6 0x144c1a485e48f7f 0x24ee062893a91cb) (w 0x13424a0c9e11491 0x12dc27d815913b6 0x227436b49439702 0xa40d1494582f2)) (q (w 0x252e05887c89293 0x23d62e288f50c01 0x51e28d81470989 0x1e3a046c45d0119) (w 0x1e443ca87670906 0x14bc20b83fe8907 0x96450347918646 0x25362a983d08f2b)))))) (q (q (q (q (q (w 0x30b24a7ca090895 0x66c00688e906fa 0x3be033806d01de 0x66e27f817513bd) (w 0x22321bec5a51089 0x12c43d9484582c6 0x13fc2ab819b043a 0x87621187628337)) (q (w 0x16dc2d28bdd1039 0xe84229455788e6 0x11cc1e68b3a88a7 0x13ec37445a58b6e) (w 0x1e5c43781e48dd3 0x8940db41e58aa6 0x186c17185db0ac2 0xae430e42e38c32))) (q (q (w 0x158616d81f70686 0x14cc0a9830112c1 0x186c1bf85a482a7 0x11cc1e18409049e) (w 0xdc17f83428603 0x9cc09a893b09aa 0xde11c82b3081e 0xbfe405813505cd)) (q (w 0x1356412861d0685 0x16d417985ab177d 0x176e4058ba48a67 0x7dc16d83590685) (w 0x2b43e18bfc83ef 0x211413083090a76 0xb6e239816313de 0xd66221846d0955)))) (q (q (q (w 0x3c427c804117f9 0x169c2a987c30b6a 0x162a020c47315e2 0xc741a183a70a5a) (w 0x103c59540418082 0x37c1ee8bfc81e3 0x108459b8153001a 0x16a42d586e30a5a)) (q (w 0x11cc4758ae7021a 0x16841a183a70b72 0x12a206fc2390566 0x4d4078873d0c26) (w 0x128c27740f1881e 0x103c09a84eb04e6 0x54e0518ad4821b 0x251a210c7ab077a))) (q (q (w 0x103c078873d0826 0x149c56640f1826a 0x12146b7446d829e 0x183c0ac891e8953) (w 0x16b42588deb10ee 0x34c13a85b70b5e 0x13be0a784ce89d7 0xf2c5ed45318a62)) (q (w 0x1b400643cb849a 0x7440d3406780ce 0x174c25441cb8396 0x98a0e8c7290c76) (w 0x264c45488bd1532 0x174c24282c50fda 0x12a613a80d30c76 0xa6014814d0e4d))))) (q (q (q (q (w 0x89c2fb870917d1 0xf2c01481a70392 0x1bc40e585b70ba6 0x9d4069863b09d6) (w 0x3bc08a84a90e62 0xa639481d10e6a 0x22b2077c24d00cd 0xb146b340298052)) (q (w 0x1e420e4c5b9090a 0xffc2d8837f07ba 0x121416284011152 0x105c2e981cb8b72) (w 0xa4394863b01ba 0x115c1a489ac83a3 0xfc455c896b0622 0x17743a3807503be))) (q (q (w 0x77e45583d90236 0x18ec0e887430aa2 0xb146dc40298052 0x34c0e8c6f10362) (w 0xa42db872904ea 0x9d406581d08797 0xa41e5862d0b72 0x7a4484875883a3)) (q (w 0x1d4c3af875d10f2 0x121468d41e98ea2 0xa40f483cb84ea 0xf2c3ab43ff83a2) (w 0x1e0a1e5c02907fe 0x1d421b83bb1212 0x3f422a88ba87ff 0xcc402480cb1a36)))) (q (q (q (w 0x1dec3b98311072e 0x7a413a83ff0ef2 0x104439883610e72 0x74601481d10796) (w 0x73e24282c5039d 0x1dca014c7290052 0x2c42b741e987fe 0x1c5c3bc8311192a)) (q (w 0x1ed439c81e900ea 0xa43a0836103be 0xf9c47e402983a2 0x420efc72d03a3) (w 0x337a1e5c0a107aa 0x77c01444a9837a 0x263c70a4029915a 0x2c5c54b83fc89d7))) (q (q (w 0x16dc30c861b0b52 0xb3c14785f287fb 0x9d406986f10a56 0x22b439486210ba6) (w 0x24241dd87588aa3 0x358a2b7c8790ebe 0x1ca22a8c0290aa2 0x36ea2d6c621140a)) (q (w 0x18b4380827500de 0x47408a85ad0822 0x52c33786dc823b 0x2a46b48b730632) (w 0xa6413783bb086e 0x34c37881b90e72 0x1ce2137c2750ad6 0x4742b7826f07fe))))))) (q (q (q (q (q (w 0x47601480750aa2 0x474137c07511f9 0xffe2d688ac823b 0xffa208c0a70e31) (w 0x72a014c02904de 0x16dc06e84851746 0x15465ae82ee87ff 0x1d42a8811b0bad)) (q (w 0xffc0f487388aa3 0x1d420b85510ade 0x33ba014c029023a 0x9044d6811d883a) (w 0x1cac014872c83d3 0x4546b140298e62 0x1d7c13a80d301fa 0x3f62408067081a))) (q (q (w 0x188c1bc82471069 0xa44568739081a 0xde613a8c66848f 0x19c5ae81151671) (w 0x11121ffc481081a 0x107623d8d6f0196 0x91c01483ff1159 0x19c2068b38848f)) (q (w 0x91c1b0848111de 0x1ce2123cd170052 0x91c39643ff8e96 0x1076094841c848f) (w 0x1ce4222cdf31039 0x91c2db84730c4e 0x154603a872f0052 0x1f942958bdd0bf1)))) (q (q (q (w 0xa2c419452b8c4e 0x14ac2ad8343036e 0x119c20f87e507ee 0x16c447883228517) (w 0x9d43e58b8308a6 0x91c3138d17081a 0xa423985510bba 0x9bc39440298b6e)) (q (w 0xa64568029048f 0x16dc23986270889 0xa6014872c87ef 0x7e411282190935) (w 0x334117444585ba 0xa42db81270572 0x3742d581ca845f 0xa439482710476))) (q (q (w 0x8be0e8822f082e 0xff2229c02911da 0x105c24dc2b9090a 0xa4117862908a6) (w 0x119c0e7875e845f 0x114e31585fb1342 0x1132233c1cf0e51 0xa6014822f03ee)) (q (w 0x1cb20fbc5271ba9 0x18ac0e740298052 0x1cb401483b4845f 0xcc430888228053) (w 0xc441cb83f1157e 0x17ec50b87948a57 0x18ec0e745518ad6 0x15be2168652839f))))) (q (q (w 0x16b63b4892f0edd 0x34c13a89311291 0x227425b884d02f2 0x1fb22f9c5b50e1e) (w 0x13f22fbc0d304ea 0x1c741cb88950612 0x17cc2fb84170e42 0x1c6a27ec02902f2)) (q (w 0xa40bc84fd0bee 0x16c41fd4247848e 0x12dc298882909ce 0x5e444e86d711f2) (w 0x7f7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(3,8322342999),(4,16980287575),(8,224855497146386),(9,31133049948863736154619920),(12,74357719601440902302318798),(13,42374010715946587046437488984683856004),(14,64986515060305552884154408),(15,378322711275036678),(16,71335183677961896652873934),(17,69827377807425),(19,8449626707038510841989),(20,140203169316904),(23,34155917976800759493804109),(24,37782658289921381200183300),(27,9408852904618971553945),(28,1044961022799487149),(31,8302021240249244057753),(32,2854842513474000277851872620734457832185118893),(35,9335137995816192155860),(38,62127104729095),(39,391835709717291015),(43,1044961022799651021),(50,84122438606985),(51,84122438541352),(52,26373988358),(53,7674624745369370665000),(54,84121834528808),(55,84122371432488),(56,2069021205924277774537687931355140),(57,549710667369788644338594611334),(58,712789),(59,72846303883324159557943441),(60,56630687752217),(61,1463717709329129476),(62,139098422296663),(63,572010483352526873),(64,999917329071923353),(65,5172638440534633195258145399816316),(66,752686888506613150203798364169),(67,8855446067256540790816),(68,4686036006255144214588),(69,47832447131655),(70,4685936918815997894663),(72,5172586444332641761656360746033302),(73,1085487370991141009),(75,1787976884513071108),(76,3505268729757827711052),(77,12215279771),(79,222656809082886),(82,572025879736918108),(88,56630687506451),(89,37783064352511172675223568),(91,77077913376038250873282585),(94,3800421138535264215064),(95,10256777044790389964818),(96,3173083187703512612868),(97,77380587593326033643208864),(99,8523395679932774555780),(100,4169419075903608242180),(104,8523368657784918974599),(107,999917328065290387),(108,2555860939762476887834575279169540),(111,42540468476322859581064279361309769769),(118,74357129229057803179991193),(119,824257148368265256),(120,9445818456958840610969),(121,35738154639383),(126,5172638438720985932158601492086824),(127,27447730182),(129,11953940565911384195142),(133,53332622712849),(134,8301994206005082398760),(135,1148541614467752086),(142,53882311630898),(144,508963388110790697),(145,2555860942179922658157415312334866),(151,9445818456958974992577),(158,67627347927127),(161,8523265060148270538897),(163,68726255534125),(164,30831335034324838684934184),(166,95118829854760),(167,125905692565544),(168,125905155432488),(169,3468393257657849970713),(170,9076870067981147463751),(171,4612122919274128080921),(173,4612077863484497666073),(176,17531453724441157293981700),(179,572013781216280623),(180,382837857251065862),(182,17531416839961858464342022),(183,1080995317645107374),(184,27204041017110589860069415),(185,100617059360808),(186,127005338427432),(187,9408708772935536533544),(188,127005875298344),(189,463926292661297193),(190,4686036001306335174700),(191,69827377602630),(192,132503634845736),(193,1035923583015108649),(194,105565532897321),(195,35738154885161),(196,2576145824338996111338504921956356),(202,2535578529552997117917126090424328),(203,572024230469533743),(204,391843407506776071),(205,633899657944392071698568478760),(206,6789194543930004275240),(207,8560118009300832780328),(208,70126146939162904421793832),(209,8560118003803140194344),(210,8560118009300832550952),(211,8560118009300698333224),(212,79171347292193),(214,4685981960860659458085),(215,216057927548972),(223,572025878662881305),(224,55529901105197),(226,1153060599606452265),(227,140203907473601),(228,631424986754742956026634698902),(229,5172633488472318390325927358955670),(230,126458401448087),(231,77078319240432829802741943),(232,14429102135),(233,125901665017873),(234,8892371081157416509593),(235,16980295893),(236,77378373754333265394868369),(239,14430142519),(241,8389361723),(242,633902378396466153429483135184),(243,631425893670518148126872502461),(244,37480316388772901556944951),(247,9408924972660920164535),(248,1139516821416157327),(249,1144046262788145343),(250,123709488275639),(251,596757225082654602035285229700),(254,1148555358832615535),(257,980482665629869768148489871384),(259,569517707998593439310722556057),(260,314474553079705566995408035849),(261,7583834157),(265,118478530806414892184436742),(268,106114751782952),(269,463918594938707993),(270,1139534415010627648),(271,9445602264933461328017),(272,1139543209829400736),(273,563017030140862524),(274,106114751766568),(275,97318390079528),(276,132503030833192),(277,1787959290313760772),(279,9408920465211928354999),(280,106114751537192),(281,132504104607784),(282,132503030603816),(284,1148541614736023735),(285,968380035106267314),(286,7932955736241568268441),(287,123709756727509),(291,631421963849830553444736630808),(292,869295895434543257),(295,9076811516241478590662),(303,30226466282644251840389124),(305,8191322751510859112615),(306,855785096552431766),(307,436884902009708561),(310,8523849822),(311,696375),(312,106115288719400),(314,101717107744808),(315,311994743623349231121865490508),(316,572025875173023752),(317,101717040627753),(318,105565532651561),(320,33539064520726),(321,563000536124137532),(323,138551284441260),(324,609136020865042665324292497545),(325,9408979020803848462524),(326,118211795779737),(338,1085494519158989007),(339,215426957303318770511025160196),(340,67708037221177892474650774),(341,12953575596),(342,26642423814),(343,8523265057949247438998),(346,3468379745206075965444),(347,37782363308648837968609284),(349,103915862138921),(351,55531511914532),(352,43985028784153),(355,69825901371479),(363,72544330867513709645316279),(364,1013430876934627473),(365,77380661308241979623530537),(369,42540468488702562094593440484603199528),(370,77380661164109204261437480),(375,138548666662997),(377,9408879915220948369448),(379,8560320643241886785601),(380,628947897750361596845895303334),(383,77379554359467530467352616),(384,633902378211949169247122006206),(387,1148550411634614491),(391,172884047701651374452229669306112995262508),(395,572025879065714767),(396,13429734148748914237484),(397,12027736550504988786756),(402,302088200883787143912926838834),(403,123314603001751481291939888),(411,10805780496),(412,56630687965263),(413,224306412503116),(415,563012082606661673),(416,1148544363515281623),(420,6241755206),(421,69827377422381),(425,77380144830940816575168676),(426,15052993570293917220868),(427,4611947257445432500249),(428,77380661308244186030014624),(429,68725852823612),(430,53332018831392),(432,117661972824128),(433,117112150016204),(434,69827377717335),(435,8275532637153315603952261388664876),(436,463926289104052231),(437,2535581003922767081488067288399896),(438,572024229395554372),(439,563012082606972993),(441,9445881489759491457177),(442,69826572378191),(444,65289927183388373549121576),(446,77380661434351572800413889),(450,4575224923128834031670),(451,7969952775290217078844),(455,247617327813474943094565208134),(458,508967237811183693),(462,2072663),(463,59926403948552),(465,609133602644441458769033109512),(468,123709689569425),(472,8892375605649576943782),(473,68726255362056),(474,1753173),(475,7584096261),(476,53332421550148),(477,563005485268770881),(480,14351972260597132320786),(484,563003285842657312),(485,224856369700944),(486,9408852906269715611783),(488,1153061709319880919),(489,2292159900424426170606615120723977),(492,139103657705574),(494,9076694405056833142919),(496,1139543211641413805),(497,1139527817807642820),(498,7969952775290217078825),(500,69827377619015),(501,11953940565910712549380),(502,139103322153046),(503,55528491655193),(504,508963389251969103),(506,77077913376038259464462529),(507,1148557009375469783),(508,9408884439714182652111),(509,77078356093391329354506280),(510,77380661330763833635692734),(511,1753212),(513,9076770979996205965462),(514,68727664427053),(520,117657945423957),(521,9445746396066469290144),(526,77077876473539612175163545),(527,1148557009174143191),(528,3800452665383131381785),(529,16980385985),(531,130307094978766),(532,69826572460111),(537,15053106176229332672544),(543,1085497268072390852),(546,2843679882733184175650712554033594240485425192),(549,1148550411634589889),(550,1736856),(551,463909248217456662),(552,1135030266232520901),(553,77077876451016117083668534),(560,1153061708849963198),(563,1153061708447277110),(564,12913288357382778961998),(565,9076811514592278274198),(566,1085494519158644776),(567,8191327264450965594153),(568,8523409190181364228249),(572,76473413590753348012212412),(575,1108005919353659542),(576,1148541614467260563),(577,67707778565886061436469312),(579,9408771827179080302737),(589,9445881510102604374209),(590,224854490292256),(591,4169450601101000327247),(592,347129890012398853897021974535827268886681),(593,68009936535594184767217704),(596,62127776178221),(599,1026939476591665284),(602,213861857525859),(606,37782953708079925550268453),(609,9076843046387410673871),(611,53332153065480),(612,572008834085019680),(613,1148550411634647175),(617,1148548762098712766),(618,9445881510652964077758),(620,62129789829217),(626,56629546852399),(627,77077544414123640489361580),(629,34154552728558429796352004),(630,69822255308792517060386856),(631,8707908163813707718696),(633,563003285440143392),(634,8560329705973257527336),(635,1837521980522930254),(639,132506789404712),(640,132506789388328),(642,68722832547881),(643,131957033582633),(644,131957033566249),(647,5172633488774476053746941877870742),(650,563012081197359145),(651,609138438938087785239549386760),(652,68726255534157),(655,450579),(656,37480722248663321169739820),(658,1315106069726691365),(661,309521886228271399666941878297),(663,9408839394920943370390),(665,9408879932813805543464),(666,72846340790326953545629736),(668,77078319244940828349309135),(672,117661972742198),(676,69827377815599),(677,15053007084392475664460),(680,77077913299455623174258752),(682,563012082607030340),(683,9445881522747994808535),(688,77380661335269082463215769),(689,69825901322327),(690,123153624596567),(691,77078356160951921304854741),(695,1148541613997826141),(696,8389140528),(700,4169450593401734242312),(703,1139543212379906212),(705,631416522429119541329473060934),(706,51133398310982),(708,70126146975193350708174888),(719,4021822604766240997454),(720,1148550411231813822),(721,38387933104204405648506956),(722,77077507516135194125549774),(726,9298185939424281010240),(729,9408924972111030304961),(736,65289853135170859092639781),(743,1148557009375502524),(744,572025878663045185),(747,47284704698392),(749,77379554359468629978980392),(751,563009333827764284),(753,1148538315999994006),(758,26642915334),(759,60480052191239),(760,72846562326921515114274992),(761,77077544427637188149444632),(762,8117535783455444705305),(766,21104030036377521703014940302641840186),(771,9482775003198496850098),(772,1148555359436914863),(773,15436669071),(774,77380661380305078804144288),(776,68727664648261),(778,1153061708313092311),(779,14295203927),(781,1153061708313116862),(790,139102583701558),(792,65289078628657383282491537),(798,213856219611140),(799,9445818456958974992544),(800,216055242866692),(801,218254266122244),(802,38487470710809),(803,213858904293420),(804,222652312633348),(805,3318039),(806,224851335888900),(807,1148536114761842854),(808,122408425141372623522463769),(809,1148541614803255489),(810,3318025),(811,378315564046663684),(812,3252501),(813,3350805),(814,968380035039117478),(815,3320765255823988736044),(816,2875675),(821,10182994588038433275908),(823,3252517),(824,30225359324858747822686214),(825,3350821),(826,292760366809874440),(827,563009333156831302),(828,508960090381574231),(829,9335137974922853679264),(830,69827176570927),(831,213861052039244),(832,216060075294796),(833,217707194990636),(834,222105241501740),(835,224854020571180),(840,167681563672652),(842,67625804152854),(844,563012082338611285),(846,3219781),(847,3252549),(848,3318085),(850,3187015),(852,3318087),(854,563005484933021737),(855,222657145061452),(856,217709342736460),(857,14757823148216879308818),(858,218259904036963),(859,224307217989731),(860,4612140912229073821721),(861,222108194734179),(862,3187055),(864,20937876514619975096159613612529664041),(866,5838921747),(867,3318109),(869,7969952775289411477545),(871,55529901097001),(872,240188780698889944900128882694),(873,140202833862860),(874,16911966269),(875,8560329707622524969126),(876,68725986926624),(883,255036504203215198506912636946),(884,77380144857963515462033613),(886,990910679572848773),(887,68727060570153),(888,9408668240540165390376),(889,1787976885586771972),(890,68723839262756),(892,16948752297899146146178560586592354308),(895,117661972430864),(897,309521886228293913815982637102),(900,131951059804241),(902,609133602644441458769637146649),(904,8523409190731657134287),(914,138552692973661),(926,77380144799408472895103136),(927,59927746158624),(930,30238717452295),(932,56630687481875),(933,2072790),(934,405366852517306374),(935,30225359324858747822743558),(975,1031448024223228109),(981,56631157776466),(982,77380587593332631518183569),(983,56631627382825),(984,1040453574210543748),(987,1031444175261311109),(988,56631157776406),(989,30239925592105),(990,9297717512285738139702),(991,77077544360071099111907368),(992,1071984270166614182),(994,1085494519158907076),(995,999917328870719671),(996,218254735982601),(997,8302034750498168823961),(998,450582),(999,9408924972111030304974),(1000,9408839395470833500310),(1001,140202162692249),(1002,69827377725500),(1003,10268893316),(1004,37782953708079925751595045),(1005,2271877492634384626566694634569744),(1006,463924641380319239),(1007,38387564173826530413649952),(1008,71335183677961893228970025),(1009,9408979020804720935127),(1010,1148557009375387855),(1011,7969952822020266737724),(1012,1148541614803321025),(1013,9445881516150925017260),(1014,1148519072331514006),(1015,116561118691392),(1016,69825498677327),(1017,1148519072331612310),(1018,9408924967162288283820),(1019,833201119059836952),(1020,391848905736118319),(1021,307038449625372706996845379616),(1022,1108009217821393049),(1023,968375087236694163),(1024,8523395679932775022742),(1025,8523849838),(1026,1153061709319864508),(1027,4362444832),(1028,53327991848977),(1029,106115288473640),(1030,101715093749800),(1031,631424986976067844014804402256),(1032,77078245457959033134047404),(1033,9408924972110560370878),(1034,120960776331477),(1035,9408695262688423854230),(1036,4868370109736605151514842136494226),(1037,1148541612990840974),(1039,12214525977),(1040,77380144857964063605923872),(1043,562996687296536635),(1044,140200551833772),(1045,7822144650911939199040),(1046,1153060607592603709),(1047,8523595867),(1048,950360688727212182),(1050,9445881507353825247385),(1051,69826572509278),(1052,981903480318476494),(1053,77078245480472634096861318),(1054,100615582834820),(1055,508942496047505425),(1056,1153061708514386092),(1057,563003285842878544),(1058,60480052191273),(1059,8523595827),(1060,139652339761278),(1061,9445881522749001547998),(1062,8560329705974398378119),(1063,2140029502323630850052),(1064,76171182117838041390874820),(1065,7932969250889076621465),(1066,4026982436),(1067,97927603583770077453484102),(1068,572010484829143110),(1069,450598),(1070,972895729965531289),(1071,55528558764070),(1072,2576175538829464567721237097857100),(1073,572019281391910959),(1074,69827377856604),(1075,968379483134885942),(1076,8855464076159572877366),(1077,62128917282848),(1078,633898146676441616215547707565),(1080,140204578291884),(1081,83015275585544),(1082,123705863905296),(1083,7932924208294592192552),(1084,9298113876332685008950),(1085,38085258954455229361668140),(1086,1026920776303419446),(1087,563003835330027539),(1088,77380661425339424065429681),(1089,1031444175731146949),(1090,131955757547605),(1091,508960088904769561),(1092,53332488495121),(1093,62128917102660),(1095,72846488535441621319852238),(1096,68725651431484),(1097,563000536661000252),(1099,8523364137141049639047),(1100,508960088904769543),(1101,105559626096665),(1102,128108608659496),(1103,117657945415704),(1104,7449534511),(1105,77077581330138584218648710),(1106,8560320698775009009704),(1107,33854018585813373099032620),(1108,1148555359906676919),(1110,1753300),(1111,69825900978223),(1112,55528088977433),(1113,68727664697389),(1114,572024230469304367),(1115,1148553160883421371),(1116,8523260544995784310824),(1118,7932955736791659372584),(1119,38388006967722099855269894),(1120,68723839180832),(1121,563017031214538760),(1122,68727664943149),(1123,1153027620096901265),(1124,13429792697192867651625),(1125,6715263423303387627569),(1126,69827176095791),(1127,118761685950660),(1128,7674732831760427630725),(1129,508950742049349673),(1130,9445818464106941358256),(1131,26391030841369),(1132,3173159765939943784452),(1133,495452589698629654),(1134,77380661164111953577377937),(1135,62127104794641),(1136,9445746396616225054880),(1137,572024230469492830),(1138,563017031214538822),(1139,32989040222253),(1142,1148550409083887656),(1145,68916446482411162749247630),(1146,38388006922703148427984940),(1147,56631157776422),(1148,9408884439714383716527),(1149,67627347927110),(1150,5772058679),(1151,572019281995890735),(1152,53332018831430),(1153,860287595594170409),(1154,563017031214735420),(1155,450567),(1157,4686036006804967260237),(1158,118761551593565),(1159,62126970511368),(1160,68727731879981),(1161,1148541614467588280),(1162,77380144655277889710121120),(1163,56631627538470),(1164,56630687752199),(1165,968391030826533017),(1166,121504558719036),(1168,1040457422299242536),(1169,378332607752110103),(1170,46183179657240),(1171,123155503390753),(1172,56630687973398),(1173,9076843046387410083975),(1174,572025879736934494),(1175,68726255525973),(1176,69823399006939383589814312),(1177,8892371100950437871782),(1178,33853465129440271045009424),(1179,72846303856306410151280680),(1180,69825095983126),(1181,1148524020133732499),(1182,60480052453414),(1183,14647165200672710238212),(1184,14905261975772955222054),(1185,77077913371533559049035784),(1186,1040457421293019176),(1188,609136623815170812868958421032),(1189,1787985682753593353),(1190,9445881522748665946327),(1191,631425591254550755088939335804),(1192,9445746381770670342316),(1194,55529364144169),(1195,139101174472878),(1199,77380661402831873436532908),(1203,563012082606768169),(1204,53330676514841),(1205,508960090381361177),(1206,563009333827960868),(1207,3136320334185749331972),(1208,62128917086216),(1209,31131979875570177766735876),(1212,8523620443),(1221,15089819488502061203481),(1223,3691192339),(1225,1148536114828992690),(1226,572010485097603104),(1227,1148557009375387838),(1228,1153061709319692478),(1232,106115690905654),(1237,140204712845505),(1238,4575211414528975290444),(1242,60480052510807),(1246,105560699969577),(1248,22542136057878),(1249,572019282331623504),(1251,572025879736918076),(1252,53330676416537),(1255,9408965508355497582782),(1256,69827176046639),(1262,33852284393686771224117264),(1267,1153061709319749815),(1269,9408979020803647135934),(1271,56629546901545),(1272,118209782145156),(1274,68725651152941),(1275,68725651284027),(1276,6912663593),(1277,2662705),(1278,56631425687559),(1279,9408974517205159870566),(1280,59380540940324),(1284,1135029716073300092),(1289,8523595835),(1291,1157494381789184064),(1292,454917444944371744),(1296,120960709206212),(1297,43985163067417),(1298,572024229395554336),(1301,247720521641435143),(1304,631425591586592153365460287678),(1309,8523726907),(1310,9408924968811555397777),(1311,141303418986622),(1312,33853944789827131569438764),(1313,1139543209829392537),(1316,1819489987478298665),(1321,38386863166017186210103340),(1323,9408947495606255362220),(1324,9445818439365111021713),(1325,116004651442244),(1329,633902378211985201893505482950),(1330,1148557008704381135),(1331,1824027674583752780),(1332,1783495277937418316),(1333,563012082606932016),(1342,53331616104480),(1345,130307430326404),(1346,463924644199129120),(1347,56628540227631),(1349,2089231806845254059076751080964100),(1352,67103426629303556386209934),(1353,5172623582532897679568312717508646),(1354,68727664902209),(1357,33853944789819433645621292),(1359,53332622385169),(1363,9445872513900143747292),(1364,53331011772433),(1365,9335137974922451017888),(1366,563012082606833729),(1372,62128917299232),(1373,74357424381469331744276614),(1374,972878685320454276),(1378,549707644132965457773498335366),(1381,62128917299292),(1382,1085497268072390820),(1383,9076770979996407218326),(1385,1842020078028251140),(1386,28413077566733106960080900),(1388,7121298999747664085137),(1390,62126970576913),(1393,9224480049372071608498),(1400,9445881521099398504670),(1406,1153061708313141438),(1407,633902376145341804362129260566),(1412,118761551708365),(1413,53330676359185),(1417,69827377766487),(1421,69827377897575),(1427,1153061706366836926),(1432,508967236401635369),(1435,128108541542441),(1438,15435751495),(1439,120960709206169),(1445,7932955736241568268438),(1446,3099323250599027425286),(1447,1148557009375502556),(1454,8389140512),(1455,1144046262788145329),(1456,8523251547150365376678),(1459,9408924972660920205478),(1465,563003285440069692),(1467,119859586490514),(1469,309521885564076002679063724038),(1471,68727664771117),(1472,1148550411634647206),(1473,8302034750497363517593),(1474,37480722248671019093499948),(1475,68725651161133),(1476,131957436235919),(1478,72846562344937562689806512),(1483,1148557009375518910),(1484,9335178463332792803345),(1486,27204004159657838140555282),(1488,631423777755100336306609701014),(1491,38085295888482371839295534),(1500,436884902009765913),(1503,1148555360443572417),(1504,139103322169557),(1505,30225543837338779726790662),(1506,463893304023654407),(1507,9408979023553500029150),(1508,77380587593332631719485585),(1510,1148557008100139191),(1513,60480052543575),(1514,60480052568151),(1515,139103723847767),(1518,139103322218702),(1522,9408965508355497320620),(1523,4649011904371877331020),(1528,10805780576),(1530,1153027620096893081),(1535,53332421533776),(1536,62127776063527),(1537,67103352950426848959185046),(1538,307043285955912527111399260236),(1539,8191327264454791602311),(1540,1040455223477985427),(1542,38386900045993434027507756),(1544,55529364185129),(1546,29319956398883712532529156),(1548,30829305680793252013326340),(1549,427889798121185330),(1551,56631425835015),(1552,71939646596753318401589398),(1554,1134986279256858705),(1555,12953329760),(1556,62129789739056),(1558,999917878961954963),(1559,1153060608667254963),(1560,1736729),(1561,7933050317332106633369),(1562,3542193746401240399948),(1564,572024230469533775),(1569,1783478785128718412),(1572,3320796782121629925382),(1574,5838921753),(1577,117661570228361),(1578,9445881521098123124919),(1579,55528558764040),(1584,1148519072331514009),(1593,968378385838825638),(1594,224854490456110),(1595,3800258986957171122180),(1597,56631627522089),(1602,26391030824985),(1603,1085491219885859022),(1605,9445746381770670342309),(1608,563012082741321769),(1609,69827377856572),(1610,4169428084752600719385),(1611,4685981954812271927321),(1612,572019281593335895),(1614,123709488038041),(1615,118761550749765),(1617,563003286044237904),(1619,8389091364),(1620,572024229798355023),(1621,30226244885681618611650564),(1624,53331481591816),(1625,43985028849689),(1626,62126769537065),(1627,68726725271643),(1629,8389492795),(1632,62129789599789),(1633,68725986828313),(1635,30829748429675369062522886),(1638,279805279438555332391464910852),(1640,35738154770449),(1644,67627347927078),(1645,4575080794195117850668),(1648,1368119),(1653,123616465476733266517180420),(1658,1148550411634614455),(1659,56631157776435),(1661,68725584339004),(1666,68726725025851),(1667,123616428434603792144596998),(1668,3691372585),(1670,906210194089666827543739220009),(1671,4575080794195117875246),(1675,1245269),(1677,9445881505702410117273),(1678,9408708772937214402710),(1680,74356059173768746019004566),(1681,3221561349),(1685,62129655373895),(1689,572019281996062807),(1690,1837538473264382023),(1695,69827377356839),(1696,69826572435503),(1697,1013428675763691673),(1701,10805051408),(1706,243207575561093124),(1709,9445881516150320717996),(1711,222105711386670),(1714,43985162936343),(1716,68725651243044),(1717,68726725247041),(1719,631424986754742959874925396121),(1722,131951596798037),(1726,1040432131183337622),(1730,495452589698260999),(1731,53330877685777),(1734,508960088904769553),(1737,8818399452329718177942),(1738,9408979020804653899959),(1742,8560329707621518287023),(1754,1044962114592628775),(1755,1044962120431427623),(1758,2398351474449486757892),(1765,222108932644896),(1767,26391030841351),(1771,1130507972356915350),(1772,508967235126427693),(1781,1022421581367271574),(1782,8560329672983143260247),(1789,139103053717710),(1791,1819489987679625257),(1797,62127776047141),(1798,120960776315059),(1801,9445872501254350430382),(1802,4169256912227531800580),(1804,69825297309718),(1809,8855450585157538005196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2503408 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91e1da80a7048d 0x13f62f187b709a1 0x13f2298c6230aad 0x10340638151019a) (w 0x5464838670818f 0x91c23980c70e1d 0xa425b889d07f2 0x1ccc1b78738818f)) (q (w 0x224a2abc53109fb 0x1bd414c85df0fb2 0x90429882f10f4a 0x31c2ab875d0f32) (w 0x1cac05382470052 0x37404140c7915a 0xa405385f28aaf 0x14c407e45df818e))) (q (q (w 0x13f207ec2590e1e 0x300a07ec0fd0bba 0x13f620680d304ea 0x11cc27e80fd0e41) (w 0xa42ef80a702f2 0x3f63958247018e 0x10c4a482750821 0x227436b88a31256)) (q (w 0xa40bc85b5096e 0xdbc1ff424780ea 0xd843c382470f06 0x31e03a80c701fa) (w 0x1cc2023c047169d 0x11c27f873905ee 0x21da07ec029018e 0xf42123c1790f82)))) (q (q (q (w 0xa42a987390c42 0x21f443c889286df 0x1c3a1e8c5dd0eae 0xa642eb83d1048e) (w 0x13fc2a980fd06de 0x3f61f38029018e 0x18846ca81e71009 0x193a0f3c5530b6a)) (q (w 0x3f2123c1790f82 0x216c45c40fd814e 0xa40638b8102b2 0x1dbc50b894c86df) (w 0x24bc208c56b0bf6 0x3f43b3836f0ed2 0x6207ec029018e 0x161c1d284271c26))) (q (q (w 0x42c38082350b1a 0x11543c182f10336 0x18845cb884b008e 0x16d403a87390f02) (w 0x6601484ff0aa6 0x24da0cdc4ff05ed 0x31415e80670302 0x1f0413a8c2116c2)) (q (w 0xaf62a984ff02f2 0x29c0cd83d1113e 0x6600c82990052 0x29c00c80750bad) (w 0xd8407e80c70e62 0xfe4643401981fa 0x11cc57885a703ca 0xed407ec3070c4e))))) (q (q (q (q (w 0xa406384ff0032 0x9c40bc8c728033 0x6401487290566 0xedc1cb8ccc8033) (w 0x22b40e880188053 0x18541fa83428033 0x1582063c5530c52 0x16d4531419b8c56)) (q (w 0x13fc46a80c685ef 0x31e11986290aa6 0xd2450c853b02a9 0x643964155872a) (w 0x329c28685248033 0x80433986871a0a 0x46c5dc84331182 0x214c3df436f8532))) (q (q (w 0x1321d2c2b302f2 0x310c55c404d8626 0x196433543d18db2 0x13fc2a9824687eb) (w 0xec0218948848f 0x12dc44e86d71146 0xb8a01dc1790b6a 0xae45df83731102)) (q (w 0x202c31585b508f6 0xbdc0c0886c8087 0x16d423d88b70fd6 0x189c18384ff0aa6) (w 0xb0c6c98be48303 0x37fc16742c38362 0x5bc13142e385a2 0x5be1328817139e)))) (q (q (q (w 0x5a2131c1651b9d 0x83c1cb82630242 0x22a43ad41698522 0x174c65a820b02d2) (w 0x12141078c290a76 0x5a600c87310e6e 0x1cba0b7c2c302dd 0x119a0b4c07502d2)) (q (w 0x2212105c2c90c76 0x6410587390dde 0x27e439a416982d2 0x5a600c81690417) (w 0x1caa17bc3151131 0x1daa1b9c1691356 0xdcc39743f99356 0x73c3a8437380ea))) (q (q (w 0x1d41b981690eca 0x115434c8a0882d3 0x5be2d5816e884f 0x1ca406982731a3a) (w 0x1f42219c5fb1342 0x105c06e81cb0b52 0x17ec21384330e52 0x1d4397816906e6)) (q (w 0x5a44fc801882d3 0x5a639887370e6a 0x1f2c06985a90391 0x11cc2448bf10e52) (w 0x644fc8d1702d2 0x7b40c141698e6a 0x5a60b488ac8393 0x83c2e981fd1851)))))) (q (q (q (q (q (w 0x1cac39487310032 0x72e2428729179a 0x242041c2c90105 0x20c3b780918566) (w 0x17ec0e58a0901a6 0x242041c72902d2 0x12142ee81cf01a6 0x7440b487290106)) (q (w 0xa542e482228107 0x2440b0885a8123 0x16c428741618142 0x20c68b41cb8fda) (w 0x128411e40838e6e 0x7f60c28c9c83db 0x16a42d882c503d9 0x66c0fe84730f96))) (q (q (w 0x6404181690a62 0x32d441685768337 0x108c3f741ed841e 0x107c5ee853b03da) (w 0x20c0b4862314ca 0x155a0f6c19b0032 0x5a40f6875f08a6 0x72a0b4c08308e6)) (q (w 0x72e4c980dd0b56 0x1d42111c6ef0031 0x1caa11ec27b1226 0x5a4111823d045e) (w 0x5a60cd80190106 0x1bbc0cd81ed05dd 0x244c39541ed8032 0x5a412c827b03da)))) (q (q (q (w 0x1cdc04180190336 0xd0a041c0750e5e 0x14246da41698e22 0x74c46b8a230af6) (w 0x27a0cdc2110736 0x38c130409f9456 0x58c46b8941013e 0x20e041872c813f)) (q (w 0x1c0a0f6c5dd039d 0x88e19f850d1a56 0xe5c600884302e1 0x12d443f863c82e3) (w 0x4fc17d869b0c8e 0x22c446b819103fe 0xe5c28a806102e2 0x1b020b8c3130622))) (q (q (w 0x144c65d822f8af2 0x32cc263831102e2 0x5c61cb8061110e 0x66612081990cad) (w 0x375c01ec03d0391 0x72606581111ade 0x1ce20ecc2b303b1 0x8f6041872f132e)) (q (w 0x1d439785510ea1 0x2dcc18c85ea85df 0xd9c24c4319886e 0x2a6a1b3c4f3092a) (w 0xdce2f485e70876 0x2cdc2c7822d0e55 0xe6e25c852d074e 0x103408a898b0e1d))))) (q (q (q (q (w 0x147425284ab0dc2 0x15ac2f485e7085a 0xff220fc3a7068a 0x11cc30d8553081a) (w 0x27e43b544278c4e 0x8b413d82de8867 0x107c14784270866 0x154c2e1801904b2)) (q (w 0x18642ec83430c36 0x11cc2db895f0b42 0x20c31380750e5e 0x257c1cd8018883f) (w 0x17641a1861b0aa6 0x1cbc23985b70c32 0x20c2d0862700ea 0x11cc4af439b883e))) (q (q (w 0x8f220fc6270b6e 0x109e03a82cd0532 0x17ec50b89990e71 0x2a4a219c0830ad6) (w 0x2444b9818f04aa 0x63e21b80a10152 0x1f8221dc5b70032 0x179427d8b810a16)) (q (w 0x177404180190b5a 0x28c426985c3086e 0x1d9c21d876b0aa6 0x109c21985dd0106) (w 0x640c787348877 0x10ec39880831026 0x121421384330b6e 0xc240568ba0831f)))) (q (q (q (w 0x21144f782610a76 0x186a0b1c5b702c6 0x58e4f5816313fe 0x2a44fc81610905) (w 0x109e4f3875884c3 0x217c39a80a912e5 0x173c57880a1084e 0xa3c04185d30c42)) (q (w 0x109e00c82cd0522 0x109c21dc2c50ebd 0x20a213c18f090a 0xbbe2fd89a105de) (w 0x1d42213c18f084e 0x14c6244453858a 0x17ec4d0845288cf 0x63c213857108f7))) (q (q (w 0x14ec4228734831f 0x174c00c87e315e2 0x109e24280830c42 0x12865c084cb1205) (w 0x63c16684270da9 0x27e41fc87a0884f 0x253c20843f98032 0x16dc1fc85531096)) (q (w 0x20c2b585fb142e 0xae43b543f9890a 0x17ec13083f88823 0x63c00c80830ad6) (w 0x63e03a872f084e 0x1cbc04186211081 0x1d4166829b0e72 0x10ca130c18f0372))))))) (q (q (q (q (q (q (w 0x1d4397829b85de 0x10dc14e8d6885df 0x1cc400c813b05de 0x1cba213c18f04c2) (w 0x14121fcc07507f2 0x63c1fc84338482 0x63e213801904c2 0xb34147828b0e71)) (q (w 0xed42b8818f0106 0x8b406f872884c3 0x154c20f80190e56 0x20c23986270c36) (w 0x8b6130872a81bf 0x1d413080df0e5d 0x984229828b831e 0xa2e14585fb1342))) (q (q (w 0x107c0b181b90735 0x6403a872f08e6 0x8b20b1c0830c4e 0x98414581630572) (w 0x12843ac4163831e 0x8b603a823c831f 0x29040c6830d065d 0x27dc4138ca706a2)) (q (w 0xa6467d82051a0a 0x17b42c88c1e831b 0x7ec0c6868306e6 0xd9a0c6c299040a) (w 0x1a1c36d83190596 0x8f621b89f70c8e 0x1cd44b9804b0321 0xc6405482550bda)))) (q (q (q (w 0x1a0c32389dd0db6 0x27d405080830ad6 0x10dc00c81e302c6 0x17a466c87348097) (w 0xca40c84261886e 0x13942cb83d704aa 0x7740ed843709c2 0x76c0ee82610e6a)) (q (w 0x12e00c81630096 0x76e39482c50459 0x8140fd83bb0479 0x15ac00c81db0e62) (w 0x16720edc1630106 0x94439a84b302f6 0x5044b68d690bc2 0x1cc421b80190096))) (q (q (w 0x1d439781db0536 0x2a40b0404b84de 0x8b2054c43713ea 0x20c02381618876) (w 0x71438240478096 0xd0c294858b0756 0x6431087e50c2a 0x20c2a9816303f2)) (q (w 0x58c106804b02c2 0xbbc45680470032 0x1f141a1404784de 0xe242f841618bb2) (w 0x115423e84930686 0xd0c2938b8c82f7 0x28c42ec887102c2 0x177439481ef11f2))))) (q (q (q (q (w 0x10dc27d82a502f6 0x58c0fc804b0aa6 0xb1425041618106 0x64023872f02c2) (w 0x12e041804b00ea 0x12c023892f0e65 0x11c0b180190152 0x1ab41ea86ce808f)) (q (w 0x11c398404b8532 0x11c1fb8082808f 0x102054c3ff0e72 0x6c43138553060e) (w 0x15ac0c687348083 0x2a400c81630106 0x6402580a882c3 0x33d4394404b82c2))) (q (q (w 0x12e0258083008e 0x28f4206846f0e0d 0x58623980190106 0x1cd20bdc2db0e3d) (w 0x20c313817b013e 0x64106804b02c2 0x2a5204fc04702c6 0xd0c1d3858b0a16)) (q (w 0x21c40f584f9063a 0x10430d85a70b86 0x27c2a9830715e2 0x2a4041862703f2) (w 0x11c23985b702c6 0x12e1da804b04b2 0x1d4397847b01bd 0xb6a04fc0470096)))) (q (q (q (w 0x1d4041872f0c4e 0xe6a00cc019008e 0x1dac3fa81b90822 0x1cbc23980a90032) (w 0x11c03a80830096 0x1043fa4019813e 0x11cc2a9861b0566 0x58c0fc872b0c4e)) (q (w 0x1d4041804b0e5e 0x663968019008e 0xd0a020c299030d 0x154c31383070dd2) (w 0x12e15c8afc808f 0x100404fc0ad0f99 0x2a600c83c30b6e 0x6206fc9250de9))) (q (q (w 0x27470a41618fa6 0xf0c1d1805900a2 0x2ae422a85b70032 0x1d4438983970236) (w 0x110202cc75d0eae 0x195436380631962 0x17741e789071b96 0x642e98b99076e)) (q (w 0xe5c24c8ab90836 0x18c3a284ea80c7 0x1cc439b8927076e 0xc241a4844080c7) (w 0x2b411584070d86 0x21c435841b0f9a 0x177400c83c3079e 0x16dc3b68767076e)))))) (q (q (q (q (q (w 0x18c3b387151136 0x14ba02cc16100b2 0x18e184832b10e6 0x1102043c1610e1d) (w 0x1a0c2348293066a 0x1f2410086c30d9a 0x263c4b489c9100e 0x106c00c83cf0bf6)) (q (w 0x40a0b1c11b1572 0x58c394417b8d42 0xe5c55c84550746 0xf0c2db83e712d6) (w 0x1cdc043811b0032 0x81a0b1c72b0e62 0x222a0c3c40b04ea 0xdfc6fd8a2105d2))) (q (q (w 0xf0c3e388a90612 0x58c39b80190ba6 0x1cc42428163039e 0x6362db856682c7) (w 0xa3459f834108a1 0x58c0c6870f0816 0x357c4b441b18032 0x2a1c04e81db8c92)) (q (w 0x1d7c3a282410146 0x1cc4661811b0f42 0x6c40b18019031a 0x1ce40c680188363) (w 0x7ae040870e83bb 0xc0c382812d11e5 0x1ce42aa80d5001a 0x10b446782e915ba)))) (q (q (q (w 0x1cdc1e1840907be 0x182c1bb837f178e 0x16941e6824f067a 0x16dc0b1810f0812) (w 0x4b604380190786 0x58e05687cd0e51 0x2b420383091ac9 0xe5c00c83c30b6e)) (q (w 0x1ca439880870f9a 0x2a44d041f98e6e 0x7e4204862b07fa 0x2a609680190bf6) (w 0x3742db816f04d1 0x2a409682b304e2 0x4b606f87148153 0x641e787230e26))) (q (q (w 0x1d7c661875082df 0x80602c816102de 0x263c42d89070051 0x1e92103c4d70053) (w 0x2a4103876d1986 0x1640b0816f0402 0x83607187cc8403 0x1d5c3c9822d96ba)) (q (w 0x5840b782010ece 0x18941be405980b2 0xf0c0b1840082c3 0x5be00c840b0b6e) (w 0x2b8c010809b0855 0x143438e889d096e 0xf6c3d8409b8a16 0x227449084b7099a))))) (q (q (q (q (w 0x142c286809b0e3a 0xe5c1e185b7101e 0x220c510409b8032 0x2ae404283308403) (w 0x6bc1b88d2b0d16 0x32ec2ba88a110f6 0x2161cb850d14d6 0x2274010835f0401)) (q (w 0x23141a180850e3a 0x26c2d385c30bb2 0x1c8c16484d70bf6 0x1c8400c80a902c2) (w 0xc7404f8406810b 0x26e00c83c30b6e 0x21439b82070151 0x2a402c87290136))) (q (q (w 0x43a02cc73102de 0x16600c805902c6 0x2882042c01903d6 0x25a414784791506) (w 0x646fd80a907f6 0x1afc04e863c8137 0x55420d80510882 0xe5c4b58ab90746)) (q (w 0x46c04d800f0e66 0x5e41e183cf0b6e 0x2a402c83fb010a 0xcba007c72b0032) (w 0x3c39840858f92 0x3e39b8059039e 0x126204dc1ed00b1 0xc743e341558ff6)))) (q (q (q (w 0x2a41e1809b001e 0x72a007c0590032 0x2a400782b304e2 0x6402c81f500b2) (w 0x1660d8872a801f 0xc8c089800b0209 0x1aa04dc60b039a 0x3437b8d4b0756)) (q (w 0x2b406d80d51012 0xd0c387809b080e 0xae40e3849b08c2 0xb2400c83c30fa6) (w 0x16dc52b81b30c52 0x16602c8731001e 0x1c4a054c18d0e71 0x1caa06ac7511986))) (q (q (w 0x77406a812d1986 0x643e980c7079e 0x1c6a063c059001e 0x1d5c3c98483045a) (w 0x16426b87d3018e 0x3c0c6856b0bf6 0x22944f840598032 0x5cc40884d31bae)) (q (w 0x31e28081b50ab6 0x14ec30384b109bd 0x21c40db861f0496 0x16dc4148d5b018e) (w 0x31e00c800f0786 0x3560d58a411975 0x1404063852709dd 0x160c25884b30f36)))))))) (q (q (q (q (q (q (q (w 0xb14007818d0f42 0xf0c06e87c70612 0x4545ae40c78032 0x1c3c5548d4a81b7) (w 0x444184808101b6 0x641e187c70c16 0x1cc406380dd058a 0x164007824700b2)) (q (w 0x31e083830080b3 0x18fc06384ff01f9 0x3c02c8627021e 0x1f1a007c0190b6e) (w 0x19d202cc8870612 0x7ac00c40c780c2 0x36c1e1805881b7 0x1cdc007801903f2))) (q (q (w 0x192417140598e62 0x46c4e08a2b015e 0x2a402c40af8146 0xc449f40a98032) (w 0x2741c586450d62 0x1c3403186d90792 0xa6408d89c10146 0x641e183cf0b6e)) (q (w 0x36e3958063801e 0x3c07ec20b0e51 0x2a404380db0896 0xb0c0c1408780b2) (w 0x264c3f685ab008a 0x1c3c03188670f8e 0x9f405482590786 0x640438081001e)))) (q (q (q (w 0x11416281ca808b 0x64043808104fa 0x26c3e34045801e 0x17642db8a570366) (w 0x156440983fd18aa 0x11431482b30c36 0x21c00c80590786 0x196c35140458e62)) (q (w 0x4cc468800c80b3 0x113c38f87070902 0x2b4197805f0e52 0x19141bb8381021e) (w 0x1c4418488cf05d2 0xf7c2218b090686 0x10242db824f079a 0x3c02280190786))) (q (q (w 0x1214022801903ea 0x11614c872a801f 0xe5c031c3cb09ed 0x126439d845f0e5a) (w 0x3c39b83971572 0x26e007873a810f 0x2a60bc82b110a5 0x19c198830901ad)) (q (w 0xe0c27c40d78092 0x21dc41885af080e 0x16ec13a80d302f2 0xf2c24c40db863a) (w 0x41e15888bc820b 0x43e13a80d301e9 0xcba089c4c914a5 0x211c12b402d805a))))) (q (q (q (q (w 0x44c14b82d30376 0xd744ca84970716 0x4b604a86428227 0x116422f81050675) (w 0x1bc087410586ba 0x1c3c37b833702c3 0xe641f385d70e52 0xb9a082c09b020a)) (q (w 0x18bc047867b03e2 0x1ce403782350262 0x1c3c37b872b101a 0xe241cc838b0166) (w 0x41424b84950226 0x30c4043856b0136 0x35c08740878e5a 0x28ec29e8028811f))) (q (q (w 0x35e0b989568167 0x249c0d481610e51 0x345a082c1150912 0x1ca422a8115011e) (w 0x1cd2047c087091e 0x2aac39b88370152 0x2a6392870f0e56 0x3092087c1610df9)) (q (w 0x1ac13682dd12ae 0x5cc00681b7044a 0x41c429824d0496 0xe2408782b10476) (w 0x45405484930732 0x4143fb808f0e52 0x1ae38780870136 0x9942d881791575)))) (q (q (q (w 0x8ec08385bf01ba 0x105c39482710562 0x122403580e11136 0x1cb41f388fd010e) (w 0xcec1e583d680d7 0xd14186805b12de 0xc141dc832d0666 0x133c266802505d2)) (q (w 0xbac51d852080b7 0x12c4270818b0666 0x1364660850b00b6 0xbdc29e81211852) (w 0x1a6202dc3970972 0x21e2e283970bfa 0x1db43ae8bf51ae9 0x21942e887f1010e))) (q (q (w 0x10dc3ea828f0122 0x16e2ee805a810f 0x16c31a80870e71 0x1cec28387350912) (w 0x16e007806b0e6e 0x16c39a8c7b0e65 0x83c28b405b80d6 0x14ec3328053023e)) (q (w 0x29a4602867f0bda 0x1264249802f08b2 0x12dc25c84d70fe2 0xbe2a18063072e) (w 0x30a41848db70325 0x23e1088d8d00be 0x74c1cb802f1661 0xbc44d80c6805f)))))) (q (q (q (q (q (w 0x18e43958087041e 0xf9c2dd8489001e 0x1ce41518142805f 0x177431a80868153) (w 0x2a415740878912 0x345c054c0d304e6 0x1ca40e986f7005e 0x1ac02d873b010e)) (q (w 0x2a431c402f801e 0x23c38781c50dee 0xbc28480a70e66 0x1cec39480870e72) (w 0x16c0358489001e 0x127427b402f8e6e 0x18a02dc45f091a 0x44c24886050a8e))) (q (q (w 0xc54624406380b6 0x3d402483330662 0x127419d408f8142 0x2a622c8391091e) (w 0x31e19684670661 0x3b4082cc4914b5 0x23c0638309062a 0x28422a84590152)) (q (w 0x98c2f6408f8fe2 0x25e435786b11492 0x23c50984930722 0x2c2c19b80630fe2) (w 0x23e0a082be80c7 0xf541e58d350659 0x10d402d81130922 0x151c18688fa80b7)))) (q (q (q (w 0x5940c840ed9952 0x414203405380a6 0x85a082c309062a 0x98c02981bb115e) (w 0x29a41cc868f0bda 0x41448080c714ce 0x284076845508b2 0xc3c0e086ce80a7)) (q (w 0x31e217843705e2 0x345c2df80d31a41 0x1cac31783e1185e 0x31c399852300b6) (w 0x10b439d87250e52 0x15ac1f3806b001e 0x2a4008405b805e 0x164c1a286030676))) (q (q (w 0x941dc83d7060a 0x1cd421f857f05d2 0x148c2df80dd00c6 0x1ce439487330e1e) (w 0x23c05085d1014e 0x3c017873b0fe2 0x1caa012c06b00b6 0x75439a40639486)) (q (w 0x9b4395828f00a6 0x34c03187390faa 0x345c39485bf0ad6 0xbc39d805b004a) (w 0x960e8800f00d6 0xbe2a281ff1851 0x290435082fb06d9 0x329c4aa86df027e))))) (q (q (q (q (w 0x90c65d82951192 0x10c421c85c50356 0x16e0bc87ec80a7 0x169c2ae80570685) (w 0x133a02bc58f0b0e 0x148c02b4063913a 0xc543a64057954e 0x175402b408f861a)) (q (w 0x28605182fa80af 0xc740068b5f0b11 0x13d442687ff09e2 0x22742df84b702f2) (w 0x99406b82de8153 0x31e13880dd0562 0x35e14a829d0d05 0x231c52c82b104f5))) (q (q (w 0x41e4ee8192820b 0x1f1c2d8803d1695 0x4a454881110c16 0x30b42df80d308d6) (w 0xf65c1860b081a 0x43e0af88af0325 0x18a088c2710075 0x44e2858063896e)) (q (w 0x12dc0bc889d09e1 0xf742d3883a8263 0xb145b384f10f82 0x167c2f3414382f2) (w 0x336a0afc5c50faa 0x9d427641618952 0x9ac077894882c7 0x9d42de84ff02f2)))) (q (q (q (w 0x8a42c081a681df 0x1bc468d88a91032 0x9a4126824b0b56 0x5cc0bc85b9058a) (w 0x59606582750fda 0x5be20782751a85 0x1072062c0c500cd 0x16e13a80cb00b6)) (q (w 0xf7a0b9c35303ed 0x1a7c42b418386c6 0x1164534808f1386 0x62e49683971216) (w 0x2bf20c6c459011d 0x1d844d0881b1712 0x15e02b8aa68353 0xe3a0d7c1e109c5))) (q (q (w 0x116c13b41b18916 0x44c64941b388ae 0x1cc401487368227 0xd41f541b58e1e) (w 0x10c461c86ae8383 0x29428686850872 0x331a052c5c5052a 0x330454541c5920e)) (q (w 0x59c1cb80b30a7a 0x90404e8855002a 0x4041158662838f 0x284c14284590f9a) (w 0x27442a80150b9a 0x71c39b41cb8482 0xe5c0598160838f 0x2ce12081670316))))))) (q (q (q (q (q (q (w 0x29a20b0c17f14cd 0x1cda0c5c22b1962 0x2ce0e383cf0166 0x2cc03583b50ee5) (w 0x76a03cc73b00f2 0x46c051809d0e8a 0x1e61208079150e 0x27454581c30359)) (q (w 0x2ce1208855002a 0x9040b382ad0d05 0x6b629e8a3b0bde 0x1cc20e1c1bd1bb1) (w 0x1e638781b500f2 0x25c408c8215064d 0x1abc04e87c91962 0x191c34489790852))) (q (q (w 0x6d634186850d0e 0x130440482150af9 0x1a2c1cb831b0182 0x13b20e3c6410d4e) (w 0x1d7c3b787a104e2 0x1d3a0e6c07d08ba 0x27412b8015038e 0x16745ff83c0838f)) (q (w 0x52e0a5866d096a 0x167410a8bff0d21 0xbb426084bf0afa 0x25c419880331012) (w 0x2740a581c700a2 0x90c0538257002a 0xce1cb81b50b9a 0x52e2a1845f0bfd)))) (q (q (q (w 0x734651843902a5 0x52c019845d1932 0xce1cb81b50b9a 0x19343a783950675) (w 0x52e04e8257002a 0x1444b884c11709 0x16542e282570296 0x22d426c845908be)) (q (w 0xe5c019854510c6 0x54e2de81308067 0x71e39a87330e52 0x16640e385110989) (w 0x330429d8e0b04ae 0x852019c3970066 0x1743e4857d0d1a 0x21ac0aa8cb106a2))) (q (q (w 0x12ec2be41cf872e 0x264347859d042a 0x71c4b882ed0d5e 0x25e40e780e90232) (w 0x73466d85cd1426 0x27405383970952 0x151429d803304a2 0x230c32f40998a86)) (q (w 0xa5406b87c912f2 0x15142a180990b8a 0x2741cb80330952 0x1a941a7831a8133) (w 0x1a4c34b845f14ce 0x73466d829f10c6 0x28ec40183970952 0x1cdc019809909b2))))) (q (q (q (q (w 0xd3418d403380f2 0x372c3ef845f0d52 0xe5c4b58c971572 0x11541d140798236) (w 0x1e439b4099953e 0xcc2019c73b0066 0x52a03cc31500a2 0x90c4718ca908b2)) (q (w 0x330447f81b50b9a 0x1e61cb80790a7a 0x1e451d8b1b19b5 0xe5c29e88ff1982) (w 0xd443ef40798e6e 0x14f44b58ab909b2 0x1cec03c87370236 0xce38787310066))) (q (q (w 0x1844e0818b1571 0xa8c155821e80f3 0x9720a5c8c70542 0x1cb41e18407015a) (w 0x221c184845511fa 0x2884618418b8482 0x16ec0c58acb085a 0x1844b882e90e6a)) (q (w 0x1ce41ce872f073a 0x72c1ab418b8066 0x35c053893e836b 0x171446186b9036a) (w 0x25c41db80790316 0x1ca4019802f00c2 0x116422f89ac805f 0x2ae44358cb1014e)))) (q (q (q (w 0xaa43e3407980c2 0xe5c2fa40dd81ba 0x1e6565842d00f2 0x1e4012c0250e59) (w 0x221c18480dd08aa 0xcc39c807d0e5e 0x28c12f4079805e 0x2b2c21880dd8446)) (q (w 0x171403088c312e2 0x3720c5c88707d2 0x230c1f4818b08b2 0x96403c85c5010e) (w 0x1844b88887005e 0x1102017c73b0066 0x1b245348495105e 0x32c405380ff0456))) (q (q (w 0x28c03089c10e8a 0xbe017873680f3 0x2b2c05385cb1359 0xd3c443830d11c6) (w 0x1844b8853d09b2 0x116451d865e810f 0x1364660834f010e 0xe5c09089710a7a)) (q (w 0x1cec443830d00c2 0x24b4485818c810f 0x21c39d8397110e 0x1cc439b8033005e) (w 0x19240e08190805f 0x17a434282550d42 0xbc387403383c6 0x21e00781d6805f)))))) (q (q (q (q (q (w 0x4618d80110d55 0xbc39c80870105 0x376007872e810f 0xbca014c0290e51) (w 0x1cd4090c72b1c1a 0x105404180dd06de 0x10b4014802f001e 0x1cca0c5c08710d6)) (q (w 0x111414785eb0a1a 0xb142dc811104e2 0x454007848d1136 0x2b2c21681208223) (w 0x105404187350222 0x21c1cb802f001e 0x1cdc0c5811b0052 0x4461ec87a08053))) (q (q (w 0x78a090c1d70e71 0x234c1ab418b921a 0x5c43aa418d872e 0x5c4397418d831a) (w 0x21c0c5818d04b2 0xf3c2fd897105d2 0xbc00784150106 0x3052014c02900c2)) (q (w 0x1b640278157013a 0x4fc683404f8146 0xcc456a833b0626 0x123424884390862) (w 0x55e0278061098e 0x1a52014c0290e6d 0x252c29583d101ce 0xe5c64a833108ae)))) (q (q (q (w 0x21c39787370622 0x1cc4014802f001e 0xc2c1c68a228053 0xc4457f87b8805f) (w 0xa6014870e810f 0x2e1c28982030af9 0xad42468c4303c6 0xfd4334811f009a)) (q (w 0x39e1cb8241076e 0xedc0cc80b904b9 0x10c433c41718482 0x34342898680831b) (w 0x66633286bd0cce 0x66419a830b0205 0x1ce20ccc6670d3a 0x2f043de41b59782))) (q (q (w 0x71e053877c8383 0x1ca20e5c3ed1861 0x5a439a41cd83ea 0xf0c11f88150892) (w 0x5a60148c310812 0x10f40c882530239 0x190c36383eb006a 0x1a0c342869f0d6a)) (q (w 0x2314019809d00c2 0xd604e80611186 0x1ef20b4c1690e5d 0xf3c2448bc1035a) (w 0x70c05981c0835b 0x14f424481ad0356 0x168c41b40b3879e 0x23fc33e838d0726))))) (q (q (q (q (w 0x6ac0598c308357 0x5a4014872f0912 0x6ae10e877c8167 0x1cea059c0b30e75) (w 0x3740b480b31636 0x1f603e87388167 0x243d440dd8166 0xd520b4c3e71092)) (q (w 0x236c07f81ad81ca 0xc4429e8d331b0a 0x2cc03a816901ba 0x1bcc19740dd8146) (w 0x230c0e0c25f0d62 0x144c0cb41c380ea 0x1f2445f86b10d06 0x1462e288c500a2))) (q (q (w 0x14446188610385 0xdd42e2807506ca 0x90c35d811c80a3 0xcc0e180350ca2) (w 0xdd404e80a300ea 0x184461867d118a 0x32dc38140358b8a 0xd428680310192)) (q (w 0x144030867d1186 0xdd42e2809d0146 0xc2c1c68330806b 0x14603a83b3186a) (w 0x17241c98513045d 0x18403a81c30382 0x1f2436140c9805e 0x35ac2e3843d00a2)))) (q (q (q (w 0x2ab4286890505da 0x1cea028c29900ea 0x3740148489006a 0xf4c0e140358166) (w 0xdd4699856302fe 0x65e18880750b8a 0x1cea03dc07b07d5 0x27406e8035032e)) (q (w 0x20a01ac0b30146 0x37605980350c2e 0x1cd2025c62b0095 0x6820cbc7290a66) (w 0x6c1e284e7044e 0x23e42af8c530016 0x227409889451146 0x5e42da84b71242))) (q (q (w 0x6e62681968017 0x11437b883f0e55 0x14439941318036 0xf9c39a872b0016) (w 0x6c098881f0106 0xd40148489013a 0x1bda005c0dd0166 0x6e00587350336)) (q (w 0x171c1d4856f0bd1 0xa3c4b380c90832 0x28c2fd827b11ba 0x4c609b862b013a) (w 0xea426a84490ca5 0x1cd409882390566 0x374005862b0036 0xa405980350106))))))))) (q (q (q (q (q (q (q (q (w 0x167456986b68037 0x171c1de835b07e6 0x315c12a82530192 0x2740518061190a) (w 0x17ec005801b137a 0x2e06e80b3006a 0xae40d480ad010d 0x2c62684d70bf6)) (q (w 0xa401a862b0166 0x1bdc09b823105ca 0x237c01480350c56 0x6e059800b0622) (w 0x224429f88e51869 0x24a446d869506b6 0x20e18880750f72 0x6b203dc0e500f5))) (q (q (w 0x2d402880ff0146 0x1d402280830e56 0x122400d83110162 0x2c06e80b30052) (w 0x78c373893c8037 0x1614462856d0ae6 0x10845f385c70cee 0x86c0178a230726)) (q (w 0x2c18880b10036 0x2cc01a85fb01ba 0x2e39b80290912 0x6e13688a71005) (w 0x3fc0f186e11191 0x2dea014c08b02b6 0x64c12a825302ba 0x9b44e88463190a)))) (q (q (q (w 0xbe2e2809d00c2 0x23241a886510dbd 0x184019801b1976 0xbc2e2809d0146) (w 0x329c6068e188067 0xcc0a080310766 0x28c030802f04f2 0x2e1c47a402f813a)) (q (w 0x33ac61a859b03c6 0x158c0bf833b0146 0xc60588311062e 0xc92005c00b0e1d) (w 0x6241df80b91272 0x324c42a8513027e 0xdaa019c5c50482 0x259c019403584aa))) (q (q (w 0x9b2019c375006a 0x824461867d181a 0x2f2201ac5c5118a 0x30c15584470126) (w 0x146317812b14b2 0x16ec08c83990131 0x17439787310786 0xb540ba807680bb)) (q (w 0x1eb4028814b12ae 0x1ce427f82330c5e 0x2c39a805d0dee 0x1cac03f873080a3) (w 0x1ac3b9405180a2 0x1ca402880a70eea 0x18cc097872e80a3 0x1de3a5878880bb))))) (q (q (q (q (w 0x1462268051036a 0x1fe3d1800f0f09 0x482041c09b0e5d 0x3c3b040878136) (w 0x26c03b408b8eaa 0x16bc44b405180a2 0x14d40cf801d109a 0x5e427f823304e2)) (q (w 0xcba03bc72b003b 0x20ba049c0eb11b2 0x24c3e486b114d2 0xba453e80110722) (w 0x46c051809d07c6 0xf0c03b873104b2 0x1cd427f81790762 0x46028800b0e72))) (q (q (w 0x1cbc008806b0e61 0x440fa8c308023 0x1e2a008c72f00a2 0x13fc04d878903ce) (w 0x2c028801100fe 0x1460bc8dec8023 0x24ca008c07d0021 0x64432281590612)) (q (w 0x15fc21f813905d2 0x343a03fc0610a46 0x304462b80e30502 0x2bc08a82210ed2) (w 0x1ca4684806100f2 0x44005827b0e62 0x18405186f880f3 0x2660a0809d1162)))) (q (q (q (w 0x1bdc32e82bb0209 0x26408c889b0c5e 0x1fc39988b102b2 0x1e439882590016) (w 0x1cd4008800b00fe 0x26c39c81cb0e5e 0x1c2008c07d0e5e 0x153440140718b36)) (q (w 0x1b9203cc5c5144a 0x233403c874500d2 0x44398820d0b8a 0x12f203cc00b0ad6) (w 0x146c649407d973a 0x1e4394407f853a 0x1cd403b872e80f3 0x8c3b34077837e))) (q (q (w 0x1dc3c78781003a 0x1de008800b00f2 0x5041f78ca70035 0x64a03cc06104f2) (w 0x2662e289d11a7e 0x6c0f1809100a5 0x14e030809904f2 0x32ec09c850b1599)) (q (w 0x1e400d878d194e 0x1e3c030809904f2 0x4400dc56b00a6 0x18fa029c0770016) (w 0x1cac3198077984e 0x14c011844d0912 0x14e397800b0022 0x11742764079903e)))))) (q (q (q (q (q (w 0x24613887310e6a 0x1d9c45c84ff1bd9 0x14c04882590ed6 0x67a048c0790016) (w 0x1cd427f81791916 0x1cac319823304e2 0x1e600580790122 0x6c2448075005d)) (q (w 0x15ac029801100f2 0x6e00880230016 0xbe3b8800f0ec9 0x13fc0f7801d0f15) (w 0x14e00d8082803b 0x1ca203cc4ff016d 0x16d42a980790286 0xf9c005873509fe))) (q (q (w 0x1e600d873b00a6 0x1cca048c1410329 0x244005872b0b66 0x13c0ab811903c6) (w 0x1cd439d873100c2 0x6c029802907ce 0x2c00880790ad6 0x33d402587508123)) (q (w 0x24439a873b0aa6 0x44005856b0052 0x12e02980790036 0x2552027c11b009d) (w 0x2bf2038c14100e2 0x189c2a98cf5031e 0x13c39880710e76 0xa4051809d0e6a)))) (q (q (q (w 0x1e4030804b0532 0x15ac008801b00a6 0x15c2b440118016 0x161c2c7837b1bf6) (w 0x125200dc5010a46 0x190c19d8a69023a 0x2a1450c809d01fe 0x90425987dd0146)) (q (w 0x18bc00d8733041a 0x8cc2fd84d70e72 0x44005806b0e56 0x1ca200dc7310e5e) (w 0x1ce4119862f018e 0x6c395800b0e5e 0x108c02e81c68037 0x20c395801b0016))) (q (q (w 0x9b418a81608037 0xb02014c6850c92 0x12e1c886d90c22 0x78c218807d01a9) (w 0x13e1218ca71976 0x23c358825f0109 0x32a403f8b7f0862 0x12c04e80a3014e)) (q (w 0x152402780290b8a 0x27405180a71952 0x6c014c5c50096 0x1cc4005856b0022) (w 0x29c03b872c8037 0x6c244872f0c66 0x6e041872b0016 0xfaa025c8af1391))))) (q (q (q (q (w 0x19243e4831506d2 0x357c027c6830d42 0x28c05389690522 0x201c025811b013a) (w 0x36f4079404b8236 0x9040b3825d120e 0xfaa029c09d0146 0x1a843248057862a)) (q (w 0x13e027868480bb 0xa4402788af05a1 0x1cc40e6872c809f 0x12c05380530e5e) (w 0x6e04180110036 0x12e2b286170355 0x26d43dc85470da1 0x158c058845d011a))) (q (q (w 0x14c018804a80a7 0x18b43af404b80ea 0x13e02782ce80e3 0x28042cd807b1251) (w 0x1cfc16981bb04ae 0x28c058804f052e 0x24d2027c31100ea 0x1ee4197833108c6)) (q (w 0x13c08b80e301d2 0x15ac2b1804b00a6 0x6bc091404b8622 0x236c2cb83bd06e2) (w 0x2c418887b91252 0x1ec0348212809f 0x28c626804f016a 0x1d4188856b0096)))) (q (q (q (w 0x6e008800b0036 0xda405089fb042d 0x304049839904c6 0x43c4e08cb102aa) (w 0x12e07689f900c2 0x1672029c973020d 0x137426d85ff0d66 0x1434582170326)) (q (w 0x90c053831500d2 0x27408780530b9a 0x284a002c0610146 0x14c0028a23091e) (w 0x29c014804b0232 0x184087809d0146 0x1a14458805c800b 0x28c053806112e6))) (q (q (w 0x29c1c24029813a 0x164fc856b000a 0x1b7c31e86a100ad 0x78c4aa88c90db6) (w 0xa41218005052a 0x27405180a70ad6 0x1802002c061021e 0x1a8c2ca83eb09ba)) (q (w 0x28040de80ff04ae 0xe7c6428bc50322 0x28c05380050276 0x1984080400580c2) (w 0xa142a3842508ca 0x284c2e68a3b12d2 0x3212025c2910486 0x12c014813b040a))))))) (q (q (q (q (q (q (w 0x274030810f000a 0x6c008800b0106 0x11740188006800b 0x86c1a3842100ea) (w 0x1e1888a230672 0x13c05180d900f5 0x288c19c8347000e 0x14188821b00ea)) (q (w 0x2c2b580110036 0x239c16640058e1e 0x248c12e4007852e 0x51a005c241194e) (w 0xdc43d540118966 0x16442c982b717a6 0x2e45c38405028a 0xa74120891910aa))) (q (q (w 0xa6403a80bc8037 0x22441a481b08053 0x1d418887b91252 0x12e0d88cf68063) (w 0xc4400f86711ad2 0x13e018809500ea 0xe4421c82830659 0x1714459885880a7)) (q (w 0xc5c2b1815e80af 0x101202ec29900ea 0xc44120801b0d2a 0x17c087865e8037) (w 0x1860bf87db01aa 0x1840a08ca711e9 0x158c18b817f1626 0x152a030c31100ea)))) (q (q (q (w 0x1d454d81030cee 0x1a634386a30622 0x290436f833902f5 0x32ec1a485851192) (w 0x1de188807503c6 0x9e402b805f0fb5 0xc5c0bf80610022 0x4618880750ac6)) (q (w 0x4f202bc1fb0599 0xd2437585e90a9e 0x1dc0348687066a 0x31da030c0110622) (w 0x1ebc48b895505ea 0x149442a406180c2 0x1de0d5877480d3 0x1d4a03cc1c510b5))) (q (q (w 0x1dfa03dc777128a 0x24445bf407d8032 0x259c19f80a480ff 0xe1a042c5c5118a) (w 0x33c190408d8532 0x4e4089408f81de 0x246120829904ae 0x18cc2ed828705fd)) (q (w 0x2bc2049c0050466 0x19c07b409983ca 0x103406681291812 0x32c077409d800a) (w 0x28e31980f08143 0x1cc439a809d0e5d 0x29614c89c6813b 0x67418f814d0019))))) (q (q (q (q (w 0x7cc033822505ae 0x214c3ff82af0b5e 0x5e406980db10ee 0x3e002880b001e) (w 0x262053c1270009 0xea04cc3a108ee 0x147c0a8403b84ea 0x4e403185370372)) (q (w 0x177414c879f10aa 0x904002840f0972 0x1441e80ee815f 0xfe207803e8163) (w 0x8c059c16f0ebd 0x27400480050e62 0x1dec0508540816b 0x1403a83e7016a))) (q (q (w 0x11448e40a1813a 0x1dbc03681a30dda 0x5e4077810d107a 0x103c00480e10fee) (w 0x2d627f80050e62 0x1cc405a80a30ea1 0x4343b640b5800a 0x1439880b50eba)) (q (w 0x3bc0628534816b 0x15041b084ff02f2 0xf9c05080b50ef6 0x28604e800500ea) (w 0x1e6c0a486d50ff1 0x2d604e80090046 0x9b46068c1b02fd 0xd2c2e288cd0482)))) (q (q (q (w 0x1403a80e10016 0x12005c0a1013a 0x2c3b740b78146 0x28439880b5016e) (w 0x2e39b809d0012 0x2d60118bd70e71 0x33840cf40bd813a 0x202c11986331916)) (q (w 0x1dec27f80bd06c2 0x1d41f380a10016 0x2e04e80050e62 0xa64649816f10d1) (w 0x2cc2b580050e62 0x1404e87310012 0x115409484ac8143 0x216c6008d410712))) (q (q (w 0x284011879b0292 0x15ac2fd82c90c6e 0x274398840f0012 0x128c55e40a1800a) (w 0x4a4395880b0167 0x2840028731081e 0x2741f388ad0016 0x1415e873a8017)) (q (w 0x1cf408a88208143 0x189c2a985390686 0x13fc0508761060e 0x2f6002807d081e) (w 0x2f43d3805b0eb9 0xc4c016405b800a 0x147c00a85c11832 0xa643fc885b10aa)))))) (q (q (q (q (q (w 0x6043ce8169002b 0x1f4004805b081e 0x1439880750016 0x543d2402d813a) (w 0x2402d802d0f32 0x1d4005807d081e 0x56002809d0e62 0xf9c038808d0eb1)) (q (w 0x1d40b7807c805b 0x1b4257405b800a 0x3da046c00500ce 0x4a4002808d013e) (w 0x103c00a805b005a 0x1cc403a800b00fa 0x1dc200ac09d000a 0x1d403e8181016e))) (q (q (w 0x1dbc0228386805b 0x4d4021405b8ed2 0x236002876d0087 0x10c002840f00b5) (w 0x54016873b011a 0x1d4005807d0012 0x2e04e80050e62 0x1c200ac9210161)) (q (w 0x2f0a016c3e70046 0x90448386c50daa 0x2425c8015005a 0x69200ac00b013a) (w 0xbe41bf8c531b3a 0x16f40bc8153128a 0xb625b889d04ea 0x4a420988e10041)))) (q (q (q (w 0x1f54649842d0a16 0x103c1f380710532 0x17ec0048637000a 0xba448740218592) (w 0x2144024870b0087 0x1f5c3cf80f70c62 0x2443d2805b8252 0xb2400a802d0042)) (q (w 0x2425b889d07ce 0x1cc4207800b1242 0x562fd8005013a 0x19c1e380450fcd) (w 0x171409487d701ee 0x2423680930ede 0x1cc4207800b1242 0x8600a8005013a))) (q (q (w 0x214402480430df9 0x22743cf80f70c62 0x1cdc3eb8129096e 0x841f385fb005a) (w 0x24398840f002a 0x140058921013a 0x5440580f8802b 0x2c49081290fae)) (q (w 0x560028731081e 0x1cec3138099008d 0xec0164021913a 0x4cc46582d2805b) (w 0x1bea01dc005022a 0x3dc3188049121e 0xba401d87d7000a 0x1d7414c879f10a2))))) (q (q (q (q (w 0x2425b889d00e2 0xb4164840f1242 0x2c39880150042 0xee002809d07ce) (w 0x129c31884c3075d 0x1b4c09487d7085a 0x134428582fd0bd6 0xa6437a813900c6)) (q (w 0x22743d387a50b6a 0x103c4908009096e 0xf9c010802d0592 0x840574043800a) (w 0x1cc400580150076 0xb401d804300b6 0x22741f382c90042 0x2c4908009096e))) (q (q (w 0x1404e8731081e 0x3e40024015802a 0xee09480048043 0xec395880b1579) (w 0x1cc4490840f002a 0x1200ac00b000a 0xb40a9837f011e 0x12e4002854100f6)) (q (w 0x6405a877e8077 0x10e04e8075002a 0x25440b9806d034d 0x202c11986331916) (w 0x13400b8caa808b 0x1bc46186ff121e 0x17141f380050092 0x6603a80190efe)))) (q (q (q (w 0x1dec00c809f01e9 0xd8440586c5008a 0xec02180771056 0x2c25c889d002a) (w 0x14398807507ce 0x3ea005c735013a 0x5613a80d31262 0x42c37d81250c61)) (q (w 0x54066840108aa 0x16ec20583c301a2 0x2c16480050e5e 0x284016401589ae) (w 0x541f38729000a 0x6402887288033 0x5426b800b113a 0x9d4630873a8033))) (q (q (w 0x1ca40bc802d800a 0xa6405280888077 0x11740b1875900e2 0xf9c00280190076) (w 0x5600a84d70016 0x6600280e101bd 0x14070801f04ad 0x102c1e188008077)) (q (w 0x181422a81210087 0xec148807903c2 0x2b4003825b120e 0xf3c26b80050f9a) (w 0x135c01180150482 0x2400c87388047 0x8c00a83cf0106 0x39c1fa83d0802b)))))))) (q (q (q (q (q (q (w 0x8e005800501c2 0x11612080bb0075 0xedc01140478f9a 0x15419940238016) (w 0x54395404d8732 0x8cc51f82e680a3 0x154011873680ab 0x20c023828f024e)) (q (w 0x21c26b83cf002a 0x8e00280511016 0x1dc445c8c610ea1 0x38400a80230fee) (w 0x1efc39d4047800a 0x1401180470e52 0x2a4007404787ce 0xbc1d2801d0f16))) (q (q (w 0x8c3fb80470116 0x3e00a800501c2 0x3c0058b130c2d 0x246c397400f89ae) (w 0x14028880b001e 0x2c03588ad001f 0x1caa007c00f09ae 0x1a200ac3cf0032)) (q (w 0x31d442a82d30376 0x6cc621833b0cde 0x2a1c1cb848f0722 0x6622b845b0482) (w 0xd340d884b303d1 0x64009832d1112 0xc4400280e108b6 0xe5c1c88ba68033)))) (q (q (q (w 0x42c1de80130672 0x2a1c00c87ab136a 0x38400a81110ede 0x9041e7800f000a) (w 0x90454340138012 0x140708028802b 0x97200cc00b0e56 0x90400280e1003e)) (q (w 0x246400ec6d510aa 0x241e780190ede 0x1cd2009c0130016 0x1c241964019801e) (w 0x25c3148231002e 0x35c12e82e105ba 0x144058241051e 0x1d245a6401f814e))) (q (q (w 0x246400280e1008a 0x1cec15c801e8047 0x6418880150046 0x9fc427401f879e) (w 0x89450b81b7076e 0xb7417080b90432 0xb24120828f04ba 0x246401180051016)) (q (w 0xae40028127002a 0x309425440158f52 0xb741708231142e 0x5401182c9051e) (w 0x7c3d481270572 0x202c00483cf0032 0x2ca00ac0050026 0x1cc409a801f881e))))) (q (q (q (q (w 0x4c40580150047 0x6ca009c083000a 0xc443dc8695120a 0xec121816c802b) (w 0x14640f0801513fa 0x12cc0a38bd5122e 0x2aa00ac299079e 0x401583eb00b2)) (q (w 0x12c03f4001812a 0x14c000804f0076 0x1407083110062 0x6414c83cf002a) (w 0x1ca200ac0130e56 0x54398800502de 0x56401640158026 0x11540b24019922e))) (q (q (w 0x9340a788f700ce 0xb43f986f102b2 0x1e6c00282750196 0x6600487a90032) (w 0x1c2014c16f0e61 0x3c00a81110032 0x4c39440158026 0x1cec47680048027)) (q (w 0x32c0024019802a 0x140c18180268057 0x37ac112814d034e 0x19c006802b0de2) (w 0x3c0bb893b0566 0x6439d80051016 0x3604180150026 0x6c0be40139626)))) (q (q (q (w 0x17400280e10ea2 0x2e00680130016 0x1dbc42d816b0039 0x3c005811100e2) (w 0x8a004c009079e 0x24405800d1626 0x7c398400b800a 0x2c0888127058e)) (q (w 0x3c00280091016 0x2c4c0144009801a 0x185c0028009001a 0x26c004c8ad0e5e) (w 0x2fc001812c8017 0x59c6af86830c96 0x241c01d82910e6a 0xf3c12080070f9a))) (q (q (w 0x3c395800501c2 0x1ca400483e70016 0x1e47e872c8007 0x1ca400181df0011) (w 0x2448d806a8007 0x2e00280031016 0x22006c40d0e61 0x34002880b10ba)) (q (w 0xc0058009000a 0x61c08480808007 0x3c035840b0042 0x1400180d304ea) (w 0xa24033400b8012 0xc06985bf001e 0x1cc2007c009000a 0x2fc41bc40138016)))))) (w 0x140018013001e 0x2c006800b0012 0x3f4001c009000a 0x13))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3689727155595127218183),(1,40),(2,152),(3,14227783735),(4,1884342),(8,4686036006255211503657),(18,14430142561),(24,37782732342649640767160342),(25,21104030014091275970213767162513137688),(26,38388006967737495971119145),(27,9408852904618971553945),(28,1044961022799487149),(29,378335357403586566),(30,69521536662591673902243881),(31,1013430326977495193),(32,68723839262761),(33,8523395679382884524182),(38,53330877489157),(43,35738154819625),(48,309518863544715403681857896489),(50,84122438606985),(57,549710667369788644338594611334),(58,712789),(66,4686036006804833181737),(75,1787976884513071108),(81,1085491219550183577),(83,1581217),(107,217711691407406),(144,14363041916),(184,34155733464322924599386136),(190,4686036001306335174700),(193,990910679573184716),(194,105565532897321),(197,972894630654746683),(198,563012082338586711),(204,393387354037119481925294734447443802980393),(228,5172608729671458778632950497091625),(233,125901665017873),(236,77380661164109204261380241),(241,8389361723),(254,8302003212654514217001),(292,869295895434543257),(307,436884902009708561),(339,215426957303318770511025160196),(364,1013430876934627473),(411,10805780496),(415,563012082606661673),(428,77380661308244186030014624),(498,7969952775290217078825),(504,508963389251969103),(513,9076770979996205965462),(521,9445746396066469290144),(537,68723168092201),(565,9076811514592278274198),(568,8523409190181364228249),(575,1108005919353659542),(579,9408771827179080302737),(591,4169450601101000327247),(627,77077544414123640489361580),(772,1148555359436914863),(774,77380661380305078804144288),(832,216060075294796),(864,20937876514619975096159613612529664041),(869,7969952775289411477545),(871,55529901097001),(887,68727060570153),(926,77380144799408472895103136),(989,30239925592105),(997,8302034750498168823961),(998,450582),(999,9408924972111030304974),(1002,69827377725500),(1012,1148541614803321025),(1017,1148519072331612310),(1022,1108009217821393049),(1050,9445881507353825247385),(1052,981903480318476494),(1082,123705863905296),(1095,72846488535441621319852238),(1110,1753300),(1155,450567),(1162,77380144655277889710121120),(1185,77077913371533559049035784),(1194,55529364144169),(1262,33852284393686771224117264),(1311,141303418986622),(1372,62128917299232),(1378,549707644132965457773498335366),(1381,62128917299292),(1383,9076770979996407218326),(1388,7121298999747664085137),(1417,69827377766487),(1427,1153061706366836926),(1438,15435751495),(1467,119859586490514),(1539,8191327264454791602311),(1558,999917878961954963),(1561,7933050317332106633369),(1608,563012082741321769),(1609,69827377856572),(1615,118761550749765),(1619,8389091364),(1640,35738154770449),(1681,3221561349),(1706,243207575561093124),(1726,1040432131183337622),(1731,53330877685777),(1781,1022421581367271574),(1809,8855450585157538005196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2503408 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x45424a8c9f065d 0x3e422a83090092 0x16ec0218acf01f6 0x61400280cd000a) (w 0x2e01280090006 0x2c006c40b0049 0x20e2005c0050e62 0xf0c007c40308fe)) (q (w 0x2c2df800501a6 0x12005c731004a 0x2e398800b001a 0x4e001800503fa) (w 0x2ddc2388d7d1589 0x301c0328073007a 0x30b4094800301ee 0x103406685bf08d6))) (q (q (w 0x1423a87cb0b62 0x3a005c00b0026 0x241e185bb019a 0xf9c00380050816) (w 0x3407c40078e52 0x2c069812704e6 0x1ff43988007000a 0x1c2df82b11866)) (q (w 0x484003c00b000a 0x2e003872e8013 0x104c2248b271c45 0x1fa405182b9106a) (w 0x104001400d8c56 0xa9a007c0090e56 0x1b3c2cd824505ea 0x14070814112aa)))) (q (q (q (w 0x3c39440138006 0x1f34483803a801f 0x1344ee40158482 0x97404b80171a46) (w 0x10cc120829501ae 0x9043dd80150006 0xf3c164800b0006 0xc00280e102e2)) (q (w 0x1cda00ac3cf0016 0x1cc400280178146 0x5f40194019802a 0xc21983cf01c2) (w 0x2c00a8019000a 0x4d4006873a8033 0x1cc400c8005081e 0x1ca4004800f002a))) (q (q (w 0x6641f88680801b 0x2ae421c811f0cce 0xc00280e11596 0x60a007c18d072e) (w 0x62c21682fd05b2 0x56002840f03c6 0x3600680071159 0x2414c82670ded)) (q (w 0x355200cc0030e62 0x1841028d230002 0x964188803100ae 0x38414c8075001a) (w 0x6001800b000a 0x32c16284870f9d 0x12e400083370e6a 0x1cdc00c829904ce))))) (q (q (q (q (w 0x1cc40048b130e76 0x2c0068005000e 0x1d400940018006 0x1cca00cc2990016) (w 0x1bbc00480190002 0xa000c0090006 0x66004829919a2 0x183439e83590685)) (q (w 0xfc447401b8c4e 0x10b4285873505b2 0x1cec3ea8c930022 0x21d437b83ad0036) (w 0x2c00187370032 0x420780090532 0x103c3658733000a 0x2400180050002))) (q (q (w 0x600180090dde 0x2cf2004cb130015 0x17c17483311286 0x2c0018d870732) (w 0x165c22d849e8023 0x324465384c50d82 0x504042850d067e 0x661cb800b0006)) (q (w 0x1cdc00480110e75 0x762008c00303a6 0x2411b873b0c52 0x1cac00680050e6e) (w 0x2b6427480388037 0x72430f860909ce 0x37ac2d585b10496 0x32c12487f308aa)))) (q (q (q (w 0x1cec2dc82b3001e 0x1bdc00d856b0012 0x48403a84b90022 0x2c053800d04e6) (w 0x1400387310006 0x2452007c0010e56 0xa3c39b8009147e 0x3c39980130032)) (q (w 0x4843958273014e 0x3400380050e62 0x26000800b00ea 0x400480170e55) (w 0x5401a400f800a 0x1ccc39d81d30dee 0x1cac00783e5006e 0x4004840f0242))) (q (w 0x1d40068007000a 0x1d439680030016 0x16 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h26 h28 h31 h36 h44 h52 h58 h59 h60 h64 h78 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2503408 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1191,Z2219,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u79 Z346 79),(R u21 Z1452 21),(R u79 Z2424 79),Z3519⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1757,Z2686,Z3908⟩,⟨(R Z983 u81 81),(R u101 Z1997 101),Z2890,Z4124⟩⟩,⟨⟨(R u65 Z67 65),Z1217,(R u37 Z2287 37),Z3292⟩,⟨(R u26 (R u10 Z469 10) 26),Z1530,Z2478,Z3639⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1813 u97 97) u100 100),(R Z2778 u53 53),Z3936⟩,⟨Z1038,Z2045,(R u121 Z2936 121),Z4152⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u26 Z1239 26) 57),(R Z2354 u14 14),Z3319⟩,⟨(R Z538 u15 15),(R u79 Z1596 79),Z2560,Z3743⟩,⟨(R u26 Z898 26),(R u101 Z1895 101),Z2813,Z4023⟩,⟨(R u21 Z1081 21),(R Z2086 u33 33),(R Z3050 u124 124),(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2394,Z3443⟩,⟨Z565,Z1655,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3817⟩,⟨Z944,Z1957,Z2850,Z4064⟩,⟨(R u21 Z1142 21),(R (R Z2167 u74 74) u122 122),Z3167,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1195,Z2250,Z3242⟩,⟨Z401,(R u85 Z1481 85),Z2435,Z3545⟩,⟨(R u79 Z760 79),Z1765,(R (R Z2699 u100 100) u124 124),Z3914⟩,⟨Z992,Z2011,Z2908,Z4131⟩⟩,⟨⟨Z88,Z1221,(R u101 Z2317 101),Z3299⟩,⟨(R u26 (R u10 Z479 10) 26),Z1580,Z2484,Z3649⟩,⟨(R u79 Z810 79),(R u36 Z1822 36),Z2793,(R (R Z3945 u14 14) u78 78)⟩,⟨(R u21 Z1044 21),Z2052,(R u121 Z2940 121),Z4167⟩⟩,⟨⟨Z141,(R u57 Z1251 57),Z2366,Z3325⟩,⟨(R u79 Z543 79),Z1606,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3749⟩,⟨(R u26 Z903 26),(R u37 Z1907 37),Z2824,Z4027⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),(R u57 Z3112 57),(R u85 Z1104 85)⟩⟩,⟨⟨Z178,Z1390,(R Z2408 u15 15),Z3471⟩,⟨(R u10 Z576 10),Z1712,Z2627,Z3823⟩,⟨Z955,(R u37 Z1961 37),(R Z2858 u117 117),Z4071⟩,⟨(R u85 Z1159 85),Z2181,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1201,(R (R Z2270 u100 100) u124 124),Z3252⟩,⟨Z405,(R u26 Z1501 26),Z2450,Z3551⟩,⟨(R u79 Z775 79),(R u36 Z1773 36),Z2766,Z3922⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2022 36),(R u57 Z2923 57),Z4137⟩⟩,⟨⟨(R u1 Z102 1),Z1225,Z2332,Z3306⟩,⟨Z516,(R u79 Z1585 79),Z2488,Z3665⟩,⟨Z820,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2797,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u85 Z1060 85),(R Z2062 u100 100),(R u121 Z2944 121),(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u26 (R u10 Z1294 10) 26),(R Z2379 u78 78),Z3351⟩,⟨Z547,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2591 u122 122),Z3757⟩,⟨Z925,(R u37 Z1913 37),(R Z2832 u53 53),Z4050⟩,⟨(R u85 Z1109 85),(R u10 Z2124 10),(R Z3129 u53 53),(R u85 Z1109 85)⟩⟩,⟨⟨Z285,Z1425,Z2413,Z3495⟩,⟨Z610,(R u36 Z1726 36),Z2642,Z3868⟩,⟨(R Z962 u17 17),(R u37 Z1972 37),Z2869,Z4078⟩,⟨(R u85 Z1169 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3205 u122 122),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1213,Z2276,Z3260⟩,⟨(R u10 (R u1 Z415 1) 10),(R u26 Z1513 26),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨Z795,Z1785,Z2770,Z3930⟩,⟨Z1024,(R u36 Z2029 36),(R u57 Z2927 57),Z4144⟩⟩,⟨⟨(R u65 Z117 65),Z1230,Z2343,(R Z3315 u124 124)⟩,⟨Z528,(R u79 Z1589 79),Z2541,Z3690⟩,⟨Z883,(R u37 Z1879 37),(R Z2804 u117 117),(R (R Z3959 u14 14) u78 78)⟩,⟨Z1076,(R u57 Z2070 57),(R u121 Z3038 121),Z1076⟩⟩,⟨⟨(R u36 Z156 36),Z1341,Z2385,Z3415⟩,⟨(R u79 Z555 79),Z1646,Z2607,Z3774⟩,⟨Z936,(R u101 Z1936 101),Z2840,Z4057⟩,⟨Z1129,Z2144,(R u121 Z3143 121),Z1129⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1442 u90 90) u124 124),(R u79 Z2417 79),Z3501⟩,⟨(R Z614 u74 74),Z1730,Z2646,Z3900⟩,⟨Z971,(R u101 Z1986 101),(R (R Z2882 u52 52) u184 184),Z4117⟩,⟨Z1182,Z2205,(R Z3210 u122 122),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1192,Z2220,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z349 u69 69),(R u21 Z1456 21),Z2425,Z3521⟩,⟨(R u79 Z660 79),Z1758,(R (R Z2694 u100 100) u124 124),Z3909⟩,⟨(R Z985 u81 81),(R u101 Z1998 101),Z2901,Z4125⟩⟩,⟨⟨(R u65 Z68 65),Z1218,(R u37 Z2290 37),Z3293⟩,⟨(R u26 (R u10 Z473 10) 26),Z1541,Z2480,Z3641⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1814 u97 97) u100 100),Z2790,Z3938⟩,⟨Z1039,Z2046,(R u121 Z2937 121),Z4153⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u26 Z1242 26) 57),Z2356,Z3321⟩,⟨(R u79 Z539 79),Z1597,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3745⟩,⟨Z899,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2814,Z4024⟩,⟨(R u21 Z1083 21),(R u121 Z2093 121),Z3105,(R u21 Z1083 21)⟩⟩,⟨⟨Z162,Z1381,Z2399,Z3445⟩,⟨(R u10 Z566 10),Z1656,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3818⟩,⟨Z945,Z1958,Z2852,Z4068⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2168 u74 74) u122 122),Z3178,(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1197,Z2253,Z3245⟩,⟨Z402,(R u85 Z1487 85),Z2437,Z3546⟩,⟨(R u79 Z771 79),(R u36 Z1770 36),Z2753,Z3916⟩,⟨Z995,(R u36 Z2016 36),Z2909,Z4132⟩⟩,⟨⟨(R u1 Z90 1),Z1222,Z2325,Z3300⟩,⟨(R (R u10 Z481 10) u14 14),(R u79 Z1582 79),Z2485,Z3651⟩,⟨(R u79 Z811 79),(R u36 Z1825 36),Z2794,(R (R Z3946 u14 14) u78 78)⟩,⟨(R u21 Z1046 21),Z2053,(R u121 Z2941 121),(R u21 Z1046 21)⟩⟩,⟨⟨Z147,(R u121 Z1274 121),Z2367,Z3326⟩,⟨(R u79 Z544 79),Z1620,Z2579,Z3752⟩,⟨(R Z906 u17 17),(R u37 Z1908 37),(R Z2827 u53 53),Z4030⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),(R u57 Z3117 57),(R u85 Z1106 85)⟩⟩,⟨⟨Z179,Z1391,Z2409,Z3475⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1723 36),Z2630,Z3825⟩,⟨Z956,(R u37 Z1969 37),Z2859,Z4072⟩,⟨(R u85 Z1166 85),Z2183,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1202,(R (R Z2273 u100 100) u124 124),Z3257⟩,⟨Z406,Z1504,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3598⟩,⟨(R u79 Z776 79),(R u36 Z1774 36),Z2767,Z3924⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2023 36),(R u57 Z2924 57),Z4139⟩⟩,⟨⟨(R u1 Z103 1),Z1226,Z2335,Z3310⟩,⟨Z520,Z1586,(R u57 Z2490 57),Z3666⟩,⟨Z821,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2798,(R (R Z3953 u14 14) u78 78)⟩,⟨(R u85 Z1062 85),(R Z2063 u100 100),(R (R u121 Z2945 121) u122 122),(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u26 (R u10 Z1296 10) 26),(R Z2380 u78 78),Z3352⟩,⟨Z548,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3765⟩,⟨Z928,(R u101 Z1932 101),Z2837,Z4054⟩,⟨(R u85 Z1110 85),(R u10 Z2126 10),(R u121 Z3132 121),(R u85 Z1110 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1426,Z2414,Z3496⟩,⟨Z611,(R u36 Z1727 36),Z2643,Z3872⟩,⟨Z967,(R u37 Z1974 37),Z2875,Z4114⟩,⟨(R u85 Z1170 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3206 u122 122),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1214,(R u37 Z2278 37),Z3261⟩,⟨(R u65 Z449 65),Z1515,Z2467,Z3632⟩,⟨Z796,(R Z1791 u33 33),Z2771,Z3931⟩,⟨Z1029,(R u36 Z2030 36),(R u57 Z2928 57),Z4146⟩⟩,⟨⟨(R u65 Z118 65),Z1233,Z2346,(R Z3316 u124 124)⟩,⟨Z532,(R u79 Z1591 79),Z2547,Z3697⟩,⟨(R u26 Z894 26),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2806,(R (R Z3960 u14 14) u78 78)⟩,⟨(R u21 Z1077 21),(R u57 Z2074 57),(R u121 Z3039 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2387,Z3420⟩,⟨(R u79 Z556 79),Z1647,Z2610,Z3810⟩,⟨Z941,(R u101 Z1937 101),Z2841,Z4058⟩,⟨(R u21 Z1130 21),Z2154,(R u121 Z3144 121),(R u21 Z1130 21)⟩⟩,⟨⟨Z336,(R (R Z1444 u90 90) u124 124),(R u79 Z2418 79),Z3505⟩,⟨(R Z615 u74 74),(R Z1737 u33 33),Z2674,Z3902⟩,⟨Z980,(R u101 Z1987 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4120⟩,⟨Z1187,Z2211,Z3211,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1193,Z2221,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z370,(R (R Z1470 u31 31) u157 157),(R u79 Z2427 79),Z3524⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1760 u97 97) u100 100),(R (R Z2697 u100 100) u124 124),Z3910⟩,⟨Z989,(R u101 Z1999 101),Z2906,Z4126⟩⟩,⟨⟨(R u65 Z71 65),Z1219,(R u37 Z2291 37),Z3294⟩,⟨(R u10 Z474 10),(R (R Z1547 u78 78) u90 90),Z2482,Z3642⟩,⟨(R u79 Z808 79),(R (R Z1815 u97 97) u100 100),Z2791,Z3939⟩,⟨Z1040,Z2047,(R u121 Z2938 121),Z4163⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u26 Z1245 26) 57),Z2358,Z3322⟩,⟨Z541,(R u79 Z1598 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3746⟩,⟨(R u26 Z900 26),Z1905,Z2815,Z4025⟩,⟨(R u21 Z1085 21),(R u121 Z2096 121),(R u57 Z3106 57),(R u21 Z1085 21)⟩⟩,⟨⟨Z172,Z1388,(R Z2404 u15 15),Z3469⟩,⟨(R u10 Z567 10),Z1657,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3820⟩,⟨Z946,(R u37 Z1959 37),(R Z2855 u117 117),Z4069⟩,⟨(R u85 Z1156 85),(R (R Z2169 u74 74) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1199,Z2256,Z3246⟩,⟨Z403,(R u85 Z1490 85),Z2439,Z3547⟩,⟨(R u79 Z772 79),(R u36 Z1771 36),Z2764,Z3917⟩,⟨Z1001,(R u36 Z2017 36),Z2910,Z4133⟩⟩,⟨⟨(R u1 Z91 1),Z1223,Z2329,Z3304⟩,⟨Z512,Z1583,Z2486,Z3661⟩,⟨(R u79 Z812 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2795,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u21 Z1050 21),Z2057,(R u121 Z2942 121),(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 Z148 36),(R u121 Z1277 121),Z2369,Z3327⟩,⟨(R u79 Z545 79),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2588 u122 122),Z3753⟩,⟨Z921,(R u37 Z1910 37),(R Z2829 u53 53),Z4032⟩,⟨(R u85 Z1107 85),(R Z2112 u97 97),(R u57 Z3118 57),(R u85 Z1107 85)⟩⟩,⟨⟨Z181,Z1392,Z2411,Z3488⟩,⟨Z601,(R u36 Z1724 36),Z2639,Z3854⟩,⟨(R Z957 u17 17),(R u37 Z1970 37),Z2862,Z4075⟩,⟨(R u85 Z1167 85),Z2185,Z3193,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1203,(R (R Z2274 u100 100) u124 124),Z3258⟩,⟨(R u10 (R u1 Z408 1) 10),(R u26 Z1507 26),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3601⟩,⟨Z777,(R u36 Z1775 36),Z2768,Z3925⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2025,(R u57 Z2925 57),Z4140⟩⟩,⟨⟨(R u1 Z104 1),Z1227,Z2340,(R Z3311 u124 124)⟩,⟨Z521,(R u79 Z1587 79),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3668⟩,⟨Z822,(R u37 Z1873 37),(R Z2802 u117 117),(R (R Z3954 u14 14) u78 78)⟩,⟨(R u85 Z1066 85),Z2064,(R u121 Z3036 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z154 36),(R u26 (R u10 Z1305 10) 26),Z2382,Z3357⟩,⟨(R u79 Z551 79),Z1633,(R Z2593 u122 122),Z3769⟩,⟨(R (R Z930 u81 81) u90 90),(R u101 Z1933 101),Z2838,Z4055⟩,⟨(R u85 Z1111 85),(R u10 Z2135 10),(R u121 Z3137 121),(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1428,(R u79 Z2415 79),Z3498⟩,⟨(R Z612 u74 74),(R u36 Z1728 36),Z2644,Z3895⟩,⟨Z969,(R Z1983 u167 167),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4115⟩,⟨(R u85 Z1171 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3207 u122 122),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1215,(R u37 Z2281 37),Z3262⟩,⟨(R u26 (R u10 Z462 10) 26),(R u26 Z1518 26),Z2471,Z3633⟩,⟨Z797,Z1808,(R Z2776 u53 53),Z3932⟩,⟨Z1036,Z2031,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4147⟩⟩,⟨⟨(R u65 Z126 65),Z1234,(R Z2351 u14 14),Z3317⟩,⟨(R Z533 u15 15),Z1592,Z2548,Z3703⟩,⟨Z896,(R u101 Z1889 101),Z2811,Z4018⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),(R u121 Z3040 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2388,Z3427⟩,⟨(R u79 Z557 79),Z1653,Z2613,Z3813⟩,⟨Z942,(R u101 Z1938 101),Z2842,Z4061⟩,⟨(R u21 Z1133 21),(R Z2164 u122 122),Z3158,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1446 u90 90) u124 124),Z2420,Z3506⟩,⟨Z616,Z1755,Z2677,Z3903⟩,⟨Z981,(R u101 Z1995 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4122⟩,⟨Z1188,Z2217,Z3225,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1194,Z2222,Z3239⟩,⟨Z389,(R u85 Z1475 85),(R u79 Z2428 79),Z3525⟩,⟨(R u79 Z756 79),(R (R Z1761 u97 97) u100 100),(R (R Z2698 u100 100) u124 124),Z3911⟩,⟨Z990,(R u101 Z2000 101),Z2907,Z4129⟩⟩,⟨⟨(R Z87 u74 74),Z1220,(R u101 Z2304 101),Z3298⟩,⟨(R u26 (R u10 Z475 10) 26),(R (R Z1551 u78 78) u90 90),Z2483,Z3644⟩,⟨(R u79 Z809 79),(R u36 Z1819 36),Z2792,(R (R Z3943 u14 14) u78 78)⟩,⟨Z1041,Z2051,(R u121 Z2939 121),Z4164⟩⟩,⟨⟨Z139,(R u57 Z1248 57),Z2361,Z3323⟩,⟨Z542,(R u79 Z1599 79),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3747⟩,⟨(R u26 Z901 26),(R u37 Z1906 37),Z2823,Z4026⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),(R u57 Z3111 57),(R u85 Z1103 85)⟩⟩,⟨⟨Z175,Z1389,(R Z2406 u15 15),Z3470⟩,⟨Z570,Z1658,Z2626,Z3821⟩,⟨Z954,(R u37 Z1960 37),(R Z2856 u117 117),Z4070⟩,⟨(R u85 Z1157 85),Z2170,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨Z35,Z1200,Z2262,Z3247⟩,⟨Z404,Z1500,Z2444,Z3550⟩,⟨(R u79 Z773 79),(R u36 Z1772 36),Z2765,(R (R Z3918 u14 14) u78 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2019,Z2911,Z4134⟩⟩,⟨⟨(R u1 Z92 1),Z1224,Z2330,Z3305⟩,⟨Z515,Z1584,Z2487,Z3663⟩,⟨(R u79 Z813 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2796,(R (R Z3951 u14 14) u78 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2060 u100 100),(R u121 Z2943 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z149,(R (R Z1282 u81 81) u90 90),Z2372,Z3328⟩,⟨Z546,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R Z2589 u122 122),Z3756⟩,⟨Z922,(R u37 Z1911 37),(R Z2830 u53 53),Z4033⟩,⟨(R u85 Z1108 85),Z2117,(R u57 Z3124 57),(R u85 Z1108 85)⟩⟩,⟨⟨Z184,Z1393,(R u79 Z2412 79),Z3491⟩,⟨Z609,(R u36 Z1725 36),Z2641,Z3866⟩,⟨(R Z959 u17 17),(R u37 Z1971 37),Z2863,Z4077⟩,⟨(R u85 Z1168 85),Z2188,Z3204,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1206,(R (R Z2275 u100 100) u124 124),Z3259⟩,⟨(R u10 (R u1 Z414 1) 10),(R u26 Z1511 26),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3603⟩,⟨Z794,Z1782,Z2769,Z3929⟩,⟨Z1018,(R u36 Z2028 36),(R u57 Z2926 57),Z4141⟩⟩,⟨⟨(R u65 Z116 65),Z1228,Z2341,(R Z3312 u124 124)⟩,⟨Z522,Z1588,(R u121 Z2516 121),Z3670⟩,⟨Z823,(R u37 Z1875 37),(R Z2803 u117 117),(R (R Z3957 u14 14) u78 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2067 57),(R u121 Z3037 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z155,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2383,Z3412⟩,⟨Z554,Z1634,Z2594,Z3773⟩,⟨(R (R Z934 u81 81) u90 90),(R u101 Z1934 101),Z2839,Z4056⟩,⟨(R u85 Z1112 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121),(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1437,Z2416,Z3500⟩,⟨(R Z613 u74 74),Z1729,Z2645,(R (R Z3896 u14 14) u78 78)⟩,⟨Z970,(R u101 Z1985 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4116⟩,⟨Z1180,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3209 u122 122),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1216,(R u37 Z2284 37),Z3263⟩,⟨(R u10 Z463 10),(R Z1524 u14 14),Z2473,Z3635⟩,⟨(R (R Z798 u14 14) u15 15),Z1811,(R Z2777 u53 53),Z3933⟩,⟨Z1037,Z2035,(R u121 Z2935 121),Z4150⟩⟩,⟨⟨(R u65 Z127 65),Z1235,(R Z2353 u14 14),Z3318⟩,⟨(R Z534 u15 15),(R u79 Z1595 79),Z2551,Z3742⟩,⟨(R u26 Z897 26),(R u101 Z1891 101),Z2812,Z4019⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),(R u121 Z3041 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2390,Z3428⟩,⟨Z558,Z1654,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3816⟩,⟨Z943,(R u101 Z1939 101),Z2849,Z4063⟩,⟨(R u21 Z1141 21),(R (R Z2166 u74 74) u122 122),Z3166,(R u21 Z1141 21)⟩⟩,⟨⟨(R u79 Z344 79),Z1447,(R u79 Z2421 79),Z3517⟩,⟨(R Z617 u74 74),Z1756,Z2680,Z3907⟩,⟨Z982,(R u101 Z1996 101),Z2888,Z4123⟩,⟨Z1189,Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
