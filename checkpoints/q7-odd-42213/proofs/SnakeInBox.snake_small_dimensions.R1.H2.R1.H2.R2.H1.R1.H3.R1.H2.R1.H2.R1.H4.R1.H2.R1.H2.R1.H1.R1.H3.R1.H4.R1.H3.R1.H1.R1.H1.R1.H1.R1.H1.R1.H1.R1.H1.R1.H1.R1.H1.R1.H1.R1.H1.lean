import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961363914776) (lf 57349) (lf 57349)) (lf 11879686309) (lf 53331750363153) (lf 8255135803)) (node (node (lf 110511187435657) (lf 123159530176596) (lf 110511187435657) (lf 110511187435657)) (lf 103366241173668) (lf 68725987057755) (lf 3416479)) (node (lf 963870385950048390) (lf 4228341815) (lf 1144037465621446862) (lf 3424567)) (node (lf 125906229469349) (lf 1477224663142154308) (lf 136904835899593) (lf 3391845))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 6107586579) (lf 141304224768221)) (node (node (lf 44531361898505) (lf 1835104) (lf 44531361898505) (lf 44531361898505)) (lf 855785096552530086) (lf 105181121517887267174711324) (lf 3178773)) (node (lf 101165808427144) (lf 46734412161093) (lf 1013431976714698912) (lf 3342661)) (node (lf 56628540137479) (lf 1695949) (lf 139104127393965) (lf 3211631))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (lf 26941055115281) (lf 120960574963908) (lf 1720444884832075838)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 1116994424628740264) (lf 139103053652125) (lf 3178789)) (node (lf 121508719730843) (lf 117111747289221) (lf 130307766132933) (lf 3178833)) (node (lf 1035927981531652230) (lf 14027432077) (lf 1007715) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 125356540198966) (lf 40133852274697) (lf 40133852274697)) (lf 12148170899) (lf 122060220711062) (lf 141304359002337)) (node (lf 46732801187861) (lf 139100905906333) (lf 6376087639) (lf 3195179)) (node (lf 123156108116112) (lf 118211393167559) (lf 131407277777095) (lf 3178845)) (node (lf 8560118005452542083208) (lf 7449731087) (lf 3080313) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 123709085573265) (lf 16980598971)) (node (node (lf 9887797121270329483268) (lf 136353669906516) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1396149973036711974) (lf 68725718605853) (lf 3547567)) (node (lf 18790686740) (lf 8523341879) (lf 1585320401457348688) (lf 3359035)) (node (lf 125906229436549) (lf 114912455614661) (lf 1117020816129425608) (lf 3539301))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 11879702671) (lf 14698602707) (lf 141304224653533)) (node (node (lf 7674638247921714299016) (lf 126459138850916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 855784546461073558) (lf 139103053766869) (lf 3375385)) (node (lf 10404369013426366930962) (lf 55530236715013) (lf 1859683) (lf 3375433)) (node (lf 100617059377319) (lf 1679437) (lf 69826438291535) (lf 3342703))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 14765695172) (lf 141304358985967)) (node (lf 46730922074131) (lf 12819341499) (lf 9298154428528259072156) (lf 3326245)) (node (lf 990895282651873420) (lf 1026932878649892996) (lf 1062977070778040516) (lf 3375445)) (node (lf 26940786663433) (lf 15906611405) (lf 811059) (lf 3309947))) (node (node (node (lf 79791760605864921497911300) (lf 138550679928886) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 837769598330101906) (lf 6241869851) (lf 141304291885280)) (node (lf 83418980840616371454885892) (lf 1135011022429847708) (lf 8523604055) (lf 3178801)) (node (lf 29139809902597) (lf 118210990497927) (lf 131407143297191) (lf 3342685)) (node (lf 483373) (lf 14966972615) (lf 141303956185273) (lf 92368640737296)))) (node (node (node (node (lf 872488965) (lf 139648178307096) (lf 872488965) (lf 872488965)) (lf 15906218125) (lf 123709085524113) (lf 2072701)) (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 1396149973036711974) (lf 68725987057741) (lf 3227913)) (node (lf 88520954929289) (lf 139650796044462) (lf 193520556818512) (lf 3440961)) (node (lf 1368103) (lf 936859236700815496) (lf 68726792429645) (lf 3457383))) (node (node (node (lf 2617319431) (lf 109962437656616) (lf 2617319431) (lf 2617319431)) (lf 16040452263) (lf 1744981) (lf 1153060609606910140)) (node (node (lf 1204243) (lf 139653278580836) (lf 1204243) (lf 1204243)) (lf 101717107875993) (lf 139103322218709) (lf 3490073)) (node (lf 119859250954395) (lf 11953940561512800755716) (lf 15436906723) (lf 3490121)) (node (lf 127005875314855) (lf 5436448781) (lf 1648386740299874350) (lf 3539315))) (node (node (node (lf 40133315338247) (lf 1474612) (lf 40133315338247) (lf 40133315338247)) (lf 3691421747) (lf 188022797295698) (lf 140204578824415)) (node (lf 15944596496389) (lf 16845856923) (lf 6510338139) (lf 3326247)) (node (lf 157236471513114) (lf 56630151028807) (lf 1062977070777794724) (lf 3490133)) (node (lf 1333088032240467976) (lf 1695823) (lf 2056403) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 123158724870216) (lf 110511187370119) (lf 110511187370119)) (lf 169328347856916) (lf 16846135515) (lf 3187075)) (node (lf 118207768879239) (lf 516155) (lf 123710025162959) (lf 3375413)) (node (lf 55528894275589) (lf 127008023044231) (lf 1071984270166769830) (lf 3440993)) (node (lf 1532079) (lf 14966972559) (lf 16712007864) (lf 117657408552976)))) (node (node (node (node (lf 2483134469) (lf 109961632350236) (lf 2483134469) (lf 2483134469)) (lf 4228259887) (lf 6107603027) (lf 208915598884956)) (node (node (lf 9961593105863934074886) (lf 138552827412566) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 105015777091735) (lf 51132995575837) (lf 3293455)) (node (lf 87971199107208) (lf 21475344432) (lf 141302345490593) (lf 3178821)) (node (lf 30239321546759) (lf 1044949476249731208) (lf 1639378441399271468) (lf 3195245))) (node (node (node (lf 10134560903) (lf 125355600674856) (lf 10134560903) (lf 10134560903)) (lf 3288719401) (lf 1531270608053633044) (lf 2089087)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 136901614280873) (lf 139103322218653) (lf 3522845)) (node (lf 1279072873654468628) (lf 125908377215173) (lf 1603340847750594628) (lf 3244363)) (node (lf 127005875298439) (lf 7315496973) (lf 140203773255855) (lf 3424633))) (node (node (node (lf 22541666164741) (lf 109963377180726) (lf 22541666164741) (lf 22541666164741)) (lf 3691405331) (lf 118211661586583) (lf 1153061709118423230)) (node (lf 46730922074117) (lf 139100906021021) (lf 69825498701903) (lf 3457321)) (node (lf 123705863938193) (lf 56630687948871) (lf 1612349146651181126) (lf 3424599)) (node (lf 101716705222823) (lf 5436465167) (lf 1728691) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 136352864600136) (lf 92919001325701) (lf 92919001325701)) (lf 103916265447589) (lf 16846119067) (lf 3260675)) (node (lf 819738705199775878) (lf 8523341879) (lf 140202699579599) (lf 3506485)) (node (lf 99517413531813) (lf 1646665) (lf 128108608659625) (lf 3195235)) (node (lf 3288702989) (lf 53331750412361) (lf 8389615707) (lf 85772107743256))))) (node (node (node (node (node (lf 155655) (lf 117657945423896) (lf 155655) (lf 155655)) (lf 12685025453) (lf 12396576851988690042896) (lf 13946306041455445753914)) (node (node (lf 110512261243017) (lf 125358553464916) (lf 110512261243017) (lf 110512261243017)) (lf 103366442524836) (lf 53332555816989) (lf 3449251)) (node (lf 1253401) (lf 69823216705591) (lf 1144036915530088654) (lf 3473719)) (node (lf 99517413499013) (lf 1477220814650114056) (lf 136904835899561) (lf 3424613))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 7449468943) (lf 14430150867) (lf 141304224768189)) (node (node (lf 26939175837705) (lf 136354475212896) (lf 26939175837705) (lf 26939175837705)) (lf 855785096552530070) (lf 123709890978005) (lf 3195157)) (node (lf 1946378259) (lf 55530505183301) (lf 1153045214564941984) (lf 3211591)) (node (lf 10846928735012546469894) (lf 1794253) (lf 130307430383788) (lf 3244399))) (node (node (node (lf 13355835527) (lf 139649252048936) (lf 13355835527) (lf 13355835527)) (lf 3288702993) (lf 14765695186) (lf 1720444884831944766)) (node (node (lf 945853788618670227) (lf 139654620758136) (lf 945853788618670227) (lf 945853788618670227)) (lf 1116994424628641944) (lf 9298167940976811344076) (lf 3195173)) (node (lf 121506840682637) (lf 125907840311429) (lf 130307766132901) (lf 3211601)) (node (lf 1384489) (lf 14832738501) (lf 1007699) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 126456051843126) (lf 40134926016521) (lf 40134926016521)) (lf 12550856883) (lf 999917328870719638) (lf 141304358969569)) (node (lf 46732801122309) (lf 851282596235411612) (lf 8523604059) (lf 3244331)) (node (lf 1351717) (lf 127007486189767) (lf 131407277777063) (lf 3244381)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 3080313) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 1245208) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 123709085556937) (lf 17114816731)) (node (node (lf 86321394720901) (lf 138552693194836) (lf 86321394720901) (lf 86321394720901)) (lf 170428463505458) (lf 53332555767885) (lf 3383707)) (node (lf 153933305774088) (lf 140200551866551) (lf 1585320401457348688) (lf 3350935)) (node (lf 810742502202318980) (lf 128106595147973) (lf 1117020816129425576) (lf 3359079))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 14430134419) (lf 141304224522429)) (node (node (lf 7674638256168252850316) (lf 1867876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101717107974313) (lf 121510733455517) (lf 3408153)) (node (lf 102814874558611) (lf 55531042086981) (lf 6913040483) (lf 3408201)) (node (lf 96218610196615) (lf 5436448837) (lf 69826438291503) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 123157382692916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318390276241) (lf 1761367) (lf 141304358985951)) (node (lf 29139004465171) (lf 12685107355) (lf 1826911) (lf 3211559)) (node (lf 990895282853224588) (lf 1026937276964839556) (lf 1062977070778040484) (lf 3391829)) (node (lf 26940786647049) (lf 14832738445) (lf 679987) (lf 3342715))) (node (node (node (lf 84122371432583) (lf 139650191573046) (lf 84122371432583) (lf 84122371432583)) (lf 1482805) (lf 6376087635) (lf 141304291852512)) (node (lf 100615582834835) (lf 1135011022027194524) (lf 8523604047) (lf 3211569)) (node (lf 55528894308389) (lf 127007083520135) (lf 1071984270166999238) (lf 3318163)) (node (lf 163831125229612) (lf 16040714439) (lf 17181909224) (lf 100065222246416)))) (node (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 1008921229322191048) (lf 68727732019293)) (node (node (lf 112710479093893) (lf 126458199326806) (lf 112710479093893) (lf 112710479093893)) (lf 101717107957927) (lf 53332555702301) (lf 3178765)) (node (lf 101715631349911) (lf 21475344432) (lf 193520556802128) (lf 3506497)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 68726792429613) (lf 3506535))) (node (node (node (lf 4764803079) (lf 116559507521576) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 51132995510293) (lf 1153060609606779068)) (node (node (lf 1812111379) (lf 1884262) (lf 1812111379) (lf 1812111379)) (lf 136901614297257) (lf 123709890928797) (lf 3522841)) (node (lf 119859250946194) (lf 11953940565911115702276) (lf 1876069) (lf 3539273)) (node (lf 127004935774343) (lf 6241755205) (lf 140203773452495) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 136351522422836) (lf 22541666164743) (lf 22541666164743)) (lf 3959857203) (lf 188022327492678) (lf 140203773386943)) (node (lf 29139004497941) (lf 9224227824150620029082) (lf 53332690001999) (lf 3375401)) (node (lf 157236471513102) (lf 56630687899719) (lf 1892455) (lf 3539285)) (node (lf 1333091880732508168) (lf 5436465223) (lf 2056371) (lf 3441021))) (node (node (node (lf 110512261111943) (lf 125357748158536) (lf 110512261111943) (lf 110512261111943)) (lf 1387137825643986964) (lf 14832853147) (lf 3195139)) (node (lf 118209782161559) (lf 8523341883) (lf 140202833862871) (lf 3391797)) (node (lf 10773132750418941878276) (lf 963883583378350214) (lf 1071983720075411622) (lf 3490145)) (node (lf 12483674284) (lf 16040714383) (lf 140754200363192) (lf 125353990062096)))) (node (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (lf 7449485359) (lf 5704933395) (lf 1711436586065690716)) (node (node (lf 113809185431687) (lf 139652339056726) (lf 113809185431687) (lf 113809185431687)) (lf 101717107859607) (lf 68725718556701) (lf 3326223)) (node (lf 101165808427158) (lf 21475344432) (lf 123709890896033) (lf 3195205)) (node (lf 56628540153895) (lf 647245) (lf 139104127590605) (lf 3244397))) (node (node (node (lf 11208302727) (lf 126455112319016) (lf 11208302727) (lf 11208302727)) (lf 26941189333009) (lf 12544200348022960848916) (lf 69827243532351)) (node (node (lf 12013723795) (lf 2031736) (lf 12013723795) (lf 12013723795)) (lf 136901614280857) (lf 139103053717709) (lf 3359007)) (node (lf 1279072873654468620) (lf 117111478853765) (lf 1603340847750594596) (lf 3260747)) (node (lf 819750800968704134) (lf 14027432133) (lf 139654017630414) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 116560447045686) (lf 40133852209157) (lf 40133852209157)) (lf 3959840787) (lf 122060220809414) (lf 1153061708313116862)) (node (lf 46732801155093) (lf 103915996946589) (lf 6510338127) (lf 3506473)) (node (lf 123705863905425) (lf 56630687883271) (lf 1612349146651181094) (lf 3473751)) (node (lf 128104447385737) (lf 6375989319) (lf 137454121795762) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 138551887888456) (lf 110511187370117) (lf 110511187370117)) (lf 846777897163571364) (lf 9224371956933029675162) (lf 3293443)) (node (lf 963853893275631750) (lf 516143) (lf 1008928926708973774) (lf 3522869)) (node (lf 95119098552453) (lf 40136939708425) (lf 136904835915977) (lf 3228003)) (node (lf 7315267629) (lf 53331750412305) (lf 8389615675) (lf 92369177608216))))) (node (node (node (node (node (lf 141838207991812) (lf 123155503644696) (lf 141838207991812) (lf 141838207991812)) (lf 15906250925) (lf 123709085573321) (lf 17114833147)) (node (node (lf 6198790635083801870468) (lf 126458065109076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1499191) (lf 68725718605909) (lf 3482023)) (node (lf 153933305774088) (lf 4228309039) (lf 1843297) (lf 3506487)) (node (lf 125906229502117) (lf 1477224663142154248) (lf 128108474212521) (lf 3457381))) (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 14698586323) (lf 139105067180253)) (node (node (lf 6493974569610265067656) (lf 138553498501216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 828762948696850582) (lf 139103322218715) (lf 3227925)) (node (lf 3959660571) (lf 55531042054213) (lf 1153045214564843680) (lf 3227975)) (node (lf 10847144907794660253702) (lf 1794255) (lf 138554371571884) (lf 3285391))) (node (node (node (lf 11208417415) (lf 100067638165556) (lf 11208417415) (lf 11208417415)) (lf 3288670225) (lf 14295908548) (lf 1720444884026638398)) (node (node (lf 15944596496403) (lf 139654889193596) (lf 15944596496403) (lf 15944596496403)) (lf 1531963) (lf 8265136760400524181660) (lf 3227941)) (node (lf 121508719763613) (lf 125908377182341) (lf 128108474179749) (lf 3293521)) (node (lf 26940786663461) (lf 15906480325) (lf 1007667) (lf 3195259))) (node (node (node (lf 40134926082057) (lf 1490998) (lf 40134926082057) (lf 40134926082057)) (lf 12282388627) (lf 1794139) (lf 141304224751841)) (node (lf 83417800140907063963435012) (lf 1135011022429913260) (lf 69825364418639) (lf 3309867)) (node (lf 29140078370853) (lf 113812943986823) (lf 128108608413863) (lf 3277149)) (node (lf 8560118009301034107016) (lf 14966989007) (lf 3080313) (lf 83572547584016)))) (node (node (node (node (lf 9798992004) (lf 136349643374616) (lf 9798992004) (lf 9798992004)) (lf 12684992653) (lf 114912724066449) (lf 17114816699)) (node (node (lf 95117487743109) (lf 139652204838996) (lf 95117487743109) (lf 95117487743109)) (lf 170427993702438) (lf 68725987057749) (lf 3178761)) (node (lf 18790686728) (lf 140200551833775) (lf 193520556818524) (lf 3375425)) (node (lf 1026919682631073957) (lf 128106595131529) (lf 1049465172316979368) (lf 3408231))) (node (node (node (lf 882795696314450053) (lf 98967321215016) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819226791) (lf 14698569875) (lf 139104127525053)) (node (node (lf 7674638256168252850312) (lf 136354743648356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101717107974297) (lf 139103053766813) (lf 3424537)) (node (lf 120407060603027) (lf 55531042021381) (lf 194620404039779) (lf 3424585)) (node (lf 127005338443943) (lf 6241787981) (lf 61029808201775) (lf 3359091))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 97318457409704) (lf 52232641470535) (lf 141304358887647)) (node (lf 46731190509587) (lf 16845873339) (lf 53332690034775) (lf 3227943)) (node (lf 6375858203) (lf 1630279) (lf 1044961022799544484) (lf 3424597)) (node (lf 10920688686960707141640) (lf 15906480269) (lf 1666398938913718322) (lf 3375485))) (node (node (node (lf 110510650499207) (lf 116561655005256) (lf 110510650499207) (lf 110510650499207)) (lf 29140480991253) (lf 8255168603) (lf 141304157634784)) (node (lf 118207768879251) (lf 1564735) (lf 123710025195735) (lf 3244337)) (node (lf 55528088969221) (lf 127008023109831) (lf 1071984270166999206) (lf 3375457)) (node (lf 1433773) (lf 13893165199) (lf 140754200363192) (lf 109960827043856)))) (node (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 1728595) (lf 1711436586065690716)) (node (node (lf 918828892453732493) (lf 1753174) (lf 918828892453732493) (lf 918828892453732493)) (lf 101717107957911) (lf 68725987057693) (lf 3293453)) (node (lf 101715094462601) (lf 21475344432) (lf 141302345490653) (lf 3522881)) (node (lf 25841275035655) (lf 1044945627757707400) (lf 68726792233005) (lf 3539303))) (node (node (node (lf 2617368583) (lf 117659019165736) (lf 2617368583) (lf 2617368583)) (lf 16040452239) (lf 1531274456545771588) (lf 1139548160517701820)) (node (node (lf 3422724115) (lf 136354877866086) (lf 3422724115) (lf 3422724115)) (lf 136901614297241) (lf 139103322218701) (lf 3326235)) (node (lf 1286173) (lf 117111747322053) (lf 59930162520101) (lf 3162443)) (node (lf 127005875364007) (lf 7315497029) (lf 140203773452463) (lf 3375481))) (node (node (node (lf 40133852209159) (lf 138550545711156) (lf 40133852209159) (lf 40133852209159)) (lf 3557187603) (lf 188022797295686) (lf 1153061709118554334)) (node (lf 46731190542357) (lf 103916399665309) (lf 69825498701911) (lf 3408169)) (node (lf 88521223381137) (lf 47833655336967) (lf 56631493189671) (lf 3359063)) (node (lf 1333091880732491784) (lf 6376005711) (lf 1859795) (lf 3506557))) (node (node (node (lf 84122371432581) (lf 126457259802696) (lf 84122371432581) (lf 84122371432581)) (lf 169328347742228) (lf 16846151899) (lf 3227907)) (node (lf 118209782145171) (lf 4228309039) (lf 140202833862863) (lf 3424565)) (node (lf 10773348923201055662084) (lf 1035941177416278150) (lf 136904835916005) (lf 3514795)) (node (lf 1417261) (lf 8781650092566125265038) (lf 2056315) (lf 1179664)))) (node (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 6107619411) (lf 208915598770268)) (node (node (lf 113811198713999) (lf 125359358771296) (lf 113811198713999) (lf 113811198713999)) (lf 100617327796375) (lf 68725718491165) (lf 3358995)) (node (lf 101165338640520) (lf 2621488) (lf 141302345474209) (lf 3227973)) (node (lf 56627600613383) (lf 745551) (lf 139104127590573) (lf 3309933))) (node (node (node (lf 13355786375) (lf 1376296) (lf 13355786375) (lf 13355786375)) (lf 3288719377) (lf 1531274456545656852) (lf 69826438225983)) (node (node (lf 14161207443) (lf 2064508) (lf 14161207443) (lf 14161207443)) (lf 136901614182553) (lf 121510330736797) (lf 3440927)) (node (lf 1279072873654419468) (lf 125907571875973) (lf 1603336999258325028) (lf 3293515)) (node (lf 1035927981531660455) (lf 14832771277) (lf 131407076245678) (lf 3473785))) (node (node (node (lf 40134925950981) (lf 117659958689846) (lf 40134925950981) (lf 40134925950981)) (lf 12282405043) (lf 122060220809366) (lf 1148555359906676926)) (node (lf 29139004465157) (lf 139100905971885) (lf 8523620447) (lf 3522857)) (node (lf 88521156264080) (lf 12027664488512367419398) (lf 1612345298024710182) (lf 3490135)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 2039929) (lf 3408255))) (node (node (node (lf 110512261111941) (lf 139651399532616) (lf 110512261111941) (lf 110512261111941)) (lf 103366442524850) (lf 1810525) (lf 3326211)) (node (lf 963870386017198226) (lf 8523341871) (lf 1144037465621479638) (lf 3359031)) (node (lf 125905692598437) (lf 44535120453641) (lf 136904835915945) (lf 3309923)) (node (lf 7315234853) (lf 53331750395977) (lf 8523833435) (lf 98966247473176))))) (node (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 114912858284177) (lf 16980599003)) (node (node (lf 7379454317793297612932) (lf 1736788) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 34638307680295) (lf 51133398294557) (lf 3514795)) (node (lf 153933305774088) (lf 69823216672815) (lf 53332690051153) (lf 3522871)) (node (lf 125905692565637) (lf 1477224663142137864) (lf 136904835670185) (lf 3506533))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 14295916691) (lf 139105067180221)) (node (node (lf 7674566190327676371080) (lf 139653010145376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 855785096552431766) (lf 123709890977949) (lf 3277077)) (node (lf 6107144219) (lf 46734143692805) (lf 1153045214430625952) (lf 3342663)) (node (lf 10847144912193109417990) (lf 14631420108) (lf 1957999) (lf 3309935))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (lf 11215841098488869093392) (lf 120960574963908) (lf 14093884496544365527102)) (node (lf 29138736029715) (lf 11585104751532957909018) (lf 9298167940976811278492) (lf 3309861)) (node (lf 990879889489084556) (lf 954875284611965060) (lf 130307497435301) (lf 3342673)) (node (lf 22542605918217) (lf 13758931085) (lf 811091) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 136351656640566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12550824083) (lf 6376104027) (lf 141304291885304)) (node (lf 83418980732527781374738436) (lf 1135011022429913244) (lf 6376054863) (lf 3326251)) (node (lf 55528357437477) (lf 127008023060679) (lf 127008828350631) (lf 3293533)) (node (lf 385069) (lf 16040730831) (lf 3080313) (lf 85771570872336)))) (node (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 123709085556881) (lf 1144052860663316666)) (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 170428463505446) (lf 53332555767837) (lf 3211529)) (node (lf 153933305774088) (lf 105015844192430) (lf 1585320401457348688) (lf 3408193)) (node (lf 1026915284316102788) (lf 1044949476249747652) (lf 1941613) (lf 3424615))) (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 981902380739747986) (lf 1153060609606910172)) (node (node (lf 7674638256168252833928) (lf 138553766936676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136901614297269) (lf 123709890928845) (lf 3473689)) (node (lf 102265051635858) (lf 11953868503918762827780) (lf 15504023779) (lf 3457353)) (node (lf 100616656707719) (lf 7315529805) (lf 1648378493358686254) (lf 3391859))) (node (node (node (lf 13745036271623) (lf 126455917625396) (lf 13745036271623) (lf 13745036271623)) (lf 1466419) (lf 1540282755446358086) (lf 141304358756543)) (node (lf 46732801122323) (lf 12550824091) (lf 69825498701915) (lf 3309863)) (node (lf 157236471218190) (lf 47834058006599) (lf 1062975421309026468) (lf 3473749)) (node (lf 1333091880732508196) (lf 8707854109071898083468) (lf 2056419) (lf 3391869))) (node (node (node (lf 92919001325703) (lf 117661166649416) (lf 92919001325703) (lf 92919001325703)) (lf 169328347856932) (lf 14967087323) (lf 3162371)) (node (lf 100615582834823) (lf 4228341815) (lf 140202833862875) (lf 3326257)) (node (lf 55528894341157) (lf 127007486173319) (lf 1044962122311188646) (lf 3408225)) (node (lf 1532077) (lf 16040845519) (lf 17181909176) (lf 116557896908816)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 5839167571) (lf 208915598884972)) (node (node (lf 918828892453707908) (lf 136353804124246) (lf 918828892453707908) (lf 918828892453707908)) (lf 105015777091751) (lf 68725718556749) (lf 3326221)) (node (lf 828750302635278472) (lf 2621502) (lf 141302345490641) (lf 3547567)) (node (lf 56628003282983) (lf 1044949476249747592) (lf 1639370194458083372) (lf 3178861))) (node (node (node (lf 4765048839) (lf 123156577386536) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 1531274456545771540) (lf 1153060608667254972)) (node (node (lf 10109185075051814354963) (lf 138553901154406) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 101716973658265) (lf 123709890863261) (lf 3490077)) (node (lf 51129237069845) (lf 125907840344261) (lf 59930162274341) (lf 3195211)) (node (lf 127005338427527) (lf 7315628109) (lf 131407143362735) (lf 3408249))) (node (node (node (lf 40134925950983) (lf 139650057355316) (lf 40134925950983) (lf 40134925950983)) (lf 3959873587) (lf 122609976631495) (lf 1153061709118554302)) (node (lf 29138736029701) (lf 139100906021045) (lf 6510338135) (lf 3424553)) (node (lf 123705863938201) (lf 56629748359175) (lf 61029808136231) (lf 3408215)) (node (lf 101716168335525) (lf 7449747535) (lf 1859763) (lf 3539325))) (node (node (node (lf 110510650499205) (lf 1638472) (lf 110510650499205) (lf 110510650499205)) (lf 101716973740197) (lf 14698569883) (lf 3252619)) (node (lf 118209782145159) (lf 516151) (lf 140202699612375) (lf 3473717)) (node (lf 10773348927599370608644) (lf 1035945575865442438) (lf 128108608659657) (lf 3539297)) (node (lf 3288703013) (lf 1712209) (lf 8523849851) (lf 136349106503696)))) (node (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 5839151123) (lf 141304224768237)) (node (node (lf 113261375774854) (lf 126458870415456) (lf 113261375774854) (lf 113261375774854)) (lf 105015642742935) (lf 105181121531399715726917660) (lf 3391763)) (node (lf 828750302635278472) (lf 1613893) (lf 1153045214564942032) (lf 3293509)) (node (lf 56628540203047) (lf 181425459019852) (lf 130307497500845) (lf 3342701))) (node (node (node (lf 10134610055) (lf 136350717116456) (lf 10134610055) (lf 10134610055)) (lf 3288703017) (lf 121510330785989) (lf 1720444884832075870)) (node (node (lf 12013756563) (lf 2080894) (lf 12013756563) (lf 12013756563)) (lf 833265998702641304) (lf 139103053717661) (lf 3522847)) (node (lf 103914654638235) (lf 125908377247941) (lf 1603340847750348836) (lf 3342667)) (node (lf 1035923583082487942) (lf 15906513101) (lf 139654017433774) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 123157516910646) (lf 22541666230281) (lf 22541666230281)) (lf 12550840499) (lf 118211594469526) (lf 141304359002361)) (node (lf 46731190509573) (lf 139100905971869) (lf 69825364451415) (lf 3162411)) (node (lf 123156108116120) (lf 12027736546106405347334) (lf 1612349146650951718) (lf 3539287)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 3080313) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 101167217918116) (lf 53332555817045) (lf 3350935)) (node (lf 963870386017198214) (lf 1040447) (lf 1144037465621479630) (lf 3408183)) (node (lf 99517145063557) (lf 44535120437257) (lf 128108608430249) (lf 3375461)) (node (lf 7315234829) (lf 53331750395921) (lf 8523833403) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x113a463c2f7062d 0x134c22748c986a6 0x1eec3b848cb86b2 0x1434467c6ad119b) (w 0x60c16d828291a3 0x234e12e82a28307 0x190a46ac17f0505 0x236618488d78bee)) (q (w 0x10d246dc41708a1 0x190a46ec6150b86 0x15fc1c948df8b86 0x1c403d800c8727) (w 0x238e3e8878091c3 0x2396345875508a9 0x135c473c10d0d52 0x23ae26b845491d3))) (q (q (w 0x944476c0db04e1 0x23c627c845a91df 0x1ca4479c7db0ea9 0x15742e4828c8e53) (w 0x1a1434387910e0a 0x66c22a875b0eba 0x1f6c37e48f586a6 0xa2c47cc6a911ef)) (q (w 0x23ee06d82510212 0x1dbc47ec7d10f9d 0x24062e8865491ff 0x51c0a582cb0265) (w 0x241647986a89207 0x1714145490788a2 0x1f7c38289098c86 0x1d643ae86830d0e)))) (q (q (q (w 0x24362e584509217 0x243e31785d10885 0x18ba488c2510515 0x105c21b49138c0a) (w 0x245e3ed87d8922b 0x13a430c86430f9a 0x105c22949198bee 0x247648584509237)) (q (w 0x118248fc41709d2 0x412490c4f106c2 0xcec222492381aa 0x249e0698270924b) (w 0x197c48949298b96 0x24b629585589257 0x178c3ec87db0f69 0x24c62c385f2925f))) (q (q (w 0x24ce3aa87db0e91 0x1cda49ac7d10e1d 0x181431949378f8e 0x24ee3ed876c9273) (w 0x24fe288893d8fb2 0x17324a0c9330871 0x18ca3d6c68b0f5a 0x250e330860505ba)) (q (w 0x1bd24a2c65f0bd5 0xda402549478f76 0x1e443d5875a9293 0x253647b86f09297) (w 0x1d2a4a7c5c70a79 0x254e3b789518fa2 0x200440385811019 0x255e2c2854892ab))))) (q (q (q (q (w 0x15ba49dc93b0ea9 0x1dd43b9495986ce 0x1bca4aec71312b7 0x2586189895f926a) (w 0x1d324b1c36708bd 0x170c31f49658f76 0x11024b4c44f12cf 0x1814318496b866a)) (q (w 0x25be1b4846092db 0x1c324b8c2f90c85 0x198449c49738fb6 0x25de47b870c92eb) (w 0x25e6388894704e9 0x5e40f9497b8626 0x25fe19a844892fb 0x17c24c0c6fd0511))) (q (q (w 0x1a1c35b49838b0e 0x178c34387be8d6f 0x1dac39e47738ee6 0x26160f5839f0dca) (w 0x324c3c26104f9 0x5e4141498986d2 0x7ac33f86e69317 0x1bcc3e887b68dcf)) (q (w 0x263e2118442931b 0x14f24c8c8df089d 0xb7c31949938b92 0x265e25f8442932b) (w 0x266625584bd074d 0x266e41682b11089 0x266c15b82ad105d 0xe541dd83969337)))) (q (q (q (w 0x267e10081f2933b 0x1be24d0c7d10de5 0x26963a889a38eea 0x26a621c89a784e6) (w 0x26ae3c287ab0e9d 0x144a4d6c53d0872 0x12f422449af92a6 0x324d9c3351363)) (q (w 0xb7c13e49b584ca 0x26e618581f2936f 0xc6c4b9c9730fb1 0x26be4d7843c9377) (w 0x17b24dec7750ea1 0xae42f649bf8cbe 0x1c443dd87b89383 0xc6c4e2c5e11387))) (q (q (w 0x27264a887b6938f 0x4624b7c4ed12dd 0x1f6c3c549cb82ae 0x27362fe86428f17) (w 0x11ea4e7c5d90549 0x12b41d349d18c0e 0x27562e5843893a7 0x78a372c6e503d5)) (q (w 0x26524ebc57f0366 0xf0c1d349d98972 0x11ea4eec46f13b7 0x177a096c42d025a) (w 0x237c22849df9392 0x3c4076800c93c3 0x279624a813c93c7 0x324dbc25d136d)))))) (q (q (q (q (q (w 0x21ac4f3c0ef01d6 0x27ae4bb831693d3 0x27b634586fd0519 0x110a4a3c9470fa5) (w 0x1eec3e949ef9332 0x27ce4a3861893e3 0x8c14049f584ea 0x12ec1de82e90732)) (q (w 0xe9c00683350892 0x27de2ec8425084e 0x9844fcc4710bb5 0xcec19a800d074e) (w 0x27de4fb84450886 0x27bc21289b3074d 0x27f632e866893f7 0x277622289dd0885))) (q (q (w 0x7c423a864b0c1d 0x1a2c37e828e8c97 0xbe44ffc31b0e1a 0x280e17c82889403) (w 0xa22502c70d062d 0x282617c8a0793d6 0xc5c49ac9350f9d 0x28363e886d49417)) (q (w 0x1eec3884a0f8de6 0xf142d24a118dae 0x176c31084429427 0x285e19c854c942b) (w 0x27da50cc425074d 0x6ec0f681f113f6 0x27ce4f9826e93ef 0x17c415c82af13ed)))) (q (q (q (w 0x286e2e5827093ef 0x1e8250ec293057d 0x24de2d7839f126e 0x108c4f74a1f85fa) (w 0x2642510c04906e6 0x1a0c34387df0eba 0x135414487010e0a 0x1eec3ac499185f2)) (q (w 0x113c512c7df1447 0x26442e285cb12e2 0x1eec396499189aa 0x14441c2872d8ee2) (w 0x28a63028654944f 0x1f7c380c7bb0e01 0x28b632182891457 0x19d23f2c0630fc9))) (q (q (w 0x143718a2f8f66 0x153410585a49463 0xb740f94a338a92 0x28bc39c4a3585ae) (w 0x1862517c39f000a 0x25f413f4a3791fe 0x28ee1a28a329473 0x1ce251ec25104dd)) (q (w 0x97413f4a3f8f66 0x290e26a844e9483 0x7ca4c0c68b1301 0x166c2a44a4584be) (w 0x292617c831a948f 0xa22525c59b0a95 0xb840f94a4d84a2 0x13044e94a4f85b2))))) (q (q (q (q (w 0x29460b5853c93a7 0x1444529c93d0c85 0x19f252ac2ff09ba 0x984061467d8cfe) (w 0x1a4c3e187348cff 0x8145094a57873e 0x6042a581e50a9a 0x171c29c4a598572)) (q (w 0x1a043a58781086a 0x296e13185da8f03 0x1c1452ec7750eb9 0x29863b6850c94bf) (w 0x1d542274a63891a 0x105c5318a658d16 0x287613b8a1c94c7 0x2982533c26303e5))) (q (q (w 0x113c534c7550d16 0x29b62fb861494d7 0x176a537c2f91499 0x38421b4a718c0e) (w 0x257418b4a73891e 0x143253bc50d14eb 0x105c2274a7992a6 0x29f62b285ea94f7)) (q (w 0xc5a53fca0b0c31 0x2a0e1388a8192be 0x225251bca370a19 0x29a44754a8591d6) (w 0x8940ec81ba94d3 0x2a1e30681f283b3 0x2822544c9350c2d 0x297c1464a8b84a2)))) (q (q (q (w 0x2a3e03288e8951b 0x1d545424a91905a 0x20f2549c70d0d16 0x23f43554a95951e) (w 0x1dd43984a978c3a 0x1ace34486b28e63 0x205254cc3250869 0xae4428481581aa)) (q (w 0x25964b287d29537 0x2a7630c85c3086d 0x1a0c34387d30ea2 0x1237ac6f50df2) (w 0x10da33ac6770cea 0x1f4c2e586830e9a 0x19de37a861904e2 0x290a341c6ab021d))) (q (q (w 0x1d3620b84371266 0x10f40e88a0d0e95 0x172c21b4751864a 0x2346468810e941b) (w 0x153254fc2af10a1 0x1432509c54b1426 0x13545314aa189ba 0x2a8e1b3887694c7)) (q (w 0x62a552c05f0219 0x1941c14aa78056 0x2aae06d86769553 0x2162556c6e70f51) (w 0x1852557c861064a 0x8dc18d4ab1876a 0x2ad612e827a9567 0x144c36bc8cd0dad))))))) (q (q (q (q (q (q (w 0x2ade20081d3119b 0x1c1a36ec6890db9 0x98400647078d12 0x184428286689573) (w 0x1bea55dc63914fa 0x28c40f546898d12 0x941e283468df7 0x60452c854b0a9a)) (q (w 0x296615785f09463 0x183c0f88abd8376 0x10ac13083a30bb6 0x152c015800d068e) (w 0x290255fc0490a92 0x1cb42894ac1855e 0x100446681cc9587 0x21dc03287f5048a))) (q (q (w 0x894054883d039b 0x18340f988cd845e 0xeec1e385db157e 0xd1c043842b04c2) (w 0x58c0c08185001a 0x6442a4854b0056 0xefc4664abf8092 0x18342d281f3079a)) (q (w 0x9842ed88bf0322 0x62400680870856 0x18440248163030a 0x6ec0f685a4919b) (w 0x23342a683c51582 0x18440248abf1462 0x1bd637a8270919b 0x2aac06d8a318b8a)))) (q (q (q (w 0x214455fc48d1557 0x159c2b28abb119a 0x12341b384311016 0x1234555880a919b) (w 0x1b8e37181ea9577 0x1a04562c6ab0211 0xc9421e8ac78e96 0xd9c43b848d1156)) (q (w 0x2b2e2e085389593 0x202a39cc739073d 0x7ca564c8cd1592 0x2ae2566c2db05aa) (w 0x2ae6141827d02fe 0x2092567c9350c39 0xb3451c4ad1959a 0x2b4455c4a398ba6))) (q (q (w 0x2ae602481ad0572 0x1f3c21a85c30c31 0x20f23a5c6810e96 0x1abc0864ad180ca) (w 0x2b4e39786858d0a 0x19445583251552 0x144c396838095ab 0x21dc56a883c8e5b)) (q (w 0x3541b3834d1572 0x233455d8ac910a2 0x197c45e48cd9016 0x17ac55dc8bf1573) (w 0x2b560f7830e9593 0x1aaa564c5651591 0x287256bc6f30fa2 0x3543a84a1d83ae))))) (q (q (q (q (w 0x22ac41e882500ca 0x81c0c6475193a6 0x1b740e8418d84f2 0x117256ccaa90e66) (w 0x18e4282829b09fe 0x2b6e1b688cd1592 0xeec1e380870151 0x1cc41c04add8056)) (q (w 0x7441fb86db064a 0x22ac01180270152 0x1fd456e8549031e 0x1944328a01048a) (w 0x20f41a6816310ee 0x6ec0f6822f044a 0x176c30383a715b6 0xdb42b385650092))) (q (q (w 0x75c50e88cd1592 0x1b6e405819106ce 0x2092500c0d51031 0x1d4443b4adb81aa) (w 0x15240c6863508fa 0x1744215800d0056 0x159c2b280490db6 0xd9c0b181d706da)) (q (w 0x1b520c6c1911016 0xc940e8853f11c6 0x21dc41e88ab00ca 0x176c21483a70b36) (w 0x28740c6858f0c3e 0xd9c2b3819103ae 0x29f40b1880b06da 0x75e0118086831b)))) (q (q (q (w 0x2b6236dc20704f9 0x1d4603288ab064a 0x6362b2818d0be1 0x219250ec0db04e5) (w 0x6c4545c1911516 0x2b6642888cd1592 0x2b6456ec2b90be1 0x1eac3974ad98aca)) (q (w 0x205606d88148e5f 0x84a05fc0bf04d1 0x27c0544213811e 0x280c2e2897095bf) (w 0x2ad23ecc6fd0fb2 0x1c4418d4ae1855e 0x43c467851295c7 0x2b9e15788d295cb))) (q (q (w 0x1d42574c59d0a95 0x21443a8c8ab02d6 0xabc1d38a4b107a 0x292e1a684290be2) (w 0x176c30f854b0ea1 0xabc149883d10a2 0x292c0c885eb0be2 0x159c2b28191069a)) (q (w 0x1714321475186da 0x432575ca031497 0x23e40864aed8d52 0xbe40328aef851e) (w 0x644432883d15e3 0x23345648aa30ea2 0x636405818d15b2 0x123a8c9510d55)))))) (q (q (q (q (q (w 0xa3a337c6710cde 0x63445e46718612 0xbdc147418d919a 0x1d743438705119b) (w 0x6441a6886908a6 0x2b344144aa3882e 0x9f2564c0d504fa 0x9741578ad9959a)) (q (w 0x2bd63a68aba95e7 0x2bd257bc0bd0bb5 0x2b245798829091e 0x6d4157825d0bda) (w 0x22644058565069a 0x63444c8aa3031a 0x114c47986f09547 0x2bce3d586d89593))) (q (q (w 0x1aa40844af58d5e 0x114a57cc7550d16 0x2bee20b8109120a 0x2a8c42a80db069a) (w 0x2a8e405818d1132 0x114a57ec48f0a19 0x1a2450e4a8d951a 0x2bfe26b8a68943b)) (q (w 0x10da580c34d091a 0x2c0444a4b03958e 0x2aea551c18d1546 0x2be45214b018c22) (w 0x36c1a684171602 0x1ab63dd86ac960b 0x2c1444a4b078e22 0xabc4db8824960b)))) (q (q (q (w 0x1c1446688649613 0x2c24475875d0d0e 0x2c144288191069a 0x1a1e405818d1546) (w 0x2bfa551c4171605 0x22541a68687091e 0x181432b418d831a 0x123c53c8a728d0f)) (q (w 0x15940c685ea94f3 0x2bfe1b68894831b 0x8842d782f31559 0x21da556c63f0c86) (w 0x34c4124a95952a 0x2c26128828c960b 0x432585c18d110d 0x11f42214b0d809a))) (q (q (w 0x12ec25483a6961f 0x2c4e211845c9623 0x15942f8829b112a 0x2a561a68a94962b) (w 0x2c5444a84571429 0x29f45858567152a 0x17c414981b11016 0x25ac1d344578aca)) (q (w 0x28562ed86070c42 0x112258ac3f70731 0x286450a4b178976 0x285250ccb17142b) (w 0x115c1b18a19066a 0x159c2b285f10526 0x281222bca7d1616 0x1f6617c87d90d16))))) (q (q (q (q (w 0x219250ac2ff062d 0x115c0c884dd0fb2 0x115e53e86111576 0x1594024836313ed) (w 0x109c00649f78ace 0x2b762b28adc9433 0x114c58bc5cb0519 0x2c6e56e883c9633)) (q (w 0x27f258ec3450a99 0x1d5458c49fd8ba6 0x19443b46fd8dfa 0x1aa458fc10d1633) (w 0xd3444a86fd0d16 0x27dc58d880b0322 0x2164547885c9643 0x2c6c405834d1642))) (q (q (w 0xba2547c9f7036a 0x2a3c1b6842313de 0x2a3e0f881ed08ae 0x176c590c26101f1) (w 0x11741e183a708e2 0x108c4ee8443088a 0x6d4024856706da 0x2c8e015800c8acf)) (q (w 0x11242ec84270502 0x2c9654780490886 0x73405681430151 0x27f4140816303ae) (w 0x2c9423e84c70bd6 0x202c2b485650322 0x2c6c282845715ba 0x2a3c112822d045e)))) (q (q (q (w 0xfa41f183a50742 0x1244fb856706e6 0x15940248add157a 0x83c16682e88287) (w 0x17dc17c8a7e839b 0x6340a1888683af 0x63606b810e8287 0xdca2b3c9eb1499)) (q (w 0x2aa4fbc04913f6 0x171430c49fb811e 0x1f3c547c27113fb 0xc5a340c6810de6) (w 0xd9c51047cf8e1e 0x1bf457f49f793ee 0xd3430c87cd0d16 0x28860f2883c8dfb))) (q (q (w 0x17442fa8b0f0df9 0x6442b382ed0cba 0x19a41f48b0b0ad2 0x2c2c22b850513ee) (w 0x1bc237ec82510ca 0x1bf4069827113da 0x202c43282510322 0x1ac44d182708dfb)) (q (w 0x1bf455d49a38212 0x24ec28846fd9516 0x93c1514a8b88aa 0x2b761a28448957b) (w 0x117257fc4571179 0x108c2f8829b13ba 0x1bf4585856506da 0x1d541a68a8493bb)))))))) (q (q (q (q (q (q (q (w 0x11f430c87cd0d16 0x2c2c2e885f50886 0xc5a345c9dd15fe 0x19a432e82ed1526) (w 0x15a41a6868b0a0a 0x115e1b683e908ae 0x1a2e41a84d51085 0x277621382650bb5)) (q (w 0x115c4248a91108d 0xdb40a1880b069a 0x1bf4428445786c6 0x29f40a184570362) (w 0x50e0a1885088af 0x1bf63ea86f9151d 0x211e3ba86b10211 0x202c06984950dfa))) (q (q (w 0x115c4fb88250286 0x144a0a1caff1616 0xaec428445792ba 0x15942f881431093) (w 0x27de2b285f092bb 0x17c2542c075014d 0x2a9c2a44a8f856a 0x2a4e21483a69523)) (q (w 0x1bd248fc309123d 0x2a0413746f581c2 0x2a9e17f86429503 0x176a57fc2bd0be1) (w 0x281a168c2d1059e 0x2a12503c25105ee 0xb2c1724a858116 0x2c2e041812085cb)))) (q (q (q (w 0x114a58dc2450639 0x281a592c29114be 0xad44324b278322 0x50e0a18b2713ee) (w 0x21444fbc2bb0be1 0x50e0a1895c964f 0x10ba4aec20705d1 0x7bc1754b29817a)) (q (w 0x253413842e785ce 0x1f4437f8b0885d7 0xabc2f646f38de6 0x2cb618f84489657) (w 0x1b62597c0d515f5 0x1b660e986858d0a 0x22fc598c6631141 0x111253ec14314fa))) (q (q (w 0x126c37a4b338846 0x2cd63ed877e8deb 0x14ea553c4e9154d 0x74a59bc2730b92) (w 0x171c2ac4b3980ca 0x35440b4b3b88a6 0x2cfe24d8436967b 0x2d060f681ef0621)) (q (w 0x15d45a1c52f0add 0x2400380fa968b 0x2d262da81f2968f 0xba25a5c9f10f05) (w 0x13c422d4b4d8592 0x2d4612e827c969f 0x2d4e21484ed08b5 0x2d5607a842b08bd))))) (q (q (q (q (w 0x10da5abc0f50019 0x1fb25acc8db1266 0x41a5adc06500be 0x1f1c38d4b5d8d66) (w 0x2d7e2c085f08e37 0x2d8602380490549 0x16fa5b1c4c90a3d 0x8240a54b6587d6)) (q (w 0x16a42d5898496cf 0x2dae2e3855c96d3 0x15b25b6c7290705 0x15ec2f84b6f8a5e) (w 0x2d8411681be96e3 0x3cc22f82a50546 0x484011827e96e7 0x2dde27488d896eb))) (q (q (w 0x17243ba87930ab9 0x1d762298b250eba 0x2c9625a840b0a4d 0x2de621d89650c35) (w 0x14ea3c1c7bb0f05 0x164c0b3861b1696 0x2df63ba878696f7 0x1e424d5c9ab0a71)) (q (w 0x129c29147918f56 0x1ec0904b7f89da 0x226427488c49703 0x14fc5a5861a9707) (w 0x117c2b282a4970b 0x1e125c4c0f3170f 0x15d42f847858f56 0x9f4164895c8f57)))) (q (q (q (w 0x6d4150495d84fe 0x1ee64f887b89717 0x17dc4f8c5df0c32 0x2e3e5b58452971b) (w 0x11545c8c8f30f69 0x11425c9c3530bbe 0x105c5cac5df1722 0x2e6651288da972f)) (q (w 0xe5a5cdc92f11ad 0x272421b4b9d810a 0x1140dd49c98bbe 0x2e86116829f173f) (w 0x2e8e44a835310ed 0x114c29e8b350ea9 0x2cd62958353064a 0x2dda4cfc227133d))) (q (q (w 0x15ba5bbc4e91732 0x175c13d4ba5807a 0x2ea62eb827e974f 0x125d5c3bf0a4d) (w 0x13cc230467d8cfa 0x2ebe102854e975b 0xa925d8c063070d 0xd4c3ae4bb38372)) (q (w 0x223444d887d082e 0xb241884bb590d6 0x246617f8918976f 0xba24dcc30d1371) (w 0x62413f4bb983e2 0x2ef609b81509777 0x1d2435e8439086a 0x1d543ac87db0f76)))))) (q (q (q (q (q (w 0x1af620b832508a2 0x195c3aac2310541 0xa923acc605061a 0x2efe12e88d3045a) (w 0x156a5e0c9730c89 0x2efc5db4bc38a56 0x277c59f4bb791a6 0xe5a5e3c417178b)) (q (w 0x1b6c13f4bc986d6 0x2f2e279845c8db7 0x2f3600480070201 0x24625e7c2450fe9) (w 0x14740904bd18936 0x1c5638b871497a7 0x234a5eac2ed0541 0x14ac2ae4bd79372))) (q (q (w 0x11425edc35317b3 0x17dc2748aa7144a 0x9745db827c97bb 0x2f7e2fb8618976f) (w 0x1d6612e87591469 0x1ac25f0c339031d 0x2c07e4b7d96fa 0x1af440340fd81fe)) (q (w 0x11415040ff8ff2 0x1e3e3dd878e97c7 0x2cfa3ddc4cb0a45 0x174c32b4be581c2) (w 0x2d6620b8b5897cf 0x1afa5f4c0250889 0x17dc32046bf8e2e 0x2fb62fb8aa697d7)))) (q (q (q (w 0xcc41cf8a3f0e39 0x2fbe2e7854e947f 0x2fc64128b3f1179 0x2fce43d8325115d) (w 0x40612e82610201 0x63a5fac4e911ad 0x2fa5fbc0270412 0x189c0e640bf859e)) (q (w 0xb3e03989d6839b 0x2a124ebc2af16a1 0xacc4c14a8582aa 0x19ee33d800496a3) (w 0x12339c6730009 0x1a7405b40058cf2 0x2de34f80b68cf3 0x7aa34ec6df03d5))) (q (q (w 0x1c2416341eb8dc2 0x1a7e39a839e858f 0xe7a36fc737073d 0x1cf41cf46e18e76) (w 0xe7e39f839e8e13 0x14b239ac77b0a59 0x1df429647378ef2 0x1cee3d785cc8a5b)) (q (w 0x180a2e6c7b10b99 0x1f14301473d8f96 0x180e3e486028e7f 0x19e235dc7db0d75) (w 0x1f6c16346798fb6 0x2de3e880b6858f 0x1ac239dc7d10e75 0x1c5c35c46b18eea))))) (q (q (q (q (w 0x1a763e1869c8d73 0x1a8a34fc7c30d3d 0x1f1c36146a38f8e 0x1c5e3e387988d87) (w 0x7aa339c7c70ce5 0x1f1c36f41eb8f8e 0x1cde3e387368dbf 0x1a4239fc7c70e7d)) (q (w 0x1ecc35246918f66 0x1b163d986c48d4b 0x1c72366c7b30d99 0x1ecc392471d8f66) (w 0x1cd63d987348e4b 0x1b82002c7a50009 0x1dac34a46e18f4a 0x1a663b586988d2b))) (q (q (w 0x1d1238fc76b0e3d 0x1dac3b347458ed6 0x19ee3b5867a8ecf 0x1a6a384c76b0e11) (w 0x1c2c364469b8e16 0x1ad638586b48d93 0x1a5a368c70b0da1 0x1c2c37746978e16)) (q (w 0x1c2e0b58b368ddf 0x9ba3b5c9c50639 0x323bac16b1326 0x11243bcc4270676) (w 0x1bea3bdc4b10886 0x5a43bec25504a6 0x63a3ccc27504e2 0x1e9613f86db0046)))) (q (q (q (w 0x1dd64d088e30ee9 0x15ba3d7c2f70515 0x1c1c14547b18362 0xa823e1c7e30f67) (w 0x13d41d347c592ba 0x18ca3e4c4ef0f8f 0x1f462d187cb841e 0x11243edc3c50ba2)) (q (w 0x2cde258890f0886 0x183436d82e904f9 0x26341384bf98ba6 0x2ff61288bfb8bc2) (w 0x2ffe0c0826104fd 0xc5a600c9b90545 0xbfc4e1c5e31386 0x301607782a29807))) (q (q (w 0x14f40fd83b51309 0x8cc1874c078a76 0x30263028a290cb2 0x107c605c3550ce9) (w 0x1c22606c45108aa 0x21f2607c4e709c2 0x21aa608c8b1064a 0x1eba609c2ff05ee)) (q (w 0x305e4328c1584a2 0x27144634c1990a2 0x306e077800c938b 0x97460ec17f04fd) (w 0x1f463e8862e983f 0x2162610ca190885 0xf143e84c2385ee 0x48c33c4c258882))))))) (q (q (q (q (q (q (w 0xbac488467984aa 0x309e17b82eb84a2 0x111a614c90b11b5 0x17fc4b84c2b863e) (w 0x30be38c832e985b 0x30c61418bf70295 0x30ce20d8419145d 0x30d608787510879)) (q (w 0xe1a61bc48f01aa 0x58c29e4ac39586 0x30e621a85c70506 0x30e261dc20b0b45) (w 0x9c261cc95111c6 0x30f64d0895113aa 0x1bea33bca310ced 0x1962518c197033a))) (q (q (w 0x133c4e64c3f8c0a 0x31062e8845e939b 0x2f0a621c0d1021d 0x13442864c458336) (w 0x312612b86fa988f 0x422625c47f073d 0x14c33e4c4d8192 0x313e626810d00b2)) (q (w 0x133c4e6893d0a19 0x964145493d88fe 0x314e23f843498a3 0x11fc62ac4cf0a19) (w 0x316623f8c4698af 0x10da62dc3c90b45 0x1db44a8891711be 0xe9a62ec50d0ede)))) (q (q (q (w 0x172c1454c5f89ee 0x254447b843718c3 0x318e08486ab0d52 0x3152002c0050d4d) (w 0xac1a446a78906 0x14ac0cd855c98ab 0xc2426e864498cb 0x31a617b831a98cf)) (q (w 0x18ca635c3650721 0xd844784c6d8792 0x31c625d896a98df 0xe1a639c0c50cf5) (w 0xa3263ac065064a 0x1dc0574c778332 0x11f421b4c798116 0x31f6029810c98f7))) (q (q (w 0x242263fc0650219 0x1db43838909922e 0x12342894c818eee 0x32162fd86189907) (w 0x1902643c0f716ad 0x1d0a644c2190436 0x9741614c8b8dbe 0x31f2161c2830502)) (q (w 0x322c2014c8d8d66 0x1a7c3cb85989917 0x32460fd83af191f 0x323a649c05903a1) (w 0x7c29f4c9583f6 0x32661b3845a992f 0x1c8264dc1fb0b31 0x327600f832f0cfa))))) (q (q (q (q (w 0x322a64fc9971055 0x32861bc83d509a2 0x14fc0e5c1cb0219 0x1acc65083ab075e) (w 0x179c3db88e30f82 0x256c2868513048a 0x2c7a650c5e70f7e 0x328e2f387c10d66)) (q (w 0x17242ae4ca19942 0x16441958780994b 0x32a62688984994f 0x2f0a002c00501d1) (w 0x43a655c21b042e 0x1ef2656c05901b2 0x179429d8caf8f0a 0xcac6194cb18a56))) (q (q (w 0x1562659c437087a 0x1f0265ac3db07be 0x17940868cb78d66 0x1bb633a86ec9973) (w 0x325a65dc52b0a71 0x72c6494c9782da 0x1ce2649c7970cde 0xedc29f4cbd87f2)) (q (w 0x3142504cbf8766 0x19d43b28cc18192 0x18ca661c7390dc2 0x3252662c2810ba6) (w 0x1b9c3cf4cc7876e 0x120c0744cc99936 0x17fc32140e988fe 0x10cc64e4ccb85e6)))) (q (q (q (w 0x119c6618108999b 0x33461db8538999f 0x1282669ccb70bcd 0xcbc062871d0ec6) (w 0x15aa3b1c433199a 0x3a436f4ccd86ce 0x3a620187430d46 0xc5a351c423088d)) (q (w 0x1acc0e54cd585e2 0x333a0e5c5e70f82 0x326c29f4ccf997e 0x1d0c38d8717065e) (w 0x144407484030192 0x32343df895b199e 0x4243db88e3197e 0x1acc086805900ca))) (q (q (w 0x3302074c5e70f82 0x326c3ce8c930ece 0x3a41ce87630a7e 0x42403280590392) (w 0x323436e86b3021a 0x1edc4718cbf0f82 0x72c13582450bce 0xbbc18b40e99942)) (q (w 0xe762c7862e8397 0x18fa38bc5930a7d 0x1c6e26c851107ae 0x1d0e30985350f59) (w 0x14423b1cacb0c2d 0xf640a7476787b2 0x33544c284db0a22 0x42402c80050166)))))) (q (q (q (q (q (w 0x1204248826b021a 0x256c35f86b30e2a 0x323424684950f7e 0x8e411f85e70f82) (w 0xe1a059cca101d2 0x2cc45540e98802 0x53e00e81d08167 0x7521ecc1fb0c39)) (q (w 0x258a565c16d00b2 0xbec18d4c8d8846 0x328638a831c9927 0x74a059c0b30ed5) (w 0x2bd40ea4cc195e6 0x170438d4af5821e 0x335e3d185ae999f 0x22420186970e8d))) (q (q (w 0x17fc32043b18762 0x11141e184c68d2f 0x17943c887bc8e8f 0xeac1d788dc8f7b) (w 0x31f46268a2e91bb 0x165a66cccad18b2 0x1bea66dc7090f3a 0x33546568c7d189a)) (q (w 0x8fc11c87150d66 0x23741ea898499bb 0x144c2868c59190a 0x33743a987770fae) (w 0x3376246823f0472 0x12342868ca10eed 0x3386467810c99bf 0x8fc3724ce38a1a)))) (q (q (q (w 0xb7c1614ce58472 0x1c3448b864299cf 0x1ab4388831c99d3 0x28440e94cd999b2) (w 0x137451b4a118636 0x1c3c6344ceb8bee 0x144c1ea8cd9194e 0xda407b845e99db)) (q (w 0x33c638a831699df 0x2612674cce9062d 0x1c4418b4cf39996 0x2c1c0874cf58d5a) (w 0x2f065e0831a99ef 0x2422059c0b31175 0x2b4c1c3490991ee 0x1a643d385ae99f3))) (q (q (w 0x64c2e280990c8e 0x19c414580350336 0x1aec47b891702a6 0x16be184810d0d52) (w 0xeac30a8b4b0a71 0xf742ae46478b22 0x1a660cd852b188a 0x118264cc4231931)) (q (w 0x337466f4cfb869a 0x11141e1834899bf 0x33fe0048cfd8886 0x19c2505ca0b17bd) (w 0x1c54383831b0392 0x313c47c8c508393 0x23e639c839f0cea 0x2bcc0e881631581))))) (q (q (q (q (w 0xa840c8810d0d5e 0x3362627c2af04ba 0xff43898cd992b6 0x337c561831b09b6) (w 0x19d2680c48d19ba 0x340e63e8c4d195a 0x2e160b385931709 0x11120cac19503a5)) (q (w 0x1e524edc44313b6 0x125453f4d058e0e 0x2a2654483169a0f 0x342626c84cf0e11) (w 0x1aec3b8876702a5 0x1d9e08686a90d5a 0x1dc624780d518b9 0x16bc356824515c5))) (q (q (w 0x314a2d7c767021a 0x260436947678832 0x2bae48b8aea95c7 0x25b2629c2f715dd) (w 0x1ab40864d0b8cbe 0x22f2686c31b0e22 0x313a687c2af136e 0x20946878d0105da)) (q (w 0x22ac4328325186e 0x2c8c5604c378166 0x16345998b8701ee 0x219412e82af0be2) (w 0x70c443842319fe 0x2cc58c8877186e 0x30de32f8c3e970f 0x2c6417b8cf50219)))) (q (q (q (w 0x3546314b19970e 0x143424588f8970f 0x123428648f998ae 0x34061ff8512989f) (w 0x9fa687c4950a19 0x123c5c34d118ba6 0x43c4678510970f 0x118c2ea856e919f)) (q (w 0x34561b083a69a27 0xc6c389895b19d9 0x33b62468cdf19ba 0x263c19a84ab074d) (w 0x31bc4128423088a 0x327c3344d178846 0x327e21185051a2e 0x19a468bc9971049))) (q (q (w 0x14142118c9f0c72 0xbdc6768886993f 0x18e443288ab1576 0x14441eb8c6699db) (w 0x7243bb87e311f2 0x221c2d7805900a6 0x22fc432830909ba 0xabc64f8ced0393)) (q (w 0xa2a2d7c0b31632 0x171447cc70d11ee 0x33b66838c67862e 0x19342b84d199572) (w 0x346268dc3671932 0xabc4328d1985ee 0x242438688c69a3b 0x347e17b88bf09ba))))))))) (q (q (q (q (q (q (q (q (w 0x16bc1578d1d10ca 0x108c49245af8166 0x2c5618f8b149a3b 0x1182567cacf0639) (w 0x1b41cb4d2186ce 0xbe44844d2386d2 0x15ac11881ba9213 0xabc4324d258ade)) (q (w 0xe5c012838e9a4f 0x34ae1a5838e9a53 0x1112696cb550019 0x108c6778d2d0716) (w 0x16bc2f888651a3a 0x27fa696cb190166 0x346464f4d2f8336 0x2c640598d2d1a3e))) (q (q (w 0x221c66e8ab8993f 0x1c4c6538cd899bb 0x337c26d831d0e1e 0x22ac4438ab9091a) (w 0x336664f80b319ba 0x209426e82ff0ee1 0x33764db8887117e 0x19a266fc953086d)) (q (w 0x16bc66c850519ba 0x33640e445af993e 0xa3a0e4cc9f0b5e 0x22cc17b819b13d6) (w 0x17bc15788650af6 0x8cc2de45af8bd6 0x336661f8a29193f 0x342a636cc6d1a15)))) (q (q (q (w 0x16bc58c4cdd8b46 0x183a059c1c90166 0x3dc23041c988e2 0x10ac006447186d2) (w 0x2c661a583908b5f 0x275a68cc5f70c7d 0x34b61578d1f8eb2 0x17ba059c0b31129)) (q (w 0x197c6964d318cd2 0x137417f8bc09a5b 0x34ce1f385be9783 0x1442074c06101d1) (w 0x34d61fc838107b6 0x143269bc23d1925 0x1dcc2894d398ee6 0x34f6655831a9a77))) (q (q (w 0x34fe19185910a71 0x14426a0c34d08b5 0x1c7c3ce4cb5996a 0x10d26a1c5970662) (w 0xa226a2c787137a 0x15626a3c2f5033e 0x32d46a4c3d707a6 0x352e3d085b0996b)) (q (w 0x14426a6c16304fd 0x6a415044db89b6 0x354627b845a9a9f 0x178a6a9c1fd02e5) (w 0x36421e4d558f6e 0x170c4f84d57865a 0x356e53e856c9ab3 0xdd26aec6390ad6))))) (q (q (q (q (w 0x35862b08d5f87d6 0x358e25784a3074d 0x1a746b2c7970b2d 0x35a620085109acf) (w 0x14926b5c2f9062d 0x19942f74d6d880a 0x35c633185ee9adf 0x113a6b9c4171391)) (q (w 0x12c42244d758996 0x35e62a087d09aef 0x3556192874b1aa9 0x2de26bdc7a50241) (w 0x10ea5bcc5c10b8e 0x14e42e18787137a 0x195221dcb790c36 0xec5d24b799ac2))) (q (q (w 0xa9401d811c974b 0x35f62e184509ac3 0x143449dc93b08a1 0x3606079845c9aff) (w 0x6fa6c1c5c3146d 0x15a602482310ad2 0x117a6c2c0750241 0x326c3c0f3139e)) (q (w 0x135c6bf4d8980e2 0x11741f483749b17 0x4726c6c42b08be 0x3c408f4d8f80ea) (w 0x11f46bf4d9180d6 0xac2a2818e9b27 0x46c01c81209b2b 0x36662e18d7e9b2f)))) (q (q (q (w 0xcc25f0c33b17c1 0x63a198c66f0e32 0x232238cc27f0db6 0x50c2b64b6b96d6) (w 0x135c28841438ad6 0x367647984509b37 0x367e2ba852f0a91 0x117a3aac2330ea9)) (q (w 0x2f842244da18846 0x36960dc8b449b47 0x2f8e12e8be315cd 0x29543b685c31b39) (w 0x294c2864a558a22 0x15d4297814294a7 0x369e0fe8c8e9b3b 0x15626d4cc0d0e71))) (q (q (w 0x15726d5c4551296 0xd9c1c74dad9296 0x19643aa8a869b5f 0x26b26d8c9b90cb6) (w 0x11026d9c52b064a 0x1e2c59d4db58672 0x26ac21c4b3b91e6 0x36e647984529b6f)) (q (w 0x10f26ddc0f71b41 0x14ac29d4dbd864a 0x370620e8d7e9b7f 0xc726e1c481099a) (w 0x24bc32043d987b2 0x11ac21b4dc58bee 0x2e442f14dc788ce 0x32be65785de9b93)))))) (q (q (q (q (q (w 0x9c26e5c52f0bb5 0x211c37c4dcd84a2 0x373e24d81d6908f 0x2c8a6e8c9510869) (w 0x374e141827d04c2 0x242a6eac0d30211 0x2bf26ebc4d505f2 0xcec2244afd89aa)) (q (w 0x376e6e484529bb3 0x37762d983630ad5 0xe0a049c0931205 0x13d432d4ddf809a) (w 0x178c6e887b69bc3 0x378e19e83909ba3 0x62a6f2c0e104e1 0x151c2234de78416))) (q (q (w 0x37ae19c84449bd3 0x18d26f6c3670729 0x34a46954def897e 0x1ece3d9875e9a57) (w 0x27626f8c2bd1305 0x10242924df38cca 0x37de34487889beb 0x37e622e83e908bd)) (q (w 0x9c26fdc2bb04f9 0x263a6fec7ad0de2 0x15ec2f54dff8976 0x110c1e184449c03) (w 0x1d1e3a384429c07 0x381637b87850a79 0x1172703c36d11e1 0x23e418b4e0989f2)))) (q (q (q (w 0x382e12882f711f3 0x2672706c2450635 0xe0a707c3670af6 0xbe43204e118e62) (w 0x38562ba85ea9c27 0x117270bc6630bd5 0x168a70cc45b008e 0x108c70c4e1b878a)) (q (w 0x6dc1f785be9c3b 0x2a4a70fc56f0ad6 0x267422f846107ca 0x2a4e01d8045072e) (w 0x1145d68e1f08c1 0x117a70fc3710ade 0x1ca42294e21808a 0x388e03287298706))) (q (q (w 0x389612882f90515 0x389e1fb84cb0a3d 0x243c6bb85410bd5 0x38a6030810c9aef) (w 0x38ae32a8c9f0cb1 0x28b2716c7071405 0x66c4c84e2f8336 0x12e0de804a9323)) (q (w 0x31c20dec6e9048d 0x108c4cb46e98846 0x11dc23984429c63 0x38d62e88e189c67) (w 0x1cea71bcbab0c6d 0x102c2904e3984a2 0x102c19b83909c77 0x38fe19c84489c7b))))) (q (q (q (q (w 0x25be490896f074d 0x25ba720c4270885 0x1c407883691c7a 0x25be10885a486d3) (w 0x274271ec4271bd5 0x182c23d4e4389da 0x83c2d24e4589de 0x39262148e189c8f)) (q (w 0x17c2725c4a50fa1 0x1f5430e4e4d8afa 0x394621589629c9f 0xd9c6928a930add) (w 0x24fc3224a938af6 0x39562978a929ca7 0xc5a72bc0830f49 0x135c2864e5985da))) (q (q (w 0x39761ba845a9cb7 0x152272fc42908b9 0x379e2ea854d1bce 0x3582730c071023d) (w 0x55c08d4d6181de 0x399632f85ee9cc7 0x399e29c847d0739 0x34e2734c26d0e75)) (q (w 0x19844894e6b88fa 0x6c41524e6d8962 0x39c6012811c9cdf 0x2a3a739c3a309fd) (w 0x11f431a4e758b02 0x39e60c0827e9cef 0x47273dc7bd0ab9 0x1b340d34e579cae)))) (q (q (q (w 0x39fe104818a9cfb 0x2902740c2ab04f9 0xe42741c2ab0302 0xf141a54e8580ee) (w 0x422743c38f1a52 0x24341464e8981b6 0x11741b885ae9d17 0x8ac2df45af88c2)) (q (w 0x60412f827a9d1b 0x3a3e20b8dda84f7 0x2f6c1a981c70705 0xedc233839e9d23) (w 0x157410f81a29d27 0x14bc3d84e958ab2 0x33c071867c9d2f 0x3a6e246874a9d33))) (q (q (w 0x390a74ec4270cfd 0xe9a721c4a50852 0x3a862028e9f8816 0xa2a751c9b90d0d) (w 0x3a9647988f7121a 0x18bc10782c903e5 0x12fc4434ea78c66 0x3aa606980db104a)) (q (w 0x185c00e867d1d25 0x3aae137861904e2 0x35423bec77d04e1 0x3cc2304d518852) (w 0x167e2cf854e9d5b 0x25aa74bc5791d2d 0x31dc0ba496b895e 0x1b94371867b0d8a))))))) (q (q (q (q (q (q (w 0x31de0fe861c8d8b 0x3abe11a83f30b79 0x23f44d08c7704dd 0xa3401b845298ef) (w 0x1f043da870711e6 0x3ace52e88da9d63 0x3ade4888eb58e0a 0x3724228892f11bd)) (q (w 0x422497c4e905fe 0x105c59a4cd399a6 0x2f6c4a58454966b 0x125451b4dc986a6) (w 0x33d667a81089d73 0x23a275dc20303b9 0x2dca75ec06506a6 0x13cc7564b739712))) (q (q (w 0x307e1558c1e9713 0x32de2f18cb7021d 0x237a75fc2ed1385 0x132c5ca4ec1922e) (w 0x6d45b74b958cba 0x3b0e2c7853a96df 0x43a4b3c96708a1 0x12c44c74ec580be)) (q (w 0x3b262ec827e9d8f 0x2ba2765ce2d0ebd 0x108c6f54ecd830a 0x3b461da83809d9f) (w 0x196a769c2bb0bdd 0x190276ac5a70996 0x3b6617c8ed79456 0x3b6e32e85d108c5)))) (q (q (q (w 0x18fa76ec6630bd9 0x185a76fc5f709aa 0x10042894ee18b2e 0x15b41f583729dc7) (w 0x3bc03781169dcb 0x1ec677287b09dcf 0x3a5a774c3bf0a91 0xacc2f84eeb869a)) (q (w 0x3bbe344826e9ddb 0xc7c1a683f7071d 0x3bce15a8d6e9de3 0x149a77ac4b90c65) (w 0xeb42504ef787ca 0xf4c2e18a429df3 0x1f5c30c4a438e36 0xc7c2224efb8bee))) (q (q (w 0x3bfe27985229dfb 0x38da728c0ed1ca1 0x33ec2ae4e37896a 0x5642088c7899f7) (w 0x25be1e6896e9e03 0x38225f1c2af17c5 0xadc73c4e098846 0x3b9e1588ee69cf3)) (q (w 0x2fe233cc0cb0cf1 0x125c6534bf98c0a 0x36360058d8c994f 0x191a636c60518d9) (w 0x135452a4647875a 0x13f41d2850094ab 0x14061308e7889fb 0x31b267fc42719fd))))) (q (q (q (q (w 0x125c46e4c6d8cbe 0x3a64625843491bb 0xff41fc80571866 0x312e07183810706) (w 0x39e623f848b073d 0x31ca781c52b14a1 0x17446f44c7381a2 0x12fc3198637198a)) (q (w 0x386c2234de985be 0x331431b85d10416 0x3c1625f82df132a 0x1f965ad87e51001) (w 0x3c1e2f28c3d0f6d 0x73a784c2511ddd 0x66c655822115c6 0x27b43694ae3988a))) (q (q (w 0x1732369c19b04a2 0x19ec19785f90836 0x5c1bd83b51936 0x1e2429e853b180e) (w 0x7440e780331e12 0x1a7438f87970da6 0x66c2ae86990dca 0x5ac1288ae30a56)) (q (w 0x180421085cc8da7 0xcbc61985cc8843 0x1ce4647871d0bf6 0x1064617471f876a) (w 0x180421085cd0cde 0xed40fd86d30e3e 0x1e2429e853b06f6 0xcc0e786991e12)))) (q (q (q (w 0x14ac0cd855d03a2 0x17360b882728843 0x18060ce805303a1 0x17b238fc6611451) (w 0x269413a4ae38566 0x18bc23e8437185f 0x5240048132988b 0x26525fbcbf7031e)) (q (w 0x17ba64dc607095a 0x23cc7454f09855e 0x3a6473c4e8b91ee 0x114a785ca990872) (w 0x3c3e1a98f0d883e 0x236a702ce0504e5 0x2cfa788c109120a 0x17142e5861912ca))) (q (q (w 0xac2a28348967f 0x3c4e1a985588a8b 0x10546154f158a56 0x1ed4479844f0702) (w 0x176a615c7bf0e62 0xadc13e4f178c0a 0x3c6e1ac8a2e9e33 0x118a78ec35308a5)) (q (w 0x9641464f1f8852 0x125c55884349e43 0x392558c8fd12a2 0x5da791c66f0d42) (w 0x3b408d4f2583ee 0x137426b889a9e4f 0x3cae32485da9e53 0x21da5a4cb490ae5)))))) (q (q (q (q (q (w 0x3bdc2914f2d8802 0x3cbe32f8a289def 0x1182740c25d1d01 0x1182798c0450092) (w 0x2d4a799c039007a 0xcec7424f3586ce 0x1c0368b189d0b 0x17f426f863e9633)) (q (w 0x3ce627084509e6f 0x3cee33e872706bd 0x3cf626f84e51309 0xe9a476c25311d9) (w 0x143279fc40f0812 0x26127a0c511075a 0x160c7764f4387f2 0x15f42c188a89e8b))) (q (q (w 0x3d262d488b29e8f 0xbfc26e8a4b1505 0x203c15888689e97 0x3d3e37087649e9b) (w 0x4a40a84f519df2 0x1d845de8ef9019e 0xf5c1cf869f0d6a 0x1aec28685111e82)) (q (w 0xc5c389895b0e1a 0x17fc4e688d70c8a 0x3d2c17f84dd0c86 0x17fe12189848253) (w 0x2e8c45946b59916 0x2dc235dc57d0b0e 0x15e42b64761856a 0x15c24e6c52f0362)))) (q (q (q (w 0x2dc464683670536 0x33c43f14bbd8af6 0x4a617f81291df3 0x3c0c29d83b50b31) (w 0x1a327a5c16b0a56 0x3d4e034868d8cde 0x3d5637186cd0345 0x3c4262ec4d518b9)) (q (w 0xbbc6724f5781aa 0xe027acc317063a 0x156a7adc3f9069e 0x1c1c3c5828d0b92) (w 0x29327aec7c10f6a 0x67c2d583071dae 0x10ac07a845c860f 0x3d7e0b582729daf))) (q (q (w 0x206a7b0c5d30c5d 0x3d9606d8f6381a6 0x3d9e108820f0295 0x25227b4c2ad177d) (w 0x25260788f311e66 0x11827b5c0f31625 0xb8a7b6c5af06ea 0x2ad27b7c1ed03e2)) (q (w 0x133439c4f718556 0x6a45334f7389a6 0x2eea533c2a71802 0x26e432e4f75855a) (w 0x3de61908a2e9eef 0xd7a7bdc16b03a9 0xa927bec7390e4a 0x66c5264f7f81e6))))) (q (q (q (q (w 0x3e0e0cd828e9f03 0x2da25becb7d0a71 0x138e32088d709c6 0x3c4a7c2c0db0215) (w 0x268451e4f878b92 0x23227c4c16b0daa 0x2a442a54f8b9296 0x3e3623e8d3a9523)) (q (w 0x9fa08fc0f3023d 0x11527c7c25d055a 0x4627c8c4d51bae 0xab438c4f9382aa) (w 0x1c1c5754f9584ba 0x2bae2f187c10f6a 0x1172630cc6108a5 0xbd44c249cf939e))) (q (q (w 0x3e6601489029f2f 0x23227cdc0db1e21 0x3e76479891711be 0x6842d48e991d25) (w 0x25c4138861717be 0x268447e8a4d0c82 0x1c3438788f7122e 0x17dc17c8251062a)) (q (w 0x94c12a8a309f3f 0x66c6528a029f43 0x1ed43c587c10e0e 0x3e8e1928f02994b) (w 0x19a5b5c35316d5 0xd6c5c7468d8d1a 0x17e42428614971f 0x3bbe77787e29f4b)))) (q (q (q (w 0x2daa710c0491c41 0xdd25b5c8f30f16 0x27ac4884fa78092 0x3ea62fb861693d7) (w 0x375c48687c30c89 0x1b3a7d5c4d505f2 0x28b27d6ce950cf6 0x375c7c8890d0aae)) (q (w 0x28b617c8fab09aa 0x3c4a7d5c2511501 0x288c3c788c90b8e 0x1e3e26a8edf0fbe) (w 0xc72789c4fb1c55 0x24343e14faf99ee 0xbe446c890b0f87 0x25964b28a989f63))) (q (q (w 0x26ec46c4fb38c2a 0x5ac1374fb585f2 0x3ee620a84369f6f 0x10e27ddc04306e9) (w 0x135422a4fbd864a 0x3f062468d549f7f 0x354e29e8d530a71 0x18fa7e1c25304dd)) (q (w 0x14327e2c4d90b52 0xc9461e4fc7899a 0x28c42ae4fc981b6 0x5b4196853c9f97) (w 0x6741ad8bd89f9b 0xe1c1d985129f9f 0x1543764fd187fa 0x3c1a376c24700b6)))))))) (q (q (q (q (q (q (q (w 0xbcc34b4f0781b6 0x3f5620885209fa7 0x3f5e37181990ce9 0x3f662fc84670c29) (w 0x9ba7edc5fb0c2d 0xaac4694fdd8a6e 0x3f8624585129fbf 0x1b927f1c0370cf9)) (q (w 0x2ac27f2c2fd05e6 0x940904fe7882e 0x3fae2e0855a9fd3 0x3fb626b890d0f5d) (w 0x2932680c4911a01 0x2e3a0e2c315038a 0x8842ad4a4d8342 0xc944a74fef843a))) (q (q (w 0x29ca7f8ca99129f 0x19d27f9cde50b96 0xdc0e94ff581c6 0x7527fbc35f0066) (w 0x30fa7fcc01302da 0xd6c2294ffb8cc2 0x334421a4ffd8cfa 0xf742d84cd18656)) (q (w 0x34627ffcbc317b2 0x1d9424f500187ba 0x17e44f850038dc2 0x31f433a5005890a) (w 0x40262c98616a00f 0x402e0cd8f21145d 0x7440ea8217034d 0x403e01b81d0a01b)))) (q (q (q (w 0x26143cb85fb1dc1 0x40462428ee18d3e 0x5dc0e981e7034d 0x33920bbd00d1e4a) (w 0x180c3d6501399aa 0x19ec809876a8c07 0x1acc38a810d00a6 0x17943e080d90192)) (q (w 0x3c940e9501599a6 0xdec51f501783a2 0x114c08583db002e 0x10e41d988db1b8e) (w 0x20f280cc417086e 0x33943b55015a02a 0x40760b58274a037 0xe7a80fc0db10a1))) (q (q (w 0x137c27285f71fce 0x408e0b78274a043 0x202a812c0db19a5 0x13bc1d35027a02a) (w 0x40ae15689b6a053 0x28ba816c2ad0549 0x2d0a817c327069e 0x65c4c250318aee)) (q (w 0x39f4371503386b2 0x20ac815886a9cfb 0x21dc81888b2a06b 0x6e42b750319156) (w 0x121c24c8a2ea06f 0x4c0a7503981be 0x203c1568868829f 0x205c33089d8a077))))) (q (q (q (q (w 0xa9281ec60510be 0x40d4408503f84ba 0x8ee11d86e2a083 0x9c2821c16504e9) (w 0x1c24296504584aa 0x180a296c34f06a6 0x14b61a7852d0e12 0x180e24b84850e71)) (q (w 0x209211dc2410475 0x742120c8a10972 0x1b8c11d82170d1a 0xbec371423b8cea) (w 0x1d6413e468d85e2 0x41267ed8ce4a08f 0x69a825c23f0ed5 0xd3c1a9839f0da2))) (q (q (w 0x1b463848f58834f 0x21942ce89b9187d 0x2282826c6050c5e 0x4146826904f8cc2) (w 0x3794189825319c9 0x1d9461f849f05da 0x227433087090dc2 0xf6c45e847d20a2)) (q (w 0x1a2438a84cb08a6 0x371c3da88f30f82 0x105c21c84370766 0x135c2f287b712a2) (w 0xd5481746e1917e 0x90482647658642 0x384265904f1156 0x1d94229424189ae)))) (q (q (q (w 0x414e067904d882e 0x90445e505589c2 0xe9a120cb970dc2 0x90445f46e18c0e) (w 0x114c019900e8483 0x13841cf8e99201f 0xcac82bc41709ce 0x1b743db816b0eea)) (q (w 0x17943da88f30f82 0x17943e08689203a 0x2e5a120c241172e 0x39fa120c24109d2) (w 0x156a73fc54f004e 0x95433e50599462 0x9cc1968e9320b7 0x5ac21b84390e16))) (q (q (w 0x1eba385c41709ce 0x17943e082510e0e 0x3e0431e855e9d27 0x3a4c120463d8336) (w 0x32fc233849e8483 0x410c3378d64893f 0x9c412a827502d2 0x15c67281949acb)) (q (w 0x65651f8709130a 0x65482ec3db08a5 0x94c30b8d65032b 0x9d413881690b8a) (w 0x10e46e384972086 0x1f0434486dd086e 0x25443da88f311fa 0x359620b85e50f6e)))))) (q (q (q (q (q (w 0x10cc30d83b520ad 0x415a30dc26d0b8a 0x186c21a905f892e 0x23f43e086dd04da) (w 0x1edc4a887b511e6 0x186e6b284170bca 0x1874830c3b50b2d 0x17943db88fd18ee)) (q (w 0x10cc30d8e990f3e 0xed40ca461b9aca 0x105c64290050c3a 0x1edc47e87c10dba) (w 0x6562f287b511e6 0x418e0719055147d 0x23cc80781650329 0x10cc30d87c10dba))) (q (q (w 0x38c20b85e50f6a 0x6565cb82411aca 0x186e74c84e7073d 0x15e1aa80570705) (w 0x1dac24b82392021 0x1edc47e84e72023 0x10d482f81650bca 0x1b745cb8d65032a)) (q (w 0x9043da88f30f82 0x105c2f287b712a2 0x403c82b870a832b 0x105c0ca816b194e) (w 0x1f0434486dd172e 0x23cc3db88e312a2 0x65612085e50f6a 0x5da120c19b0abd)))) (q (q (q (w 0x5de2298f1d06f6 0x28fc1bdc35508a5 0x1c2a6b2c0010e17 0x3fda385c00120ba) (w 0x15c792845306b6 0x33406f9039201e 0x1b7c80186c70e46 0x3c9621984170e12)) (q (w 0x1b6c82bc9e717ad 0x231481d825d1776 0x215440788af10d2 0x1b1c3678176a077) (w 0x7c607870b147e 0x411a0bbc4e109ce 0x9744059047855a 0x40ec45f8865209e))) (q (q (w 0x58c807504f90a2 0x41960669038a0bf 0x413a6a6cd4d201d 0x6545cb901509d2) (w 0x419e1d58512a09f 0x413e5cb84d7209d 0x66c12c902f1ef9 0x139c46687af08a6)) (q (w 0x18ec3d6502f882e 0x23340cc902e8c77 0x1ed447987c10e0e 0x10dc21c83b31b8e) (w 0x17943db8951082e 0x96431d8c509b8f 0x8400b81d08c77 0x3cea0e8cf210cfa))))) (q (q (q (q (w 0xe1a834c01f0eca 0xeb479190310026 0x41a421a8f2520ca 0x31440c881990336) (w 0x1b7438382f7119a 0x1cc43db89510f82 0x23cc229834d0f7e 0x371c20b85e50f6a)) (q (w 0x62a6e3c4e109ce 0x371c8274f258b3a 0x371e80a8b97032a 0x40c638f85b3074d) (w 0x371e0e186111b8d 0x7c33e9067073d 0x41a4833870aa0d3 0x256c3da88f3082e))) (q (q (w 0x133426985e50f7e 0x1c2e2198dc7172e 0x1cde39b873f0f59 0x1c8c1af83210a59) (w 0x314422982ef0e6e 0x105c3858003016a 0x1ed447987c10e0e 0x134c308904f0bca)) (q (w 0x2e5c6e384cd09aa 0x122c36843218386 0x105c19084350a5b 0x1edc4a887c10e2a) (w 0x17946e384cd09a6 0x70c5cb8611209e 0xc8429684368643 0x25443e08715082e)))) (q (q (q (w 0x184482785e50f6e 0x70c5cb84cd09a6 0xdfc19843219b8e 0x10d428990170756) (w 0x3c8c337848f0d82 0x7441cf4331829e 0xcc421b84390916 0xc840cd8f21171e)) (q (w 0x256c6e384d3099a 0x1b744a888f30f16 0x1edc3da87bf0e0e 0x184482785e50f82) (w 0x40540ca8b97082e 0x417434f41d18386 0x28fa190c0e50d42 0x2e5a198c01f1e3a))) (q (q (w 0xed40bb437f89ae 0xed430e41778c3a 0x6540bb8b968a5b 0x1ed447987c10dba) (w 0x1edc4a8843511fa 0x320bbc4170bca 0xab47ba895d180a 0x1b0640b882104ba)) (q (w 0xf6c368d04b2021 0x1edc47e841708a6 0x2e5c2f287b511e6 0x23320bbc9c502ee) (w 0x139c368470b8332 0x5dc21b8b9711fa 0x17943db8951082e 0x1b4617a86e482ef))))))) (q (q (q (q (q (q (w 0x5de0bb81d11179 0x7468198cab039d 0x114c1ed8f7d130a 0x17ec29b8593201e) (w 0x2e5c80286190c3a 0x329c47e87c10dba 0x2a643da878b11e6 0x177c3db8951086a)) (q (w 0x403239bc177082e 0x4c00e8fcd0a56 0x1b92072c0e50002 0x164c3d6825b03a2) (w 0x14ac3c5853b0c26 0x34dc03381d283a3 0x1c244c2869119ca 0x19e7be90330e72))) (q (q (w 0x217a12dc7551eed 0x1a46402884b1f1e 0x59c29b8fdb00cd 0x1c242298f7d03a2) (w 0x139c001846711e6 0x1c545cb9015082e 0x23f447187c10dba 0x17943da87b7194e)) (q (w 0xc9419687370386 0x41247fb406782ee 0x3f3c80784530a6e 0x1ce438487250cea) (w 0xcb4192806709ce 0x23f43e086dd082e 0x23cc0bb87b7194e 0x119c2f287b50f16)))) (q (q (q (w 0x14e2033cb970e6e 0x74629581d10e86 0x73c18a821d034d 0xf6c7be87092026) (w 0x1d0c3b141a788ce 0xf6c38481d1034e 0x1c5400180b508a6 0x2d623388f30dba)) (q (w 0x39635286cd01c9 0x2d407284e70c05 0x65420b80670872 0x25443e086dd202a) (w 0x1edc65388fd11c6 0x1cdc2f287b502ee 0x1b8a05ac1c3172e 0x19d44e381cf043a))) (q (q (w 0x14dc2c9900f0476 0x10d430e80cd01be 0x126c6428bc71532 0x5dc80a8417016a) (w 0x23f44a887c10dba 0x17943da88f30f6e 0xc044c240b58386 0x3940b3871681cb)) (q (w 0x66c1ed8f7d064a 0x3c8462884530326 0x1f0438384170006 0x23cc3db8ca711c6) (w 0x5dc05a85e10f6a 0xa2a001cb9708ce 0x329c3e0870701ca 0x5dc05a85e10f6e))))) (q (q (q (q (w 0x3962e08616816b 0x417405a41678a76 0x17247918ff90472 0x40540ca853d201e) (w 0x23cc47187c10dba 0x70c5cb84670f6a 0x19c21c80030936 0x17843db8951082e)) (q (w 0x2d639b81770b26 0x405405a801d0641 0x1ed44798ca7032a 0x126c0e18b9708ce) (w 0x19c21c87370006 0x17843db8951082e 0x238c033876302ee 0x5dc2f087b711fa))) (q (q (w 0x33447e6900a8007 0x105c29586991f9e 0x238c4a887c10e0e 0x17843da878b0f6e) (w 0xc45e406782ee 0x18bc20585a2816b 0x198430289430a3e 0x3ddc3aa8a34834f)) (q (w 0x181436d827d039f 0x217c453825d055a 0x12d4818886283a3 0x19d40d38fcf094a) (w 0x132c81e8859019a 0xdfc3da878b0a66 0x1ce41968a99086e 0x254421a832b09ce)))) (q (q (q (w 0x5dc20b85e50f6e 0x36c211dcb9709c2 0x97415683218db6 0x2e5c26586610476) (w 0x9fc82f86748477 0x410412e82ad019a 0x202c0e8823b10d6 0x405427384e10e72)) (q (w 0x1f0436e8b970996 0x10dc1bf87b511e6 0x254421a832b065a 0x105c0e185e50f6e) (w 0x65442880b502ee 0x196211dcb9709d2 0x198430289431372 0x2014408880f0ffe))) (q (q (w 0x154c2c545a38ffa 0x1a961a68f7d072a 0x19844ba82d71811 0x1c5e23e84cb10d6) (w 0x97433089431b61 0x35348324725855a 0x23cc3e086dd082e 0x1a9239bc5e50f6a)) (q (w 0x1e940b18453201e 0xc9443e81c304fe 0x126439b8439063e 0xab482e8725206a) (w 0x2d4450871704ba 0x5dc29985dd082e 0x1edc4a887c10dba 0x119c2f287b511e6)))))) (q (q (q (q (q (w 0xdfc11d847d0b46 0x6545cb84cb0006 0x65442881c3202a 0x3df205acb9709d2) (w 0x1f0438380670e16 0x10d41958a99016a 0x105c2f287b712a2 0x19e5cb83db02ee)) (q (w 0x400c66885c90f5d 0x1c1c0018177082e 0x1edc47189510f82 0x119c05a837f0bca) (w 0x12d41d34003972e 0x19c2294177894a 0x23cc5cb841709c2 0x10e2033c5e50f6a))) (q (q (w 0x66424c9039205e 0xbdc466800318a2 0x1f04383841709ce 0x1ed447987b712a2) (w 0x19c23380b50bca 0xd6c33a4003972e 0x1ce422980df019a 0x254465388f3086e)) (q (w 0x19e20b87b70f6a 0x215c40880db1391 0x6561288eb0816b 0x3a6211dc9511531) (w 0x24cc78e437f832a 0x1c2e3ac8e808d4b 0x1ffa38bc25f1811 0xdfa39bc84501b6)))) (q (q (q (w 0x22c016437f882e 0x19f401984528e7f 0x1d0e20b80c9021a 0x409a3b1c5c504dd) (w 0xe7a4a1c2ad0556 0x1acc69d87430756 0x7c3da88f30f82 0x177c3db8951086a)) (q (w 0x21924e4cd73082e 0x3f8c2294a3f938a 0xe7c17b88cd18a2 0x15325c7c4e709c2) (w 0x6925e3c2810bae 0x1d0c1cf45558aaa 0x1f0435984e70e87 0x10d400f87b511e6))) (q (q (w 0x105c2ef87b712a2 0xcac4554c059ae6 0x409c741880b180a 0x177c3db8951086a) (w 0x20f2602ca3f082e 0x19c4594cab8006 0xe540ab857f104a 0x10d418f80831616)) (q (w 0x21dc20b87b712a2 0x135c1a683db1142 0x105c54c8c051956 0x250c2ef87b712a2) (w 0x1ed44798453147e 0x26e2033c5df082e 0x6c400682a10306 0xcc40ab88a91dce))))) (q (q (q (q (w 0x19d405880cd0d82 0x227427387391aca 0x32ac74180671162 0x1ed4479828509ae) (w 0x1edc4a88435003e 0x9746b984170bbe 0x14b46028a3f1286 0x1edc4a8843511fa)) (q (w 0x1862033c4170bbe 0x1edc47e806708da 0x36c42540678bbe 0x3f7430e40b1900a) (w 0x1b063b1861888db 0x3016428861d0a6e 0xed4802905d20c5 0x30144168d4d8c3a))) (q (q (w 0x105c4a8843500ce 0x1edc47e87b511e6 0x35cc2ef87c10d12 0x3bac427482d8006) (w 0x213420b833108a6 0x301427384e10a5a 0x105c4a8843500ce 0x1edc47e87b511e6)) (q (w 0x35cc2ef87c10d12 0x30146a68a3f105a 0x23f4479843500ce 0x1edc3da868912a2) (w 0x105c2ef8d730f82 0x3456688d480cf 0x13843a143318352 0x10d46ab832b09ce)))) (q (q (q (w 0x1acc4a888f3086e 0x17943e087b70f6a 0x6c42de452d882e 0x25415087550742) (w 0xa0c10689b91eee 0x2fe4006817f005a 0x4740ad815701d6 0x20c12e8b0b1ac2)) (q (w 0xc420831f17e6 0x14b44078dd11286 0x231426584170a66 0x28fc26b8067114a) (w 0x25474188ae812b 0xc0338841147e 0x2c2c82a887a812b 0x203c7a6882902ae))) (q (q (w 0x10dc21a80db01c2 0x1edc3da895111e6 0x229404a85df10aa 0x28fc14280671082) (w 0x19e001841709ae 0x10d4195801f171d 0x1f0438387b511e6 0x17943db8951086e)) (q (w 0x272204ac7ff082e 0x252416c4d3099a 0x16145e340958a5a 0x207c438818105be) (w 0x2764412452d913a 0xc7c3b2852d0cc2 0x17943db8951086a 0x13840338605082e)))))))))) (q (q (q (q (q (w 0x1ed4479882d08a6 0x254421b80c901aa 0x14b620b85e50f6e 0x1b3c0d28f1d10f9) (w 0x153433d82f50b0a 0x175c758828b051a 0x60416f8281049e 0x1c1c43588b11056)) (q (w 0x14b43da88f30f82 0x7c06a80c9063e 0x1edc4a88437086a 0x105c04a880b0bca) (w 0x25681380670006 0x181474086db039d 0x9748138811034b 0x19846d841cf9286))) (q (q (w 0x26dc36d881f1056 0x1edc4a8843701aa 0x250c0e7882d0bca 0x132c20b809504ba) (w 0x23cc5c7409580ce 0x17943e087b50e0e 0xc20b882f039f 0xe441a68dda85eb)) (q (w 0x20c58581a70a36 0x105c0e8886b155e 0x105c0e782b7063e 0xbd426b80670996) (w 0x254299832b065a 0x73e295853c834f 0x69e20b81a71ba1 0x60417ac71704fd)))) (q (q (q (w 0x217c4cd88610cc2 0x9ac001886b105e 0x132c26b81a7138a 0x96a0d3c09500ce) (w 0x1b6c51a8f290c0a 0x974265844b04fa 0x1984190425b9286 0x9740018843106e)) (q (w 0x198438543219286 0xc844a1828503a2 0x10d472b8c1083a3 0x250c20b8e8313be) (w 0x307c0e889e904ba 0x69c142825b0642 0x25603384cb012a 0x1ff20d3d01f1015))) (q (q (w 0x74640a87f901c2 0x96e42680db100d 0x1f04190c715118d 0x1edc4a884370e6e) (w 0x14b620b80950bca 0x205c0ab84b90a45 0x211442f80e10cc2 0x1edc4a884370996)) (q (w 0x14b420b80950bca 0x2142296c4d700ce 0x1c1c2968c15012a 0x21aa296c5e50f82) (w 0x215c3e08707182a 0x14b629680950bca 0x198425c8a4f1271 0x198461f830d0e17))))) (q (q (q (q (w 0x1c5e6b981d10162 0x38445081571049 0x21dc1588b0a8ecb 0x1d9482a883d0ffb) (w 0x25444798437086a 0x21442f287b70f6a 0x135c38b8003082e 0x132c03380950a5a)) (q (w 0x2c2c82a887c80cf 0x20ac79488a702ae 0x23cc21b843501c2 0x17943db87b512a2) (w 0x210c05a88570562 0x112c04a852d00ce 0x692033c003082e 0x23cc3a1409584ba))) (q (q (w 0x1f043da80d90d66 0x2c2a05ac5e519a6 0x696420887b056e 0x2d2296c4d71141) (w 0x19c233849709ce 0x229238bc4d7100a 0x250c2658717012a 0x135c0018837147e)) (q (w 0x5e40bf90568e2f 0x20dc38b81030d22 0x250c14284d70006 0x26e46a74691947e) (w 0x97474082db159a 0x28fc4a18cab0e2f 0x2d605a87f88e87 0xc344dc8acd1315)))) (q (q (q (w 0x139c3a180b48ecb 0x19c24d849708ce 0xa840758330816b 0x3b9c12e87651fbe) (w 0x1d0e4a181570663 0x5e43b2cebb0505 0x40b415081111372 0xa7c08e482d84ba)) (q (w 0x169c40c865d0106 0x208c5ec8bc306a6 0x208441681910362 0x1ed43c58e8317f2) (w 0x1e43b248458bbe 0x3ac4dc800d02f2 0x1d9612e902d0542 0x6440d88bdb1045))) (q (w 0x3b9c41088190eca 0x1ed43c58e831616 0x2d43a188450bbe 0x19c265849b1956) (w 0x2d63488a3f1286 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66526292647977),(2,25389360799403214108672004),(37,4665444488107986224187216522969223),(43,12101455965657785245703),(51,4649124494362695884885),(73,66498963782546637051805829),(74,77078356052834191549046953),(88,8264952076524132671509),(89,8412530502476195242009),(90,5172462621311172814633096505368628),(91,15384953880132746117139),(95,100067639189659),(114,208915598770275),(116,12101501001654058819601),(126,117659959230615),(127,4624775672867487420407409579376664),(128,963869838073323654),(143,7932928714642595979400),(148,8523620405),(150,9224371956933029240979),(161,9187550532977523703905),(167,1333088032240345093),(179,14021128846213328445476),(187,139103322218702),(193,828761848849604741),(198,1261037034399662085),(202,13909236889828251312135),(210,76169005077736382205067304),(211,98966247743509),(222,14314894102872073764880),(226,96725502829749450922336293),(228,1144052860663341242),(229,21475319863),(230,138004615635100),(231,1603338098971279396),(232,810733705034899477),(235,69827377725495),(236,833265998501306502),(245,216057927548972),(265,71333560125763489279221905),(285,15385039471619370270793),(288,13208364209364596613161),(301,8412526029114077519893),(317,8449455565305607004329),(353,9150431836806961201304),(355,15237560078127449128986),(359,8523301086745796616327),(360,124258908332187),(370,1135011022027194523),(371,138551150149788),(373,34088551882772),(378,633902378470167534939833540772),(387,4686022490505305563183),(400,3547191),(408,631405037375569788570311041177),(436,8449622213886123122823),(445,1540278906820042759),(447,123626574292487310632460309),(457,69823140833611887920095368),(462,1153060609606778989),(463,224306412503116),(472,24483625863555102978187268),(492,1711543788650594349),(528,59488956659663841706005026728650768388),(541,940872212773703600151911235604),(555,176478126571600),(566,940927521757140267941704933426),(568,999917328266616967),(591,7221399462647764378350742264905756),(621,193520556703823),(625,7748194943148349920961368431214636),(638,139653010940118),(640,1031423831812808851),(662,15033163863),(674,1049450876786745509),(682,88859700516782703827542022),(691,34088551882790),(692,131404995559591),(719,8449626711987856973988),(721,4503239671571786684798862822375448),(727,1040453574142902404),(742,11363649242107861958661),(767,27203708975710115927015441),(768,10920936384940078211079),(769,1783494178157273166),(781,235235811505279897966051762182),(797,1022632168886658640545730453523),(798,7261870199318850177467665080557609),(803,4612235513113841639501),(805,1157563659545469103),(823,213856219611140),(824,170432825581606),(825,216055242866692),(826,218254266122244),(827,563000536660877332),(828,1860031729637761043),(829,222652312633348),(830,224851335888900),(831,945855437886111891),(832,1878069770264682516),(833,228700096462856),(834,19931537416),(835,1153061709319880894),(836,3547445),(837,9371909852130196578344),(838,26575626284),(840,5172569100777318270526036401365044),(842,3318029),(843,1720444884026376251),(844,13208332683068297371689),(845,3350799),(846,213858904293420),(847,213861052039244),(849,120960709206212),(850,1535784103621312585),(851,1585336894333083677),(854,3449113),(856,3514649),(857,3547417),(858,222853690697250034379311685678),(859,3514653),(860,3547421),(861,1121524414682570823),(862,30528845325015145781903389),(863,3547423),(864,14020912673430140526628),(865,3219749),(866,51509613221243524374070328495995764740),(868,3350821),(870,3252519),(872,1819488887966720044),(873,886396201694690895436865437737),(875,2892073),(876,216195324652494856),(877,101167217918125),(878,3547433),(879,216060075294796),(880,139105066926284),(881,217707194990636),(882,222105241501740),(883,224854020571180),(884,1139528917520589001),(886,1480737233094692327419541605974025),(887,3350833),(889,169878237913126),(890,562996686222671901),(893,2140029502323630850052),(894,1927609366165757972),(896,3449143),(899,3547447),(900,222657145061452),(901,1148557008301310109),(906,3547457),(907,9408668240540769525917),(908,8412544059460740776068),(909,14094897809210108289103),(910,3252549),(911,1148557009174143198),(914,631425892895669318738989457561),(916,3210102804131778953224),(918,3579082725450735730756),(919,3481929),(920,3514697),(922,218259904036963),(923,6715425574331791884309),(924,217709342736460),(925,1878068121400131634),(926,15053110685878018850874),(927,7231862353554427674757),(930,3318097),(931,9298167939327208341660),(933,1878069770264944708),(934,38386973855493776128655380),(936,2793753),(938,1076461478293684399),(940,77380661434328480975610037),(942,31133049957879183223218214),(944,1121523314298642585),(945,169333045501988),(946,631405037375569788570713661574),(947,1531277205727518788),(949,991280),(952,38386973864499874327928857),(953,2891897),(954,1878056574514536489),(956,959382732597141638),(957,1139534415078695046),(958,93089243672388033121927172),(960,15385071001765033975876),(961,3449189),(962,3481957),(965,3383655),(967,38388006954235494054682697),(968,3481959),(972,93089243672388034531328006),(978,8412544059460740776073),(981,136904701681848),(982,1860053722890649650),(983,20804198450),(984,4706091024657542299553403883536518),(985,188570405363762),(988,3121529),(989,1153045214430232671),(990,2941049),(993,14131746243216962732087),(994,76169115861799012679336092),(995,1148541615004664012),(996,140202833862860),(997,9445872513899875238061),(999,3407934),(1000,9445872513899271258316),(1004,69825297047590),(1005,77380587575316034992365765),(1010,900803498021822473),(1022,824251651280019528),(1034,810733700538114069),(1046,631405037375569788570713727129),(1059,20736843796),(1060,136901614051380),(1123,2621495),(1124,12618036868861838114889),(1125,12618036870511105556559),(1126,20804198438),(1127,3579091732646768836616),(1128,3579091739243838603272),(1129,855785096552554646),(1130,846777897163497605),(1131,1720444885033271358),(1132,1720444885033271351),(1133,188022797295701),(1134,14021056788617746849869),(1135,1720444882952806462),(1136,110511187443849),(1137,3416421),(1138,227055460081734),(1139,423386198426460168),(1140,436896997308571656),(1141,188022998622278),(1142,1387155418434150425),(1143,1387155418165714969),(1144,1148536116574019782),(1145,3383639),(1146,3800452665382795665449),(1147,3383607),(1148,4161200178),(1149,382840056878374937),(1150,3416445),(1151,3121505),(1152,1153061708313116883),(1153,8117549265122436989068),(1154,2810137),(1155,154487692648530),(1156,227057674731575),(1157,1544804497485185079),(1158,188022797295667),(1159,1153060608667254997),(1160,170428463505461),(1161,1153061709319864540),(1162,1531274456680013844),(1163,3383679),(1164,69827377725527),(1165,188022327517254),(1166,4685896380921458180151),(1167,69824827531319),(1168,1013428127551529110),(1169,1261054626854281224),(1170,117112082866309),(1171,1387137825643929625),(1172,1387154318519672857),(1173,1148557009912430812),(1174,1612349146651205702),(1175,8523817047),(1176,1153058407294894249),(1177,2810197),(1178,3121473),(1179,4095636601008770613294),(1180,1153061709319733436),(1181,194070111248466),(1182,572010485097603134),(1183,210562987049040),(1184,1544781406935744532),(1185,833266548525178965),(1186,140204713124072),(1187,3121461),(1188,8191322753158112985223),(1189,2941271),(1190,2548021),(1191,13134536690778379984932),(1192,3416405),(1193,2892117),(1194,8596867351469420511256),(1195,8707894651363880632489),(1196,8560329705974398525606),(1197,3514721),(1198,9298019301845659697308),(1199,2629941),(1200,20737146928),(1201,1040449725517078678),(1202,14056873898312282554441),(1203,14094852773213029253207),(1204,115465033918161135642271814),(1205,1013427028241260745),(1206,1153061709319864508),(1207,16913375373),(1208,1720444884831944759),(1209,3137857),(1210,1148557008301686972),(1211,2629943),(1212,176475173322772),(1213,279252317176627220),(1214,837769048171552933),(1215,120960574922953),(1216,1860020734655873062),(1217,136902688047273),(1218,3320765255823988736044),(1219,103366442524819),(1220,968384434159108228),(1222,3088693),(1223,14765711573),(1224,38387195238940657773371433),(1225,1603336997244919844),(1226,9445872513898734067869),(1227,139102516822173),(1228,121510330744989),(1230,1044947826982305928),(1231,105015844151461),(1232,3416373),(1233,29140413784084),(1234,2793781),(1235,1535756613347213332),(1236,25692699239112873404039188),(1237,1535786853340037188),(1238,30528992889958886600376340),(1239,3579082728199984545812),(1240,117111747281053),(1241,117111747322013),(1242,100617327526020),(1243,1139511873076895901),(1244,140200551833772),(1245,25703202864),(1246,3514709),(1247,1148557009912398008),(1248,1153058409375244457),(1249,991294),(1250,991287),(1251,8120680496),(1253,1013396238090027144),(1254,1071983720276615337),(1255,8191322743814277611670),(1256,9335052421375286984858),(1257,139103053660317),(1258,1531270607113969684),(1259,136901815623861),(1261,119861063336142),(1262,1126024165952250003),(1264,14094852773211955454014),(1265,118207768879236),(1266,10478313637148706897932),(1267,100615582834820),(1268,9371635123209427206198),(1269,4161200181),(1270,227052842532902),(1271,117112082907293),(1272,68727665008732),(1273,4612235508163019161636),(1274,4612235508163019046932),(1275,136904768397465),(1276,1017935026519163058),(1277,62870636653085369849487502),(1278,208915598639155),(1279,34088551841830),(1280,7379400237759766667285),(1281,1396185707164614694),(1282,3375166),(1283,3691421734),(1284,69822679760934),(1285,69827377725502),(1286,1531274456545517588),(1287,2531625),(1288,279249567927812104),(1289,9298203974172413362340),(1290,2621567),(1291,8560320698775009566884),(1292,117112149426308),(1293,169330361147412),(1294,15975263202941212065817),(1295,38387490409365485067534399),(1296,8560118009300698333224),(1297,3449175),(1298,3137879),(1299,3579091732649990471688),(1300,1153061709319880926),(1301,3137847),(1302,4686022490508124414007),(1303,3320765255821304053764),(1304,31131979875570177766735876),(1305,9298203974172413624516),(1306,139100905971886),(1307,563017030140936284),(1308,9261116806498985820329),(1309,76170886956420413016080517),(1310,169328482099236),(1311,1491065),(1312,101167352160420),(1313,945892588104301574292467490895),(1314,99517816225964),(1315,9335097462319832735940),(1316,175930383720496),(1317,1720444882952634419),(1318,13209409044479287418887),(1319,139100905914525),(1320,13134536697924198768681),(1321,4686022487209388245054),(1322,69825498636368),(1323,147890354372684),(1324,136904768413877),(1325,1126024165750956215),(1326,3514711),(1327,2810167),(1328,226505905651804),(1329,4686035998007800537158),(1330,1860038328989663302),(1331,77076031591943567811354774),(1332,436900847076171846),(1333,3579091739247999860806),(1334,1711437685778645084),(1335,1396185707164639270),(1336,1139534965237235890),(1337,12544222866021097578525),(1338,2891838),(1339,53332622934078),(1340,3579091735399373381661),(1341,1540282755446382662),(1342,1121523314164293758),(1343,68727664771134),(1344,34088417640484),(1345,34088417640468),(1346,7674552683927042113669),(1347,140204578291884),(1348,68727664902206),(1349,436900846740570182),(1350,3210102802481504731174),(1351,136904768413849),(1352,71335183677961894102401192),(1353,75264155684704446714396840),(1354,7379593938175154380825),(1355,154489773195356),(1356,12544240884268099321929),(1357,136901614182452),(1358,14021056788618216644628),(1359,136901614297140),(1360,193522570109020),(1361,414379000178352148),(1362,153934379556881),(1363,210015244730455),(1364,12101392913613734617113),(1365,563000536660877337),(1366,115457101795687044351639596),(1368,15385147574503101579341),(1369,21476286526),(1370,846777897297813668),(1371,240188175608655739887695306760),(1372,141304358969468),(1373,141303955308668),(1374,855785096552300595),(1375,563003285439946777),(1376,136901480063140),(1377,3579082725450735714312),(1378,27917492244),(1379,22884327444),(1380,169880385634374),(1381,10920927381589449711621),(1382,103915996954781),(1383,68726725247024),(1384,92363875885065),(1385,22079021064),(1386,105015575691437),(1387,2531609),(1388,828761849185288349),(1389,85767611424789),(1390,125908847075461),(1391,515045322516465967765447049350),(1392,1121499673590669476),(1393,1153058409375260841),(1394,3579082725447514095624),(1395,1121500773102297238),(1396,9335097462319832473764),(1397,4686017981958345646118),(1398,27649056776),(1399,279253416017076232),(1400,4685801787734345695257),(1401,3481897),(1402,1771072098453726330888),(1403,1126024163603177619),(1404,23018545172),(1405,391859901523238932),(1406,12987079838376353505309),(1407,136904768299161),(1408,141304224751742),(1409,414377900465397780),(1410,85765463941141),(1411,2629913),(1412,170427993727014),(1414,18791604249),(1415,14295908445),(1416,139103053717710),(1417,122060220833942),(1418,1044945623596015685),(1419,170429872791590),(1420,564564738657337360201624461447),(1421,21475172369),(1422,8560320698775009263749),(1423,153945049997337),(1424,6715430092779323318406),(1425,108312969494662),(1426,9445872500153832251552),(1427,136904768167988),(1428,981902380739747991),(1429,1153058409375260853),(1430,14765695045),(1431,391859901523271705),(1432,141304358969440),(1433,14430150852),(1434,3800484190580992712740),(1435,1153060608130425045),(1436,10920801280799883444249),(1437,1860047126156468294),(1438,6715317451105014849557),(1439,4612100396325772959764),(1440,17047216301),(1441,1044962122512515238),(1442,1121523316177813670),(1443,117657945956485),(1444,77077544414117043620905126),(1445,3121509),(1446,1135012122142802076),(1447,1013428127752904902),(1448,136902688039081),(1449,123709756727494),(1450,118210789040275),(1451,968374535333134468),(1452,423388948346871828),(1453,900799093062967305),(1454,238045945298952),(1455,136904567234744),(1456,896317493198864519),(1457,5192920848324896149781944565596316),(1458,139654017376430),(1459,8117414164280978440349),(1460,38387490413869084560539692),(1461,15237474527328594370598),(1462,1544774809060671496),(1463,8781695141208258961583),(1464,136904701452472),(1465,576945045818252768327840891033),(1466,6789217068524942598277),(1467,572025877991956535),(1468,633902378359536630985406341254),(1469,37783433323428591448727593),(1470,1265570875697807428),(1471,9445746396066401747101),(1472,905324690909896837),(1473,1144052858179518559),(1474,37783433323425291303231529),(1475,3579051190356531191833),(1476,9408852905718818726041),(1477,8523251547150365376687),(1478,69827377963100),(1479,846844682127493474049514201092),(1480,3088727),(1481,544992186069606473),(1482,77078245444430637703028818),(1483,66526762426453),(1484,210562785665109),(1485,572025880273731646),(1486,4706034071859358359526735292186756),(1487,819750800968704151),(1488,105014636109975),(1489,117661166788679),(1490,1044962122310688903),(1491,1022420481855627428),(1492,124806919266468),(1493,9445800442560800989344),(1494,1148541614467629206),(1495,8449626707038779580580),(1496,12101424440460393652241),(1497,8523224525002509566087),(1498,5152261941744786387369497058590758),(1499,1144015472704266390),(1500,1135011021691650204),(1501,1031425481885761669),(1502,75264413961639477590433975),(1503,828762948898250902),(1504,69826371133488),(1505,1612349146651205670),(1506,4612231000717047078932),(1508,8560329696077853819015),(1509,1148541614467727510),(1510,117659959222405),(1511,9664077865),(1512,572025877991956509),(1513,9482639885311252045960),(1514,828762948696850495),(1515,9408668240540769550486),(1517,13208332683068834390054),(1518,69827377684562),(1519,208915733127260),(1520,7859218307238809895077),(1521,1121500773102297223),(1522,12544348966810663952413),(1523,1153061708312854707),(1524,117112082342021),(1525,1720444885033402430),(1526,210015244755031),(1527,1130533264211607716),(1528,12544920962996204355604),(1529,9298185943824139460677),(1530,1720444885033214014),(1531,4624934149143260406514033687306397),(1532,1148555906038276252),(1533,66524010659860),(1534,66524144902164),(1535,1031425481885687955),(1536,9408668240540568223894),(1537,1040505),(1539,7220787912409933663545093641322532),(1540,9445881522747390509238),(1541,14647106647829904506884),(1542,14648255077280830267396),(1543,222657480679500),(1545,17047142463),(1546,20804198453),(1547,20805238837),(1548,20805238964),(1549,824242854582960260),(1550,828761849185247365),(1551,100617462030469),(1552,120960574341252),(1553,109963377180735),(1554,633901773896644841369205645522),(1555,3691421716),(1556,4685896380921659506743),(1557,933473288399991893477915435078),(1558,1720444882952609847),(1559,187470289600532),(1560,564567155771016743521914978461),(1561,3136320334185749331972),(1562,3394583752915957219336),(1563,1148557009912316094),(1564,1032498819066746063026261762116),(1565,130307430383781),(1566,1878047778421514260),(1567,1153061709319749822),(1568,138003139313814),(1569,1261023840260128773),(1570,5192923331761277002917761473871892),(1571,193520556802139),(1572,16624611794786442849337348),(1573,56498842691394982334881363083191984149),(1574,153937332346899),(1575,1585335794821480533),(1576,170428463505427),(1577,30239120105480),(1578,1026932878649893029),(1579,1585336894333083733),(1580,193520556793941),(1581,130307430523052),(1582,38386973855493776128589844),(1583,1148540514956067020),(1584,12618969110135272095799),(1585,3394583749619435642900),(1586,13208332683067693391913),(1587,8254898231),(1588,21475287088),(1589,7674777890300112208007),(1590,1148557009912176828),(1591,1148536116574019785),(1592,1139527817807634633),(1593,1823973793681547270),(1594,99135643833552435346219033),(1595,15385147558008279416877),(1596,62871559003799854209179781),(1597,1531345375045763092),(1598,153934379556871),(1599,153936527171609),(1600,1589840493758890039),(1601,1585335794821406800),(1602,208915598639163),(1603,118209782145156),(1604,1720444884831576111),(1605,3320778767723590647824),(1606,1040449725718405270),(1607,4575283472122610548780),(1608,4575283472122811891761),(1609,21475229743),(1610,4575283472122610548785),(1611,13134568224769045602309),(1612,1040453574143418569),(1613,1153060607526084765),(1614,25390246441303524251942918),(1615,131407076245695),(1616,3547184),(1617,109959283286041),(1618,13909417045359224873001),(1619,1878069770868924493),(1620,29319956358351318570876972),(1622,1261054627659587589),(1623,2924665),(1624,544994935452770340),(1625,841829755485587614731245502468),(1626,13209454080476299665487),(1627,66522131365896),(1628,8120377352),(1629,1603340847884836932),(1630,14610258205025279508553),(1631,1603336998922854436),(1632,1914056232663302152),(1633,2515249074903823188992562502352900),(1634,9445872497403912167588),(1635,4575283473772683313201),(1636,37480722140567033904218156),(1637,210015244501051),(1638,8781695141208057897161),(1639,14094897809208564785231),(1640,107606942186589563183054925),(1641,8120377364),(1642,2621499),(1643,1783486482179801134),(1644,9445881522747927675086),(1645,4021840617514677665836),(1646,77078356174455572153204908),(1647,1589821251701587988),(1648,23689633800),(1649,436900847075663880),(1650,222105241526313),(1651,76473708490929757775700120),(1652,69827176415294),(1653,69827377766492),(1654,563003283896459293),(1655,968389382095954055),(1656,3547198),(1657,945824576877196547209141010476),(1658,4160954388),(1659,176473294143496),(1660,360328106927661064),(1661,108207052178234428346875942),(1662,1026937827123331204),(1663,125358621393043),(1664,1585335794821341201),(1665,1788082989398564889),(1666,2941239),(1667,563017030140674077),(1668,1824027674583752780),(1669,1148557009912430780),(1670,34088081891336),(1671,1585335794821480477),(1672,138001058799780),(1673,70126220933327874010955926),(1674,981902929958609095),(1675,139102516822044),(1676,1720444885033402462),(1677,636378257774015593834987724966),(1678,118211795820677),(1679,77380661434361466324443317),(1680,1040453574143320214),(1681,8560257638483815964807),(1682,70126220951332925597876358),(1683,136901614280758),(1684,1044949476249747589),(1685,70126110207823587592184006),(1686,1148557009911996597),(1687,463904850171002921),(1688,1144052860529148088),(1689,139654017458350),(1690,12987985061900918005828),(1691,21475221521),(1692,66526963810396),(1693,66526963794000),(1694,13209309965288424849455),(1695,13134644785966536564809),(1696,122060220809287),(1697,32946918275626545650696196),(1698,1607835650211070020),(1699,1396172513025081391),(1700,1612345298024800335),(1701,1765480330611507246),(1704,140202431144134),(1705,881501563282706316697627066372),(1706,4612231009513811648585),(1708,68727597662291),(1709,75264413966151874183225470),(1710,9408961004756541432034),(1711,1076486768202145926),(1712,828762948696744071),(1713,123709890928846),(1715,4021840609816753848364),(1716,1585320401457192977),(1717,21475876919),(1718,9445746397715132653728),(1719,139104932864184),(1720,140204444491960),(1722,1540353673946349638),(1723,77380587629359780612243669),(1724,633901773896644844117984641221),(1725,68915560935102388437778585),(1726,188024743510103),(1727,436900847076171858),(1728,999917328870596761),(1729,563003286044246099),(1730,828750302635237509),(1731,7932991765588678590617),(1732,905307647540011140),(1733,53332488675410),(1734,1035946125218201747),(1735,828746454143213701),(1736,7932928701997742432391),(1737,995348850271772754),(1738,1049447026616762533),(1739,101165808427143),(1740,553996086789505111),(1741,193520556761168),(1742,1121527164602982497),(1743,1121526065091354820),(1744,118211795796118),(1745,8117526769665295319205),(1746,9187519006128649724039),(1747,4575283472122610548773),(1748,846779399948766841137961443332),(1749,4058747620860099223622),(1750,1544791303614152742),(1751,8560329699926614810820),(1752,77380661294714143680905388),(1753,31133566480230643780583444),(1754,1031445275242807497),(1755,32644723813297375276466196),(1756,227054990278726),(1757,968391031162069127),(1758,12544240884268099248148),(1759,1603340847884836900),(1760,436900847076204631),(1761,68725987041367),(1762,572025880273862718),(1764,3800484194429417627686),(1765,1126026915805282482),(1766,169328482099220),(1767,572025877857493021),(1769,887312493034512518),(1770,153935184896025),(1771,1544804497686716471),(1772,120960574890117),(1774,9408884439714182586569),(1775,1477255999223545924),(1776,9445881514501254799550),(1777,8449545644995674964101),(1778,1387155418031472669),(1779,70126147096801536703266948),(1780,9445872502353392214173),(1781,125908377288905),(1782,8560329699926145007752),(1783,9335178530960543547549),(1784,136902687924377),(1785,9335178538108174377117),(1786,9445746397715132317841),(1787,2924853),(1788,118211594543254),(1789,1121499673456427161),(1790,4501446951832146821140),(1791,139102651064525),(1792,140754200355017),(1793,14295908557),(1794,30528992813381748808515604),(1795,1148544913002610895),(1796,1148536116775346326),(1797,450613),(1798,175926021529617),(1799,9187518998432538239112),(1800,1932084377014534152),(1801,1720444884832075831),(1802,140754200355045),(1803,140204444549345),(1804,122060220809351),(1805,130307430326444),(1806,122060220833927),(1807,8560329705975069728903),(1808,118211594215559),(1809,26297162171447533185081369),(1810,170432825581621),(1811,1153045214429700177),(1812,153936527040529),(1813,9445881521098660233422),(1814,1950128461331185702),(1815,314473646016437487651898409001),(1816,139102651064477),(1817,14698586267),(1818,138003609215111),(1819,9445872500153832145056),(1820,15385134050509878386741),(1821,8302034753246612496544),(1822,125908377215123),(1823,125908847075529),(1824,14765695123),(1825,1139534415481462938),(1826,9408852908469007302810),(1827,138554371571901),(1828,122060489285767),(1829,77380587633862830483792076),(1830,136904701313193),(1831,235303877836892),(1832,1040449724912705683),(1833,4685968444013859700798),(1834,75264155698215245596508328),(1835,68916188137913343383117974),(1836,2621631),(1837,193520556802135),(1838,69521425950599287018160262),(1839,122060489285782),(1840,7416419867933875028103),(1841,1013411081765462166),(1842,140204713124024),(1843,881490688558824548731148017732),(1844,126035018141776923609833493),(1845,121504155836510),(1846,1148557009039925461),(1847,8523224525002509721750),(1848,887310291930628229),(1849,1144037465621381325),(1850,1121522214787014809),(1851,1139548160517439581),(1852,1837521980522930254),(1853,544992186337902630),(1854,30829748465705265861550086),(1855,71335072983970160288530573),(1857,125906363785385),(1858,7859249834636969386117),(1859,71637415128354257066598598),(1860,153937332576281),(1861,1860038328989442086),(1862,139654017433777),(1863,66526292648006),(1864,7261914757906635710466344683380773),(1865,8120623157),(1866,886453927976544622506294968326),(1867,1040457421293019305),(1868,1842018980395655174),(1869,1878069770600489028),(1870,959366236768223379),(1871,1013429776953229513),(1872,123709689569481),(1873,9445881522748464226476),(1874,1860038328989499447),(1875,9445872513898734149806),(1876,1139532205316579349),(1877,63144577091463314241497409947485487110),(1878,999917328065290393),(1879,16040902799),(1881,235851553103957),(1882,170980367065173),(1883,3468379745758382317621),(1884,563017030140936221),(1886,3800466176181677662233),(1887,1564793),(1888,1860056471401291838),(1889,1603411766250586148),(1890,1261030437329993745),(1891,139103322169557),(1892,116010826244260),(1893,1544804494867841062),(1894,9335097462319832539309),(1895,125908511531209),(1896,12101555048698482335814),(1897,140754199945369),(1898,1153061705090981983),(1899,122060220588179),(1900,1400689311288770615),(1901,77077802650529023699435670),(1902,1148554809748234424),(1903,14093884498193632993367),(1904,940872212478506147679471779884),(1905,1585320401322975249),(1906,574474002033391393989526339718),(1907,824251651280019591),(1908,8560320698774741164228),(1910,136904768413865),(1911,210560033898532),(1912,1044945619904946245),(1913,1139547610023387289),(1914,9445872513899069669533),(1915,1153045214430617760),(1916,3137598),(1917,237503035449436),(1918,14295908421),(1919,9445881507354093740192),(1920,8301940153461960220805),(1921,13134545706772720951337),(1922,9445872501803636400285),(1923,544982288719847449),(1924,140754199961781),(1925,56494238584414953737772551930726752262),(1926,188022327394323),(1927,1540287703248609299),(1928,423386199433093140),(1929,633902378359523121287243940046),(1930,13208364209366677250121),(1931,1148557008368713906),(1932,846776247694729369),(1933,255042852133805447216663412740),(1934,1540287703248683081),(1935,999919528229519510),(1936,170427993604115),(1938,76473302878739515617616004),(1939,968375085693083795),(1940,139652338819167),(1941,9482775003198496850098),(1942,109957673000977),(1943,1148557009912447198),(1944,122060220457095),(1945,122060220211335),(1946,1040455223679312073),(1947,1720444884026613847),(1948,188022595969106),(1949,30830486416546749686530052),(1950,38386900045993434027507756),(1951,123709689569425),(1952,193520556818509),(1953,240187571441019956135555612716),(1954,136904567087273),(1955,1121524411662123108),(1956,126452360929359),(1957,901327947572958998693593579561),(1959,191870819483724),(1960,307037240588872628475169177628),(1961,21762140573662811898560516),(1962,17531416839961858464342022),(1963,423386199433125913),(1964,222122824097833),(1965,12101501009351378804804),(1966,1697917539570868262),(1967,11363649242107862130708),(1968,1153060608667254963),(1969,7822122094977765023765),(1970,954848886466486293),(1971,1067474069577007261),(1972,824258249356419222),(1973,999917329071923353),(1974,67103316016415098771914884),(1975,103915929854108),(1976,846777347407683748),(1977,1783478785128718412),(1978,8449433044008532385925),(1979,9408965508355497320620),(1980,222854899623056136557652131844),(1981,10920927384338698674184),(1982,30830929165428868883472390),(1983,7932928714643804045465),(1984,11437445230550093045801),(1985,1396172513494884393),(1986,1261054628464893960),(1987,13208364209365737611315),(1988,1337624618357661737),(1989,13245226167367962869833),(1990,121504155836496),(1991,100617461989529),(1992,572010484829044791),(1993,707149264204210312),(1994,8412539555860442194052),(1995,27203708975712865310138412),(1996,66498963746517840032841861),(1997,423386199433322521),(1998,124826276812127629019258942),(1999,38388006922700398239588400),(2000,31131795439656287464644612),(2001,107598198429891477224464425),(2002,1711436585126027349),(2003,1035941177416278183),(2004,208915733127276),(2005,34088551882788),(2006,7261357683376656168054850616082436),(2007,26389956952072),(2008,572025878461734967),(2009,309521886043794948981476966473),(2010,572025878461472816),(2011,1387164214124494889),(2012,1531339877957410836),(2013,1035941177416278159),(2014,12544240880419607224340),(2015,1540300898059345990),(2016,4612231009514147192905),(2017,169328750534692),(2018,14093884496543895789647),(2019,1585320401323122775),(2020,15385039467770274029593),(2021,7261357683376656186071449692422148),(2022,13134536697925339521029),(2024,12987985061900783788040),(2025,210015244632123),(2026,8302034753246343725201),(2027,143617668984422448746939432964),(2028,1711436585126060123),(2029,208915598770235),(2032,1585320400853270605),(2034,222109872152620),(2035,15385147574503235821645),(2036,887310292400414853),(2037,1612356293946564646),(2038,1540401503373287479),(2039,1612345298024652847),(2040,107606942186586264648097828),(2041,12545173132139743846429),(2042,14647097629632178044934),(2045,1148557008301703358),(2046,123625283092460846325055492),(2047,110629920931005530200457254),(2048,14093884498192559104071),(2049,37480242601799905253621788),(2051,14647975824962713960452),(2052,1711436586065633325),(2054,732949363068065805943653335046),(2055,103374078441400680801665031),(2060,846853755896494440585397215252),(2061,222109469458473),(2062,1387164214124421140),(2064,126045569810015116986081365),(2065,1387164214124453908),(2066,66526158168089),(2067,92369178271829),(2068,1148541615004565708),(2069,1139511323186667673),(2075,8560329705973257527431),(2077,76166975773729545813131288),(2079,828762948898177174),(2081,1387137825308483604),(2082,169328347611155),(2083,77380661434325182239359129),(2085,8120541225),(2086,103366478382843963881594898),(2088,77078356084380282143899702),(2089,846778190912257752118025691157),(2091,77075810226509984157606020),(2092,7261375016049396473581712483434500),(2093,1842001388075270148),(2096,1639370194458026028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4208725204d 0x19843ac89748e87 0x35466947599052 0xa142d187170eb2) (w 0x2f0a2d1c7431286 0xa7c5ca85a70f7a 0x20c08e47178322 0x14f406f81728f7b)) (q (w 0x1e344a888e30872 0x1ef443d8bf317b6 0x14ac38b8bd703ea 0x20b40c881b1116e) (w 0x2fe47418003082e 0xa1481d81571286 0x126460786c70206 0x1d0c4a181570eb2))) (q (q (w 0x1a4405a85a30e4a 0x132c033847d09ae 0x1347084759947e 0x2f6c1a981170f26) (w 0x6440d888b70e2e 0x2fe40d283250eca 0xc20b903b1dce 0x250c1988103050a)) (q (w 0x1d0c2d187250eb2 0x135c51f8691016a 0x2144033847d0996 0x69626b884a816b) (w 0x3a9a027c04f0219 0x181432c8331861a 0xdfc5fe45a38cc2 0x2612348c39f0bbe)))) (q (q (q (w 0x270c12981f705f6 0x1a246f282750ed6 0x1c5e07085df0f82 0x1c9640590250169) (w 0x1daa38bc4e70e2d 0x125c66a8d370bfe 0x17fc2d188288bff 0x56c40b87e709ce)) (q (w 0x119c23e84cb02ae 0x1d0e2f287c10e2a 0x416a3acce45074d 0x186c21c8271064e) (w 0x139c1cf841706f6 0x1fa47ea88308c37 0x23cc24b861b0ffa 0x1a243db89510f6a))) (q (q (w 0x1f0438a84e70bfe 0x132c23e84670bca 0x14b439287430006 0x17fe4328067016a) (w 0x21942ff85a31179 0x19c296847d0996 0x2d423387168b47 0x168e03385a30932)) (q (w 0x125c23384e70d21 0x17fe05a85a300ce 0x1cf436585550f59 0x38c067837f0ce6) (w 0xc1418083b30872 0x2444801828d08a6 0x119c00185ff09ce 0x654296850500ce))))) (q (q (q (q (w 0x1f043838251082e 0x1ed447987b712a2 0x379405a85a30bc2 0x178412887c10d12) (w 0x3dc2001c0b50b46 0xc45f40678302 0xfbc27d4003972e 0x299a05acc3f0d0e)) (q (w 0x81c31b41959372 0xc1659e87fe8603 0x202a1bfc6611179 0x90c346452d81b6) (w 0x20aa2aac76b062e 0x39ba2d1c0d5136e 0xb4c0f945ff84ba 0x1a461938f788c37))) (q (q (w 0x19f2001cc030005 0x209238bc0c901b2 0x14ac668472595fa 0xc5239ec8e312a2) (w 0x19d430147439912 0x10e421a80cf01c6 0xd4c5b6844e8ecb 0x1eb61d683808f27)) (q (w 0x2f6a3e2c25d0f89 0x15ba3f3cf1d1296 0x15b23fec57d1dca 0x1cac1c1482d96ca) (w 0x209c06a880c908b 0xa8418688be909b 0x9f4566884f8352 0x160c76e494384ba)))) (q (q (q (w 0x266e4a188509317 0x197421783a50b79 0x30744f349c98bb6 0x1d2c3c649d984ba) (w 0x22d40c88bdb064a 0x1ef42ff82a510f2 0x254460849b13b2 0x230c41388ad109a)) (q (w 0x2766741825d0006 0x14c42ed80bd0019 0x2f8c0d882cd13bf 0x25743e282e915ce) (w 0x97436d827d1d06 0x2042533cac102fe 0x299c77980950b46 0x135c45145a393b2))) (q (q (w 0x20ac06a881093b3 0xa145db89e914cf 0x14c457b89c893d3 0x3ddc3e287550362) (w 0x2fe404a8bd71372 0x2b0436d817f13d2 0x97474185a313b2 0x132c001844b0862)) (q (w 0xc6b88852812b 0x266c04a8857034a 0x105c5ee409589d2 0xc4db88c1034b) (w 0x215e60f89e68b47 0xc943c9804d0239 0x17fc45a87bd10f2 0xc456841710ae)))))) (q (q (q (q (q (w 0xc2d1884d1d06 0x260c5f945a3812a 0x190c45785c10a7a 0x6a415082ed11ae) (w 0x9f474189b7159a 0x17fe560816304ba 0x190e4578bf30a79 0x176c59483a31c95)) (q (w 0x1994595857d0a62 0x10c42fa85c10c86 0x260c0d28aa704ba 0x2b040b18e830896) (w 0x1d5c4718a5d0fc2 0x190e31c8bb711b6 0x1e4e40f80d51009 0x17fc32189e70e4a))) (q (q (w 0x2974471876d0fc2 0x5fc46d875711e6 0x2542d18ac1176e 0x213204ac8510c72) (w 0x1b6c60f88c320ae 0x6c44ef45a384ba 0x2f5c4dc8be30542 0x1b6c0bf89e917f2)) (q (w 0x3a0c4a185a31582 0x254428800304ba 0x168e17f8c5c812b 0x337a2ffc0031175) (w 0x190e20b8afd091e 0x11a41f085c1180d 0x54c5538ccb0c8a 0x238c3f0831902a2)))) (q (q (q (w 0x1d5c52e87150d7e 0x2e0c5ac88db0ebe 0xa8417681a5115e 0x58c56682150352) (w 0x3a0c4db8ac104fa 0x1ef631c825d0896 0x1a6c52a80a10131 0xf841d9839f2006)) (q (w 0x10e432284690446 0x1f84083815102a6 0x297435986bf12a2 0x2d6446d875f0eae) (w 0x1ef2050c41709d2 0x88e4a185ff012a 0x11a6560817f13cd 0x17d42748b99154d))) (q (q (w 0x97474185310bb6 0x112c07d80bd1c9a 0x48c1f08a2e8f7b 0x54c21c8645002e) (w 0x25443f0810702a2 0x1d5c52e86b30d7e 0x236c24c84870ebe 0xbc27480a116b2)) (q (w 0xbb40d2880b0f7a 0x2542ff8469082e 0x6c451c89de8143 0x2f8c15081078352) (w 0x2b0413e817f0142 0x2edc2ff825d1d06 0x161c59540a18c72 0x36cc2ed887d0c46))))) (q (q (q (q (w 0x22c412e88b90a62 0x26e400680bd1c9a 0x3a0c20b82a10f8a 0x58c12e86db04fa) (w 0x3a0c0838ac102fe 0x2b040bf825d04fa 0x22e46d9887c820f 0x22c40f1857d0b0e)) (q (w 0xe416489b9133e 0x58c0838be3035e 0x3a0c560827d0db6 0x17fc04a825d082e) (w 0x257204ac0a10446 0x17c2050c27d146a 0x2efc05041078b06 0x17fc111809515ce))) (q (q (w 0x198c498409584ba 0x25604a88508143 0x3bd20a8c65f1271 0x15f42f642238cca) (w 0x11a60be8ae887c3 0x25415982ab10a5 0x25945ef40958006 0xdec38b47bd8936)) (q (w 0x25448108a5d0872 0x1f1620b86ff0e0a 0x213620b8ac70871 0x23cc7528ca7171d) (w 0x1c3438780d911ee 0xbdc20b88c719ea 0x24e66d6845290af 0x236a4a1c4171b15)))) (q (q (q (w 0x2a624cdc4d51bae 0x4062352c4170d4a 0x1c144a886b114ba 0x12344a149c98dfe) (w 0x277e16f828293b3 0x7ca4f4c59d03e5 0xe8c2814a3995d2 0x9ec5d38a38955f)) (q (w 0x7840f28225146a 0x9ee4b2861883cb 0x398c13f8d970201 0x1ef440b410182ae) (w 0x105c22581010f7b 0x17c2080cd7110d6 0x1ef40ab812103b6 0x21ac43488590202))) (q (q (w 0x22fa080cd71082e 0x1ef645e8d7116ee 0x4024b2cb351165 0x4062ff80950f7a) (w 0x323dec09510c9 0x1aec4fb4a3980de 0x1b240b980150706 0x34fc29e839f0b26)) (q (w 0x9ec2e085f90a72 0x1e142ff81c30896 0x3d6c20b8a990e9e 0xc94246874b0e56) (w 0x293433e40159142 0x21da0b9c8cb073e 0x28e200ac101002a 0x97c78c410180f2))))))) (q (q (q (q (q (q (w 0x22f235dcacd03e6 0x160c4fb4015802a 0x562ff80151156 0x5251cc6751ee5) (w 0x369a00ac5ff1be2 0x1d9c29e85391eb6 0x2544471873d0e5e 0x14ac46487570eb6)) (q (w 0x135420b83251166 0x1dfa526c8a110ee 0x38ac29c84cb14ca 0x1f4431783a10b1e) (w 0x11f43524a658cbe 0xc94295835314ca 0x105c438889f114e 0x20aa563c27f0ba6))) (q (q (w 0x105c23e848f14ca 0x13341fe8da694cb 0x232c1c0853d0a72 0x23cc397878514f6) (w 0x299454c87490e9e 0xc94459852b06a6 0x35fa465c611082e 0x123c32f82f50996)) (q (w 0x2b1c465881910fa 0x184420b857d149a 0x9fc6b785d313be 0x78403787fc85eb) (w 0x232c43e4a65835a 0x197c5328a4d158e 0x174c6b782f50bda 0xa0c5d4827f146a)))) (q (q (q (w 0xbd64ef86110896 0xefc281c5030a3d 0x1f4431783a10746 0xbd617a88aa9197) (w 0x1ff4115806f03c5 0x3c640d685d70ada 0x25920d6c2df0d76 0x31b466e46bb82c6)) (q (w 0x29366a2853c8ffb 0x5417a86bb10ed 0x6b235dc0950bfe 0x22820d6c57d02f2) (w 0x254c54c4a659ade 0x105c412848f15fa 0x17b43088a651576 0x254e22581ad0afa))) (q (q (w 0x2b1e24784d51afd 0x254c40c887110fa 0x15f42f6865f035a 0x105c2258d6f0d76) (w 0x2542ff801505ea 0x6040f241ad9156 0x160c280810103cb 0x37c400a85ff035a)) (q (w 0x126c41240158bfe 0x3ec43e2828a8203 0x6b645e880b05f2 0x9fc1278877064a) (w 0xbd600a809510ca 0x1f1447e84330c31 0x93c14586ff1392 0xbe47d885f704fe))))) (q (q (q (q (w 0x21cc43088af100e 0xbd600a809505ea 0x219445e88571015 0x15f476e88be8a03) (w 0x3c74190875e8d77 0x21844588edd1e8e 0x105c17a850110e6 0xbd600a85ff012a)) (q (w 0x2284459848d0d49 0x21dc280c8bd0643 0xbd42f8857d1156 0xdec33a42f58bfe) (w 0x13943bf860311e6 0x17247d8853d149a 0x3241928417035a 0xe7a3e2c80b01b2))) (q (q (w 0x17240d648578e2e 0x5420b87c5135a 0x1aec4b241ad864a 0x219445e85ff035a) (w 0x6b617a8163012a 0x21da17ac0371e75 0x2d743af41ad835a 0x6b60d688aa8d77)) (q (w 0x17fc2f8857d0a01 0x6b64558877035a 0x22ca280c0d51099 0x202a3e2c66507c2) (w 0x3d8413f484d802a 0x11f447185390b1e 0x2cd4352875702c6 0x1f14295835308a6)))) (q (q (q (w 0xc942ff84170cca 0xf5c73c88a08a73 0x10e41c08f150e2e 0x6844a8872f0f22) (w 0x1a943f387570eb6 0x22cc1a9880b08a6 0xc9443285391c9a 0x542ff8095082e)) (q (w 0x18ec33e41ad835a 0x1aa41ad839f11ee 0x2bec581846709ca 0xcb420b8f110212) (w 0x22ac0d688768a73 0x22f20d6c5ff020e 0x22fc498866516ee 0x17fc0d687bd0142))) (q (q (w 0xe841a583928143 0x15c41158e8d1a66 0x1cc0d982cf06d6 0xb3e17e88d68367) (w 0x9f4141825f12f9 0x18ee4ec88a08727 0xe7a3dec8bd0142 0x1c5c44f86ff0e7a)) (q (w 0x93c01781b30516 0x9f400684e509be 0xb7c46a89871852 0x217c44e879305f2) (w 0x18e42c384170862 0x1f9e4cd88648f8b 0x6cc00647c58f8a 0x6ce16f88d5130e)))))) (q (q (q (q (q (w 0x3df4019803715dd 0x6cc40f8b2f0932 0x161c1bc8431113e 0xcac1db8db68367) (w 0x400c29c850091ab 0x105c0d9852b11aa 0x227417c86390c22 0x30a427284df1606)) (q (w 0x6ce20b885f05f2 0x1f140d984d51e21 0x184455d89c08367 0x21343de81b30b0e) (w 0x6b400a80950142 0x2ffc00640158bfe 0x1ef40f2807300fa 0x17fc0d68587002a))) (q (q (w 0x12dc1d3401590a2 0x26ac21a4095894e 0x6b673384348143 0x5600a82b90bfd) (w 0x105c54c893306f5 0x17043ea86148367 0xcac21a80a1137a 0x5442840a18b22)) (q (w 0x79637087d0802b 0x293a253c3471465 0x35c445f45018466 0x22a23dec8a10a73) (w 0xa2a3e2c8b91316 0x1d6c38387911f0e 0xbb42d38f1d0ebe 0x14f23eacc371e5e)))) (q (q (q (w 0x238c39d843904da 0x289453d426d92a2 0x1cee272834f11b2 0x5c43be82fd0e85) (w 0x1d4c34482752046 0x10e461e870f0fba 0x126c4de8e4e8e87 0x69445f484d97ca)) (q (w 0x1aac02a810a91ab 0x105c1928fc90e86 0x24ce33188d48e87 0x254e43282f911f5) (w 0xdda4b2c34d089d 0x25f61ca839907c6 0x24ce2ff89331179 0x30f24c5c5a70ae1))) (q (q (w 0x3d6c1cf40218042 0x3a6c2fc8e990e56 0x284192827b0366 0x3a6a0d9c417091a) (w 0x12344d088fd08da 0x3f1c0b9427b84a2 0x5ce07180cf082e 0x236c14683db05e9)) (q (w 0x19b217ac41708a6 0x94417a446d9266 0x18ee499863a85eb 0x32499c9330cd1) (w 0x38432149ab96c2 0x18ec55c89329383 0x26946f2446d88da 0x24ce26b8f108c77))))) (q (q (q (q (w 0x7024d2c48d1b15 0xbdc75b41c1844a 0xfb41c8422589ae 0x125c24289849393) (w 0x414c1bd8764944b 0x139c270895114ba 0x244475b86ff0e0a 0xdee20b8c2705ee)) (q (w 0xbd231dc63b17c9 0x1d5c3b7878d02e6 0x105c13d80a10dfe 0x123433b80e3019e) (w 0x5ce67b83168143 0x2b1213dc34d1ae9 0x3c7217ac0db1f92 0x105c17a87c515f2))) (q (q (w 0x3ff23b2c2b301b6 0xe7c138832d04aa 0x139c4d08c3d11e6 0x1aac3548497090a) (w 0x21d40848b031e22 0x36c20b876510e6 0x160c5714765802a 0x29ee07582a48f8b)) (q (w 0x202c2ff82bd1ae1 0xaf42f748d591aa 0x246c52f87ae95c7 0x203a573c2511237) (w 0x17fc23688d515c6 0x22ac2fb874291ab 0x1d0e00a80db117e 0x1f141f086390ec9)))) (q (q (q (w 0x11b42ff82b31262 0x11b42ff87c50e86 0xacc498887711aa 0x21923a1c46d0bfe) (w 0x543b2c0db184e 0xf823a1c8d50e86 0xbdc47d48d58566 0x1d0e3a188bc91f7)) (q (w 0x11b446a832110ed 0xacc23689310bfe 0x17fc3e288ab0bfe 0x17ba190c74308da) (w 0xdec42f47c58566 0x19da1bdc01510e2 0x6ce00a848d0366 0xdec0d980a110b1))) (q (q (w 0xaf449841b3802a 0x201405087fe86f7 0x11b40d9837906f6 0x17b2050c0150bfe) (w 0x22744028583057a 0x17fc2368417134a 0x211c47740a18142 0x28406d8abf10be)) (q (w 0x22f41908743002a 0x6ce1ad8f1a8143 0x262a190c1a10df5 0x3ad43d7437b869a) (w 0x9240f9446d89ae 0x1ecc46d46fb8496 0x6841ad8a8c8e87 0x1b4617786d08f67)))))))) (q (q (q (q (q (q (q (w 0x2d246ac3531235 0x18cc2ce84ad1372 0x13a4788491b92da 0x379456b8e889263) (w 0x1994450498b84a2 0x5409485ff0142 0x17fc05086111576 0x1d0e17c8742934b)) (q (w 0x17fc3e2886504a2 0x2b8e2748015134a 0x6b257bc7c510c9 0x2544471826d0bea) (w 0x9b615e8d6e835b 0x2bde2ff89a515ed 0x1f441d083a31e25 0x2bee527863295f3))) (q (q (w 0x2bf679785b91c55 0x9b6453826d1021 0x2c2e058870b03a1 0xaf46b883e1113d) (w 0x20242be85ea87c3 0x2002136c26d07c2 0x17bc2f582bd0b0e 0x11b4128826d11aa)) (q (w 0x2b8c4d285ff0142 0x23ec00a8af704a2 0x6b2050c01515ee 0x1082136c52b064a) (w 0x1bc419683e18f16 0x14ac7c482731c0a 0x113a236c25102d6 0x23dc479878b0c7a)))) (q (q (q (w 0x5ac19289a88c7b 0x26964d3843691ab 0x2ec236bc6d703a9 0x1b741f049a78802) (w 0x5ac29d87890efe 0x30fa1f0c2510a56 0x181432b8ae387de 0x17ce2c085f295ef)) (q (w 0x169c2658f8b0481 0xd4c3028657187e 0x2ca64d0901c8483 0x2354595c5c91359) (w 0x3c7246ac16b064a 0x13a43a146bb8d76 0x2cbe34482748e87 0x2cd60b588db0ebe))) (q (q (w 0x1d0a59ec5810bd5 0x3c942a6474384a2 0x6242a64b598a92 0x1142b74b5d867a) (w 0x1e447e68420808b 0x1bfc38188e315e6 0x2d86128816b0a56 0x9d2416c82d0add)) (q (w 0xcdc5234ad795ae 0x1d4c344901c948f 0x36c20b843716db 0x2d865b08f809707) (w 0x266c4314b8f85f2 0x25364a68f80972b 0x2e5e12882f91bca 0x1bdc2c787851b7d))))) (q (q (q (q (w 0x2e660b58275188a 0xb8c09a849f1669 0x1da43cf8f4b03ea 0x1e1412a8b831ffa) (w 0x1bdc1968dfd11e6 0x26b42fa86090de2 0x5ac2958b9904ea 0x127e06d8611082e)) (q (w 0x1e223b4c9731495 0x2cbe6df8a4b965e 0x2e0c23e86370b1e 0xbbc3624b3582d6) (w 0x1c1c7c08d471e42 0x26943a9816502d2 0x66c1288417086e 0x2a44100854a8d8b))) (q (q (w 0xdee0c8837a9707 0x3f2a5d3c225105d 0x2ea62e4825504a6 0x8944304bbf84e2) (w 0x29342e4826e978f 0x19f43a98e790d12 0x1cac7ad80571e16 0x105c0b583250eea)) (q (w 0x2642526c0cf01c6 0x293446a499186a6 0x9548264a4d882e 0x1aa44d088f304e2) (w 0x2f66243810f0d56 0x217a5eecef70dc1 0x8944314be58e86 0x122c23f8cf290c7)))) (q (q (q (w 0x2fce26a874d2086 0x2fcc13885c51f89 0x2ff6700887c97e7 0x21da5ffce0110e5) (w 0x3b0c6854c059c02 0x5ac4d285c9117e 0x269621b874f0f0a 0x2184603c2b50bdd)) (q (w 0x269445488070d8a 0x22842d184171266 0x8541ad87988b47 0x22a45188a4f0aba) (w 0x5ac2e4825504a6 0x168c13a827102d2 0x1d24344878b2086 0x168e20b84370ea6))) (q (q (w 0x20242f782b510c5 0x2e5460388088f33 0x202c603886490c7 0x218c518cb8f134b) (w 0x301c42f486381b6 0x218c44f80b1171e 0x96c6038bc690c7 0x36c3cc4b95913a)) (q (w 0x2bdc1768b608f33 0x22fc1d389a516c3 0x217a3ccc0db0f32 0x2c44538c0716c2) (w 0x168c3cc889f074e 0x11f425684c1180a 0x4a444e47999156 0x30142d1879910c6)))))) (q (q (q (q (q (w 0x16d452745a388fa 0x5ac43088b11d46 0xb84138827504a2 0x18145cc88b28f33) (w 0x2d8620b8863917e 0x2d84458860515f1 0x4a44504af98896 0x168c6028af91733)) (q (w 0x18141ce83e095f3 0x38c45f88b3134a 0x2be4602839d81b6 0x168e57c8b950b46) (w 0x36c518ca311165 0x2be460285a31156 0x2be62da8ea28b47 0x20825b6cb6d1155))) (q (q (w 0x2db45b0889d14e6 0x168c6028b99082e 0x29cc070882494e7 0x23dc48845a38b46) (w 0x3a8c3788c2310b2 0x1c2c17087990b6a 0x12e4700887d12ea 0x218e20b88630f33)) (q (w 0x55c2658f11100d 0x1f441d08b251c56 0x218c43988b10c0a 0x2cd23ccc4b90f32) (w 0x14144598a31093e 0x201a431c799093f 0x1d0c49888611de6 0x168c3cc8c0510c6)))) (q (q (q (w 0x1a1e2de86868f33 0x201a431cc0516c1 0x21843598ef30212 0x105c21b86c50ea6) (w 0xe847538686900f 0x11f44ba87d11ede 0x22a44588605100e 0x22aa403cc0510c6)) (q (w 0x1e644038c05093e 0x2eac3e8449f8b46 0x18140ab87998c5e 0x12e47008bfd1002) (w 0x232c5928bdc900f 0x12e443e881102ae 0x55c1ce895490c7 0x385c3e8858d164a))) (q (q (w 0x112c40388630c0a 0x168c25c849f01b6 0x9447778970873b 0x148c42c85f50996) (w 0x5ac0ab8ef31196 0x36c7008bff1002 0x2182403c6390972 0x28c412d8ef30e86)) (q (w 0x36c225839d100e 0x38441285a3093e 0x301c5d3439d893e 0x1fea24fc9330ff6) (w 0x147c0ab84cb1e22 0x18bc3e883bf164a 0x1fea2d1c4b90c0a 0x1d0c498882f1de6))))) (q (q (q (q (w 0x3ff22d1c5a31086 0x6b4479839f065a 0x138427386790e7a 0x42478886ab0d52) (w 0x20ba0d6c52b082e 0x6b43fd8ef3184e 0x168c4098e011076 0x20c424f88371072)) (q (w 0x2c9477b81e4835b 0x2e9c41b81570972 0x3843fd8813180e 0xe7441881ad01b6) (w 0x29c114824c835b 0x3ca478841e5815e 0x894435439d8896 0x127e02f8af4844b))) (q (q (w 0x13863328b991601 0x2cf443b41ad835a 0x19e630489e88b47 0x229a2d1c5a30359) (w 0xe76332865f073a 0x8964088e750449 0x197c453887d073a 0xe760d685a30cca)) (q (w 0x246a112c22510f9 0x130431747438c0a 0x40a429148078b36 0x89445348399dee) (w 0x36c2d186650cbe 0x3f92112c1ad073a 0x24c4405439d8e12 0x228443b87e71cea)))) (q (q (q (w 0x39d45f247e78cca 0x1f9c09480b110e2 0x6b411285a30cca 0x6b652f84508163) (w 0x2efa058c0b110a1 0x1e448218439064e 0x1d5c3ad868912a2 0x22cc1a988c90ebe)) (q (w 0x105c46a88ab1c2a 0x168e03288ce844b 0x1f9e70a8a4d1155 0x90612082ed1f01) (w 0x11942af819d0d21 0x3a8c1fc80b50b4e 0x293c170850b061a 0x10cc12088650e86))) (q (q (w 0x1e443b688ab1896 0x1c1c4a8826d0e5e 0x1d7c3ab875b11e6 0x1f9c45983531192) (w 0x105c22588bf104a 0x89406780e10a0a 0x202a112c83d09ae 0x385445542419e22)) (q (w 0x1e623a1c41711aa 0x209425c81571c2a 0x1d0c3ccc0e1034e 0x89445f88a10c0a) (w 0x20ee0ab85268fcf 0x293c31986790c6d 0x3bcc26582408cf3 0x12e4613886520a2))))))) (q (q (q (q (q (q (w 0x3022120c8a11156 0x3bcc0ab8ef72052 0x201c11182d90972 0x235412048638c0a) (w 0xc9c5d44241882e 0x30f43c890431bca 0x1d7c3ab875b0d12 0xe942628ea6864f)) (q (w 0x30dc71582330742 0xc9c22784cb1e5e 0x10c440f889f06a6 0x202a262c605082e) (w 0x1d4c77986b30212 0x11f4362891510ca 0x3cbc61b82331d4e 0xd4c193844f0996))) (q (q (w 0x235430288b3104a 0x2bdc3434327882e 0xb8e16482e28d0f 0x90612083270989) (w 0xc9e61b8af72051 0xbb44dc8eb70e6d 0x9b412d8807064e 0xb8420b88c90eae)) (q (w 0x2bf2111c6050446 0x2c2c40482230996 0x88e45080db0c0a 0x88c431858d1c2d) (w 0x88e12083791142 0x3bcc1a98ae7102d 0x88c0e8881f1046 0x1f9c45f824101c2)))) (q (q (q (w 0x2fca111c83d044a 0x1a243f08679042a 0x1d343af8a5d08fa 0x105c45983531192) (w 0x105c46a88ab09aa 0x22844e08743104a 0xd1c5ac42258446 0x96e0328fae8483)) (q (w 0x254461e8bd91229 0x202c032810f0d56 0x24120426d904a 0x16741808ae8864f) (w 0x202c03286ba8603 0x3b2a262c4171166 0x219446482510336 0x148c26586bb9166))) (q (q (w 0x12e42628ef302ae 0x1bc46f244c5882e 0x21941a982510c7a 0x18f620b88b3104a) (w 0x18f2362c2511bc9 0x1d0c262826d1de6 0x88a112c223044a 0x69c112426d9732)) (q (w 0x1fd43958bb0898b 0xfdc1d3840f0eea 0x55c192883b1dee 0x209445586070972) (w 0x131470a80e10f32 0x1eea262c26d044a 0x209435d84b902ae 0x9b426281a71de6))))) (q (q (q (q (w 0x88c20b822501c2 0x2c442884e1107a 0x88e25c86788163 0xf3a112c5b516dd) (w 0xcdc260840d0122 0x1da4541426d8b36 0x131605888ba866f 0x10ba270c5b31201)) (q (w 0xb4c060c0c108ee 0x3c7a169c26314b6 0x9747ba447789ee 0x1aee0fd8cc88c7b) (w 0x2cfa39bc41d1e71 0x34c66947438936 0x10860b584208e9b 0x386a3b4c2df130d))) (q (q (w 0x176422385470416 0x12fc13e85d30c6a 0x3c123ccc2df0506 0x34b445f47bb9bd2) (w 0x218e23e8b028fcf 0x35c2465c6651c01 0x218c75348cf8576 0x42e032810a90c7)) (q (w 0x2ed246ac8f31fd9 0x218a48dc44b1826 0x132c7978c3f0466 0x197c30284171e22) (w 0x123c4ca87f890c7 0x218c405493188fa 0xaec7324863917e 0x2c445f886312ab)))) (q (q (q (w 0x40ac321882490c7 0xabc53289331016 0x2192321c8630162 0x218c3218933923e) (w 0x22844c888b28c87 0x190e050864290c7 0x10824b8c061021d 0x15724bac78b15e6)) (q (w 0x190c2ff49c18366 0x65602381948bff 0x1aa2321cd050ab9 0x13d46b649e993da) (w 0x28c612e904693db 0x2b6a19bc337062d 0x2b1c3fc4a4d936e 0x26dc20b8a4d1022))) (q (q (w 0x1e4e15789b70f26 0x29740d984df08a1 0xa3c37f87050e7a 0x2a3239ec19b0eba) (w 0x22fa3aec9390b92 0x2d1249cc8651336 0x34324cdc36b036e 0x247c42f49b780be)) (q (w 0x1e4c49c4a4d914e 0x17fc0588793149a 0x3ca449d85108f27 0xfdc45084170896) (w 0x10bc1d283770722 0x3ac6ca86230bb6 0x1b6c13e87a51ac2 0x2c412e8ac1176e)))))) (q (q (q (q (q (w 0xad454784310896 0x301c73a87610a62 0x24cc45f46238f26 0x1db439246238c46) (w 0x3ca445f845111e6 0x1c9681584170896 0x13a417f86bd1139 0x229c40f800d0c7a)) (q (w 0x3ac077872510e2 0x188c058902b176e 0x2932311c793056a 0x2852311c6231272) (w 0x135475986bd8e26 0x188e31188a31186 0x22ca392cadb1015 0x11f46c547938336))) (q (q (w 0x197c3028417132a 0x2b6c4988d8a8f4b 0x18142ff84170f4a 0x2554311865f098a) (w 0x131645d8623098a 0x357203ac0750231 0x188e29785750b66 0x63a262c4c51141)) (q (w 0x2b045db86db168e 0x2c422582af04ba 0x18241058bf68f4b 0xb7c64d8637198a) (w 0x24c633284b91be6 0x2c449887a50609 0x35ba182c5ff098a 0x280440047a58576)))) (q (q (q (w 0x1fec06a88129267 0x13a456d80fe8ff7 0xbe43328e011266 0x208a07fc9310f4a) (w 0x35406488210e7a 0x19c239ec41701b2 0x20240cd84e9035a 0xbe43fd80ff0e7a)) (q (w 0x24c43d2830514ce 0x2c426285ff082e 0x174c693827c81ff 0x6b63928df305be) (w 0x150c182c6650bd5 0x12e416f8cc50c6e 0x247c533473d8cca 0x13142ff81ad0e7a))) (q (q (w 0x21920d6c0ff0162 0x66c48d473d9de6 0x247c21888431172 0x3bcc2f987ab0e7a) (w 0x199407f81ad0576 0x3cba07fc0b1098a 0x37cc56d41ad8996 0x3fc3d2880b0c0a)) (q (w 0x2c626285ff0162 0xc3a07fc0e1102d 0x13167b786870592 0x28605080b11175) (w 0xd1a058ca350725 0x2821c4c3890776 0x175c15140a18006 0x17ce1b5800c8727))))) (q (q (q (q (w 0x17fe405808310ed 0x42219bc2ff066d 0x2b5c087473d920e 0x18fc38d8a1e8f4b) (w 0x1ddc3f18f4111be 0x284443463f8b86 0x95442382728e37 0x1fee20f873c84e7)) (q (w 0x241e45d83051141 0x20f44558b291589 0x368a48dc80b10a2 0x17ac2a4820b0c52) (w 0x221c498c339142e 0x24ce2ba852f0142 0x19147a083f90739 0x245c26a8f370b46))) (q (q (w 0x43c35987770d52 0x8e44c2439d80ca 0x7cc241825b058a 0x11f433c8301104a) (w 0x168c2868f4107f2 0x2aec45f822509ae 0x26843bb9043073a 0x19408786ab0d66)) (q (w 0x14bc308887710ca 0x24cc6ce85a70aea 0x22ec48d8575120e 0x96e4058851107a) (w 0x32da180c427132d 0x1f2c489439d80ca 0xbb455e46798c0a 0x96e669825a8f97)))) (q (q (q (w 0x7ca483c3dd1e75 0x96c405491b836a 0x24ce0b4900c84b7 0x24e62cd833f0a9d) (w 0x24ee55384e91af9 0x18fa4aac57d1dd9 0x265626a8451083a 0x96e12d89551175)) (q (w 0x280613885cb0e79 0x2192113c22703e5 0xf8c2b9425b84b6 0x26845004a1f9a66) (w 0x1ec2500c1090d56 0x3b0435447b18362 0xbfc27481090e7a 0x96e669825a8e7b))) (q (q (w 0x1984385867915f1 0xca44c94a4d8962 0xd224c9c1710b9a 0x96c4054a5f8776) (w 0x2996129827084b7 0x3efc745837b12cd 0x1aa447b87ae86f7 0x96e12d82510212)) (q (w 0x1354479891706f5 0x96e12d885086f7 0x202a3d7ce0110e1 0x12fc57d425b84b6) (w 0x11243ed890e94cf 0x2aba3edc4bf132e 0x169c4b44a738742 0x25a674b89cd069a))))))))) (q (q (q (q (q (q (q (q (w 0xe9a4e6c92f1175 0xf7466b4aaf867e 0xf7622a8967181a 0x2af602a835511cd) (w 0x241a562c0331e75 0x11544b3806500a6 0x88446f4907821a 0xf761ee896708a2)) (q (w 0x1f8c3828a5d1275 0x273246fce250e0e 0x298249dc86512aa 0x385459b496789aa) (w 0x27344508a618cca 0x241c359863e958f 0x107448b80c701ae 0x20f447984d508a2))) (q (q (w 0xdac3bc463f8aa6 0x15ec1cb83990886 0x11f41fb88770ef3 0x1434288804d15a2) (w 0x13543b686a9021a 0x2e94006463f8c7e 0x112401285d5084e 0x1de62bd87790886)) (q (w 0x24ec4e6863f04b5 0x18fe46f871b158e 0xf76479891707b9 0x2bb2483d0370019) (w 0xbcc67243dd87ba 0x214249dc31d062e 0x2934432463f8c7e 0x18fc45f88251142)))) (q (q (q (w 0x3062526c25b01a6 0x22ec2f187c10e0e 0x2cda526ca4d050a 0x299a563c4b11c7e) (w 0x181425f867915f2 0x284526888695af 0x18fe31f88be949b 0x1ed447984d708a1)) (q (w 0x2c144cb84150bc6 0x293645d825b149a 0x2b12573c5b3155d 0x2b16228845309a6) (w 0x29360508a4d110d 0x197c0698ad71049 0x2bd6705885e95af 0x2be61d083a309f5))) (q (q (w 0x197c6ce85b514cd 0x2bd457c87d10c0a 0x12fc31982d91812 0x181432f8ad7104a) (w 0x34c2258a610c7e 0x96e38d8a4d04b6 0x214216ccc730da1 0x1dcc72d463f84b6)) (q (w 0x1a84073477388fa 0x18fc40540e78cde 0x19be20f84508c7f 0x3d0428886a71979) (w 0x293657c8c088d43 0xe9a56bcbcf1079 0x1dd257ac3bb07ce 0x283c13a4af9965a))))) (q (q (q (q (w 0x25847db4a0f83aa 0x2bee1288fb692c3 0x2bf613a82551939 0x1082580c4250881) (w 0x2bcc3c88f5f01ba 0x94437f87031342 0x94406989a2960b 0x2c2e2ec82a09347)) (q (w 0x17922ccc79b0b31 0x23dc46a479b9eba 0x2c9621285da91ab 0x1ff256ac1ed15a9) (w 0x53c7af4b2d85c6 0x36fc3c486dd0d12 0x66c128816b07c2 0x2cd60698a0087c3))) (q (q (w 0x2cfe15081911b91 0x243635488f31219 0x211e06988471ebd 0xe125acc0d30f49) (w 0x171c3214ad395a6 0x1f52321ca8d051a 0x23d432184cb0b96 0x190a3eac3530336)) (q (w 0x11223aec75d0b96 0x181448987d1078a 0x2a360cd8bda91eb 0x1d7259dced51675) (w 0x10942214b618336 0x1d725cac4b116db 0x110a3aec19b06a6 0x13d428f83e71202)))) (q (q (q (w 0x6dc1b785729733 0x101428f4ba78b6e 0x2e545cc83a69753 0x2eae205851e9733) (w 0x2d62576cea515d9 0x2b545964bb182d6 0x2cb657b8ed3180e 0x1aa42d981ad1d49)) (q (w 0x217c3ea810d113e 0x1945d8884b1a5a 0x39920d6c89d106e 0x6b44d1884b0572) (w 0x12fc40f8af705da 0x12c46bb41ad9622 0x1c0c02f8cc08fab 0x23cc1a68c609097))) (q (q (w 0x644354857111ee 0x239a44fcaef021a 0x13d42924bb589d2 0x25364a68afa977f) (w 0x7c672900f0cf5 0x9d42e5825304aa 0x7e0b58fb70eea 0x1a2436e87b70ed6)) (q (w 0x178c3da88f30f82 0x2f663848ce4978f 0xff4249c4930a25 0x2f9611c831a97bb) (w 0x1a9c5f9c7092035 0x17f44648aac97ef 0x32440ea4aad883a 0x5b402e853f070e)))))) (q (q (q (q (q (w 0x1c2419180570cf6 0x5b66ec8f9480af 0xc2448587c313c1 0xe1e2958cb48647) (w 0x1f0e46a876d1cb5 0x1db2485c2fd17c9 0x25941c849e191aa 0x25966388081082a)) (q (w 0x7e455801f10a1 0x1a2436e87b7107a 0x1c5418e87b511e6 0x15a5f2c5e70f82) (w 0x21dc7ac866f07f2 0x1844518896510ca 0xc744558bcf07ee 0x57c58680ae80af))) (q (q (w 0xf341e280571016 0x181448984830fa2 0x20f45e788bf104a 0x1acc286851107ee) (w 0x23cc3db88e30dba 0x1efc4ad87310f6a 0x1f0438a831d046e 0x135c5f287bb0bce)) (q (w 0x1eec41240578ee6 0x20f400f8bf70ee7 0xc742888f411486 0x1a2436e87150f6e) (w 0x23cc3df895b0f82 0x1ed448b84d51996 0x214200fc0570bce 0x80c12640578ee6)))) (q (q (q (w 0x1dce20a8450849b 0x26141fc8db510ed 0x2d4232842505e2 0xc5c2888f4105da) (w 0x8e411f871512b6 0x178c3b587c10f7e 0x39ac41e801f0896 0x1e6a00fc8bf09ae)) (q (w 0x2ab420140b58336 0x3f9452187450e12 0x256c18b85111e82 0x91438a88f3122e) (w 0x1f043da87bf047e 0x20f426a85e30ed6 0x303200fc8a1003e 0x1282232cf95001e))) (q (q (w 0x1dcc22144a19e9e 0x3edc57e87748e8b 0x14c661477382d6 0x310a3cdccd3021a) (w 0x1640c647bb80b2 0x2596250850c9227 0x178c3e087151eb1 0x290e20a84429463)) (q (w 0x23cc518846510c9 0x1c245e388510f6a 0x3d0428684830e72 0x11962f187bf12b6) (w 0x21dc0b68f5910c9 0x1f0438a870908ca 0x1434241847d1e82 0x21442f187bf12b6))))) (q (q (q (q (w 0x290c227416d978e 0x1ed4479816d07a6 0x143423e8511107a 0x5b62f187bf12b6) (w 0x178c3da88f30e89 0x1d165e7876a88cb 0x5b441284bf08c9 0x119611c89c682db)) (q (w 0x11520b6c4d702d9 0x1942014a3187a6 0x1d042898aa5021a 0x1f04359869f0f36) (w 0x1e6e2f187bf12b6 0x1acc40587bb1462 0x3d043da88f30f82 0x120c2f187bf12b6))) (q (q (w 0x256c308850d0a22 0x20f426b85e30f7e 0x325464b4a3182da 0x1e6c02c8acb021e) (w 0x238c3e086dd0d66 0x14fa3cdc5e30f6e 0xeae28983af0756 0x284308873712c9)) (q (w 0x1efc4ad87b511e6 0x23aa4b2c5e31462 0x2a962888a4387a6 0x23cc5528f4112c9) (w 0x178c3df895b0f6a 0x5b43cd880a92cb 0x2594266883d09a6 0x339c428479b8c22)))) (q (q (q (w 0xeaa4b2c16302d6 0x1e6c4128965197e 0x238c4ad816d1462 0x17742f187b70f7e) (w 0x8fc18e416d907a 0x5b60b688aa8757 0x16c23cdc5770731 0x2dac2e38559032e)) (q (w 0x1e2c47988c906a6 0x23267c78850832f 0x65c806816302d2 0x1e9c606800100ba) (w 0x20f438487390d9e 0x135c479863910ca 0x366c24183f90cd6 0x14142ee88d51cb6))) (q (q (w 0x2f743da87c10dba 0x65e2f387bf12b6 0x7a367c35308a9 0x143200fc505032e) (w 0x21da0cbc4cd0906 0x36241c8401f803e 0x36d420a844f069a 0x144423e83f71bb2)) (q (w 0x256c3da88f30a1a 0x135c71e83390f7e 0x5b42f3801f0f4f 0x259620e8450803f) (w 0x14447a083f91ea2 0x23cc05086110a1a 0x21dc3df895b0f6a 0x1e9c00f85e709ae))))))) (q (q (q (q (q (q (w 0x36a200fc5e702da 0x20f440583f90f76 0x23cc3e086b310ee 0x3d0428881970f6a) (w 0x5b62f387bf12b6 0xf4c01981b31e75 0x334c475810d018a 0x1ed447987c10d66)) (q (w 0x1eec3df895b032e 0x1f04359883d1016 0x1efc4ad8f410a22 0x7c0b683790bce) (w 0x1cdc7a8401f89ae 0x7c05086111486 0x14343da88f31e82 0x179c3df895b0a22))) (q (q (w 0x3744c9401f89ae 0x2c615b80b082db 0x1e9e2f388d50f69 0x21420b6c16d1b51) (w 0x65c0b640b18162 0x65e4b284a082db 0x2c450a825d109d 0x1a2438a816d10a2)) (q (w 0x23cc3db88e30f82 0xfe47a082b10f6a 0x179c3df895b0a22 0xfe44558865032e) (w 0x23cc00f80a10c22 0x14342888f410f6a 0x1e9c2f387bf12b6 0x3084077811c8163)))) (q (q (q (w 0x21dc158816d9bb2 0x11f408188650bfe 0x179c3df895b0a1a 0x2c600f87a70162) (w 0x1ec42348195117d 0x14bc2bc89691d2e 0x219415886cf1166 0x1ed448b88f30896)) (q (w 0x2c400f83790bce 0x16141cc41958f4e 0x17fc43b8339032f 0x20c0cb44698206) (w 0xfdc23441978672 0x1efc4ad801f0a22 0x2c60ca80b10bce 0x2f6c36f821f1a95))) (q (q (w 0x5c19941959e2a 0x2c2199c3850702 0x31c33e40b189ae 0xdf422a438581ae) (w 0x11a65ee8f730a22 0x11541e984831985 0x17fe288850d1e82 0x17fc7b983ff0925)) (q (w 0x19cc347846900d2 0x1a600980c50cea 0x15621ffc0b11015 0x3d42226c5c7089a) (w 0x1d3439b88eb06b2 0x18442f287b511e6 0x14347a083ff0142 0x179c3df895b0a22))))) (q (q (q (q (w 0x1a420f800488d3 0x114422a80130066 0x1efc4ad810d0212 0x1f0435987b511e6) (w 0x2840e180698bce 0xffc00f84690c22 0x135c058863f1166 0x2c413580688163)) (q (w 0x1844050801f0386 0x285a00fc4d707fe 0x7c45040698b0a 0x2c65e7831c803f) (w 0xffe3e086b318fd 0x198447a44698bce 0x300c00f88bf0962 0xd6e1ad84548927))) (q (q (w 0x17fe1a98f0f1f59 0x2e62347c1591fa9 0x39b42cd84b10cc2 0x300c249801f117e) (w 0x18d461d8280803f 0x1b3e1ce88768927 0x153a2a3c5470501 0x202a36fc189068a)) (q (w 0x1a2457d47b198fe 0x213e54687950f77 0x22b441f88b510a6 0x20fe2f5801f10f2) (w 0x21dc41e88631575 0x7c308883f1176 0x214e00f88ba907f 0x20fc4298a8f10c9)))) (q (q (q (w 0x1e2c2ff483f8b1a 0x16c3b685ff91e6 0xd4c513851100aa 0x20f475e880a90c7) (w 0x21dc450883f1166 0x21e633288ba907f 0x163443c85eb10a5 0x20fe41f801f10f3)) (q (w 0x1f9a45ac35311cd 0xd4c5b0886509aa 0x202c4508065116a 0x1634429883d13ee) (w 0x35f241fc8b3107e 0x22d626a8a2d1bae 0x21da4b2c2f31309 0x20fe00f8879107e))) (q (q (w 0x1b5e03186d70a21 0xf7639e80d107b9 0x1aa435988f31329 0x27846cd473d821a) (w 0x91420086d690f3 0x43446a86a88daf 0x1f9c432896980ca 0x29323f3c63f1016)) (q (w 0x1f463e8863305ae 0x1f423f3c7e71079 0x1f9c43b47d18c0a 0x217a3f3c83f10a6) (w 0x229c69687d1035a 0x18fc3f387af100a 0x6b641f88530896 0x12a425d8b2d074d)))))) (q (q (q (q (q (w 0x1ebe42988f5097e 0x1f4618e895f1f6d 0x6b60d687af117d 0x21940b582f91f55) (w 0x301c41e88ab10a2 0x6b441f88530c7e 0x202c032873c8f5f 0x1941ee47e790ee)) (q (w 0x20f443b88251016 0x1f6c76984d50aa6 0x214c0d687af107e 0x380c62a41ad9142) (w 0xa0c6fd85d9088a 0x17646ca827e87bb 0xb7431584430892 0x1f9c45f43dd87ba))) (q (q (w 0x210c17c882e8f5f 0x37bc1e284928fb7 0x265c22485d10bb2 0x210a249c4bf05be) (w 0x202c56887af0e7a 0x20c43f3887c8e7b 0x197c41f85530e7a 0x1ebe09488508e7b)) (q (w 0xf7615d83dd13ed 0xf7430887af1575 0x214c0d688a10e7a 0x6b4530883e835b) (w 0xc8a0d6c01f1176 0x3cc4b1432389d2 0x13a6279845a87bb 0x1cf668986530ae1)))) (q (q (q (w 0xc9470285cb1359 0x3e9c15347af82d6 0x1ee63dc85e08fcf 0x2a22402c42308b5) (w 0x286c21b482f85fe 0x23d62bd856a907f 0x185a0c9c1931fad 0x1224073495f8b1e)) (q (w 0x122633a87390c06 0x282416381650325 0x4dc18b870d1502 0x75c06e80cb04a2) (w 0x198c45f8a830bee 0x209445e88a104a2 0xbdc15e883d1092 0x222065c2b510ca))) (q (q (w 0x171c22740dd8772 0x6ea09bcd4907aa 0xb1e2b6856b0092 0x4ba4c9c66119b1) (w 0x18cc05c82cb027e 0x181c2148e4308ba 0x28444a84a50a46 0xb2e6578cba825f)) (q (w 0x221a4cac29b0ad9 0xaa2097c12f172a 0xd8422d49e18092 0x285e2788ba89413) (w 0x2a4250dc3251975 0x2822513c54b0412 0x34a40064a0989e2 0x10141b084711dae))))) (q (q (q (q (w 0x246c2b94a2d89e2 0x13c46b6491b8a5e 0x116c2ea85729463 0x29361f183a69487) (w 0x37d2530c40f074d 0x13b40974a8d89e2 0x2ab600380f8954b 0x422565c06519c1)) (q (w 0x28ba009c10d0026 0x4c0868d010062 0x256c628828f09a6 0x1c4c47b8ea50d5a) (w 0x370c18b870d0e22 0x2b462798ffa945f 0x18dc31a86050cd5 0x14bc2ba856a95fb))) (q (q (w 0xc4019855c961b 0x8f46454031821a 0x2174050885a847b 0x2cb62ba854c90b7) (w 0x2d8626b849514ed 0x65235dc2f10d75 0x1e2c69f8f1d08d6 0x1aa41ea88e311e6)) (q (w 0x239c0868ad30d56 0x1542235c3530a56 0x9c40b185c512be 0x24a478e455184ea) (w 0x1aac35489a111e6 0x2202494c0d30212 0x2142440c0a1003e 0x2b64428495f8db6)))) (q (q (q (w 0x2e56059883496d7 0x2e663d785c71f79 0x2a025e3c4f918bd 0x2fde1288be582d6) (w 0x1c7a3d6c3b30f59 0x11f430e4bfd89e6 0x2ffe18f85370892 0x30166a483510701)) (q (w 0x3b6a608c4b71c75 0x3fd2609c3ed07e6 0xd5c2af4c19819e 0x132c6a04c1d8342) (w 0x309e1f18374983f 0x2e62181c3030d2d 0x17145fd469781b6 0x1bc44ba86f69733))) (q (q (w 0x12cc224497584a2 0x2c4e2798b129853 0x2d142b68e1716c9 0x35645e24c378aea) (w 0x12cc4c74bc58936 0x30fe24286189877 0x314414580551891 0x1ab4380810d0026)) (q (w 0x32406c867a8e03 0x15ac11885be9887 0x1947c24c458ade 0x312e2bd8d249893) (w 0x3ef2628c5811465 0x315620b810b0ea2 0x2eba103c20716cd 0x17144f84b678402)))))))) (q (q (q (q (q (q (q (w 0x10747ec844e93e3 0x2ebe2788e18889f 0xb0a62ec4ed1c31 0x3a0c0c486df1c8e) (w 0x7342a742c38a5e 0x109c16841cd84f2 0x182c5924c5f9d3a 0x31c6330812e964b)) (q (w 0xc6a644cee91465 0x32648cce50da2 0x31c339406b80d6 0x14ac7f78d3c992b) (w 0x149c2778e9e992f 0x326e33185231dee 0x2b2620b8ac911dd 0x32ae2bd83631a55))) (q (q (w 0x151670185450889 0x23f43604caf8506 0x1ddc3b786890d83 0x23f44fe8fb6997b) (w 0x268436049fd9342 0x2cde3ea8b368d83 0x17441e28d790bd5 0x243e2218449121e)) (q (w 0x2544471894f0869 0x16c02a85fe929f 0x75634281d48bff 0x1a16269834f11cd) (w 0x32fe1fe84910a25 0x1122660c19b1611 0xce46f34cc38056 0x332e355810c9993)))) (q (q (q (w 0x2c6a664ccc91bd5 0x190a22bc40108ae 0x330a321c19b06a6 0x2a2a5e9c02317a6) (w 0x1112668c4d307f2 0x116a66bc4230056 0x118266ec56b07de 0x349266fc3eb07de)) (q (w 0xdb45a74045808a 0x33866b18cc2969f 0x9d2673c1fb0ed5 0x109c2224cf381a6) (w 0x1bac027824699eb 0x86437281eb0cf6 0x38fa027c31d062e 0xb940a546eb8966))) (q (q (w 0x13b472f4147828e 0x2cb62978b2c85cb 0x1482680c4ab0885 0x356c5864d0b8966) (w 0x1e6c1bb4d0d8a5e 0x3fa23cdc00700f6 0x344e22184450a3a 0x48422180251431)) (q (w 0x55c2598c291b2e 0x2ec2a2827e9433 0x365c090800d071a 0x110c222851d0236) (w 0x365428e84488177 0x3436d827f1b2e 0x2ee05d85d9084e 0x2ec5e98ec91a25))))) (q (q (q (q (w 0x242c68486e48177 0x344e076845e97a7 0x349e1d083a5098d 0x31141d083e71955) (w 0x2b2c28848f591ea 0x28ae51586709597 0x147c08983e308c1 0x24a089c4f11dee)) (q (w 0x27a049c3a3096e 0x1e0c50d4cab846a 0xbfc50547838fa6 0x138633184e08fa7) (w 0x2a12633cc671511 0x27245424d3787da 0x1e1a203c07b080e 0x95c0c949c992b6))) (q (q (w 0x31f40cc89e8950b 0x1d4448a41998b96 0x26ec46b410b8216 0x30e13380c2922b) (w 0x99e6a88e4906e9 0x19d24f4c3f31955 0x23c2655c05b00aa 0xf9c1f18d3d9202)) (q (w 0xce42ea8c509a83 0x20142614c519bd6 0x130e1de83a507c6 0x118a6a2c4dd0a21) (w 0x156214ec5d9053a 0x10542e3845b069a 0x15dc118856e9a8f 0x16ec2df83670a5e)))) (q (q (q (w 0x264e27989928b77 0x117a6a5c3a11ce5 0x3d41524d4d86e2 0x182c7154d4f84ca) (w 0x356e1a286a29aaf 0x196475382331451 0x5642904d658c0a 0x136e1fc84da9adb)) (q (w 0x2a40568155012d 0x2b611985be812f 0x323619d8c871919 0x24e0ab80090125) (w 0x35ce01483c7068d 0xa8264ac0d71929 0x4da6bac65d0ba6 0x80c113413787a6))) (q (q (w 0x10ac07c42278592 0x2eb6279845b175a 0xcba1e7ce7f079d 0x7c45e4017802e) (w 0xbec178869c865f 0x35de1b590368d3b 0x15b24fcc42d13f1 0x9f414b89b9015a)) (q (w 0x19fa6bcc25d05a6 0x35f612e827d0536 0x2dbc6c4c2330551 0xb246bc4da3836a) (w 0x14bc2b782a907d6 0x109c2e881ef04ba 0x9f26bcc0bd0856 0xa5e12e82c9052e)))))) (q (q (q (q (q (w 0x234c16b82791425 0x17440f7852f05a6 0xb4e05e842b084e 0xb4c14b8d790ad9) (w 0x2a1c41642978a5e 0x14bc12e82970bb6 0xb346be81ef03e2 0x14bc14b85db05a2)) (q (w 0x83c140429784ba 0x7cc168c1850a96 0xa5c12e852f036a 0x1b8652386e085a7) (w 0x228c4618a63112d 0x115444d482d9112 0x223a509cf291a32 0x245c50988a717da))) (q (q (w 0x20b42f387b511e6 0x222c7478898905b 0xe2428f882d1182 0xe8c23a84431466) (w 0x1b84333860f0392 0x3d405e83730bb6 0x8943aa8da3055e 0xfac2d382d103e6)) (q (w 0xb4c2b7856d069a 0x14bc004800b052e 0x26ac48340bd84ba 0x2f412e852f1776) (w 0xdbc6d185be852f 0x6e42b7856d008e 0x2f4006852f04ba 0x368c51a828085a7)))) (q (q (q (w 0x9741698189168e 0x7ca14bc297055a 0xb4414085a505ae 0x6242a6854b0686) (w 0x15b45b781b9001a 0xb4e05e825d0a5e 0x26e40608a350c35 0xa5c78b86050b6a)) (q (w 0xb4c12e852f1d9a 0x2c8c6bb8346852f 0x1694519854b0312 0x2a1c2ed842f0746) (w 0xa5c05e825d0a5e 0x97429782d08713 0x6e45b2856e88eb 0x2f400682d30a5e))) (q (q (w 0x16921c4c4750712 0x6242a6854b0686 0x11d414b852f0712 0x345ae8372852f) (w 0x16dc6d1856f008e 0x9742978297036a 0x3214bc2d3017a 0xb4e0068189163a)) (q (w 0x2f4297856d0372 0x6240064389852e 0x2d9416889b88c37 0x15bc0238da30552) (w 0x97429782d30372 0xa5e1c48297017a 0x16921c4c371206d 0xd0c140854b05ae))))) (q (q (q (q (w 0x199e297800d1646 0x7cc333861b0a99 0x9742b781b508ea 0x14bc14b8389017a) (w 0x176c31385a48ccf 0xd0c14083a70852 0x340c4854d0a96 0xe2405e825d08ea)) (q (w 0xa5c333836d0a5e 0x202c2bb8ca2817b 0x20f42ba88bb0c7a 0x29c214bc0bd0af2) (w 0x29ec4d544758852 0x189e12e863d055a 0x202a333c5751175 0x159431386e188d2))) (q (q (w 0x15d445d8579107a 0x20b605e857710ee 0xf24723490796aa 0x62436f82810c4a) (w 0x194405646259ab6 0x118c2b982a907de 0x32056c0f70372 0x176c0568625120e)) (q (w 0x20b412e852f0846 0x61416e8280815b 0x246c0da8d888c4b 0x1946416825d03e6) (w 0x4c2483c0b11079 0x19440c2828105b6 0x97474e8c5f08f2 0x241a23cc52f13ba)))) (q (q (q (w 0x179c45d46518e2a 0x246a483c6510f82 0x284e16681f30eaa 0x20b412e89870db6) (w 0xe9a531c52f13ba 0x29c630389399272 0x20d44208bed1085 0x29c40e48e409087)) (q (w 0x15cc0f98b490b6e 0xb3423c882d0536 0x298c13c852f13ba 0x57c28d87588393) (w 0x29419f8d3307ce 0x80c10681cd0152 0x109c0e481ed05b6 0x2404380b913ba))) (q (q (w 0x298c14d857313d2 0x241c005882d0a5e 0x15d42bc847901d6 0xa0205cc0bd0aee) (w 0x109c12e80b90a8a 0x2d2205cc0bd0aee 0xe942df415f8c1a 0x182c57341c98c1e)) (q (w 0x340dc85730392 0xb6c10781cd0dbe 0x7b40f781850502 0x2e4416825d0a5e) (w 0x21bc5f6887c839b 0x194421420d90f6 0x1acc48b810d041a 0x179c3e087b51016))))))) (q (q (q (q (w 0x2f405685790aee 0x9742ed882d02be 0x186c140415f8a5e 0x158c0dc891b059a) (w 0x20b405e81cd02be 0x14bc12e85db0172 0x12ec223415f855a 0x7cc2db8aaf074e)) (q (w 0x181c30486251236 0x9742ed882d02be 0x199c05e415f8a5e 0x284c13e415f82be) (w 0x14bc2ed815f0db6 0x391a0afc82d04ba 0x153c49c82e91362 0x7362128aaf04f2))) (q (q (w 0x2262106c4bb0c69 0x83417f8dc5125e 0x150c45f83a70cce 0x1d542db81cd0502) (w 0x246c0f985a70b6a 0x20b405e825d0a5e 0x57c21285d1015a 0x73658f883c82bf)) (q (w 0x202c2f387c10d66 0x199c05e85790aee 0x6142cf420d817a 0xaa4077820c841f) (w 0x6e42b985bf1372 0x7c41d0882d04ba 0x14bc19f820f02be 0x83414b800c841b)))) (q (q (q (w 0x371445e420d8172 0x7c44a420f917e 0x1902107c20f04f3 0xbfc10742979376) (w 0x15cc2d388bb117e 0x15d4056882d0a5e 0xe9a056c1b9017a 0x2b4107c5b3164a)) (q (w 0x83441681b90ae6 0x57a056c52f04ba 0xb0c140859d05ae 0x3431e81890dbe) (w 0x974297820d015a 0x2b605c80bd0aea 0x2eec00680f71765 0xab437040b984ba))) (q (w 0x15dc43b8579107a 0xc44a80b9017a 0x22545aa80ad110e 0x2b441688870006) (w 0x15b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,25389360799403214108672004),(9,18790686725),(10,92914571714612),(11,11953868503918762827785),(15,139102516093015),(16,15384967392581633867781),(24,13209129821303128399879),(34,70126220951332925597876375),(37,4665444488107986224187216522969223),(39,792366252090036892903491649540),(43,1153060607122374684),(51,1031427681043259561),(52,8449626716386238996644),(53,689131017068421252),(58,720660063086321797),(73,1013422626637553797),(74,123709890871453),(75,4219246330294658315468693994274948),(80,16979255381),(86,1040457420286369913),(88,21476016169),(89,8412530502476195242009),(90,544996034964021289),(91,15384953880132746117139),(93,636371608423672214504722464921),(94,1044962122512392373),(95,100067639189659),(96,117661972979867),(97,945858736420995219),(101,77682782190751096599945312),(110,9887945740058032709636),(114,208915598770275),(115,25388475337673277540712452),(116,12101501001654058819601),(126,117659959230615),(127,6715317451105015078933),(128,85770296336469),(131,136904567095465),(133,27808503967451399732797460),(137,77379554481079565893968025),(143,7932928714642595979400),(148,8523620405),(150,9224371956933029240979),(151,1153060607929073883),(155,13209409044479287631951),(161,9187550532977523703905),(163,76170444013856571874582668),(167,1333088032240345093),(168,1148557009912299708),(179,14021128846213328445476),(182,66498779297104697331228808),(185,34086538346504),(187,139103322218702),(193,828761848849604741),(198,1261037034399662085),(201,17531453724441157293981700),(202,7261414630130764430353781572075593),(203,8449568166842304110745),(204,373829008393183239),(210,69827377684565),(211,98966247743509),(214,9335079439123485098071),(217,31133160660864922755940356),(222,14314894102872073764880),(224,1035927981732978822),(226,96725502829749450922336293),(228,9372081034555299414190),(229,21475319863),(230,153945051037721),(231,1603338098971279396),(232,810733705034899477),(234,216195324518277128),(235,69827377725495),(236,833265998501306502),(242,62870489056614781230874760),(245,216057927548972),(259,990887036851585181),(263,77077839584555616085573810),(265,71333560125763489279221905),(273,9445872502354197463197),(274,9408884439714383716527),(275,12819341489),(285,15385039471619370270793),(286,27203819665191654587244591),(288,42041541452770861791971978035911262340),(294,103915728519336),(301,76473081297118850762317849),(307,77077507502626044510847176),(310,9335083938325132976273),(313,238710573137821715),(316,139102583955577),(317,1540353681462583378),(331,572024230267830320),(334,8191322751510859112615),(355,71939646596776408078729384),(357,544994935452770372),(359,1720444885033271343),(360,8560320698772861894829),(361,70126147164364877029589126),(364,19042610998952845753098246),(369,860291444757594268),(370,123709756727446),(371,138551150149788),(373,34088551882772),(378,454910296507981849),(384,139102516387987),(385,1720444884026351671),(386,139104932921569),(387,4686022490505305563183),(400,255033179546521786635035754500),(401,8523538487),(403,42041541452770861791971978035911262355),(407,117106310848599),(408,77380661434362018496241847),(409,812186592452325406393152118854),(411,69825297031188),(429,1540287703718486023),(436,8449622213886123122823),(445,124830151204862002941583415),(447,141304358772860),(450,1842001386330562566),(451,13209454080476500992079),(452,8560329705974398378119),(457,1022421581367271574),(462,544975689837912084),(463,224306412503116),(469,21475205161),(472,24483625863555102978187268),(487,4787215711312213236697871265726632),(492,1711543788650594349),(494,8523364151435908800665),(496,3984960646211910934569),(511,207262841118745),(515,62569327638966539927036037),(528,7261835529744121302002566739337220),(541,940872212773703600151911235604),(550,13208364209366274596947),(551,114860570999345522087223366),(555,436899746289098769),(562,66524614615081),(564,66525352763417),(565,311998672632262977016475885576),(566,31133566480215799031472148),(568,999917328266616967),(570,1139534965237276850),(571,1148538315932745878),(580,2535531480880623379406947543465988),(585,1139536064345972893),(591,1771072098453726330897),(592,37480131907821365579317276),(595,623991905946996022877976330372),(609,76170591776987287626850511),(610,633902378470203566485631565980),(621,193520556695625),(624,77078208519436541124829391),(625,7748194943148349920961368431214636),(628,1148541614467727558),(638,139653010940118),(640,1139542110183596189),(641,633902075205685974649395609806),(662,83568588398613),(668,136904298659966),(674,1049455825260183717),(675,8744788123567508594866),(680,940927525705320017646215143444),(682,217724778127377),(691,34088551882790),(692,131404995559591),(716,1783493629475127340),(721,29319919473868719998050324),(727,1040453574142902404),(733,9372022475663905243337),(742,11363649242107861958661),(761,1040442028197036164),(767,8376890211578125316246546539552777),(768,10920936384940078211079),(769,1783494178157273166),(785,1148554809681158351),(787,8449505102702283374745),(797,4612068869479248314397),(798,1031424932129742981),(799,1139537711398584407),(801,3800421132487614677033),(803,4612235513113841639501),(805,1157563659545469103),(808,29059514512),(823,188022797295635),(824,170432825581606),(825,216055242866692),(826,218254266122244),(827,563000536660877332),(828,1153061709319733421),(829,222652312633348),(830,224851335888900),(831,945855437886111891),(832,1878069770264682516),(833,228700096462856),(834,3579060206902842695688),(835,9445881522747927412910),(836,3547445),(837,9371909852130196578344),(838,26575626284),(839,8302034753246343700625),(840,27203967239142594794635270),(842,3318029),(843,102762421292392473237463065),(844,13208332683068297371689),(845,3350799),(846,26105864236),(847,213861052039244),(848,119696643221686665119080477),(849,120960709206212),(850,3800484193329906098249),(851,1585336894333083677),(854,3449113),(856,3514649),(857,3547417),(858,222853690697250034379311685678),(859,3514653),(860,3547421),(861,4575283464425022300206),(862,3506303),(863,3547423),(864,1878069770264682532),(865,3219749),(866,1387155418165714973),(868,3350821),(870,3252519),(871,900786448679247892),(872,222105577119788),(873,886396201694690895436865437737),(875,3579091728799552012305),(876,216195324652494856),(877,101167217918125),(878,3547433),(879,8707894651364685815941),(881,217707194990636),(882,222105241501740),(883,224854020571180),(884,1139528917520589001),(885,1031448024021803165),(886,1480737233094692327419541605974025),(887,3350833),(889,169878237913126),(890,562996686222671901),(893,102266461036689),(894,1927609366165757972),(896,127242136018327898786463769),(899,3547447),(900,222657145061452),(901,1148557008301310109),(906,3547457),(907,1842018978516606982),(908,8412544059460740776068),(909,16980279383),(910,3252549),(911,1148557009174143198),(914,85772108210197),(916,3210102804131778953224),(918,3579082725450735730756),(919,3481929),(920,3514697),(922,218259904036963),(923,22951977047),(924,217709342736460),(925,38388006850642805812437047),(926,631419546256445733528854118550),(927,7231862353554427674757),(929,562996686088282132),(930,9664667689),(931,9298167939327208341660),(933,1878069770264944708),(934,66524010487833),(936,2793753),(938,1076461478293684399),(942,463918595274367017),(944,1121523314298642585),(945,169333045501988),(946,100061262815257),(947,1531277205727518788),(948,1139511872942481555),(949,991280),(952,38386973864499874327928857),(953,8458527406315422701622269168656390),(954,1878056574514536489),(956,9187519001181854236873),(957,1139534415078695046),(958,93089243672388033121927172),(960,15385071001765033975876),(961,14056905429558061867081),(962,3481957),(965,3383655),(967,38388006954235494054682697),(968,3481959),(969,126447528517671),(972,1139527816062607517),(973,4645201700444790253693602452676741),(978,238710573137821704),(979,66526963753015),(981,136904701681848),(982,1477231810236194886),(983,30528992889953937791459348),(984,153941829034025),(985,3800421137435417001991),(988,3121273),(989,1950114167680049193),(990,136901546721376),(993,53332488675383),(994,140754199961769),(995,1148541615004664012),(996,140202833862860),(997,828762946816958515),(999,3407934),(1000,454892702778392617),(1001,8523849820),(1002,9445872513349582594261),(1004,69825297047590),(1005,1144014372185038888),(1010,900803498021822473),(1011,569514685130579030131716055190),(1021,423386195406520339),(1022,9408979025202096079020),(1026,122060220833990),(1027,9445872513899338244253),(1034,810733700538114069),(1047,69827377971308),(1052,9445881507354093650080),(1053,9445746396615687774361),(1055,12545173129390964776980),(1058,1873537581858717704),(1059,3726481021160122458137),(1060,136901614051380),(1061,11474091009171993600017),(1062,4612172453921891459101),(1063,31133566489232894025179177),(1065,139104865656919),(1067,27203967239144241109311494),(1069,1139528367697477686),(1073,17115798362060730315556576779221401625),(1084,53332153073719),(1088,1139533859148005463),(1103,589329584920166268654061821960),(1114,572013784035156023),(1123,2621495),(1124,100616321048628),(1125,1139547610426384585),(1126,20804198438),(1127,1148554809278111897),(1128,3579091739243838603272),(1129,855785096552554646),(1130,227055661408311),(1131,1720444885033271358),(1132,1720444885033271351),(1133,188022797295701),(1134,14021056788617746849869),(1135,69824827285557),(1136,110511187443849),(1137,3416421),(1138,227055460081734),(1139,423386198426460168),(1140,436896997308571656),(1141,188022998622278),(1142,1387155418434150425),(1143,1387155418165714969),(1144,1148536116574019782),(1145,3383639),(1146,5152348603593309367415021619454150),(1147,3383607),(1148,4161200178),(1149,46732935602201),(1150,3416445),(1151,3121505),(1152,1153061708313116883),(1153,8117549265122436989068),(1154,2810137),(1156,227057674731575),(1157,175930383654953),(1158,154487692648499),(1159,1153060609539670229),(1160,170428463505461),(1161,1261037035473543173),(1162,572025878461530160),(1163,3383679),(1164,69827377725527),(1166,4685896380921458180151),(1167,69824827531319),(1168,1013428127551529110),(1169,1261054626854281224),(1170,117112082866309),(1171,1387137825643929625),(1172,3800421132487480287257),(1173,1148557009912430812),(1174,1612349146651205702),(1176,626472924070994128540091883688),(1177,6004321182253595136336352428212229),(1178,3121473),(1179,4095636601008770613294),(1181,222122824687657),(1182,572010485097603134),(1183,210562987049040),(1184,1544781406935744532),(1185,53332488675413),(1186,140204713124072),(1187,3121461),(1188,8191322753158112985223),(1189,2941271),(1190,3800484176835083935785),(1191,126034243351505880654315556),(1192,3416405),(1193,819724956874481689),(1194,136904701305001),(1195,8707894651363880632489),(1196,8560329705974398525606),(1197,3514721),(1198,9298019301845659697308),(1199,101167016550452),(1200,3726521555206640369705),(1201,1040449725517078678),(1202,38386715538020300621201452),(1203,1855552871975321687),(1204,3579060203603099983897),(1205,1013427028241260745),(1206,1153061709319864508),(1207,16913375373),(1208,1261048029516038161),(1209,3137857),(1210,93393320049403090404974596),(1211,2629943),(1212,176475173322772),(1213,279252317176627220),(1214,70126184003803232857030790),(1215,120960574922953),(1216,1860020734655873062),(1217,136902688047273),(1218,3320765255823988736044),(1219,103366442524819),(1220,968384434159108228),(1221,382836208453263385),(1222,3088693),(1223,14765711573),(1224,38387195238940657974698025),(1225,9408979014756534509774),(1226,71939646596776408280129687),(1227,139102516822173),(1228,121510330744989),(1229,9187519006128850985095),(1230,1044947826982305928),(1231,105015844151461),(1232,3416373),(1233,30240126771225),(1234,140754198904856),(1235,12101501001654058950673),(1236,25692699239112873404039188),(1237,7342632904285098229892),(1238,30528992889958886600376340),(1239,3579082728199984545812),(1241,117111747322013),(1242,100617327526020),(1243,279249567927705617),(1244,140200551833772),(1246,3514709),(1247,1148557009912398008),(1248,7261357683377394186456379252948996),(1249,991294),(1250,991287),(1251,8120680496),(1252,2924897),(1253,1013396238090027144),(1254,16644038743),(1255,8191322743814277611670),(1256,9335052421375286984858),(1257,139103053660317),(1258,1531270607113969684),(1259,136901815623861),(1260,68725987008597),(1261,119861063336142),(1262,1126024165952250003),(1263,1139511872942538909),(1264,7342659925882862485639),(1265,118207768879236),(1266,10478313637148706897932),(1267,100615582834820),(1269,4161200181),(1270,9445881507353221210272),(1271,117112082907293),(1272,68727597662259),(1273,4612235508163019161636),(1274,4612235508163019046932),(1275,136904768397465),(1276,1017935026518900883),(1277,62870636653085369849487502),(1278,15385147562958699012137),(1279,34088551841830),(1280,423386197285609492),(1281,1396185707164614694),(1282,3375166),(1283,3691421734),(1284,1013428127752904905),(1285,69827377725502),(1286,1531274456545517588),(1287,1955571067137730707464),(1288,279249567927812104),(1290,2621567),(1291,9445746396616157946057),(1292,1013427026496037017),(1293,13134568225872584286281),(1294,15975263202941212065817),(1295,76775312959219435050483878),(1296,8560118009300698333224),(1297,3449175),(1298,37782363340203724858834988),(1299,71335183677961894102368397),(1300,1153061709319880926),(1301,210564999995430),(1302,8560302678328783478967),(1303,37782510923154717495468049),(1304,9445746393866841956512),(1305,9298203974172413624516),(1306,139100905971886),(1307,563017030140936284),(1308,29319956398883712532529156),(1309,76170886956420413016080517),(1310,169328482099236),(1311,1491065),(1312,101167352160420),(1313,8781690632659889864870),(1314,99517816225964),(1315,9335097462319832735945),(1316,175930383720496),(1317,196266382622740),(1318,119860794851527),(1319,139100905914525),(1320,13134536697924198768681),(1321,4686022487209388245054),(1322,69825498636368),(1323,147890354372684),(1324,136904768413877),(1325,1126024165750956215),(1326,3514711),(1327,1026935627428962436),(1328,1013429776953229457),(1330,169328750534676),(1331,9445872513898264248477),(1332,436900847076171846),(1333,3579091739247999860806),(1334,1711437685778645084),(1335,1396185707164639270),(1337,139652943757517),(1338,2891838),(1339,53332622934078),(1340,3579091735399373381661),(1342,1121523314164293758),(1343,68727664771134),(1344,34088417640484),(1345,34088417640468),(1346,16624611785777595736539140),(1347,140204578291884),(1348,68727664902206),(1349,436900846740570182),(1350,9445746393866841620625),(1351,136904768413849),(1352,71335183677961894102401192),(1353,75264155684704446714396840),(1354,7379593938175154380825),(1355,154489773195356),(1356,12544240884268099321929),(1357,136901614182452),(1358,14021056788618216644628),(1359,136901614297140),(1360,193522570109020),(1361,414379000178352148),(1362,1153060607929049303),(1363,210015244730455),(1364,12101392913613734617113),(1365,563000536660877337),(1366,819738705199775877),(1367,1031444175731146949),(1368,15385147574503101579341),(1369,21476286526),(1370,846777897297813668),(1371,240188175608655739887695306760),(1372,141304358969468),(1373,141303955308668),(1374,423386198627786759),(1375,563003285439946777),(1376,136901480063140),(1377,3579082725450735714312),(1378,6936836653536546731024375380779012),(1379,1153060607929000137),(1380,3210116313280386867225),(1381,3579091732649990234137),(1382,103915996954781),(1383,68726725247024),(1384,1148557008301646014),(1385,360328107061878792),(1386,12819284141),(1387,11275468849),(1388,828761849185288349),(1389,85767611424789),(1390,125908847075461),(1391,515045322516465967765447049350),(1392,1121499673590669476),(1393,9445881522748531531966),(1394,3579082725447514095624),(1396,9335097462319832473764),(1397,4686017981958345646118),(1398,3468379733113528590344),(1399,279253416017076232),(1400,4685801787734345695257),(1401,3481897),(1402,131406270963909),(1403,1153061709319626942),(1404,15385575466496554344489),(1405,1387164214258737193),(1406,9335169523762027266236),(1407,136904768299161),(1408,120960977641668),(1409,414377900465397780),(1410,93997782959210404992327709),(1411,2629913),(1412,170427993727014),(1413,950363987329343654),(1414,1121527164602982598),(1415,14295908445),(1416,139103053717710),(1417,1148541614467752086),(1418,1044945623596015685),(1419,170429872791590),(1420,564564738657337360201624461447),(1421,21475172369),(1424,6715430092779323318406),(1425,108312969494662),(1427,136904768167988),(1428,1878056573507805204),(1429,30528513261094473547677716),(1430,1121523316177797284),(1431,3984960646211776577556),(1432,141304358969440),(1433,14430150852),(1434,423386197285642265),(1435,1153060609539711189),(1436,10920801280799883444249),(1437,1022615853110874661486154408006),(1438,140754200338633),(1439,3854113441943198152676959230550089),(1440,17047216301),(1441,1044962122512515238),(1442,1121523316177813670),(1443,117657945956485),(1444,77077544414117043620905126),(1445,3121509),(1446,1135012122142802076),(1447,1040455223410835663),(1448,136902688039081),(1449,123709756727494),(1450,118210789040275),(1451,968374535333134468),(1452,238710573406298120),(1453,900799093062967305),(1454,8560320698774204096645),(1455,136904567234744),(1456,563003285574238237),(1457,5192920848324896149781944565596316),(1458,139654017376430),(1459,1031448572636569773),(1460,38387490413869084560539692),(1461,828760199649271860),(1462,14765744341),(1464,136904701452472),(1465,576945045818252768327840891033),(1466,6789217068524942598277),(1467,572025877991956535),(1468,633902378359536630985406341254),(1469,37783433323428591448727593),(1470,1265570875697807428),(1471,9445746396066401747101),(1472,905324690909896837),(1473,71335183677961894102442152),(1474,37783433323425291303231529),(1475,3579051190356531191833),(1476,9408852905718818726041),(1477,8523251547150365376687),(1478,69827377963100),(1479,38387195256953955764576297),(1480,3088727),(1481,544992186069606473),(1482,68916667739741308687400985),(1483,38387195184879868917915677),(1484,67628085714964),(1485,572025880273731646),(1486,4706034071859358359526735292186756),(1487,819750800968704151),(1488,105014636109975),(1489,117661166788679),(1490,1044962122310688903),(1491,1040455772629491847),(1492,9445746397716005118153),(1493,9445746397716005101769),(1494,77077323003648562936610950),(1495,1013428127752904839),(1496,3726481016211514793992),(1498,572004986129686536),(1499,1144015472704266390),(1500,1135011021691650204),(1501,1031425481885761669),(1502,75264413961639477590433975),(1503,9445881507353288368288),(1504,69826371133488),(1505,1612349146651205670),(1506,563016479579283476),(1507,140202699579596),(1508,8560329696077853819015),(1509,1148541614467727510),(1510,117659959222405),(1511,9664077865),(1512,572025877991956509),(1513,792320012116512374461324165161),(1514,828762948696850495),(1515,9408668240540769550486),(1516,3320765255823988760617),(1517,13208332683068834390054),(1518,1585320400316342301),(1519,208915733127260),(1520,7859218307238809895077),(1521,1121500773102297223),(1522,454897650782060585),(1523,1153061708312854707),(1524,117112082342021),(1525,1720444885033402430),(1526,210015244755031),(1527,1130533264211607716),(1528,12544920962996204355604),(1529,4464517432690229067817),(1530,1720444885033214014),(1531,454897650916302889),(1532,1148555906038276252),(1533,66524010659860),(1534,1148557009174143191),(1535,14020484831466144440357),(1536,9408668240540568223894),(1537,1040505),(1538,108210962383546307593183300),(1539,140754199961753),(1540,9445881522747390509238),(1541,14647106647829904506884),(1542,14648255077280830267396),(1543,222657480679500),(1544,8302034745000006516893),(1545,77077212323189069018480783),(1546,20804198453),(1547,20805238837),(1548,1787975784867209222),(1549,824242854582960260),(1550,13208364209364797939719),(1551,118211593625671),(1552,120960574341252),(1553,109963377180735),(1554,633901773896644841369205645522),(1555,1035942826683719814),(1556,123709353918621),(1557,933473288399991893477915435078),(1558,1720444882952609847),(1559,187470289600532),(1560,564567155771016743521914978461),(1561,3136320334185749331972),(1562,3394583752915957219336),(1563,75264155698221294521008294),(1564,1032498819066746063026261762116),(1565,123709488275613),(1566,1878047778421514260),(1567,1711436586065551445),(1568,138003139313814),(1569,1824004580007124998),(1570,9371990951566763475142),(1571,193520556802139),(1572,10330559527381406916633),(1573,616563963369035775440288284806),(1574,153937332346899),(1575,1585335794821480533),(1576,9298280535365206507721),(1577,30239120105480),(1578,30528587061584315375886356),(1579,1585336894333083733),(1580,193520556793941),(1581,130307430523052),(1582,1013430327111729287),(1584,12618969110135272095799),(1585,3394583749619435642900),(1586,13208332683067693391913),(1587,68726725001271),(1588,21475287088),(1589,7674777890300112208007),(1590,1148557009912176828),(1591,1148536116574019785),(1592,1148557008301703387),(1593,1823973793681547270),(1594,99135643833552435346219033),(1595,15385147558008279416877),(1596,62871559003799854209179781),(1597,1531345375045763092),(1598,153934379556871),(1599,153936527171609),(1600,1589840493758890039),(1601,1585335794821406800),(1602,208915598639163),(1603,118209782145156),(1604,9298203974172413665476),(1605,3320778767723590647824),(1606,8523364153085176357047),(1607,4575283472122610548780),(1608,14906410395327604817961),(1609,21475229743),(1610,1769943792292634630),(1611,1612464595372122159),(1612,1040453574143418569),(1613,9408960997608910299296),(1614,25390246441303524251942918),(1615,131407076245695),(1616,3547184),(1618,13909417045359224873001),(1619,1878069770868924493),(1620,29319956358351318570876972),(1621,1787969185918369801),(1622,1261054627659587589),(1623,70427788251393435224178869),(1624,544994935452770340),(1625,841829755485587614731245502468),(1626,13209454080476299665487),(1627,66522131365896),(1628,8120377352),(1629,1603340847884836932),(1630,1589839394112970788),(1631,1585335794821341257),(1632,1396172513025105961),(1633,120960574595205),(1634,9445872497403912167588),(1635,4575283473772683313201),(1636,70126147105811484737077380),(1637,27917492232),(1638,8781695141208057897161),(1639,14094897809208564785231),(1640,436896997912944710),(1641,8120377364),(1642,2621499),(1643,118211795525765),(1644,9445881522747927675086),(1645,4021840617514677665836),(1646,70126220951342273326080198),(1647,131406069620886),(1648,1013427027972497541),(1649,436900847075663880),(1650,222105241526313),(1651,8121065517),(1652,69827176415294),(1653,69827377766492),(1654,563003283896459293),(1655,968389382095954055),(1656,3547198),(1657,1387137824704405529),(1658,14295793811),(1659,176473294143496),(1660,360328106927661064),(1661,108207052178234428346875942),(1662,1026937827123331204),(1663,125358621393043),(1664,120410819149981),(1665,1788082989398564889),(1666,2941239),(1667,563017030140674077),(1668,1824027674583752780),(1669,8302034749398522790045),(1670,9187550532977523728510),(1671,1585335794821480477),(1672,138001058799780),(1673,968389381894381715),(1674,981902929958609095),(1675,139102516822044),(1676,1720444885033402462),(1677,636378257774015593834987724966),(1678,118211795820677),(1679,77380661434361466324443317),(1680,1040453574143320214),(1681,8560257638483815964807),(1682,70126220951332925597876358),(1683,1135030266232430748),(1684,1044949476249747589),(1685,70126110207823587592184006),(1686,1148557009911996597),(1687,463904850171002921),(1688,1144052860529148088),(1689,139654017458350),(1690,12987985061900918005828),(1691,62871780468309880617443461),(1692,66526963810396),(1693,66526963794000),(1694,77380661366792630587482310),(1695,13134644785966536564809),(1696,9445881505704490705103),(1697,32946918275626545650696196),(1698,193522570109008),(1699,13208868674098198011987),(1700,1612345298024800335),(1701,139653010940109),(1702,1040449725516660871),(1703,968375087236694163),(1704,140202431144134),(1705,881501563282706316697627066372),(1706,4612231009513811648585),(1707,9445881510103007060174),(1708,68727597662291),(1709,1031445275377049733),(1710,9408961004756541432034),(1711,1076486768202145926),(1712,828762948696744071),(1713,123709890928846),(1714,1153061709319749852),(1715,4021840609816753848364),(1716,1585320401457192977),(1717,21475876919),(1718,8302034753246813462673),(1719,139104932864184),(1720,140204444491960),(1721,116561655931021),(1722,77077802650515278864507046),(1723,8560329705973458854023),(1725,68915560935102388437778585),(1727,436900847076171858),(1728,999917328870596761),(1729,563003286044246099),(1730,828750302635237509),(1731,7932991765588678590617),(1733,53332488675410),(1734,1035946125218201747),(1735,828746454143213701),(1736,7932928701997742432391),(1737,995348850271772754),(1738,1049447026616762533),(1739,101165808427143),(1740,553996086789505111),(1741,193520556761168),(1742,1121527164602982497),(1743,1121526065091354820),(1744,118211795796118),(1746,9187519006128649724039),(1747,4575283472122610548773),(1749,4058747620860099223622),(1751,8560329699926614810820),(1752,77380661294714143680905388),(1754,1031445275242807497),(1756,227054990278726),(1757,968391031162069127),(1758,12544240884268099248148),(1759,1603340847884836900),(1760,436900847076204631),(1761,68725987041367),(1762,572025880273862718),(1764,3800484194429417627686),(1765,1126026915805282482),(1766,169328482099220),(1767,572025877857493021),(1769,887312493034512518),(1770,153935184896025),(1771,1544804497686716471),(1772,120960574890117),(1774,9408884439714182586569),(1775,1477255999223545924),(1776,9445881514501254799550),(1777,8449545644995674964101),(1778,1387155418031472669),(1781,125908377288905),(1782,8560329699926145007752),(1784,136902687924377),(1785,9335178538108174377117),(1787,2924853),(1788,118211594543254),(1790,4501446951832146821140),(1791,139102651064525),(1792,140754200355017),(1793,14295908557),(1794,30528992813381748808515604),(1795,1148544913002610895),(1796,1148536116775346326),(1797,450613),(1798,175926021529617),(1799,9187518998432538239112),(1801,1720444884832075831),(1802,140754200355045),(1803,140204444549345),(1804,122060220809351),(1805,130307430326444),(1806,122060220833927),(1807,8560329705975069728903),(1808,118211594215559),(1809,26297162171447533185081369),(1810,170432825581621),(1811,1153045214429700177),(1812,153936527040529),(1813,9445881521098660233422),(1814,1950128461331185702),(1815,314473646016437487651898409001),(1816,139102651064477),(1817,14698586267),(1818,138003609215111),(1819,9445872500153832145056),(1820,15385134050509878386741),(1822,125908377215123),(1823,125908847075529),(1824,14765695123),(1827,138554371571901),(1830,136904701313193),(1832,1040449724912705683),(1833,4685968444013859700798),(1834,75264155698215245596508328),(1835,68916188137913343383117974),(1836,2621631),(1837,193520556802135),(1838,69521425950599287018160262),(1839,122060489285782),(1840,7416419867933875028103),(1842,140204713124024),(1844,126035018141776923609833493),(1848,887310291930628229),(1850,1121522214787014809),(1851,1139548160517439581),(1852,1837521980522930254),(1853,544992186337902630),(1854,30829748465705265861550086),(1858,7859249834636969386117),(1859,71637415128354257066598598),(1860,153937332576281),(1862,139654017433777),(1864,7261914757906635710466344683380773),(1865,8120623157),(1866,886453927976544622506294968326),(1869,1878069770600489028),(1870,959366236768223379),(1872,123709689569481),(1873,9445881522748464226476),(1876,1139532205316579349),(1877,63144577091463314241497409947485487110),(1878,999917328065290393),(1879,16040902799),(1884,563017030140936221),(1886,3800466176181677662233),(1887,1564793),(1890,1261030437329993745),(1891,139103322169557),(1892,116010826244260),(1895,125908511531209),(1896,12101555048698482335814),(1897,140754199945369),(1899,122060220588179),(1900,1400689311288770615),(1903,14093884498193632993367),(1904,940872212478506147679471779884),(1905,1585320401322975249),(1910,136904768413865),(1912,1044945619904946245),(1913,1139547610023387289),(1915,1153045214430617760),(1916,3137598),(1917,237503035449436),(1918,14295908421),(1919,9445881507354093740192),(1920,8301940153461960220805),(1921,13134545706772720951337),(1923,544982288719847449),(1924,140754199961781),(1926,188022327394323),(1927,1540287703248609299),(1931,1148557008368713906),(1934,1540287703248683081),(1939,968375085693083795),(1941,9482775003198496850098),(1942,109957673000977),(1944,122060220457095),(1945,122060220211335),(1946,1040455223679312073),(1949,30830486416546749686530052),(1950,38386900045993434027507756),(1951,123709689569425),(1952,193520556818509),(1953,240187571441019956135555612716),(1954,136904567087273),(1956,126452360929359),(1960,307037240588872628475169177628),(1961,21762140573662811898560516),(1962,17531416839961858464342022),(1963,423386199433125913),(1964,222122824097833),(1967,11363649242107862130708),(1969,7822122094977765023765),(1970,954848886466486293),(1971,1067474069577007261),(1972,824258249356419222),(1973,999917329071923353),(1974,67103316016415098771914884),(1975,103915929854108),(1979,9408965508355497320620),(1981,10920927384338698674184),(1983,7932928714643804045465),(1984,11437445230550093045801),(1985,1396172513494884393),(1990,121504155836496),(1992,572010484829044791),(1993,707149264204210312),(1995,27203708975712865310138412),(1996,66498963746517840032841861),(1997,423386199433322521),(1998,124826276812127629019258942),(1999,38388006922700398239588400),(2000,31131795439656287464644612),(2001,107598198429891477224464425),(2002,1711436585126027349),(2003,1035941177416278183),(2004,208915733127276),(2008,572025878461734967),(2009,309521886043794948981476966473),(2010,572025878461472816),(2011,1387164214124494889),(2012,1531339877957410836),(2013,1035941177416278159),(2014,12544240880419607224340),(2015,1540300898059345990),(2016,4612231009514147192905),(2017,169328750534692),(2018,14093884496543895789647),(2020,15385039467770274029593),(2022,13134536697925339521029),(2024,12987985061900783788040),(2025,210015244632123),(2029,208915598770235),(2032,1585320400853270605),(2034,222109872152620),(2035,15385147574503235821645),(2037,1612356293946564646),(2040,107606942186586264648097828),(2041,12545173132139743846429),(2047,110629920931005530200457254),(2048,14093884498192559104071),(2051,14647975824962713960452),(2052,1711436586065633325),(2055,103374078441400680801665031),(2061,222109469458473),(2062,1387164214124421140),(2066,66526158168089),(2079,828762948898177174),(2081,1387137825308483604),(2082,169328347611155),(2085,8120541225),(2092,7261375016049396473581712483434500),(2096,1639370194458026028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97436d8c01176d 0x15d405688ba8173 0x28444a40ad817a 0x20cc0508834817b) (w 0x1f945e781d282bf 0x15cc32982a883a7 0x1bd40708742841b 0xb3655785488587)) (q (w 0x209444a84170c75 0x221a174c887117a 0x225a23cc8950006 0x58228dc8890142) (w 0x18fc44a45438152 0xf1c1e083ce8ac7 0x2fc21e0c3cb079a 0x183a1e6c88703a2))) (q (q (w 0x3c221e7cb6503e2 0x98c4cf459f8cc6 0x8641d789848c13 0x321418e83170c3a) (w 0x15d4686461b87b2 0x14442408f428c4b 0x359231dcf410a1a 0x199e25c86538cc2)) (q (w 0x185a0d1c1a30abd 0x3b42370c31503f6 0x23f43d68a6d075e 0x177c3df87310f6e) (w 0x1d0e61784388deb 0xbe418a893517bd 0x3760ff80dc8eb3 0x2eaa3f2c4ef18e1)))) (q (q (q (w 0x19943ea482d895e 0x210e1f88c128fab 0x2cda483c42918b9 0x10ac689491b8cca) (w 0x138627a84e0925f 0x347a49ac4f91a81 0xdb466e49398cbe 0x26c627c8d3c933f)) (q (w 0x1082261c3e50985 0x14bc61b442184a2 0x27a61a78cd09377 0x127a4a7c325129d) (w 0x9144db449f848a 0x9ce0638272936f 0x17fa509c3ad1ea1 0x131417345ff80ca))) (q (q (w 0x13164d0877285cf 0x27a11ec23d0d69 0x29e05780a70452 0x2be40780db10a9) (w 0x51e4b78f67028d 0x260a114c1ed1771 0x119c30c46b58572 0x13cc32947738bf2)) (q (w 0x215605088828ca7 0x220e5f689731429 0x4224b9c3fd1fc1 0x260e08680550e2e) (w 0x298e24684171afd 0x21a536c1f70a75 0x1532043c0090016 0x32538c577067a))))) (q (q (q (q (w 0x15dc4ac4a7b81e2 0xf2451949598a5e 0x3862573c52f0892 0x12bc1d34b1d89e6) (w 0xbe477c8e12963f 0x2cde15c8e4c964b 0x171414386e10325 0x149a143c25904ae)) (q (w 0x29865bf8a8d14c2 0x2a36050801f1109 0x2dbe0ac84b914c1 0x2dfe20484f10a41) (w 0x38d422d840b06e9 0x2eae2e883a10a3e 0x40025d9c2ff19d1 0xa1c1474bb987b6))) (q (q (w 0x3462143c2f90516 0x157a1ebc3d707aa 0x2142110c21d0442 0x250478e4bf19da6) (w 0x105c7de4941882e 0xbdc0328aec9827 0x4ce0f7813295db 0x108236cc05f0db1)) (q (w 0x1bfc4d08f5f01ae 0x1086381879115e6 0x24146244c2f851a 0x2872482c4171e3a) (w 0x1a5c3d787530b92 0x311234bc0db02d6 0x2cac4d44a1d86e6 0x2cae2598dd89353)))) (q (q (q (w 0x36d2608cc111a29 0x71261bc4250946 0x34920e2c7070e2a 0x129a624c5d50aea) (w 0x311469283a1000e 0xdcc6924c5d8a5e 0x31c61228a1098bf 0x328e5f485d916e9)) (q (w 0x1c62668c47d0f85 0x1eac66eccfd0bb2 0x128c2214d0d96e2 0x239268cc4251a27) (w 0x1a4268fc35309aa 0x10f421b84190836 0x1a460788e608833 0x2f2a69ec0230019))) (q (q (w 0xe5a5e5c0ed0856 0xedc6194d4186ca 0x286c192843d1f7a 0xf4c7e68c32887b) (w 0x31d455485c70332 0x2544471872f1f7a 0x30d435586af0932 0x6660328325021e)) (q (w 0x64e67281931671 0x2b3a468c06511a1 0xb3a554c23f0b26 0x15ec6d742cf89aa) (w 0x164424b8fb2959f 0x30d626a8fb09867 0x318263ac25711f1 0x3ec2630c8f711e6)))))) (q (q (q (q (q (w 0xd042244d798996 0x1d6624d87589afb 0x176a6c4cc430dc9 0x137452940bf817e) (w 0x2de62f48b789b47 0x33f26d1c2ff1b45 0x2047c94da98846 0x36be24887089b5b)) (q (w 0x25ca05fc0c1017d 0x260c1cf40c18ede 0x30665380c09b67 0x1cb61fc83510e59) (w 0x1076266841d14d5 0x36de3ad87910329 0x32ac55e850715a5 0x165c7d2467d8cfa))) (q (q (w 0x3ab26e3c79f073e 0x1cf26e8c36d09e2 0x1254289473d86ce 0x7cc5438a5a9bb7) (w 0x379e302866c94b7 0x18526f4c3f90a21 0x165c10b821b1fd6 0x261417d8c97138e)) (q (w 0x1c243ce8cd507b2 0x25cc26d8db29bdf 0x4dc1cf4df598b2 0x384630d85129bf7) (w 0x1c546f74e3b892a 0x1e2c3db88fd0f82 0x157a6f7c5e70f6a 0x8844e382170436)))) (q (q (q (w 0x85e2f387b50f16 0x3c720d9c0130365 0x185210dc5df1722 0x8862488509075e) (w 0x135c475866f0365 0x14263738dc68367 0x1f0438382f91f05 0x2e462598d6c8abf)) (q (w 0x3eea6abc3a51aad 0x1c5450a43ed87da 0x2ebc1d34d6d8f82 0x53c0024baf920e) (w 0x222e247888a829f 0x21526e3c2ad0171 0x71451e4855803e 0x353400641c58d12))) (q (q (w 0x35f62578d7c9c87 0x21426a6c0f11a99 0x4446514bf997f2 0x2a1612c8a848223) (w 0x3c0a651c4f71aad 0x66c6174e45863e 0x9442108f80985f 0x35fc2e18a528843)) (q (w 0x9446174a5389aa 0x392600f871a985f 0x182c27b812d1311 0x182e1da8d42825b) (w 0x2444146821d0641 0x13dc72f421d84a2 0x25fe257897e8643 0x2e0479386910019))))) (q (q (q (q (w 0x350e6e98b328d23 0x27c6493849513e1 0xf4c01981b31e75 0x370c47585111e82) (w 0x256c3da88f309ae 0x1acc009810d0f7e 0x26646ec43d38f82 0x36ec637800d11d7)) (q (w 0x46a725c42316aa 0x26344f84e4d81e6 0xec1c8498d8bc6 0x12cc41249f18092) (w 0x1ee63dc8fa89c9f 0x13c450b88050991 0x285e1d083a506c2 0x205642888151ec5))) (q (q (w 0x206a72fc0031119 0xa9a730c81d0006 0x2e72731c03b0072 0x9d22b4c1b90ad2) (w 0x125440d4b9d83fa 0x2a344494e67891a 0x2206440888e951b 0x5a42ac8551121)) (q (w 0x224665881cf076a 0x251e30b894704e9 0x15d419c8ae71b3d 0x16fc0f68a9095cf) (w 0x26141fc85a29cd7 0x315c476890b17a6 0x1c4c3bb904312e6 0x1aac35886b31342)))) (q (q (q (w 0x168e03280db021e 0x21fe76b89dd10fd 0x15d429783891129 0xd141e48d9e9cdb) (w 0x15d42978add1476 0x34737c8871477 0x1924326887f1cda 0x19a42ba852f0286)) (q (w 0x214455f85051c2a 0x2afc737487f815a 0x221a736c0ad10a2 0x2b44288abf957e) (w 0x35dc54a8da49cdf 0x39b473789dd001a 0x50c3248f4510fe 0x385433485750a5e))) (q (q (w 0x28ec006487f8a0a 0x22f254ac52f13ba 0x15d4547880b10fe 0x39b62168dca90ff) (w 0x1432737c5a51521 0x2afc45e4cbd997a 0x89452d4abf9016 0x39fe2ba89449ce7)) (q (w 0x3d1443b85a31079 0x337a2d1c0ad10a2 0x25642dd8e818536 0x39fc45f85a316be) (w 0x18fc44a880b110e 0x15d42978143015a 0x221a2d1c86510fe 0x2a3c2d145bb817a))))))) (q (q (q (q (q (q (w 0x322d1c8650aea 0x187c31489dd15ba 0x267c2df81ed1522 0x3d142f583890846) (w 0x187e2978575015a 0x158e056856310fd 0x2a3c2b189450c3d 0x15d429781430b46)) (q (w 0x372a2b1c86510fe 0xe2459182650856 0x28722d1c5750a5e 0x82c0c583a1000e) (w 0x14bc6cf8b2d1466 0x17dc4a3461f8aea 0x214444388bf034e 0x82c0c58cd7117a))) (q (q (w 0x367c2c78b2d02c6 0x21fe0568575151e 0x22844a3c6651549 0xdb46cf859b074e) (w 0x176422c82a892b3 0x296c4dc8a7d133f 0x256443f8639044a 0x2cb410585750a5e)) (q (w 0xa6c230487f9b3e 0x15bc70a87ab0c9a 0x256629785750ad6 0x25646228e810f55) (w 0x14bc43f856f0ad6 0x7b4737487f8aea 0xe9c795847516ca 0xa6c5a2836d08b2)))) (q (q (q (w 0x14bc70a87ab052a 0x1eac4ca80ad0aea 0x15d42978c870686 0xb94334429590fe) (w 0xd0c1d3495988ea 0x183c33284fe8687 0xf142ed8a9103de 0x341a385af0856)) (q (w 0xa4c4ac8aaf0686 0x2b41c48e150f56 0x15b4666829510fe 0x15d42b5836d1aba) (w 0x19245b243478a5e 0x2a442d181ed1882 0x2b42ba852f0a96 0x7b45b244ff9c2a))) (q (q (w 0x199470b8e6f188a 0x337c27f83c51142 0x21fc14a83471c2a 0x158c05685750a5e) (w 0x2134412429590ca 0x2ac0ac8851110e 0x10bc00484a70ad2 0xfcc54a85db082a)) (q (w 0x7246d28293074a 0x2d944dd85bf1a66 0x39bc0f681ef040a 0x14bc33288bd12de) (w 0x2b42ba8a8f0f56 0x19a2149c58f1c2a 0xa4a1a3c88f0c7e 0x20543d24293878a))))) (q (q (q (q (w 0x2ac0ac880b10a2 0x129c1cb8569009a 0x36941d083f3152a 0x26ec2df8d330392) (w 0xac0f681ef16ca 0x152c5488a2702c6 0xd1c33282931706 0x15d45478e150a5e)) (q (w 0x171430b402b815a 0x3854598802a8393 0xe64739861e8057 0x28ec1d183bf085e) (w 0x242ba852f1466 0x367c105818b0046 0x223a011cb2d015a 0x2252149c63f0cca))) (q (q (w 0x189445e83479106 0x385414980230056 0x8e0568575151e 0xae44380a1111d) (w 0x21942b182950045 0xa4e2fb882e8047 0x8e4328f450045 0x35c0638c0b0cf9)) (q (w 0x10be4aa8864852b 0x13fe2d9836d1361 0x1cca2b1c40f0a4d 0x7922b4c9a71942) (w 0x52c16d8903010e 0x5642078091096e 0x11842ea8044810f 0x2461b684f1169e)))) (q (q (q (w 0x2cca0a5c26b057d 0x2dc40118da91ce2 0xafe0ab8d7a83cb 0x1c620e4c1c904e1) (w 0xabc56084b31986 0x2d344eb44b784ba 0x3dea2d1cbe31682 0x207230fcb290daa)) (q (w 0x221a312c81b0142 0x21dc44a86971d8e 0x3bcc465863f1016 0x1f3a324c8511156) (w 0x35c445f82ff0eea 0x202c33ec2b5107a 0x214443b8697064a 0xe3a36ac83d1156))) (q (q (w 0x564208852104f6 0xf3421b87f508fa 0x23cc35889bd1d8a 0x1d0c37886f9063e) (w 0x1d8440581a704ea 0x221c455816b082e 0x69e32488510af6 0x102c4b18d29190d)) (q (w 0x28b447a83a70baa 0x22541b38f351c2e 0x221c36a857b034e 0x145422041a7907a) (w 0x380464c8c8d0846 0x1f5c3448cf284f7 0x11f42598bdf104a 0x22fc13d8346879b)))))) (q (q (q (q (q (w 0x1ef213dc57b1c2e 0x225428282b517da 0x1f743d885218846 0x148236acaf90d56) (w 0xf344fe880b0fba 0x12bc1d384e1117e 0x5ac21286d508fa 0x36045f68894879b)) (q (w 0xc7c33e45218a2a 0x21dc1e685210882 0x14143de883d04f6 0x27f21e6cc07056a) (w 0xf32290caf908fa 0xf3641e85210fba 0x73233ec70f1429 0x9ec1e6880b0d56))) (q (q (w 0x20f432488bd034e 0x393a0e6c8ab10a2 0x7344d08af919e6 0x22f40d383cd1016) (w 0x22ac428816b0c92 0x335c07d41a7907a 0x2ec0068ac1176e 0x17bc2cf85f10b46)) (q (w 0x2dc46b784b719fe 0x1af207dc1a7055e 0x167c45f810d0d62 0x2dc443b883d00ca) (w 0x1c620e6c1a7055e 0x2c6c3fa815b1b0a 0x126c5ef87d70e2a 0xafc3de88bd104a)))) (q (q (q (w 0x221c0e6880b1de6 0x69c157825d01f6 0x10bc0118505107a 0x2f5c5db40fb90ca) (w 0x221c0d68d30834f 0x69c079889516e2 0x202c157825d0db6 0x1d5c246894e839b)) (q (w 0x73405088db117a 0x21dc56081631156 0x3cc44a84d716e2 0x97436d81a71142) (w 0x3ae20e6c80b055e 0x2b3441284951b32 0x34b445e89b91716 0x3cc44a84d7039a))) (q (q (w 0x202c4eb86db034e 0x69e12e82af1142 0x236c2e18eb90009 0x1acc6bf80130212) (w 0x1db4479866f0eee 0x22f467180530a1a 0x7361868b8a800b 0x23f438987771c75)) (q (w 0x1aac35886b304f7 0x134c5b8887718fe 0x22f46e18495000a 0x2b6441240059142) (w 0x9740e6826b000a 0x228469680b3055e 0x22820e6c1a7107a 0xf3641e82bf8166))))) (q (q (q (q (w 0x184469841a7834e 0x2dc40d644b7855e 0x22f22d1c0a1110e 0x7340d385a3096e) (w 0x27f43b741a7855e 0x73626b848d189e 0xc7411f82390c75 0x1c3c3b782af99aa)) (q (w 0x221c5b888770a42 0x228445584d7039a 0x3ec0d38851107a 0x10bc2d188bd10ca) (w 0x135c15741cd8046 0xe7c14a8108855f 0x3d0424083f90e72 0x63451c850d0a22))) (q (q (w 0x3fc20c6cc7d1fa2 0x26f437b8785091a 0xc7c59942958df2 0x225430c85c114a2) (w 0x1f5c37b8785039a 0x5ac14a88870d12 0x20f443281a710a2 0x22ac07d88a1085e)) (q (w 0x321c72144b78046 0x79607981e48b47 0x221c221847d096d 0x93c2ec8fb7052a) (w 0x69c428816b1142 0x10bc41e886501f6 0x1ec214ac0231156 0x108c2908b730d56)))) (q (q (q (w 0x12de41e88bd0be2 0x1fd441281550235 0x123407984570586 0xa5425b8887157e) (w 0x73444a883d1156 0x69c42888bd1142 0x8c217886501f6 0xa545b88876852b)) (q (w 0x1b5c6c787f4852b 0x11840dc800d0996 0x3cc0b58b551b0e 0x2a020dcc6971016) (w 0xa94153824f05da 0x3cc54781b90aca 0x21dc0b586971016 0x79443241b996e2))) (q (q (w 0x1945d88d1683cb 0x221c21181e51016 0xa545b888770372 0x214441e88a11156) (w 0x10bc43280fb034e 0x6e60e688950046 0xfdc2d382ff1ca5 0xa6c69484cb0ae2)) (q (w 0x175422f85a308b6 0x25145aa88f5117e 0x21dc44a857b06ce 0x221c55f86970c7e) (w 0xad440588511156 0x11bc1f783a6839b 0x110c64c8bbd1c06 0x1aac63f41e58846)))))))) (q (q (q (q (q (q (q (w 0x209425f88bd0a42 0x79443b80651762 0x79621188ab0886 0x1aac395876f0319) (w 0x5ac13980650a42 0x342ea8d76831b 0x27f423e8e410886 0x1a3214ac83d1996)) (q (w 0x1c3c18e8317047e 0x16402986750a42 0x21dc0b58273052a 0x2c02139c83d031a) (w 0x10341d3851308fa 0x1fd43b7836307ee 0x17c29083950732 0x63443b857b009a))) (q (q (w 0x17546ee8998852b 0x2ec441289251bb2 0x19a4139833b052a 0x63443b857b1c02) (w 0x96c45e88a1107a 0x202c0e681e5112a 0x69c42881b9056a 0x8c45588a1107a)) (q (w 0x8e07d8865085e 0x1945658c1f15a5 0x636059885081f7 0x69e3d785c71351) (w 0x2c6a0dcc5d512c5 0x69a0e6c0db12f2 0xe5a0d3c32502d6 0x312c118803b1a66)))) (q (q (q (w 0x14bc0118285168a 0x324621819283cb 0x42c64283d901b2 0x23f41aa80a1117a) (w 0x1c4c3578af30d56 0x1dcc71d410b8d62 0xfdc74386348327 0x984140425b88fa)) (q (w 0x1b6036800c84e7 0x1ae08c807500d5 0x1ac447e871307b1 0x23fc5ee40758d56) (w 0x32ac39c85950c3a 0x12540628075021a 0xa561778c7480eb 0xe5a14dcaff1015))) (q (q (w 0x15f414d440d95ea 0x944383828c8537 0x2f605e88bc885f 0x79222bc0091559) (w 0x8c14282c716ca 0xa3a25bc5750a5e 0xb1a2b2c28b150a 0x37822bec1ed0b7e)) (q (w 0xbdc01145958b66 0x8e44b085968b47 0x1c2449b879d03ce 0x190423383b707be) (w 0xc4a0f3c61711b2 0x2f944554313979e 0x2fc470a8251107a 0x30522e0c0230cca))))) (q (q (q (q (w 0x22ac57d86f111ee 0x79c5ef45c78046 0x17dc0e287d70fc6 0x38542e341e784a2) (w 0x154c0f388bf0cc6 0x22842e088bd0046 0x20f414d880b0b46 0x364400641e78536)) (q (w 0x3c9c70687f51b0a 0x1c5451188db112a 0x146446c87e30fbe 0x29ec2d745c78996) (w 0xa2c4bb8e0c8c83 0x2dd46c2824f0fea 0x2252145cf270c82 0x2092145c28b123e))) (q (q (w 0x56c0ab8bcf0eb2 0x20f444385c70516 0x27dc76987bd0176 0x8c0f388510576) (w 0x168c45085c1117a 0x214205dc29b1016 0x150c09041e79a86 0x1c014809f0826)) (q (w 0x27bc5f48229049a 0x32bc68683c31c0e 0x141414d898f0846 0x16ba04fc9f70176) (w 0x69a126c64101da 0x109468041a781c2 0x16d45228f2a8517 0x17065d28bc88787)))) (q (q (q (w 0x171e15d8d851a19 0x171a320c48d19d5 0x298c3fa888702aa 0x21e45b08401104a) (w 0xbdc15d8b7110ee 0xa6c705885109ae 0x8c44a880b0176 0x2dc404f8b328b8f)) (q (w 0x171c76986690576 0x27e05d85050c22 0x8c14281b91525 0x1926246861c8373) (w 0x152c44388fd0b1e 0xc5c0b18a3b0e1e 0x19341288a81049a 0x38544fb866910a2))) (q (q (w 0x141429785751b3a 0x2ec01182f70c22 0x2f622e3c5c71016 0x335418d8d3518b2) (w 0x3a6c387872b0ede 0x221c43b83250182 0x214415d809f16e2 0x20f42e388ab17ee)) (q (w 0x8c14d82f71016 0x2ae470a409f8176 0x22f22e3c09f1156 0x82457446bd928a) (w 0x8dc5e780a9012e 0x349401d80071782 0x22ac2978575168a 0xfac1f388bd107a)))))) (q (q (q (q (q (w 0xa6c14285a707e6 0x171c45f8023013e 0x25e1d0880b0176 0x2ec04b8d9d1155) (w 0x14bc4fb8e6a812f 0x19a42cd82098aea 0x36742e385050536 0xe9c4058e150176)) (q (w 0x28ca04bc0971156 0x1b561d183391262 0x2fc28284fd13a1 0x18a401182850c0e) (w 0x22f470083a50412 0x14bc2ba89f70daa 0x202c2e3809f012e 0x2ec4558d9d0536))) (q (q (w 0x29c40b18a80817f 0x94405f842d001a 0x7944fb836b10a2 0x22fc01182f90536) (w 0x14bc04b880b0b8e 0x2ec4558d9d0aea 0x7c41348dca817f 0x181c12085bf084a)) (q (w 0xe8c1d28023050a 0x2262120c5750a5e 0x27c4fb82410646 0x367440585c7117e) (w 0x317c003800b0176 0x22ac2978575017e 0xa1414d8097074a 0xc9c13440bf8046)))) (q (q (q (w 0x16fc31481f1131e 0xe942e3820908ea 0x367429780970746 0x8c1428e550176) (w 0x38542ba89f70536 0x19a4455880b017e 0x14142e388ab1c2a 0x27c45e40978176)) (q (w 0x8260db8b48817f 0x22fc120c65f1ac9 0x9a605d84cb09ba 0xaee15d82df1861) (w 0x55415d8bf710a1 0x35a428687f508fa 0x29d417b883d0a66 0x25c01182f70536))) (q (q (w 0x13fc1d342bb8176 0x22fc55d84ad0982 0x21dc15d84dd04d2 0x9a605f809f0176) (w 0xaee5e785690fe9 0xc9e17c84dd14ed 0x123c0d38bf11576 0x20f443b8887104a)) (q (w 0x27c011829b0176 0x2b5a0d3c269012e 0x1c3418d82370152 0xf941f882f91212) (w 0x381c40288bf0996 0x12a41d3802506da 0x263c6ff8cfd0052 0xa6c0d384231666))))) (q (q (q (q (w 0x2fc04b85330046 0x14cc0d68894834f 0x2fc04b829b0b76 0x2ea04bc80b034e) (w 0x380432f88bf0252 0x15ec40589f710a2 0x25e04f88bd012e 0x112c7008665057e)) (q (w 0x2cdc01182851caa 0x143412d8510813f 0x27c41b87db1902 0x22fc700866505be) (w 0x173c72a857b128a 0x2a4c2ea845b0996 0xd9c59b8023050a 0x1f6c3b88812813f))) (q (q (w 0x27c15f88371066 0xd9c2ea845b0996 0xa142258e551526 0x199459b80970046) (w 0x15ec4a288bf1c02 0x181c1308e6c813f 0x266c2db83a7001a 0x36745ae84b7148e)) (q (w 0x15ec4a28b370a5e 0x3804332809f0056 0x2ec38d80b28177 0x199404f815f0056) (w 0xae7008b37012e 0x10d42298ef11905 0x1acc4a888f30eee 0x105c24686ab0d52)))) (q (q (q (w 0x10d458a8c82813f 0x1d5c47989510eda 0x27c086804d158a 0x105c58180d90192) (w 0x15ec1bc8553091a 0x22f444a8887012e 0x2c3204fc8510056 0x34a205dc57b03ca)) (q (w 0x2ddc44340bf9d42 0x22fc0118895117a 0x34aa0afc8510056 0xa1a0d3c57b0176) (w 0x1aa438381e5995a 0x31843af870d0f9a 0x96e20b82f908a6 0x57a134ccad0ac9))) (q (q (w 0x27e700809f1662 0x31bc6a88e0f074d 0x242408688bf009a 0x313c3bb876d0d66) (w 0x25c05988411066 0x132c72a844b0056 0xa1454985d508b6 0xae1b38b370046)) (q (w 0x3a342df82350155 0x76411780aa82bf 0x2140af8571173e 0xe5c0d383c70072) (w 0x145c28c80bf159e 0x228470b8f350122 0x6e42ea845b0056 0xa1404f8a9306ce))))))) (q (q (q (q (q (q (w 0x2cdc04b81030046 0x21442bd85f11c02 0xbe456b89fe8057 0x25ac68983a6813f) (w 0x2740dd40ab8056 0x2c9204ec57107ea 0x57e2d380bf8bee 0x2147208515013a)) (q (w 0x40c0118285001a 0x22f47008b37012e 0xe5c70b88bf1196 0x2161b1857b080a) (w 0x21401d815f0ae1 0x2ac2028363072e 0x22fc46588bd124a 0xac011857b1c2e))) (q (q (w 0xd8c1d3408590a2 0x17043bc8c4b095e 0x2142ea84251d42 0x214459b8023050a) (w 0x2252042c02b0af6 0xe6402688a111d2 0xd341b183a7077a 0x25c01182851896)) (q (w 0x10942ea857b166e 0xe5204ec43f0846 0x10fc04e836b174a 0x3f204ec57b0baa) (w 0x8c14280970206 0xe9c2398e9d0157 0xdac2228335001a 0x274492836306ce)))) (q (q (q (w 0x15c40c887d8834f 0xe9c63783ef117e 0x20d464c84cb08de 0x2cdc04b80230166) (w 0x33d419c83350af6 0x8d617c8a5283b3 0x259a055c44b0155 0x7b45f0428786f6)) (q (w 0x15c40a081bb04e6 0x22fc32f85b30e8e 0x19fc71983a7050e 0xcd445081d90156) (w 0x8c142800b19ea 0x11f42bd8e01166e 0x8a055c1a7013a 0x388468d414199a2))) (q (q (w 0x3457380b3106a 0x380459b80970cbe 0x37b20ecc9250af6 0xe42378571081a) (w 0x340dc8c991c42 0x76405d80b3106a 0x15ec4928b37012e 0x2ac0d3809d0282)) (q (w 0x2284428802b010a 0x2bd42b54085810a 0x110c22485d5084a 0x17cc3bc857b013b) (w 0xac0428e411bb2 0x21c4711888e8057 0x3e445ca4085906e 0x2140a18b79117e))))) (q (q (q (q (w 0xc7c1a283e907d6 0x108c2248ec906e6 0x330c2e884150baa 0x8c1a6800d0886) (w 0x2ae7208b37012e 0x195c2b9822d0375 0x375c22840bb8b66 0x20f40a0c0b309aa)) (q (w 0xe9c05d88bf1142 0x3b2469283410bd2 0x17542128c490892 0x110c66185d1082a) (w 0x2cdc04b8023050a 0x2ae720800d0156 0x20d43ed868b1239 0x105421188a10282))) (q (q (w 0x15d459b8097050a 0x33f405dc023117e 0x5062ba80ab000e 0x1acc032868504f5) (w 0x21dc41286ab0d62 0x20f40598dc30212 0x1c67e4143917a 0x6e62ba80ab034f)) (q (w 0x2b3416d82d50411 0xa040998d948377 0xd241e381bb0292 0x4ce0038e410892) (w 0x1940688a8515dd 0x34643b882511f2 0x34606882d91049 0x21dc41289e900e9)))) (q (q (q (w 0x50c45e8dc301a2 0x2e5203ac83d0166 0x4cc03ac075035a 0x176421284231142) (w 0x25c01181410372 0x15d4055802f166e 0xd243268d4a81a3 0x25c03a80228267)) (q (w 0x2cc41e4075966e 0x3442ea8cfc8283 0x3462ba80ab000e 0x27a46e18f97145d) (w 0x20c442087e9052a 0x1abc57981d28287 0x2a40a18b5b021a 0xa040c7820103ea))) (q (q (w 0x6440db8041159a 0xf1c2b78ba50752 0x2742ec85d50692 0x6b403a8cfd0892) (w 0x40c01188a1172a 0xbc0038b37012e 0x15c2020c0d10156 0x201471086a30266)) (q (w 0x2ac00380410846 0x151a020c0d10bd6 0x19a416b86350bb2 0xcfc168820f03e6) (w 0x110c2e885d90892 0x14bc5868b45036e 0x2ac06885eb0082 0x27655784488083)))))) (q (q (q (q (q (w 0x2a40868b5b0285 0xa040c7820103ea 0x2b342da866881a3 0x17ac2b6807501a2) (w 0x12401e8043005e 0xf1c1dd83a90baa 0x6b400385d9074e 0x2e54229875f0d66)) (q (w 0x109404e831f010a 0xd34055837106de 0x8c59b84150082 0x13ec4804075812e) (w 0x1d42b085e90176 0xdc40038b370e32 0xdbc212809d0bb2 0x110c22480ab0082))) (q (q (w 0xdbc5b68aae8083 0x1124720852f05a6 0x57c58640758aea 0x385c45e88bf00ea) (w 0x1040118575060a 0x384c32887e280eb 0x15b42d38e8d0152 0x2e9462280430092)) (q (w 0x140c45f80230bd2 0xd241d083bb078e 0x33f4224828b0baa 0x22fc2fb80751876) (w 0x10459b891b117a 0x8dc7da4049800e 0xe401f80858152 0x108c1b8845f02ba)))) (q (q (q (w 0xfe265810314e6 0x15cc0ae803b0109 0xe9c1f483f107de 0xd242208b010baa) (w 0x147c29384cb007e 0x246c45e80750046 0xac02080970206 0xfe00388bf10a2)) (q (w 0x2364042c2f91df1 0x227a055c4cb013b 0x21dc41e889500ca 0xbe42fb8b250b4e) (w 0xfc2f48da90177 0x246c45e80750046 0x22fc0208b37012e 0x21440158049000e))) (q (q (w 0x1a8c1e38bae807f 0x17a405d40d18846 0x4ce04b80230a3e 0x4cc2658fb11129) (w 0x22f4011803f01a2 0x22fc0208b371236 0x57201fc8510056 0x64404f40d1881e)) (q (w 0x2e9c50f8409013f 0x110458085d5074e 0x1c45f80230692 0x2ec2f4852301a2) (w 0x21446c84cb1b52 0x40c48d88bd117e 0xfc0038023012e 0x10459b80750092))))) (q (q (q (q (w 0x15ca01fc8510056 0x3cfc1f183e7013e 0x8c45f8851166e 0x8c6bc81328093) (w 0x22fc44a88bd166e 0x108c6be83a70092 0x3422185d5084a 0x10448d8e41007e)) (q (w 0x110a01fc8510056 0x2252024c04109c2 0x1122042c0751b52 0x198c03a851f14be) (w 0x2bb443b409f8082 0x21404f84cb107a 0x21659b80970046 0x110c2128d7d074d))) (q (q (w 0x10401f8049010a 0x3b2201fc8510056 0x3372020c4431986 0x1d401f8041166e) (w 0x75a01fc02b10a2 0x22f433188bf08fa 0x22fa024c0230962 0x8c2d385b3017e)) (q (w 0x26c0ae4075917a 0x29fa042c52507ea 0x165432a82ed0bea 0x22fa03ac075117a) (w 0x22f4011807503ae 0x13d404e88be80eb 0x11f401180750996 0xe9c02484b1117a)))) (q (q (q (w 0x223a024c4af0946 0x18ac6574075972a 0x17bc02486390cd2 0x14059409d8be2) (w 0x12404b88a1104a 0x399442887ab007e 0x164288b37107a 0x2740d6842300e9)) (q (w 0x25c00288bf0cd2 0xac01f8049166e 0x1642885ef0f56 0x3f447ac8dc30e11) (w 0x1cbc3898777117a 0x27a435786b10d66 0x228403280b3021a 0x20f404b88770046))) (q (q (w 0x37e40d380f8813b 0x1d41d3809f8846 0x2740d684a90976 0x25c024810319fe) (w 0x2760118285166e 0x372a059c0491141 0x367c2a5843f04ee 0x15d429786210c52)) (q (w 0x10941e482cc8177 0x61413b83c3041e 0x2a5c08640bf8a5e 0x25c43b88bd00ca) (w 0x11f405f854b0b1e 0x367405d85750a5e 0x1243348d270166 0x20f404e8e150176))))))))) (q (q (q (q (q (q (q (q (w 0xac01f8005166e 0x188c557400590a2 0x15d470a8a330cd2 0x1f0c450409d8a5e) (w 0x8c21f8e0700ea 0x27423e83a7012e 0x12ac25e8669166e 0x2282059c049097e)) (q (w 0x111403a84151b16 0x2cdc04b80b31666 0x12fc25584bd013a 0x1d2059c47d0092) (w 0xe9c05984ff19a2 0x12fc25584bd013a 0x25c0118b370092 0x2282059c0491142))) (q (q (w 0x25c0118075046a 0xe9c05988bf013e 0x12ac25e809d19fe 0x11f40248005097e) (w 0x40c0118285007e 0xac4288b37012e 0xfe2258140800b 0x2142024c0d50331)) (q (w 0x15d404ec44b079a 0x27e04b8851166e 0x2ce54c87510219 0x22f420b848d1156) (w 0x21dc44380650142 0x27c03a883d1142 0xac4288b37012e 0x2ca03ac575000a)))) (q (q (q (w 0xd3c1aa86750c06 0xc9406c80c90e52 0x22f420b88ab18aa 0x25c03285750142) (w 0xac43b8005110e 0x147c1fb8cf8813f 0xc940248825012a 0x13fc27988871156)) (q (w 0x25c03285750046 0x58c66240b38cc6 0x38dc0ac8bcf03aa 0x12e42e88b4f074e) (w 0x19944a382df1be6 0x5642b140bb812e 0xbe44db87f4817f 0x3460ac8a608193))) (q (q (w 0x1c1c35988fd03c9 0xe0c399872b0e2a 0x3660328b53069a 0x40c5bf8087074d) (w 0x1acc134408782b2 0x105421a87530e0e 0x11f404a8b85169e 0x17dc06480d9010e)) (q (w 0x12441280bb117a 0xbe40328b37064a 0x22ac04b8023117e 0x1264438877112a) (w 0x15d443b88950166 0x2144002802b013e 0x214459b883d00ea 0x1aa40858db880eb))))) (q (q (q (q (w 0x2254246841718fe 0x8c04b88a1110e 0x22f44288b37107a 0x16ec0158877000a) (w 0x144434087800a 0x30cc42b8c54813f 0xd341aa8c5d1156 0x1cec7d884df04b6)) (q (w 0xac41e8023050a 0x385c45f85f7166e 0x21c18288bd10a2 0x105c04b800500ea) (w 0xac43b8895013e 0x1160228460810f 0x27e22c8b211e55 0x2ce0c483431659))) (q (q (w 0x2ee31183210b5e 0x11405d8371013d 0x25c0818d5d0c9a 0x17ac0118285166e) (w 0xf3c16340458a5e 0x9842158dcb0c96 0xb94059800d1eda 0x8c14280910bd6)) (q (w 0x27e2978e1f166e 0xf3c30781f1058d 0x129c13083a31b96 0xa1462e852f001a) (w 0x15f42d240bb8046 0x624059854b0746 0x387c04f84590176 0x1143348c5d0122)))) (q (q (q (w 0x2cdc01182850a5e 0x12441e40458bd6 0x17ac334844b166e 0x11401f8b31008a) (w 0x2cdc04b80050056 0x21c42880750bd6 0x2cdc04e8096807f 0x21442f58665010e)) (q (w 0x2f4a022c075007e 0xc0c322831b047e 0x1aa435889170e26 0x25ca024cc7f05f2) (w 0x169c443804914ea 0x11443b80971b3a 0x8c17c802b000a 0x1d401f8945117e))) (q (q (w 0xfc2f586651142 0x214459b883d00ea 0xae5e78a10800b 0x1fd201fc49d1e79) (w 0x120c6e040459e5a 0x254420c4049899a 0xc246408d4480eb 0x3b64712408789ba)) (q (w 0x1f5c0b340918bee 0x9bc37b86890f0a 0x8c60a8004812f 0x168c18b870d11ee) (w 0x8e05f8838800b 0x198c64d89ed0129 0x27e33187c4813b 0x214442c8c2313d5)))))) (q (q (q (q (q (w 0x27c33185ef0572 0x2d8a04fce170b0e 0x38ac32a83a107ce 0x3bb443240b39aae) (w 0x2fe35a88508177 0x2ea064c0db066d 0x21dc45f85870156 0x17aa055c8bd013e)) (q (w 0x2ac33288770b0e 0x202c6f888768157 0x27e04f88be8177 0x345206cc665025d) (w 0x390207cc98f0946 0x254c04f410b8966 0x2fc43b8b510176 0x3e205fc88710ee))) (q (q (w 0x3e6211880512d6 0x2d44097c1d710c9 0x4ce23e8877013e 0x50603e80731841) (w 0xce461b8ea10731 0x31d401f81d68287 0x225441288ab2012 0x235c38788fd0b56)) (q (w 0xc5c38689171c26 0x219445985f705f2 0x2d440a08143000a 0x3ec201fc58701f2) (w 0x3d244d088fd1d56 0xbac04886ff018e 0xbe42fb88951c4a 0x1ad4428886504a2)))) (q (q (q (w 0x2cac720800d005e 0x2ec0028133007e 0x2fc07c8b51013e 0xe9a017c0ab10ee) (w 0x12c406c882d1752 0x2fc01788bd0cca 0x3502017c8770156 0x332201fc3a71d42)) (q (w 0x23844fb897d000e 0x38f419c8581000a 0x27e25484428123 0x355a055c4231411) (w 0x381205dc00509de 0x1a8a05fc32d02e2 0x3e658880d9955e 0x13e447883eb1451))) (q (q (w 0x19bc1e985e28267 0x5062f187b511e6 0x1b920a4c27d10a1 0x6846c4415f98e6) (w 0xf46134171833e 0xfb404789fb014a 0x6663b9861a811f 0x502047c237011d)) (q (w 0xd4c472414189ae 0x57458c8bac834f 0x6de240841c835b 0x6e61d284f704cd) (w 0x29aa0ddc26110a1 0xad46b041d39b06 0x17e42408a3683ab 0x185c0fb876283b3))))) (q (q (q (q (w 0x2a720f2cce7063a 0x21420f8c7530fae 0x9fc428417982f2 0x60e0c1885083ef) (w 0x2142100c8d310a1 0xa0c42842098502 0x8d615b8850841f 0x21420bfc17f10a1)) (q (w 0xab4428425b8556 0x97612e885084c3 0x214212fc25f10a1 0x61442841818302) (w 0x6260c48850830b 0x62a133c26b0581 0xb7c428418b84d6 0x9ce16e885084d3))) (q (q (w 0x214213bcab510a1 0x2b34428427b95c2 0x9fe560885084fb 0x2142140c95d10a1) (w 0x2edc4284283946a 0xa6e5ba8850850f 0x2142155cbbb10a1 0x2f8c42842ad9872)) (q (w 0xae66e98850856f 0x214215fce5710a1 0x290442842c19d3a 0xb367b48850858f) (w 0x3dba168c63d10a1 0x9ac0e842d584d6 0x19e033885083a3 0x214216bc9df10a1)))) (q (q (q (w 0x1e6442842d9930e 0xb763b4885085b7 0xb8a16fc26b05cd 0x1b7c42842e384d6) (w 0xb9e49c885085cb 0x18fa175cf0910a1 0x124c428430384d6 0xd262cf88508613)) (q (w 0x2142057c26b015d 0xb4c42840b98172 0xd5613583c085a7 0x21421b1c62710a1) (w 0x9ac0a340ad815a 0x9ae81f8850828f 0x21421b5cd1110a1 0x371c428436f94b2))) (q (q (w 0x446088885086e7 0x2142020c04110a1 0x27542e6437b919e 0x144424397865a) (w 0x8413a43c19112 0x1f0434487b701c6 0x19746f3865a8043 0x264c14c89208787)) (q (w 0x35bc00285bb15a2 0xf3648d85ba878f 0xf061e080a11125 0x6b21e6c3cd1179) (w 0x101451883eb0972 0x264c5fe8d650742 0x246c1e383cd09e6 0x143318b3d117a))))))) (q (q (q (q (q (q (w 0x16cc0bb8652835b 0xb7c14143c797fa 0xe441a5854112da 0x2eb40038f33007e) (w 0x10141d08aa509e6 0x1984385899307d6 0xfe5688bfd0466 0x2a419e86fb0b15)) (q (w 0x57403b808d0722 0x321c516830b1372 0xfac490870b007e 0x264c75784051462) (w 0x2b445fe8233078e 0x198456386610a36 0x22ea046c1ad1182 0x25fc046861118a2))) (q (q (w 0x183412f85da835b 0x26c2dc804a84bf 0x4c4160800d010a 0x10fc1c5838d04be) (w 0x2ea4259815d0676 0x12e27a84050a4a 0xfac742806d0721 0x1b62228cf51202)) (q (w 0x3f40a5815d0096 0x17bc1bc802f000a 0x101429280ab0bd6 0xe9c27a8ba90966) (w 0x14c4331897f0176 0x574292404b800a 0x13d45d484b3080a 0x198c4bf80bb074e)))) (q (q (q (w 0x3c0c6fb8cf2810b 0x22ac459882502d6 0x214036831f107a 0x2ea4259804b05d6) (w 0x2ec1d384f5080a 0x22ec0028663005e 0x202c1bc897f035a 0x225455188868097)) (q (w 0xaa403b8c8700db 0x16f411582310152 0x2167b28eaf193e 0x196c14c845d00d9) (w 0x17441758f65010a 0x140598d710ba6 0x102c1e583a108fa 0x198c30880bb0992))) (q (q (w 0x3a8428f852502ba 0x221a036c6630176 0x132c27988951f36 0x1b633182eb00da) (w 0x2164128f57110d 0x221c20b8adb1605 0x214265851f08fa 0x198c05d8ea1112a)) (q (w 0x222042c80b0096 0x3f34368805f0d2a 0x238c1478105027a 0x1e3438386b30d72) (w 0x66c5bd855d0f2a 0x22cc43288250a56 0x11f400287251156 0xea475084f30a3e))))) (q (q (q (q (w 0x2ec3088a17074e 0xd34443883d0cc6 0x2cc2e885f509d2 0x14308808509e6) (w 0x1b43318379005e 0x1b6405808d0096 0x1fd40b5805f141d 0x20f406d8bcf1156)) (q (w 0xbdc5084085910e 0x21943fa819b00be 0x20f40028bcf1166 0x2740ac80850692) (w 0x202c1bc802f00da 0x17546f5402f8096 0xe6401e82d300db 0x1972042ccf5071e))) (q (q (w 0x16cc2bf8a431742 0x17542e884611bba 0x10ea044c36708b6 0x31ba046ccbb1696) (w 0x984100409b8846 0x31606287fa8167 0x72207ec5c31d71 0x2b7a098c9a111fa)) (q (w 0x138a0aec1ed040a 0x2ac1d341ad8bee 0x2ae4c784af0946 0x72625284b51a29) (w 0x22f20fdc1fb14d9 0x2b40c6422b8142 0xb06079837284bf 0xb4e4d08951107d)))) (q (q (q (w 0x186430b83b70b2d 0x9443798de485bf 0x104c053430b8336 0x22c48183a50746) (w 0x22e0aa8009000e 0x1b4a1a5c785039d 0xeac4b2438b85de 0x16921c6c3171216)) (q (w 0x99c08e438f8c5a 0x8440164267979a 0x99a016c1870a9e 0x1b0445e41879eee) (w 0x7c2d2854f02c6 0x11f444a85e10f6e 0x11f448c88c08423 0x1dec09488a284cf))) (q (q (w 0x84444b88c304ce 0xb40c38e3f0742 0xd941f4800d0baa 0xe441cc858107d6) (w 0x38f447081970672 0x8220c3c5d10846 0x61c0c482e5071e 0xd940068e3f005a)) (q (w 0xe442ea85d90742 0xb619c8e3d11c2 0x204c28684d30325 0x1c220c3c835106e) (w 0x14347ac84d30ee6 0x61c44a88651142 0x1efc38a88fd12b6 0x22ec2f087c10f6e)))))) (q (q (q (q (q (w 0x11f425e84bb117a 0x65c1b18e3f12fe 0x10941d383a90b02 0x108c016837713e2) (w 0xce41c883990aee 0x150a0c3ce3d11c2 0x4642a7818b16ce 0x1e6c25e84af0792)) (q (w 0x108c1bb8043008e 0xce41c883990aee 0xe9c0c3835511c2 0x175471e8425005a) (w 0x131a016ce3f032e 0xefc2d24043877a 0xce4034895702fa 0x22ea034c02d0baa))) (q (q (w 0x1a603484230122 0xfdc23e8d3b1141 0x1a4212802d1d42 0x24624a868080d3) (w 0x2932034c0691c7d 0x61e2ea8395148e 0x160421182791175 0x238419c8069030e)) (q (w 0xb671e8425005a 0x12bc7508c6b074d 0x1c46da8339186e 0xb44928e3d001a) (w 0xb60168dea80d3 0x27820c3c4b11101 0x31f41c24047808e 0x1cdc0d941938212)))) (q (q (q (w 0x18143278330832f 0x82654f82e68367 0x147a07cc13301f1 0xdc7aa42119d42) (w 0x99e06d8970806f 0x1f0434480db04e9 0x2d4c483837485cb 0x147c5d58a4c85cf)) (q (w 0x3f4a198c5d108b6 0xd5666d8d6707be 0xb9a1b1cbd10455 0x2c9a173c005074a) (w 0xf540cc43658b02 0xdd62c083048333 0x1b021bbc5811c2d 0x123430e8e9b0a6e))) (q (q (w 0x140431b438f91fa 0x12e43308bfd15a2 0xe5e0718396872b 0x126c20b80d51605) (w 0x1f9410843998456 0xdca108c4f30cc2 0xdce4648cc313ce 0x181434382d50c65)) (q (w 0x3a8c4dc8ae285ab 0xc941a5874e8743 0x316c319434b9b7a 0x19ec49d43a38c62) (w 0x2c3c30c43a99226 0x19e033883c877b 0x32a21e4c5f9187d 0x31c21e5c63b09b6))))) (q (q (q (q (w 0x240422e43cf80c6 0x198c6b884f30532 0xa6466f8c9e87a7 0xf4e0028d7107a6) (w 0x20a21efc251124d 0x226a1f2ce671116 0x1cd21f3c88d0142 0x1ce429a84890f66)) (q (w 0x28f430b8bdf0792 0x268447e8fe71c72 0x38c12884170bee 0xfbe39d87cf019e) (w 0x10e430b86e120c1 0x1c3c3eb87971f7a 0x2684344869f137a 0x373424284970df2))) (q (q (w 0x17dc39d83ef0cee 0xb4c34143ef882e 0x35c02c87a485a7 0x1b7430083a887e3) (w 0x38421d4c7150d66 0x1edc47e87c10e2a 0x14221fac7bf12b6 0xefc1c844059562)) (q (w 0x60441e43bf878a 0x10262ec81488303 0xb32205c1bb03ed 0x10044d742cd81e6) (w 0x102422f440d864a 0xf6078811d007a 0x482083c1071079 0x30aa204cd971a7a)))) (q (q (q (w 0x1ed448b84e507ae 0x1be037883c87af 0x103e00280ed1b19 0xef220ccc250c5d) (w 0xb442c43bd91fa 0x78441e441d90c2 0x59e0b5816683c3 0x108c374809f1a29)) (q (w 0xbcc11f86e6813f 0xbce4858317063a 0x1fba212c0d51789 0x10b63f887f70006) (w 0x10d640e801f1cc1 0x216a1a7c34f07ad 0x7621ebc85d003e 0x2c4422344398ee6))) (q (q (w 0x2ee33180ba8877 0x4421e0ca8d0781 0x13e40444111822a 0x4560028e2a8113) (w 0x2fa011c1590045 0x141e140bf81c6 0x260048f9881c7 0xba035c15500d5)) (q (w 0x2ac6d443c38bba 0xc62958030887f 0x39a215ec2bd1079 0x14ac3528a1b0c26) (w 0x1cbc748883d002a 0x73c4a0875b0f22 0x105c78e875711c6 0x20f200ac3250456)))))))) (q (q (q (q (q (q (w 0x5ec41e424b8496 0x5e60bc883c82f7 0x20f2223c5831079 0x15e441e44598b0e) (w 0x11ce2c2883c88df 0x20f223ac57f1079 0x92441e42b38566 0x1fe03f883c8493)) (q (w 0x20f2041c0831079 0x1cc41e407980f2 0x5fe0bf883c80e7 0x20f2158c2b11079) (w 0x6a441e425b84b6 0x6ae0d5883c8353 0x20f20d8c1b11079 0x1f441e417d82fa))) (q (q (w 0x76e0ed883c80fb 0x20f20d7c1af1079 0x2a6c41e4235846a 0x77e0ef883c8907) (w 0x20f20eec1dd1079 0x70c0df41e383c6 0x63e0e1818e837f 0x16320c5c1c30315)) (q (w 0x70c0a544898386 0x70e2408c468297 0x15242a6820b0315 0x128e15e85f08927) (w 0x12962f085210f6d 0x522253cbe70541 0x25d2254c25d04c2 0x14dc78340bf817e)))) (q (q (q (w 0x172c80742e585ca 0x2112256c26f098a 0xfd2257c7490bfe 0xf543db88fd0ee6) (w 0x12c63df895b0a26 0x353c00644b59a72 0x78225bc2b100f2 0x1cf44dc829902f6)) (q (w 0xac47bf407d80fa 0x13062e48bfa8977 0x3a52262d0450ce5 0x15426286cb0982) (w 0x40c0578cb700b6 0x1e2c3e08689050a 0x23bc43485e50f6a 0x16e2f287c10d12))) (q (q (w 0x232260c1af0019 0x262046c49b064a 0x7c1e04035806a 0x24ca04cc44b0606) (w 0x1b34606800100ba 0x9c400e81748003 0x1b0c0f582531f86 0x36846fc87e6803b)) (q (w 0x12ac096405d8846 0x4b604d88eb1aa2 0x353c151830d037d 0x1c40068e5104ca) (w 0x3cc08e807b0106 0x1754106846080e3 0x3cc1ee83670bb2 0x30e09580c280f7))))) (q (q (q (q (w 0x17ba095c1b10975 0x117c7d382a70c9e 0x140798d81056a 0xaf2181cdf9041b) (w 0x142f785eb0912 0x193c79881be8783 0xa941518447061a 0x3cc15a8c07151e)) (q (w 0x111c251445f800a 0x131623881be8957 0xcfe25e833f0891 0x3202ec0f300b9) (w 0x7562ec842703aa 0xa8207cc42301f1 0x35841408229037e 0x8a6130825d0952))) (q (q (w 0x2d7c59e89450195 0x5fc46440cb8b02 0x116424185f0884f 0x137e1a28b328993) (w 0x3e8a1f4c3e91f4d 0x2a3a270c16b1496 0x5fc10744e3888e 0x23240ea854489cb)) (q (w 0x36ec00644e986de 0x11642f844ef9356 0x124a27dc2b309eb 0x6c425b44938baa) (w 0x13fe130828689fb 0x33fc0dd818103ed 0x8b40df4501846a 0x99407a8d4f0546)))) (q (q (q (w 0x8b616884e881eb 0x782281c0790241 0x78a0e0ca210382 0x78e15382a50c12) (w 0x98c15381a903e5 0x8aa131cc011372 0xb1a1f7c2f907de 0xf6c22842c78302)) (q (w 0x102c00643db88a6 0x76e037807903b6 0x5e400689b9056d 0x78c0f042b782fe) (w 0xbf42d58bea88a3 0x114e7878caa85fb 0x37f412a8fa11381 0x10dc2c984850c26))) (q (q (w 0x1e2c3c289bd1b7e 0xcb437886f70df2 0x5ac4d682750656 0xcb611584170a56) (w 0x160419c84930881 0x164c0b7853a886f 0xd6e26a835a82df 0x286c0e78c051b4d)) (q (w 0x58c0ee41cf8a56 0x2d541f48ed68927 0x1bc03c84b7001a 0x2b5416483a287d3) (w 0x378c00642c9861e 0xb24215894911c2 0x24d411986051712 0x2ff40bb83f30266)))))) (q (q (q (q (q (w 0x2b4410881c909e6 0x6452b80dc82ef 0x6609c813d024e 0x7262798b1d1cb9) (w 0xc3e3c68efd0ee9 0x644231834d1cf5 0x14a41c984bb0c9e 0x3cc15885d70baa)) (q (w 0x16740be854a8727 0x9942158f168747 0x1bc03c800c87e7 0x8141058a20896f) (w 0xfcc25b8116840b 0x19b41c982b101e6 0x45e45988650bba 0x58469d82e11ced))) (q (q (w 0x2a20b0c59d008a 0x13e4421829d184e 0x6e417683430546 0x7740d7800d1386) (w 0xfa430281610496 0x98c0be85dd0cda 0x22846b982b101e6 0x16740be83f30a9e)) (q (w 0x98c2ee866d0b12 0x5861c982b101e6 0x5f60f1817b0981 0x92c31a80451f19) (w 0xfcc0be8a210406 0x3cc13182050c0a 0x177433683930562 0x22cc1f481611142)))) (q (q (q (w 0x48208bc865022e 0x5f60758161896e 0xac40be82b10235 0x1146cd889482fb) (w 0x18947f9888683c7 0x1f0434481e302aa 0x1efc4ad87b712a2 0xf5c0be88810bce)) (q (w 0x1774336811702fb 0x78e0bc8276822f 0x2e2101c0eb0171 0x5fc0fb4205846a) (w 0x814077800d0417 0x8d4432825d0406 0x37d443b40ef822e 0x1f04359880b022f))) (q (q (w 0x221c2f387bf12b6 0x3be077829d9142 0x96c0d780f704d5 0x96c13981e281ef) (w 0x7b475f868683c7 0x219415880f304c6 0xfd2077c17d01de 0x22f41e4848d09b6)) (q (w 0x1efc4ad87b711fa 0x3bc44388770bce 0x3cc10240ef9142 0x2252077c0ef10ca) (w 0x3bc23c417d8006 0x116a077c9c5053a 0x196c2e88e351abe 0x123425a41ed8cb2))))) (q (q (q (q (w 0x7ec3b542058bce 0xc5c177821c84e7 0x3afc568421d83ca 0x176475f82a2853b) (w 0x21a46c082b101e6 0x1f2214ec29d09e6 0x18143308667100e 0xc14e88948687)) (q (w 0xd0c412429d81de 0x1f0434486c5117a 0x16e416443938bbe 0x18144c98ad117fa) (w 0xa141c988bd0cc2 0x3bc001829d112a 0x2194158811e853b 0x12dc161882502ae))) (q (q (w 0x33c10e411f9796 0x8408f88b31b9a 0x1f0434487070e2a 0x22542f387b711fa) (w 0x33e14e80ef0006 0xd0c40780af19a5 0xd441cb843c823f 0x16c05788af06ae)) (q (w 0x25443e08689101e 0x16e2f387b711c6 0xe542c78a1b1155 0x1edc471811f00b6) (w 0x16e07780cf0bce 0x20a2057ce5915a1 0x2bc08fc80f0e9a 0x179c3e0871500b6)))) (q (q (q (w 0x16e45980ef019e 0x87633084b90045 0x10b410e874d0869 0x16c40188bd04ce) (w 0x1acc07780030bba 0x16e06785e70f82 0x5d4364879f05bd 0x4c45cc827503fa)) (q (w 0x1f04344880b01b6 0x179c3db88fd0042 0x5d47e4880a82eb 0x33c02d85e70f6e) (w 0x2bc45e405b90ee 0x22542f387c10e2a 0x2892057c0ef0006 0x14ac6aa81fb180a))) (q (w 0xb1c17888ab064a 0x96c3b589c30432 0x1e2c47188b310ca 0x1edc3df87310f6a) (w 0x1f0438a88c70bce 0x21dc057805b0bce 0x5b910e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65969876607802233397861450271364128809),(1,8120885333),(2,2040039),(4,8117549285463603519621),(9,18790686725),(10,463926292795531337),(11,11953868503918762827785),(12,5760474226173810498806831674195984),(14,118788325421875824381231144),(15,139102516093015),(16,207263646523397),(17,9445881507354093265041),(21,648552433953587208),(22,125908377215129),(23,77078208505925740832948344),(24,13209129821303329726471),(26,9961593105865477586959),(27,21460573363691889757585447),(30,7932946729590391365684),(31,5172640916112590991590476486197400),(32,990909028358987828),(33,9298167940976811319452),(34,109960827248721),(35,896320791733747847),(36,53332421566493),(37,9408852904619508170872),(39,792366252090036892903491649540),(43,1153060607122374684),(45,9408875422067821846568),(46,569517405693293012563434856601),(51,1031427681042202664),(52,1031448024021803161),(53,707149264204218513),(54,125909316837577),(55,84121834545192),(56,9408807862025024102553),(57,110510113611816),(58,126033911278583508199702534),(60,84121834528808),(61,77077544364579096785895577),(62,42373848456665525965448584906792804392),(63,84122371432488),(65,110511187370024),(66,70126147105815334437290036),(67,69825498578999),(68,1148544913002586313),(69,554663635899333946507105730693),(70,309517654618958853193173540884),(71,569512871704839009955736592433),(72,15385147560757058314260),(73,1013422626637553797),(74,123709890871453),(75,4612172462716038299684),(76,9334737114967692730421),(77,1148536116775346377),(78,9408960997607634895005),(79,1139528917520556231),(80,16979255381),(83,62871743399174749788635270),(85,123709488275657),(86,127008962437172),(88,21476016169),(89,855784544783220788),(90,544996034964021289),(91,15384953880132746117139),(92,101167351906356),(93,140204444491995),(94,14362312789),(95,6267519613705451839280372053852201),(96,4612140935321771155529),(97,945858736622321811),(98,423386195674996755),(100,572008835427246105),(101,77078208510416143300894816),(104,9445746396616157536401),(108,8449599697538193727694),(110,1207024624592855044),(113,9408911461311812714686),(114,208915598770275),(115,25388475337673277540712452),(116,12101501001654058819601),(122,69521167556555819269013545),(123,968374534258720808),(124,77380661434350473490129109),(125,64987510873690425371467801),(126,563003286044172317),(127,6715317451105015078933),(128,85770296336469),(131,136904567095336),(133,123709353599123),(136,7859002109165579575348),(137,77379554481079565893968025),(138,9445881521099935301838),(139,12987768945744861110297),(143,9297861658262690013237),(148,8523620405),(149,8523364136590958075944),(150,9408825884122061283485),(151,100064081977436),(152,1878069771338424340),(153,9445881522746920943823),(155,13209409044479287631951),(160,4612231007314452742169),(161,8560320698225253752968),(163,9298226487218318581813),(164,103366442500148),(165,833265996822650921),(167,6003801232325042848530973300244486),(168,1148557009912299708),(174,586846450364727971847129333894),(175,17531121683041232512786438),(176,828750302635245608),(179,114861087508179586625478697),(182,66498779297104697331228808),(183,13134644785966536368173),(184,255041339906525182220868722709),(185,34086538346504),(187,77380661434348274265432217),(188,95118829191208),(189,95118829854760),(190,14362288213),(191,90718635196456),(192,125905154768936),(193,828757449729155124),(194,125905692565556),(195,9335047914476721348704),(196,125905155432500),(197,774709854475821097),(198,8412152194057900466201),(199,1026915284114505769),(201,1842126182779527193),(202,7261414630130764430353781572075593),(203,103373488217656165558485017),(204,14020966716625870618705),(209,7261830580099658199337906934710278),(210,69827377684565),(211,1860043277261791305),(212,100617059360808),(213,96218475716648),(214,945824578020953225473837973548),(215,100616522227752),(216,127005875298344),(217,9408979010907908071607),(219,563003285842878534),(220,1148544363515273416),(221,12013690932),(222,14314894102872073764880),(223,1035923583015108649),(224,574473698252265853157117050920),(225,193522435891291),(226,1950092727203307561),(228,77077507516134644034158792),(229,21475319863),(230,3136185205853278904337),(231,487343506729533698696953833369639345266756),(232,702645110458195989),(233,4612122919274464075846),(234,9187437931438745526404),(235,69827377725495),(236,68725987065947),(237,8597011484801921089576),(238,6789194543930004275240),(239,8560118009300832780328),(240,8560118003803140194344),(241,1139511322648936488),(242,114859760166774358537576493),(243,7933059321782179250228),(245,216057927548972),(246,77380661330763833568460990),(248,1945623764675502100),(251,101167016476724),(256,855785096552300596),(257,828762947018973236),(258,68727597703253),(259,990887036851585181),(260,1148557009911996468),(261,828760196896948264),(262,631424683600860771744654745753),(263,103366442385460),(264,9408979012007419896009),(265,71333560125763489279221905),(267,66527366266927),(269,544992185599803465),(272,114860939934234693262360653),(273,9445872502354197463197),(274,9408884439714383716527),(275,12819341489),(276,76170812962240048384081961),(277,8322211925),(278,75264081839173109174968372),(282,101715093651496),(285,15385039471619370270793),(286,27203819665191654587318321),(288,1148557009912316124),(292,97318524297256),(293,97318390079528),(294,1040453574142926980),(301,101717106917416),(302,12282388532),(303,69822218027972258880102425),(304,101717107744820),(305,9408668240540165390376),(307,10330559527381406785553),(308,139100905775156),(309,828762947891413044),(310,9335083938325132976273),(313,1603347994576175149),(315,846777897297674292),(316,139102583955577),(317,1121499673590530100),(318,103915527053364),(319,136901479923764),(320,9298019301845458190388),(321,139100905914420),(323,1144015472704012340),(325,14698586269),(329,8523849836),(330,483383),(331,572024230267830320),(333,6789203547829985910836),(341,1031425481684066356),(342,1032498819066385770107799896116),(343,106397278605297827061506089),(344,101717107744808),(345,136901614297128),(347,77078208303230768560635944),(348,887312493034127412),(349,648571677554802729),(350,136901614051368),(351,68916188137911692437930036),(352,118209782161460),(353,68725181423645),(355,1031425482018947112),(357,544994935452770372),(358,968374536943902772),(359,14093884498192760496175),(360,1031424930250530868),(361,3394583744669620011016),(362,633902378470203583528598470709),(363,1139511871801630772),(364,103366442246196),(365,1139527816062410804),(366,1139511871331786804),(367,14021164875011286925356),(369,860291444220592181),(370,113945723101692527852822553),(371,1121520016971981000),(372,9298122900028573261874),(373,140754199961652),(377,224871603757097),(378,454910296507981849),(382,1720444885033345071),(384,139102516387987),(385,631424683600860768444978765974),(386,139104932921569),(387,4686022490505305563183),(388,1139536064345776180),(389,3800412115392620994589),(391,13245721627099587321897),(393,175931524628521),(400,140202431144086),(401,8523538487),(403,69825498677303),(406,31133566489239490960629780),(407,117106310848599),(408,633901168695811224612172939479),(409,812186592452325406393152118854),(411,69825297031188),(415,125908377247901),(419,14362337405),(420,1148554809278128180),(421,31133566511757490439618580),(423,933473288400140533156809400393),(426,7748194938311834949742509013975084),(429,12618144960201368461319),(433,69824827531293),(434,1121522214786768948),(436,8449622213886123122823),(437,138001058660404),(439,136904768413748),(441,990909028292042804),(442,1139547610292166857),(443,1148554809546907849),(445,1148554809277882420),(447,141304358772860),(450,1842001386330562566),(451,13209454080476500992079),(452,8560329705974398378119),(453,886396201694713413435002290217),(454,11806488213810047451177),(455,15385147562959034818613),(460,47834460299289),(462,544975689837912084),(463,224306412503116),(464,9445881522746383851692),(465,9335097462319832473640),(468,1072094461216180075045761261586),(469,21475205161),(472,24483625863555102978187268),(478,1878118156695740538),(479,1067465825119158408),(480,1153058409106964633),(481,9408960999258513285272),(483,1148557008704381143),(484,208915598630997),(485,871547570167781334698093297708),(486,136904298905724),(487,328796860410282001),(489,9408960997608574673079),(492,1711543788650594349),(493,188022327492687),(494,8523364151435908800665),(495,1387138925356883993),(496,3984960646211910934569),(498,1135023664799686749),(499,1144053407936053374),(502,126457260597391),(503,38386604889079405951229976),(504,238713322655129605),(506,13909408034862911930446),(511,207262841118745),(514,567654128889528428613198018008348772122668),(515,62569327638966539927036037),(516,828753051884134546),(517,101166076813364),(518,30528956027997586175721489),(519,1121514518138265747),(524,77380587633862830148198610),(526,7859132714651801419830),(528,31133566376633007601950745),(530,563016479579283481),(531,824242853374230568),(535,238047958835238),(539,616563358684819084082625814569),(540,208915598680155),(541,1139527817807642820),(543,1026944424528748676),(547,136904835899432),(550,13208364209366274596947),(551,114860570999345522087223366),(552,70124486763717618589302824),(553,119998505633616958197014537),(555,100065759912069),(556,136904835670056),(559,77078208510423841694433433),(562,66524614615081),(564,66525352763417),(565,311998672632262977016475885576),(566,31133566480215799031472148),(567,128108608659496),(568,999917328266616967),(569,128108474212392),(570,128108608430120),(571,1148538315932745878),(577,136901613223976),(580,1049465172316979241),(585,6789194543928124440613),(591,184667377609375761),(592,37480131907821365579317276),(593,136904768167976),(594,7858875991880922210345),(595,77380661366775036320866470),(596,103366375186484),(597,136904566841384),(598,4650170931352864449880342329170961495117602852),(599,69126772337535740596043698276997185561),(600,1697925785505751132),(603,84122438541352),(609,9298167940976609992911),(610,569519521387268814209994252329),(612,136902686965800),(621,193520556695625),(623,125908511531141),(624,31133566480225694636122132),(625,1121522213578809384),(626,846777893941313576),(628,75263491484806607451226164),(631,64987621946024667106132100),(634,136902688047144),(637,136902688038952),(638,69823399006939383589814312),(639,1144014920934932532),(640,7859213779448248041512),(641,828750302635139112),(656,15385543892920651128873),(662,83568588398613),(668,136904298659966),(680,940927525705320017646215143444),(682,217724778127377),(687,1697926885419704361),(691,34088551882790),(714,9445881510652964102334),(716,1783493629475127340),(773,4021840607618468773892),(783,3726481020060610756616),(800,69827377766485),(801,3800421132487614677033),(803,4612235513113841639501),(804,1711436585126076501),(824,170432825581606),(825,216055242866692),(826,218254266122244),(828,1153061709319733421),(829,222652312633348),(830,3407999),(832,1878069770264682516),(836,3547445),(838,26575626284),(839,8302034753246343700625),(840,968384433152589977),(843,3726625148993387438105),(844,13208332683068297371689),(845,3350799),(846,26105864236),(848,119696643221686665119080477),(849,120960709206212),(851,1585336894333083677),(854,3449113),(856,3514649),(857,3547417),(859,3514653),(860,3547421),(861,4575283464425022300206),(862,140204444549244),(863,3547423),(871,900786448679247892),(873,886396201694690895436865437737),(876,216195324652494865),(878,3547433),(880,14020966716627682312237),(881,217707194990636),(883,224854020571180),(884,1139528917520589001),(885,1031448024021803165),(886,1480737233094692327419541605974025),(887,3350833),(890,4686036011201268883526),(894,1927609366165757972),(896,127242136018327898786463769),(899,3547447),(900,222657145061452),(901,1148557008301310109),(906,3547457),(907,1842018978516606982),(910,3252549),(911,1148557009174143198),(914,85772108210197),(918,3800466178930859647044),(920,3514697),(924,217709342736460),(927,7231862353554427674757),(930,9664667689),(931,9298167939327208341660),(933,1878069770264944708),(934,66524010487833),(938,1076461478293684399),(942,463918595274367017),(946,100061262815257),(947,1531277205727518788),(949,991280),(954,1878056574514536489),(958,93089243672388033121927172),(960,15385071001765033975876),(961,14056905429558061867081),(962,3481957),(965,3383655),(967,38388006954235494054682697),(968,3481959),(969,126447528517671),(978,238710573137821704),(979,66526963753015),(982,1477231810236194886),(984,153941829034025),(988,69827377963116),(989,1950114167680049193),(990,136901546721376),(995,1148541615004664012),(997,828762946816958515),(1000,454892702778392617),(1001,8523849820),(1002,1139547610292166869),(1004,69825297047590),(1022,9408979025202096079020),(1026,122060220833990),(1027,9445872513899338244253),(1053,9445746396615687774361),(1059,3726481021160122458137),(1060,136901614051380),(1061,11474091009171993600017),(1063,31133566489232894025179177),(1065,139104865656919),(1066,1139536064412590180),(1073,17115798362060730315556576779221401625),(1089,8523849815),(1096,7221340040619258124874819477733385),(1114,572013784035156023),(1123,2621495),(1124,100616321048628),(1126,20804198438),(1128,29319919527911915526496276),(1130,227055661408311),(1132,1720444885033271351),(1134,14021056788617746849869),(1135,69824827285557),(1136,110511187443849),(1137,3416421),(1139,423386198426460168),(1141,959379983817744517),(1142,1387155418434150425),(1144,1148536116574019782),(1145,3383639),(1147,3383607),(1149,46732935602201),(1150,3416445),(1154,31133049971391630768676889),(1156,227057674731575),(1158,154487692648499),(1159,1153060609539670229),(1160,170428463505461),(1161,1261037035473543173),(1162,572025878461530160),(1163,3383679),(1165,139104932864213),(1169,1261054626854281224),(1170,117112082866309),(1172,3800421132487480287257),(1173,1148557009912430812),(1174,1612349146651205702),(1175,118210788794515),(1178,1153061706769506511),(1179,4095636601008770613294),(1182,572010485097603134),(1183,210562987049040),(1185,53332488675413),(1186,140204713124072),(1187,1139547610023682263),(1189,2941271),(1190,3800484176835083935785),(1191,15385039471619370197028),(1192,3416405),(1197,3514721),(1199,101167016550452),(1204,3579060203603099983897),(1209,1585320400853246025),(1211,2629943),(1213,279252317176627220),(1215,123709353992393),(1216,1860020734655873062),(1217,1842126184927272985),(1218,3320765255823988736044),(1220,968384434159108228),(1221,382836208453263385),(1222,4612231007312170688537),(1223,14765711573),(1224,38387195238940657974698025),(1225,9408979014756534509774),(1227,139102516822173),(1228,121510330744989),(1230,1044947826982305928),(1231,7933050320630641516710),(1232,3416373),(1233,30240126771225),(1234,140754198904856),(1241,117111747322013),(1242,100617327526020),(1243,34087612129297),(1244,140200551833772),(1246,3514709),(1247,1148557009912398008),(1249,991294),(1250,991287),(1251,8120680496),(1252,2924897),(1253,1013396238090027144),(1254,16644038743),(1255,8191322743814277611670),(1257,139103053660317),(1260,68725987008597),(1261,119861063336142),(1262,1126024165952250003),(1265,118207768879236),(1266,10478313637148706897932),(1267,100615582834820),(1268,53332153065545),(1269,4161200181),(1271,117112082907293),(1273,4612235508163019161636),(1274,4612235508163019046932),(1276,1017935026518900883),(1278,15385147562958699012137),(1279,34088551841830),(1280,423386197285609492),(1281,1396185707164614694),(1282,3375166),(1283,3691421734),(1284,1013428127752904905),(1285,69827377725502),(1286,1531274456545517588),(1288,279249567927812104),(1289,37480131907821365780660252),(1290,2621567),(1292,1013427026496037017),(1301,210564999995430),(1311,1491065),(1316,175930383720496),(1317,196266382622740),(1319,139100905914525),(1322,69825498636368),(1325,9408857406568660320428),(1326,3514711),(1329,563003286044205141),(1330,169328750534676),(1331,9445872513898264248477),(1332,436900847076171846),(1333,3579091739247999860806),(1335,1396185707164639270),(1340,3579091735399373381661),(1345,34088417640468),(1347,140204578291884),(1348,68727664902206),(1349,436900846740570182),(1350,1139537163924217958),(1351,136904768413849),(1359,136901614297140),(1360,193522570109020),(1363,210015244730455),(1364,563005484932898857),(1365,563000536660877337),(1367,1031444175731146949),(1368,15385147574503101579341),(1369,21476286526),(1371,240188175608655739887695306760),(1372,141304358969468),(1373,141303955308668),(1374,423386198627786759),(1375,1135023664531251253),(1377,3579082725450735714312),(1380,3210116313280386867225),(1384,1148557008301646014),(1385,360328107061878792),(1390,125908847075461),(1394,3579082725447514095624),(1397,4686017981958345646118),(1400,4685801787734345695257),(1401,3481897),(1403,1153061709319626942),(1404,15385575466496554344489),(1405,1387164214258737193),(1406,9335169523762027266236),(1410,93997782959210404992327709),(1411,2629913),(1412,170427993727014),(1413,950363987329343654),(1415,14295908445),(1416,139103053717710),(1417,1148541614467752086),(1419,170429872791590),(1421,21475172369),(1423,1013431426824708302),(1427,136904768167988),(1428,1878056573507805204),(1431,3984960646211776577556),(1433,14430150852),(1434,423386197285642265),(1436,10920801280799883444249),(1437,1022615853110874661486154408006),(1438,140754200338633),(1439,3854113441943198152676959230550089),(1441,1044962122512515238),(1443,117657945956485),(1447,1040455223410835663),(1451,968374535333134468),(1452,238710573406298120),(1455,136904567234744),(1460,38387490413869084560539692),(1461,828760199649271860),(1463,9445872500154502979729),(1470,1265570875697807428),(1472,905324690909896837),(1475,3579051190356531191833),(1476,9408852905718818726041),(1478,69827377963100),(1479,38387195256953955764576297),(1480,8302034749398522765457),(1481,544992186069606473),(1483,38387195184879868917915677),(1485,572025880273731646),(1486,1387168612170965012),(1489,117661166788679),(1495,1013428127752880263),(1497,8523825246),(1498,572004986129686536),(1500,1720444885033148487),(1503,9445881507353288368288),(1505,1612349146651205670),(1507,140202699579596),(1510,117659959222405),(1511,9664077865),(1514,828762948696850495),(1517,13208332683068834390054),(1518,1585320400316342301),(1519,208915733127260),(1527,1130533264211607716),(1528,140754199715892),(1529,4464517432690229067817),(1530,1720444885033214014),(1532,1148555906038071348),(1533,66524010659860),(1535,14020484831466144440357),(1536,9408668240540568223894),(1537,1040505),(1539,140754199961753),(1540,9445881522747390509238),(1543,222657480679500),(1544,557140121105158536195325821085),(1545,12544240881519320178708),(1546,20804198453),(1547,20805238837),(1548,1787975784867209222),(1549,824242854582960260),(1550,13208364209364797939719),(1556,123709353918621),(1558,1720444882952609847),(1559,3800484172986658922521),(1562,572025878663061559),(1565,123709488275613),(1566,1878047778421514260),(1569,1824004580007124998),(1574,153937332346899),(1575,1585335794821480533),(1576,9298280535365206507721),(1577,30239120105480),(1579,1585336894333083733),(1580,193520556793941),(1585,3394583749619435642900),(1586,13208332683067693391913),(1587,68726725001271),(1588,21475287088),(1590,1148557009912176828),(1595,15385147558008279416877),(1596,62871559003799854209179781),(1597,1531345375045763092),(1598,153934379556871),(1599,153936527171609),(1601,1585335794821406800),(1602,208915598639163),(1603,118209782145156),(1604,9298203974172413665476),(1605,3320778767723590647824),(1607,4575283472122610548780),(1608,14906410395327604817961),(1609,21475229743),(1610,1769943792292634630),(1611,1612464595372122159),(1612,1040453574143418569),(1614,25390246441303524251942918),(1617,1153061707776221399),(1618,13909417045359224873001),(1619,1878069770868924493),(1621,1787969185918369801),(1624,544994935452770340),(1625,841829755485587614731245502468),(1626,13209454080476299665487),(1627,66522131365896),(1628,8120377352),(1630,4612122919274463797284),(1631,1585335794821341257),(1632,1396172513025105961),(1635,4575283473772683313201),(1639,14094897809208564785231),(1641,8120377364),(1642,2621499),(1644,9445881522747927675086),(1645,4021840617514677665836),(1648,1013427027972497541),(1650,222105241526313),(1652,69827176415294),(1654,563003283896459293),(1655,968389382095954055),(1656,3547198),(1658,14295793811),(1659,176473294143496),(1661,108207052178234428346875942),(1662,1026937827123331204),(1665,1788082989398564889),(1666,2941239),(1667,563017030140674077),(1668,1824027674583752780),(1669,8302034749398522790045),(1671,1585335794821480477),(1674,981902929958609095),(1676,15101288661),(1678,118211795820677),(1679,15237582618668124790857),(1680,1040453574143320214),(1681,8560257638483815964807),(1687,463904850171002921),(1691,62871780468309880617443461),(1693,66526963794000),(1695,13134644785966536564809),(1699,13208868674098198011987),(1700,1612345298024800335),(1702,1040449725516685447),(1703,968375087236694163),(1704,140202431144134),(1705,881501563282706316697627066372),(1708,68727597662291),(1709,1031445275377049733),(1713,123709890928846),(1714,1153061709319749852),(1715,4021840609816753848364),(1717,21475876919),(1718,3088511),(1719,139104932864184),(1720,140204444491960),(1722,77077802650515278864507046),(1728,999917328870596761),(1730,828750302635237509),(1733,53332488675410),(1737,995348850271772754),(1739,101165808427143),(1741,193520556761168),(1745,69827176439900),(1749,4058747620860099223622),(1750,905309847033135249),(1751,14942425702990713929806),(1752,77380661294714143680905388),(1753,84628128169806164329570329),(1755,6957178486075989373994572802785353),(1759,1603340847884836900),(1761,68725987041367),(1762,572025880273862718),(1764,3800484194429417627686),(1766,169328482099220),(1767,572025877857493021),(1768,8523409190181364228249),(1770,153935184896025),(1772,120960574890117),(1773,1585335794821365789),(1775,1477255999223545924),(1778,1387155418031472669),(1780,1585320401457242185),(1783,37783396438944344615534668),(1786,12987768889119206875161),(1788,118211594543254),(1789,1010267283535762680291636420684),(1793,14295908557),(1795,1148544913002610895),(1796,1148536116775346326),(1797,450613),(1798,175926021529617),(1803,140204444549345),(1804,122060220809351),(1805,130307430326444),(1806,122060220833927),(1811,1153045214429700177),(1812,153936527040529),(1814,1950128461331185702),(1815,314473646016437487651898409001),(1816,139102651064477),(1819,9445872500153832145056),(1823,125908847075529),(1824,14765695123),(1826,13134969046239419998249),(1827,138554371571901),(1828,16979533911),(1829,77076954059761539832275101),(1830,968375087236645017),(1832,1040449724912705683),(1833,4685968444013859700798),(1836,2621631),(1837,193520556802135),(1839,1144030862041358423),(1841,855785096552194183),(1842,140204713124024),(1850,1121522214787014809),(1852,1837521980522930254),(1854,30829748465705265861550086),(1860,153937332576281),(1865,8120623157),(1869,1878069770600489028),(1872,123709689569481),(1876,1139532205316579349),(1886,3800466176181677662233),(1887,1564793),(1891,139103322169557),(1895,125908511531209),(1899,122060220588179),(1903,14093884498193632993367),(1904,940872212478506147679471779884),(1905,1585320401322975249),(1913,1139547610023387289),(1915,1153045214430617760),(1917,237503035449436),(1919,9445881507354093740192),(1920,8301940153461960220805),(1921,13134545706772720951337),(1926,188022327394323),(1934,1540287703248683081),(1942,109957673000977),(1951,123709689569425),(1952,193520556818509),(1956,126452360929359),(1961,21762140573662811898560516),(1967,11363649242107862130708),(1973,999917329071923353),(1979,9408965508355497320620),(1984,11437445230550093045801),(1985,1396172513494884393),(1998,124826276812127629019258942),(1999,38388006922700398239588400),(2000,31131795439656287464644612),(2011,1387164214124494889),(2012,1531339877957410836),(2015,1540300898059345990),(2016,4612231009514147192905),(2018,14093884496543895789647),(2020,15385039467770274029593),(2022,13134536697925339521029),(2029,208915598770235),(2034,222109872152620),(2041,12545173132139743846429),(2047,110629920931005530200457254),(2051,14647975824962713960452),(2052,1711436586065633325),(2055,103374078441400680801665031),(2061,222109469458473),(2062,1387164214124421140),(2066,66526158168089),(2081,1387137825308483604),(2085,8120541225),(2092,7261375016049396473581712483434500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7c5e180371259 0x196c3cb85f50b4e 0x864176869d0cb2 0x2be66a876b1386) (w 0x1c2067c5a70cb9 0x2714432805b0562 0x1acc744880a81df 0x3bc0bac5e70f82)) (q (w 0x7ee0c881dc81df 0x3ee20bbc66102ed 0x12e4504847d03a2 0x221a0fec9930422) (w 0x359c09840ef81de 0x3bc0be421194ca 0x87619e873e81df 0x65a077c0ef110d))) (q (q (w 0x1acc6cd8e5b075a 0x256c3da88f30f82 0xa0a0cbc5e10f7e 0x26e415081490352) (w 0x78e12e825b03c6 0x3bc14ec8bd10ca 0x23742688dee8593 0x123469d850d07aa)) (q (w 0x23f44a888a105bf 0x177c3df895b0f6e 0xb264e288b30592 0x16c0bb81e3007d) (w 0x3ddc3aa827c807f 0x9740c1836b041e 0xfe077803e80b7 0x271443282c11015)))) (q (q (q (w 0x5fc02d417781de 0x3dc12d8ed7001a 0x22f42128825147e 0x3bc01f817709e6) (w 0x55c090403f8592 0xc01f889480b7 0x12441fa403f910e 0xa7c11381dc81df)) (q (w 0xac427e845082ef 0x14bc1c481b101e6 0x14fa14fc80b08de 0x271c64782370926) (w 0xc943b384db12e6 0x7d443b88ab071e 0xa9c13184b705da 0x254407982b11a9e))) (q (q (w 0x1efc4ad87b711c6 0x6c414f880b0bce 0x7d651f88a1007e 0xe8c4dc899f14b5) (w 0x11bc5a182250a5e 0x40940fa42258362 0x3a4c43241f582fa 0x3cc15889ce84c7)) (q (w 0x40940d884f31016 0x22540fa8263007e 0x26741d341f58006 0x11d40418d510112) (w 0xfc0fa817506ce 0x98e14e81f582fa 0x217c42c8fc110c1 0x4ae12e812a853b))))) (q (q (q (q (w 0x15341e28e47041d 0x14bc23781810a96 0x184411a812b053a 0x60c2128824853b) (w 0xa8400689b91016 0x6c46a780f70307 0xa74432825d04b6 0x98e13181f5007e)) (q (w 0x3dc150807d0019 0x97412d81b11a9e 0xfc131847510ca 0x1f60be89c503ea) (w 0xfc03e83c71179 0x3dc095818280fb 0x97412d81b11a9e 0x1f401f81f510ca))) (q (q (w 0x221c0018895138a 0x270c178901a80fb 0x31644b984db0e12 0x179c3df895b10ee) (w 0x60e03e88a10257 0x3cc03e8dad0e89 0x1b8c346846483eb 0x14b44768d032086)) (q (w 0x3fcc41281f51016 0x1edc359868912a2 0x1f443285e50f82 0x28444a88a10306) (w 0x28410288bc8143 0x1e4c58440a19142 0x1f42f187c10e0e 0x3fc63d40a18142)))) (q (q (q (w 0x1c2c6b28d471712 0x2b442d3823307d6 0x13cc330871f1326 0xaa411881be81ff) (w 0x1fd2023c0470cba 0x38346088315011e 0x209417689b902ae 0x176421482c3008e)) (q (w 0x360407988bd0ba2 0x13cc43280ff1712 0x1b3a023c78b1982 0x14b440588bd03fa) (w 0x8442d6855a811f 0xb9466d85c91f42 0x841e48bfb092e 0x410c0478aab0262))) (q (q (w 0x23f44a887c10d12 0x17943da878b0f6e 0x2544023852d1016 0x1edc3da87150e0e) (w 0x28403e85e50f82 0x11e00188951166 0x18d2047cc190ef9 0xefc4128a4f13a6)) (q (w 0x132c1d381b514f2 0x22403d841511c2 0x39441ee8d2108ee 0x4ac079860506ce) (w 0x22f4450804700fa 0x1f0417b81c480f7 0x1ec044c8650bc6 0x228203dc17500fa)))))) (q (q (q (q (q (w 0x209203dc07b040a 0xc841d380930586 0x93445e8dd101e6 0x1f41e3808909e6) (w 0x182a044c04700f6 0x9d461e839d02d6 0x1edc09890430042 0x14b440587c10d12)) (q (w 0xf1c45e80890bce 0x5f4023807d00f6 0x2d417680ce8043 0x179c3e08707051e) (w 0x396410040478336 0x84432826101e6 0x1ee2f287c10e2a 0x1f0435981171141))) (q (q (w 0x2262f287bf12b6 0x3ddc0f982310551 0x167410940a19372 0x2c205ac269030a) (w 0x2f1c62788bd04da 0x872067c8a10996 0x284643818900ee 0x8fc05a86e3058a)) (q (w 0x2c43b582370472 0x202c0c6825d1a06 0x181403e88a10896 0x63404480cf0042) (w 0x256c450844b1016 0x1f0438a86b30f7e 0x1de03e80210bca 0x22645082df1179)))) (q (q (q (w 0x22403b872519a5 0x23f44ad807b1016 0x17943db87bf12a2 0x33c203bc8651166) (w 0x179c10087c105da 0x97c405826101e6 0x112c010886500ee 0x1de4e2807d1142)) (q (w 0x1dac11b8f01179d 0x21dc2388ed7001a 0xb0440584f308d2 0x1ec392810880f7) (w 0x202c2f287c10d66 0x8403b807d0582 0x19d2010c17d147e 0x32fc1e5407780a6))) (q (q (w 0x86010888680f7 0x359a03ec0f30165 0xfe403a4089876a 0x3a6c642808880eb) (w 0x22647e848d0c92 0x32e2050cc430211 0x32d203bc68d00ee 0x2c64c28d6701ca)) (q (w 0x23f4058839b01dd 0x14cc3da878b0f6e 0x70c178844b031a 0xbec2f387bf12b6) (w 0x244c06380768163 0x1f0435980b119a6 0x1ea03bd04b0bce 0xbc41e540b18472))))) (q (q (q (q (w 0x2d60b584ac8167 0x31a466a904b0161 0x18ac01e81e68163 0x27c40240cf931e) (w 0x432072c6e9178e 0x18437640ef86fa 0x34039839081ff 0x33d44cc80431312)) (q (w 0xcd42118d1d0882 0x3dac4054043874e 0x17208bc02100e7 0x45c51f405d8562) (w 0x8475f805c822f 0x321a02eca3f1016 0xb2c23188ab1ab6 0xecc3d683b7069a))) (q (q (w 0x144469d84670942 0x256c39884230862 0x68a095c5e70f7e 0x32543d186cb0b62) (w 0xc7c1c180551956 0x85c66980c70d46 0x18e426d812b01de 0x1e2c3e086b30042)) (q (w 0x1efc4ad87310f6a 0x12fc142874d0bce 0x22cc43b874d104a 0x28fc010861103c6) (w 0x794057405580ba 0x23f43e086890e2a 0x179c3da878b0f6e 0x96c4af8db080bb)))) (q (q (q (w 0x22cc45e805d04ba 0xa142ee80550cda 0x2c3c2864055947e 0x8421180550996) (w 0x22842f387bf12b6 0x19b4651804280ab 0x154072809b0bba 0x305443440438042)) (q (w 0x17665f80b280ab 0x256c68784950961 0x17d41de409b8f7e 0x219448882ed0cba) (w 0x8440283eb0846 0x20141f5871f00aa 0x1edc38380730042 0x72401085e70f82))) (q (q (w 0x82a02ac0210846 0x1ce643825d04b6 0x2c4c02a80af947e 0x209202ac0210086) (w 0x38a46ea87f51722 0x179c3e086b310ee 0x72440283e300aa 0x15602180210846)) (q (w 0x2ba059c9c510b1 0x840218b1300aa 0x84055804280ab 0x2c44221404380aa) (w 0x26d202ac4231c0e 0x321c23182a906e2 0x10c2118ebf0362 0x57470d40af8042))))))) (q (q (q (q (q (q (w 0x11ec053813f15fa 0x3a41d384130fea 0xc7c1a08029004a 0x2c4441280070d46) (w 0x37540578605044a 0x17744508877117a 0x1acc0218c990846 0x179c3df87310f82)) (q (w 0x1e0108a3f022e 0x86466a81e500f5 0x326443b831d062e 0x1f0434487150086) (w 0x1efc4ad87b711fa 0x1ee45080210bce 0x43411b804d03b9 0x1f0435987150636))) (q (q (w 0xa64643817b0bce 0x38c23182ed1372 0x1ec00385b306da 0x10c0d88423022e) (w 0x110a003ca3f0042 0x1c5a780211ac6 0x1e01084230086 0x9aa03dc09b1031)) (q (w 0x28fc0d8825b00e6 0x3452003c043000e 0x1d1a021c12d1366 0x336c7ed407393f2) (w 0x3fc65c40a783d2 0x23f466981e5018e 0x1edc10c87150d12 0x178c3b589c30f82)))) (q (q (q (w 0x21dc1ff880a815f 0x1c0108f6b0bce 0x47a074ca3f01c7 0x108c072845b0086) (w 0x3a40108a3f1ed6 0xc5c11c805c81df 0x256c43b831d03ca 0x1efc38a868911fa)) (q (w 0x1c2f387c10f6e 0x2634412405d81de 0x17422d80431016 0x28fc0108f6b0846) (w 0x270a02ec8a101de 0x3dac400887500ee 0x31c359900680ef 0x1f0411f868d01ae))) (q (q (w 0x179c3b589c319a6 0x3fe04d87f881df 0x1c43280471165 0x22f2023c8bd0c0a) (w 0x38c023802100aa 0x116c04f88bc808f 0x11e0108423008e 0x1fac4f783f71a6d)) (q (w 0x205c076800d0702 0x38641a6831f1dc6 0x2ccc587809b08ba 0x1cc421187ff100a) (w 0x256c05887bf12b6 0x179c3e087bf0e2a 0x15600380470042 0x2cc02a8469000d))))) (q (q (q (q (w 0x6ec298807280ab 0x262476780430886 0x108c64c8d1d08b6 0x335426d8bf280e7) (w 0x32fc3e087150386 0x27e2f287bf12b6 0x1da058c047000e 0x112c7b5880104be)) (q (w 0x1540588021000e 0x84023861100e6 0x3a2003c8a100ba 0x1e01080070156) (w 0x84023c4231c05 0x1c27c84f7074e 0x15634e81bc800f 0x1762f38d6d117d))) (q (q (w 0xbcc73c4073800e 0xff41c6407789b2 0x94c54140b1899e 0x1ab44ad8df48167) (w 0x17ba071c7110e26 0x123445d8abb0566 0x3a6142812910ca 0x23ec40582bd1cc9)) (q (w 0x4ae09488be822f 0x3a443288bb022e 0xfe42d48e5281d3 0x333c65a411789b2) (w 0x4b63bb87950fc6 0x1cac3c68785039d 0xc941388c3d0dee 0x263c07488868263)))) (q (q (q (w 0x168417140e988fa 0x54432f8bc705aa 0x4fe002892b0482 0x221a0a8c47d131d) (w 0x5d60a8815d891a 0x22f20bdc4470bd9 0x3c0a074c0e902ea 0x221a0bec16b1496)) (q (w 0xb840c54183931e 0x197c4038bc68313 0x39320d1c6050482 0x1445941b5856a) (w 0x22aa0dec8bb0377 0x11f40c141bf9e06 0x22ac1f088648393 0x24ac0d18c070b1e))) (q (q (w 0x11f445f880b1576 0x39e20e7c8bd01b6 0x1e2c4ad82f3070e 0x1e243bf87870e2a) (w 0xaea0f1c4331e06 0x39d40da887702aa 0x2da411f831483cf 0x1f8c03b8c2d0c8a)) (q (w 0x29bc47b87070e1a 0x79c432819b05f2 0x73c40581e31156 0x36c219848b08fe) (w 0xc0a03bc48f104a 0x39d4079845f0bb2 0x22ac0b58b2e839f 0x22fc49581a30b1e)))))) (q (q (q (q (q (w 0x4a403b847d117a 0x3a40e4848f104a 0x1de0de88bb02ea 0xcda074cec71141) (w 0xcc408a41758996 0x2ec279851f126a 0x198c77f41158cc6 0x6f603b88a08347)) (q (w 0x2ce4371819d011d 0x5a44d08af311da 0x127c35586af02ca 0x88c43b821504ce) (w 0x3443fa8bcf06ea 0x187c455408f8cca 0x14b4405805f011e 0x19940688bcf0fea))) (q (q (w 0x38dc0c48bee811f 0x24c2cd88070776 0x44c75083a70782 0x35bc04781571076) (w 0x202a049c665128e 0x62615981138eca 0x6f46b78093057a 0x724002847d1166)) (q (w 0x1400580f48127 0x21dc34787f48017 0x14b440584e1039a 0x202a07ac16b1166) (w 0x33da064c4cb0192 0x73643b8a1500ca 0x268447e833d0aa1 0x3b5c238870f001a)))) (q (q (q (w 0x2d7c5e7814b063a 0x36c0e6868f0b02 0x22aa064c0c91016 0x202c06d817501ea) (w 0x452064c0050192 0x45645f80f5800a 0x24c45e847d0192 0x38ba064c1bd0392)) (q (w 0x5d6432825105ee 0x1f5c4c28b8f014d 0xc1c0e284eb047e 0x21940ba82f71f3e) (w 0x121400288b30bee 0x29e0ab81b5092e 0x55c05381a3117d 0x22f40e4847d0192))) (q (q (w 0x6b2053c1bd0126 0x1c3c48b89a1173a 0xa4c50a80b30e1a 0x22cc059c52d05fe) (w 0x482064c115000a 0x103c0b041158106 0x3240ab82bd022a 0x22f424b81bd014e)) (q (w 0x24e23e81c90126 0x17247d08b690ab5 0x26843c58de511da 0x5940b486ab0d52) (w 0x29e0328b59021e 0x1e1468185991b7d 0x25ec37b86ab047e 0x22ac0b5901d1652))))) (q (q (q (q (w 0xbfc053887706ea 0x202c41284870932 0x22fc0e880051166 0x228423e88bd027e) (w 0x94409840a78202 0x22ac43b84870932 0x744459882510ca 0xc14159844708b2)) (q (w 0x228400288bd1ade 0x2cc41540a7814e 0x29c24d84971046 0x11f40c188a101ea) (w 0x29e049800500ee 0x3bcc4128b9710c9 0x32608088bc8167 0x1445988a10166))) (q (q (w 0x3bcc185886a8167 0x20ac45c849b117a 0x228407a80050166 0x35bc06440b388fa) (w 0x60c45080b3057a 0x1dc23e8093014e 0x57445e40779176 0xfe449f8fc48127)) (q (w 0x13b427880d8814f 0x32603c89e28167 0x1ddc28681990a25 0x1ac435988fd0e26) (w 0x28347af40d98d56 0x416207ac9a112a2 0x3c0c2958b690036 0x10640998b108203)))) (q (q (q (w 0x282c3e58de48263 0x4ce5ef87d70d12 0x49c09281230201 0x36fc09c813d03fe) (w 0xcac3c587850d6e 0x5f437886f70df2 0x4060b580e104ea 0x67c63b838f0111)) (q (w 0xbdc18b85670e1e 0x66c503408984a2 0xfe458380b0824b 0x44a058c8d1021e) (w 0xbd44554113850a 0x44c43282b302f6 0xb4a089c65f110e 0x49e44380db00ca))) (q (q (w 0x263a09cc4470bd5 0x108c098413d9d52 0x197c09c81130c0a 0x2192089c12b1176) (w 0x41c15981319c16 0x115c5438f76827f 0x1fd4054824b0492 0x130c1f683eb1c52)) (q (w 0xa45e388f11bf2 0x380c67e89db004a 0x108c06c8445131e 0x44c45e813f157e) (w 0x4ac0dc850500ee 0x9640588bb000a 0x3ea014c65f01f1 0x22fc21180650162)))))))) (q (q (q (q (q (q (q (w 0x6e401440a9827a 0x49c00280a90053 0x221c09e87a48153 0x2a4455816b0d2e) (w 0x36408640a980ca 0x202c05488bd00ca 0x21dc45d8077004a 0x221c0c48d6e804b)) (q (w 0x9445d80e91142 0x22f43e988be8153 0x111c22b843e8163 0x35c45898e170566) (w 0x22ec03b80b11142 0x221a07cc0a9004a 0x22f403b880b1556 0x2ca054c0f90152))) (q (q (w 0x2c2059c4f1163e 0x49c012807701d2 0x21dc40580770152 0x9601288a08163) (w 0x7b42f783d30295 0x9400284f30cc6 0x9645d80a90162 0x832054c12b1141)) (q (w 0x4c421180f31c12 0x1404488b28163 0x6635c80188113 0x3e643280f30239) (w 0x2c445e88870112 0xaf4732840f096e 0x22ec03b80a91142 0x75c07c4089804a)))) (q (q (q (w 0x22f420784b7117e 0x2246b882bd1ade 0x9445d82bd00ee 0x340788df88113) (w 0xbe40e28efa8163 0x20945b787f481f3 0x246c4438b971c1a 0x23dc38682f90cca)) (q (w 0x14459819b1406 0x3e445e40fb84a2 0x22fc044807701f6 0x1f4c45e40f99176) (w 0x2a407c88651de6 0x22ec0128077117e 0x3ee09288b281f3 0x140e78489151d))) (q (q (w 0x219400280fa8227 0x22ec01280f90226 0x1a0433e40258112 0x3e627d81308113) (w 0x22f207dc8bb004a 0x22645083750112 0x40441284b9011d 0x2ac44380051166)) (q (w 0x22f42fb89f4811f 0x224455816b011e 0x228405588870a5a 0x22ec01280fb00ee) (w 0x22ba044c8bf0256 0x1443488b7185e 0x197c7678abe811f 0xc3c1c54101967a))))) (q (q (q (q (w 0x219445584211552 0x14211808f1166 0x52c7328abf1cca 0x6c06e408f8202) (w 0x1adc2e289e5012e 0x34c37e817d13ea 0x27f43878b1b02d6 0x20940218e4a8037)) (q (w 0xc5c34e86930036 0x22ac55489fd0e1e 0x1407288bd1166 0x2bdc14c84608037) (w 0x32ca021c36109f2 0x14c4de850b1a92 0xfc437c876f0f1a 0x14b413a80f50f4a))) (q (q (w 0x22ac443852b02d6 0x10c66c84cb1166 0x6c002865f1cca 0x6c55f8101011e) (w 0x228200dc101011e 0x2282021c01b06ee 0x202c00d80430786 0x9403b80fb0112)) (q (w 0xaf427a401b9176 0x22cc09288648087 0x6c02180051cea 0x2092029c8bb004a) (w 0x3bcc0ab88bd0266 0x219407982b51c9a 0x22840558887171e 0x6ec45f88ab0252)))) (q (q (q (w 0x22ec012801b0086 0x221a044c05300ee 0x14ac0728afb017e 0x17ec369408f84a2) (w 0x27f44f985930f1a 0x9441f0808f117a 0x1c2047c04302d6 0x22ac0478865056a)) (q (w 0x6c02980890376 0x6e45d8077004a 0x33f44ed84571c11 0x9600281b90846) (w 0x27a41cf83851401 0x24346ea4053957a 0x239a038c4d7108e 0x1de032835309aa))) (q (q (w 0x31fc569850701b1 0x3274781408980ca 0x1ddc3c4835b1e82 0x36c0b583a90ebe) (w 0x3414660408f818e 0xbe44f540bf8da6 0x125407e8a6a81b3 0x39607584b681bb)) (q (w 0x244f3810b00d5 0x266148157074a 0x1445989291015 0x209400d88bb112a) (w 0x206426b8b3480d7 0x6c44a806b1002 0x1ac603813080d7 0x228445d80a90cbe)))))) (q (q (q (q (q (w 0x2a600d889480d7 0x22f45d184d701b9 0x1400d80a91166 0x2284412806b1176) (w 0x22fc06c886480d7 0x37622c86bc81b3 0x1e54177823f0da5 0x22ac3dd894d0fa2)) (q (w 0x9444598ab9167a 0x219445d80dd000a 0x22aa06cc06b01b2 0x13ec55c8b3d00e2) (w 0x2692038c8bb0256 0x22ec09580711572 0x2a403580d9050a 0x36609788be80e3))) (q (q (w 0x202a06ec9a310c9 0x37445d84590946 0xbbc55480be81d7 0xba205fc19b0ace) (w 0x94405f88ab005a 0x3ac45988651016 0x1844035801b01ba 0x22ec0028071092a)) (q (w 0x4426983b0817f 0x376c4f280a303f2 0x1adc18e810f0a1a 0x1bf438786ab0ede) (w 0x12541bc80d30122 0xebc2e280968023 0x1d046a484030c8e 0x2c6c26b869d0a1e)))) (q (q (q (w 0x1c3c3b7878d062e 0x13ec0b58aa913fa 0x202c73a88ab0a56 0x22ec00280111166) (w 0x1254054806b06f2 0x228441280bf00e2 0x1449488b28023 0x6c44a88771176)) (q (w 0x56c03f812080d7 0x22f4779813080e3 0x220c3de407f9176 0x25e15a80918a0a) (w 0x202c03f8e0b10ca 0x22ec00d806b112a 0x6c1e6406b8022 0x22fa03fc0111176))) (q (q (w 0x3e403540a386c6 0x52c2f840a99176 0xe2a034c58100d2 0x10bc2c98f810f2a) (w 0x22ac0cd83e1160a 0x1403488b310ca 0x1fc03580111176 0x32c45540698152)) (q (w 0x2e5c405846d117e 0x2194443898b01c2 0x141400280691166 0x2a400888bb00d6) (w 0x2fe44188be80d3 0x1a34082871d002d 0x14ec2c88379062e 0x1e14358870f02de))))) (q (q (q (q (w 0x5f437b86f91342 0x22ac295816b203a 0x34c05f8663167a 0x22cc21880971016) (w 0xcb44554017800a 0x3840518663167a 0x22cc44a8017110e 0x1ac03f80a900d2)) (q (w 0x4445d80050036 0x376421b4011904a 0x110c6ec81d4802f 0x17f43f08aa680d3) (w 0x2a2c22a8a1314ba 0x8ac09a84d514d2 0x10ea035c87713d2 0xe8470d81a91616))) (q (q (w 0x19e40bd8a670366 0x2aec30282411256 0x13ec159806b117e 0x22f425f8e0b10ca) (w 0x13ec5d1822b110e 0x382c43280051166 0x6c44a88a10022 0x23c500406b9176)) (q (w 0x135443b80171156 0x12fc00288b300ee 0x1de1158887117a 0x12fc03b8abb121d) (w 0x441158887117a 0x228400d88bb112a 0x11452a406b80d6 0x12dc27a812102aa)))) (q (q (q (w 0xb40df4077857a 0x264448488770efe 0x2b74244407f89aa 0x14547806903aa) (w 0x23c03f8864811f 0x112455d831f00ee 0x202c1808997121e 0x22f444384bf00d6)) (q (w 0x4400288b31142 0x6c45d88950456 0x22ec48d88bc80d7 0x2254115888700d6) (w 0x135c44a406b8036 0x124402940778036 0x21dc0db807703a6 0x14459806b1746))) (q (q (w 0x228400d88951176 0x239a029c8bb01f2 0x2e8c43b80650112 0x22ec00288b300d6) (w 0x314203fc01b112a 0x2263088017097a 0x1e340c98387073d 0x124429086ab0ede)) (q (w 0x224455816b197a 0x228403f807703b2 0x22ec00280531166 0x110a029c06b0022) (w 0x2a2a03bc47d011e 0x12dc0ea808b008a 0x219423e8e410886 0x1ac26b8e0b03a6))))))) (q (q (q (q (q (q (w 0x22cc5d180111016 0x228444a88bb000a 0x74a022c01b00a6 0x49443284d700ee) (w 0x144598ba3008a 0x6c450806b112a 0x11602988bb1016 0x48415a8cc110c9)) (q (w 0x2c6c3fa808102aa 0x10c290870f0dfe 0x202c022802d1156 0x22ec00280531166) (w 0x2862021c06b0022 0x81c0c54045857a 0x2abc77b85e90a96 0x110c2ea828b15ba))) (q (q (w 0x18423540538966 0x8c09c87f51156 0x12cc46f88bf0cc6 0x202c43b80051166) (w 0xacc0484045808a 0x6c44a804510ca 0x1ac45d80110086 0x2b4c71388e6808b)) (q (w 0x19405f84b30cc6 0x219442788aa80c3 0x28640a382b500a6 0x18440581571852) (w 0x18445d18877008a 0x4402184b300d6 0x225445d80051166 0x237c45f40458036)))) (q (q (q (w 0x116427d8e1710ca 0x220c02588be80a7 0x1a460b40618206 0x2be437f80611016) (w 0x11402980171156 0x6c02184b3112a 0x5e03580111176 0x221c20b80931b15)) (q (w 0x1844450801b112a 0x252021c01700d6 0x5640118f3f177e 0x1ac00d83468047) (w 0x3f242578c12808b 0x5ec455852b064a 0x21dc56488650566 0x36c00288b31746))) (q (q (w 0x6c44a8017110e 0x22ec02288bf0cc6 0x2cf401740538086 0x22fc331810300a6) (w 0xbe02188bb008a 0x22ac59e890510ed 0x22fc331802f065a 0x221c02180db008a)) (q (w 0x22ec00288b3002e 0x2192017c01b112a 0x541f788ab09c6 0x14e40580051166) (w 0xaf4029811510ed 0x5445540539016 0x22fc04e84ab10ee 0x55c00288b300a6))))) (q (q (q (q (w 0x94432140159016 0x27443b8c0710ca 0x5402288bf0cc6 0x221c017880b02ae) (w 0x5c02188b3112a 0x22ec002801b0022 0x133426981948023 0x5e6018010802b)) (q (w 0x22da00dc0730021 0xcbc44a402f951a 0x4459d8b928087 0xdc2ad404586a6) (w 0x6a415040378ab2 0x1863a6801080a7 0x225472480af1179 0x1acc63f80110036))) (q (q (w 0x202c00885e30f82 0x2174003886a8037 0x2314003889880d3 0x223c00388a680d7) (w 0x1de65586a080e7 0x1a9c6848de90e11 0x2ebc006407f97ba 0xccc2278dfa8113)) (q (w 0x1edc47e80031ace 0x1cc43da878b11e6 0xd4c00885e50f7e 0x2232045c6e70e42) (w 0x23e44d882b1c62 0xbc4548ecf1109 0x1c45f409190ea 0x5c04ec895012f)))) (q (q (q (w 0x2ac44340a38022 0x26445e40a990ee 0x23a04cc0110146 0xf7c6b58dcd01b6) (w 0x178c3e086890e2a 0x23e00880070896 0x249467783010019 0x3a2444640af8846)) (q (w 0x1a4030882b015e 0x1c047801710fa 0x1f04359801b0896 0x42030c0110bc6) (w 0x841f3408f84f2 0x440308017011e 0x23e239814280c3 0x18400b819700d5))) (q (q (w 0x3d4a035c0110132 0x22bc01886750aaa 0x4c02680c7011e 0x1ac452810d0212) (w 0x2314010801b10f6 0x1e2c3e086b30e2a 0x18400b85e30f6a 0x22ba009c0110132)) (q (w 0x12cc71f84491c8a 0x4c03588a5023e 0x842f187b711c6 0x18443d8017118a) (w 0x4e008801b0132 0x6e437800710f9 0x18641580071039 0x1442035c0211119)))))) (q (q (q (q (q (w 0x13a047c4d3026e 0x1acc38a8cd503ca 0x1edc47e87c10d12 0x31c06b80110bc6) (w 0x178c3e086b30212 0x42009c0130022 0x2d2009c01301de 0x1b740b389fd076e)) (q (w 0x23f447187c10d12 0x178c3da88f30f6e 0x4c405404f8022 0x9bc25b84928027) (w 0x1a24150824f04ca 0x270c3e0823705da 0xac40d885e10ed6 0x382c008801310ca))) (q (q (w 0x2be08d80128133 0x2ba05ac0991165 0x2be009812101ca 0x58c5ff8ddf03b9) (w 0x172c78e40bf84de 0xac43b58237017e 0x4c5ed819110ca 0x1edc47e87c10d12)) (q (w 0x1cc43da878b11e6 0x441a985e10f7e 0x79424e808a817f 0x86c66a82191ab2) (w 0x1a2438a876b062e 0x17843db88fd0f82 0x16c4226408b8022 0x69c008821b09ce)))) (q (q (q (w 0x79410b801d0f42 0x1a2438a8353017e 0x23f43da878b0f82 0x21dc00885e10f6e) (w 0x69a00ece0b016a 0x442f287b509ae 0xbb41bf8044817f 0x1c5405f88a1062e)) (q (w 0x21ec2f287c10f6a 0x26400e802f118a 0x5b200ec011003e 0xbe00983f508fa) (w 0x134c28883fb00a9 0xc5c0f28219005e 0x1c5434488fd12b6 0x1dac3e087b70f7e))) (q (q (w 0x4404185e31b86 0x35d2017c0130562 0x15740c884a70a32 0x169c3d485b106b2) (w 0x90c29580370dce 0x1fd445588bf19aa 0xbb410c87150f16 0x270c3b587c10f6a)) (q (w 0x2bc0168e0b0bc2 0x22841588071016a 0x4c4008801d005e 0xcbc008401d8026) (w 0x7c00e88bc805f 0x220c008809d0022 0x397a00ec895005e 0x4404c801d007e))))) (q (q (q (q (w 0xbe1158886803b 0x22540088c030039 0x5e00b8011012e 0x30c15181a90621) (w 0x76132842b1a9e 0x954194900f01cd 0x3edc3ba82750b96 0x1edc009810302d6)) (q (w 0x23cc3e086890dba 0x4400b85e10f6a 0x21f401688b0806f 0xcec20388ea807f) (w 0x116040811913ce 0x156008832f0145 0x1fca004c4b30011 0x4c1bc802d009e))) (q (q (w 0x1f0438a8b1b0006 0x4400b80a30bc2 0x1c415787ec80e3 0x1c5458d87bf12b6) (w 0x178445080550f82 0x1c600880170146 0x4c041c02d10ed 0x256c3e08715055e)) (q (w 0x178445080550f7e 0x25e00880170146 0x5c027804510e5 0x4405180030262) (w 0x25c157801302aa 0x1efc4ad87c10e2a 0x28c2f088a100aa 0x1160388011002e)))) (q (q (q (w 0x256c01682af1031 0x1143e087150f7e 0x178400988a100aa 0x1c600880170146) (w 0xc00b8037009d 0x208201bc0110146 0x15401b804500e2 0xaa41768312806f)) (q (w 0x242ec89cb0076 0x2abc22189e7001a 0x12cc085828b068a 0x1f0438a81311852) (w 0xdc00880170bc2 0x129445588250026 0x2602a80170022 0x15429080831155))) (q (q (w 0x4400b85e10f6e 0xee430e40138026 0x303c0a6849d0276 0x8fc67286e30002) (w 0x270c3b582f105f6 0x1b7409882850116 0x1ed447987c10d72 0x23f400485210026)) (q (w 0x28c00b85e10f6e 0xc44380550022 0x179a000c0110146 0x205c41180098abe) (w 0x66c26e8aea8023 0x10c420e809105f2 0x256c353838c8027 0x1f043df83fd0e2a))))))))) (q (q (q (q (q (q (q (q (w 0x4400985e71a76 0x2c441e8847d1c62 0x2c2008c8bd131e 0x137c211802d0a02) (w 0x24bc00640138002 0x22fa00bcd4d06da 0x14cc45080070022 0x2c4400b80131d8e)) (q (w 0x108c26f88bd131e 0x4e07984fe8023 0x4600080070022 0x45f88849019d) (w 0x4645e80111176 0xb411640178086 0xc8c43280378002 0x399445f403b9176))) (q (q (w 0x225401d88bb1092 0x22f400880170002 0x5e12d82c68023 0x15a008c0111015) (w 0x400b403b8cd6 0x1164e28865002f 0x179c00f8d6d0035 0x270a00dc8bd1d9e)) (q (w 0x256c03f83ab1fca 0x179c3e087150f7e 0x141400385dd0076 0x22f400f809d0002) (w 0x22f407480450036 0x120c083401b8086 0x2c277403b8002 0x10e01d88ba8017)))) (q (q (q (w 0x1401440458036 0x2f741c640299d9e 0x1c4c3bb812d0d4e 0x22ea027c6b10d66) (w 0x3b3c43b401b8036 0x22cc0278c7e80ab 0x265c02a8825117e 0x3a400280290846)) (q (w 0x11445e80110036 0x11600084c88053 0x13e0008483058d 0x21d443888b510b1) (w 0x1db403b4055800a 0xd4c7df88f311ce 0x209445984d5018a 0x11402780551142))) (q (q (w 0x44002848305b6 0x6c3ea8029112a 0x219202ac001117a 0x15e00088b506de) (w 0x22cc02b858110ed 0x15e3ea88a1000a 0x14038cebd1165 0x15402b88a100ef)) (q (w 0x1f5401488950022 0x22fa02ac8bd0036 0x15e43b8581128a 0x120c22389bf117d) (w 0x21aa03fc0010eba 0x120c22389bf009e 0x15c03f8ebd0002 0x225445e801100aa))))) (q (q (q (q (w 0x5ea008c01b0052 0x82442f875d0906 0x1f5400888a70cbe 0x225445e805500ae) (w 0x22cc000801b0052 0x24da008c01b000a 0x271445d401b869e 0x13e05488948053)) (q (w 0x53a02ac0010815 0x232443240578002 0x1fe40580010302 0x4a041cc0300d1) (w 0x20c40580138002 0x20e0148895000e 0xfd2045c02910c9 0x270c01f8fe51b5e))) (q (q (w 0x3004825808f0872 0x279c1308875030a 0x14cc01688c905a2 0x1edc47e825d015a) (w 0x256c3da878b11e6 0x400885e30f7e 0x6a016c07f1016 0x2e34110847d0902)) (q (w 0x3b7c16784d51a3e 0x245c3db88fd0bee 0x178c3df895b0f6a 0x30041018c1a8037) (w 0x9840c2801b117e 0x97400888c905a2 0x6dc770401b8002 0xf4465f904b042e)))) (q (q (q (w 0x14cc19f828b074e 0x1efc4ad87b711fa 0x20241a980110bc6 0xb4056807f0036) (w 0xb400d80ff0002 0xa404585e31142 0x8a200dc0110106 0x430882611432)) (q (w 0x2b400d880b005b 0xa403f80110116 0x89c731401b8002 0x6bc12d81df03c2) (w 0x3b3c44a403f8002 0x11a400b407f90ee 0x1fe00d808b00fe 0x6c03f81410021))) (q (q (w 0x21dc37588a080ff 0x33540af407f80fe 0x20e18e82390212 0x1acc63e8715104a) (w 0x5c2f0904b0f82 0x11a400d808b00fe 0x5e00d808b002e 0x6e2fb84dd1765)) (q (w 0x2fc200bc0171175 0x1fe00088110cd2 0x11c0068bc71c39 0x224334408f881e) (w 0x202c5f8840f008e 0x137c00886110c72 0x400b8ecf0846 0x1fc047880a8113)))))) (q (q (q (q (q (w 0x3b3c26f80110c22 0x202a03fc0170112 0x2cc70e800d081e 0x137c767807f05ce) (w 0x314a03fc017112a 0x21dc044c0650336 0xec00288b310ca 0x5a047c0171d9e)) (q (w 0x23c44a40918076 0x1b4644407f80fe 0x184419c8581010a 0x21dc00080170022) (w 0x22cc048807f0eba 0x464328017000a 0x32036cb5f002d 0x6040338055007e))) (q (q (w 0x5c54f825d0556 0xfe00b84470002 0x454f825d0015 0xaac01f88950017) (w 0x4400b8a9f04ba 0x1c440540678002 0x19c01f800510ee 0x5c01b8a9f00da)) (q (w 0x22fa038c0010022 0x2e8c0328349176a 0x202c45988771142 0x1c401b8001000a) (w 0xaac01f800b00da 0x5c0088a9f04ba 0x702005c00100ce 0x22ea008c00d00f2)))) (q (q (q (w 0x38b43bb40178042 0xde6d18aa10b8a 0xfe0318245156d 0x341c38685c51301) (w 0x172031c2f7118e 0x17645d800b0042 0x36ca033c1ab03c1 0x6844ff406d98ae)) (q (w 0x318c1cf823d0e2e 0xf5417b8c59052a 0x2372038c50d1906 0x1bfc645895111fa) (w 0x1e664188cd18b2 0x28464283d91921 0x1c5435988fd18fa 0x202a03fc7770ede))) (q (q (w 0x42238085964e 0x2162c08084811f 0x2c44340918002 0xb5c0aa8408812f) (w 0x123c01b40998002 0xf3c3fa8099104a 0x103c0cd88bf05f2 0x22cc43b88491cca)) (q (w 0x23c45e80051016 0x25c11588950122 0xde432800100ba 0x216000808500b9) (w 0x32048c08f00b9 0x2660aa8d971b0a 0x264031c0631049 0x1fd44a18895081e))))) (q (q (q (q (w 0x2124048819b007e 0x221c45988770126 0x1844042880b10ca 0x174002800b006e) (w 0x26dc03c40378002 0x313c64183d505ee 0x231a01fc48d00fe 0x4b4645407981c6)) (q (w 0x21c33889b70e0e 0x120c24582f90336 0x22cc17c893d16be 0x2cf455d8379000a) (w 0xc9c000800b110e 0x2d7a03fcb3d1576 0xfa042c0010906 0xde403f80850336))) (q (q (w 0x2c44380051166 0x1b64b9806c807f 0x1c4438986ad12b6 0x2b9403a86aa80ff) (w 0x1e443b4075821e 0x21940058887007e 0x83a01bc05d006e 0x93c155403f8002)) (q (w 0x4078828d001a 0x21600081f680f3 0x972043c0010291 0x413440918002) (w 0x28600082768127 0x9f2051c00104f5 0x413f40a98002 0x2be0008b26815b)))) (q (q (q (w 0xa02058c00112bd 0x414140b38002 0x2fe000829a816b 0xab2061c0010555) (w 0x45fc40c58002 0x32e000818c818f 0xae2067c00116d5 0x45f840d38002)) (q (w 0x36e00082be81af 0xb6206ec001050d 0x416e40e18002 0x396000820881c7) (w 0xc22073c00105d5 0x41a440e98002 0x2e600080b881d7 0x9aa077c0011aa5))) (q (q (w 0x446440f58002 0x3ee000836e81f3 0x98207ec0010221 0x454f40ff8002) (w 0x416000837a8203 0x102083c0011091 0x41b240418002 0x42e00084828213)) (q (w 0x8d2087c0010301 0x401e41118002 0x456000817e807b 0x96a08cc00106e5) (w 0x40bc411f8002 0x49e00084e8824b 0x76a094c0010599 0x4254412b8002))))))) (q (q (q (q (q (q (w 0x4be00084e4825b 0xada098c0010405 0x411441338002 0x3de00080f6826f) (w 0x1f209dc001084d 0xda400840018002 0x43c088805508e6 0x2d4037806680fb)) (q (w 0x44402a803f0022 0x2acc0ee4011821e 0x33ea01fc2f90322 0x2bac03c85c90996) (w 0x15417c803f0512 0x1c1c38a810f0222 0x17943da878b0f82 0x202c08880110256))) (q (q (w 0x154c04788951176 0x4604b822b117a 0xfe45d81071add 0x44450880b0012) (w 0x22ea004c8bd006e 0x202c45f8011820a 0x8ac00488a1013a 0x2fd2004c097006e)) (q (w 0x95c20240559456 0xbf45dc86e10b96 0x66c65282f91406 0x1f0438387150bee) (w 0x1ed448b87b711fa 0xf241aa40678bc2 0x245c3db88fd0f72 0x2c5a037c5e10f6a)))) (q (q (q (w 0x1bc37a8ab10aae 0x1c1c47e85ab0dc2 0x1edc5cd8dc50e2a 0x17842fb82f90f82) (w 0x1f445d8877013a 0x154c299844b0956 0xc44a80371142 0x2404b84ab1176)) (q (w 0x19c45f406f9016 0x19e00585330042 0x16c04c804d0055 0x209424d80d88057) (w 0x424207802b009b 0x1ef417c88a11ae2 0x2252015c037020e 0x1ef417c802b00aa))) (q (q (w 0x66c03388bb020e 0xdc004880b00de 0xdc4504009812e 0x22cc00280288057) (w 0x3e0a004c009006f 0x15617c8a1512ee 0xbe4338819f0e01 0x1a3c504809480cf)) (q (w 0x236400684cb0856 0x5642088c791a46 0x1c1c11b8bcf0fc6 0x66c17c88cd1a5e) (w 0x42c45e804d117a 0x22ec5af83750b02 0x2c443802b138a 0x2714021404d8c72))))) (q (q (q (q (w 0x10c0cd8af08087 0xdc004804d10ee 0x21dc04488b2806f 0x22ec1bb80050076) (w 0x112c01b809d117e 0x8aa004c02b0012 0xee4438037834a 0x1d7443b40438016)) (q (w 0x22fc3318139167a 0x22ec00288b30086 0x221c00488950006 0x26432800b0056) (w 0x2222015c10b1add 0x32408d404380d6 0x136088815700b6 0x30c035cc870171))) (q (q (w 0x22ea037c0090122 0x112c04e80799806 0x404037407d9176 0x8aa037c07d0012) (w 0x228426b888714c6 0x1f603788950016 0x221c03780371129 0x40429c400b8016)) (q (w 0x1f402e800b0012 0x2e08a80848013 0xde048811f00d6 0x34c00681450a05) (w 0x26646fc80f101da 0x444599898f0846 0x1ae36380ee80bb 0x368c3b785c30475)))) (q (q (q (w 0x14d4035406f9542 0x238c4a787810cf6 0x1dbc06f80cd00a2 0x1004771840d1586) (w 0x3d2028c325091e 0x3fc0948d21098a 0x1f607f80b880d7 0x384044c12f0019)) (q (w 0x34fc4e48cbe811f 0x37408a8b56812b 0x25e08580f7015a 0x314355876f00d9) (w 0x26600488aa80db 0x18e4334810b0bdd 0x23dc03340c380f2 0x2a2438687110b26))) (q (q (w 0x19e2fb82f9062e 0x21944c7847d064d 0x31644a8037112a 0x39e46638b7d1305) (w 0x1fc524806d064a 0x221c1928117127a 0x184417c852b10ee 0x38c044803d1016)) (q (w 0x11406280990126 0x1e408580c3112a 0x225431c809710ca 0x1e400288b300f2) (w 0x2094247806e807b 0x2640228877110e 0x228401e8079018a 0x1b6065880a807b)))))) (q (q (q (q (q (w 0x1f62037c009020e 0x14459819b09ba 0x36a03fc03d00f2 0x1fc432809101e6) (w 0xf403780cb1016 0x372037c00900f2 0x1bc43b407f81e6 0x1424480ae80df)) (q (w 0xf400483790113 0x1b401e40c380f2 0xf6004806f0186 0x12141cf871702e5) (w 0xf4450406f892e 0x392445d403d912a 0x2d404740c3917a 0x23e08f81a9035e))) (q (q (w 0x22ca062c9cd0079 0x314002803d116a 0x4ec27d81268193 0x336443880b10ca) (w 0x1afc34d803502a5 0xff410f875f073e 0x36ac22a80491e5a 0xbb443181171b92)) (q (w 0x209443b8ba30542 0x14ac04884fb011e 0x22cc45e886501d2 0x42c00284d51156) (w 0x112c05e80c9019a 0x221c004803d018a 0xd601e844b017a 0x12601a8c350079)))) (q (q (q (w 0x1f3448a9009048d 0x3cb41cf8f9d0dde 0x29c0db82ed0b56 0x2cfc3c78863012a) (w 0x301c43b8ba31016 0x19a4295809109f6 0x18e445588b310ca 0x1401e84d50896)) (q (w 0x17dc30880c50216 0xd60048049006a 0x364a024c641110d 0x23e4928dd9082a) (w 0x29e01e88531179 0x8ac0538c031111 0x51402040a7807a 0x135467440c59702))) (q (q (w 0x29c01e82ff0bee 0x326058818e814f 0x21c0c7862b0081 0x40404880ad0162) (w 0x322a020c00901ce 0x10443240ad9e82 0x1445988bd116a 0x6c0538035007a)) (q (w 0x6c024802e8037 0x2154457401b807a 0xd7a017c009115a 0x3c3408683db00ca) (w 0x228201acc7d083e 0x3cc03e401b8036 0x22544e2880b10ca 0x6c01f88bc807b))))) (q (q (q (q (w 0x1060a881d6807f 0x1344138dcf1112 0x10444340498036 0x4ac02d88251b9e) (w 0x6c0888049015e 0x10403f88648083 0x10601f86390222 0x2092024c7830c29)) (q (w 0x1a4444381571b9e 0x2bc08384890156 0xfc00d88bb000a 0x219a01fc0090082) (w 0x1aa009c6390026 0x122407986910a32 0x35c057810710ca 0x10401f8013000a))) (q (q (w 0x225440580090036 0x47c0434013807a 0x19c04c403d8122 0x74006403f8026) (w 0x10602f806e803b 0x18e404b803f10c9 0xac45e80051166 0x225402288770036)) (q (w 0x3e0a015cc031176 0x2f3c3fa819b1096 0x12e407380d110ca 0xfe00288b30cca) (w 0x3d24508819d0081 0x2f3c3fa829700be 0x221c2fb80051166 0xac01f88bd1876)))) (q (q (q (w 0x6c009889505fe 0x33a2020cc031176 0x11f4020868f0996 0x219407d84890bee) (w 0xbfc01f88bd00aa 0x6c44a80131166 0xac60188bb000a 0xfc45e87d30012)) (q (w 0x300c45d82ff0026 0xfe01588950036 0x96420d8123016d 0xcc1ae87230ce6) (w 0x3f3434c8c651246 0x35447187910d62 0x13c37f87030e0a 0x122443283791f06))) (q (q (w 0x14ac332830501ce 0xce00480051166 0x1f4c23e849b0305 0xfc4128033117a) (w 0x4c04c82ff0056 0x300c45d88950036 0x15c02c8cb68027 0x39f439380350cea)) (q (w 0x23cc36e86e70dc6 0x1f043598c7d0f6a 0x324042402b8bc2 0x246c03c40338012) (w 0x220c009401b8036 0x4c01d801b117a 0x200c00388108027 0xd60098ffe8037)))))))) (q (q (q (q (q (w 0x30c009809d1175 0x6e009801a8077 0xfe17b88d51409 0x1744c781b9098d) (w 0x256c0384041808e 0x123437f8705194e 0x5c42c98c66808f 0x318c14a8047119a)) (q (w 0x2772023c48d05ee 0x2e2026c00d018e 0x244005880b13ce 0x1aea02ac08b023e) (w 0x14f44e1876b076a 0x325c04281631962 0x1ed438a88e30f16 0x14ac2f087c10f6e))) (q (q (w 0x24408f8037005e 0xc34029402f8116 0x22fa01bc11f0122 0x2cc15040538026) (w 0xdc067804d035e 0x2c017861100a6 0x47c04885530a62 0x2f52017c0090116)) (q (w 0xf405a83170352 0x7201ec11f0122 0x7607b811f190e 0x3c33a82730dc5) (w 0x1846268cd5003a 0x325c01e88c5084a 0x1acc471878b0062 0x1edc3da889b0e2a)))) (q (q (q (w 0x178c29580030f82 0xbc02180211162 0x24009808b00aa 0x4940bb80a08007) (w 0xa9415080391372 0x2c067804d035e 0x2e01b811f0122 0x2e1a001c0031175)) (q (w 0x2c010400f85ee 0x2400985311172 0x26e40928084803b 0x740d882a100a6) (w 0x22c08f80910006 0x42c08e40039176 0x10444a401d8006 0x399427a8d71000a))) (q (q (w 0x36dc78e40218216 0x21dc4f48dc3012a 0x112c5e68cfd082a 0x26400480130a56) (w 0x844598d711142 0x1427a8e65117a 0x221c00180530216 0x11443b4021803a)) (q (w 0x640f8402f8006 0xa4200cc34b011a 0x1bfc18c823703f6 0xc9417b8e9b0e1e) (w 0x42c45587bd10ca 0x21dc00480130006 0x3408a8085049e 0x399420780f1117a))))) (q (q (q (q (w 0xc02980450216 0x2f2006c021003a 0x7644a88a113b2 0x42c6b88021001a) (w 0x17c2006c00300a6 0xc085800d0256 0x2ae42f7400d9016 0x9600480248043)) (q (w 0xc085802100a5 0x7bc5e38c088043 0xc604987fd18da 0x21ba012c1030049) (w 0x3442c8025007e 0xc085805309ea 0xe46b888708073 0xc029810b09ea))) (q (q (w 0xe4022886c8073 0x252c22940398006 0x27a42358739032a 0x9444a8ba3036e) (w 0x22ac459852b012a 0x240098379000a 0xc00680530042 0x35c445040218072)) (q (w 0x42c0298021004b 0xc2010c8870006 0xc600480030cbe 0x22f4018800f1049) (w 0x340298021017a 0x5c403a400f90ca 0x156c024837d0b26 0x16c42fc8c1d0ab2)))) (q (q (q (w 0x320c64b87a9073e 0x1dbc3c681cb1306 0xc674d870f0d56 0x1445580471165) (w 0x340018021001e 0xc201cc8650012 0xc94459852b0e5a 0x4c24680990182)) (q (w 0x14007803910ca 0x36010800d0006 0x3e085802500a5 0x221a006c003001a) (w 0x384099400b8016 0xc08580a90146 0x14a010c00d006e 0xc00285310016))) (q (q (w 0x2005c009001a 0x2254387880b1cb2 0x1e34060850d002a 0xf94192874b0ede) (w 0x3942188021117a 0x26400288b3001a 0xbc005800300a6 0x35400c40158026)) (q (w 0x304028872d002a 0x2644598825064a 0x8445e83e5000a 0x3940058431005e) (w 0x2e001800d00a6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118210252169369),(1,2031656),(2,2040039),(3,17114521721),(4,229),(5,794664),(7,16710893608),(8,140202833289336),(9,127),(11,17114792148),(13,83571004588056),(14,15034138709),(15,139102516093015),(17,9445881507353959047313),(20,2031671),(21,164713615011458100969364944268446834851865),(22,69521536622041683056369705),(25,101167016214569),(26,13504629007253617623078),(29,2031740),(31,6510272567),(37,9408852904619508170872),(39,123700830175304),(41,254),(49,702630267856543782),(52,819724409534857270),(53,67103315993887754987683881),(54,1026904284434448425),(57,1008875593884500054),(59,9186915445704866734105),(61,13909745837272772386888),(65,96724395944032536864432134),(68,1121521664963846185),(71,7859218272049404035159),(72,1499315),(77,207266331238429),(78,8456708182),(79,563016480384950313),(86,871539107576426622645785133072),(87,16712007833),(88,12349489325),(92,12349530262),(93,140204444491995),(95,828760198709715077),(97,16644014167),(98,64382716336878129972977797),(101,1026874047126118425),(103,101167016558749),(107,17181909145),(114,140204713124023),(117,140204444491959),(124,12282265753),(126,959350843404001413),(127,12416639129),(128,16711622839),(130,140204444491929),(131,16711622809),(137,77078208447365200573833257),(140,120960574742681),(150,12617965721),(152,101167351931027),(155,9298194941679693406249),(160,4612231007314452742169),(195,9335047914476721348704),(225,193522435891291),(245,216057927548972),(325,14698586269),(460,47834460299289),(481,9408960999258513285272),(516,828753051884134546),(580,1049465172316979241),(714,9445881510652964102334),(840,968384433152589977),(857,3547417),(876,216195324652494865),(883,224854020571180),(906,3547457),(949,991280),(965,3383655),(979,66526963753015),(984,153941829034025),(995,1148541615004664012),(1096,7221340040619258124874819477733385),(1137,3416421),(1197,3514721),(1204,3579060203603099983897),(1215,123709353992393),(1241,117111747322013),(1244,140200551833772),(1250,991287),(1311,1491065),(1372,141304358969468),(1421,21475172369),(1439,3854113441943198152676959230550089),(1443,117657945956485),(1511,9664077865),(1598,153934379556871),(1609,21475229743),(1611,1612464595372122159),(1642,2621499),(1648,1013427027972497541),(1654,563003283896459293),(1669,8302034749398522790045),(1676,15101288661),(1687,463904850171002921),(1741,193520556761168),(1803,140204444549345),(1842,140204713124024),(1872,123709689569481),(2085,8120541225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xe005800f0005 0xec55c80d71015 0x6c406400b80a6 0x3e17b8cec801b) (w 0x1f0438a8b1b0005 0x70c05640158bc6 0xf4400a84d71b36 0x205c14589b3074e)) (q (w 0x178c3df809b12b6 0xa4433806910b2 0x4c443800b1142 0x5540408120802b) (w 0xc17b8d2f179e 0x6400788248033 0x202c459810710ca 0x5400288771142))) (q (q (w 0x3cc44a400b8016 0x3600680ff0172 0x3143f681550149 0xc01980cf045e) (w 0x1ec26b808e801f 0x1dac11b8245001e 0xcc013812d0bc6 0xc07c809101fe)) (q (w 0x34450801f117a 0xa8405c803301fa 0x14c44380b11372 0xc00580ff0122) (w 0xca006c80b1176 0x202c0968137018a 0x1408080e510ee 0x221c0058091001a)))) (q (q (q (w 0x342a005c00300a6 0x34644bf8ea10f8e 0x1652006c87702ae 0x26e409b800f8a3a) (w 0x2c40c38ce1017e 0x3fc07c81190066 0x340038a3f0122 0xc00580530a0a)) (q (w 0x202c029800b0022 0x91436c4007910e 0x24065400b8006 0xfc432400d8006) (w 0x364508007001a 0x2242008cc970069 0x1f0438a8011038e 0x1ed43c587b711c6))) (q (q (w 0x30a008c0030bc6 0x1c2ee80cb0282 0x4200ac0090006 0x7ac37387a10e42) (w 0x1e2c3e08715192e 0x324a008c5e10f6a 0x3354008802b0472 0x1acc38a904b021a)) (q (w 0xc00385e10f82 0xa1400cc1350023 0x54039800d113a 0x207a00dc0090026) (w 0x1acc63e801b0106 0x17843e0904b0e2a 0x560018007002a 0x2440198b470171))))) (q (q (q (q (w 0x112c45d81010006 0x5400381030196 0x22840048003001a 0x21944e2804a801b) (w 0x3402980070206 0x240088820802b 0x1acc63e87150106 0x1c82585e30f82)) (q (w 0x13c45d80190006 0x5407582851156 0x21dc004800d00a6 0x22445d4007910e) (w 0x24405809d001b 0x1e9c008c0130006 0x34450800706f2 0x2400383791016))) (q (q (w 0x25a4065400d8006 0xc4508007001a 0x27c061400d8012 0x22cc00288bb002b) (w 0x2c426b89b9167e 0xde4405801101fe 0x22fc43280911156 0x4600480130006)) (q (w 0x4406585dd0029 0xc00388a1001a 0x1dc45d40158012 0x3400880cb002a) (w 0x2400180071142 0x198c24485ea801b 0x460018009000a 0x102467089b9001d)))) (q (q (q (w 0xb405880330232 0x24407c80ff0262 0x30c51f87b10006 0x2742f287c10d66) (w 0x22fc44380111176 0xc006800706f2 0x5c21880078026 0x66c031400d80a6)) (q (w 0x2f3c697400f8006 0xc17b800f02aa 0x228400680051166 0x122445e869110ca) (w 0x1408380af1cca 0x240018053001a 0x46225806c801f 0x3c45080090006))) (q (q (w 0x4327806a801f 0xc06b811301e6 0x228400480030022 0x6029800d001e) (w 0x41400283c30911 0x3402980011c2e 0x74000c0090006 0x444a4009800e)) (q (w 0x14c082880a8003 0x1fd2007c009001a 0xe6400588250046 0x14c33180bb001e) (w 0x4004800d0336 0x1445980070006 0x3ac4324001801a 0x4004800d00a6)))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h74 h79 h108 h120 h122 h123
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3928,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),Z2029,(R u57 Z3124 57)⟩,⟨⟨Z185,Z4115,Z185,Z185⟩,(R (R Z1339 u74 74) u122 122),Z2332,Z3331⟩,⟨(R Z564 u79 79),(R u15 Z1565 15),(R Z2433 u79 79),Z3575⟩,⟨Z924,(R (R Z1839 u44 44) u52 52),Z2687,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u57 Z2083 57),Z3187⟩,⟨⟨Z360,(R (R Z4137 u56 56) u120 120),Z360,Z360⟩,(R Z1389 u123 123),Z2354,Z3412⟩,⟨(R (R Z617 u74 74) u108 108),Z1723,(R Z2483 u108 108),Z3641⟩,⟨Z956,(R u101 Z1889 101),Z2799,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1194,(R (R Z2164 u108 108) u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1442 u96 96),Z2375,Z3488⟩,⟨Z707,Z1756,Z2579,Z3689⟩,⟨(R Z988 u81 81),(R u101 Z1935 101),(R u57 Z2923 57),Z3864⟩⟩,⟨⟨⟨Z159,Z4057,Z159,Z159⟩,(R u121 Z1271 121),(R (R Z2221 u108 108) u123 123),Z3293⟩,⟨Z478,Z1546,(R u15 Z2395 15),Z3519⟩,⟨(R (R Z827 u79 79) u96 96),Z1796,Z2626,Z3742⟩,⟨Z1039,(R u37 Z1974 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),Z2046,(R u121 Z3138 121)⟩,⟨⟨(R Z270 u5 5),Z4121,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1363 u28 28) u59 59),Z2339,Z3339⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R u15 Z1572 15),(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨Z929,Z1845,(R Z2694 u120 120),Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1158 85),(R u121 Z2102 121),Z3198⟩,⟨⟨Z402,Z4141,Z402,Z402⟩,(R Z1393 u123 123),Z2361,Z3432⟩,⟨(R Z643 u5 5),Z1728,Z2488,Z3652⟩,⟨Z967,Z1905,Z2823,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,(R (R (R Z2169 u74 74) u108 108) u122 122),Z3239⟩,⟨Z463,(R u85 Z1475 85),Z2380,Z3496⟩,⟨(R Z722 u74 74),(R Z1761 u97 97),(R Z2588 u122 122),Z3707⟩,⟨Z995,(R u101 Z1939 101),(R u57 Z2927 57),Z3871⟩⟩,⟨⟨⟨Z164,Z4063,Z164,Z164⟩,(R Z1282 u81 81),(R u37 Z2285 37),(R (R Z3314 u96 96) u120 120)⟩,⟨Z484,(R Z1550 u96 96),(R u15 Z2401 15),Z3545⟩,⟨Z897,Z1800,Z2639,Z3749⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),Z3096,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3939,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1112 85),Z2055,Z3158⟩,⟨⟨Z288,Z4125,Z288,Z288⟩,(R (R Z1367 u11 11) u59 59),Z2343,Z3353⟩,⟨Z596,(R (R Z1603 u79 79) u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3616⟩,⟨Z936,(R Z1866 u108 108),Z2770,Z3789⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4022,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1168 85),Z2117,(R Z3206 u122 122)⟩,⟨⟨Z406,Z4147,Z406,Z406⟩,Z1428,Z2367,Z3437⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1735 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3658⟩,⟨Z971,(R u37 Z1909 37),(R (R Z2830 u53 53) u56 56),Z3841⟩⟩,⟨⟨⟨Z148,(R (R Z4046 u56 56) u120 120),Z148,Z148⟩,(R u57 Z1239 57),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3251⟩,⟨Z470,(R u85 Z1493 85),(R u15 Z2386 15),Z3506⟩,⟨(R (R u15 (R Z747 u11 11) 15) u16 16),Z1771,(R Z2593 u122 122),Z3713⟩,⟨(R (R Z1013 u28 28) u52 52),Z1958,(R u121 Z2940 121),Z3875⟩⟩,⟨⟨⟨Z176,Z4105,Z176,Z176⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2310 101),Z3318⟩,⟨Z547,(R u32 (R u15 Z1556 15) 32),Z2413,Z3563⟩,⟨Z903,Z1811,(R Z2645 u123 123),Z3760⟩,⟨(R u85 Z1066 85),(R u101 Z1999 101),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3949,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1131 21),(R u57 Z2070 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4131,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1373,Z2347,Z3388⟩,⟨(R (R Z613 u74 74) u108 108),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2471,Z3632⟩,⟨Z944,(R Z1870 u108 108),(R (R Z2777 u53 53) u56 56),Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1187 32),(R (R Z2141 u44 44) u58 58),Z3211⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1435,Z2371,Z3458⟩,⟨(R (R Z694 u16 16) u30 30),Z1752,(R (R Z2562 u52 52) u58 58),Z3665⟩,⟨Z982,(R u37 Z1915 37),Z2852,Z3860⟩⟩,⟨⟨⟨Z155,Z4053,Z155,Z155⟩,(R u57 Z1251 57),Z2211,(R Z3260 u123 123)⟩,⟨Z474,Z1536,Z2390,Z3512⟩,⟨Z818,Z1782,(R (R Z2615 u52 52) u59 59),Z3719⟩,⟨Z1020,(R u37 Z1962 37),(R u121 Z2944 121),Z3880⟩⟩,⟨⟨⟨Z181,Z4111,Z181,Z181⟩,Z1325,(R u101 Z2322 101),Z3323⟩,⟨(R Z559 u79 79),(R u32 Z1560 32),Z2425,Z3569⟩,⟨Z920,Z1818,Z2677,Z3767⟩,⟨(R u21 Z1079 21),Z2016,(R u57 Z3111 57),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1104 85),(R Z2034 u56 56),(R Z3129 u53 53)⟩,⟨⟨Z187,Z4116,Z187,Z187⟩,(R (R Z1340 u74 74) u122 122),Z2333,Z3333⟩,⟨Z565,Z1566,(R Z2434 u79 79),Z3577⟩,⟨Z926,(R (R Z1842 u44 44) u52 52),Z2688,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1145 21),(R u121 Z2093 121),Z3188⟩,⟨⟨Z365,Z4138,Z365,Z365⟩,(R Z1390 u123 123),Z2356,Z3413⟩,⟨(R u15 Z619 15),Z1724,(R Z2484 u108 108),Z3644⟩,⟨(R Z957 u17 17),(R u101 Z1891 101),(R (R Z2802 u117 117) u120 120),Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4033,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1196 32),(R (R (R Z2166 u74 74) u108 108) u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z455 u74 74),Z4166,(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1445 u96 96),Z2376,Z3489⟩,⟨Z712,Z1757,Z2580,Z3690⟩,⟨Z989,(R u101 Z1936 101),(R u57 Z2924 57),Z3866⟩⟩,⟨⟨⟨Z160,Z4058,Z160,Z160⟩,(R u121 Z1274 121),(R Z2222 u123 123),Z3296⟩,⟨Z479,(R Z1547 u96 96),(R u15 Z2398 15),Z3521⟩,⟨Z883,Z1797,Z2627,Z3745⟩,⟨Z1040,(R u101 Z1985 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3936 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),Z2048,(R u121 Z3143 121)⟩,⟨⟨Z284,Z4122,Z284,Z284⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2340,Z3341⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1592,(R (R Z2457 u16 16) u44 44),Z3613⟩,⟨(R Z930 u81 81),Z1847,(R Z2695 u120 120),Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3960,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1159 85),(R u121 Z2106 121),Z3200⟩,⟨⟨Z403,(R (R Z4144 u56 56) u120 120),Z403,Z403⟩,Z1422,Z2362,Z3433⟩,⟨Z650,Z1729,(R u57 Z2490 57),Z3653⟩,⟨Z968,(R u37 Z1906 37),Z2824,Z3830⟩⟩,⟨⟨⟨Z139,Z4041,Z139,Z139⟩,Z1220,Z2170,Z3240⟩,⟨Z465,(R u85 Z1481 85),Z2382,Z3500⟩,⟨(R Z723 u74 74),(R Z1763 u97 97),(R Z2589 u122 122),Z3708⟩,⟨Z1001,(R u101 Z1940 101),(R u57 Z2928 57),Z3872⟩⟩,⟨⟨⟨Z172,Z4064,Z172,Z172⟩,Z1288,(R u37 Z2287 37),(R (R Z3315 u96 96) u120 120)⟩,⟨Z541,(R Z1552 u96 96),(R u15 Z2402 15),Z3546⟩,⟨Z898,Z1801,(R Z2641 u123 123),Z3756⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R Z2058 u120 120),Z3166⟩,⟨⟨Z291,Z4126,Z291,Z291⟩,Z1369,Z2344,Z3372⟩,⟨Z597,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3618⟩,⟨Z941,Z1867,Z2771,Z3791⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),Z2135,(R Z3207 u122 122)⟩,⟨⟨(R u1 Z411 1),(R (R Z4150 u56 56) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1429,Z2368,Z3439⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1737 u33 33),Z2541,Z3660⟩,⟨Z972,(R u37 Z1910 37),Z2849,Z3854⟩⟩,⟨⟨⟨Z149,Z4047,Z149,Z149⟩,(R u57 Z1242 57),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3257⟩,⟨Z471,Z1496,Z2387,Z3508⟩,⟨(R (R u15 (R Z749 u11 11) 15) u16 16),Z1773,Z2594,Z3715⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1959 37),(R u121 Z2941 121),Z3876⟩⟩,⟨⟨⟨Z177,Z4106,Z177,Z177⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2311 101),Z3319⟩,⟨Z548,(R u32 Z1557 32),Z2414,Z3564⟩,⟨(R Z904 u17 17),(R Z1813 u97 97),(R Z2646 u123 123),Z3762⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2000 101),(R (R Z3104 u108 108) u122 122),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3950,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1133 21),(R u57 Z2074 57),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z333,Z4132,Z333,Z333⟩,Z1375,Z2348,Z3390⟩,⟨(R (R Z614 u74 74) u108 108),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2476,Z3633⟩,⟨Z945,(R u37 Z1873 37),Z2796,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1188,(R Z2142 u58 58),Z3227⟩,⟨⟨(R u65 Z446 65),(R (R Z4162 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1436,Z2372,Z3460⟩,⟨(R (R Z695 u16 16) u30 30),Z1753,(R (R Z2563 u52 52) u58 58),Z3666⟩,⟨(R Z983 u81 81),(R u101 Z1932 101),(R (R Z2853 u117 117) u120 120),Z3861⟩⟩,⟨⟨⟨Z156,Z4054,Z156,Z156⟩,(R u57 Z1254 57),(R (R Z2217 u108 108) u123 123),(R Z3262 u123 123)⟩,⟨Z475,Z1543,(R u15 Z2391 15),Z3514⟩,⟨Z821,Z1785,(R (R Z2616 u52 52) u59 59),Z3721⟩,⟨Z1031,(R u37 Z1969 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3881⟩⟩,⟨⟨⟨Z182,Z4112,Z182,Z182⟩,(R Z1336 u122 122),Z2325,Z3325⟩,⟨(R Z560 u79 79),(R u32 (R u15 Z1561 15) 32),(R Z2430 u79 79),Z3570⟩,⟨Z921,Z1822,Z2681,Z3769⟩,⟨(R u21 Z1080 21),Z2020,(R u57 Z3112 57),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3931,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1106 85),Z2042,(R u121 Z3132 121)⟩,⟨⟨Z188,Z4117,Z188,Z188⟩,Z1341,Z2335,Z3335⟩,⟨(R (R (R Z586 u11 11) u16 16) u28 28),(R u15 Z1570 15),Z2435,Z3578⟩,⟨Z927,(R (R Z1843 u44 44) u52 52),Z2689,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3957 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R u121 Z2096 121),Z3192⟩,⟨⟨Z400,Z4139,Z400,Z400⟩,(R Z1391 u123 123),Z2358,Z3415⟩,⟨(R u15 Z621 15),Z1726,(R Z2486 u108 108),Z3645⟩,⟨(R Z959 u17 17),(R u101 Z1895 101),(R (R Z2803 u117 117) u120 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1199 32),(R (R (R Z2167 u74 74) u108 108) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,Z1447,Z2377,Z3491⟩,⟨Z713,Z1758,Z2583,Z3694⟩,⟨Z990,(R u101 Z1937 101),(R u57 Z2925 57),Z3867⟩⟩,⟨⟨⟨Z161,(R (R Z4061 u56 56) u120 120),Z161,Z161⟩,(R u121 Z1277 121),Z2276,Z3302⟩,⟨Z480,(R Z1548 u96 96),Z2399,Z3524⟩,⟨Z894,Z1798,Z2630,Z3746⟩,⟨Z1041,(R u101 Z1986 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3937,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1110 85),Z2050,(R u121 Z3144 121)⟩,⟨⟨Z285,Z4123,Z285,Z285⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2341,Z3351⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z1597,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3614⟩,⟨(R Z931 u81 81),Z1860,(R Z2696 u120 120),Z3786⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4017,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1166 85),(R u121 Z2109 121),Z3204⟩,⟨⟨Z404,Z4145,Z404,Z404⟩,Z1423,Z2365,Z3434⟩,⟨Z651,Z1732,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3654⟩,⟨Z969,(R u37 Z1907 37),Z2825,Z3833⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R (R Z1230 u96 96) u120 120),Z2181,Z3245⟩,⟨Z466,(R u85 Z1482 85),Z2383,Z3501⟩,⟨(R u15 Z740 15),Z1765,(R Z2591 u122 122),Z3710⟩,⟨(R Z1010 u28 28),(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3873⟩⟩,⟨⟨⟨Z174,Z4103,Z174,Z174⟩,Z1296,(R u37 Z2290 37),(R (R Z3316 u96 96) u120 120)⟩,⟨Z542,Z1553,Z2409,Z3547⟩,⟨Z899,Z1808,(R Z2642 u123 123),Z3758⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R (R Z3100 u122 122) u123 123),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,Z2064,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z297 u69 69),(R (R Z4129 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1370,Z2345,Z3378⟩,⟨Z599,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2464,Z3619⟩,⟨Z942,(R Z1868 u108 108),Z2773,Z3792⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4024,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1171 85),(R (R Z2138 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨(R u1 Z414 1),Z4151,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1430,Z2369,Z3449⟩,⟨Z671,Z1749,Z2548,Z3661⟩,⟨Z980,(R u37 Z1911 37),Z2850,Z3858⟩⟩,⟨⟨⟨Z150,Z4048,Z150,Z150⟩,(R u57 Z1245 57),(R (R (R Z2195 u11 11) u44 44) u59 59),(R Z3258 u123 123)⟩,⟨Z472,Z1532,Z2388,Z3509⟩,⟨Z814,Z1774,Z2610,Z3716⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1960 37),(R u121 Z2942 121),Z3878⟩⟩,⟨⟨⟨Z178,Z4107,Z178,Z178⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u101 Z2316 101),Z3321⟩,⟨Z554,(R u32 Z1558 32),Z2416,Z3566⟩,⟨(R Z906 u17 17),(R Z1814 u97 97),Z2675,Z3763⟩,⟨Z1076,Z2009,Z3105,(R (R Z3914 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u57 Z2076 57),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z336,Z4133,Z336,Z336⟩,Z1381,Z2349,Z3401⟩,⟨(R (R Z615 u74 74) u108 108),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2477,Z3635⟩,⟨Z946,(R u37 Z1879 37),Z2797,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4030 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1190 32),(R (R Z2143 u44 44) u58 58),Z3231⟩,⟨⟨(R u65 Z447 65),(R (R Z4163 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1440,Z2373,Z3463⟩,⟨(R (R Z697 u16 16) u30 30),Z1754,(R (R Z2565 u52 52) u58 58),Z3668⟩,⟨(R Z984 u81 81),(R u101 Z1933 101),(R (R Z2855 u117 117) u120 120),Z3862⟩⟩,⟨⟨⟨Z157,Z4055,Z157,Z157⟩,(R u121 Z1265 121),(R (R Z2219 u108 108) u123 123),(R Z3263 u123 123)⟩,⟨Z476,Z1544,(R u15 Z2392 15),Z3515⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1787 u33 33),(R (R Z2618 u52 52) u59 59),Z3722⟩,⟨Z1036,(R u37 Z1970 37),Z3052,Z3882⟩⟩,⟨⟨⟨Z183,Z4113,Z183,Z183⟩,(R (R Z1337 u74 74) u122 122),Z2329,Z3327⟩,⟨(R Z561 u79 79),(R u32 Z1562 32),(R Z2431 u79 79),Z3572⟩,⟨Z922,Z1825,Z2682,Z3773⟩,⟨(R u21 Z1083 21),Z2022,(R u57 Z3117 57),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),Z2044,(R u121 Z3137 121)⟩,⟨⟨Z191,(R (R Z4120 u56 56) u120 120),Z191,Z191⟩,Z1352,Z2336,Z3337⟩,⟨(R (R (R Z587 u11 11) u16 16) u44 44),Z1571,Z2437,Z3579⟩,⟨Z928,(R (R Z1844 u44 44) u52 52),Z2693,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),(R u121 Z2100 121),Z3193⟩,⟨⟨Z401,Z4140,Z401,Z401⟩,(R Z1392 u123 123),Z2359,Z3417⟩,⟨(R u15 Z622 15),Z1727,(R Z2487 u108 108),Z3651⟩,⟨(R Z962 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1205 u56 56),(R (R Z2168 u74 74) u122 122),(R Z3237 u59 59)⟩,⟨Z462,(R Z1470 u30 30),Z2379,Z3495⟩,⟨(R Z719 u74 74),(R Z1760 u97 97),Z2586,Z3696⟩,⟨Z992,(R u101 Z1938 101),(R u57 Z2926 57),Z3868⟩⟩,⟨⟨⟨Z163,Z4062,Z163,Z163⟩,(R u121 Z1280 121),(R u37 Z2278 37),(R (R Z3312 u96 96) u120 120)⟩,⟨Z481,(R Z1549 u96 96),(R u15 Z2400 15),Z3525⟩,⟨Z896,Z1799,Z2636,Z3747⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,(R u85 Z1111 85),Z2052,(R Z3155 u117 117)⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2342,Z3352⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z1600 u79 79) u96 96),(R (R Z2459 u16 16) u64 64),Z3615⟩,⟨(R Z932 u81 81),(R Z1865 u108 108),Z2753,Z3787⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,(R u85 Z1167 85),(R Z2112 u97 97),(R Z3205 u122 122)⟩,⟨⟨Z405,Z4146,Z405,Z405⟩,Z1424,Z2366,Z3436⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1734 u33 33),(R u121 Z2516 121),Z3656⟩,⟨Z970,(R u37 Z1908 37),(R (R Z2829 u53 53) u56 56),Z3835⟩⟩,⟨⟨⟨Z146,Z4043,Z146,Z146⟩,Z1235,(R (R Z2191 u44 44) u59 59),Z3247⟩,⟨Z469,(R u85 Z1490 85),Z2385,Z3505⟩,⟨(R (R u15 (R Z746 u11 11) 15) u16 16),Z1770,(R Z2592 u122 122),Z3712⟩,⟨(R (R Z1011 u28 28) u52 52),Z1957,(R u121 Z2939 121),Z3874⟩⟩,⟨⟨⟨Z175,Z4104,Z175,Z175⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2304 101),Z3317⟩,⟨Z546,(R u32 Z1554 32),Z2411,Z3551⟩,⟨Z901,Z1810,(R Z2644 u123 123),Z3759⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u57 Z2067 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4130,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1372,Z2346,Z3380⟩,⟨(R Z612 u74 74),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2469,Z3620⟩,⟨Z943,(R Z1869 u108 108),(R (R Z2776 u53 53) u56 56),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4025,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R (R Z2140 u44 44) u58 58),(R Z3210 u122 122)⟩,⟨⟨(R Z429 u11 11),Z4152,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1434,Z2370,Z3456⟩,⟨Z678,Z1750,Z2560,Z3663⟩,⟨Z981,(R u37 Z1913 37),Z2851,Z3859⟩⟩,⟨⟨⟨Z151,Z4049,Z151,Z151⟩,(R u57 Z1248 57),Z2207,(R Z3259 u123 123)⟩,⟨Z473,Z1533,(R u15 Z2389 15),Z3510⟩,⟨Z816,Z1775,Z2613,Z3718⟩,⟨Z1017,(R u37 Z1961 37),(R u121 Z2943 121),Z3879⟩⟩,⟨⟨⟨Z180,(R (R Z4110 u56 56) u120 120),Z180,Z180⟩,Z1316,(R u101 Z2320 101),Z3322⟩,⟨Z558,(R u32 (R u15 Z1559 15) 32),Z2420,Z3568⟩,⟨(R Z908 u17 17),(R Z1817 u97 97),Z2676,Z3764⟩,⟨(R u21 Z1077 21),Z2011,(R u57 Z3106 57),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),(R u57 Z2080 57),Z3186⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4134,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1384,Z2353,Z3403⟩,⟨(R Z616 u108 108),Z1712,(R Z2482 u108 108),Z3639⟩,⟨Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2798,Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4031,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1193 32),Z2148,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R Z4164 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1441 u96 96),Z2374,Z3467⟩,⟨Z700,Z1755,(R (R Z2567 u52 52) u58 58),Z3670⟩,⟨(R Z985 u81 81),(R u101 Z1934 101),(R (R Z2856 u117 117) u120 120),Z3863⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,(R u121 Z1268 121),(R (R Z2220 u108 108) u123 123),Z3291⟩,⟨Z477,Z1545,Z2394,Z3517⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1788 u33 33),(R (R Z2619 u52 52) u59 59),Z3724⟩,⟨Z1037,(R u37 Z1972 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3883⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,(R (R Z1338 u74 74) u122 122),Z2330,Z3328⟩,⟨(R Z563 u79 79),(R u32 (R u15 Z1563 15) 32),(R Z2432 u79 79),Z3574⟩,⟨Z923,Z1831,Z2683,Z3775⟩,⟨(R u21 Z1086 21),Z2026,(R u57 Z3118 57),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
