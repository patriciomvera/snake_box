import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302418532) (lf 57349) (lf 57349)) (lf 4228243471) (lf 118761551708356) (lf 16712016089)) (node (node (lf 11745239183) (lf 138555109113976) (lf 11745239183) (lf 11745239183)) (lf 4094124083) (lf 69825364418639) (lf 3326211)) (node (lf 12550627475) (lf 1630403) (lf 61029808365607) (lf 3244383)) (node (lf 8412526037914533249156) (lf 15906513101) (lf 62129856897071) (lf 15033720928))) (node (node (node (lf 2483101701) (lf 126458065109076) (lf 2483101701) (lf 2483101701)) (lf 97318524493969) (lf 135804250415255) (lf 68727732019293)) (node (lf 188435) (lf 11658900734477227884572) (lf 140202699579599) (lf 3309861)) (node (lf 14966595739) (lf 1630279) (lf 1908841) (lf 3252619)) (node (lf 11879653543) (lf 14027448519) (lf 1076488969238724782) (lf 12215189558))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 12550824083) (lf 6376104027) (lf 69827243532351)) (node (lf 696373) (lf 69823216705591) (lf 141302345441489) (lf 3309873)) (node (lf 10805813393) (lf 4765294601) (lf 128108541542568) (lf 138548129792016)) (node (lf 1433773) (lf 7583965261) (lf 2007267) (lf 13087703092))) (node (node (node (lf 73733) (lf 15772467302) (lf 73733) (lf 73733)) (lf 34088551759894) (lf 53332555767837) (lf 141304359002337)) (node (lf 118209782145171) (lf 1564861) (lf 59930162274341) (lf 3211591)) (node (lf 1368227) (lf 1794253) (lf 68727060930637) (lf 136349911810076)) (node (lf 7315365933) (lf 5704933395) (lf 16980549845) (lf 123157516910646)))) (node (node (node (node (lf 1106053) (lf 1597547) (lf 1106053) (lf 1106053)) (lf 11879702671) (lf 134154915848388) (lf 8389615707)) (node (lf 13892706439) (lf 12550824091) (lf 123710025195735) (lf 3277077)) (node (lf 1286173) (lf 5704884293) (lf 495453140528414758) (lf 3195235)) (node (lf 56628540137479) (lf 15906480269) (lf 69826438291503) (lf 1925155))) (node (node (node (lf 4630814725) (lf 136353669906516) (lf 4630814725) (lf 4630814725)) (lf 11879686289) (lf 9076770979996205891734) (lf 68727664902204)) (node (lf 12013756563) (lf 139100906021045) (lf 9371954918371161194702) (lf 3309863)) (node (lf 12819062927) (lf 5839052807) (lf 66528037642343) (lf 10939924496)) (node (lf 128104984289445) (lf 14966972615) (lf 508967238281003056) (lf 14362673238))) (node (node (node (lf 13355786375) (lf 15033303136) (lf 13355786375) (lf 13355786375)) (lf 3557187621) (lf 8255168603) (lf 69827176415294)) (node (lf 10182981059645553131524) (lf 1564859) (lf 1153045214564909216) (lf 3277117)) (node (lf 15100813457) (lf 43985163288584) (lf 893035) (lf 11275567132)) (node (lf 1433763) (lf 6510223377) (lf 2023635) (lf 125356405981236))) (node (node (node (lf 92368171745412) (lf 139653412798566) (lf 92368171745412) (lf 92368171745412)) (lf 1499317) (lf 68725718556749) (lf 141304224751841)) (node (lf 118209782145159) (lf 1548449) (lf 486445941139210276) (lf 3195211)) (node (lf 55528894341157) (lf 1925327) (lf 110016382146554406048989228) (lf 1376419)) (node (lf 15906218149) (lf 14430150867) (lf 16443416757) (lf 15772074038)))) (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 52232641372183) (lf 17114833147)) (node (lf 26940249612297) (lf 33539064504349) (lf 140202833862871) (lf 3211553)) (node (lf 6241394717) (lf 6778560517) (lf 127008828350631) (lf 3244397)) (node (lf 127005875314855) (lf 6376005711) (lf 110621361578709332567638062) (lf 1335408))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 3691421747) (lf 136903762043093) (lf 1153060609606975724)) (node (lf 696339) (lf 16980091061) (lf 53332689952801) (lf 3244331)) (node (lf 999903581619536014) (lf 98531217821735768159698950) (lf 7584161893) (lf 13087408144)) (node (lf 8560081976655523119240) (lf 14966972559) (lf 1007699) (lf 1376363))) (node (node (node (lf 11208417415) (lf 126459138850916) (lf 11208417415) (lf 11208417415)) (lf 1098981675319574692) (lf 1126021967331868826) (lf 141304358887647)) (node (lf 3691175943) (lf 1564847) (lf 6913040483) (lf 3309887)) (node (lf 15100813469) (lf 647245) (lf 1941739) (lf 116558702215196)) (node (lf 1925307) (lf 123709085556881) (lf 2056371) (lf 12080513076))) (node (node (node (lf 112710479093893) (lf 16644923512) (lf 112710479093893) (lf 112710479093893)) (lf 2039991) (lf 105181121517887267174711324) (lf 1157564759124410592)) (node (lf 2214780937) (lf 2105505) (lf 130307497435301) (lf 3342667)) (node (lf 95119098552453) (lf 1679437) (lf 139104127590573) (lf 12215148598)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 17114783975) (lf 139650191573046)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 51682885550102) (lf 17114816699)) (node (lf 7674638256168252850316) (lf 68723570810925) (lf 17114603743) (lf 3326241)) (node (lf 103364831715482) (lf 117111747289221) (lf 8781695141208057757862) (lf 3244399)) (node (lf 127005338427527) (lf 5302181903) (lf 131407143362735) (lf 16912769148))) (node (node (node (lf 1543577607) (lf 14362214486) (lf 1543577607) (lf 1543577607)) (lf 92484965266054652776169490) (lf 136354006221012) (lf 1139548161054703804)) (node (lf 434205) (lf 139100905971885) (lf 53332622835744) (lf 3178801)) (node (lf 6509830173) (lf 127008023044231) (lf 128108608659625) (lf 9664552976)) (node (lf 876589) (lf 6510223439) (lf 679987) (lf 16912810108))) (node (node (node (lf 1122313) (lf 136354743648356) (lf 1122313) (lf 1122313)) (lf 34638307581975) (lf 68725718605909) (lf 9445881521099197104318)) (node (lf 47832446984199) (lf 17114325179) (lf 1876069) (lf 3195205)) (node (lf 319523) (lf 876635) (lf 1941613) (lf 126454307012636)) (node (lf 4094042157) (lf 123159329734800) (lf 16980582645) (lf 12214362166))) (node (node (node (lf 1216014781417381894) (lf 17047576702) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 2039977) (lf 53332690001999) (lf 3227907)) (node (lf 10537361555) (lf 581699) (lf 9003056068993060733092) (lf 3178845)) (node (lf 125906229502117) (lf 6241755205) (lf 1135037413930401964) (lf 14228414548)) (node (lf 7449485359) (lf 6241820741) (lf 16577781943) (lf 14362894422))))) (node (node (node (node (node (lf 155655) (lf 15435874371) (lf 155655) (lf 155655)) (lf 7449600047) (lf 134154915848402) (lf 9445854497302812360920)) (node (node (lf 13892722831) (lf 139654620758136) (lf 13892722831) (lf 13892722831)) (lf 4228341811) (lf 12913153249393756520526) (lf 3350935)) (node (lf 14698111123) (lf 1728707) (lf 56631493189671) (lf 3277151)) (node (lf 8412526040113556504708) (lf 14027432077) (lf 69826572574799) (lf 15301640227))) (node (node (node (lf 4630585349) (lf 14227955796) (lf 4630585349) (lf 4630585349)) (lf 11879702673) (lf 9076798002144061571270) (lf 68727732019261)) (node (lf 679955) (lf 12685107381) (lf 14967038159) (lf 3211559)) (node (lf 14966595727) (lf 5839118407) (lf 62129454243941) (lf 3187075)) (node (lf 128104984289447) (lf 14966989007) (lf 1144045712696787118) (lf 1376323))) (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 6863008549520194945170) (lf 6241869907) (lf 69826438225983)) (node (lf 3557007365) (lf 69823216672815) (lf 123709622460577) (lf 3326257)) (node (lf 1319069) (lf 5436399625) (lf 136355080093864) (lf 139647641436176)) (node (lf 1417379) (lf 5436448785) (lf 2007251) (lf 116560312827956))) (node (node (node (lf 139273) (lf 15435956326) (lf 139273) (lf 139273)) (lf 12282388647) (lf 68725987057741) (lf 17249067261)) (node (lf 12282159239) (lf 1564849) (lf 486445941139456068) (lf 3227975)) (node (lf 1466531) (lf 1925325) (lf 68727060930605) (lf 138548935098396)) (node (lf 15906250925) (lf 6107619411) (lf 16980549813) (lf 125356540198966)))) (node (node (node (node (lf 1204357) (lf 917571) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 1761367) (lf 8389615675)) (node (lf 13892968591) (lf 16845856923) (lf 140202833862875) (lf 3293461)) (node (lf 33537319477275) (lf 6778626117) (lf 468430992672604198) (lf 3228003)) (node (lf 10846928735012479320070) (lf 1062963875027648652) (lf 69826438094895) (lf 1335403))) (node (node (node (lf 9463472261) (lf 138552693194836) (lf 9463472261) (lf 9463472261)) (lf 11879653521) (lf 9076798002144061472918) (lf 68727664771132)) (node (lf 945853788618670227) (lf 139100906021021) (lf 1843297) (lf 3326247)) (node (lf 855771900466610318) (lf 6912794631) (lf 7584161895) (lf 11275468816)) (node (lf 15637749925) (lf 16040714439) (lf 508967238012370992) (lf 15033761888))) (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 4094074917) (lf 4501428942933745877018) (lf 69826371108926)) (node (lf 1237015) (lf 17114325179) (lf 1153045214564843680) (lf 3309885)) (node (lf 1843361) (lf 57179302821896) (lf 909419) (lf 98966515908636)) (node (lf 1532079) (lf 7583965201) (lf 2023603) (lf 126455917625396))) (node (node (node (lf 86321394720901) (lf 917611) (lf 86321394720901) (lf 86321394720901)) (lf 12282405033) (lf 68725718556701) (lf 17249050873)) (node (lf 963870385950048390) (lf 2105533) (lf 130307766132933) (lf 3244363)) (node (lf 55528894275589) (lf 1794243) (lf 110016824881924623630434348) (lf 12080021539)) (node (lf 12684992653) (lf 14698586323) (lf 17114800375) (lf 12214730806)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 51682885648454) (lf 16980599003)) (node (lf 97316511015053) (lf 68723570860085) (lf 15101321431) (lf 3244321)) (node (lf 103914386186381) (lf 55531042086981) (lf 131407143297191) (lf 3309933)) (node (lf 127004935774343) (lf 7449747535) (lf 110621361574202983892762670) (lf 16643981347))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 3959857203) (lf 136904298930391) (lf 9445872513900345131196)) (node (lf 3557007379) (lf 12684992669) (lf 53332555735073) (lf 3260715)) (node (lf 999903581216882830) (lf 127008023109831) (lf 8121032805) (lf 116557896908816)) (node (lf 385069) (lf 16040714383) (lf 1007667) (lf 1925288))) (node (node (node (lf 13355901063) (lf 15301697636) (lf 13355901063) (lf 13355901063)) (lf 1499191) (lf 53332555817045) (lf 9445881521099734106334)) (node (lf 5838659591) (lf 17114325167) (lf 106993846205060452603936802) (lf 3326271)) (node (lf 15100813457) (lf 745549) (lf 1958123) (lf 117658213859356)) (node (lf 1053944579064430754) (lf 123159329751244) (lf 1859795) (lf 136351522422836))) (node (node (node (lf 112711552966797) (lf 16912449643) (lf 112711552966797) (lf 112711552966797)) (lf 16711606441) (lf 1826911) (lf 3162371)) (node (lf 270345) (lf 1153025970829394080) (lf 9003074085041039229124) (lf 3162451)) (node (lf 125905692598437) (lf 5436448837) (lf 130307497500845) (lf 1335363)) (node (lf 1433647) (lf 1744981) (lf 17114783959) (lf 14227767363)))) (node (node (node (node (lf 873787397950718084) (lf 117661971955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 1369121227842879504) (lf 119311441748167) (lf 16846119099)) (node (lf 7674638256168252850312) (lf 68723570810909) (lf 140202699612375) (lf 3178789)) (node (lf 846764701413228684) (lf 125908377182341) (lf 9076843046387410583718) (lf 3285391)) (node (lf 127005875298439) (lf 7449862223) (lf 140203773255855) (lf 17046683683))) (node (node (node (lf 2617319431) (lf 136353804124246) (lf 2617319431) (lf 2617319431)) (lf 12550840499) (lf 136354476007638) (lf 1153060609204256956)) (node (lf 696349) (lf 139100905971869) (lf 53332488618016) (lf 3211569)) (node (lf 53328528777233) (lf 963883583311200390) (lf 136904835915945) (lf 15771762704)) (node (lf 876591) (lf 7583965263) (lf 67076786634802) (lf 17047027838))) (node (node (node (lf 1140924423) (lf 138553766936676) (lf 1140924423) (lf 1140924423)) (lf 34088551858214) (lf 68725718605853) (lf 9445881518900173848766)) (node (lf 10256777044238822162438) (lf 12819292335) (lf 59930162520133) (lf 3227973)) (node (lf 417827) (lf 12175328519692063703106) (lf 68727060930661) (lf 10469859356)) (node (lf 7315267629) (lf 1728595) (lf 16712114405) (lf 13087719478))) (node (node (node (lf 9731956871) (lf 16643981424) (lf 9731956871) (lf 9731956871)) (lf 136351657132200) (lf 69825498701911) (lf 3252619)) (node (lf 12550643867) (lf 680003) (lf 9003074083391570215076) (lf 3277149)) (node (lf 125906229436549) (lf 7315497029) (lf 1957999) (lf 14362001443)) (node (lf 4228243495) (lf 50583239802948) (lf 16577650871) (lf 15033172035))))) (node (node (node (node (node (lf 286727) (lf 15436636262) (lf 286727) (lf 286727)) (lf 4058562945784431820814) (lf 1098997070630109380) (lf 2056315)) (node (node (lf 113811198713999) (lf 139654889193596) (lf 113811198713999) (lf 113811198713999)) (lf 8254906427) (lf 12913288357932669026382) (lf 3244303)) (node (lf 14698373275) (lf 1859779) (lf 61029808136231) (lf 3318163)) (node (lf 1368103) (lf 15906480325) (lf 69826572574767) (lf 15302156388))) (node (node (node (lf 303109) (lf 15772319828) (lf 303109) (lf 303109)) (lf 11879686313) (lf 8191327264458147414166) (lf 68726792364093)) (node (lf 10403111059) (lf 12685107357) (lf 17114587351) (lf 3227943)) (node (lf 12819062935) (lf 6912860231) (lf 66527500755045) (lf 3219847)) (node (lf 15637749927) (lf 16040730831) (lf 62129856946257) (lf 1597608))) (node (node (node (lf 10134560903) (lf 15033262176) (lf 10134560903) (lf 10134560903)) (lf 1482805) (lf 8255152219) (lf 69827176546398)) (node (lf 5704687645) (lf 1432179320012849198) (lf 1153045214564909264) (lf 3309875)) (node (lf 15100813469) (lf 5436383241) (lf 136355080077480) (lf 10469269532)) (node (lf 1532077) (lf 62128917192781) (lf 2056439) (lf 117659824472116))) (node (node (node (lf 92918464454791) (lf 136354877866086) (lf 92918464454791) (lf 92918464454791)) (lf 12819292327) (lf 53332555702301) (lf 17249067257)) (node (lf 14429642887) (lf 2105535) (lf 486445941139456036) (lf 3342663)) (node (lf 1859747) (lf 1695939) (lf 68726792429645) (lf 139648446742556)) (node (lf 12684992677) (lf 5839151123) (lf 16443547861) (lf 126456051843126)))) (node (node (node (node (lf 1335429) (lf 1597552) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 52232641470535) (lf 8523833435)) (node (lf 927837190414786694) (lf 9224227824150620029082) (lf 15101321435) (lf 3277079)) (node (lf 4093878299) (lf 6778691653) (lf 495453140528185382) (lf 3309923)) (node (lf 10847144907794593103878) (lf 1695823) (lf 110621361578709332567834702) (lf 1925283))) (node (node (node (lf 13221568645) (lf 139652204838996) (lf 13221568645) (lf 13221568645)) (lf 797232803100295312) (lf 9076798001593970114710) (lf 68726725247036)) (node (lf 237587) (lf 12685058221) (lf 53332690051153) (lf 3162411)) (node (lf 999903581619568790) (lf 56630687948871) (lf 8121032807) (lf 98965710602256)) (node (lf 128104447385737) (lf 13893165199) (lf 508966138500743216) (lf 15302197348))) (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 32988906012708) (lf 14967070875) (lf 141304358985967)) (node (lf 3691175955) (lf 1564855) (lf 1153045214162190496) (lf 3211583)) (node (lf 10805813393) (lf 57179973926920) (lf 876643) (lf 100066027552796)) (node (lf 1925295) (lf 62128917192721) (lf 2056419) (lf 12080472116))) (node (node (node (lf 95118293082253) (lf 1925232) (lf 95118293082253) (lf 95118293082253)) (lf 16711606453) (lf 68725718491165) (lf 17249050849)) (node (lf 270359) (lf 17248526513) (lf 130307766132901) (lf 3260747)) (node (lf 10773132750418740527108) (lf 1925339) (lf 110016824868412175078228012) (lf 12080930868)) (node (lf 15906349229) (lf 14295916691) (lf 16712130791) (lf 136351656640566)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 51682885648406) (lf 16980598971)) (node (lf 6493974569610265067656) (lf 68723570860061) (lf 140202833862863) (lf 3277089)) (node (lf 846764701413228684) (lf 97926681115943859833552900) (lf 9076870068535266394310) (lf 3342701)) (node (lf 100617059360903) (lf 6375989319) (lf 140203773452495) (lf 16644333688))) (node (node (node (lf 882795696314450053) (lf 14362173526) (lf 882795696314450053) (lf 882795696314450053)) (lf 3959873587) (lf 136904298930389) (lf 1153060609606975676)) (node (lf 5704687635) (lf 16980091053) (lf 53332622934096) (lf 3309867)) (node (lf 1318945) (lf 118211393151111) (lf 8121098345) (lf 117657408552976)) (node (lf 368675) (lf 8781650092566125265038) (lf 811091) (lf 1376368))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 34638307680279) (lf 68725987057755) (lf 9445881521099734106302)) (node (lf 5838921751) (lf 2089151) (lf 15504023779) (lf 3350935)) (node (lf 1335331) (lf 876621) (lf 1925347) (lf 123155772080156)) (node (lf 1417261) (lf 114912791199888) (lf 1728691) (lf 138550545711156))) (node (node (node (lf 918828891648401540) (lf 16913358972) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482921) (lf 53332690034775) (lf 3187075)) (node (lf 2147663880) (lf 1597507) (lf 9003074085041039229092) (lf 3227987)) (node (lf 125906229469349) (lf 6241787981) (lf 139104127393965) (lf 1597603)) (node (lf 3288719399) (lf 6241820755) (lf 17114783927) (lf 14228676692)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 1369155862660481040) (lf 122610110881991) (lf 9372081034554964132026)) (node (lf 7674638256168252833928) (lf 68723570745373) (lf 14967070935) (lf 3195173)) (node (lf 103364630364300) (lf 954875284410613892) (lf 9076870068535266164902) (lf 3309935)) (node (lf 6715398561535624495238) (lf 7449731087) (lf 1144045712696983758) (lf 17046986878))) (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (lf 12148170899) (lf 136354476007636) (lf 2089087)) (node (lf 434181) (lf 139100905906333) (lf 123710025179345) (lf 3244337)) (node (lf 6509830161) (lf 1035941177349128326) (lf 136904835899561) (lf 9664593936)) (node (lf 483363) (lf 62128917192783) (lf 2023669) (lf 100067638165556))) (node (node (node (lf 1140924423) (lf 139653278580836) (lf 1140924423) (lf 1140924423)) (lf 34088551858198) (lf 53332555767885) (lf 9408965512754617893054)) (node (lf 12282159251) (lf 17114325175) (lf 59930162520101) (lf 3342661)) (node (lf 811043) (lf 1695949) (lf 62129722662989) (lf 15771861020)) (node (lf 4094009381) (lf 5839167571) (lf 16712114389) (lf 116560447045686))) (node (node (node (lf 96216999387271) (lf 16912449648) (lf 96216999387271) (lf 96216999387271)) (lf 1531963) (lf 69825498701903) (lf 3260675)) (node (lf 14698127515) (lf 811075) (lf 9003074085041038983332) (lf 3293533)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 69826572574823) (lf 14362632278)) (node (lf 3154436111) (lf 119311307530437) (lf 2039929) (lf 15033983072))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925187) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 134154714497220) (lf 8523849851)) (node (lf 11745222791) (lf 4501284810151336230938) (lf 12913288357382577635406) (lf 3227925)) (node (lf 981886983818403986) (lf 1613893) (lf 495453140528414790) (lf 3162467)) (node (lf 56628540203047) (lf 13758931085) (lf 69826438291535) (lf 15436374118))) (node (node (node (lf 565253) (lf 14227996756) (lf 565253) (lf 565253)) (lf 97318390276241) (lf 9076798002144061571222) (lf 68727664902236)) (node (lf 12013723795) (lf 16980091067) (lf 17114587343) (lf 3260711)) (node (lf 14966546583) (lf 6912925767) (lf 7047274597) (lf 85771570872336)) (node (lf 11879653541) (lf 14027448463) (lf 508967238281003088) (lf 14228455508))) (node (node (node (lf 11208302727) (lf 15772418144) (lf 11208302727) (lf 11208302727)) (lf 4094074931) (lf 6376087635) (lf 69827176546366)) (node (lf 5704687621) (lf 1432213954964701230) (lf 1013431976446263456) (lf 3178813)) (node (lf 1319057) (lf 57179973926980) (lf 1925227) (lf 10940022812)) (node (lf 1925293) (lf 7584096337) (lf 2023651) (lf 123157382692916))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 9076653868811560468630) (lf 68725987057693) (lf 17249067233)) (node (lf 14429905047) (lf 1548465) (lf 468429893160960036) (lf 3162443)) (node (lf 1351717) (lf 1794255) (lf 68726792429613) (lf 1376291)) (node (lf 11611185293) (lf 102157552558725185994768402) (lf 16443547829) (lf 12214689846)))) (node (node (node (node (lf 1597573) (lf 16643981379) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 52232641470487) (lf 8523833403)) (node (lf 1187857) (lf 1548349) (lf 123710025162959) (lf 3244315)) (node (lf 4093911069) (lf 5704818693) (lf 128108608413863) (lf 3178861)) (node (lf 127005338443943) (lf 5436465223) (lf 110620845065368920025317422) (lf 917539))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 123709622509781) (lf 141304224768237)) (node (lf 434195) (lf 12685058205) (lf 53332690051105) (lf 3195179)) (node (lf 999903581619568782) (lf 56630687883271) (lf 66528037642341) (lf 100065222246416)) (node (lf 15637815465) (lf 16040845519) (lf 1007715) (lf 15436415078))) (node (node (node (lf 13355835527) (lf 139653010145376) (lf 13355835527) (lf 13355835527)) (lf 12148170917) (lf 16846119067) (lf 141304358953199)) (node (lf 5838659603) (lf 17114325175) (lf 1859683) (lf 3277119)) (node (lf 123705863938193) (lf 57179973910536) (lf 1007723) (lf 10469531676)) (node (lf 1532067) (lf 123709085573265) (lf 2056403) (lf 15772057652))) (node (node (node (lf 112710479126669) (lf 16643981419) (lf 112710479126669) (lf 112710479126669)) (lf 1499305) (lf 105180088500219139439820828) (lf 17249018081)) (node (lf 188425) (lf 2105521) (lf 128108474179749) (lf 3293515)) (node (lf 10773348923200854310916) (lf 1053962173398220994) (lf 139104127590605) (lf 12214255651)) (node (lf 15906218125) (lf 14698602707) (lf 16712130775) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (lf 8781505959783715618958) (lf 47834259308566) (lf 17114816731)) (node (lf 7674638247921714299016) (lf 33538661785629) (lf 15101321423) (lf 3293473)) (node (lf 87971467575436) (lf 125908377247941) (lf 9076870068535266394278) (lf 3211631)) (node (lf 127005875364007) (lf 7449731143) (lf 140203773452463) (lf 16912449571))) (node (node (node (lf 1105927) (lf 15772336214) (lf 1105927) (lf 1105927)) (lf 3691405331) (lf 123159866687700) (lf 1153060609606910140)) (node (lf 237573) (lf 16980091037) (lf 53332622934048) (lf 3326251)) (node (lf 2214830097) (lf 127007486173319) (lf 136904835916005) (lf 126453501706256)) (node (lf 483373) (lf 1712209) (lf 811059) (lf 16644374648))) (node (node (node (lf 7305658333200028598407) (lf 15301738596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239992635415) (lf 53332555816989) (lf 9445881521099733975230)) (node (lf 47832446984211) (lf 12819325111) (lf 8634112179769926238370) (lf 3178821)) (node (lf 303139) (lf 876623) (lf 2056427) (lf 125354795368476)) (node (lf 3288703013) (lf 123159329751184) (lf 9224480056518695862450) (lf 139650057355316))) (node (node (node (lf 918828892453707908) (lf 17046683755) (lf 918828892453707908) (lf 918828892453707908)) (lf 2039989) (lf 69825498701915) (lf 3195139)) (node (lf 1270064574820999186) (lf 565315) (lf 8707908163813707907236) (lf 3277139)) (node (lf 125905424130181) (lf 7315529805) (lf 1067481769849749676) (lf 14227767331)) (node (lf 4228259887) (lf 5704933445) (lf 16577781975) (lf 14362001475)))) (node (node (node (node (lf 73733) (lf 125358553464916) (lf 73733) (lf 73733)) (lf 11879702697) (lf 119311441649815) (lf 2072701)) (node (lf 1204243) (lf 11658617006051033448476) (lf 17114587355) (lf 3227941)) (node (lf 103364831715468) (lf 1026932878448541828) (lf 9076870067985174806694) (lf 3342703)) (node (lf 92919941079177) (lf 4058707078566841466894) (lf 1144045712696983726) (lf 12080971828))) (node (node (node (lf 2617434119) (lf 139652339056726) (lf 2617434119) (lf 2617434119)) (lf 12282388627) (lf 1794139) (lf 69827243663423)) (node (lf 696325) (lf 1564735) (lf 141302345490649) (lf 3260721)) (node (lf 1297089471455658000) (lf 5436399685) (lf 136355080093924) (lf 136349106503696)) (node (lf 10994736881380318609442) (lf 6510223437) (lf 2056437) (lf 12080144436))) (node (node (node (lf 73735) (lf 15435915366) (lf 73735) (lf 73735)) (lf 30239925518358) (lf 68725987057749) (lf 141304359002361)) (node (lf 14429642899) (lf 17114325167) (lf 55531981545509) (lf 3162439)) (node (lf 1351843) (lf 1679555) (lf 62129722662957) (lf 10469900316)) (node (lf 7315234853) (lf 6107603027) (lf 16980549861) (lf 117659958689846))) (node (node (node (lf 113809185431687) (lf 17046683760) (lf 113809185431687) (lf 113809185431687)) (lf 4228358203) (lf 69825364451415) (lf 3293443)) (node (lf 120409073885339) (lf 1614019) (lf 1892455) (lf 3211615)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 62129856897103) (lf 15033172003)) (node (lf 7449468967) (lf 1098997070630109380) (lf 16712130777) (lf 15301640259))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1922443c3270825 0xf7420a48898c0e 0x7940f381149117 0x189c2d883fa911b) (w 0xb2c16981d2911f 0x224e1c380749123 0x18de31d85bf0c6d 0x18ee28585b704bd)) (q (w 0x13de27b85c109f9 0x19cc33a869b02dd 0x15f432344fd800e 0x225e2f08402912b) (w 0x97244cc06301e9 0x16e420a489b8b66 0x10242e18400913b 0x10262e784028803))) (q (q (w 0x97244fc5e10c62 0x184431848a18462 0x172421548a38bc2 0x1c6c3534425884a) (w 0xb2416881d28857 0x229626885068d4f 0x229e30886630c69 0x1ba2454c14b1095)) (q (w 0x184431a48ab8e4a 0xac42f188a6915b 0x22c62ee8602915f 0x1264459c6670991) (w 0x14a42d548b58296 0xb5416687f0916f 0x22ee30386449173 0x191245ec493084d)))) (q (q (q (w 0x230620988bf8b62 0x22b2461c6070c8d 0x8940e948ad8cc2 0x8040fe825a918b) (w 0x178c2f087c283fb 0x1ad438286ee8403 0x2302463c1bf06b6 0x18d21ccc399073a)) (q (w 0x23062f1839d8562 0x1ade0df86830d6d 0x18d2464c2d50261 0x74a465c2bb0bc6) (w 0x15f432548cd8c2a 0x1e54408801a919f 0x234607c801a9023 0x1922469c0f90155))) (q (q (w 0x184c22848d58c1a 0x1ad635a81be91af 0x23260a584991191 0x9dc0ce81cb0485) (w 0x18aa46cc16104f2 0x18b246dc4670536 0x1ac04a48dd8ab6 0x23860c887a891bf)) (q (w 0x12a2471c6070c55 0x4c409583a9089a 0x12a630d85d6889b 0x11ec472c3c70971) (w 0x23a61f4840291cf 0x1c5a475c5dd0805 0x23b62c7835b1156 0x15418088e90675))))) (q (q (q (q (w 0x23c6183834691df 0x194a479c23104b5 0x7a42bc48f58c22 0x74a0f4c4f309f2) (w 0x932154c2a90572 0x16bc27242b98462 0x23e623d841291ef 0x114247dc30d07f5)) (q (w 0x16dc12d48fd81fa 0xaac15e81d291ff 0xaf634186808557 0x1a061fd85b509c5) (w 0x189a052c0a501d5 0xf1c25a46838c0e 0x240e30985d69203 0x1e82482c3010675))) (q (q (w 0x9e43d4490784f2 0x1f8c2ad87ea9213 0x242e1e384ba8fc7 0x180a486c2790339) (w 0x196c32a841d0b7e 0x17742188602921f 0x834132890c9223 0x99602a8161121e)) (q (w 0xcec1d482d50cb5 0x144c02a830104ca 0x672132c5ed0a1e 0x74a487c2070342) (w 0x58448649138c32 0x63c3d448e191c2 0x1062470c05511c2 0x24563d0890d81aa)))) (q (q (q (w 0x245e3dd832108f6 0x245a486c47b1219 0x158c314491984e2 0x238648c88e09237) (w 0x238248cc23104bd 0x9e43d348e184f2 0x17b44708911123b 0x12e2470c2650a1e)) (q (w 0x2ec3a543cd879a 0x19ec33c8006923f 0x19ee0a181308cf3 0x994490c2790f75) (w 0x83410382f29247 0x249e09e84ba924b 0x2aa494c0c111c1 0x175c00d861d089e))) (q (q (w 0x7340e5824f02f6 0x18742278132849f 0x5f400588d90bae 0x734107820d049e) (w 0x5840ce81c10396 0x189a005c5db0c3e 0x181c3da892b8ab6 0x24b622f87ad0f76)) (q (w 0x5f41b081c50c39 0x9b418e85d70f9e 0x13cc005803304c6 0x181c313855909ea) (w 0x223a005c61f02c2 0x13d427c8559060e 0x1f5c136819d049e 0xfcc30f81610016)))))) (q (q (q (q (q (w 0x3ec096400b88be 0x107420f800a849f 0xc0430184370836 0xfcc28884ab0bda) (w 0x238413c8929125a 0x176c02a850f04ca 0x9944708279125a 0x9961f784a88017)) (q (w 0x189a20dc30d0f91 0x63c0e9443786f6 0x238607d811a8953 0x1e7a494c2790f59) (w 0x242c3da492d84f2 0x24c61e387b4925f 0xd1a493c3c7124d 0x1ac40df4933878e))) (q (q (w 0x24d622f890a8d63 0xd6a49bc5af09c5 0xa8c0e946eb8dd6 0xc3429883468547) (w 0x185c24f88fc9273 0x24f62b984f49277 0x236249fc2790f71 0x1ed246cc5d704e2)) (q (w 0x30448f494191ca 0x2a60548242923f 0x74c4a1c0fb0519 0x251e031872a928b) (w 0x9dc4a4c0c10f3d 0x13d24a6c2791297 0x11741fd494f8ae2 0x19d4339800692a3)))) (q (q (q (w 0x19d607c812c8ce7 0x105a4a9c139096d 0x181c495495581aa 0x25661ee895492af) (w 0x1952489c5571225 0x584487495b8c22 0x257615f8260921f 0x257e15b81431249)) (q (w 0x180c21889170f51 0x8343d3895b0bb2 0x17b413c8271033a 0x144c287805502c2) (w 0xc1c1a4420d929a 0x35412f450f880e 0x836335820c922f 0x258620b85b904bd))) (q (q (w 0xc6c27c496381aa 0x259e0a1811e92cb 0x24724b4c2dd0cb9 0x10c4475496b929a) (w 0x25be4b5896d87d2 0x25c641e890d0fdd 0x4624b9c0551209 0x2434484497581f2)) (q (w 0x175a4bbc32112de 0x4cc07d861d0152 0x25cc1b383ad0752 0x32c15f88db0e9a) (w 0x23e420c888907b6 0x25dc3f487df08f6 0x18f44b789710c0e 0x14440b085ed0642))))) (q (q (q (q (w 0x25ac2ee8277041a 0x144603680988267 0x23be4b9843111dd 0x25c609986650fe1) (w 0x1eb2477c5dd11dd 0x258c41f49778ab6 0x46403588d092f3 0xccc4bc48d1823e)) (q (w 0x25ac0c2832111de 0x4ce09989710cca 0xc6c20048ef84e2 0x1ea423d87ba92e3) (w 0x9dc477879e92f3 0x4bc052813091df 0x1f144b187bc814b 0x61447781910266))) (q (q (w 0x4ce19982770642 0x1fba139c2730f71 0x9cc41e818512c6 0xc8419981330016) (w 0x10c4474400b841a 0x2c2ee83010676 0xf4a005c05512d6 0x4ce04d80950706)) (q (w 0x109a106c0fd0231 0xa242eb427387d2 0xa64314428b8516 0x22ac37f433b8ac6) (w 0x23be24388ab86b6 0xa8a4b5c45f0975 0x19bc42742a3855a 0x13d2156c9230016)))) (q (q (q (w 0x131a4bdc4f9070a 0x1994156497d8742 0x16d428342ad9246 0xd324bfc4171247) (w 0x15f432249818796 0x14dc26a851a9307 0x165c0e949858bda 0x26262478422930f)) (q (w 0x262e1f784890845 0x263615888750545 0xa9615282b303a5 0x1b624c7c4990cad) (w 0xeac2d146d98e4a 0x161c2c488c69323 0x26562da850a9327 0x141a4cbc4d50a2d))) (q (q (w 0x122426449998b5e 0x26762ad86289337 0x85a4cfc55b09d1 0xc8428d49a18102) (w 0x265420b49a3830a 0x26961938418932b 0x462139c42f04e5 0x15f441049a781f6)) (q (w 0xc9c20b49a9904e 0x26b6024851a9357 0xd3a4d7c4d50a3d 0xf2c1a749b1860e) (w 0x26d62fb851e9367 0x143215ec2bd000d 0x20409849b7864e 0x26ee26885089373))))))) (q (q (q (q (q (q (w 0x16b24dec57d0b51 0x181431c49bf8796 0x13404a49c18ab2 0xa9c0e949c3808e) (w 0x135428a49c5856a 0x97415f8656938f 0x195a4e4c5b30c0a 0xb6648981d305b2)) (q (w 0x196632c85c50cb5 0x5fe01781e702fd 0x5fa0f3c0311125 0x58c121417f82be) (w 0x18762ab861c8487 0x16822cec5530b39 0x154c2cf45a18aa6 0xcf6180833c8b3f))) (q (q (w 0xc7226bc30509ad 0xbfc18f431d85fe 0x6760b0819c863f 0x15da2d1c5530b45) (w 0x15442bc45778aa2 0x5f60af817c8af3 0x60a0c0c15f0301 0x17bc488418382be)) (q (w 0x2a614480a88cb7 0x15b2144c5531321 0x15242b5456d8a92 0x15a62a485688ad7) (w 0x6320c5c1590315 0x56c11c418d82b2 0xf9e17d83e68473 0xcc218ac2f70629)))) (q (q (q (w 0x55c0b6433185f2 0x16462a5859082db 0x16322c9c54b0b25 0x152c2c7458d8a96) (w 0x134e2a684d28b1f 0x253a0b7c15702dd 0x17944b248938bbe 0xe6624083989223)) (q (w 0x23424a7c54b1325 0x55c27e48d185fe 0x19fe33f800689fb 0x1a33bc677000d) (w 0x1ab40df40078cfa 0x1ab635781be8cfb 0x8e20dfc6b3037d 0x1b9c1ad42398d8a))) (q (q (w 0x1ace374835a8d5f 0xd6a362c6ed06b5 0x1bc41ad46e78dde 0x1ba637a83e686b7) (w 0xf9a376c6f707cd 0x1c2c26943e78de6 0x1bc638484d28ddf 0x134a379c70d09a5)) (q (w 0x1c8c36f44d38e0e 0x19f6391867c8dbf 0xf9a357c7230d5d 0x1c8c26943e78e46) (w 0x1a76392869c89a7 0x1ab233bc7250ced 0x1c9435946ad8e4a 0x1bc639286f08d67))))) (q (q (q (q (w 0x1a7a343c7210d0d 0x1c84352469f8e42 0x1b6e39086da8d4b 0x1ba2371c7210dc5) (w 0x1c8437746e98e42 0x1afe38d86be8ddf 0x6fa003c71b000d 0x1c6c36241bf8e36)) (q (w 0x1a2e382868a8d8b 0x1bf234bc7050d2d 0x1c1433f46f58e0a 0x1b9e38286e68cff) (w 0x1aaa369c6d50da5 0x1b5434c46ab8daa 0x1b0e36a86c28d33 0x6a1b2c3650035))) (q (q (w 0xbfc00d43038606 0x1b56404801a85ff 0x6a17ac2f50035 0xc1400d43018602) (w 0xd7e1af801a860b 0x6a1b5c36b0035 0x200400d46f78f4a 0x1c163fa801a8dfb)) (q (w 0x6a383c8150035 0x203400d47099032 0x1c363fc801a8e17 0x6a38dc7db0035) (w 0x1ff400d4721900a 0x1c963e0801a8e47 0xdba00dc7310035 0x1dd41b740198032)))) (q (q (q (w 0x3e007836e8e63 0x1cc200ac01506dd 0x59426b436f8f1a 0x2a60b180a889af) (w 0xbd236ac78b0da9 0x59418242f58ee6 0x1bce0ae86f2860b 0x1bc2269c15d09a5)) (q (w 0x57437746f182ba 0x1bde3b486f68ddf 0x1c1237ec7850df9 0x1e6438347058ef2) (w 0x1c263ce87088e0f 0x1c32385c7910e15 0x1dc438d470d8efa 0x1c863c387208e37))) (q (q (w 0x1c92391c7810e45 0x1ca400d47258eda 0x1ca60a088d08037 0x3c00a80191021) (w 0x17e428d473190e2 0x7b431a47758322 0x173c3e0c5770f4b 0x17842018401070a)) (q (w 0xc9c3e547db913e 0xf9419486788feb 0x1f2a3fcc4150832 0x21723fec7d10afa) (w 0x14bc43148018a66 0x1f0431848058a4a 0x202629a89be8f83 0x203627285af0c4d)))))) (q (q (q (q (q (w 0x233240ac3c7069d 0x206631b863503c6 0x74a466c6110cad 0x19e2468c2290446) (w 0x11dc46a4965819a 0xef41e2835a91ab 0x264e2ae85a69323 0x250a4dfc5cf0851)) (q (w 0xbcc46886150476 0x15242a585a88477 0x12741f788fc9287 0x37c05549cb8c26) (w 0x8f607c823d07e2 0x36e06d80070d19 0x15b2346c0ed04b9 0x9724e6c6e70e26))) (q (q (w 0x33606689cf846e 0xfea26dc4db0b75 0x11dc25b49d188a6 0x23324eac45313a7) (w 0x16e412e49d78be6 0x276e30a863493b3 0x275a4eec07b0261 0x277e33184a505aa)) (q (w 0x274a344c0070d11 0x178c20149d388ae 0x128c24e873093c3 0x27962be850693c7) (w 0x270432249e789a2 0x1ac04e49c18b4e 0x27ae2d9825a93d3 0x169a4f6c6631199)))) (q (q (q (w 0xb5417949ef8ab2 0x27ce07289dc93e3 0x27d603d806d0129 0x169a4fbc3c50975) (w 0x1e0a4fcc5490a96 0x27ee0ab815d09ca 0x169a4b2c0d112c9 0x156c27149fd8afa)) (q (w 0xbf43ff881313ff 0x18a44394a0185ee 0x2672501c5490a9e 0x1b1c14f4a058c0e) (w 0x1b3a504c6af140f 0x282e13f82c7037e 0xc7a506c2bf05e5 0x101c507c3870062))) (q (q (w 0x189a508c5e9023e 0x8d42dd4a138a9e 0x285e305862a942b 0xb5432e4a19852a) (w 0x37c07288109437 0x7dc0fc8646943b 0xbec17b83fa943f 0x7dc0fc864a9443)) (q (w 0x27c60a189f09447 0x1524357870f0ad5 0x289e190834c944b 0x7dc0fa89eb143d) (w 0x268616d89a093d7 0x1392514c2dd1199 0x1b0c1ad4a2b8a9a 0x7dc0fa8260945b))))) (q (q (q (q (w 0x284e2a48a12945f 0x1a02518c1d90c59 0x322519c5650626 0x10428546898d12) (w 0x28de26884e4946b 0x28e61ca839b0a0d 0x138a51ac03f1469 0xee43754a3b89a2)) (q (w 0x2c40568470947b 0x1bac36286790df6 0x29062e88634947f 0x178c1588a4384a2) (w 0x153c2a58644948b 0x21cc4578876948f 0x21f4331887e9493 0x29361be84e29497))) (q (q (w 0x28d2521c5e31485 0xfa42034a4f89a2 0x12e41c9864494a3 0x15245154a5388fa) (w 0x159c0ec86289457 0x188426e85ba94ab 0x295e49b86288c43 0xbfa52cc0a10d11)) (q (w 0xf241a74a5b8066 0x159c47b8a5494bb 0xce42fb842c91ef 0x6400a86fc94ab) (w 0x76c5184a5f801e 0x29861838a509463 0x263615887991319 0x138a52dc15f14b5)))) (q (q (q (w 0x191a531c5490a9a 0xddc4474a658c1e 0x1c4c2b44a6786e6 0x1b8c3754a698dce) (w 0x543864a6b8662 0x29b641b8019001e 0x10b2537c43d084d 0xf7c1fd4a7187d2)) (q (w 0x29d630a863894e7 0x278e50e89e30849 0xd2a53bc2d50cb1 0xdc43984a798622) (w 0x29f6190842494f7 0x296a53fc3070695 0x3c18f4a81802a 0x11f423b86e69507))) (q (q (w 0x11f423b86ea950b 0x27461ef89d0950f 0x16b2544c4a51059 0xe841e94a8b8ab6) (w 0x2a3e22f84b6951b 0x10b2548c3c90971 0x16ea549c0cb0642 0x156c3404a9584aa)) (q (w 0x18243134a9788be 0x58c481836e9533 0x67254dc3050602 0x2a7628d85150422) (w 0x135a54fc4730971 0x84c2d044d78aaa 0x2a8e4eb88f51543 0xc0a552c6071129)))))))) (q (q (q (q (q (q (q (w 0x1bc08f4aa787e2 0x2aae04080989553 0x942556c07b0129 0x168a0bfc17f0baa) (w 0x1b941984aaf874a 0x29760318a5c8dcb 0xee41a383950971 0x2ace02f80f49563)) (q (w 0x1596185856509c5 0x197255ac69f02d9 0xe1418f4ab7894a 0xd1c02f83309573) (w 0x2af61ca83469577 0xd1a55fca390971 0x2aec1a74ac1864a 0x6c602c81b09577))) (q (q (w 0x2594561c18904bd 0x2b1635a86b10cfe 0x2b1e1c9838f0a0d 0xc841a34abf957e) (w 0x26c01580989593 0x2b360ef816c9597 0x18f428a82ad0a2d 0xeac19e42ad8bd6)) (q (w 0x2b4609e8a90959f 0x26404d802b00ed 0x1de2ad85a88057 0x13da569c30d0695) (w 0x11c4d64ad58ab2 0x1eb429787b4808f 0x2b5e331895a935b 0x141a56cc0810255)))) (q (q (q (w 0x8b256dc57f064a 0x14a43da422d8416 0x2b7e29a87b495bb 0x2e28a800b0a2d) (w 0x1bda570c4d509e9 0x10a2571c0dd01c6 0xadc4534ae587d2 0x2ba610c85a895cf)) (q (w 0x17b429b84d50015 0x2bb606a841495d7 0xaf2577c5830c89 0xd6c3fc80cf01a6) (w 0xe641cf4af18dd6 0xe7e2c183230733 0x195a579ca2d0435 0x18c4d94af58cca))) (q (q (w 0x2bde03189809367 0x2be6268852309c9 0x2bee0ac815b04b5 0x2bf617d82f912a9) (w 0x175a57fc2750f45 0x181c2dd4b0189aa 0x2c1613c87a29607 0x4c2583c1390975)) (q (w 0x24ca584c659042a 0x24ce17b82f90a6a 0x131a585c17504a1 0x24cc4054b0d8292) (w 0x2c460458130961f 0x105a4bec48f12f9 0x1962589c2fb05f2 0xadc31b4b15892a))))) (q (q (q (q (w 0x2c6615b8634962f 0x2c4258dc4f1080d 0x126432c4b11892e 0x2c7e2538658963b) (w 0x202a590c5e10c71 0x18145908b239402 0x1ffc17b84e30ab2 0x2c9617d82fd0b76)) (q (w 0x1d3c59282b71645 0x3043f985330172 0x2bfc3df87d90462 0xad4319474f8ffe) (w 0x1ffe2b885df0c22 0x1fea591c69f02dd 0x1794201842f161e 0x1fdc06087f307d2))) (q (q (w 0x2bfc3df874f15fa 0x2c14407474f8fb2 0x3043f9474f8e9e 0x2bfe2f686028fb3) (w 0x2c162ec84350805 0x2bfa587c6071305 0x49432b4aff8a6e 0x108c0298426824b)) (q (w 0x17bc1f48431164b 0x2ca6072842c964f 0x13222b9c57302f9 0x13ac3014b2b828a) (w 0x227e44f84010b92 0x2a863298aa10cad 0x10b2596c13d0799 0x173c5924b2f866a)))) (q (q (q (w 0xabc08c4b318b8a 0x12642654b3382a2 0x2cde1f68402966b 0x13e259cc1ef0af1) (w 0x122446b4b3b89aa 0xe76336839c91af 0x2cf617b82f90695 0x1142573c5e115cd)) (q (w 0x196259fc48b0c2e 0x100a5a0c3a3074a 0xbec5814b4387d6 0x173c3184b0385fa) (w 0xf2c2d54b4587fe 0xbec17c8412968f 0x2d2619e842285f7 0x97a5a5c45f07f5))) (q (q (w 0xfbc2134b4d8196 0x2d462fd8266969f 0xffa4b4c5f512d1 0x19844514b538bc2) (w 0x194e248865296ab 0x279617e82f913c9 0xa325abc52d0a0d 0x9bc3d141018202)) (q (w 0x227412f428d8e9e 0x3c00c870496b3 0x2a9a5adc825002a 0x17dc21284270672) (w 0x2d760378116954f 0x105a462c21f1189 0x17c428a4b5f87ba 0xdf4220835a96c3)))))) (q (q (q (q (q (w 0xb0416188c696c7 0x22c621a88b096cb 0x62a5b3c03302f9 0x2da6283850b03fe) (w 0xd1a3bac4d50ee9 0x15841e0862706f2 0xd3407884b896d7 0x2b6e2958ada96db)) (q (w 0x29d60e982ab14e9 0x2dbe05a80c70579 0x218a46bc3ef11ad 0x9725b8c52d0a6a) (w 0x2d8a5b9c0d5113a 0x18ac3148025057a 0x181c46d4b75849a 0x2dde14c862a91b7))) (q (q (w 0x23419983b10859 0x1dd629c87748763 0x18b2591cb230d61 0xecc2d04b7983be) (w 0x2de41264b7b842a 0x10c20b4b798532 0x14225bec0d904be 0x11cc20a4b7f8afa)) (q (w 0x265e0cb89969703 0x1d9a45fc8bf0829 0x5e44494b8384ea 0x2e1e1bd8346970b) (w 0x19625c4c6c50dd9 0x2b825c5c57b08e6 0x173c2164ae18ab2 0x173c2134b8d8cba)))) (q (q (q (w 0x5740ac8b7e971f 0x181c23d864482bb 0x2e462f8865696ff 0x27ee3c1855b13f5) (w 0x24125c9c3df0b75 0x2e5e28b8b958756 0x27ea5ccc57b0b4d 0x1d9a3c1c7830a5e)) (q (w 0x245c3b749fb84de 0x245e0ad815913f6 0x1daa5cdc38109e5 0x15da5cecb830182) (w 0x27da5cfc38903de 0x173c20349f788ba 0x2e8e1d184cc9743 0x265a0aec52902b9))) (q (q (w 0x9e43b349978bf2 0x2e9e36d8a86974b 0x5765d2815d0f25 0x100a5d4c0330639) (w 0x2eae1f485e1085e 0x283a5d6c387063d 0x100c08f84010bca 0xbcc4d388c4941f)) (q (w 0x1dbc57d82bf0286 0x1d9c126828f13f6 0x5540ad80b90e8a 0x2e0c3b581570f12) (w 0x1e4c29a878e82ab 0x9bc3b74789974a 0x5641a780ef04be 0x1e3c1e3815b0ece))))) (q (q (q (q (w 0x245c3bd8a610efe 0x1e3c3cb87830bca 0x2e943c980c10eee 0x5543318b830ed6) (w 0x3cc558833082b3 0x1b1c1a3834f0dbe 0x178452882a1060e 0x1e6c338815d0c3e)) (q (w 0x1e243c783c702b2 0x1ddc05c842f0efe 0x140ad80c1049a 0x1dec0de81b502ae) (w 0x2e0c3b58ba5122e 0x1794201400582aa 0x2e0c05c876a82ab 0x9341478a0e82b3))) (q (q (w 0x1ddc3a283e90286 0x55c0ad8b9d02b2 0x1dac00289170ef6 0x11cc47240059706) (w 0x56617e86f282af 0x134a0adc2fd0ddd 0xbf4378415d85fa 0x6f61c48b38836b)) (q (w 0x2942269c6630ffd 0x149452746ef8bd2 0x2e2f6800a8de3 0xe72379c5eb15e9) (w 0x53c5ae439d8bc6 0x1d9e2a48b628e8b 0x28da291c52313cd 0x15244e6476b8a4a)))) (q (q (q (w 0x1dde2f98aa28edf 0x23da1d8c5f70761 0x12041cf477b83ae 0x8ee0a1823a873f) (w 0xf5e1ec835d07ad 0xf6628c85c70a39 0x299a28cc4691465 0xeec1cf451d88d2)) (q (w 0x8ee15b823a873f 0x18dc52185cf1635 0x1e0e15d877f8c6a 0x2ae23c4c0191501) (w 0x18dc2e784070066 0xaec4658a430f1f 0x2e7c08f47938bc2 0x18da3cdc6370f2f))) (q (q (w 0x33c20b47ff870a 0x23de19388cb87ca 0x9740c3827f1589 0x132248bc00504be) (w 0x17d451449cd8872 0x9fc140825a93cf 0x7dc47f850893f7 0x13bc18f48ff83f2)) (q (w 0x28a6193850689df 0x198c5c84a3389a2 0x215452f4a378c22 0x297e3318b16949f) (w 0x1212533c0cf0829 0x138a242c6b30dfe 0x2a062da830b0aba 0x2a8e2f983ef0859))))))) (q (q (q (q (q (q (w 0x2ac606b823704bd 0x2ae6234843707f5 0x12ea57ac1ff0b25 0x2bee23383c90276) (w 0x2c6e29a853310ad 0x1936327864d0bad 0x261a327c5970cb9 0x261e2f8851f0aa6)) (q (w 0x2bc40308027069d 0x1406a84190646 0x3c00c801a9673 0x13225aec73b002a) (w 0x197c47a4b639746 0x110c22384b49707 0x7d40ff85aa9723 0x2bbe2d88aee973b))) (q (q (w 0x263a5a9c42f16a5 0x76c3b74b9f85aa 0x1bb25d1c5a70b56 0x11fc32246ed888e) (w 0x226c3234ba58c1a 0x11fc24088c6975f 0xf3c0074bb1800a 0x19844f34bb387a2)) (q (w 0x1f042b88630976b 0x17042e98406976f 0x12e41ba84b69773 0x253e002894e9777) (w 0x1a339c0050ce5 0x1433b4007800a 0xaf600282bc8cef 0x19fa33cc0050cf1)))) (q (q (q (w 0x1435a467f800a 0x1ade00286b68d6b 0x19f2358c0050d61 0x14356467d800a) (w 0x6fe00281be8d5b 0x36a3fcc0050ff1 0x1446340db800a 0x28fe0028a3e918f)) (q (w 0x2962344c0050d11 0x145054a59800a 0x259600289649417 0x2bc2562c0051589) (w 0x145b24af1800a 0x2dd60028b7496cb 0x2c8a5b7c00516dd 0x1aa40c64005800a))) (q (q (w 0x1b1437d4b238cfe 0x1bee33f86b48d8b 0x13540c885390a2d 0x2efe1e3887a977b) (w 0x16aa5c1c5eb1705 0x543914bc1878e 0x1c8e4238019001e 0xd1a5e1c2bd06b5)) (q (w 0x23ca5e2c3b90646 0x47a5e3c1870586 0x1d42090c11d0242 0x47a5e4c0c10172) (w 0x12a25e5c1ef03da 0x1be423744a982c2 0x9427e4bcd8d5e 0x78c17944fd849a))))) (q (q (q (q (w 0xe442d341e383da 0x146a5e7c5830c8a 0x2f462fb81930672 0x2f4e23c84750dd5) (w 0x9725eac53b0f65 0x1eca5ebc23101aa 0x2ea427a4bd98456 0x14d44364ba989e6)) (q (w 0x2f761e3886c97b7 0x1452564c3071591 0x154c5efc51700aa 0x68c3d94be18aaa) (w 0x2ca25f2c51f17c7 0x241428f4b298672 0x155c2f1863297cf 0xf7447d4be98aa2))) (q (q (w 0x2fb6294886c97d7 0x2d225f7cbd90e75 0x2c9e2f78b2707d2 0x19525a4c563118d) (w 0x9825f8c6650bd6 0xf2c45b4bf38c86 0x14142d44bf58afa 0x3542ad8b590832)) (q (w 0x13d441b8875149e 0x16f42f984730c66 0x2fd443c86550cb2 0x9e43f4887117da) (w 0xbbc0d781a705ce 0x154c2ab821904de 0x2d7417185550aa2 0xd8c1b683690456)))) (q (q (q (w 0x1d72527c7b310da 0x17cc55b4bed8172 0x2fd62a98557156f 0x243a5fbc327068d) (w 0x2f54430490f84e2 0x2f844874bd5949e 0x15542a98bd50a2e 0x243e52788610bda)) (q (w 0x2925eac5f10ca9 0x7340ce822b011a 0x4c2052c2e306d2 0x52c052804d00a2) (w 0xc841ec40a588e6 0x2fe606a8b5897c3 0x6142fb883708f6 0x15542a983d90a2a))) (q (q (w 0x18c115873a97f7 0x21c45ed834d0f66 0x2fec3f4473b921e 0x1cec19085150bf2) (w 0xd8c391886d078e 0x21e42aa836d06d2 0xb8c527886117aa 0x2d625edc5570aa6)) (q (w 0x1fa441b80d5014a 0x14540c285f90bee 0x293c430855507b2 0x2965ed855305c6) (w 0x1cec43683cb17dd 0x2960528bdb8642 0x144026814b0261 0x68c5ac819d08e6)))))) (q (q (q (q (q (w 0x35417181cd030a 0xb9c128404d8fd2 0x2c8a0d1c5cb0b7a 0x2f5c05780bd0586) (w 0x742774bfb900e 0x1f3c34484070346 0x18c07a813717f6 0x16f4527880706c6)) (q (w 0xf945ac80430b92 0x10644458825082a 0x2f5443c8bef01aa 0x154c1718a4f10c2) (w 0xf5426541a38aae 0x2f641b1836909df 0x147c0d184730296 0x21843f48555009a))) (q (q (w 0x1360528553149e 0x13453685f717c9 0x154c52788610aaa 0xd8c1b4836d014a) (w 0x147c2fb843a809b 0x21842aa804d17c6 0x243c0528553149e 0x52c266404d97b6)) (q (w 0x68c5ec83d48347 0x136026836906c6 0x147c1908bdd0e75 0x21842aa85530bee) (w 0x18c443a41a3949e 0x2f7425a8b3908c6 0xf8c40385510a8e 0x21e423d80d5082a)))) (q (q (q (w 0xb8c527886117aa 0x147c2de85570aa6 0x35423d84190642 0x1c8c5f181a3106e) (w 0x21e42aa87e9009a 0xb8c527886117aa 0xda41b685570aa6 0x136052852106c6)) (q (w 0x2d7443683cb0e75 0x147c19087b30456 0xda41b680a517c6 0x17e42aa855306c6) (w 0xbbc5278861009a 0x7344c68be8809b 0x2d9c27940a590ea 0x19042dd41a389ea))) (q (q (w 0xbbe06b841485c7 0x18c21b6c5f115ad 0x1cee2a885570bc2 0x243e06a89d912a9) (w 0x25fa4ecc3e916a5 0x124432e4a4f864e 0x104a59cc5530aae 0x7842724b5387c6)) (q (w 0x17cc3294b5d83ba 0x13d2329c5530aae 0x3644ca4b678bca 0x11643134995865e) (w 0x1adc38f4bd58c12 0x2f6e2c088c697b3 0x18a25eec2790f65 0xf1c2d34be38c0e))))) (q (q (q (q (w 0x14ac5b6841897cb 0x1aa25f4c3c7064e 0x12d25f7cb690cfe 0x231a5fdc3c708f6) (w 0xcf25fec55f0aba 0xadc5f64bff809e 0x300613787e897db 0x1012601c2750f65)) (q (w 0x2092202c42f07d2 0x115425a4c058182 0x2bc14c8916980f 0x302613787b2922f) (w 0x2b362738acd09c5 0x932605c0af1785 0x161c3224c0d8466 0x9c52c4c0f88fa))) (q (q (w 0xaf436e83149823 0x124c21784c69827 0x305e23f8bc2982b 0xc3460cc45914e5) (w 0xf8c23f84129837 0x19f43874c1d864e 0x8fc06e88d28e1f 0xde425d40dd87da)) (q (w 0x12ea11fc3bf069e 0x234e1df830b149a 0x4e43ae82b71641 0x222a60fc5510aae) (w 0x17cc59c4c2181aa 0x182422086269673 0x33c06982bc9847 0x1f3c2f485d6984b)))) (q (q (q (w 0x182c1498628984f 0x1cec60287ce9853 0x21d4423866d014a 0x1cee0ec88c6814b) (w 0x14e43598a8110a9 0x6341ec86a30a42 0x154c4c18aef10c2 0x1ecc43688070a8e)) (q (w 0x2182577c5b1030a 0x2bbc43c8987134a 0x7ec021832107c6 0x2d6420c8415030a) (w 0x71c60487e901aa 0x71e2aa81d10f1a 0x71c6048b730fd1 0x9d406087ce838f))) (q (q (w 0x55442a41d18f66 0x2156303878d933a 0x1f3c14d8a0f0eb9 0x10bc42a828f04ea) (w 0x1ecc0e8882507d2 0x20dc423814b10da 0x2ce443c80a5038e 0x71c41b8847057e)) (q (w 0x8bc1188c2690ab 0xfa413980cb04ba 0x194a4c3c5550aae 0x2224329c8790cce) (w 0x71c41b80a5108e 0x76c2d340a590aa 0x7c51f48558b56 0x209460f88e495df))))))))) (q (q (q (q (q (q (q (q (w 0x21d4052886d03a2 0x2d94147891a9673 0x4d422a846305e6 0x160c1e388e5096a) (w 0x18f430386710c8a 0x12ac02688070a8e 0x21b40528b390c3e 0x30243f482bf17ba)) (q (w 0x13455b8878809b 0x20dc2a98557057e 0xb545fa404d838e 0x20dc026888910f2) (w 0x254a026cb39038e 0xca433c40a588ce 0x246e0698ab2838f 0x12ea4a9c3290699))) (q (q (w 0xec4b04ab788ba 0x18e24b0c0d5007a 0x15440e68557131a 0x21d40e888250bc2) (w 0x263621d8896839b 0x7343e78bed0c71 0x155c0e888250bc2 0x1f3a0e6c8750aa2)) (q (w 0x1ab435145519806 0x189c1ba85a690eb 0xcec5b24b398ac2 0x120423f86431672) (w 0x13440385470c0e 0x2fb65eb886d039a 0xafc43c86670cb1 0x30243f48bd717da)))) (q (q (q (w 0x11cc2a988370aa2 0x21822a8c847009a 0x261e55289870bee 0x9ca55ec3911579) (w 0x21d40c64bed81ce 0x21b43c681cc90eb 0x2fd604783d48f1b 0x11cc5f6c5fb17d9)) (q (w 0x30164128847009a 0x16ac35c8bf50435 0xd8c16186430cfa 0x21b4026854706d2) (w 0x5442638987076e 0x1e34149829b0eba 0xfa419d8c050fd2 0x181c0e88825085e))) (q (q (w 0x21b40e6804d08e6 0x300c3e78551108e 0x74642385510ca6 0xcec59c8b651801) (w 0x181c23b847d0c86 0x1343d988070a8e 0x2dd21b1c86d039a 0x151c19d8a0b015e)) (q (w 0x6240fd8479100e 0x20dc06a823104be 0x21842fa87e90be6 0x11cc15f865d0be2) (w 0x21e42a98557009a 0x73460187cf06c6 0x2de21b4c1d110da 0x1b3435986ad08c6))))) (q (q (q (q (w 0x7ec1b4860b058e 0x35423c847504be 0x17cc3f488370462 0xd8c43c865d0bea) (w 0x151c2a98557057e 0x7440268473100e 0xd8e60187cf039a 0x6140778a270a3d)) (q (w 0x1fa411888f304ba 0x21842fb83c704de 0x154c23d8aa5106e 0xd8c02687b30aaa) (w 0x21b40e68c030f9e 0x155c4b441cd83a2 0x17cc50d41d18aa6 0x7443f48bd7106e))) (q (q (w 0x1f3c1b181cd10f2 0x11cc2a985571806 0x21c44368535009a 0xf7455c404d97ba) (w 0x7463078894839b 0x9821b1c66d162d 0xc408f4369830a 0x15462d785088a8f)) (q (w 0x16aa2a9c57d1306 0x36433c45558406 0x194e0c489948aaf 0x1d760fd82030a11) (w 0x19e23c6c1e10b59 0xe442d540c7818e 0x12645da47b38736 0xaf419784168f9f)))) (q (q (q (w 0x29341fd47e9984a 0x11142dd48078626 0x20961cb88ba888b 0x20de22c86090c55) (w 0x211e15e8c1b06b5 0xb1a430c5670c51 0x9a43d0486d8d9a 0x754489894490e3)) (q (w 0x15ec4dd81870d6a 0x199c17986590416 0x544117823505aa 0x11fc3d585bb0f76) (w 0xd6c33f84750892 0x13443f4832f100e 0xe543b487b10f46 0x222c23983dd12aa))) (q (q (w 0x2732403c04d01aa 0x22560a888798cda 0x25e44a2c2d5146d 0x11cc20588950f56) (w 0x15ec10c807692d3 0x199c32c82f30f6a 0x2d945ae886080ef 0x117c495486188fe)) (q (w 0x1eec03b87ab0f6a 0x98409a82bf10c2 0x10c2d985b701ea 0xe544238b7d12c2) (w 0x1ee423983dd12aa 0x2c440387af12d2 0x1ec405d8749017e 0xfcc06a888b0f46)))))) (q (q (q (q (q (w 0x25a43dc85190bfa 0x1d2415788070f5e 0x222c05d80bf0162 0xfcc2fe887101aa) (w 0x18e4302864480ef 0x201e30586288a33 0xbca423c5a710d5 0x7642d648618432)) (q (w 0x1a0c5d1886a92d3 0x11fc1ad85490a96 0x265607d812a930f 0xaf24ddc0d510e1) (w 0x1eea50dc35b0652 0x10e415e89871166 0x17f41fc833f0652 0x2fc3d1840b07e6))) (q (q (w 0x105c1ca84730162 0x1dc4dd888b07ba 0x2ec3a487ab02a2 0x3e40bd86f6930f) (w 0xdc5be822f04a2 0x1104599835b057a 0x1ec43d1898707f6 0x105c1ca80b1017e)) (q (w 0x1e844dd888b07ba 0x2ec3a482af04d2 0x1eac03b87ad0bce 0x1ee2513c309130f) (w 0x289c1fd846910f2 0x17f43d58151130e 0x11cc1ee840b07e6 0x2ec3a489bb1116)))) (q (q (q (w 0x261e0e38bd290f3 0x8ec32c822d05e5 0xb54157866309a6 0xb1a116c04d0286) (w 0x1b34365829f0366 0x2df411dc6770cfe 0x18b42d9860b1136 0xdec11687b9039a)) (q (w 0x11ec4c3845d07f6 0x9a43d0887912f2 0x26ec445841708e6 0x2ec05f80b10e92) (w 0x1e8c3d887690f5a 0xf74205824500ee 0xa840df86c880ef 0x181c0e6835a845b))) (q (q (w 0x99a0e6c47f0902 0xbcc2e28819124a 0x1342ef866d0c6a 0x1de03b8948853f) (w 0x1b2618783231785 0x21e62a7854d0b75 0x24961c783970b4d 0x29024a4c60d06b5)) (q (w 0x15a14fc29f0bbe 0x9fc324405780f6 0x1b9c0ac49878c1e 0x26ee15b874c82b3) (w 0x289e23484590dd5 0xbca51bc2931819 0x8143584a41856e 0x95611a825504ae))))) (q (q (q (q (w 0x2cd2524ca490f99 0xca43644a4d8cce 0xdec2d646c98612 0x1dba599c99106b6) (w 0xb3c4f6476f86f6 0x19b44274b758bea 0xb3c32b4bb58cc6 0x279c3de4bdd8bea)) (q (w 0x2fd63eb86630fae 0x22424e7c0d7139d 0x1340e94891809a 0x1a9e02686a683a7) (w 0x7a2155c04d0555 0x13415141e9809a 0xa9602682a48547 0xaa24e2c04d1389))) (q (q (w 0x13416c42a9809a 0x3e026800e85b3 0x234240cc04d1031 0x13400a48d1809a) (w 0x660268018802b 0x2312541c04d1505 0x13453a48c5809a 0x2ece0268bb294eb)) (q (w 0x12a23c4c04d0f11 0x7e42c9404d809a 0x1f2a254c5a70b5a 0x28524a2c7d7128a) (w 0x3c3924a158c16 0x281e33e8a069803 0x1f52601cb650909 0x6438d4c0597ea)))) (q (q (q (w 0x543904c09801e 0xd6a606c00f0032 0x288405883130fd2 0xc4e1ee80bf07f6) (w 0x1c9a510c1430ebd 0x1ef260dc1470286 0x309e0608c1f84de 0x2df2615c0c10fad)) (q (w 0x1b241a64c2d8462 0x1b2617b80b101e6 0x1d52617c27500ed 0x281a618c1430296) (w 0xdec5a44c338c16 0x18ac31681f30c16 0x1b2261ac28f054a 0x2d2c3e8890b0962))) (q (q (w 0xf7423a80c10faa 0x6400a8c008d93 0x69c56a85a89697 0x30d20d3c219035e) (w 0x69a41bc28f106e 0xb5432c82f30af6 0xc1c1ca87d1106e 0x199c0a883fb12aa)) (q (w 0x1f543e387c90eda 0x247c61380c10f7e 0x1dc5f584730d92 0x69e1ee8c2f1856) (w 0x251202ec05d0699 0x30403b82750626 0x11cc0d3847908ea 0x1f1c44a891e8627))))))) (q (q (q (q (q (q (w 0x102c13a83fb87e6 0x30403b84730bfa 0x1d92189c1a70626 0x1b261f980bb112a) (w 0x2ba241bc2751855 0x196417985590af6 0xadc16a81430c66 0x1f2448f85df0fa2)) (q (w 0x1dc23980c104ea 0x69c18986630c22 0x1bda0d3c077106e 0x2da2189c00f0032) (w 0x16cc1264837946a 0x2ba629c8b3a95ab 0x105a59dc0c10f8d 0x139a5b4c0d90652))) (q (q (w 0xb7c5844beb89a2 0x17c416f864e9613 0x30062bd86588c9f 0x2fc07a8961147d) (w 0x1c6c0388c08984f 0x117c23484849857 0x25641ca81a70882 0x12bc22e8c26986b)) (q (w 0x25641ca80d50882 0x1f1c0a2891e92b3 0x69c3df8c3512b2 0x25643e38661139a) (w 0x102c1f98c350faa 0x1efc0d384730bfa 0x20404a4c27985e 0x16e02d80f4986f)))) (q (q (q (w 0x1ef461cc26f0f3d 0x309e6178c271877 0x309a617c26f0fc1 0x3ec0e94c278182) (w 0x47c08c806d187b 0x1f3c3d04c3f8556 0x2dd43d047cf8f72 0xb5c0e94c418f72)) (q (w 0x9bc3f842d785b6 0x309c622c7bb1887 0x309c40b8c35188f 0x312613787ba986b) (w 0x102c4ac86c9109d 0x205c0d384730bfa 0x311c6138c35110a 0x1b2613a8c1e834f))) (q (q (w 0x3084060895980ee 0x79431b41a7834e 0x25666108958984f 0x2cea610c6090895) (w 0x18242dd4b3b848a 0xc4e00a8312986b 0x74a604c0151811 0x6324d3c2ab134e)) (q (w 0x2ac44e78c4783f6 0x30941c7835a9897 0x2fc25c89d51776 0x222c17c847b01da) (w 0xf740d388f908f6 0x2fc5b482bc93ab 0x1b2457e81cd0162 0x69e0d3807707ba))))) (q (q (q (q (w 0x1f520e6c14b0fc1 0x11cc0d3827507f6 0x275403b85fd0816 0x2fc15e407792b2) (w 0xdd41a341a78162 0xfee2c2864686eb 0xca420b80390695 0x1dd41448bbc8073)) (q (w 0x30403b47758bf2 0x25660ef824c80ef 0x93e16b824f03a5 0xb124eac5850b51) (w 0x1baa57ec6ad0d9a 0x179c5854bbd8d4a 0xa3c1fc8a6310a6 0x1f342a486290c4e))) (q (q (w 0x153c2dd822f0f62 0x298e03b854d07ba 0x59c0ba8a2b10a5 0x94415d875a9457) (w 0x298c43985e30176 0xf742a785bb045e 0x1ec43e68a2b0a9a 0x9bc3f342bb80ee)) (q (w 0x15341ee85bb0462 0x1dc2a782bb0f62 0x14ec5cb851a80ef 0xf7614485168577) (w 0x80c2a7c1e1140d 0x298e0b988929457 0x3aa585c0630e7d 0xf443984045808a)))) (q (q (q (w 0x125c3984b97879e 0x313e1c084ca989b 0x198424c87c10c62 0x1944fa4c518c22) (w 0x26662be899893eb 0x2752629c57103a5 0x69c1ad49d5943e 0x315e0eb85a898ab)) (q (w 0x10624fac22713e9 0x255262cc479065a 0x61c2844c5b8642 0x15845a445098b02) (w 0x1bce16a86f29693 0x2c8a62ec2b70e95 0xc740f44c5f973a 0x318e079834e98c3))) (q (q (w 0x125624584950e61 0x2672632c0630699 0x24de2ad830d126e 0x148a633c57b07b1) (w 0x8642d64523864e 0x31ae2ca890498d3 0x31b60988b7b0cb9 0x293a637c2190b55)) (q (w 0x11644634a4f8afa 0x7ec5054c7188d2 0x2f5c63ac25f18e7 0x31e624c8b2a98ef) (w 0x31ca63dc0fd022d 0x1a945e94c7d8532 0xaee2f682ba98ff 0x3206197832d1785)))))) (q (q (q (q (q (w 0x74a633c32118cd 0x256a641c2270442 0x32162f8859705be 0x2062643c28f023d) (w 0xf241a64c89843e 0x32361448aea9917 0x302624f84a71811 0xd3a647c2ab0c69)) (q (w 0x134c4484c91877e 0x1952649c65709a7 0x1d1c4e288910b2e 0x184415a82b70eb2) (w 0x19541d788cc992b 0x2e5454e48cd8c22 0xbcc1118818972b 0x326635382f2992f))) (q (q (w 0x21ea64dc2710f41 0x1eda64ec8590a62 0x27141794c9f84ea 0xdb62cb836c9943) (w 0xdb2651c3dd0a35 0xdb64e282b51122 0x2142644cc8905e5 0x1faa652c8570a52)) (q (w 0x3043e84ca784de 0x1ed2654c0770a6a 0x3043e94cab994e 0x32a464fc94d193e) (w 0x1dc29a87b504ea 0x184c31c4c9f993e 0x319e0c28c669953 0x256a08ac1ef0229)))) (q (q (q (w 0x11cc4f341ef8b42 0x279e30a8c5292b7 0x18c40d1c5cd0345 0x32b61c087c098a7) (w 0xaac31a89e70c6d 0x7be46681ee93cf 0x224a656ccad0c61 0x2b2a449c571184e)) (q (w 0x15fc5ed4c279766 0x21c10a8be697b7 0x126c55140878116 0x2bfe2ed8afe9547) (w 0x1e0a540c5311501 0x199c5cf47838bce 0x2f9e0a28c14973f 0x2c9a4dec5291379))) (q (q (w 0x198c64a4b278862 0x279e2ef89e6992b 0x2ff25a4c5491691 0xbe46404bfd8a92) (w 0x2f6e2a58bda9903 0x23fa043c20f010d 0xc62548ff830e 0x32be1608a649897)) (q (w 0x8ea17bc2f71665 0x1e0c3c9423b84fe 0x149e2938a328f07 0xbda3c9c14113e9) (w 0xe8428a42f79286 0x28ce1e7831293eb 0x2cce2e285d104cd 0x16a2626c48d1899))))) (q (q (q (q (w 0x26e41274cb183c2 0x2f642c949b985ae 0x32d605d87489967 0x135429b85950559) (w 0x32e61e784ca996f 0x32ee0a28c4d0995 0xc72319c5c10c65 0x4142284cbd86fe)) (q (w 0x21742928868997f 0x330629687ca8a4b 0x178c15489db03a5 0x276e29987848553) (w 0x18d2402c8051949 0x1faa2e0c5cd0b82 0x14d43e84ca58a6a 0x331606984149987))) (q (q (w 0x1e9c3d586691161 0xf3c2634cc78f6e 0x332e1f688969993 0x2516239847b1289) (w 0x228a666c36d114d 0x1e962f086110f4a 0x4c2667c06b023d 0xe8c04d4cd18106)) (q (w 0x13ea669c0830262 0x33562f0856f062e 0x335e0ef81d70b59 0x147a66cc57b117d) (w 0x169a66dcaaf0742 0x5dc4884cdd8782 0x18342254cdf89aa 0x3372225c47f07c6)))) (q (q (q (w 0x33765d2835b0aba 0xa4614882970d69 0x1fe41f18a810dd5 0x2f844874297882a) (w 0xda406a8baf0af6 0xf94591436981aa 0x338666687d697c3 0x2d64633cc67117d)) (q (w 0xb0c5f04ce3921a 0x1d3c5b98b59082a 0x338a5f0c0d504a6 0x4ba671c47b01aa) (w 0xe941d18217187a 0x1062672c3d30747 0x36412f8ce78086 0x224e4498c5299d3))) (q (q (w 0x147a629c5e1191d 0x544824ceb874a 0x33be29a85a699db 0x146c28b83ab19d9) (w 0x184c203804d062e 0x17842e285cf0c2a 0x1d22676c53909aa 0x28cc03a4cf18172)) (q (w 0x18dc2b884cb023e 0x5400c82fe9467 0x33ce18d831706de 0x6467ac303080d) (w 0xdbc00a800f1506 0xd341858a1a9507 0x3bc5894a1b869e 0x15c46764b3d967a)))))))) (q (q (q (q (q (q (q (w 0xd8c0a886350f36 0x1d343f089bb19ef 0x33e62f0840b04de 0x28cc1d483af0a29) (w 0x1e6c679831b09d6 0x225c3ff843b02a2 0x17042e78613080e 0x1d2415b8b170c6a)) (q (w 0x17e467c85e10816 0xea605c8cf904f6 0x28ce31a85cf1319 0x102c13785e11376) (w 0xadc5194cf98956 0x12ac2f0840b19e2 0xea605c83a919f2 0x1f74519c26f0f4d))) (q (q (w 0xea664f83a919f3 0x2f2c0f382d7192d 0x1eaa67dc2b7023e 0x19b467ec7e104de) (w 0x9bc3a44cff8752 0x318a680c0b90e9a 0x100447283c7060e 0x102c3da843b15be)) (q (w 0x340e336826f08f6 0x225c07683db0829 0x1fac205843b11ca 0x340e23d866d1a06) (w 0x1c12682c6d70629 0x46408f806b01f2 0x33fc6818cf89a0f 0x1eda1d4c3a9193e)))) (q (q (q (w 0x340e3f68cff84de 0xdcc1a543a98752 0xea61d48c3a9a13 0xd8c31a8cfb1741) (w 0x30ee15b866d02a2 0x33ee30983eb11f9 0x1d42287c5e10a1d 0x132c1db850f112a)) (q (w 0x263440e450f8cda 0x106409a84730a1e 0x10c1ed80f5121a 0x102c5918c2d0076) (w 0x97c129874f193e 0x2f5c161823101aa 0x143e05780bd0172 0x225615b866d19ed))) (q (q (w 0x2d645f080431219 0x143a4c6c47b01aa 0x336a67bc3a909fe 0xafc1688369034a) (w 0x52c24b8c890996 0x184c20387ff1696 0x170431a85c50b9e 0x19b4100876d0c7a)) (q (w 0x2c8a1b4cc9f0f86 0x2dcc206826116d2 0x94c3a780d5121e 0x18c467687c896d3) (w 0xedc677855917fa 0x11cc23f86430996 0x327c3e182010816 0x2d646738be099b7))))) (q (q (q (q (w 0xb0466d4be181aa 0xad44e281f316d2 0x2f840a5848106d2 0x22543a580ad016e) (w 0x1d3c27f840b0cda 0x8043b687c304a6 0x20521b4c7d1193e 0x338c013801f0a42)) (q (w 0xda43e384ff131a 0x33dc3e9879f0fa2 0xea613c83698752 0x19a421a8aff0fb5) (w 0xea464d836895ff 0xda413c87aa8753 0x26325b4c36915fe 0xea45b480bd09fe))) (q (q (w 0xea448e83688753 0xb4464b43a9993e 0x1cb433582b7187e 0x1d2c4738135027a) (w 0x2bfc3e3876d0bb2 0x239a4c6cc9f0f86 0x1f1c4c688e78272 0x1f4464f87c315fe)) (q (w 0x33321b4c3a906d2 0x17843b283a98e8e 0x1e7461d87f0931b 0x17844c68ae7109e) (w 0x9ea57fc0b906d2 0x2634573884f112a 0x102c57f82530bc2 0x31e244ac0b906d2)))) (q (q (q (w 0x1d4440e84390cc2 0x327c2058895105a 0x314a330c0b906d2 0x12a244ac611190a) (w 0x105448587170ece 0x3bc0798677057a 0xc1c40a8bc50072 0x10ec44b840107b6)) (q (w 0x2f42058535078e 0x205c43f84ab015e 0x19841b484ff1106 0x12a62f08ccc8073) (w 0xe457380b90e8e 0x198664f8a328073 0x33a457fc47313d9 0x97c15f81fb1646))) (q (q (w 0x1f7406a823117ae 0x1fcc41685f10cc2 0xda427f8c9f0072 0x28fa01cc0af017a) (w 0x248401c438f871e 0x2e41d4466186d2 0x59415d87688753 0xea444a801302c2)) (q (w 0x198432f85d90816 0x321464743a98072 0x197c30887790bb2 0x327c1d4882d0ea2) (w 0xe601c80b906d2 0x33821d4c1030e49 0x327c3b6820106d2 0x69428a42018072)))))) (q (q (q (q (q (w 0xf2c02e43698a3e 0x19861f1841480bb 0xf94177489588fe 0x2da60a08c3e85df) (w 0x2eec25c89d31479 0xdfc1d28014947b 0x2b9c05c875e978b 0xadc05c87649877)) (q (w 0x314e05c8746987f 0x175a642c3e306b5 0x5941b78c8f87d6 0x5467a4c9b82c6) (w 0x33cc1b78019001e 0x2c6266dc5e10ade 0x17fc4754ce18bc2 0x18c64545ff8b92))) (q (q (w 0x339e2e783fe91d7 0x2c52676c0b90ea9 0x4dc44c4cf585a6 0x342e591825e99ef) (w 0xc1c27185b709a2 0x2dc0568961080e 0x1bea686c0d501ea 0x2e2c4bf46fb846a)) (q (w 0x33c65738cf09717 0x34464578d0f8f3e 0x147a67ac59b19e9 0x344e2cc8199066e) (w 0x1724293857b15ad 0x1f4256bc5e1080e 0x26aa68ac75f0172 0x101c4c6875907b6)))) (q (q (q (w 0x345e06a85e10172 0x23dc56d83e31785 0x194c27180291356 0x33343e584d10ed6) (w 0x345c3e48a490eda 0x94c06a874f1a2a 0x1564573863d0c3e 0x1f041c28371115e)) (q (w 0x29265aa85e10c22 0x9bc68ac0b90e99 0x9bc3de8a4915ce 0x2012524c8af1492) (w 0x178452489db199a 0x6140d8834a900b 0x13ac2788327118a 0x26343ac825f060e))) (q (q (w 0x8c405c84070e8e 0x25fa0d8c0d50bc2 0x1fd432c84eb8af6 0x1db466688910f96) (w 0x18f42f080d50362 0x6c64578ae70f4a 0x18f40d88d1517e9 0x6c65ba88af15ce)) (q (w 0x2dc42f88c9b1999 0x336c1f5848b0362 0x22b415388050ade 0x6c62f0861116aa) (w 0x1db2402c2750fad 0x22bc67a89c518a6 0x22b62f088ad15ce 0x322405c81510ec9))))) (q (q (q (q (w 0x25fc15f8c00931b 0x225a524c0d5121e 0xba42664bf58b9e 0x17845fa8635195a) (w 0x314e04b872a9803 0x32262f08bf51959 0x10d42f0889f1609 0x33cc66d8b44913f)) (q (w 0x14ac3d74b058bc2 0x13c0984b458f6a 0x29242398418995b 0xb0435a4a4981aa) (w 0x33d6122820099b7 0x231a68bc2010f5d 0x21c43cf4d1983fe 0x346e23284ba90e3))) (q (q (w 0x4e43a34d1d877e 0x2640f5802a9a3f 0x333456b87ae8057 0x1eb43b487bb1122) (w 0x7b42bb83850bc2 0x1cac4688aaa83d7 0xa9c4e287490276 0x2aae09a8769056e)) (q (w 0x234404081470131 0xf3415389c50e56 0xe0423d87690f6a 0x7ac0f685770712) (w 0x15dc1c083891556 0x66448241eb83da 0x1ebc2a285170a2a 0x1da43da8983138a)))) (q (q (q (w 0x11ec322857b0816 0x17142e686050f76 0x17840f588a30c62 0x260c68b41998bfa) (w 0x18143dd847b0f6a 0x17841ae87c10c22 0x2c7a0ccc1990562 0x229a0f5c2d30b36)) (q (w 0x34343d042d38bc2 0x1e0c3a482690272 0x260c10187af0402 0x173c30286490c8a) (w 0x178431b86350ab2 0x26b43da87ad0f46 0x102c16989790f76 0x78e0f1857685a7))) (q (q (w 0x13f20ccc19905a5 0x15ec12680b318ae 0x310432c82310ca6 0x228c2ac88e508e6) (w 0x1d243cf87af15ba 0xadc15884d306da 0x1e8c3b487b50f76 0xb4e14784d90c3e)) (q (w 0xadc64a85f10eb1 0xf361588c5c86db 0xaa169c2d30331 0x228c2b781eb07a6) (w 0x4ec39588d10102 0xadc15389c50e92 0x4d40cc87690f76 0x229c3dd402b85a6))))))) (q (q (q (q (q (q (w 0xf1c4d8413b8bc2 0xae015813a83d7 0x1ed415b88e70e91 0x260c14282c48277) (w 0x16c444342d3919e 0x4ec01545779306 0xac23d89408277 0x16b435388608057)) (q (w 0xf1c31b85590ae2 0x339c31a459b8a6a 0x1da42cd48618bc2 0x864506459b826a) (w 0x6642cd87b491cf 0x228a015c02b0276 0x17843bf413b93de 0xae01587aa8333))) (q (q (w 0x47a2cdc3c51a35 0x11c20bfca1102fe 0x1e5c59044718d8a 0x1dfe52388768d8b) (w 0xb4a4a0c3e5082d 0xb4e2a988cf03f6 0x163e32282030b1d 0x2bb2506c6790d25)) (q (w 0x9a44f087a107b6 0x25e45f487af0402 0xac33187b50816 0x12ac20585fd0876) (w 0x16d441b84188057 0x257241bc887064e 0x115c4c8495d830a 0x1baa22bc4b9096e)))) (q (q (q (w 0x16c41f186a5181e 0x20de5238887106e 0x155a14bc323052d 0xec33c40d781ae) (w 0x35c12f80b31436 0x11d423c8d1d17a6 0x211a061c0c30462 0x29da2abc5490a96)) (q (w 0x8c18a48478cc6 0x97a011c34d068e 0x8c208832715ea 0x1acc36d87171746) (w 0x11d423c847b17a6 0x1b6c5e94887878e 0x27861a383790046 0x12ea232c4651745))) (q (q (w 0x35c4a049e193c2 0xc441858bd30cf2 0x194e1938653068e 0x221a4a0c5cd0a3d) (w 0x94c3a780c31a3a 0x23941e385570462 0x169c2bd88468187 0x12ec061847106fa)) (q (w 0x2394239847908ea 0x94c3a78c9f0c3e 0x30e61d83c70aae 0x1d64443c3271491) (w 0x30c09c866315ce 0x11c2061c2450402 0xaf2508c5a706fa 0x106250dc0bd015e))))) (q (q (q (q (w 0x1f32523c4b90686 0x2f4c5234aab84ea 0x7c05686791a3a 0x23dc13a8944948f) (w 0x2aac523868905de 0x327c07a801f12c2 0x251606a82530e9e 0x1a8c35980271921)) (q (w 0xc8c591818d00c2 0x10c129874f064e 0xbcc1158726804f 0xf3416a866315ce) (w 0x251409a8139027a 0x2782061c02b0186 0xc9c129874f0ca6 0x278650884ba928b))) (q (q (w 0x12dc5dd83e3071d 0x1dfc20c84150972 0x1d9c28084e2871f 0x12ec4f084fd06f2) (w 0xb1c1e281b704fe 0x7ec36686eb1496 0x19dc33c82bd05e6 0x2bc462825f057e)) (q (w 0x3ec434823117ae 0x50c08c82010fae 0x291c3b282b704ea 0x11e423a88770f3a) (w 0x258400f838f08f6 0x327c30f80d501ea 0x30c129874f0056 0x7ec1f18026871f)))) (q (q (q (w 0x2d641778419082a 0x3540618b730efe 0x2541c18ce4804f 0x1e4c03d81850136) (w 0x1c2412f82bf00ca 0x8ac667823117ae 0x1d0c40282b712ea 0x9c23d879d0eca)) (q (w 0x4d406a8139027a 0x30c01584ab071e 0x16d42068506804f 0x307c4728c3a8187) (w 0x21fa1c7c0270056 0xe3c5dd8027106e 0x2e94359450185f6 0x310c169857d0d9a))) (q (q (w 0x12e45dd8501077a 0x9c01582fb0efe 0x9bc01542d3871e 0xef601387e5071f) (w 0x1faa169c2d30402 0x11c2280c66312b6 0x166c23a84790172 0x11d423c84bb13c2)) (q (w 0x2f405787e88eff 0x11d44c8877e8f27 0x1f9a3bfc0c30f26 0xbf4283479396ea) (w 0x15ec3c9877f05f2 0x327c30f8501108e 0x30146218473004e 0x11cc013802b0c3e)))))) (q (q (q (q (q (w 0x8041de82d308f6 0x2702169c02b04ea 0x1fac10087e50afa 0x1ec04d83b704ea) (w 0x1fc438d847b00ca 0x2b9c66789750456 0x17843a689bb0e5e 0x4e409a80270056)) (q (w 0x9e1c782d3027a 0x14d443f42d38a5a 0xbf605c875885f3 0x2b9c6608c3b0a52) (w 0x21a21c7c201004e 0xb4c3f287cb0a1e 0xb4e10085fd071e 0x13ca013cb71004d))) (q (q (w 0xf4c1c7c38106fe 0xb4c13a802a877b 0x140613a820085a7 0x8023bfc5350ebd) (w 0xac169802704d6 0x1eea015c7ab004f 0x1ed43d68d110a46 0x187c52487ce84d7)) (q (w 0x156467742d38cda 0x132c26783b71126 0x15f42398a290296 0x9ac16987bb0aee) (w 0x1ebc3da83270cda 0x17f42a18adf0bc2 0x66413542d38056 0x19b43d782d30562)))) (q (q (q (w 0xfac49d426b8056 0x1e4e071826685a7 0x1f3e3ce8c3f1319 0x1db23fac7f51491) (w 0x2b9c676483784ea 0x75c4de4847804e 0x256e0308a789127 0x2636069832f0831)) (q (w 0x2fba4c8c3e514cd 0x202a4ddc32711ee 0xcbc4bf49e593ca 0x22b40d84a1181a6) (w 0x25fc12c850c8363 0x140c20682e284b3 0x213c2be8259117e 0x2f5c118825f108e))) (q (q (w 0x2124617802701aa 0x9d43e34259804e 0x966296802704b2 0x2f5c52482bf0f9d) (w 0x9c5da81b085c7 0x17845da82e31886 0x25fa171c259004e 0x2f5c206c9a50c86)) (q (w 0xd323e7c32701aa 0x1acc33b83c100c2 0x191c0fd818b0d46 0x28a428685af0a9a) (w 0x15f41cf8a11174a 0xb8c4f287cf194e 0x20120c5c32711ee 0x9640138bb50362))))) (q (q (q (q (w 0x243a013c26b0316 0x1b240d8c0d5081a 0x9ac013818b064e 0x2e41b6402796e2) (w 0x178445788a70f96 0x17f4287418b804e 0x96413787e484b3 0x96413a87ca84b3)) (q (w 0x9c135818b10d2 0x9c280802a804f 0x14544b985168057 0x96614b84188317) (w 0xe72013c201004d 0x19b41588a450f1e 0x9ae01580270bc2 0x33ba0cdc19b0f25))) (q (q (w 0xac40cc4297876e 0x9ac01580270cda 0x1eea015c7b7004f 0x1ebc4bc87b50aee) (w 0x33c40ccc40b0f56 0x2c5c0a1879684d7 0x9ac3cf42e3856e 0xdb633487b684d7)) (q (w 0x9c3db84351801 0x1edc2ff8cc6881b 0x15040138c9f0956 0x15ec061426b84d6) (w 0x10642398b831356 0xc9c0cc87a101aa 0x9ac5a2802b04da 0xdb420680c38f5e)))) (q (q (q (w 0x802061c0270186 0xae061802b04ee 0x30e30782c10c91 0x84428983ab0b41) (w 0x19642e78b33085a 0x2a5a0ccc5f50cae 0x280a135c531061a 0x155a136c2f3051e)) (q (w 0x18aa1b6c86b078e 0x9bc3d8440d88be 0x10bc21145018fce 0x170c211450f87d2) (w 0x15342a58b568a27 0x10b41f4843c8a9b 0x2f433c4557884a 0x17fe24684c68b87))) (q (q (w 0x672364c4971991 0x1e3e28b851500aa 0x1e4e1b0836707a9 0x1e5e2648149098a) (w 0x1f3e07a8a930699 0x17f40a289cb1399 0x9bc3d447e799f6 0x1f12456c7df108f)) (q (w 0x22be3f387530172 0x22bc01385fd1399 0x22be309839d0296 0x230646080b90f85) (w 0x1d424b9c5f3173d 0x1f9c457842f1182 0x78a3f3c7970c26 0x18da460c14b059a)))))))))) (q (q (q (q (q (q (w 0xd8446089cd856a 0x23042ef8bb69183 0x414309836103a6 0x2d42460c8af11ae) (w 0x23040b18161059a 0x10e2457c8af01ce 0x23061f985fd01ce 0x132c098808107a9)) (q (w 0x230416d83670296 0xd843cb87e7115e 0x58c0b285d685b7 0x2044688ca0915f) (w 0xb34073813107aa 0x235c1b08367020a 0x416244866d0996 0x10cc08282db0f29))) (q (q (w 0x52c33684890f2e 0x1f0c64f87c4820b 0x230601387a685b7 0x122c5ee4a47993e) (w 0x299e03187329497 0x29e60138c9f0e09 0x211a549ca470f51 0x9c467f4105820a)) (q (w 0x211c1378a46908f 0x9c4234105820a 0x2eac3d448479466 0x211e13788470f4e) (w 0x1ea2523c3ab042d 0x9bc4238a97993e 0x9a448f88469557 0xadc0a8879a95af)))) (q (q (q (w 0xa7a3cdc66d15ae 0x4141b782d701ce 0x15c42b781511556 0x41633682b706c6) (w 0x132c1d080e70859 0x18d42e78105091e 0x17ec33682b702a2 0x9a448f85df1556)) (q (w 0x1e7a082c8470f36 0x1e9a14fc26f04d2 0x327c3bc42d7952e 0xe8400a833c8f37) (w 0xdbc17f89d8908f 0x2ecc5ad80150032 0x12243cb4aab87a2 0x144e2de85128f2f))) (q (q (w 0x192a4dfc5c5137d 0xf4a56bc47d0b06 0x2c5e32e8add874a 0x2d8258fc52b17ed) (w 0xbfa599c5950666 0x13f25a8c0e901c2 0x3d25abc5630ab6 0xcbc4b14b61803e)) (q (w 0x1104477432f8312 0x185415381009707 0x2ece67983fe8203 0x110c0ad8a950829) (w 0x160c1018b490d62 0x22ec44489830186 0x97254ac5630c0e 0x1ad411a8a15081e))))) (q (q (q (q (w 0x1b9c1fd8aa502b6 0x12042208b650dd6 0x158c1be8607152a 0xec01e850a881f) (w 0x108a378c6f101ea 0x1bda50ac3010606 0x1bbc3824a9584f2 0x296407a4bb588be)) (q (w 0x1bc42738311068a 0x189a5dbc53309a2 0x1f725eec62d1866 0x1f9a5f7c7df193e) (w 0x1c542b647e7891a 0xf144c9456d8d6e 0x1c5623d8576878b 0x2d224c9c53709f1))) (q (q (w 0x169a5fbc60b0c12 0x9c40e4c0597b6 0x59428d4c1f993e 0x126c5a54c3382c2) (w 0x9c16d4c3b8942 0x5844da42db8f8a 0x14f437b49b582ca 0x58464689848a7b)) (q (w 0x197c0f74c3f8392 0x178445741ef8bd6 0x14e437b465f87d2 0xf8c22084129883) (w 0xdd61bc83749887 0x120a32fc6110cbd 0x185c64d48ab9156 0x5940af8b6698af)))) (q (q (q (w 0x3176183840096cf 0x197a560cac71581 0xfbc1b7465f8be6 0x2b1e1ca88c686df) (w 0x17cc1d683b31719 0x2d406343b38262 0x624195850c818f 0x32361d0833c971b)) (q (w 0x25ee0b2815f12f5 0x15e2648c53d0f29 0x2a6a64ac4f512f6 0x5c28f833306de) (w 0x5940b08013001a 0x2c326865a86df 0xfa42ee816502c6 0x5940058c330512))) (q (q (w 0x1bda005c5ed0392 0x27bc27d464d84de 0x5c006864c93df 0xc8c20c4a9b8026) (w 0x328654d871a9937 0x329e009800d002e 0x331e3c5877304b1 0x1da2664c02b0f35)) (q (w 0x33b63ca8ce584f2 0x29e401582bb0f29 0x584009800d002e 0x1e6215dc40b02ca) (w 0xc443c382bb13fe 0x331c2da8705064e 0x14c420a888b0832 0x4c006801709b2)))))) (w 0x261465b89048577 0x222e0b08013187e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,1805979735667294212),(5,75264192600710593075503201),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(17,97926828761958442332684358),(19,139102516093015),(21,1139536064345866327),(28,1139537711398051893),(34,963870385950048393),(35,9076843046387410083975),(38,1040433780048076967),(43,7305658333200229924999),(45,17593662578695),(46,508963937195270151),(59,66527433515093),(67,9076838540038198648975),(82,68725987065885),(84,100067639189659),(97,69825297080375),(99,1787975785739886598),(102,4161200147),(107,14647106643980540108804),(109,25994340335139282386731012),(110,117110270566547),(128,1139515171880190099),(130,16980385975),(138,8744603462786767626394),(144,122608164249740),(146,77380661420849020724797591),(153,67707446749699107198189704),(157,633902378470126963505691951184),(170,125908578640082),(171,122603130593312),(172,262474119626695511910847709250),(173,218259904036963),(174,213861857525859),(182,1315079681447600132),(183,1315106069726666756),(190,810742502202318980),(191,604183655802143359661023428765),(192,1026919682362613892),(193,1026919682631049348),(197,74357719601440902302318798),(198,1324114368627269638),(204,77380661294731186580938902),(205,9076838520244908998791),(206,819750800968704134),(209,621519652904165554189638140072),(211,224855832674310),(216,4685941425714160517175),(218,216060880781411),(222,16913375373),(223,1806001728584532012),(227,14647106646730057334788),(230,100066363441206),(232,572019281995743291),(233,102266259734690),(241,9445800444208994566304),(243,108313439240333),(244,76171329691790631067287748),(245,887271255979073544),(247,9408979025202230313134),(254,30239925592079),(256,139103724535895),(262,120409141018781),(278,37480611392548597035008028),(284,14905230450026009223186),(285,2555747037188128539523617407418372),(286,118209647976595),(287,468427692728123400),(289,837769598330101906),(295,549700692219197857197966205078),(298,8032106581893267862889342724923406),(300,279806489139381418887819214852),(306,74357940935341591244529842),(309,563012082607071317),(310,9445867977310804901995),(313,9076811516241478590614),(324,139654017376430),(325,9076897086833086128283),(326,67),(328,14905446626656480772125),(331,941318850158116972),(335,1499188),(337,103915996954786),(338,103915527094429),(340,9445872475962495828130),(341,1139514621251829917),(342,9408961004756541432034),(348,32989040255012),(349,6014147530318852841494),(350,1842008532686258180),(361,140202431127709),(363,14363033768),(364,77380661402821424854696098),(365,1139528365549494324),(369,140754468765853),(375,51682885427219),(378,80273342496835),(379,1010193228048634083570570797104),(380,139646433435753),(381,6308945987),(382,126454307012661),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(393,119860593524904),(394,11953940565911115702276),(398,116561924366468),(399,125358017388676),(407,56630687752199),(408,12027736550504854511622),(413,563017031214342189),(414,126457663250566),(429,15053020595190753755202),(431,923326993851793540),(433,139104060448925),(434,932334193106534532),(436,9076870067985174806697),(437,986377388634980484),(438,7181500513),(439,626472017819391810482799739043),(442,57180846399558),(455,9003056068993060839629),(460,38387453479846891496267846),(462,139104999973045),(463,69826572378191),(465,34730280319139297086324912641604296846),(468,8080484637438855118900),(472,571993285661066193087746924678),(473,77077212323189069018562710),(478,73753035317191155404906702),(482,4169459613798752854093),(486,139100904914972),(491,15034097808),(492,1071984270166769830),(494,628947897455209185316324098214),(499,14351972260597132320786),(509,572024230469156911),(512,14497259716),(514,1099002018566676676),(516,138005085618389),(518,563017030140862524),(519,21104030014093391959391525982865735735),(525,1026919676791791668),(530,999917878962077846),(533,3285287),(539,563017029805252677),(546,441403896880578610),(549,572007736318550042),(550,628941247698974383220416757902),(555,1010193228122421062063626649629),(562,1382800028217741459219400744079670565042405405),(568,2515281262251981731506388558430236),(578,311992929976338370547801489474),(586,9408956494009484279928),(596,1148557008704282786),(617,1148557008569884834),(619,15436906723),(621,4501496501875354673202),(629,8818012098225100079126),(631,77379554490081817144852624),(635,1062977070777794724),(638,247607957346947703477347958790),(640,876598),(644,4169432591651031146543),(647,9076811516241478590662),(648,62870636653085369849487502),(649,1103503968993730758),(652,76473561164686140237529182),(654,68725181653069),(657,572019281996062807),(658,9371981942711529709673),(659,60480052568151),(670,9187528013324414402692),(675,887312491423703173),(678,66527634972742),(679,32947139568993738032529436),(680,554003234286264358),(681,4685981958661636603942),(682,4169432579004298559535),(683,74962477623119650682880150),(690,563007134804754509),(692,13429734148748914294828),(693,13429788193594314162220),(694,307042076882518952194490089516),(697,71637304344289428509073540),(699,572019281996005463),(700,138554371571884),(710,13503584177088541540430),(711,906210496653181138927253831743),(712,13503584177088541343790),(713,13503584176538181550126),(717,508960089374457885),(718,139654017630414),(719,139654017630382),(720,131407076245678),(721,139654017433774),(736,140754468757692),(737,1787965339506720774),(767,1013430327178821792),(782,1144052860663316666),(784,37782953708079925550268453),(793,9445872513899808186556),(795,140754468831420),(797,3837386676579804168214),(806,100615112933508),(807,1148555359436914863),(809,17614380569795092138529380177107501111),(812,1153061708313116862),(813,1153058409375523029),(815,1148557007630540963),(816,51683154124822),(825,1751936540138848260),(826,8191210140627708854419),(827,1769950938648330244),(828,1787965337157812228),(829,999903581418209422),(830,1751958533056086060),(831,1823994134176776196),(832,3984965149814021595204),(833,69827377856604),(835,3252501),(836,25389877416327517323706372),(837,3318037),(838,34088551858209),(843,3318049),(844,3350817),(846,3219749),(847,3252517),(850,3252519),(851,12819202210),(853,3350823),(854,1769972931565568044),(855,14352044320389790793794),(856,1783483730447679532),(857,14499618272979467206722),(858,1819512527466643500),(859,1842030525603495980),(863,3285297),(865,3350833),(866,76473782489599975722582173),(868,1013428677307007121),(873,3350847),(874,80273342496875),(876,3219781),(877,3252549),(879,3187015),(881,3252551),(882,15053002578593220976646),(883,14942340130748496445506),(884,14647120165776485146642),(885,14610298737421724516418),(886,14757823148216879308818),(887,118211795779765),(888,36573843430036157654892551),(889,140204511797470),(890,3318109),(891,92368775725188),(893,2150098842696874529921138170052612),(894,1026900988382969956),(898,954843394345042004),(899,1134987379439861884),(900,1143994578694602878),(901,80273342496880),(902,963850593599782998),(903,1643872141999194156),(906,572019281996030039),(909,819735405523927094),(912,1035908187637710950),(913,1008926177124515936),(914,810728206269186100),(916,7268863930842488119430),(920,1117012568181407864),(925,2150158270771006118243477641109550),(930,1013422626637562001),(935,1491011),(942,468430992672546863),(947,15053034108739421585474),(949,544994935452770340),(951,307042076661112988413951754284),(954,9371986446864738533545),(955,77380661434351023514378446),(957,563007134804353069),(959,85770027999260),(961,1153060607123431581),(964,981897982156251301),(966,4169432579004164341805),(967,609138438975003871658447847592),(969,14698553488),(971,1153045214363582679),(973,14228414551),(978,1153061709319676077),(985,508963938873499696),(992,9445872513900345065676),(999,609133602644441471966393925640),(1004,14227628085),(1005,1153060608130351317),(1009,1026920778988101686),(1011,9445872500154771120212),(1012,123616465476733269268643844),(1018,5192928277474739096609399801045044),(1020,14647138180723541983236),(1022,1035926878865449012),(1023,1153060606586691772),(1024,1144039658134380649),(1026,139649319157812),(1027,68726724984891),(1028,544997684566949905),(1030,4612172464368527310884),(1032,1116972980930379896),(1034,508963939007627272),(1036,77380587606819239265419426),(1042,572025878461669447),(1051,11342733364),(1059,1035947775090065607),(1066,508967238012370989),(1072,9445872495206566756540),(1078,1765480327390117934),(1080,11274731572),(1082,32040297616812779986280454),(1084,7181320242),(1091,9445881440825787473975),(1092,69827377741886),(1093,9187519006129723301985),(1094,779213455983091866),(1095,563009333223923780),(1096,140200551743650),(1097,38387859393796452441759781),(1098,69825095983126),(1099,139102718173394),(1100,2147663889),(1101,67624126308374),(1102,51682885394454),(1103,9445872513349582594261),(1104,34088551882774),(1105,1153061709319864533),(1106,495453140528439366),(1107,140204713083068),(1108,136350247354464),(1109,262472306053458114634320543810),(1110,14362001462),(1111,1126035163149123747),(1112,9445854497302006997205),(1113,1148541614937538720),(1114,17114603736),(1115,4464621033075656753200),(1116,12818825270),(1117,69827377872990),(1118,9076811512942943682710),(1119,572017632124526614),(1120,1139503072822354004),(1121,69827377872958),(1122,102266461036706),(1123,262470492037476332793191841836),(1124,140202833264782),(1125,5839044627),(1126,9445881522749001294014),(1127,572019281996005438),(1128,102266460979345),(1129,3837377684776531107872),(1130,69825498669118),(1131,1139534415481462938),(1132,5071218969410422660700352806011014),(1133,572025878662783005),(1134,563012082607030332),(1135,53198639728292136364343429),(1136,846779545021554828),(1137,69827377725500),(1138,62128917299232),(1139,1153024869437792305),(1140,134154915864789),(1141,57181114777617),(1142,2271904730338006202848682145497134),(1143,311992929939422362203222278210),(1144,108308875313222),(1145,34088551882790),(1146,9445881522749001547998),(1147,6912925715),(1148,572010484829143110),(1149,55531511914578),(1150,1126021967331868829),(1151,468430989786751023),(1152,62128917299292),(1153,76473634987712128990462130),(1154,117661570228358),(1155,16711598134),(1156,16711860310),(1157,62128917282848),(1158,572010484829044791),(1159,47833453936695),(1160,8560320698775009263749),(1161,1148555905367113890),(1162,819747497467109446),(1163,20771337624592895210749405848603377668),(1164,30240126844950),(1165,5838733319),(1166,16711843924),(1167,12080873557),(1168,17047691390),(1169,495453140528291910),(1170,508966138500735047),(1171,62128917282833),(1172,16711975012),(1173,563017031214735452),(1174,16711581748),(1175,92365487046688),(1176,11275083857),(1177,66528037576771),(1178,563012082338537504),(1179,4612194982366664106044),(1180,508962288934977606),(1181,140202431103133),(1182,73753035317191154129543332),(1183,16913473660),(1184,9261373541367915528358),(1185,62129588469808),(1186,17614380569793883138886758806808092704),(1187,11275468809),(1188,123315119627687931564097602),(1189,16711483477),(1190,2039893),(1191,314470321470415540720478142508),(1192,436895898602676292),(1193,468422195371114503),(1194,47834259308599),(1195,572025879736918108),(1196,490925348289396781),(1197,57181383213061),(1198,105014568083478),(1199,1153060604573180061),(1200,47832446869511),(1201,47833453879334),(1202,1787965339640979460),(1203,12617752716),(1204,4169450606598088532013),(1205,563003285440167968),(1206,16711868629),(1207,2040023),(1208,125908578640005),(1209,140204511600855),(1210,103364831715475),(1211,1026913082406740077),(1212,1144031964371361887),(1213,1099005867796832419),(1214,8302007728900203405472),(1215,4058752127208035762198),(1216,508963937195270152),(1217,572024230469492830),(1218,1121523316177813670),(1219,69825297096763),(1220,74357239914028594649227462),(1221,9076811514592278274246),(1222,56631157776391),(1223,9445881521099733999806),(1224,6308945939),(1225,75264635322576059558822052),(1226,7010605009111415439502),(1227,8781695141208258961583),(1228,4686026999605779816518),(1229,9445746396066469306528),(1230,563017031214735420),(1231,4612194982366663966756),(1232,8781474434586324025489),(1233,9076843046387409543207),(1234,56631157776406),(1235,9334836222201068519581),(1236,1035944471051493460),(1237,56630687973398),(1238,125355600846953),(1239,9076870067985376133286),(1240,108308875313160),(1241,62129386848273),(1242,1071983719337214115),(1243,495453140528324646),(1244,549700692145365843807141281937),(1245,257522661627167861782427516932),(1246,4686017992406793510960),(1247,1130522268155822230),(1248,5132053801287243386682336797769808),(1249,6494006103054195196039),(1250,139100905914530),(1251,9076870068535266418886),(1252,77380661402821421431185430),(1253,139102919516317),(1254,140754468831405),(1255,47832917008403),(1256,53332421550148),(1257,572010485097168925),(1258,4686022496006420889647),(1259,9445881522747390746814),(1260,1139534415213011140),(1261,125355265302633),(1262,8191210140627239051399),(1263,17114833111),(1264,11327897831160070422053914632159843276525064683548),(1265,74961370777932934717407352),(1266,69825968529475),(1267,9445872502350774812829),(1268,62870636594536924620849285),(1269,69822679752751),(1270,1148557009710989502),(1271,4949474988140540958164944306372688),(1272,1153061704957296797),(1273,8191322747111268819079),(1274,74357719601440902302277839),(1275,508960089911697440),(1276,62129588469840),(1277,33539064520742),(1278,4685981960860727042128),(1280,1135032458007085123),(1281,16912310332),(1282,572025879736918076),(1283,32038784983802034472189980),(1284,17614096554156082120650568836170743836),(1285,4649056922774018572332),(1286,1301576577401798660),(1287,7969952822024494907549),(1288,495453140528324615),(1289,8389484636),(1290,609133602681357510002217107588),(1291,68725651243067),(1292,68725651234845),(1293,224854557499398),(1294,1117010915222388856),(1295,69827176046639),(1296,10805444636),(1297,69825296998447),(1298,307042983687519092713074475052),(1299,119688268305299409180672066),(1300,495453140528414807),(1301,274855635860932423614562992156),(1302,11252991316006586122306),(1303,30239858483222),(1304,68725651152941),(1305,14228578388),(1306,468430992672219143),(1307,68723436593188),(1308,468430992672809039),(1309,486445941273698372),(1310,980486898419940586668159139869),(1311,2515281262251981704483690610999300),(1312,9445872480910432272541),(1313,1153060605445709988),(1314,140754468380836),(1315,62569253824979094161637518),(1316,77380660763244850986926135),(1317,9445881521098324664503),(1318,140202833739936),(1319,4685981958661636546582),(1320,134154848739524),(1321,572024229395554336),(1322,8523395679382683172999),(1323,4612172464368527114300),(1324,25389877416327517659250692),(1325,108312969494662),(1326,57181114761233),(1327,140204713017501),(1328,134154848739397),(1329,9335097462319832473769),(1330,69826370846779),(1331,116557896908809),(1332,2271899778577775274351287710793772),(1333,2150187984959095415146879673450502),(1334,981902380337037398),(1335,614092616688596178395094204566),(1336,9076798001594171441302),(1337,50583642480708),(1338,76473561164678446676459677),(1339,140754603065566),(1340,9334710100518767632471),(1341,1117012568180719693),(1342,999917878961684551),(1343,108308875231240),(1344,62129185644621),(1345,9003038048546364965068),(1346,122408425186410819356295234),(1347,119688342092277903713206338),(1348,1004420928631717972),(1349,4612194982366664065072),(1350,123159329734855),(1351,563003286044188704),(1352,53332622442513),(1353,139102583586937),(1354,136898996650116),(1355,14362673237),(1356,68726725247067),(1357,1499299),(1358,609136625549358428175966994566),(1359,122602056712224),(1360,77380661420849021262217422),(1361,1148538315932745878),(1362,572025879736934462),(1363,69823657410009289765077124),(1364,923341288442667153),(1365,626465669999504546960073957460),(1366,6493974569610130817159),(1367,139654017458350),(1368,47832447107091),(1369,2147663879),(1370,1787957642321502212),(1371,436895898468458528),(1372,563017029335531597),(1373,98531291680774055686422596),(1374,57180980633668),(1375,3837386691975785865248),(1376,468430992672677956),(1377,463901001544548359),(1378,17614360195764928077450771906454241284),(1379,2150170653798176453410861072367660),(1380,109414628261968),(1381,7674638256168252850309),(1382,88255422209552704338296836),(1383,131407076188294),(1384,6510329873),(1385,468429892288561160),(1386,67623992074276),(1387,572019281593229374),(1388,7010550965915685666961),(1389,62129319985231),(1390,131406673617100),(1391,11275280489),(1392,9003056070092773425261),(1393,100616589467780),(1394,9076770979996407218326),(1395,140204712829085),(1396,9003051565391419875492),(1397,1121527164602982497),(1398,51682885648439),(1399,2515281262251981704483690611023878),(1400,262471701406067351385574752260),(1401,2150158270771006118236879765995536),(1402,13503584176538181550119),(1403,62129386864657),(1404,508966138433806372),(1405,68725986533393),(1406,3910993502292410744876),(1407,1148557009710727263),(1408,75566940623003906559590578),(1409,69827377520690),(1410,77380587539281740146843854),(1411,53332488618013),(1412,9445881505701805949078),(1413,136349106503689),(1414,1013431976446263441),(1415,572025879736934494),(1416,8301967182757513920662),(1417,5839020054),(1418,9445881514501254799550),(1419,631424986976076867163420983486),(1420,1153060609606975645),(1421,15301812329),(1422,1153061708313141438),(1423,508963388580823108),(1424,1139548160517644476),(1425,30830043577577798159613956),(1426,9076798002144061571207),(1427,9187514498681872752846),(1428,9076838537839242788999),(1429,1153045214564909213),(1430,62128917299217),(1431,74357129229057803783684231),(1432,1130525566757953671),(1433,9408884439714182652111),(1434,1153061707440586912),(1435,134154915848339),(1436,4612235519711716900941),(1437,123151745458229),(1438,6980034627),(1439,1148541614736162970),(1440,1153061706366836926),(1441,134155117199573),(1442,15436415081),(1443,508967238012108817),(1444,309519165997544756919495245870),(1445,981897982156111924),(1446,83016819294246),(1447,9076798003793396162710),(1448,7932987261437885997188),(1449,51683154124870),(1450,1148557009039925461),(1451,2535581007851001123897026340339718),(1452,423386197419933718),(1453,981901280825409620),(1454,468429893160902701),(1455,47834460635158),(1456,2147663877),(1457,1153045214162182304),(1458,2576128490155799620174094440783916),(1459,1062977070777933987),(1460,1139506374109274257),(1461,4612235519711314026566),(1462,3837359668177857462295),(1463,1842018981268332550),(1464,15436030057),(1465,51682885484599),(1466,140204712902839),(1467,563017029805056045),(1468,563000534513369133),(1469,16040902799),(1470,391858251249369095),(1471,572025879535558743),(1472,122601385639958),(1473,311992929939435873002104389698),(1474,9335097462319832539309),(1475,490949539357368390),(1476,2150158273189152981948456065581074),(1477,5192928265382676990855906528378902),(1478,495453140528062471),(1479,9261373532570816012438),(1480,53332421533776),(1481,549493036716564530),(1482,4990064567963310287404147288637574),(1483,9150598490336890331256),(1484,1076422440597127248),(1485,73753035317191154398240964),(1486,508963937866604583),(1487,140204511772897),(1488,138005085593796),(1489,20605326119329653072614739004164243522),(1490,69826371084375),(1491,98229908794118235862171714),(1492,73753182904656193365115084),(1493,139103322169557),(1494,125357547167876),(1495,572017629976780822),(1496,2576128491667288936085707345477676),(1497,73752924587181618950193358),(1498,4361203391989789400602839052197981),(1499,20106662774525307066252277201986912284),(1500,15235457220),(1501,53332622811168),(1502,10884056434532395089986),(1503,136347495702609),(1504,508967238012510256),(1505,262470492037476332790507159556),(1506,1076480171736342663),(1507,572013781216305199),(1508,14228357173),(1509,130303739035805),(1510,2150173130585465956269840052797468),(1511,4686022496006420889679),(1512,8560329705974398263431),(1513,119687567288493311217205314),(1514,68726725238869),(1515,47832917008437),(1516,1652879341253935148),(1517,279808000370424893023302664236),(1518,309517654729598767095030841372),(1519,9076870068535266394247),(1520,4685932413567103328260),(1521,69827377856572),(1522,508967238281003105),(1523,1013428127954239645),(1524,508963389252026455),(1525,468430992873914404),(1526,1013431976379195575),(1527,117661972742198),(1528,1148555360645005502),(1529,4685972946511357853718),(1530,139105067008213),(1531,37783470270965980770877486),(1532,51682885427238),(1533,572019281593335895),(1534,279807395833728110513388732462),(1535,126457663250575),(1536,9445872501804441993429),(1537,17614218290707897049534109230584750124),(1538,18777536198221792417160497933645725740),(1539,563003286044237904),(1540,1148540514217672758),(1541,262470492037476332792855969796),(1542,1035947774888738918),(1543,572024229798355023),(1544,25389988159855549174964230),(1545,247613398103503846055725809668),(1546,1013428127954239648),(1547,21103644603738431038246131261432184836),(1548,68725584339012),(1549,10804756496),(1550,69825901322327),(1551,1139533859148005463),(1552,4612109407376003186714),(1553,68726725271643),(1554,1842020080779714564),(1555,68010120926460533521105029),(1556,68726724976693),(1557,539804123523457941504101761078),(1558,391858251249393671),(1559,123156644495414),(1560,10805313564),(1561,1108013067185733795),(1562,563003835598651442),(1563,6494042131851214160008),(1564,12282396724),(1565,9408843898519966613556),(1566,783720904035377307),(1568,8597223195766454009988),(1569,51133398310982),(1570,17046683702),(1571,1324114369768120326),(1572,17047150718),(1573,1324114371378864147),(1574,1117016417612955768),(1575,9445800442560935207072),(1576,9408979022453317312672),(1577,62870636630557474967060496),(1578,32039855016569795229794310),(1579,631423777976447753293267566755),(1580,463924093772226582),(1581,109407246106679),(1582,14497259589),(1583,2292169807571370293487072987627524),(1584,623995532835148849703758168196),(1585,57179973910561),(1586,57179973926929),(1587,574473998380395573308752715798),(1588,797199263700156496),(1589,9408915964910768808070),(1590,631424986976103888759909777558),(1591,797199263834374224),(1592,2535563671855448907461402672087084),(1593,4649056922774018555943),(1594,311992928758700120052307689494),(1595,2555846079644826301157929310846998),(1596,1153061707440652445),(1597,120407261945996),(1598,38085775481295445602770983),(1599,89162190343223924555874370),(1600,262474421489161483201370275844),(1601,837766848812695697),(1602,123314344702294604793872450),(1603,87971467460669),(1604,9445872501803837989073),(1605,468427692258238472),(1606,126457864577158),(1607,75566940623001157109457074),(1608,70428378335504921005162616),(1609,633902378470293669817414828194),(1610,623995532835148849701073485987),(1611,633901773675072221308079308945),(1612,9445579739237803376800),(1613,51682885623830),(1614,136354743648361),(1615,712789),(1616,734167012603887670),(1617,76775866388575340004229286),(1618,100063679160374),(1619,1335350),(1620,1139544861982810300),(1621,917558),(1622,8191250689517230932103),(1623,69826370822199),(1624,4169459613796068098093),(1625,311994441502579288907440308268),(1626,11275567189),(1627,1148554809681158351),(1628,9445746397715132317841),(1629,77380403053821106177941624),(1630,116562259910788),(1631,1126021967331868859),(1632,1035926878462746676),(1633,98964167532596),(1634,51682885648391),(1636,1139536061325926487),(1637,139102718173331),(1638,1148557009576845474),(1639,846764701413154949),(1640,8191286718314249896081),(1641,62568921720526574835605640),(1642,9335083949870810767524),(1643,508963937866588197),(1644,1076430136238858262),(1645,122106193731488467680346156),(1646,67793203930858071529951519323565178946),(1647,8560329707623531487365),(1648,1153060609606721693),(1649,8560329651540653170743),(1650,2039971),(1651,1130537661385842884),(1652,423386197420032007),(1653,74357461319990176701268134),(1654,1335416),(1655,544997684701659216),(1657,1031444175731146949),(1658,139103723774005),(1659,1946337297),(1660,14227767350),(1662,15033172022),(1664,10469425205),(1665,16643981366),(1666,14315123807345938309124),(1667,64080005136009322824777812),(1668,468418896635412488),(1669,2068969204282230954725107117899780),(1671,1148557007496052904),(1673,9076838540037728886919),(1674,100066027552821),(1676,2251609936497372893390938084573223),(1678,53331481591837),(1679,89620667441185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508504,get4 s2508504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5940af81c31929 0x26943c38c4113ff 0x1dc38285e50c3e 0x3467288110a6a) (w 0xaec3c28013002e 0xaec53c87988577 0x3400b8ce51022 0x222c66442bb8026)) (q (w 0x5c53c879504f2 0x222e2058013001a 0xaee65380d50575 0x26c607989b114a1) (w 0x1c142f28c3f91ca 0x3415d870d078e 0x325629a8013002e 0x23c619088f109f5))) (q (q (w 0xdbc4da8cc78ade 0x15f42bd87870bee 0xadc453879d1382 0x11843cc87470bbe) (w 0x57c64a84b508be 0xaec38683c702ca 0x14d40098017001a 0x15ec4da8786992b)) (q (w 0x229c3ce89c10afa 0xe5c5b7835a9383 0x86a5b7c78b0ee6 0x27ac664c6ad0d76) (w 0x24452f879d0186 0x169c5e085590abe 0x27042f1872516de 0xc843a3803d056e)))) (q (q (q (w 0x118422988150f32 0xc34135893908ba 0x239415d870d0f16 0x5c64a86fd096a) (w 0x329c29a8013001a 0x24410d45e3878e 0x1aec4e0c34d0123 0x30a446386ad072e)) (q (w 0x16b42d3877b03f2 0x1c9423184550ab6 0x1dcc2f085e90f32 0x5c37e83c70f16) (w 0x332252fc013001a 0xa4c2d685a703f2 0x297c4d84b6f8ab6 0x239425a85e30e0a))) (q (q (w 0x1c341e38535192a 0x4c00b800d0576 0x2c18e42bb99da 0x14ac4bd84f90f0e) (w 0x5940af800d0a42 0x118c495400b8bb6 0x1c5c32e86b30c0a 0x1e1c2c982d50be2)) (q (w 0x329c3c587730ca6 0xe6c2bd8c2308e6 0x16b42d381f90576 0x18f42ad83c70a62) (w 0x18c361821a8b27 0x12bc23187cf06b6 0x178e239878b0ee6 0x24ac2d7856511dd))))) (q (q (q (q (w 0x1c341f485f30bc6 0x3400b863d0b26 0x308c3c587730026 0x7e415d839b0ef6) (w 0xf1c29885ad0b4e 0x17dc2f145658ab6 0x15f4386878707d2 0x15943ce847b0d06)) (q (w 0x308c009800d002e 0x7e415d839b0ef6 0xf1c29885ad0b4e 0x3400b86fd0ab6) (w 0x1db22b2c7990026 0x118c4638c2904a2 0x58c3148627051e 0x58e3c5877302be))) (q (q (w 0x1e2c3b9856111dd 0x18a44b481628b27 0x148415d83c70b26 0xfa4457860513fe) (w 0x4c00b800d0e1a 0x58e3cc85650bca 0xe341cd8cf313dd 0x178e2f2816502be)) (q (w 0x3c406686fb04b9 0xc1c1a7806100be 0x15642b18a0b09f6 0x115461184bb0c56) (w 0x1dcc0b2815f02c6 0x178c302863d0f16 0xfa44578617194e 0x5c006870d0be6)))) (q (q (q (w 0x17944ff85210026 0xf1c15d87990aca 0x8c411b823a82c7 0x4e4078825f04c2) (w 0xc1c1a7806100be 0x12ec315855909f6 0x5940af84551846 0x22bc302863d0ee6)) (q (w 0x8ee2f285f307d2 0x164c2d681f90b4d 0x178c0b18b9d0476 0x1e6415d8ca7078e) (w 0x185c31e89ff0a42 0x1c342f983e9115e 0x17940098017001a 0x33cc27d41638aca))) (q (q (w 0x6c2ac80830477 0x12bc09e81310c4e 0x4c0068017026a 0x1794239816502be) (w 0x16542ac823a8b27 0x15ec3c3823b8b4e 0xf6c1f5865d1356 0x10ec06a81550b9e)) (q (w 0xf1c255816502be 0x17944ff852108e6 0xaec16a840b0aca 0x178e65381630bfa) (w 0x194e1b3836118ad 0x5940af857b0475 0xb4c2c9423b8bca 0x255468f80eb0b62)))))) (q (q (q (q (q (w 0x17c43908327128a 0x4c00680170bc6 0xfcc12983c70f16 0x17944ff85210f32) (w 0xb54653840b0aca 0x5c64882bb02c6 0x17944ff8013001a 0xd9c30e40eb8aca)) (q (w 0x73c2f78b27115e 0x2d24677416387d2 0x204446182c10586 0x5c390857d02c6) (w 0x1e643b98013001a 0x23c428f41638f3a 0xd9c1b085a30af2 0x58c2fb88af0c3a))) (q (q (w 0x11ec23e870d07d2 0x1484075879d08ee 0x70c2b285e513fe 0x57c009800d002e) (w 0x73c0e4816502c2 0xaec2398ca7078e 0xa246208c3281d7 0x17840e485f706de)) (q (w 0x3ac0b2815f19aa 0xaec3ce847b0e1a 0x58e0098017001a 0xdf41bd8c631215) (w 0xf1c3b98ba319de 0x11dc26c80eb0c3e 0x15f429582bb08fa 0x3400b81630e42)))) (q (q (q (w 0x196a0b1c79d0026 0x58c3ca866b0a7a 0x5c3ce847b0e1a 0x3ac15d8013001a) (w 0x1e5416a81ee82c7 0x197c3be80271116 0x9e42a041c38392 0x2ff20e7c66b0cb6)) (q (w 0x20442848cef195e 0x1c84268857d039e 0x11dc65383c70ee6 0x1e7423d870d08fa) (w 0x70c0b186fd0a62 0x3400b82bb01d6 0xb0c5fe41cf8026 0x7be3238cef0582))) (q (q (w 0x1aa4479803b0319 0x1514542834d106e 0x147c28b83710642 0x15ec2c2864306de) (w 0x5940b085fd03de 0x329c1e3878b0ee6 0x1bf4298847d08ee 0x22bc30284ff02c6)) (q (w 0x1c341f481cf0bee 0xaec0e1879d08f6 0x17840098017001a 0x2f0a075cced01d6) (w 0x23ec1f08a81003e 0x2af44e8878b0ee6 0xd3c49c803d0576 0x5c37e830d0a62))))) (q (q (q (q (w 0x3ac3bc8013001a 0x11745774163878e 0x2af41a7803d02c6 0xc3413589d11272) (w 0x3400b86fd0a62 0xf1c3c587730026 0x58e07587790576 0x17dc28f8cc706dd)) (q (w 0x2e8c2bd857d0f0e 0x11f467288110a6a 0x177c38688a70f3a 0x1d1c3cc82b7193e) (w 0x110422e846108be 0x57c009800d002e 0xf1c3b9816502c2 0x136407587790576))) (q (q (w 0x3cc25d41c382c6 0x1e720e1c3c70386 0x1c920e7c47713be 0x158444741ef9142) (w 0x14d403b426b8612 0x1596075879a86df 0x1dcc3418c2311dd 0x10f428945938f16)) (q (w 0x117c2c9855909f6 0x11cc255816502be 0xc1c2b2870d02c6 0xe54190834f0612) (w 0x70c0758779069a 0x5c00688110a6a 0x164e15d83c70026 0x26d42a180c1106d)))) (q (q (q (w 0x73c27c8ba30af6 0xe542c987990bbe 0xd3418383090642 0x57c4088535069e) (w 0xaec1e3877302ca 0x58c26c80eb0ef2 0x342b2870d0386 0x7aa075c013002e)) (q (w 0x58c075800b0386 0x5c00685650e1a 0x14f427c400b8026 0x176c0b2815f0016) (w 0x5c006816301d6 0x115454c400b8026 0x57e248827281d7 0x340b1c2750ded))) (q (q (w 0x276a0e1c013002e 0x20420e7c52113fe 0x5c0068ce50a6a 0x11fc66241eb8026) (w 0x2bc237867f07c6 0x1bd405e80c10172 0x16f41ee8c328577 0x148429481cf0f0e)) (q (w 0x20440e4816502c2 0x4c00b800d19ca 0x7243ba86f687bb 0x4c00b800d0e36) (w 0x14f413785428a7b 0x15645b3840f0e36 0x267431586290f0a 0x1e74303878b0ee6))))))) (q (q (q (q (q (q (w 0xf7403b87050f32 0x34672881114f2 0x2ce229ec013002e 0x2f45f08bb10c86) (w 0x2a6c38d8bd70586 0x1e74303878b0ee6 0xf7429e82930532 0x29e43cc81c30e4a)) (q (w 0x5c0098ce51022 0x7ec4db4565801a 0x2a945878b391762 0xa6414985650afa) (w 0x1e7430383dd0a7a 0x70c392878b0ee6 0x33944088a790f32 0xf760098017001a))) (q (q (w 0x14a41938a491941 0x5c0098ce51022 0x1e041ee8667001a 0x194c11d453d8016) (w 0x169c2ad87850bca 0x199c0a58b348477 0x276c2f281ce8acb 0x5841d08cea839f)) (q (w 0x15ec11d459382ca 0xedc2c989050a3e 0x14f43c385f10aca 0x1e040b28161039e) (w 0x29e43cc840b0016 0x5c0068ce51022 0x1de20e7c3dd0026 0x339440881cf06de)))) (q (q (q (w 0x73e00b800d0026 0xc3449b824b133d 0x70c06087248477 0xdbe00b800d0026) (w 0x10bc45a43dd8ef2 0x73c38683dd0a7b 0x1e040098017001a 0x171447e45938016)) (q (w 0xc841e7850f19e6 0xc1c4d983470036 0x124c0f585e507fe 0x2f9c1db83e9085e) (w 0x5c00681cf0e1a 0x6e00587810026 0xd340318b6f1339 0x1e1c2fb851f0642))) (q (q (w 0x1bf42ad85a70afa 0x1e2c0b281610036 0x2abc1db86070676 0x1d1c1b7870517ce) (w 0x1e7400587810172 0x1c340f581c30e4a 0x4c00b800d039e 0x228200dc5930392)) (q (w 0x2eac1ee416181a2 0x2c3c0801b0f32 0x5c00681cf0e1a 0x321c314400b8026) (w 0x26e2006c559037a 0x147c390401381ce 0x9842bd857d030a 0x32c073871b175e))))) (q (q (q (q (w 0xc0c1808305085a 0x17dc39040178016 0x231c22c862a8037 0x189a0b2c56317ee) (w 0x11a413541c38ac2 0x76c56d88c68393 0x169c0fd85af050a 0x15f42a988b71306)) (q (w 0x249c10d41cf8a6a 0x1ab435b86bb0ece 0xf1c5e085a703b6 0x14a42be82f50daa) (w 0xb0423e88110e42 0x17dc2fd871b0586 0x18c10d41eb8bde 0x3040b1872484d7))) (q (q (w 0x2c405f867e850b 0x1c121b7c6b50163 0x11a621783dd850a 0xd940f585538e46) (w 0x7ae005835f06d6 0x164e06082750e49 0x1bdc2c983ff0e09 0x7ac2de830305fe)) (q (w 0x164c38241eb8016 0xbfc1b5872313b2 0x164e383835f06ca 0x169c0e7837d0969) (w 0x1bdc3068593078e 0x15f40f58b0f1306 0x17dc40887210a52 0x2c17a86d50bde)))) (q (q (q (w 0x249c23e8766839f 0x1adc35d821b15a2 0x2f042d381db0d5a 0x164e2be81eb878e) (w 0x1c8c249850f07b9 0xbd436a859307bb 0xd7c1b583650602 0xb0c16081cf0016)) (q (w 0xd9418083dc8bc7 0x73c005835f06d6 0x145410885a287bb 0x63c37b42118a36) (w 0x8440d2819c8ca7 0xc041b2863d039e 0x69632983050016 0x694329c1910ded))) (q (q (w 0x1b540f583dc834b 0x168c0f9857b05ea 0x148416081a50a3e 0xd9431e81cf0422) (w 0x1c6c182800b0602 0x178c38d41a58c9a 0x69439085290c9a 0x69454a8730834b)) (q (w 0x2c1af836b06ca 0x73e04082a4834b 0x181428f85d911b1 0x1924390857b0e0e) (w 0xc14467864b1112 0x69400583030602 0x9dc0f741eb8bde 0x7ac239842d0196)))))) (q (q (q (q (q (w 0xc042f782710e36 0x7ae0d2800b0606 0x148429482110e41 0x2c1b28301060a) (w 0x204431e85290036 0x164c391401b83d6 0x299417a86d5085e 0x32c21285af0a12)) (q (w 0x1c6c32385b304ba 0x233c23983010bf6 0xd941af801b0afa 0x17dc390800b06d6) (w 0x304382401b834a 0x6e0b187250036 0x61447982630e35 0x1c842bd85d70a3e))) (q (q (w 0x233c32587250c0a 0x1c1c2f081630c92 0xc0418284731112 0x6c14287050606) (w 0x6c00b800b034a 0x12943844017834a 0x1794203401b802e 0x2c18182ff02c7)) (q (w 0x6c2118a95087a 0x17cc00583030602 0x154c25580170e12 0xdac1b2835f0846) (w 0x2c18183010036 0x69600b87090be6 0xc0400d84690845 0x1c242f9800b0606)))) (q (q (q (w 0x282c0f741eb802e 0x1814495899d176a 0xb54073865d0e36 0x16b42bd81f90ef6) (w 0xbfc36a83c70b4e 0x2a54408852f0196 0x1c1c2ad81eb0e46 0xc0c180842d13be)) (q (w 0x5c384801b0be6 0x2c1af836b06ca 0x2b5200bc1a50dfa 0x6e19d829902d2) (w 0x101a0d2c57d1451 0x1dc382830305fe 0xd9400b8a6d0a6a 0x2044005836b06be))) (q (q (w 0x275446341eb952a 0x11b422d8295053a 0xeec6428c2c83df 0x15ec2d3818d0782) (w 0x1b5418287210a3e 0x1c942de830105ea 0x179437e855b0bd2 0x1c1c29a80770e0a)) (q (w 0x29b454a881114f2 0xdac1af8365002e 0x2b12131c1850016 0x98c19388f712b6) (w 0x7ec35886b70d4a 0x3541188bd704be 0x30a400d82f50daa 0x1c942f286fd0ab6))))) (q (q (q (q (w 0x1dc38281eb0bd2 0x29b453c87070a6a 0xdac1af8365002e 0x98e54a88110016) (w 0x26ec5ed8c231319 0x149c268895b0616 0x156c61483271476 0xf8c6118412850b)) (q (w 0x146c1378544852b 0x1c6c14287210ca6 0x1c9437e801b04c6 0x7ac2de85e90bca) (w 0x1c1418082f5060a 0x29e4383853500ee 0xd7c1b2801714da 0x2a54408800b06d6))) (q (q (w 0x7ae14d899c802f 0x16b451881f917b9 0x105a131c6230b4e 0x304407a42858b62) (w 0xbfe30b8c8e85eb 0x22ea180cb9b03d1 0x18a2182c7b30b06 0xd7e35b8b49053a)) (q (w 0x1a0c5e781ef1339 0x19da0f7c55b0c0e 0x2f5c3444365815e 0xdae129874f139e) (w 0xf766258c7f05dd 0x116e21a889f0fb5 0x11a61df84630975 0x149e04e83a70129)))) (q (q (q (w 0x11e420c4553829a 0x178e49088828bb3 0x1c222f7c0af1645 0x1eea311c0df01ca) (w 0x5d43dd464d82ee 0xebc21146538fae 0x21fa32dc5f70a2a 0x1794474465f91ca)) (q (w 0x2f0a36ac82d0cd7 0xee41df843f013e 0x1e24384805f00c2 0xccc19c834b068e) (w 0x21dc2fb842d0642 0x1bd60198307102e 0xc841a383c710fd 0x245a37ec84f0df7))) (q (q (w 0x1f5c11882b901de 0x21dc03087bb02ea 0x1c164348167102e 0x1c44375856901d5) (w 0x2bc05e82990cf2 0xefc19586530572 0x20541a7834b0772 0x10b42fd87f10e0a)) (q (w 0x205c43b88850dfa 0x21a418384d902ce 0x10bc42783170dea 0x3ae41683e90daa) (w 0x1eec0ba82b90fad 0x17ec31c87f1051e 0xd2c190842d0b8a 0x13c418385e502ce)))))))) (q (q (q (q (q (q (q (w 0x15a6075882d07d2 0x2141108a470859 0x32a453a85c519e6 0x1d9459082bf030a) (w 0x2e414788a104be 0x1e7411882b901de 0x10b2042c5e507d2 0xc1c3f885fb0df6)) (q (w 0x5d40b987d7010a 0x59c07585690f76 0xc1c52e874309e2 0xfa436a842f109e) (w 0x3cc40a4085905a 0x11cc43f865f01d7 0xc1c217884f010a 0x2aa042c6d5105a))) (q (q (w 0xbe404240ab8ba2 0xfc07a40858bc6 0x2bc2e144f180be 0x17940428a508ad3) (w 0x19343114085905a 0xccc4c44085810a 0x16f445e45c38bee 0x19361f4840307d2)) (q (w 0x79409080a50ec9 0x109c0c1888508e6 0x16f42f485e1070e 0x19344278403063e) (w 0x2faa0f2c03307d2 0x792292c8690a4a 0x2720f2c0330c46 0x84204bc0970246)))) (q (q (q (w 0x67c28d41238352 0x10b40918097035a 0x1d0c43485f70df6 0x139c52e84cf09a2) (w 0x213c18383e902ce 0xd741c3837f0c46 0x7942178801063e 0x217204bc03310ba)) (q (w 0x25c3dd41238a4a 0x25e41685e3010a 0x15aa0cfc82d0802 0x1f3a0d4c8e508aa) (w 0x6b61a0833f153e 0x7963768443096d 0x142a0d4c1a9096d 0xd1419f80f504ae))) (q (q (w 0x1d9c22484bb0b76 0xaf437581e50352 0x6a655f8679000e 0xc440d480af1009) (w 0x1dac378812311a6 0x205c43b84ff09a2 0x10bc427840b02ce 0x1eec400885d033e)) (q (w 0x1fc441685e3010a 0x30d2091c7131892 0x34407a41a983ca 0x189415c41e580be) (w 0x17a42f087d7110a 0x139c1a284bb14a2 0x2f0443f425789ca 0x282c10181f70683))))) (q (q (q (q (w 0x200443b88050572 0x1fc4217884f02ce 0x20b43dd819f1892 0x6a21a2c5e3010a) (w 0x8742c6856b04aa 0xf241e386eb00f2 0x1c4435e86850772 0x3bc1a640798e32)) (q (w 0x139c0d680790353 0x102c0b3887709ca 0x2594217884f07d2 0x48c43485f7000e) (w 0x7941a280cd0cfe 0x20040cf8c490fe2 0x178c042885d105a 0x7fc1a04007902e))) (q (q (w 0x16dc12d8b2303ea 0x48c217884f000e 0x7941a280cd0cfe 0x20040cf8c490fe2) (w 0x205c2f18085105a 0xd4c2438bba800f 0x2594380800706a2 0x10bc427840b102e)) (q (w 0x31243f8882d033e 0x1c05e8804800f 0x16dc12b40078f76 0xd14003825d01ea) (w 0x67c217884f02ce 0x21404b880110ba 0x31243f8882d0bc6 0xa3c017811e800f)))) (q (q (q (w 0x9d40a182b90306 0x7540b38765100a 0xbc05c8804805f 0x1fc404287bb000e) (w 0xbc63940079892 0xae4076825d04be 0x1c09c88050462 0x10bc427816710ee)) (q (w 0x20b404287bb033e 0x2282003cc490fe2 0x31f415c402f857e 0x35443b8bd704be) (w 0x59c01388850462 0x20fc41682750fae 0x178c62487f1000e 0x31d412e40078f76))) (q (q (w 0x2161b9831480f3 0x264a04bc489169d 0x33ca091c5db09aa 0x147425d4183893a) (w 0x268c20c419f88be 0x10020d6c0d517f2 0xf3c5a5421d862e 0x37c50a425587a2)) (q (w 0x132212bcaa701ca 0x75c57c43418926 0x26821a2c55f137a 0x24b43e94351832e) (w 0xb041618a0686a7 0x121e07e812e86e7 0x1872244c0fd1695 0xa2e14585d7089e)))))) (q (q (q (q (q (w 0x1142227c5e51765 0x33cc24e81030156 0x14e43cf40ab87d2 0x168a272c4f30207) (w 0x14540c783af094a 0x13542fb841d0a36 0x9945a543af8a72 0x134011824106e2)) (q (w 0x15ec33985170dae 0xd34677806100be 0x136466183f30f7e 0xc8404f87d1078e) (w 0x13cc2ac8ae902e6 0x17dc21683330156 0x1f1c1d780df07d2 0x2f4466f8725085e))) (q (q (w 0x14e42f284d50cd6 0x17ec21640ab8f3e 0x17c33c426581ce 0x1f3c285c061075f) (w 0x9743518c468a3b 0xb343de452584be 0x178e1908c648b1b 0x1c3a30ec141025d)) (q (w 0x15ae512856b0b16 0x15ac56b858517f9 0x15ae27184e703be 0x1d2a2c5ca351585) (w 0x11cc230845101fa 0x2d2a311c4b90976 0x1c92326c49d0946 0x134c466465381be)))) (q (q (q (w 0x17cc649465f8be6 0x277c3eb46858cc6 0x197e331865e8dab 0x28fa36bc5850d69) (w 0xc244a846ed88fa 0x163e2c786488de3 0xee43228397068d 0x50400946f588fa)) (q (w 0x11f41dc84b48027 0x189c51588ba8df7 0x181c44488e304fe 0x1c1603389e88dfb) (w 0x2e22383ccc306a5 0x2972051c4470146 0x18c01b87bf05ea 0x275a223c3f315f6))) (q (q (w 0x294444883851876 0xb6c3b687a51146 0x2782384c5e106a6 0x11dc232c47d08ca) (w 0x187c3e687bf1306 0x1194472470f878e 0x1f2c3fe870f0c1a 0x1f343df84d90156)) (q (w 0xf1c25d861f07e6 0x11963e8835305b6 0x14241e28caf118d 0xd162be84d1068a) (w 0x1ef41a28a550f95 0x11dc23e826f01ca 0x11943e488e508e6 0xfa43e887cd0f7e))))) (q (q (q (q (w 0x1c22232c35305b6 0x119623287d70cc6 0xe9458b82171225 0xe0c03683d31122) (w 0xf4e0a6809b012a 0xf4c027804b0859 0x1d2c396822b00ca 0x12ec2398467088e)) (q (w 0xfa43ea83c711ca 0x12ac2f9876d08ca 0x17f421e87d10e0e 0x2772025c3530956) (w 0x1cb425280e505aa 0x1f221e9c135027a 0x124445944478ace 0x1426072865288cb))) (q (q (w 0xd1c329c3c70fa1 0x142421487098642 0x100418385bd0632 0x330c1f484030f8e) (w 0x24b43e984930c9a 0x100c38485128853 0x1f1c66183e9060e 0x1c2649687d30852)) (q (w 0x1c3e25b81390df9 0x97413082351a31 0x1c3c23b8b651186 0x1c2638484008e23) (w 0x18c1db8b0d0e59 0xc1c190834b068e 0x1c2420184010a26 0x24b43e98cc307d2)))) (q (q (q (w 0x119c38744298852 0xd60b880348e13 0x274c07a83af0dd5 0x1c143a58139015a) (w 0x1efc1db83bf0772 0x2a1a0b8c01d0f9a 0x2b468e84b90a3a 0x154c5a543af8272)) (q (w 0xebc3a5806b18f6 0x1efc115814702e2 0x108406583e90f9a 0x1f1c661850900ce) (w 0x10a421887d3085e 0xebe09e889882e3 0xebc39681710f3d 0x10a421787c70196))) (q (q (w 0x4b4041848882e3 0xacc08f44218262 0x1d2c21086a700da 0x12263b681350272) (w 0x108415f80cd0b19 0xfcc3df86890e96 0x12245b080f500be 0x1f1c0b883af0e5a)) (q (w 0x1d2c0a08429085e 0x10bc3e383af0e5a 0x2a1c51e451d8852 0x2b468e86790b1b) (w 0x2d8407a805f0a3a 0x1efc1d7872d0912 0x10a421787c70f9a 0x194c1a6451d82e2))))))) (q (q (q (q (q (q (w 0x1efc54386790082 0x3bc11f80a10f9a 0x10bc3e3851d01da 0x10a421887d31986) (w 0x10453f8a508e27 0x28f43ea86790bc2 0x330c3e687bf0e12 0x10c43e9842f0f8e)) (q (w 0x2dc38987098852 0x147407680ef0142 0xd3402082f48e27 0x1baa38dc3c914ba) (w 0x10841dc82bf11aa 0x3241a686870282 0x1f343df80010082 0x2863a580a101de))) (q (q (w 0x28417a88150fa1 0x8fc389871b0e5a 0x5c428e80ef01da 0x1f1c66183f30f7e) (w 0x10a421887d3085e 0xc5c5db87c88143 0x16f42fb8a510f96 0xd3c1a58321085a)) (q (w 0x1efc52c82f5004a 0x1f4c66183e907e6 0x32c05084290862 0xe2a0b8c0ed01de) (w 0x4c1db83071796 0x1ef41a6834b0282 0x3bc0b880d10082 0x10c43e98cc30eda)))) (q (q (q (w 0x2843a5806f0852 0x179422386b482e3 0x18a43de8a510582 0x4c18c86071112) (w 0xacc39287d503e6 0x3e414782b7054a 0x4d45438117023e 0x32407a868b0d0e)) (q (w 0xdc001800100be 0xfcc3b687cd0f7e 0x10a421787c706e2 0x5c4050874b00de) (w 0x1f441cb8b488003 0x115406188bb069a 0x18a43de84af0966 0x7cc009860711c6))) (q (q (w 0xadc15282b30faa 0x3d409a811f051e 0xe037876d0f7e 0x204392803503a5) (w 0x27404a837f00f6 0x50408b80fb1906 0x4e04f806f0eda 0x16400f86890f3e)) (q (w 0x1d2c0b880010006 0x1f1c05083f30f7e 0x10c43e98cc3085e 0x8e426d40018852) (w 0xe3038a190d06 0xc3ea85e114a1 0xd2c2568307062a 0x25940208a85069a))))) (q (q (q (q (w 0x19e402f80f50e12 0x274c2c686db0dd2 0x409c80ad016e 0xfcc20587cd0f7e) (w 0x1f4c21787c71986 0x2841b884290862 0x2b5c1a28ba28003 0x1f443fe83c7154a)) (q (w 0x23543e587cd0f7e 0x16f45308a5c8007 0x4f403183c90f9e 0x330c1f480010e5a) (w 0x10c43e9842f0f8e 0x1ec04c40018852 0x10bc32987c6803f 0xa9447040358852))) (q (q (w 0x1f2a04fc22311a2 0x267458787c90156 0xa3c1e687d50c0e 0x1d2c03787d10242) (w 0x193401a84b90272 0x42398ad10e5a 0x10c421787d30f8e 0x19c3cf40018852)) (q (w 0x3e40408725012a 0x1db408f8117054a 0x1f5c2178464806b 0x27c01a40a18002) (w 0x43eb83d30eda 0xd609a80a10f8e 0x1bc03585090911 0x2843e384a5006a)))) (q (q (q (w 0x1d2c00087d7026a 0x1f1c09e872d0272 0x275a01ac1350142 0xad43e8889102ae) (w 0x1f542f088a70cc6 0x43eb876d08ce 0x178a050c74b006a 0x2a82056c72d076e)) (q (w 0x54c05640c98c2e 0x199c28784c9098a 0x1f5c2f9842f0922 0x2b61a98cc30002) (w 0x48616a8b990cb9 0x2394477838d1695 0x1f5c3e687bf05a6 0x179418d8a5082af))) (q (q (w 0x4205815682e3 0x2b43e380350fa2 0x12e025879e82af 0x88e00087d700a2) (w 0x88c21680550095 0x1f5c2f983e9164a 0xe6c579404b8002 0x169c03181f90ef6)) (q (w 0x156c472834d0b5a 0x1f343df87d1078e 0x2b43e380351986 0xcf41a980ab0f92) (w 0x1cb202ac35d0642 0x1643cf86890026 0x79407a8b61075e 0x32c08487bf0f7a)))))) (q (q (q (q (q (w 0x12c02a842d04ca 0x17cc1f483f302ae 0x1f5c57387d5006a 0x129405687c70002) (w 0x2b9c3ea846308aa 0x1f5c05687c70142 0x39459740138002 0x15628586ea8097)) (q (w 0x298a050c2130b45 0xc72055c4d50a72 0xd92056c031070e 0x162c5ab4157817a) (w 0x2cc315862d0b5e 0x2ce14d82310a52 0x50446882c91329 0x8e605c87528447))) (q (q (w 0xad605c8cf70e59 0xbd640980270fe5 0x65c4cb821304cd 0x5c38541978bf2) (w 0x2e005879084cf 0x66a18dc3ef1205 0xbfc00a419b8bf2 0x2b427d42ff8b2a)) (q (w 0xd1667984f2863b 0x1eda1a9c0c50e91 0x1dc3d3436595be 0x1dc3e243978f52) (w 0xd121e4c7c30fa6 0x327c41d43458bca 0x15cc09144219052 0x14dc26a8cf3068a)))) (q (q (q (w 0x111e18686808853 0x11961ef84591841 0x18ac244c27f0a9d 0x10540fd85b10c4e) (w 0x136e06a8b7317f2 0x273228ec2750f4d 0x10c1b5454f8aea 0x354487826116c2)) (q (w 0x15ce2f28b0086d7 0x97a0afc5f302bd 0x1a822bac25d188e 0x2e1a2c5c05f0162) (w 0x16361ba868306ee 0x16f644482031175 0x2fb22f1c0fb025d 0x185c525464d8926))) (q (q (w 0x40616481008ca7 0x2b4a164c66908b5 0x129c1d9445b8a66 0x1a061e78aaa8767) (w 0x196a2b6c5490ad9 0x17dc12b465b8666 0x69629581a484af 0x26e2244c5490911)) (q (w 0x14bc49b46878282 0x176619185d88d17 0x1fe204fc14d013d 0x14ac527470985f6) (w 0x1c4e0a08d068e17 0x7ba1d1c3a70745 0xbec12c41ef8a5e 0xbee2988cdc84b3))))) (q (q (q (q (w 0x145a131c9f904c5 0xe9e2f8865912ba 0x3e438dc00f04cd 0x5642dd472181fa) (w 0xb340cd415990f2 0x1c8e0608870859b 0x1c7c1ad847f0b1d 0x77c15c471f9292)) (q (w 0x1a0a3a3c29917c6 0x181c5a4835f08de 0xd7e35786f906b6 0x1a0c5f1829d1799) (w 0x1824220862a8ee7 0x1dd664f881e8c13 0x1e0607a80d1034d 0x69a1dfc3bf156d))) (q (q (w 0x9723c0c78100be 0x2902140c28104fe 0x1b408d47858cda 0xb4435382a50f13) (w 0x1e461e88c0c8f17 0x1e6664f80271041 0x53c266899b0d01 0x53c3408c148f37)) (q (w 0x272c3cc88331042 0x1f923cec7991066 0xf3c3c847a58bf6 0x19b424984ca8f23) (w 0x1f6e64f8833029e 0x4c41da82130b3d 0x1f6a2cfc0e5066a 0x327c41989cb0f22)))) (q (q (q (w 0x19a43ce88648fb7 0x1f6c410842f0f36 0x1e443098ce08f37 0x21943348435099a) (w 0x20843cd8833004e 0x21923c8c14f0fb6 0x327c3cc88210592 0x5141a042c99066)) (q (w 0x19a616484330cd2 0x19b459584930591 0xc344f388508f37 0x8643c289b305a2) (w 0x15644318b711012 0x1cdc3c384c106c6 0x208433488650f22 0x132c164879b085e))) (q (q (w 0xb240a284930cda 0x19a61ca88248593 0x22ea39bc3790385 0x2c823c3c3930722) (w 0x158450447918556 0x18ac313828103c2 0x1e7646087b88f37 0x1f6e0fd82030a19)) (q (w 0x2161a680850695 0xaf23fcc48d0991 0x1fba197c35b065e 0x9dc49648018c9a) (w 0x209628288be900b 0x113241bc26f0f71 0x21c109890500a6 0x3182043c2890756))))))))) (q (q (q (q (q (q (q (q (w 0x84454e835d0012 0x127c32b428989aa 0x2f4c22b444d8c2e 0x115e3448679057a) (w 0x2f8a0d3c1a70dc9 0x1bf224fc56716ba 0x112c25b88e30216 0x16f2225c47b08aa)) (q (w 0x242c3e8468988f6 0xd32009c013006a 0x1c64359850b1a12 0x2f0a01ac5910e2e) (w 0xc642004295852a 0x1b9615f8b728b23 0x197238cc91b0579 0x18aa428c5a11226))) (q (q (w 0x21c630386830912 0x2f3c51381dd1569 0x255c4ce899f017e 0x1efc3e686070ab6) (w 0x119c5834879861a 0x162c566488b878e 0x12d41bb8626911f 0x27c04a437788c6)) (q (w 0x259438848998eda 0x30e43de87bf0dd6 0x2fc3e6870f08ee 0x117c3e6870f08fa) (w 0xdcc346470f8f86 0x67c55c81390b72 0x181c61c87bd0f9a 0x42c232437383c2)))) (q (q (q (w 0xe4c1618871118e 0x30c45d8889096a 0x1efc3e684b706ee 0x103422f868303c2) (w 0x42e61c87bd0c0e 0x21c45b2810f033d 0x7843df87cd0586 0x181c206845f0d06)) (q (w 0x11f423b8c390f7a 0x784387410b8216 0x181c31580010d06 0x18ac34187c306e6) (w 0x43e3e380010c0e 0x135428a8ac909e5 0xdce2bd87fd0bee 0xe4e32385b10de1))) (q (q (w 0x13642ef83731746 0x235400087c30f7e 0x1a363e883c70faa 0x330c3e1841b01d5) (w 0x43e883c70976 0xa387c92d0fa6 0x1a3429c87fd0726 0x30e43de8cc30e1e)) (q (w 0x437d87c30f3e 0x43c3e3892d0fa6 0x8bc18d43938ab2 0xccc0c28b4b04b6) (w 0x1a3428a85170ade 0x17dc26a85390bbe 0x111c2bd87fd0f92 0x1f4466183c719de))))) (q (q (q (q (w 0x1ef408787d50726 0x1bec3e1879f1872 0x1f1c49687d30002 0x1aec0488814821f) (w 0x2ff42b686ad0612 0x190c5e08cef03b6 0xf1c25d84b508ee 0x1efc3e687d10df6)) (q (w 0xb0c160892d0fa6 0x1f1c0858c390f7a 0x43e1810f1986 0x2d22048c92d0fa6) (w 0x1bd40d3410b88ee 0x184566810f8b5e 0xf43df840b0b16 0x1f441e38939102a))) (q (q (w 0x43e187c70e0e 0x14fc20d84ff034f 0x24b400087c30f92 0xb0c0ed856c8727) (w 0xc45b8caf19de 0x14e43e584478ffa 0x1c1c22e839309b2 0x1e7c04887c308be)) (q (w 0x1f4c0008c390f7a 0x1f1c3e883c7125a 0x1ef427f84468727 0xf1c49687d31872) (w 0x76c5e044478fa2 0xf1c2ac856d06e6 0x1f542ef84d90fa2 0x30e43de82c30582)))) (q (q (q (w 0x15bc1998b4a8a7f 0x33bc2bd83730a2a 0x1f441e389cb0a7e 0x13542fb87d50bbe) (w 0x1f4c26c84470f96 0x4d408c4373925a 0x18541f7862301fe 0x63c0268b4b0556)) (q (w 0x15ec28a85170666 0x2b5c3468ba30ade 0x17dc26a80ab06e6 0x1db426c84470f96) (w 0x1f54229845d0f7e 0x117c230874b0e0e 0x43cf80910f86 0xe4c3e387d1078e))) (q (q (w 0x2b5c27f8a6a809b 0x1f4c3df87cd0006 0x1f4461c87bd125a 0xb0c2c981a68007) (w 0x205401e80030582 0x1343e4841b1272 0x114c38387d1078e 0x43e1809108ba)) (q (w 0x1ef43df87cd0816 0x2f8a001c7c71872 0xddc5a48b6512d2 0x112c16082c3073e) (w 0x1f4466183c71112 0x181c23d87bf0f9a 0x24b43e98c390f7a 0xc3e282db0faa)))))) (q (q (q (q (q (w 0xe49687d30f8e 0x1ef423c80d51935 0x16aa026c7c71872 0x136c0db84b30436) (w 0x141409e8139058e 0xaf46238b610a52 0xd6c35c86a90da2 0xf8c1bb86af0dce)) (q (w 0x10540fd80430b62 0x2d645b982ef0832 0x13400187bf0f9a 0x30e43de87c701aa) (w 0x1f4c20582db0faa 0x2fdc2dd4091925a 0x141428181fb0b4e 0x2ac411b88cb0a52))) (q (q (w 0x258422b83e51896 0xdac07a8b610d52 0x119c25784ad0dce 0x1efc3e6845f08c6) (w 0x30e43de80d5009a 0x1f4c20582db0faa 0x1f1c0488475125a 0x10ac29485748157)) (q (w 0xb1c31686cf04c6 0x2df412f81fb17ee 0x16cc2d8860b1136 0x1f3425d81390f36) (w 0x35402680030f7e 0xb6c3ea8c390f7a 0x11d449687d30816 0xf1c05587c70122)))) (q (q (q (w 0xf72026c7d10f8e 0x35c15e83e51356 0x2ae33a87248123 0x1343e280030da9) (w 0x2ae28480aa81af 0x1d2c16a822b0e0a 0x4e41e983b70e5a 0x129425a8135027a)) (q (w 0x35c3ea845f151e 0x1e7c3e380130f86 0x1343e280030fae 0x35c49a87d481ff) (w 0x1f143e380130f86 0x330c13141a7809a 0x1f5422f86270c5a 0x1f1400987c301ae))) (q (q (w 0x4e449687d3009a 0x1f1c07f81a70962 0x13405587c484c7 0x46a055c0ff08e6) (w 0x20415281f1187a 0x19c0bb806b1132 0x15642ad87c90156 0xf4c3a582d504c6)) (q (w 0x8ac0d381350272 0x1e7c3b689270e5a 0x1f5422f80030fae 0x1f1400987c301ae) (w 0xe3e887c7009a 0x24b43e98cc10fe9 0x4e3e58c390f7a 0x5440a982b50e95))))) (q (q (q (q (w 0x2ae45a8002809b 0x2934026c04d0005 0x1f1461c87bd01aa 0x15d206bc7d70006) (w 0x15ec59c835b0d56 0xca419183e30cb2 0x106444e8415057e 0x27243df87cd16e6)) (q (w 0x30e43de80d50fa2 0x2ce40ea8c0281ff 0x18642bd859703a6 0x1db415f86570cb2) (w 0x30e43de87bf0f9a 0x17c43e880030956 0x2bd40ec8bd8834f 0x2d2431485a70b5a))) (q (q (w 0x98412e8b9d046a 0xedc3df87cd034e 0x17c407f80d51392 0x1ef43e8801309fe) (w 0x35c26084bd1872 0x1f5405580031986 0x1f1449687d305b6 0x18468541a78fae)) (q (w 0xd3451785b912c2 0xc8c3d984171196 0x231413d426181aa 0xb545cf82f30c32) (w 0x135418384e484c7 0x1cb43e489b30bca 0x308c12a892b0ab2 0x9840d3843f0882)))) (q (q (q (w 0x13fc2f889c901fe 0xedc26084bd0026 0x2ac66180d501ae 0xb6c64f87d50f86) (w 0x24b43e987bf0f8a 0x1f440018c390f7a 0x5cc16c40138fae 0xc248876d09ee)) (q (w 0x35e3eb80130be6 0xfbc59f81251545 0xd1c5a583210c2e 0x156406b830706fe) (w 0x2ccc2bd85970b4e 0x1e7c26a8539074e 0x1f443eb85f30922 0x1f4c6618c390f7a))) (q (q (w 0xedc0018013125a 0x7642c5816c81af 0x267c05f834f0b5a 0x1f2420d855b0d16) (w 0x132421787c301ae 0x12441db87bf009a 0xc0098cc30fae 0x199c49687d30fa2)) (q (w 0x1f5a05fc0030fae 0xa3c13140ab8156 0x1db44d983f90c56 0x272421787c30986) (w 0xc24880ab0982 0x33043eb80130be6 0x24b43e987d1017e 0x32206bcc390f7a))))))) (q (q (q (q (q (q (w 0x35c3968255079e 0x124405f80ab0982 0x1f5c00985f30006 0x2ac02684ca8157) (w 0x1f5c00180130922 0x13600187d70cce 0x1f543eb89df0025 0xb543eb404d809a)) (q (w 0x954027808c8157 0x51458484cb0262 0x173c30b842d0756 0x124405586570cb2) (w 0x1f5c00985f30006 0x1f5c333804d0196 0x514001408d8006 0x2fe48f87c28157))) (q (q (w 0x2343eb80cb02be 0x4e02680130006 0x4c16d8001017d 0x42449687d30faa) (w 0x2360ed8cc8809b 0xda205fc5a70b56 0x15ec3fe879f0bee 0x124c26583b70b4e)) (q (w 0x19b41b185c10ab2 0x1343a580ab079a 0xc3ea82db1986 0x1f4449687d30026) (w 0x14e443c87c8809b 0x1f22055c0130fa2 0x1e7c43c80ab138e 0x17dc2bd804d0fa2)))) (q (q (q (w 0x1c1c00980010f86 0x15ec08183d88157 0x35e5f98bf88193 0x1f1406a80c9030a) (w 0x4c61c87bd0156 0x35e06a80d68193 0x16b4274833f12a9 0x127c3bd81dd0b6a)) (q (w 0x281406a8281140e 0x1f343df81ef0ab6 0x30e43de87d10026 0x3243e4892d0fa6) (w 0x1f440098585009a 0x1f4c66180ab0f8a 0x21e43e840ab925a 0x2ec43840c98026))) (q (q (w 0xe3445580ff88b2 0x13543cf85390422 0xf242fb80c90f92 0x1efc3e683f3193e) (w 0x181c59c863d0956 0x22ec00188c30586 0x13400987d10e0e 0x24b461c87bd0156)) (q (w 0x12042b187728193 0x43e28bb1174a 0x22ec06481038f86 0x230c59c82c10586) (w 0x1efc3e680ab0e0e 0xc2558c390f7a 0x4c02686070fa2 0x1efc3e681028157))))) (q (q (q (q (w 0x2ce4064c0030956 0x230c16182c10c0e 0x1ff43e88cc11176 0x1f4c61c87bd0026) (w 0xb0c07f4103925a 0x3fe0098c390f7a 0x14342b1818906dd 0x3fc4558669179e)) (q (w 0xb0c45d8103193e 0x33044618b390582 0x1f3405587cb0ffa 0x12ac61c87bd0f7e) (w 0x24b43e987d10006 0x136009804d0c0e 0x134190890f0f89 0x1ac2055cc390f7a))) (q (q (w 0x33428580ef0502 0x18242b185a5069a 0x1efc3e688ab17aa 0x160c2c280030956) (w 0x22243e88c390f7a 0x43e1858d0816 0x2ac02683210026 0x238c08686fc8157)) (q (w 0x158c5a48c7108ca 0x160c2c287bf0f9a 0x1e02081c7d10026 0x764404810d827e) (w 0xd6c463846b0d32 0x40c5f18bd50d06 0x161425587bf0f9a 0x1f4461c87bd0b06)))) (q (q (q (w 0x24b43e9858d0006 0x40e02683210026 0xd7c0008b530f89 0x1f342c681030f86) (w 0xc8400184ab0f7e 0x4c2c18585009a 0x2ac32182c10fa2 0x330c0098c390f7a)) (q (w 0x22ea055c92d0fa6 0x32600987d10192 0x230c16082c301fe 0x1ef438386071672) (w 0x2ac3e880131872 0x1ab435d826a81ff 0x2f3c3d9834d0ac6 0x327c07f88ab0f0e))) (q (q (w 0xb0416188bb0192 0x181c05588c31672 0x30e43de87bf0f9a 0x1f4400980030956) (w 0x2ae383804d0642 0x9540bb83a911ad 0x1e7c39685df15d2 0xd1c03183070836)) (q (w 0x52c26583b7069a 0x13419c83210926 0x1c1c16d80010f86 0x19b449687d30026) (w 0x605587d50006 0x22dc2d38b9d0119 0x1f34047850d195e 0xc843e88c390f7a)))))) (q (q (q (q (q (w 0x330400987fd0f96 0xedc49687d30002 0xedc632408d809a 0x134190808d0e5a) (w 0x24b43e980011982 0x1f5433684ca811b 0x260c239814b0156 0x330404685070b5e)) (q (w 0xc8400087cb0ffa 0xc3e88013009a 0x2ffa000c92d0fa6 0xadc11c4003875a) (w 0x13613a80008027 0x10da046c2b10001 0x185c32b408f86f2 0x118441540ab8be2))) (q (q (w 0x3fe01387748193 0x40e152809f186d 0xa92049c0930445 0x44e0a0811315b2) (w 0xe6c46383fb14d1 0xa92092c8890c8e 0x1a9c2f141a785a2 0x260a12ac8d10452)) (q (w 0x3043d342619332 0x9ae24688fc84c7 0x1d1c444837716c9 0x23fc10242ab8c0e) (w 0xb0c0fe8589030e 0x8164f582048563 0xad60138c9f104d 0xf8c1bb80bd1901)))) (q (q (q (w 0x10544c884190b62 0xa4c50b42c781aa 0xb6e4a0865c85b3 0x38607480e104cd) (w 0x20b2074c29b17c5 0x2082177c83f193e 0x231a1b4c833193e 0x1794528436f9852)) (q (w 0x65403e821686e7 0x117c233875080fb 0xe4e3cc8832832b 0x20c21d3cc1f105d) (w 0xc5c2bc40ff81fe 0x176c09184f50753 0x48e0be853709aa 0x223427a81ed0229))) (q (q (w 0x7b60298130822b 0x13f21d6c0bd1815 0x9c448343c9815e 0xf4e24580aa879b) (w 0x5e6678975002d 0xf7605e80af0e31 0x2bc21c1c38315b9 0x37437b43e5873e)) (q (w 0xfe623a866081bb 0x18b220bc0b90001 0x156c298880d0496 0xf342f681ac8837) (w 0x2f464d8af0835b 0x3e2c8800e8857 0x36606c83290831 0xdba21bc4a504ad))))) (q (q (q (q (w 0x16142c1836f8676 0x12d422a846316fe 0xf34129874f078e 0x111e2ad847b0c0e) (w 0x16b211dc5310475 0x165458a444b91ce 0x116664484cc88af 0xbfe17f83610851)) (q (w 0x10a62ad8c5d14ad 0x94c2f68b950559 0xc343d342ad879a 0x12e42208470861b) (w 0x11864bb862c88bb 0x5600c80150e35 0x1c8408b806b07a9 0x183445540198012))) (q (q (w 0x165425088f488cb 0x146c04385168917 0x127e23a8c06810f 0x1ea2261c5831691) (w 0xe413c84db92da 0xe648e8805048a 0x13960a986810999 0xd0201cc94d0071)) (q (w 0x259445043418296 0x2012284cb650a0b 0x15b64b6853f84c6 0x14922bcc96f1211) (w 0x149607a805f02ae 0x35411882530e9e 0x20141e6857909fe 0x170633788b08b27)))) (q (q (q (w 0xbfa311c5370bda 0x176c4c28ca30756 0x48c0e282430382 0x201412280390012) (w 0x102c29b8b950022 0x94c2f684d50af2 0x1abc6824009879a 0x144111809a8023)) (q (w 0x24023807b077a 0x32dc3a487a70e56 0x338c4908279055a 0x176c26a853715d6) (w 0x4d4005840b0bda 0x201406081390956 0x164c09e8579079a 0x188c3d540099252))) (q (q (w 0x201406082790f4e 0x1e9a004c0091252 0x20142f680c10b82 0x12bc20d404784f2) (w 0x9e402387ab035a 0x242c98579100a 0x146231842a808f 0x2484379841b08e6)) (q (w 0x1d3c1e38447093e 0x20141e680d504a6 0x11c2e680090af2 0xc3427141238f62) (w 0x17b409187ab0b82 0x133c00485310ab6 0xa6c3144047808e 0x11e13c80468247)))))))) (q (q (q (q (q (w 0x2d8c200837f0029 0x3043d387f9099a 0x4d4402866f0c02 0x6b6023853b0b26) (w 0x127c23d80510969 0x31a41794051878e 0x14c409a8629051e 0x1bca0e2c55b078e)) (q (w 0x35430285b11702 0xb540e283cd0af2 0x164c02889210cca 0x243d881ad0f56) (w 0x1d3c402857901aa 0x11c29d83cd04a6 0x1ed2004c039127e 0x2564314403984f2))) (q (q (w 0x2401c40478532 0xe606088268013 0x1ea2028c06f0625 0x6b623984930aee) (w 0x71639589471915 0xab61f7849d197d 0x1e9a17fc57d17c9 0xabc00043bd996a)) (q (w 0x106e0608000879b 0xc9c06a8b5f0f4d 0x6b43dd442b8f52 0x10ac21a84c90932) (w 0x1ebc20582710f42 0x52c33787b50012 0x124c21984c8835b 0x52c33781ad0f52)))) (q (q (q (w 0x10ae50f85aa835b 0x1c543d484310a7d 0x243d781ad0f56 0x15ec09d44478f6a) (w 0x184401584d30caa 0x1eec2f586650ed2 0x1ea40048b45088e 0x6b43d583c70862)) (q (w 0x1584011413b8f6a 0x11cc53b449f8ab6 0x9dc1b7800089a7 0x118c16a8bf10c0a) (w 0x15fc26984b508aa 0x1ec42d3857b0b02 0xf1c22387bb0cca 0x1e9c5a2813b0f72))) (q (q (w 0x1ebc3da81ad0f56 0xd121b7c7a30012 0x2fc430084a70b9a 0x199416a844d0cb2) (w 0x156422387bb0bd6 0x1ee41b7855b0f5a 0x134e3da87a70276 0x1ea419382711229)) (q (w 0x243d387af0862 0x180415981a28863 0x11cc4f886f304ee 0x15ec5e082190862) (w 0x15642ad87ad09a6 0x1ee4445874906de 0x1e9c2ee8b450276 0x6b43d587b50012))))) (q (q (w 0x252c22387bb0cca 0x68e4ef87b88277 0xdbe0d6892f0f55 0x1ea406a8c59065d) (w 0x93401280af12da 0x243d787b10f46 0xa4c602432f8462 0x1ebc3d186250532)) (q (w 0xf1c23184550012 0x118c22a8521065e 0x1ed40d687ab06de 0x1e842f586650c06) (w 0x177413b800104e2 0xcbe09d894d0f4e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,15436669071),(2,32040223829836485148057604),(3,139649050722388),(4,2040039),(5,163),(6,9298226454232768159866),(7,981903480318443653),(8,2150183033198864486649485104529412),(9,1139528366153187381),(10,14631420108),(11,6936696433976565350513),(12,7711666876494755635333),(13,563012082606710829),(15,7674638256168252833927),(17,97926828761958442332684358),(19,139102516093015),(21,1139536064345866327),(23,105007051874326),(26,171520924371703915136817448353763143565330),(28,14227996725),(34,963870385950048393),(35,563017027187785773),(37,9076798001593970188423),(38,1384500),(40,8043708250030116839565),(42,32039854985043497655091209),(43,7305658333200229924999),(45,17593662578695),(46,508963937195270151),(59,66527433515093),(60,38085074302354262623354902),(62,71938096854073946101915783),(66,97926828761958441661038596),(67,5152341175953073646125073592271008),(70,16980090932),(71,68727664648261),(72,67964833663589081705067494736411017220),(73,6530877071554545590413),(75,9076811514592278274198),(79,797226205023707276),(80,139654017433791),(81,262472003489934794403223273538),(82,68725987065885),(84,100067639189659),(85,9445881510652762874046),(86,14228693133),(88,222656809418758),(89,2535600816101920712779843645120541),(95,279807698249713506401535770640),(97,69825297080375),(99,1787975785739886598),(100,9298113844446847803421),(102,4161200147),(107,572018181410316326),(108,51682885427207),(109,25994340335139282386731012),(110,7859137226501591711876),(112,118209782145156),(116,572025879400980509),(117,508963939007627297),(127,1139536064412590180),(128,139100771729555),(129,57127722442533372173582472),(130,16980385975),(133,21104030014093391627327606410210394158),(134,1012721998336611022576197795856),(135,172880724428832864365615287084612636393478),(137,57430950030624209373372557),(138,604184865318429917036160458906),(144,631424986976067800034003714128),(145,563017030878797853),(146,1416267481563093019559529686223381894827294764),(153,67707446749699107198189704),(157,16711884968),(170,125908578640082),(171,216058464477190),(172,2474706541639984282934696663859250),(173,218259904036963),(174,213861857525859),(175,1148541614467752086),(176,34088551882759),(177,125908377288900),(178,170159961016954809447304348015367813546030),(182,1315079681447600132),(183,1315106069726666756),(184,125908511531141),(190,810742502202318980),(191,604183655802143359661023428765),(192,1026919682362613892),(193,8449613206687674122437),(197,74357719601440902302318798),(198,1324114368627269638),(202,954848891298914397),(203,70126220964835477874401430),(204,77380661294731186580938902),(205,1040435979809603719),(206,819750800968704134),(207,563003285440143392),(209,140202162323580),(210,572019281996038231),(211,105016045355165),(212,57179973926935),(214,16711950504),(216,4685941425714160517175),(218,216060880781411),(222,16913375373),(223,1806001728584532012),(225,563017031214661709),(226,756683909215559750),(227,14647106646730057334788),(228,68727060734029),(230,100066363441206),(231,851269400552153231),(232,572019281995743291),(233,102266259734690),(241,9445800444208994566304),(242,3691249671),(243,108313439240333),(244,76171329691790631067287748),(245,4612235519711112503325),(246,8191250689517230866567),(247,314474553374970577862586286109),(254,30239925592079),(256,139103724535895),(258,38387453335714109019439118),(262,120409141018781),(264,76775866388575340004491462),(270,125908578640077),(273,6530877071554545590414),(278,37480611392548597035008028),(284,117658213859381),(285,563012082606972981),(286,118209647976595),(287,468427692728123400),(289,837769598330101906),(295,549700692219197857197966205078),(298,67101913865685123478986894),(299,8523395679932774629508),(300,34156065568772145859969028),(304,4685981958661636603974),(305,14228455477),(306,999917328870719671),(307,9798992004),(309,1126023616599310493),(310,9445867977310804901995),(313,9076811516241478590614),(320,33539064520726),(322,67625804152854),(324,345768760463617651092488225789672057913512),(325,628949711360505988119847649435),(326,67),(328,14905446626656480772125),(330,170159130188563171226741929090170740588548),(331,941318850158116972),(335,1499188),(337,103915996954786),(338,103915527094429),(340,9445872475962495828130),(341,21104029996758604189170456233704349749),(342,137453652074683),(344,4685941425712012869679),(346,139096342003799),(348,32989040255012),(349,1002769818758124531896023531573),(350,1842008532686258180),(355,309517050156031036428818767925),(356,1139537164662710374),(358,127005875388551),(361,140202431127709),(363,14363033768),(364,68725651234869),(365,631423777755140872551546732710),(369,140754468765853),(375,139652339761278),(378,558512880086581315),(379,1010193228048634083570570797104),(380,139646433435753),(381,8275537589216073184806884866637890),(382,126454307012661),(383,4685981960860727042145),(384,76171329691790631067328708),(385,950348591616016516),(386,4686036006805034360880),(390,116559507660869),(393,119860593524904),(394,11953940565911115702276),(397,76473634987712128990503090),(398,73753182891143744275644557),(399,125358017388676),(407,1148554805452447776),(408,12027736550504854511622),(413,563017031214342189),(414,126457663250566),(416,140752589619415),(418,71335183677961896652873934),(424,8781690611216795689105),(425,92369446412341),(429,15053020595190753755202),(431,1416267480067650652310865052586768851905495086),(433,139104060448925),(434,16644374633),(436,126458200227942),(437,3210111805282712813596),(438,7181500513),(441,125908511531204),(442,57180846399558),(443,563017030140936269),(449,131406673617037),(455,9003056068993060839629),(457,1139537163924217958),(459,963886879765110888),(460,38387453479846891496267846),(462,139104999973045),(463,69826572378191),(465,4239536171769933726358021562695837),(467,1139533865389334624),(468,9298226492169678004396),(470,32039854985043497655377926),(471,6509740049),(472,571993285661066193087746924678),(473,9408807865323961450646),(478,14228455580),(479,53332018831392),(482,4169459613798752854093),(484,30225580730828577084637190),(486,12684861492),(489,9445881510652964200638),(491,15034097808),(492,1071984270166769830),(494,1842020080779960352),(498,2576145826152643252828758960783364),(499,14351972260597132320786),(508,53332421566486),(509,572024230469156911),(512,14497259716),(514,1099002018566676676),(516,138005085618389),(518,563017030140862524),(519,21104030014093391959391525982865735735),(523,1474589),(525,1474645),(528,136353804877944),(530,999917878962077846),(532,65289853135177458511552572),(533,38387896287285699439886383),(539,9408879927867479441540),(546,441403896880578610),(549,633882125531103658045120053311),(550,1153061708849963198),(551,8449590689239293116622),(555,9445881510652964102334),(556,77380587534781988810170528),(557,544991085953859592),(558,168797668231353641805062934865283362586652),(560,8412471971076014571580),(562,2576170584953502769928000296812610),(564,68725986926624),(568,2515281262251981731506388558430236),(578,311992929976338370547801489474),(579,8191340761509778399374),(580,4021673968383801278492),(581,77380661434359820211380431),(586,9408956494009484279928),(591,802222928558244485494326558790),(596,1148557008704282786),(609,2576175538829833561149505236582446),(619,15436906723),(621,136903493222486),(626,633901772974222062693402157140),(629,8818012098225100079126),(631,77379554490081817144852624),(632,2617507847),(635,1062977070777794724),(638,247607957346947703477347958790),(640,876598),(642,14647012066189342318596),(644,540389502315041636290327342778908640903172),(645,218257487446025),(647,9076811516241478590662),(648,62870636653085369849487502),(649,1103503968993730758),(652,76473561164686140237529182),(654,14228562004),(657,572019281996062807),(658,30830043618117893535039510),(659,7637744768020833730696),(670,140202833797333),(675,887312491423703173),(678,66527634972742),(679,140754468577453),(680,554003234286264358),(681,7637744766371566289032),(682,4169432579004298559535),(683,74962477623119650682880150),(690,17114603728),(692,218257487732742),(693,95044010341329601374929254623180611507788145419075642),(694,16711868584),(697,75566940564456010818404530),(698,10847144912743133528070),(699,572019281996005463),(709,161084158263305),(710,572025879132741702),(711,110621398517234025747955790),(712,118761551667333),(717,508960089374457885),(718,139654017630414),(719,5152301558848911588035202412298375),(720,131407076245678),(721,139654017433774),(734,69827377741871),(737,8523409190731657134287),(748,53332153065494),(753,8191210155471317213326),(759,30830043609106845251190788),(767,1013430327178821792),(772,68725852823612),(782,8191210138978240045198),(784,37782953708079925550268453),(793,9445872513899808186556),(795,140754468831420),(797,3837386676579804168214),(806,123709488275639),(807,1148555359436914863),(809,1153061707440677047),(812,1153061708313116862),(813,70126220951342823417462991),(815,9408979014206107541666),(816,51683154124822),(820,69827377619015),(821,125908578656469),(825,1751936540138848260),(826,8191210140627708854419),(827,1769950938648330244),(828,1787965337157812228),(829,999903581418209422),(830,1751958533056086060),(831,1823994134176776196),(833,69827377856604),(834,77078356178959722744570018),(835,67102135271651103778979985),(836,572025878663061551),(843,3318049),(844,3350817),(846,3219749),(847,3252517),(850,3252519),(851,12819202210),(854,1769972931565568044),(856,1783483730447679532),(857,14499618272979467206722),(858,1819512527466643500),(859,1842030525603495980),(863,3285297),(865,3350833),(866,76473782489599975722582173),(868,1013428677307007121),(873,3350847),(875,122106193763040056773656620),(876,3219781),(877,3252549),(879,3187015),(881,3252551),(882,105009669398583),(883,14942340130748496445506),(884,14647120165776485146642),(885,14610298737421724516418),(886,172884047579947012705542453907416873484292),(887,118211795779765),(888,53332018872397),(890,4686022491057880162372),(891,92368775725188),(893,69825498677327),(900,1787980734951243780),(901,572019281995948054),(902,963850593599782998),(905,7822266250304190201940),(906,572019281996030039),(911,8275537588913694137928542201675842),(912,927853683961716870),(913,11274985526),(916,7268863930842488119430),(920,1117012568181407864),(923,563017031214538821),(925,2150158270771006118243477641109550),(930,1013422626637562001),(931,572025875844210733),(935,1491011),(942,468430992672546863),(947,15053034108739421585474),(949,544994935452770340),(951,307042076661112988413951754284),(953,172884213774033588250157791994859550687277),(955,77380661434351023514378446),(959,85770027999260),(961,1153060607123431581),(962,9335065915678608588957),(963,69827377635407),(964,6936754982421794078865),(965,7047385907268150313105),(966,4169432579004164341805),(967,609138438975003871658447847592),(968,76473782525628771802038429),(969,14698553488),(971,1153045214363582679),(973,1393962651480716968004247238120805484133056534),(974,756672915240050772),(978,1112515566226948150),(985,508963938873499696),(992,9445872513900345065676),(999,609133602644441471966393925640),(1004,14227628085),(1005,468430990793498671),(1009,1026920778988101686),(1011,9445872500154771120212),(1012,123616465476733269268643844),(1023,1153060606586691772),(1024,9298172441277567565878),(1027,68726724984891),(1028,544997684566949905),(1032,1116972980930379896),(1034,508963939007627272),(1036,77380587606819239265419426),(1042,38387195225429858958237718),(1051,16912932988),(1059,1035947775090065607),(1064,5172623584951930275257692554887330),(1066,508967238012370989),(1072,9445872495206566756540),(1078,1765480327390117934),(1080,38388006873148707509223452),(1082,32040297616812779986280454),(1091,9445881440825787473975),(1092,69827377741886),(1093,68727060832285),(1095,2109620692289528204238051195559940),(1096,140200551743650),(1097,38387859393796452441759781),(1098,69825095983126),(1099,139102718173394),(1101,67624126308374),(1102,51682885394454),(1104,34088551882774),(1105,1153061709319864533),(1106,495453140528439366),(1108,136350247354464),(1109,262472306053458114634320543810),(1110,14362001462),(1114,17114603736),(1115,4464621033075656753200),(1116,12818825270),(1117,69827377872990),(1121,69827377872958),(1122,102266461036706),(1123,262470492037476332793191841836),(1124,140202833264782),(1125,5839044627),(1127,572019281996005438),(1128,102266460979345),(1130,69825498669118),(1131,1139534415481462938),(1133,572025878662783005),(1134,563012082607030332),(1135,53198639728292136364343429),(1137,69827377725500),(1138,62128917299232),(1140,134154915864789),(1141,57181114777617),(1142,2271904730338006202848682145497134),(1143,311992929939422362203222278210),(1145,34088551882790),(1146,9445881522749001547998),(1147,6912925715),(1148,572010484829143110),(1151,468430989786751023),(1152,62128917299292),(1154,117661570228358),(1156,16711860310),(1157,62128917282848),(1158,572010484829044791),(1159,47833453936695),(1160,8560320698775009263749),(1161,1148555905367113890),(1164,30240126844950),(1167,12080873557),(1169,495453140528291910),(1170,508966138500735047),(1171,62128917282833),(1173,563017031214735452),(1175,92365487046688),(1176,11275083857),(1177,66528037576771),(1181,140202431103133),(1182,73753035317191154129543332),(1185,62129588469808),(1187,11275468809),(1190,2039893),(1191,314470321470415540720478142508),(1193,468422195371114503),(1194,47834259308599),(1195,572025879736918108),(1197,57181383213061),(1199,1153060604573180061),(1200,47832446869511),(1201,47833453879334),(1202,1787965339640979460),(1203,12617752716),(1205,563003285440167968),(1206,16711868629),(1208,125908578640005),(1209,140204511600855),(1210,103364831715475),(1212,1144031964371361887),(1213,1099005867796832419),(1214,8302007728900203405472),(1215,4058752127208035762198),(1216,508963937195270152),(1217,572024230469492830),(1219,69825297096763),(1221,9076811514592278274246),(1223,9445881521099733999806),(1224,6308945939),(1227,8781695141208258961583),(1230,563017031214735420),(1234,56631157776406),(1235,9334836222201068519581),(1236,1035944471051493460),(1238,125355600846953),(1239,9076870067985376133286),(1240,9002979498995114180641),(1241,62129386848273),(1246,4686017992406793510960),(1247,1130522268155822230),(1248,752698978908615518205776330785),(1249,6494006103054195196039),(1250,139100905914530),(1252,77380661402821421431185430),(1253,139102919516317),(1256,53332421550148),(1257,572010485097168925),(1258,4686022496006420889647),(1260,1139534415213011140),(1263,17114833111),(1265,74961370777932934717407352),(1266,69825968529475),(1267,9445872502350774812829),(1269,69822679752751),(1270,1148557009710989502),(1272,1153061704957296797),(1273,8191322747111268819079),(1274,74357719601440902302277839),(1275,508960089911697440),(1276,62129588469840),(1277,33539064520742),(1278,4685981960860727042128),(1280,1135032458007085123),(1281,16912310332),(1282,572025879736918076),(1283,32038784983802034472189980),(1285,4649056922774018572332),(1286,1301576577401798660),(1287,7969952822024494907549),(1288,495453140528324615),(1289,8389484636),(1293,224854557499398),(1294,1117010915222388856),(1295,69827176046639),(1296,10805444636),(1297,69825296998447),(1300,495453140528414807),(1302,11252991316006586122306),(1303,30239858483222),(1304,68725651152941),(1305,14228578388),(1307,68723436593188),(1308,468430992672809039),(1311,2515281262251981704483690610999300),(1313,1153060605445709988),(1314,140754468380836),(1316,77380660763244850986926135),(1319,4685981958661636546582),(1320,134154848739524),(1321,572024229395554336),(1325,108312969494662),(1326,57181114761233),(1330,69826370846779),(1331,116557896908809),(1334,981902380337037398),(1335,614092616688596178395094204566),(1336,9076798001594171441302),(1337,50583642480708),(1341,1117012568180719693),(1342,999917878961684551),(1345,9003038048546364965068),(1346,122408425186410819356295234),(1347,119688342092277903713206338),(1348,1004420928631717972),(1349,4612194982366664065072),(1350,123159329734855),(1352,53332622442513),(1353,139102583586937),(1355,14362673237),(1360,77380661420849021262217422),(1362,572025879736934462),(1363,69823657410009289765077124),(1364,923341288442667153),(1366,6493974569610130817159),(1367,139654017458350),(1369,2147663879),(1373,98531291680774055686422596),(1374,57180980633668),(1376,468430992672677956),(1378,17614360195764928077450771906454241284),(1379,2150170653798176453410861072367660),(1381,7674638256168252850309),(1383,131407076188294),(1384,6510329873),(1387,572019281593229374),(1389,62129319985231),(1390,131406673617100),(1391,11275280489),(1392,9003056070092773425261),(1393,100616589467780),(1394,9076770979996407218326),(1395,140204712829085),(1398,51682885648439),(1400,262471701406067351385574752260),(1403,62129386864657),(1406,3910993502292410744876),(1407,1148557009710727263),(1409,69827377520690),(1410,77380587539281740146843854),(1413,136349106503689),(1415,572025879736934494),(1416,8301967182757513920662),(1417,5839020054),(1420,1153060609606975645),(1421,15301812329),(1422,1153061708313141438),(1423,508963388580823108),(1424,1139548160517644476),(1425,30830043577577798159613956),(1428,9076838537839242788999),(1429,1153045214564909213),(1430,62128917299217),(1432,1130525566757953671),(1433,9408884439714182652111),(1435,134154915848339),(1436,4612235519711716900941),(1437,123151745458229),(1438,6980034627),(1440,1153061706366836926),(1441,134155117199573),(1442,15436415081),(1443,508967238012108817),(1444,309519165997544756919495245870),(1446,83016819294246),(1448,7932987261437885997188),(1450,1148557009039925461),(1451,2535581007851001123897026340339718),(1452,423386197419933718),(1453,981901280825409620),(1456,2147663877),(1457,1153045214162182304),(1458,2576128490155799620174094440783916),(1460,1139506374109274257),(1461,4612235519711314026566),(1462,3837359668177857462295),(1464,15436030057),(1466,140204712902839),(1467,563017029805056045),(1468,563000534513369133),(1469,16040902799),(1471,572025879535558743),(1473,311992929939435873002104389698),(1474,9335097462319832539309),(1477,5192928265382676990855906528378902),(1478,495453140528062471),(1479,9261373532570816012438),(1480,53332421533776),(1481,549493036716564530),(1483,9150598490336890331256),(1484,1076422440597127248),(1486,508963937866604583),(1488,138005085593796),(1489,20605326119329653072614739004164243522),(1490,69826371084375),(1491,98229908794118235862171714),(1492,73753182904656193365115084),(1493,139103322169557),(1494,125357547167876),(1496,2576128491667288936085707345477676),(1500,15235457220),(1501,53332622811168),(1502,10884056434532395089986),(1503,136347495702609),(1504,508967238012510256),(1506,1076480171736342663),(1507,572013781216305199),(1508,14228357173),(1509,130303739035805),(1510,2150173130585465956269840052797468),(1511,4686022496006420889679),(1513,119687567288493311217205314),(1514,68726725238869),(1515,47832917008437),(1517,279808000370424893023302664236),(1519,9076870068535266394247),(1520,4685932413567103328260),(1521,69827377856572),(1523,1013428127954239645),(1524,508963389252026455),(1525,468430992873914404),(1527,117661972742198),(1530,139105067008213),(1531,37783470270965980770877486),(1532,51682885427238),(1533,572019281593335895),(1534,279807395833728110513388732462),(1536,9445872501804441993429),(1537,17614218290707897049534109230584750124),(1539,563003286044237904),(1540,1148540514217672758),(1543,572024229798355023),(1545,247613398103503846055725809668),(1546,1013428127954239648),(1547,21103644603738431038246131261432184836),(1548,68725584339012),(1549,10804756496),(1550,69825901322327),(1553,68726725271643),(1554,1842020080779714564),(1555,68010120926460533521105029),(1556,68726724976693),(1557,539804123523457941504101761078),(1558,391858251249393671),(1559,123156644495414),(1560,10805313564),(1563,6494042131851214160008),(1567,604179726792891799808189907024),(1569,51133398310982),(1570,17046683702),(1571,1324114369768120326),(1574,1117016417612955768),(1575,9445800442560935207072),(1576,9408979022453317312672),(1577,62870636630557474967060496),(1578,32039855016569795229794310),(1581,109407246106679),(1583,2292169807571370293487072987627524),(1587,574473998380395573308752715798),(1589,9408915964910768808070),(1590,631424986976103888759909777558),(1591,797199263834374224),(1592,2535563671855448907461402672087084),(1593,4649056922774018555943),(1595,2555846079644826301157929310846998),(1596,1153061707440652445),(1597,120407261945996),(1605,468427692258238472),(1606,126457864577158),(1611,633901773675072221308079308945),(1612,9445579739237803376800),(1613,51682885623830),(1614,136354743648361),(1615,712789),(1617,76775866388575340004229286),(1618,100063679160374),(1621,917558),(1622,8191250689517230932103),(1623,69826370822199),(1624,4169459613796068098093),(1625,311994441502579288907440308268),(1626,11275567189),(1628,9445746397715132317841),(1629,77380403053821106177941624),(1630,116562259910788),(1637,139102718173331),(1638,1148557009576845474),(1639,846764701413154949),(1640,8191286718314249896081),(1641,62568921720526574835605640),(1643,508963937866588197),(1644,1076430136238858262),(1645,122106193731488467680346156),(1648,1153060609606721693),(1651,1130537661385842884),(1652,423386197420032007),(1655,544997684701659216),(1657,1031444175731146949),(1658,139103723774005),(1660,14227767350),(1662,15033172022),(1664,10469425205),(1665,16643981366),(1671,1148557007496052904),(1673,9076838540037728886919),(1674,100066027552821),(1678,53331481591837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c42e9817d09f5 0xe041bf854107fe 0xacc15280810132 0x5f6037809f05e6) (w 0x4c412a80450135 0x129c0418b4112da 0x1da459b817d0626 0x199430182710012)) (q (w 0x4ec2ee82770bd6 0x1d2439582d305aa 0xcbc09a8139027a 0x25343d381ad0f56) (w 0x1ebc38a84da808b 0x1143dd87b50012 0x25343d381ad0f56 0xb5c13b8d0e808b))) (q (q (w 0x11602287b90ada 0x1ebc02287150f75 0x6b43d587b50012 0x1ed2022c56d0f52) (w 0x1ea43ce813b9116 0x5f605d80450f6e 0x1eec0be813b0345 0x2b9c4ef82d68277)) (q (w 0x129406f867482fb 0x6b60a181a385aa 0x1eb432e855b1731 0xc6452881710b7e) (w 0x9c62f9845f0f4e 0x333c0b8828f08c1 0xb5e157841a84ef 0x1c413b87a712ce)))) (q (q (q (w 0xb5425282710286 0x1ee456f81ad0dee 0x1ed41e3874902fa 0x1143db87bb0276) (w 0xcbc493872a865f 0x1ee416a84a504e2 0x6b437b83c702fa 0x1ed402287b715be)) (q (w 0xcbe3dd813b0e92 0x394098804f0aad 0xcbc16a84a50286 0x17cc3a484ab008a) (w 0x10f2197c7bb0276 0x16fc2e7842314a2 0xb41d28a8d0cba 0x1ac12a85530132))) (q (q (w 0x1da41d7872b0106 0x12842f984ab008a 0x3940d186f70196 0xc4c16a81430766) (w 0xfbc49d436f8e92 0x4ec3a4832f06de 0x1e6c3da432f8f76 0x1e8c1b584af06df)) (q (w 0x226c23a84790f62 0x1d240be87b91142 0x97c118836e86d7 0x189c0f08a0b03f6) (w 0xdbe3d887a30c56 0x282a20dca2f0aa9 0x2fdc31685ad1462 0x3541b5841b06de))))) (q (q (q (q (w 0x1ed456f83c700ee 0x5f43dc87b10f46 0x1d243dd80450f6e 0x1ea423a84790276) (w 0x24c425a436b865e 0xabc13d436b86d6 0xdbe568872a855f 0x22742ba83231779)) (q (w 0x1ed406a8be90832 0x1ea43d887a301b2 0xdac2318455065e 0x4ec3a4817d0f72) (w 0x258404844318f76 0xd6c06a8b6101ea 0x10c423c84af17a6 0x1ea41b5845508c6))) (q (q (w 0x1d240be87b9065e 0x1eec3d887a30276 0x11e41ee835a8123 0x110425787b10f46) (w 0x1ee4134800108c6 0x4ee3d0847316ea 0xc4c02782710ded 0xecc09887b515be)) (q (w 0x39c0d182d304ca 0x1d2402287b7059e 0x117c3d383e908ce 0x1d240a18b750f72) (w 0x5f65ba87b908ce 0x11cc256813b0f52 0x277c549413b8f42 0x27a0d1c0450f6e)))) (q (q (q (w 0x5c4f880e30126 0x165c1a840938286 0x1ebc04982a505ce 0x9c63d0876917d2) (w 0x2645658ae30225 0x1da415282ed0102 0x129c02842ed8286 0x1ec09882230132)) (q (w 0x1da4176801701c6 0x1461698143059e 0x1ebc02489af0301 0x2fa404a81f11386) (w 0x1f4037838103a6 0x129c32880fb0626 0x1ec098812b0446 0x1da400b8ccf01c6))) (q (q (w 0x50c13482cf0bea 0x1ed203ec05105a6 0x9c2071c2eb04e2 0x1d2407187b500fa) (w 0x1ee422f87a708ce 0xdbc3d0813b0346 0x24c40be407d8276 0x1e8403e87a9094a)) (q (w 0x1bdc13b826280fb 0x4493872b00f6 0x9a40d681310f6a 0xb3c0a184a501ce) (w 0x1ee2071c07d0f42 0xa7a071c0e30346 0x38c3a4812b8172 0x4ac3d040e38f42)))))) (q (q (q (q (q (w 0x5f60718a968277 0x24a0d1c4a719a1 0x50c0288099039e 0x1463b4806f013e) (w 0x1441bf843b0801 0x339a028c0450956 0xb432e80938b7e 0x2b2c04a843b15ba)) (q (w 0x68c12a8ae300d6 0x14418984a70106 0xb4c3da89270e56 0x1d240be87a70286) (w 0xb3c03e80e30276 0x12ac04887a10bea 0xb63dd80450ed2 0x1a1c0408c2715c5))) (q (q (w 0x234417982b3054a 0x126432981510ed2 0x199c167898f0c32 0x1eec2fa802d0f56) (w 0x1eb40b1843880a3 0x169c190855b04ca 0xdfc1b28947069a 0xedc5a0831318f2)) (q (w 0x19642bd80510996 0x194c4c784990b9e 0x1eec2fa82cf0cce 0x1eac08287b902a2) (w 0xbca028c045005a 0x54456f8c6f055e 0x199c16a86590af6 0x14401687ab0932)))) (q (q (q (w 0x14602287b70f76 0x126402883b70995 0xb43d5866702a2 0x12643dd40518f76) (w 0x199c265802d0f56 0x1f601687ab0f76 0x1cac4a381370f9d 0x11342e7831307a2)) (q (w 0x2b7c16a89731682 0x327c3d484910be6 0x1eac33380450f6e 0x1443a487bb005a) (w 0x1eba048c07d076e 0x9a42cb87a1110e 0x1eac33387690546 0xbcc20b87bb005a))) (q (q (w 0x19642bd85ab0432 0x1443a487bb0cce 0x2b7c03e84bd076e 0x1143db842f0f52) (w 0x2443d3802d0f56 0x1eaa028c7bb05aa 0x1eec028802d116a 0xb601687ab0296)) (q (w 0x1ed2028c5bf1741 0x37c37b402d805a 0x2465e6895680fb 0xb0c1af409f83de) (w 0x230c6578b390902 0x38e3038ba51176 0xfdc3d385e1080d 0x11c209bc3db060e))))) (q (q (q (q (w 0x239425a8b910222 0x12d2088c7b10f46 0x15742d2811107ea 0x4143d5813709c6) (w 0x281414187b90b76 0x160c30789870c92 0x2ff45b287a1005a 0x160c2d284b508a6)) (q (w 0x1e8c32486450b0a 0x1574016852f0f62 0x44602287b70abe 0x183c306863f0ad5) (w 0x3e403886f6826f 0xe3433f80370e42 0x16ac51188c70d6a 0x2d408f8119026e))) (q (q (w 0x1e8c12684e102d6 0x16cc2af855d0f62 0x1d2415b860f0c1a 0x4d43dc8111018a) (w 0x1edc016852f0972 0x288c2d540b5808a 0x2d411681378b0a 0x314307855f0f62)) (q (w 0x1edc016852f0222 0x247a05ac3c7008a 0x1ee405a87ab06c6 0x300205ac2450ab2) (w 0x1eba062c42f0cda 0x17342bd857d17be 0x5c59085190b8a 0x4e43958749056e)))) (q (q (q (w 0x4d42f0802d165a 0x3143d588e50223 0x1e9c3ce87a90a8a 0x1143db84d9016a) (w 0x2d62ad87b90ab2 0x2dc51f89651565 0x12ec54384670276 0x1ec43d181390b36)) (q (w 0xb423b847d078e 0x26c5658068818b 0x1d24062826080d3 0x2540248c8c8277) (w 0x58e001806d0a22 0x14c0018c8d00d1 0x2f0400182190262 0x9840a18473038a))) (q (q (w 0x16bc32382bf0276 0x1ed42be83210a0e 0xc4a034c02d0f5e 0x1ee44e582b71552) (w 0x12d409c845f0e92 0x4ee1e3814711ca 0x4ec23b847d18a9 0xd1c1a6830900be)) (q (w 0x1dc3d481c5078e 0x1edc01687a30f62 0x1ea419987b5008a 0x1edc190806900ee) (w 0x2e9c25a413b808a 0x1a0c3da83c7093e 0xc843d887a30b1a 0x5a0b5c13b005a))))))) (q (q (q (q (q (q (w 0x4e40bec749056e 0xce43da81471216 0x5ac3dc879d0f52 0x1edc1908069038a) (w 0x12e20b5c13b008a 0x5f4062c139018a 0xce43da83c7028e 0x7143dc879d0f52)) (q (w 0x1143db832100d2 0x39c089417d8276 0x5c13d82e10206 0x68e0a683390dde) (w 0x68c3d4897907c9 0xd34183805900c2 0x1ec43d183c7068e 0x1e9c0e2863d0ed2))) (q (q (w 0xb419083750276 0x1d2422a804500d2 0x4ee0b5817d08ce 0x1064476878716d9) (w 0x1ea44bc8b7f0d12 0x68e31e87b10f46 0x12b435987170b1d 0x25d437b41cf8772)) (q (w 0x1f408941ef999e 0x7bc08181a700d6 0xd3402c814d0ed2 0x4ec0d18339039e) (w 0x181c23384550e92 0x7140b5837502fa 0x1e8c016806909fe 0x2a0a034c3210f62)))) (q (q (q (w 0x29440b8831918f6 0x1e7203ec14100d6 0x232c14a413b80ee 0x5ae030805f0686) (w 0xc4a02ac8f700a9 0x115425b417d8946 0x71647b850a8347 0xe7c12c847f013d)) (q (w 0xd3439b83291826 0x14d430383cb1366 0x163404f8084839f 0x55c384832908fe) (w 0x4fc34886930db2 0x1ed41cf8535039e 0x1ec43d180bd015e 0x327c01681090956))) (q (q (w 0x1b5a04fc0450f6e 0xcec4ce82fb0526 0x2ce41ad41cf8c0e 0x1ad42de858508fe) (w 0x1a840e7816f146e 0x34c0678c250cfe 0x405e86070676 0x1e8c06a87a104d2)) (q (w 0xb41cf85350f62 0x305a067c0450f6e 0x73e2c684191196 0xf220f7c5850855) (w 0xcec1498233140a 0x2bc33c42558c0e 0xd0c0f782550d62 0x17c303833b039e))))) (q (q (q (q (w 0x73e29a839f1626 0x96643980271045 0x80430f82750275 0xc9c29681b08277) (w 0x1444094878a8363 0x2094c6a70452 0xf041a742018a3a 0x9141214229811e)) (q (w 0x94612880008487 0x2130c5e90001 0x5d400042698bce 0x5e60bc800082eb) (w 0x9ea0bdc17b0001 0x9140c04271848a 0x2a612280a88303 0x211ec23d0001))) (q (q (w 0x291400042458dde 0x9de521800084eb 0x213dc39d0001 0x2e1400042838f06) (w 0xa8e1548000852b 0x2082000c17f0001 0x206a0bfc8290012 0xe6c45542a98182)) (q (w 0x181c3238889055f 0x1ea4154804c859f 0xbee04188de85db 0x308c13f8a1f0e75) (w 0x230c5f18bcf0b52 0xcbe3038b391176 0xd3e0bf8c9f1065 0x10621a8c5f314e1)))) (q (q (q (w 0x38a1b5cb5918ce 0x14d4413436f96fe 0x4ee09d817f073b 0x206a1eec17f1042) (w 0x4ee0bf88210276 0x3b433c8bbb0dd5 0x200441e43e5817a 0x1fba1fac82b109a)) (q (w 0x4143d043f7906e 0x32945a344178f56 0xbcc11587eb0e5e 0x19b43b881cd138a) (w 0xfdc20b8c2f020a 0x7cc16181f70406 0x7bc08541cd857e 0xa4c34186fb096a))) (q (q (w 0x181c1e3853511c6 0x7fc10188f28217 0x182c2ad800483ff 0x105e3158b790c5a) (w 0x1422215c9091075 0x1d3c23e8a87017a 0x20945f0443184a6 0x11ec06a8bf9121a)) (q (w 0x1952226c0bd088f 0x248c20944619122 0x104e23c857f065a 0xa7c3d0840f0f69) (w 0xb45f186070c56 0xfcc3ce87a30f62 0x128664f879c881f 0x26b42fc84d50315)))))) (q (q (q (q (q (w 0xfa40aa89ac894f 0x283c3a444b7885e 0x1cac147829b02a6 0xc1c3d689b30852) (w 0x10043dc82610bca 0x10bc1f488970806 0x26ca214c7b5096e 0x17943d644b7860e)) (q (w 0xf040b580f4897b 0x1a5c40485ad027e 0x1aa40ec8563053a 0x161406b818d10ea) (w 0xa040d8839f01c6 0x1e8c3d887b501aa 0x1e8425084ab07e6 0x35e01684290f52))) (q (q (w 0x12045b281e10ee5 0x3642c6890f08fe 0x1e8456f80d70652 0x12ac1f987a30f62) (w 0xb421487a90942 0x73c04f80f481af 0x2f401687b10f6a 0x33c3da409f8942)) (q (w 0x1ea4250829f013e 0xa6c14f409f8852 0x128406b809f0e92 0xb1204fc4290f52) (w 0xf8c369841501aa 0xd7a06bc8ed0e3e 0x22ec06b80cf0cc2 0x1ec43d184a1005a)))) (q (q (q (w 0x1ed2067c3270646 0xdf4067860906be 0x27c5f186070c56 0xfcc25584a1005a) (w 0x1ea419187b10f46 0x4ac5e640cf8852 0x12ac3d187b10c12 0xb4303862b06fa)) (q (w 0xa7c15d871c81c7 0xb425587a30b1e 0x954502840e8257 0xb043d080e30256) (w 0x2f8c303862b06fa 0xfcc250802d013e 0xca419383230f46 0x103a071c4290f52))) (q (q (w 0x4ae5e68a050172 0xc8c3d885bd0c12 0x18ac1be84ab07e6 0xb404f8be30c0e) (w 0x1e8c21487a90942 0x33e07180cf0f6a 0x1e8c3d8839f0255 0x2f8c1be84ab07e6)) (q (w 0x181c04f862b1886 0x10a43d484a1005a 0x33e06787b501c7 0x103c35a832904a9) (w 0x28142b1858501c6 0x182424086e70f6a 0xdf406788890c8e 0x181c04f8be30c56))))) (q (q (q (q (w 0x10a43d484a1005a 0xa7a04fc7a30f62 0xa43d082c5146e 0x1b34623881517f2) (w 0x1acc57886a50a16 0x14d45fd84550dd6 0x264434487a30f62 0x11ec30383771112)) (q (w 0xa6250809f0f56 0x35c43882930c55 0xca401488ed08aa 0x2dfc3d187b1064e) (w 0x181c1bb88890d12 0x1284334847b014a 0x129a014c09f0f56 0x303c5b687af0a42))) (q (q (w 0xa7c1f2838d0772 0x10643d083e301a6 0x2644014890d11f2 0x2dfc303847b0af6) (w 0x128420587a30f62 0x942014c09f0f56 0xa401640cf82f2 0xc03683b08053)) (q (w 0x93c098811f009e 0x39c2398143085a 0x80c3d088bb0bf6 0x1e8c3d882bf16ca) (w 0x7cc152845508c6 0x1a4132404f8ed2 0x11cc21885330f42 0x1adc0278889024a)))) (q (q (q (w 0x181c529846306b6 0x35e3d884550f46 0xaf40b8803701b9 0x1e8405e80af0f5a) (w 0xd6c06b87470ace 0x2f8c315846308aa 0x1d2401487a907d2 0x294c3d887a311b6)) (q (w 0xb404f87ab0c0e 0x564299806881af 0x16243d0824704ca 0x191c23984310146) (w 0x1e8c3d8804f1112 0xa643038a530f52 0x1e8c3d888c7125e 0xa43d483e907e6))) (q (q (w 0x27c3d5860714a6 0x11dc0d1404f8532 0x374234804e81bb 0xb446d874901ae) (w 0x1ed2027c09f0f56 0x1e8c01684630216 0x191a06bc09f0f56 0x2f3c46340dd83fe)) (q (w 0xf1c0f784550c4a 0x1e8c3d887b50216 0xa64303809f0f56 0x35e01680d715be) (w 0x1ed2071c49d02f9 0x22ec44482030986 0x2f8c3158455095e 0xb4303804f01ae)))))))) (q (q (q (q (q (q (q (w 0x13e3d1809f0f56 0x23941e384bd1361 0x1ea43da8adf140a 0x1eac01682930052) (w 0x18840b740d7813e 0x11f454380a30d3e 0x18ac23180bd01ae 0xa4c4038233146e)) (q (w 0x1e8c3d8804f036e 0xa404f87ab07e6 0x19e2027c02d0c0e 0x2d9406681e5016e) (w 0xa7c54381e10f42 0x3474341862b0df6 0x119c09c80a513a6 0xb430387a30f62))) (q (q (w 0x172c06786a68147 0xcd4044842d0262 0x33cc37b80e301ca 0x9140008031070e) (w 0x50c11e820d023e 0x1da40518749079a 0x1ea41f4809f0f56 0x13e02782610052)) (q (w 0x28e0278ae70f71 0xadc052c14d199d 0x26b41838a5d0e56 0x17841f48171080e) (w 0x13c3dc809f0f56 0x27ca05bc0290f52 0x1cac18b872901c6 0xb9456f89b30002)))) (q (q (q (w 0x9143da830705e2 0x1ea42f087690506 0x13c3dc82b70052 0x17142b887908003) (w 0x4c421686a705a2 0x30fa067c14307d2 0x1da403d80cf08e6 0x14d403483c70bc2)) (q (w 0x13c3dc809f0f56 0x33e01487a901ca 0x2f411f84770dd9 0x251c09e8ad1124e) (w 0x14d43d187b10e56 0x1ebc2ac89fc81af 0x1a9c2fb806d03e2 0x88c0a18131085a))) (q (q (w 0xe0404c41258ed2 0x38c472806f0222 0x6042a2812508e6 0x35c03d80cf0446) (w 0x25d437b803701ca 0xf1c29a80690286 0x1eac1f485fd0ed2 0x2dc01487a9013e)) (q (w 0x1eec02787b9056e 0x63da80010146 0x1d243da83c70189 0x604f87ab0002) (w 0x4014c0450f6d 0x1e9c060827a8003 0x14a417f404f8002 0x23415b83528133))))) (q (q (q (q (w 0x1eac04c85590c72 0x1edc4c18605009e 0x177c00087a7008a 0xb43da8b0f0f72) (w 0x27e2b783128133 0xa7a051c63d0059 0x43d380b78182 0x1ebc0048271018b)) (q (w 0xedc22540cf8132 0x18dc26586490ab2 0x35e027866d0c0a 0x1a0c2d681d918e1) (w 0x49605d84888223 0xd6c1e586990219 0x1a0c5ea811108d6 0x7241618583024a))) (q (q (w 0x35c3dc88891176 0x12ac3d187b10296 0xe5c3d384930186 0x13a086c28f0002) (w 0x222432487b90c0a 0x181c02787b88223 0x23406b41258c0a 0x4ae0b28be281af)) (q (w 0x160c06b87b90392 0x44416181250c8a 0x124c067814b021a 0x1eec06287a10186) (w 0xe5c3d187b10146 0x43d387b506ca 0x2643d780090f6e 0x46c09389be8147)))) (q (q (q (w 0x38c2b7806f0c72 0x29412b40cf8bbe 0x117c3dc82b7019e 0x4e425a872b0e92) (w 0xf1c5968069026a 0x28c3d5843d11ca 0x1da43da8365072e 0x2643d780090f6e)) (q (w 0x4c2034c0010f4e 0x1bc409a85b9169a 0x1e844fd88c7033e 0x7cc4cb82d1041e) (w 0x10340f087a30f62 0xb422f86830c0e 0x1e3c0c280010f4e 0x26606284d50a2e))) (q (q (w 0x32bc1618b490f69 0x1e8404c857b1186 0x11dc23e8683018a 0x1e8c3dc845f005a) (w 0x1e9c2fb806908e6 0xdc45d440998002 0xf1c6778ba30ab2 0x11dc23e87b506ca)) (q (w 0x1a426c87a3005a 0x177c30f80010f6e 0x33e1e38cee8147 0x28a06bc43d04ad) (w 0x26400484d50af6 0x13d401980d68147 0x177c239876909e6 0x12ac04c806909aa)))))) (q (q (q (q (q (w 0x1e8206bc0010012 0x74c321899704b6 0x184c15680cf045e 0x15bc18987b50636) (w 0xb406b85590ae2 0x145428b8333030a 0x1da404c85df0146 0x1edc2fb84d500d2)) (q (w 0x184c02740998012 0xaba051c56f0626 0x1ee42c6832f17aa 0x1a43d187b10146) (w 0xd942ac87ab0816 0x2400087a70f6a 0xccc1908099005a 0x28e2fb84d50a2a))) (q (q (w 0xd2c1e5805918a5 0x83c3da8365068e 0x2f7c004819d040e 0x2dc28a83210a2e) (w 0xc1c0568033197a 0x1e9c05184f309ea 0xce2fb84d50002 0x9a4051c00104c5)) (q (w 0x27a019c033015b 0xa8c31b86130b32 0xa54046866d009e 0x2643d584d50ed2) (w 0xa22027c0a30066 0x296a04fc5f70666 0x4c427984f501be 0xcbc19c82150ab2)))) (q (q (q (w 0x1ed41b282890b46 0x17dc26a87a30f62 0x1ee42bd88c3057e 0x431e809f0012) (w 0x1eac03484730296 0xa7c05680330132 0xce016804f0146 0x19b4060817b04e9)) (q (w 0x292027c0010f4e 0xebc3a4872b05ae 0x1e9c02787ab0176 0x42c3cd404f8002) (w 0x11dc23e80bb08be 0x3418e40998c0e 0x5ec13482d7023e 0x1ee400087a7196a))) (q (q (w 0x1eac0a580c1001b 0x13c3dc86070132 0x1ec406f80e50dee 0x1ed426a80690f46) (w 0x1edc01680010f4e 0x32c06287a10012 0x1a0c22f82ce809f 0x1ec4503856317aa)) (q (w 0xfec0e4840b0f46 0x8d400087a70c0e 0x1e8411a812b0212 0x1a4461839b018a) (w 0xb40e4860707f6 0x1e8c00087a70f6a 0x43d38cb50f62 0x6d45c986b28133))))) (q (q (q (q (w 0x97401f818d0d46 0x8c404c403f84b6 0x230c1fd839b007e 0x1e8c3d881c90c0e) (w 0x1ed427f806909b2 0x1e8401680010f4e 0x19b421e403f818a 0x13b40bd8637154e)) (q (w 0x2342ef800904a2 0x13c03484730ed2 0x4019803f0f72 0x175413d8a6e8133) (w 0x11cc00080990ba2 0x13c2fb800900d2 0x1e9c060803f0f72 0x17410d403f8002))) (q (q (w 0x10b45a48321060a 0x2662b183db07be 0xa2c1f8800d0605 0xdc04c85bb045e) (w 0x43d384d50ed2 0x13c239812d0c7a 0x19040a5827104d2 0x1ab435d85f7057e)) (q (w 0xcbc2b186b102b6 0x190c29087a30012 0xcc3da87b900d2 0xfc16082c30f62) (w 0x136401680c50f42 0x30645b2400d89fe 0x8dc2dd4099957a 0x264187867907c2)))) (q (q (q (w 0x158c358815b001a 0x1ec43dc81c9065e 0x1ed427f84d90f46 0x43d380330a42) (w 0xb0c03486410c86 0x3143d0803f0582 0x82440c400d805a 0x34336808d05e6)) (q (w 0x52c098827104d2 0x13c00484730ed2 0x31401f8069057e 0xc243708aba801b) (w 0x2d240ed8ba30d5a 0x11dc23e80cf1782 0xb0400687ab078e 0x1e8401f86430586))) (q (q (w 0x14843da802d018a 0x2427f87b70066 0x43d387a30f62 0x36205806909b2) (w 0x2e8c18480eb077d 0x1143db80cf1692 0x1e8c1e3847708fa 0x15f429580010f4e)) (q (w 0x76c35640338f5e 0xf0437f85ab0b4e 0x1e8c3d888ab0906 0xfe2be852b0816) (w 0x2f5410c87850f71 0x9a42798559137a 0x5242678cb50182 0xf2c19f872b0a0e))))))) (q (q (q (q (q (q (w 0x29cc18385430a56 0x112432382bf0882 0x43d387b700d2 0x13e00687af0afa) (w 0x1b341628b8d0161 0x169c0ed86ad0d6a 0x1124323804f0b56 0x14ac3d187b1007e)) (q (w 0x1a401987ab0afa 0x1e9c00687af09b2 0x31c13440338002 0xec2ac86b109e6) (w 0xc1c26785a703b6 0xeec3d9850d069a 0xcc1ca8abd1472 0x1e9c3d187b10a86))) (q (q (w 0x15f429580690002 0xce022800d0f5e 0x1c8a01dc1d10f5d 0x43d3803b0582) (w 0x7bc5ce85508077 0x15f429583c7007f 0x15f401f408d8f5e 0xf0402788aa807f)) (q (w 0x1e8c3d8803f0722 0x1eac3d7852b0816 0x3401d8033011a 0x363da804500d2) (w 0xce50f81f50aa1 0x1e9c54b800d0059 0x41de400d8002 0x9dc33687aa8077)))) (q (q (q (w 0x2f8c1e683c70f72 0x75c0ee81690b5a 0xc342af84e902ce 0x343d685310002) (w 0x10c020825e809f 0xa7c058845b0f42 0x1e8c0b686a10b16 0x43d3800d0f5a)) (q (w 0x13a42db80c1004a 0x43d3830d09c6 0x13c00687ad0a62 0x2d40638a86809f) (w 0x1e9c3d187b109ba 0x343d6855d0002 0x23637a86ea80d3 0x1a427380c70b5e))) (q (q (w 0x27442ae87a30f62 0xf1c1a38815007a 0x343d68531061a 0x43a034c0010f4e) (w 0x102c3d184e717d6 0x1e9c00687ad061a 0x8444740998002 0xf4034809909ba)) (q (w 0x1eac1e38815068e 0x15642ad87b906c6 0x1e9c18687a3009e 0x343d685310002) (w 0x863da8029005a 0x1143db89ad072d 0xec000800d0042 0xfcc64f82ec8003))))) (q (q (q (q (w 0x8610f8000801b 0xa6336814b16c5 0x2e5c2958b0b0699 0x3134265887b076e) (w 0x20ec67a8865064e 0x10bc336836706ba 0xb60a58029086a 0x8e201dc4971971)) (q (w 0xa4217802d004e 0x15f428f82c8805b 0x191c55783a1030a 0xafc16884cb11e6) (w 0x9c44628785092e 0x9c3be8839107e 0xa42178253086a 0x17342e28ae70296))) (q (q (w 0xb467086150c0a 0x1c2c43d403d8cda 0x220c06a8cf510ca 0xb4573803d1076) (w 0xa60148435085e 0x172016c9a51075 0x9e4000403d8086 0x13e0608828808b)) (q (w 0x2e43b040698052 0x1a602280688133 0x41a04fc9b30e7d 0x22c588812f01be) (w 0xbcc3c282a7138a 0x22e24783670cda 0x156441389a9052d 0x19b45e483630996)))) (q (q (q (w 0x20b427f84970296 0x28e034802913be 0x6c41938a4905dd 0xa433680a305da) (w 0x1cca051c0690a66 0x8ac4138a671302 0x192c2248482814b 0x2c8c38081ff0c8e)) (q (w 0x2284066816112ca 0x29404582bf11e6 0x12ac129874f12b6 0x1a42998779071a) (w 0x122c41683dd0296 0x4ec41085f70cda 0x1b82052c0290146 0x1d3c0b0833102ae))) (q (q (w 0x185431940ad84a6 0x231417381e30a36 0x19b404581af0342 0xccc2fb814b06ba) (w 0xafc05680a48117 0x208409d83dd0116 0x13643bc838d0146 0xe8a045c0010052)) (q (w 0xb444af8271118a 0x279c26585710396 0x52c24b8bc906c6 0x94c3bc808b103e) (w 0x1a42fe80290cda 0x107426540298182 0x18dc10882e9099a 0x19b41c7856f199a)))))) (q (q (q (q (q (w 0x17dc26a85df0016 0x235c054831a80d3 0x22c03480148117 0x2dc42ef84d50bee) (w 0x148401482531636 0x28c006813a8147 0x9c41c40a38a5a 0x1e5c5828b1a814b)) (q (w 0x14d405180a5085e 0x1cc2051c0290cda 0x17dc26a808b00d2 0x94c43d852b10ca) (w 0x177c01480a30a42 0x2413c8b4480d3 0x1a429888588117 0x1a6051808b10f6))) (q (q (w 0x20ec2958cf510c9 0x28c034808b10f6 0x22e3f38b5a80d3 0x29b4462854f1931) (w 0x18d43f3861504e2 0x9c5d5814b0026 0xa433682530bfa 0x4e2f083f30016)) (q (w 0xac46288a91931 0x185443084351076 0x18dc31a87ff0ade 0x4c2f0800b0956) (w 0x2192015c66d0a9e 0x28e67a887b149e 0x10d4052cb0508b1 0x19b406a82e90146)))) (q (q (q (w 0xd8400980690052 0xba405240a38056 0x3142052c66d086a 0x220c5aa856f05d2) (w 0xac05285e10146 0x4c215802906c2 0x19641db8b988057 0x13ba051c4950996)) (q (w 0x85c2bb84730102 0xb84051859d1106 0x258c0c2887b05d2 0x44628865064e) (w 0x4c2158cf500d2 0x271415386310ab2 0xac00a86130c6a 0x2c33685e10052))) (q (q (w 0x2c146004013808a 0x19b4009842f0f2e 0x10cc1a040138052 0xae009804f0cda) (w 0x2f22051cc4f0c6d 0x52c24980a3056e 0x19b401580c10116 0x1082014c0130052)) (q (w 0xa4006402b84f2 0x20b40d8802a801b 0x4ec19380011492 0x4c014800d1036) (w 0x2006c0690cda 0x360068013809a 0x52014c3a513e9 0xb0c06e402b8ade))))) (q (q (q (q (w 0x161c2408398809b 0x5cc00040698f0e 0x2051c1f10117 0x1d1c66d40a58322) (w 0x117c0bf40ad8586 0x2627f80091102 0x2c60ca80c90ec5 0x2d628b8c6b0a35)) (q (w 0x2de00681050fbd 0x205dc1930001 0x26a45e040c582ea 0x2063c82d104e) (w 0x231400040c9831e 0x376137800081af 0xfea071c27f14c9 0x156c4fe40eb839a))) (q (q (w 0x27f2083c52b078e 0x14d4432410b8ac2 0x9c5f7410d8a56 0x304009410f8fbe) (w 0x4fa08dc7dd0223 0x327c17a41258d2e 0x4ae64f8258824f 0xd3a080c2410201)) (q (w 0x524364412f8726 0xee0a4803a8277 0x32ca0a4c6110d09 0x50400b414b8a96) (w 0x44e0d38112802f 0xca0abc79709c9 0x17c405a403383f2 0x40e0a38102816b)))) (q (q (q (w 0x167a034c32d00d1 0x89400041598112 0x596113800082b7 0x20b5c22b0001) (w 0x884000416d8a72 0x19e033800082e7 0x2032c0650001 0x5dc00041758356)) (q (w 0x5de03b836e8003 0x13e201ac54b0069 0x20420bcc269018a 0x179427d417b808a) (w 0x5fe348813e82fb 0x10c19380bd1645 0x636060882a8303 0x18720c7c6131631))) (q (q (w 0x7bc46341918102 0x181c231847d095a 0x65606e8ca48327 0xae418182cd1949) (w 0x101c14785d507da 0x2e43af8151023e 0x5e40de81670002 0x9c26a84f309f2)) (q (w 0x14b429a883910c6 0x14844bd8317080a 0x316c3f6419d8bca 0x84c2cb819b0422) (w 0x47c0c5817b054a 0x17541ed83ed02a2 0x2e420387610b92 0x101441d897b06ba))))))))) (q (q (q (q (q (q (q (q (w 0x4279856f037a 0x179426a84f9018a 0x10d40ce8521062e 0x314086887a818b) (w 0x1182062c435033a 0x69451488830af6 0x17342e3883b0f2a 0x694441419b899e)) (q (w 0x67626788650cce 0x67e39f8b0b1301 0x13dc045819d0335 0x3141b0835d068a) (w 0x1794202883b10ca 0x10d41c4887b062e 0x67618b8bb88337 0xc5c0ce817502f9))) (q (q (w 0x340a0bac19b0712 0x5f6432870b01aa 0x66e4328327033d 0x5d618b81750715) (w 0xd840ba8b970335 0x1794202883b018a 0x31621a887b062e 0xe042b2817d1105)) (q (w 0x101441d887b018a 0x31621a83170bca 0x8a042c6dd0109 0xaf437586dd0776) (w 0x8e030805f0a16 0x54408f828f0571 0x3743f680b90ec2 0x13e42b781bd02ce)))) (q (q (q (w 0xd740b6834502f2 0xd8421a83170bca 0x2462030c0c509aa 0x16d406a89550a06) (w 0x33d4013812e818b 0x1154155412f8816 0x28dc012816e82eb 0xa920bcc69d0d5a)) (q (w 0x4488417d8b2e 0x21b2000c16d09aa 0x6c614819b8d5a 0x2dac601419d8ab6) (w 0x68e0328aac8343 0x2b1a0b2c16500da 0x191c45288bb0eba 0x69630384d1129e))) (q (q (w 0x228a0d5c16b05e5 0x197c0a4849b0056 0x228c1c284068057 0x5262f086110f82) (w 0x6be00681050fb9 0x18642cb815b03a5 0x6d632b865905e6 0x165c0e9808b1279)) (q (w 0x19642df8619002a 0x135400586570156 0x115c1e980148157 0x26c1c18094837b) (w 0x15ec5bd88b70432 0x22e04584f48393 0x6620e5c5df0ae2 0x66625282dd01ce))))) (q (q (q (q (w 0x22420e7c1d90f19 0x2c2128c6d02c6 0x108a0b1c4a50be6 0x19642e78b31159e) (w 0x11120e8c5f30cae 0x29f464541d78886 0xebc03184730196 0x1fc00a41db95a2)) (q (w 0x7e00f809b00de 0x1fe1e883cf0029 0x62431d409b803e 0xbcc30c80d683c7) (w 0x2c405940d78cae 0x2c641587f30ea2 0x2ce2f98b8f02c5 0x197464685cf0845))) (q (q (w 0x19c03581c9013a 0x6b405980e504ce 0x5ac0a68a8905aa 0x277c05881db0e66) (w 0xf1c21e80dd0fba 0x17cc31e85fd104e 0x444410852d103a 0x199c0cc40b18026)) (q (w 0x2e344ce83c88167 0x35c2bd833b051e 0x25cc16a8b1d0c0a 0x8c405c875102a2) (w 0x17cc41380b30fba 0x124433387f30ef2 0x20840d7852d1056 0x2c600981110162)))) (q (q (q (w 0x2f4c1bc80f31215 0x2c7c1a68be9038a 0x20743f98823078e 0x33e2059c52d064e) (w 0x2cc41340d79492 0x2c406088211036 0xc9c33380d68167 0xda41768c9f0a5a)) (q (w 0x152058c0b10166 0x104c58f834d011e 0x4a02ac327078e 0x23fc2d440b18162) (w 0xa643128ac517b6 0x2bc51b824d017a 0x2b12059c5290462 0x156c0ce8c29019a))) (q (q (w 0xf1c62f40d78462 0x58e129874f017a 0x15a0ccc9cb0029 0xce405d806501ca) (w 0x169c0fc821a80af 0xc542ad8a8b0036 0x1b6c37186c11576 0x6e1e386eb0dce)) (q (w 0x23920e4c32900b9 0x1c4a0f8c46917a6 0x19c04a8081054a 0x53402b843700d6) (w 0x10f40ed873302d6 0x1d44058800b0bfa 0x14d4088881d0172 0x31ca04ac111104e)))))) (q (q (q (q (q (w 0x16c4257862b16ee 0x25846168ce901ea 0x2bc48c81fb1646 0x2f5c41581f5817a) (w 0x25440d8cf501aa 0x18f406e87dd0462 0x1fcc41180b109fe 0x28ca04ac111103a)) (q (w 0x6bc04a41f98222 0x5f40da42038222 0x199c0a882d5163a 0x2c42f8800b0922) (w 0x44405c8751012a 0x115c0b680aa82fb 0x11cc0ce8667103e 0x7ec59180430832))) (q (q (w 0xafc05e80af1232 0x5f440d8bd701aa 0x7e43ee82031056 0x2c42f884ff0c7a) (w 0x209c04a87f31046 0x5cc10b40958222 0x165c06482df0102 0x44404a82008157)) (q (w 0x2c60e78a0a812b 0x74421380cb005d 0xbe04a83e90be6 0x196032806704cd) (w 0x99c088c06f0345 0x1dda03ec07d002a 0xb54428417d8cc6 0x86005815b0042)))) (q (q (q (w 0x18c3a081470265 0xc19e834d0092 0x2dc442683c70642 0x99c03581028093) (w 0x37c072801700ca 0x2e41d787630e82 0x2134024842d0196 0x840be809507d2)) (q (w 0x4ca010c00b0be6 0xb5433d4049829a 0x56e19e80530006 0x2e43aa88eb0e4d) (w 0x56c16a8131028e 0xc84001833d00a6 0x30ac081405396e2 0x394169801700ca))) (q (q (w 0x1f841d7872f01be 0x51e00580950196 0x14408f82eb1541 0x99c00a831900e2) (w 0x37c072814305a6 0x2541f48053085a 0x5c4133415b8be6 0x37c072875702fb)) (q (w 0x24643ad8187033a 0x345405c82fd1142 0x14c21680cb02b6 0x2541f4863d0042) (w 0x7b419e40218be6 0x40c66740038006 0x99c39e807100ce 0x10b406580e5075e))))) (q (q (q (q (w 0xb4c0d68003002a 0x2e43af82d50286 0xfa42f980211092 0x90a001c00b012a) (w 0xeac2eb842d014e 0x27b447a84d70596 0x184432f85e10cc6 0x8600583e90be6)) (q (w 0x14e0b5806505f5 0x99c06583af0e82 0xb540a181ad0766 0x23945c1890a814f) (w 0x29c3b181390b36 0x102c42688730096 0x1d3c1f485f30c7a 0x2540018021071a))) (q (q (w 0xebc029872e8043 0x6b41d982670196 0x345445c804b0286 0xfa42f9863d0fc2) (w 0xc840d440a7812a 0xfa42f980cb085a 0xaf20adc3c7012a 0x11541ad801b0312)) (q (w 0xae4057841708c6 0x228448c841b0162 0x2541f9863d075e 0x56c05e83c70462) (w 0x1d3c5b8840b06da 0x5c4420415b871a 0x228448c81fb033a 0x6b41d982670196)))) (q (q (q (w 0x56c42287551862 0x29c05c82d50096 0xfa42f9863d0042 0x1cf2010c0950006) (w 0x99c06583af00a6 0x6b416a804b0766 0x212405c875f0286 0xc1f485f30042)) (q (w 0xbc45c4003812a 0xc217866703a2 0x4c06e80950c7a 0x23cc0b081628007) (w 0x2c2544021819a 0x2ac1528016805f 0xce41a680630e5e 0x34540a3842d0642))) (q (q (w 0x17cc3f583c7014e 0x2c04a800307d2 0x29e679837280a7 0x249435d89c111c9) (w 0x7fc0a586ad0736 0x156c5458c290b4e 0x61416d4147878e 0x32c4508919057e)) (q (w 0x17cc2ca8333085a 0x520a5c09507d2 0xacc169896700e6 0x9f405c81d30ec6) (w 0x21542d581f70336 0x18f432e864f0af6 0x25401782d50be6 0xc6402840738016))))))) (q (q (q (q (q (q (w 0x1d8c0adc1ad04ce 0x185c00a8b290172 0x17cc1e3802100e6 0x2541b6802f07d2) (w 0xbe00184ff0296 0x1aec06883af0435 0x7dc05881790792 0x158c2ad857b0b56)) (q (w 0x8c431e81210cba 0x1ce01082bf078e 0x17cc090cb2902b5 0x54001809507d2) (w 0x29c3ab41878c2e 0x185c19d8147030e 0x17cc31e80730c0a 0x13fc0a5809506da))) (q (q (w 0xbe01780b90006 0x56c08f864f0549 0x6b400a826700e2 0x2ca4510875f05a6) (w 0x14c0a5802f0172 0xc3a783e90be6 0x47a017c00b012a 0x5413382a500e2)) (q (w 0x2ca416981ad0c9e 0x1d541f485f31862 0xc0a580950172 0x48400a40538016) (w 0x2e43aa80530c2e 0x17cc01787e10296 0xbe04a800307d2 0x185c22880a90ae5)))) (q (q (q (w 0x2541f485f3014e 0x2c6c29084d51666 0x3452017c003005e 0xbc21786671656) (w 0xdfc2624053812a 0x195c0de85bf07fe 0x14c45082bf0cce 0xc1f4842f0be6)) (q (w 0x254017815f0196 0xbe22e84ba8007 0xe00980dd0005 0x66a029c9651231) (w 0x199c59540718836 0x198c01581488243 0xa015c00b07d2 0x2a144724003894a))) (q (q (w 0x22141c681988293 0x27dc4b5845311de 0x20b41e3890b11ca 0xc205887f102e) (w 0x17c12a414b86da 0xcec2e281930f9e 0x3f441584510c0e 0x24cc1e383ef1396)) (q (w 0x242c472844108e6 0x76c10d415b8182 0x33c42a87670d86 0x31c41089a90066) (w 0x242c49983c70006 0xce06088e508fa 0x2bc02f81631231 0x32c07380f50236))))) (q (q (q (q (w 0xcc27f8333084a 0x2394239815b002a 0xdb425585fd087a 0x31e5e480390296) (w 0xc073c0c11059 0x76c00e801a8237 0x11f427f802f04ae 0x110408d80330182)) (q (w 0x24cc472890b08e6 0x31c1b8840b078e 0x12ac2fe843d0212 0x2f2401c800b06da) (w 0xb0c0ff864a803b 0x20ac15b87128067 0x26a42c1805702ea 0x1fcc4118827017e))) (q (q (w 0x20b401980c30e66 0x1f7425984af0006 0x82019c13d01ba 0x32bc16080398afa) (w 0xe63218038818f 0xe42d589eb017d 0x12c44138039818e 0x4f406e87dd1046)) (q (w 0x209a05fc003105a 0xcc05f84b5078e 0x765e4801d0182 0x7600e80c10739) (w 0x1cfa019c69906b5 0x128c0c140bf9522 0x2c0e08b688237 0x26c035817a8297)))) (q (q (q (w 0x26e032814f0a4e 0x26c04e806f0029 0x1be032814f172e 0xfbc04b85c504d5) (w 0x26e0cb8ca2812f 0xed204ec173186d 0xf5c2518131083e 0x325c00a82090416)) (q (w 0x18dc168856f05e6 0xadc0c789e70286 0x79450d414f8016 0x11dc231835b095e) (w 0xcac1d6415b88fa 0x29ec238415f864a 0x11cc23b847d0096 0xfa41f9880f10de))) (q (q (w 0x1a9c669807c8097 0x17840b580650296 0x50c15b89751396 0x564398407d8016) (w 0x12c23885f706e2 0x21bc239847708fa 0x12e31e83f3101e 0xf5c025813d017d)) (q (w 0x212c072807d0e7e 0x272c0a181090c3e 0x99c2a38a508097 0xadc0a189750096) (w 0x12e02280990bc2 0x114025802b1105 0x4b2015c045009e 0x287407c8975034e)))))) (q (q (q (q (q (w 0x2ca40a1800102fa 0x12e00583e90bee 0x340c437880f02b5 0x128c24e80a6817f) (w 0x2c3c432404b8096 0x1d8422f88290096 0x2812025c87b08ce 0x15c00b812d851e)) (q (w 0x564083886482b3 0x2cb439f804b10b2 0x2fc43d84670ec2 0x114425802b1102) (w 0x2ca400082668097 0x40a05fc3e90bee 0x50c667806b00ce 0x44c08b41038016))) (q (q (w 0x2c0a180f912ea 0xacc0a68788820f 0x5662fb8b288227 0x23bc1ca8c9d033d) (w 0x203c437840b0206 0x12e20adc17110f6 0x40c0ad873f027a 0x1154231887b078e)) (q (w 0x20a423387610096 0x212c015888108be 0x32b41a8415b808a 0x6b40a18a1d04ce) (w 0x56c0bac4a505aa 0x119c3b0804b1106 0xac440845f1052 0x1fb2015c0451096)))) (q (q (q (w 0x23a2025c00d020a 0x1d842358829085e 0x56e015804b1102 0x56c2f281eb10b1) (w 0x1d8423588290c0e 0x21ec015804b1102 0x5ee217866a82b7 0x156c5e685830b4d)) (q (w 0x170c00782568307 0x10fc220898310ca 0x3e005842f07d2 0x100c00c897d0a25) (w 0x61e21784c707d2 0x28744f18097108d 0x60c1b8818704ae 0x203c43784ab001e))) (q (q (w 0xedc1f981090c0e 0x22040a8842f098e 0x3274005887b0096 0x13c249817b10b2) (w 0xac441815b1106 0x25e11d8828801f 0x1d84235853d1051 0x426015804b1102)) (q (w 0x544264842f009d 0x3c24886670212 0x4ca007c0450056 0x40466981d30102) (w 0x40e582670d4e 0x2c0b5816d09aa 0x7f45ce82048057 0x3c48541018586))))) (q (q (q (q (w 0x1d8443d81390213 0x42443d41339096 0x1ac03385528213 0x50c0418131143a) (w 0x2aa4398406782d6 0x12d2033c14300ce 0x52c353806708e6 0x272c25d813d0e7e)) (q (w 0x21ec1e382b7001e 0x19e099800b1096 0x11dc23e8b651549 0x42c4fe8b0f0ac6) (w 0x21ec407886f177e 0x1ae432887b021a 0x40c50e810704cd 0x3c493873f00ae))) (q (q (w 0x2204099806b10f6 0x5d202bc84b00ce 0x42409e873f0206 0x220c4258133009e) (w 0x1ac202bcd0300ae 0xd32033c2930532 0x255c42c406b8086 0x3c43d805702f6)) (q (w 0x3e02b804b1102 0x3c44184910241 0x13c04c8057085e 0x15e00581d2801f) (w 0x244a041c00b0d4d 0x2c15241078016 0x48600589a68213 0x95a098c00b16a1)))) (q (q (q (w 0x2c44841338016 0x4a600581288297 0x3a005c00b0369 0x336410b400f808a) (w 0xbcc08480c90102 0x2cb40a1873f02d6 0x11ec06a8889057e 0x3c41d871510ca)) (q (w 0x119c3b08d0310f6 0x219467a88810ce2 0x220c43d84ab0e2a 0x293a040c00f1076) (w 0x20ec06a8865021a 0x7b4482415b801e 0x84405085a3042a 0x25d2014c0290316))) (q (q (w 0x3243b088110212 0xe841ec80b90176 0x2860b68001074a 0x2842e2826b19e5) (w 0x135400784cb0052 0x2a414540a182da 0x4240c881e68193 0x45408c81170106)) (q (w 0x15c5e5808a822f 0xcdc04483b50b32 0x3ec07e82670e62 0x284260811701f2) (w 0x1840f48c4d07fa 0x1354000816d0bca 0x64402b40898096 0x3f4089861b0106)))))))) (q (q (q (q (w 0x32ec39883d504d6 0x4b41794083989a 0x2f82045c889057e 0xde41888bcd08fe) (w 0x3c41d80b9013e 0x56c27f880f10de 0x27e007883b073e 0x1fc1e883eb0105)) (q (w 0xec04584730996 0x5ac43d804b1102 0x1bc03d84868077 0xbac43d8975002e) (w 0xec25f84c10252 0x216464e809f02d6 0x10e41f9815b0112 0x20442580b90ec2))) (q (q (w 0xee007887b1106 0xf545e283a107b1 0x1354180838f0f26 0x131c239836a80ff) (w 0x2cdc13380d500fe 0xa203fc9710bca 0x17fc1f5826b0b8a 0x1fc0b5806f091a)) (q (w 0x13540b682670176 0x17944b8815b166e 0x212c02580b90ec2 0x3c41d887b1106) (w 0x3e43a24029809e 0xffa037c06f0e62 0xfac135831f0b7e 0x40c09d806f06c2)))) (q (q (q (w 0x1d841f9809f02d6 0x216443d884b0172 0xa442c8097193a 0x220443d88a90076) (w 0x220c040884b0096 0x1c5442540299a06 0x20ec67a804b10ca 0x184398403b801e)) (q (w 0xec440404b889e 0x2bc201dc88310f6 0x3541b5406f817a 0x20ec0b680dd0fda) (w 0xa4315407f9106 0x206441803b0c0e 0xa642408b6517ad 0x3743f6807f0107))) (q (q (w 0x220c41d886f101e 0xec42c800f10ca 0x21ec014892b0102 0x70c01d88830c0e) (w 0x220c303887b0052 0x35444a407f8076 0x22242de8afc8103 0x204681408988fe)) (w 0x3c41d807f1106 0xff 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127008962683013),(1,17114521721),(2,32040223829836485148057604),(3,139649050722388),(4,9298199461219823001693),(5,633902378211953671195804008608),(6,16980385847),(7,14429388853),(8,2150183033198864486649485104529412),(9,52),(10,14631420108),(11,846763051340316785),(12,7711666876494755635333),(13,766332336755281970817288950289208702918775842616945803268),(14,968390476238168117),(15,539804727765020336780639010951),(16,34155991786301098239123509),(17,153825244228826549612322434793800556757001),(19,139102516093015),(20,1144050652847775797),(21,42041521170360653714087049047747657862),(22,9150548896857805537302),(23,20605184110269941122480002736415047708),(25,10662695505647880470594),(26,20937612838342158098752097203698122770),(28,21103786607845476100012678006912229392),(29,1144050653116432437),(30,508963935114895367),(31,4685981958661636489263),(34,249),(35,563017027187785773),(36,67707446749697457930748040),(37,614087478790738288870365446264),(38,572024226576769071),(39,136353669906485),(40,16846069956),(41,14647012062340917280772),(42,20771662167917445268016128107429421122),(43,12483674284),(45,17593662578695),(46,508963937195270151),(48,8449622214986440482936),(50,9799082121),(51,14610384314609596538926),(52,572025879065714767),(53,468418344328953863),(55,262471701406067351385574752309),(56,20937633108372360988566276335548596246),(57,23295470272985819249431405395342436940768436740149),(59,66527433515093),(60,38085074302354262623354902),(62,9335020892325443453073),(63,1144050652847849525),(65,172884213733441532548490726859136152559669),(66,123314270973865654329868292),(67,5152341175953073646125073592271008),(68,314474552821469166011251343404),(70,65799361959462409428094531511872159810),(71,68727664648261),(72,1416267480067650664692079055557945127120420892),(73,138003206545604),(74,17114497145),(76,136349911810101),(77,42207978913407579419746057467771273366),(78,788217905451991176),(81,8707894630471481794700),(82,15503646887),(83,1031444175865422030),(84,100067571884085),(85,140203236122769),(86,122106193817080500637327413),(88,311995045965498104521129697326),(89,1393961290351249311485981386032352589540401188),(90,77077581330138584218648710),(91,139103322161238),(93,15503515783),(95,8523427208428701524114),(97,69825297080375),(98,463925193283657781),(99,38387564205352826175938613),(100,5152356035465265054677792212607029),(102,4161200147),(103,544997684701659233),(107,1405117107468385358074581625263326659271294980),(108,51682885427207),(109,25994340335139282386731012),(110,183),(112,118209782145156),(113,69826370838587),(115,139652204838965),(116,572025879400980509),(117,38387970114800438842490927),(127,1139536064412590180),(128,314470926191642817660067397679),(130,16980385975),(131,140204578291884),(132,12685000861),(133,38388006967746843095203917),(134,136354877808745),(135,1139528365683712054),(136,7563957791726800871559),(138,604184865318429917036160458906),(141,1031446924644491461),(144,1139506374780387485),(145,563017030878797853),(146,1824010627858006032),(147,68177841807427),(149,68177841971287),(151,1139477233024032821),(152,968382234062151812),(153,1040453574210543748),(155,4685981958661032509487),(163,171523084407761884832857083343533729292332),(164,1002769819385372382694862241824),(165,17114325164),(167,633901773675247881488447496349),(170,125908578640082),(171,77380587521266242058068052),(172,1040453574143393927),(174,213861857525859),(175,32040334654432609967816757),(176,34088551882759),(177,2292169807571997433253681202085894),(178,779210707002597511),(181,1450129),(182,15638257893),(183,1315106069726666756),(184,125908511531141),(185,11879702673),(187,21104030033901641661378205245181018167),(188,118781573940592283442593836),(190,1031442526463213702),(191,1765463832702189584),(192,26296756311543366858104850),(195,557140120994469066200463941765),(198,138552693194805),(202,8121032758),(205,4649056922773817245740),(208,93547249999298835622253109557636209435323921796096044),(210,172884213733463819398723349341585698930732),(213,1153025970829262993),(215,139103322144852),(216,572023680042459191),(222,9445881510652964077758),(223,1806001728584532012),(226,1787985682753929225),(227,14647106646730057334788),(228,508963938336120839),(229,1139538264443338925),(230,4686031507602916499503),(231,508963937866719277),(235,53882311630898),(241,3837386676579804037127),(242,3691249671),(243,108313439240333),(247,4686022496006152257583),(248,980486294215325730432828850208),(250,1405117106305229717264853918033615088620290070),(255,61026586763311),(262,120409141018781),(270,125908578640077),(276,4612235519711314026504),(278,37480611392548597035008028),(284,117658213859381),(287,468427692728123400),(298,38388006967725949421264902),(310,9445867977310804901995),(313,9076811516241478590614),(320,33539064520726),(322,67625804152854),(326,67),(328,14905446626656480772125),(340,117661971955765),(344,4685941425712012869679),(346,139096342003799),(348,32989040255012),(350,1842008532686258180),(355,309517050156031036428818767925),(361,140202431127709),(364,68725651234869),(369,140754468765853),(375,139652339761278),(379,1010193228048634083570570797104),(380,139646433435753),(382,126454307012661),(399,125358017388676),(407,314474553079809162984198832194),(408,12027736550504854511622),(413,563017031214342189),(429,15053020595190753755202),(438,7181500513),(441,125908511531204),(442,57180846399558),(449,131406673617037),(457,1139537163924217958),(463,69826572378191),(467,1139533865389334624),(468,9298226492169678004396),(471,6509740049),(482,4169459613798752854093),(484,30225580730828577084637190),(489,9445881510652964200638),(499,14351972260597132320786),(506,9297717512285738139702),(507,16912449590),(508,53332421566486),(512,14497259716),(516,138005085618389),(521,4169432591650964299855),(525,34155991687203214269472790),(528,136353804877944),(547,572010484828921860),(550,572010484828921909),(555,9445881510652964102334),(562,2576170584953502769928000296812610),(564,68725986926624),(578,311992929976338370547801489474),(586,9408956494009484279928),(591,802222928558244485494326558790),(603,108309479489553),(629,8818012098225100079126),(632,2617507847),(638,247607957346947703477347958790),(640,876598),(642,14647012066189342318596),(645,218257487446025),(647,9076811516241478590662),(657,572019281996062807),(658,30830043618117893535039510),(678,66527634972742),(690,17114603728),(692,218257487732742),(699,572019281996005463),(710,572025879132741702),(712,118761551667333),(720,131407076245678),(737,8523409190731657134287),(748,53332153065494),(753,8191210155471317213326),(759,30830043609106845251190788),(772,68725852823612),(784,37782953708079925550268453),(806,123709488275639),(807,1148555359436914863),(812,1153061708313116862),(813,70126220951342823417462991),(825,1751936540138848260),(827,1769950938648330244),(828,1787965337157812228),(830,1751958533056086060),(831,1823994134176776196),(843,3318049),(856,1783483730447679532),(858,1819512527466643500),(859,1842030525603495980),(863,3285297),(866,76473782489599975722582173),(877,3252549),(879,3187015),(882,105009669398583),(883,14942340130748496445506),(884,14647120165776485146642),(885,14610298737421724516418),(902,963850593599782998),(920,1117012568181407864),(931,572025875844210733),(935,1491011),(942,468430992672546863),(949,544994935452770340),(951,307042076661112988413951754284),(959,85770027999260),(963,69827377635407),(978,1112515566226948150),(1004,14227628085),(1005,468430990793498671),(1009,1026920778988101686),(1012,123616465476733269268643844),(1034,508963939007627272),(1066,508967238012370989),(1082,32040297616812779986280454),(1091,9445881440825787473975),(1092,69827377741886),(1097,38387859393796452441759781),(1098,69825095983126),(1099,139102718173394),(1104,34088551882774),(1109,262472306053458114634320543810),(1110,14362001462),(1114,17114603736),(1116,12818825270),(1117,69827377872990),(1121,69827377872958),(1123,262470492037476332793191841836),(1124,140202833264782),(1127,572019281996005438),(1130,69825498669118),(1134,563012082607030332),(1137,69827377725500),(1138,62128917299232),(1141,57181114777617),(1143,311992929939422362203222278210),(1147,6912925715),(1151,468430989786751023),(1152,62128917299292),(1157,62128917282848),(1164,30240126844950),(1171,62128917282833),(1177,66528037576771),(1185,62129588469808),(1193,468422195371114503),(1194,47834259308599),(1202,1787965339640979460),(1210,103364831715475),(1215,4058752127208035762198),(1217,572024230469492830),(1219,69825297096763),(1221,9076811514592278274246),(1234,56631157776406),(1240,9002979498995114180641),(1241,62129386848273),(1252,77380661402821421431185430),(1258,4686022496006420889647),(1260,1139534415213011140),(1266,69825968529475),(1276,62129588469840),(1278,4685981960860727042128),(1280,1135032458007085123),(1281,16912310332),(1282,572025879736918076),(1285,4649056922774018572332),(1286,1301576577401798660),(1287,7969952822024494907549),(1288,495453140528324615),(1289,8389484636),(1293,224854557499398),(1296,10805444636),(1302,11252991316006586122306),(1320,134154848739524),(1326,57181114761233),(1346,122408425186410819356295234),(1347,119688342092277903713206338),(1362,572025879736934462),(1373,98531291680774055686422596),(1374,57180980633668),(1376,468430992672677956),(1378,17614360195764928077450771906454241284),(1387,572019281593229374),(1389,62129319985231),(1392,9003056070092773425261),(1394,9076770979996407218326),(1395,140204712829085),(1398,51682885648439),(1403,62129386864657),(1406,3910993502292410744876),(1407,1148557009710727263),(1409,69827377520690),(1415,572025879736934494),(1417,5839020054),(1421,15301812329),(1422,1153061708313141438),(1425,30830043577577798159613956),(1430,62128917299217),(1436,4612235519711716900941),(1437,123151745458229),(1438,6980034627),(1440,1153061706366836926),(1441,134155117199573),(1444,309519165997544756919495245870),(1451,2535581007851001123897026340339718),(1464,15436030057),(1468,563000534513369133),(1469,16040902799),(1477,5192928265382676990855906528378902),(1478,495453140528062471),(1480,53332421533776),(1493,139103322169557),(1494,125357547167876),(1496,2576128491667288936085707345477676),(1504,508967238012510256),(1507,572013781216305199),(1510,2150173130585465956269840052797468),(1513,119687567288493311217205314),(1515,47832917008437),(1520,4685932413567103328260),(1521,69827377856572),(1523,1013428127954239645),(1524,508963389252026455),(1525,468430992873914404),(1530,139105067008213),(1533,572019281593335895),(1539,563003286044237904),(1540,1148540514217672758),(1543,572024229798355023),(1546,1013428127954239648),(1549,10804756496),(1550,69825901322327),(1556,68726724976693),(1558,391858251249393671),(1560,10805313564),(1567,604179726792891799808189907024),(1570,17046683702),(1595,2555846079644826301157929310846998),(1613,51682885623830),(1614,136354743648361),(1615,712789),(1621,917558),(1623,69826370822199),(1624,4169459613796068098093),(1637,139102718173331),(1643,508963937866588197),(1648,1153060609606721693),(1657,1031444175731146949),(1660,14227767350),(1662,15033172022),(1664,10469425205),(1665,16643981366),(1673,9076838540037728886919),(1674,100066027552821),(1678,53331481591837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2508504 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20c5a483c113f9 0xa4c240847f178e 0x15dc08688e31a06 0x3c41d886f101e) (w 0xec014807f09fe 0x262014c87b1106 0x2204007842115ce 0x142c4a9403b8052)) (q (w 0x2f4c1ad80af1436 0x1fe06a83c70bb2 0x2c32c85970211 0x2e2f8866702a2) (w 0x286c26a80370169 0x1fc1ad8521193a 0x21ec437880f0bb2 0x206007883b01aa))) (q (q (w 0x156c091800b0ec1 0x27242e7804b10b2 0x199c22b83d30cae 0x61415f80811096) (w 0x17c443d825f17ae 0x1fb406a823110ca 0x12e239800f1076 0x1d84040c2d50015)) (q (w 0x118c236884b0107 0x12e43284730096 0x36450d85d906b5 0x21bc407808b81aa) (w 0x25e007883b0fda 0x203c05c8c9b1799 0x20ec3f680d510de 0x25e1f98097001e)))) (q (q (q (w 0x212c33386e50379 0x12c04b837108c6 0x1fb4432803b0052 0x31da025c00f1076) (w 0xa6404bc0d50462 0xa431e883b10de 0x12a04cc00f0fda 0x2bb43f6404b81ba)) (q (w 0x110c06e800f1076 0x212a025c04b0882 0x12c21c8009116a 0x219401d861f001e) (w 0x2e404140098052 0x186030821c8097 0x1cc2041c5bf0811 0x4242ca811f070e))) (q (q (w 0x1004041864f0cba 0x50c16982d50be2 0x12d423980b90ec2 0x21ec425843b078e) (w 0x3c00488650052 0x18446e88588107 0x21ec041804b092a 0x24432803b0052)) (q (w 0x26401d4009809e 0x1fa004c0dd0012 0xd32025c47508c6 0xc9c485804f81e6) (w 0xf1c295800f1076 0x20ec437880f0096 0x2c72025c52b001e 0x14ac19382d509d6))))) (q (q (q (q (w 0x243f680d510f6 0x212c333800f1076 0x243f6804b0052 0x354016887b0076) (w 0x243f6800f1076 0x4f402d400981ba 0x15bc2b88074801f 0xc402886c48053)) (q (w 0x22016c11f0002 0xe0c10b4009808a 0x15c0b9809d003e 0x1ec0a0814b0bc6) (w 0x127a00fc14102ca 0x2a1c0af89fd0db6 0xf1c295810b08ee 0x2dec58e403b961e))) (q (q (w 0x1163f888b91192 0x1c9c02c80df0055 0x205405f81591836 0x13e4183811b14ba) (w 0x1d643bf816d09aa 0xae2f283e90ebe 0xac025c5e5029d 0x4541d440518012)) (q (w 0x32427c84f50286 0x15e2fb816d09aa 0x1794028876310ce 0x1d5a028c3e904a6) (w 0x1d5202cc85b05c6 0x164028884d0096 0x59c2fe843b0172 0x3382025c0090572)))) (q (q (q (w 0x14611c883d17ea 0xfa405c815500b1 0x30fa025c04b00a2 0x21a452e83c70072) (w 0x245b8885f10c6 0x1461f48407060e 0x47408c814d0051 0x13d431785d70152)) (q (w 0x1442fb816d09aa 0x94c01582b702e2 0x242fe86710bc2 0x2fa014c0b907d2) (w 0x13e4015c11b12ea 0x5b426a82b70286 0x178401488430eaa 0x2e400485fd0ce2))) (q (q (w 0xc1c4d980388053 0xf1c4d8840711ca 0x217458d884110a6 0x19c42f0802910ae) (w 0x59c1f480090bfa 0x2ec04340298572 0x225c38685c90286 0x5b400084d51996)) (q (w 0x10ec41980ff0472 0x242fe86710052 0x2f8c0b68ae08053 0xae40b3876505fa) (w 0x17941f480568073 0x15c028884280af 0x59c12985e50072 0x17f421d861f0572)))))) (q (q (q (q (q (w 0x1201cc0090172 0x31c01087470586 0x215c42e8b1b1082 0xae40128039000b) (w 0xe6004861f1406 0x15e0b684d50cb5 0x1462f283e900a2 0x20543a3805f0791)) (q (w 0x14441c883f0a6a 0x100418382530e9e 0x15a028c0090462 0x144417884307d2) (w 0x17942008b4319e6 0x14014804b0072 0xa4025861f1406 0x1600482b9004a))) (q (q (w 0x2c8c61683db0805 0x2f5c21d825f03f6 0x1794002840b01aa 0x94c3a785fd09b2) (w 0x8c405782b9004a 0x111c42040298012 0xae4012800510ba 0x1ac12f40058052)) (q (w 0x1ac44b2850b0cf2 0x31c1e380210586 0xe6129874f0462 0x12e1b6887d110a) (w 0xb4028cbad023d 0x1d7c15b84071442 0x15e2f080b910c6 0xb60168051080d)))) (q (q (q (w 0x21a43b282b70286 0xae401280570072 0x2c6c1b680af0172 0x20fa028c5e10012) (w 0x1661b688390072 0x188427086e90119 0x2f8c303846308aa 0x94c3a7823111c6)) (q (w 0x51c43f405b8572 0xae40b4805b00c3 0x144025405b86da 0xfcc02c83e900b6) (w 0x5a458d80af004a 0x12a028c0090572 0x144097844700c2 0x2c6c057802506da))) (q (q (w 0xae400281690052 0xfa4016404b8012 0x17841d382b7005b 0x1d545028c31109a) (w 0x12c424884f1086 0x2405c8029000a 0xf1c0e78038800b 0xaa014c0af017a)) (q (w 0x20e43af83731442 0xa2015c0b910c6 0xa3c015853506da 0x7dc2d6402b8012) (w 0x135427a80b10ab2 0x1c1e3802102da 0xbe443f886910ee 0x32408c40078012))))) (q (q (q (q (w 0x1c226802a8073 0xa2003c3f30bca 0x2c6c42b885d10a6 0x5f2003c009000e) (w 0x4844ba80a71a26 0x83426a816d0396 0xfa42fb80390bee 0x5da015c5e509aa)) (q (w 0x2f5c5f0884d0c86 0x30c4015882f074e 0x14d405e80b90eaa 0x213c42188451082) (w 0x94c3a780071092 0x14a003c28f0012 0x6ac39e402b90ea 0x25940b0800f057e))) (q (q (w 0x181c02680670cf2 0xfa402b867110fa 0x2bc01488391442 0x17f422680bd0172) (w 0x14cc1b684d9051e 0x24129874f000e 0x7fc0fb8bc0801f 0x21fc1e380210162)) (q (w 0x1c299836d001e 0xac358400f8012 0xe9a015c2530e9e 0x4fa016c5e1005a) (w 0x1a540f2825f007a 0x19c0df802b12ca 0x1d1c3038293009a 0x1d54618802d109a)))) (q (q (q (w 0x210c42280bd0172 0x14cc0078849109e 0x1d3c118800709b2 0x1e147800904a6) (w 0x402007cd1d0291 0x12016c23103fe 0x942234005800e 0x30415c881b105a)) (q (w 0x20d429a8028800f 0x2400e844d1072 0x2400e800701ce 0x2cec40e4007800a) (w 0x2b12002c005000e 0xf1c063857d10aa 0x14b415882530e9e 0x8c405782b9004a))) (q (q (w 0x259434740078012 0xa1c23b88a101ee 0x1d3c30780c30582 0x2e415c802504a6) (w 0x1f2014c231015e 0x25d40f3817d01ca 0xe615b811f06e6 0x5a443e8857104e)) (q (w 0xa456281d50e8e 0x1c41c8a210ebe 0xae401280b9015e 0xdb4129874f0182) (w 0x6c4118852d0562 0x2e411640078012 0xec1e380c7039e 0x14b415882530e9e))))))) (q (q (q (q (q (q (w 0x2a1a014c0090462 0x3bc0768965047e 0x2bc5628281130e 0xdb4129874f017a) (w 0x24118852d0562 0xe442b403b800e 0x7740f0887d0ed6 0x1d7c01d81d50e8e)) (q (w 0xfcc01488391442 0xdb405c80070362 0xaa2003c0090a5a 0x240d88007003a) (w 0xc7c26c84fc800f 0x26c41c3803103ca 0x178441f811f14a2 0x94c3a78027056e))) (q (q (w 0x2bc060882d0a5a 0x2411880b90eca 0x57c06881e28053 0xb642b08b5708aa) (w 0x50c01488851852 0xf1c129874f158a 0x1d94057852d017a 0xa600482310172)) (q (w 0x14b40ff88ff1781 0x335c01440318012 0xf1c004852d0572 0x11040af40298062) (w 0x4f4493823f069a 0x1f43a18063165a 0x7414888850eca 0x259441f867f00ce)))) (q (q (q (w 0x25c0b080cd0196 0xa40e78a0b00f2 0x21fc1e380bd0062 0x94c3a78231000e) (w 0x1e004852d06da 0x2bc56281df1125 0x2411882b9004a 0x1ac2014c2530e9e)) (q (w 0xac4129874f0ad2 0x32bc2968b8d0462 0x32c201cc0090afa 0xa401c803b83b2) (w 0x21142be82b1195e 0x8c40038849109e 0x1600480050a5a 0x205409e821b05ed))) (q (q (w 0x1b9c057850b047e 0x2bf435c88d515ae 0x1ac435a86b70cfa 0x16b2003c0091266) (w 0x36c27083af0436 0x1b8435d83c71576 0x4bc1fb403d8cee 0xf41e4404b8012)) (q (w 0x2bc12680251266 0x2e441f3403d8012 0x5bc34d815d0b76 0x86c5c88a2c80a3) (w 0x138426f85ad0b76 0xd3402083af0616 0x24cc01e805f102a 0x93401280af00a2))))) (q (q (q (q (w 0x1c30782330182 0x191201ec009078e 0x1ba028c58308fa 0x2fec0258c0708c6) (w 0x183c028803d08f6 0xf1c0048933000e 0xf241e2835a807b 0x2bc1268025057a)) (q (w 0x2054270876e804b 0x181c126802500be 0x33c23b847d0b66 0xf42c2813703de) (w 0xf61e380091266 0xd6c07983751215 0xb1419888d5069a 0x19dc15e86cd0dc2))) (q (q (w 0x17844d84051878e 0x24456801d07ee 0xd3402080f5003b 0xcec025805100be) (w 0x2bc12685b3017a 0x6cc42a858319ae 0xf1c499803d036e 0x4e4007403d8012)) (q (w 0x3e49986b5045a 0x181c46181ef15f9 0x16b435e821a8083 0x8fc1be80630a16) (w 0xf1c499890b005e 0xf1c0e7804b003a 0x2bc05c80c10012 0x762c18585007a)))) (q (q (q (w 0x142c46a8229118d 0x181c149806715fa 0x24cc2c28583003a 0x241e3803d039e) (w 0xdec55d401d815e 0x1b2c23e8a850dbe 0x3c15081370d8e 0xf1c0e789330096)) (q (w 0x33c07180410012 0xf40e780b9003a 0x146558009078e 0x24002819506da) (w 0x740028c44803b 0xf602f834c803b 0x11dc01240418656 0x183c1198983181e))) (q (q (w 0x15f442a803f000e 0x2429683c70082 0x3c57e8aa4800f 0xfc42a800701c6) (w 0x2429683c70afa 0x14b44f2836d1956 0x1400e8c450012 0x1c0028cfc800f)) (q (w 0x17c457f88e4800b 0x8415f80030726 0x1d4a003c0090a6a 0x43c003813915ce) (w 0x1e0048003004e 0x106c0b181810079 0x8406a80af04be 0x1c3f7883d0462)))))) (q (q (q (q (q (w 0xf1c49985350006 0x1404a80dd0012 0xc1c04940078012 0x23bc2f88abd00e6) (w 0x25431e88330fbe 0x14d41b689330006 0x1154472847308d2 0x1fa007c0091216)) (q (w 0x239423489330a6a 0x76004890b08aa 0x961d7841111d5 0x5c03280bb003d) (w 0x2ac084801f92ea 0x50c16980250e5e 0x3c00e8d150fca 0x14d41b6843b012a))) (q (q (w 0x1400185fd000e 0x3e00488e508e6 0x1b441885590145 0x181408381470c4e) (w 0x11cc257807316f2 0x17c449985350c7a 0x1cd40b582311066 0x2e43a98109027a)) (q (w 0x12200ec0090006 0x6c032807b071a 0x118c22a8975002e 0x5ac084801d1202) (w 0x1d4c39a80bd0156 0xfcc00188330fbe 0x14d41b68933012a 0x4f409a80090172)))) (q (q (q (w 0x3545bc80708037 0xf1c29a82310042 0x7a00ec00905b2 0x2ac084801f85a6) (w 0x7468a87e50e5e 0x25431e8473095e 0x4d4004853506da 0x1c007801b027a)) (q (w 0x24cc045401d800a 0x24480845508c6 0x5c0888c088043 0x5ac0558109003e) (w 0x8468a87e50e5e 0xdb404a801b003a 0x2400280070a6a 0x374007813d026a))) (q (q (w 0x3540fa8bd6800f 0x4bc43e8cab0462 0x1c405886b1072 0x2400280030c7a) (w 0xc5738238800f 0x24001883d0012 0x2e41ba802e801f 0x24cc29683270826)) (q (w 0x3c004890b078e 0xdb4002809507e6 0x6e00480070a5a 0x14b40078327009d) (w 0x2541e3801b0012 0x3e0048007000a 0x3c41c802710f9 0x240028003012a))))) (q (q (q (q (w 0x1ac40cd8504801f 0x6e11882d916f2 0x335c06b824b0791 0x6c23184550166) (w 0x1f7c1188031017a 0x1fdc1e3804101ba 0x24296836d1072 0x7c407882848037)) (q (w 0xd3423a81c500aa 0x14b449983c717d2 0xd200ec3270012 0xfe44bf875d08f2) (w 0x3545eb82c7018a 0x7440580dd0fd6 0x3c00d832711ee 0xdb400280030c7a))) (q (q (w 0x1e00480070a5a 0x3e11880d50a49 0xc41787fb19fa 0xf8c242401b8012) (w 0x255420c83bb0782 0x24640fd8181069a 0x3545eb80af01e6 0x33f400ec0090a6a)) (q (w 0x2114424863d0036 0x14001882f0ff6 0x4fa00dc0070012 0xcec0d0401f941a) (w 0x26941428adb07c6 0x3545eb80c512aa 0x8619380090a6a 0x20bc1d3884d19fa)))) (q (q (q (w 0x212442287fb0006 0x2e2c4d240258012 0x9400d402f864e 0x2462002c007000a) (w 0x124c13980cb0bde 0x2214433802d0bee 0x14d40f280bd001a 0x17dc3d240078012)) (q (w 0x164409887ee8037 0x123c00a84011756 0x10bc4c5850f15ca 0xc1c4ec83f6802b) (w 0x6c00a8321068e 0x1e0048535000e 0x343a081531829 0x965d583f6802b))) (q (q (w 0x19b408281570e5d 0x92016c42f07e6 0x1c1db83cb002a 0x143c190804e800f) (w 0x3443385f70926 0xb2012c0090a6a 0xfd4016c9d9096e 0x52018c3f30956)) (q (w 0xc401283b70796 0x1c00280090a6a 0x340c64007800a 0x1406081ae802b) (w 0x1400ac01507ee 0xb43f94007800e 0x1d3c060881304a6 0x2429a8005000e)))))))) (q (q (q (q (q (q (w 0x9605b883c800f 0x21ca003c005000e 0xaa016c501001a 0x79405e804d04aa) (w 0x131a015c6070676 0x7bc45d83b708e6 0x1d32018c6070b0a 0x3743f140358c9a)) (q (w 0x100c14785e517c6 0x10bc0158035141e 0x12ac05c8c3107d2 0x4cc2c88018806b) (w 0x170c2498be70033 0xd401ec8690eca 0x10bc25580b91862 0x49201ac28d07d2))) (q (q (w 0x2c8c056804300ba 0x2bc076891904ba 0x14d4303804d017a 0x10e00480b90462) (w 0x10bc25580b9007a 0x143a01ec13507d2 0x4fc2398af70642 0x1ad457e86971112)) (q (w 0x5fa024c5350956 0x281418381791366 0xc402482930802 0x14d4303833b0172) (w 0xf400d81350012 0x311421784ab006a 0x26a00dc035007a 0x13540b6822f01c2)))) (q (q (q (w 0x17ec0528b030002 0x1d3c40188171402 0x187c00485350036 0x1fdc01588ac8003) (w 0x22b200dc001107e 0x6c41f87f70086 0x33e2000c4ab0002 0x4015801b8182)) (q (w 0x43ec8007000a 0x40738005000e 0x6a015c005000e 0xac00087d90086) (w 0x39c00380050956 0x600280070002 0x120c38186bf0435 0x27e44a188bb0796))) (q (q (w 0x6ec1ac854b10ee 0x1c00083570372 0x2429a80050956 0x2eac01c83f48003) (w 0xfd2003c3f30956 0x6dc01d80291756 0x2429a84ab000e 0x233a003c3f30afa)) (q (w 0x3ac1dd83c108ca 0x6e29a803f039a 0x12ac00d80070029 0x279400280250012) (w 0x1e00080090a6a 0x221400681050fe1 0xd32003c005000e 0x22ac0af87870046))))) (q (q (q (q (w 0x156c3038b39161e 0x2429a857d065e 0x3d200ac0af0182 0x1f6c195834301b6) (w 0x18241498afd007e 0x2f40578039002a 0xcec5878aa50a6a 0x7a00dc0090c0e)) (q (w 0xfc3ed83cb0656 0x54304829315fa 0xe405c80bd015e 0x2c3c303833b0036) (w 0x2429a89e5154a 0x17940c3831e802b 0x2f9c200840306fe 0x304416842f07d2))) (q (q (w 0x2e42498765028a 0x1c2558015107e 0x208a000c001000a 0xedc3ad8be70182) (w 0x21dc4fc802d01d2 0x140008549106a 0x1d4a000c0090a6a 0x2400180b90102)) (q (w 0x1e00080050932 0x20ca00ac4990101 0x240008003000e 0x240018024800f) (w 0x7cc0338b568037 0x168411885a70cf2 0x2d043ef857b0082 0x159406e8b1d076e)))) (q (q (q (w 0x20d429a866705aa 0x6c27f80030fee 0x1c05e80af0012 0x2212000c0050002) (w 0x1e20582ef004e 0x21dc50980e908dd 0x6e2a4835506b2 0x153406a8b130041)) (q (w 0x4fa00fc009064e 0xd340e483c10066 0x7340798b230302 0x2f5c00788951232) (w 0x2e405e853501aa 0xe7c093812b015e 0x12ac09783f70012 0x240008005000e))) (q (q (w 0x286c07780848043 0x15f42918a1112fe 0x49c0038021064e 0x2429a800100ee) (w 0x10c0074007817a 0x1bac0e3834a8043 0x34c12a40118022 0x181c19d88950112)) (q (w 0x1dc1148010804b 0x2752014c0090a6a 0x95437586b10ac2 0xcec29a805f0a16) (w 0xa2015c0090c0e 0x9401582290122 0x181c29a80770042 0x2e405e8009073e)))))) (q (q (q (q (q (w 0x2429a8b3d015e 0x5c01b86728043 0xf2c14786f90e72 0x27e4501801b0eb6) (w 0x2e405e80770042 0x14d459e861f015e 0x7400740178012 0x21dc59e8c45001f)) (q (w 0x1c00b80090a6a 0x5e00284ab0002 0x30742c680230051 0x1dc303839f0a46) (w 0x24193854d0a6a 0x12ac00f8c448037 0x1c59e80170036 0x400280bd015e))) (q (q (w 0xfda003c0090a6a 0x2540138667110e 0x3c1fb40178012 0x4ac013863d0956) (w 0x140048095024e 0x1400b80070002 0x2400080070a6a 0x37400a87e4802f)) (q (w 0x34043ad800e8037 0x1ce200ec63d0956 0x6a010c9f90796 0x12ac00e8021001e) (w 0x6e31e80090a6a 0x2f5c00782bf04d9 0x1f9400a874c801f 0x54c0b580dd001e)))) (q (q (q (w 0x18f425586670036 0x2cf40048095004e 0x1c29a80050172 0xba007c0090002) (w 0x14d416a80450196 0x7c27f863d0012 0x12ac0008017001e 0x37400280070cce)) (q (w 0x3408287ea8003 0x2f9c2e18018800f 0x304413842f07d2 0x2e43af81510926) (w 0x36000800510c6 0x23c09f83c30691 0x2b41608bb10d2e 0x11cc023800b10fe))) (q (q (w 0x1064142805f09e2 0xafc0fd81811646 0x8c406a8bd71232 0x218c435880b0956) (w 0x2f400482b510fa 0x32ac05c875f015e 0x40068839000a 0x9240eb8bcc8017)) (q (w 0xdf42688beb1582 0x17944718be310ae 0x283c2018307051e 0x10bc1f481510802) (w 0x30405c88270ebe 0x202c255800710fa 0xc43f852d10d6 0x400288390012))))) (q (q (w 0x221c65540038016 0x1e004852d0cce 0x16e416c8b790349 0x7143f48bcd0022) (w 0x1bac1ad80bd0172 0x14b40348c1d0b1a 0x3600488f7064e 0x21f4006800710fd)) (w 0x12ac00182b5193e 0x4435880b000a 0x980090016 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h20 h28 h32 h36 h44 h58 h59 h64 h79 h92 h96 h100 h110 h120 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4088,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1143 21),(R (R Z2165 u74 74) u110 110),(R u92 Z3098 92)⟩,⟨⟨(R u79 Z334 79),Z4165,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1452 21),Z2399,Z3327⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1698 65) 101),Z2607,Z3753⟩,⟨Z933,(R u101 Z1934 101),Z2813,Z4000⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4117,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1214,Z2206,Z3166⟩,⟨(R u10 (R u1 Z408 1) 10),(R Z1524 u32 32),Z2425,Z3495⟩,⟨(R u79 Z754 79),Z1765,Z2647,Z3854⟩,⟨(R u92 Z1020 92),(R u101 Z1985 101),(R Z2855 u120 120),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1280 121),(R u37 Z2278 37),Z3227⟩,⟨(R u12 (R u10 Z475 10) 12),Z1566,Z2478,Z3550⟩,⟨(R u79 Z805 79),(R u36 Z1822 36),(R (R Z2696 u100 100) u120 120),Z3916⟩,⟨(R u85 Z1060 85),(R u36 Z2023 36),(R u121 Z2932 121),Z4037⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4149,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2342,Z3293⟩,⟨Z554,(R u96 (R u92 Z1633 92) 96),Z2560,Z3644⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),Z2767,Z3958⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R u121 Z2978 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4093,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1158 85),(R (R Z2169 u74 74) u110 110),(R u57 Z3111 57)⟩,⟨(R u79 Z344 79),(R u85 Z1490 85),Z2409,Z3417⟩,⟨Z671,(R u36 Z1723 36),(R (R Z2616 u59 59) u179 179),Z3767⟩,⟨Z956,(R u101 Z1941 101),Z2824,Z4006⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4121,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1222 96),Z2220,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),Z1533,Z2429,Z3505⟩,⟨(R u79 Z764 79),(R u36 Z1774 36),Z2652,Z3899⟩,⟨Z1028,(R u101 Z1995 101),(R (R Z2881 u64 64) u184 184),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4137 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u10 Z1296 10),(R u37 Z2290 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z484 10),(R u96 (R u79 Z1582 79) 96),(R Z2484 u110 110),Z3602⟩,⟨(R u79 Z812 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),(R Z3943 u20 20)⟩,⟨(R u85 Z1065 85),(R u36 Z2029 36),(R u121 Z2937 121),Z4042⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4153,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u96 (R u92 Z1421 92) 96),Z2346,Z3302⟩,⟨Z558,(R u96 (R u92 Z1644 92) 96),(R (R Z2567 u58 58) u178 178),Z3663⟩,⟨Z901,(R u101 Z1896 101),Z2776,(R Z3982 u20 20)⟩,⟨(R u85 Z1109 85),(R u121 Z2093 121),(R u121 Z2982 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),Z2188,(R u121 Z3132 121)⟩,⟨Z370,Z1506,Z2414,Z3470⟩,⟨(R u10 Z684 10),(R u36 Z1728 36),Z2636,Z3813⟩,⟨Z971,(R u37 Z1960 37),Z2830,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4125,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1239 57),Z2252,(R Z3205 u110 110)⟩,⟨(R u12 (R u10 Z463 10) 12),(R u96 Z1539 96),Z2444,Z3521⟩,⟨(R u79 Z775 79),Z1791,(R u36 Z2659 36),Z3905⟩,⟨Z1038,(R u101 Z1999 101),(R u57 Z2924 57),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1339 u74 74),(R Z2325 u110 110),Z3245⟩,⟨(R u12 Z520 12),(R u96 (R u79 Z1587 79) 96),(R u57 Z2490 57),Z3611⟩,⟨(R u96 Z819 96),(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101),Z3950⟩,⟨(R u85 Z1073 85),Z2052,(R u121 Z2941 121),(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z291,Z4157,Z291,Z291⟩,(R u96 (R u92 Z1427 92) 96),Z2354,(R Z3311 u120 120)⟩,⟨(R u12 Z570 12),(R u96 (R u92 Z1651 92) 96),Z2586,Z3670⟩,⟨Z921,Z1905,Z2797,Z3986⟩,⟨Z1128,(R u121 Z2106 121),(R u121 Z3036 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z403,Z1518,(R u79 Z2418 79),Z3475⟩,⟨(R (R Z720 u74 74) u110 110),Z1756,Z2643,Z3821⟩,⟨Z981,(R u37 Z1971 37),Z2851,Z4014⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4129 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1256,(R (R Z2273 u76 76) u100 100),(R Z3209 u110 110)⟩,⟨(R u12 (R u10 Z471 10) 12),Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u12 Z790 12),Z1811,Z2677,Z3912⟩,⟨(R u21 Z1048 21),(R u36 Z2016 36),(R u57 Z2928 57),(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z141,Z4145,Z141,Z141⟩,Z1358,Z2335,Z3261⟩,⟨Z532,(R u79 Z1595 79),Z2541,Z3633⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1885 37),Z2753,Z3954⟩,⟨(R u21 Z1078 21),(R (R Z2063 u100 100) u120 120),(R u121 Z2973 121),Z4051⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),Z4161,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u96 (R u92 Z1438 92) 96),Z2387,Z3321⟩,⟨(R u79 Z645 79),(R u37 (R u1 Z1672 1) 37),Z2591,Z3742⟩,⟨Z927,(R u37 Z1910 37),(R Z2803 u120 120),Z3996⟩,⟨(R u21 Z1133 21),(R u10 Z2135 10),(R u121 Z3040 121),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4089,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1144 21),(R (R Z2166 u74 74) u110 110),Z3099⟩,⟨⟨(R u79 Z335 79),Z4166,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1458 21),(R Z2404 u15 15),Z3328⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1703 65) 101),Z2610,Z3754⟩,⟨Z934,(R u101 Z1935 101),Z2814,Z4001⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4118,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1216 96),Z2217,Z3167⟩,⟨(R u10 (R u1 Z415 1) 10),(R u96 Z1527 96),(R u79 Z2426 79),Z3500⟩,⟨(R u79 Z759 79),(R u36 Z1770 36),Z2648,Z3866⟩,⟨Z1022,(R u101 Z1986 101),(R Z2856 u120 120),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1282,(R u37 Z2281 37),Z3231⟩,⟨(R u10 Z476 10),Z1571,Z2479,Z3551⟩,⟨(R u96 (R u79 Z806 79) 96),(R u36 Z1825 36),(R (R Z2698 u100 100) u120 120),Z3917⟩,⟨(R u85 Z1061 85),(R u36 Z2024 36),(R u121 Z2933 121),Z4039⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4150 u120 120),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u92 Z1369 92),Z2343,(R u96 Z3294 96)⟩,⟨(R u79 Z555 79),(R u96 (R u92 Z1637 92) 96),(R (R Z2562 u58 58) u178 178),Z3645⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),Z2768,Z3959⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),(R u121 Z2979 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4095 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1159 85),Z2170,(R u57 Z3112 57)⟩,⟨(R u79 Z346 79),(R u85 Z1493 85),Z2411,Z3418⟩,⟨Z674,(R u36 Z1724 36),(R (R Z2618 u59 59) u179 179),Z3769⟩,⟨(R Z957 u20 20),(R Z1957 u110 110),Z2826,Z4007⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4122,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1225 96),Z2221,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z455 u74 74),Z1536,Z2435,Z3506⟩,⟨(R u79 Z771 79),(R u36 Z1775 36),(R u36 Z2653 36),(R Z3900 u20 20)⟩,⟨(R u92 Z1030 92),(R u101 Z1996 101),(R (R Z2884 u64 64) u184 184),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u10 Z1305 10),(R Z2299 u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u96 Z1583 96),(R Z2485 u110 110),Z3603⟩,⟨(R u96 (R u79 Z813 79) 96),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u37 (R u21 Z2716 21) 37),Z3944⟩,⟨(R u85 Z1066 85),(R u36 Z2030 36),(R u121 Z2938 121),Z4043⟩⟩,⟨⟨⟨Z284,(R Z4154 u120 120),Z284,Z284⟩,(R u92 Z1422 92),Z2348,(R u96 Z3303 96)⟩,⟨(R Z562 u76 76),(R u96 (R u92 Z1645 92) 96),Z2579,Z3665⟩,⟨Z903,(R u101 Z1898 101),Z2777,Z3983⟩,⟨(R u85 Z1110 85),(R u121 Z2096 121),(R u121 Z3026 121),(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨Z382,Z1507,(R u79 Z2415 79),Z3471⟩,⟨Z705,Z1729,Z2639,Z3816⟩,⟨Z972,(R u37 Z1961 37),Z2832,Z4011⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1242 57),Z2255,Z3206⟩,⟨(R u10 Z465 10),(R u96 Z1540 96),Z2450,Z3522⟩,⟨(R u79 Z776 79),Z1808,(R u36 Z2661 36),Z3907⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),(R u57 Z2925 57),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1341,Z2330,Z3258⟩,⟨(R u12 Z521 12),(R u96 Z1588 96),Z2511,Z3612⟩,⟨(R u96 Z823 96),(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101),Z3951⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2058 u100 100) u120 120),(R u121 Z2942 121),Z4047⟩⟩,⟨⟨⟨Z293,Z4158,Z293,Z293⟩,(R u92 Z1429 92),Z2382,Z3317⟩,⟨(R u12 (R u10 Z576 10) 12),(R u96 Z1656 96),Z2588,Z3697⟩,⟨Z922,(R u37 Z1906 37),Z2798,Z3991⟩,⟨Z1129,Z2117,(R u121 Z3037 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1203 u20 20) u32 32),Z2198,(R u121 Z3150 121)⟩,⟨Z404,Z1519,Z2420,Z3488⟩,⟨(R Z721 u110 110),Z1758,Z2644,Z3823⟩,⟨Z982,(R u37 Z1972 37),Z2852,Z4015⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4130,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 Z1268 121),(R (R Z2274 u76 76) u100 100),(R Z3210 u110 110)⟩,⟨(R u12 (R u10 Z472 10) 12),Z1545,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546⟩,⟨Z792,(R Z1813 u100 100),Z2682,Z3913⟩,⟨(R u21 Z1052 21),(R u36 Z2017 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4146,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2339,Z3262⟩,⟨(R Z538 u15 15),(R u79 Z1596 79),Z2547,Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),Z2764,Z3955⟩,⟨(R u21 Z1080 21),Z2064,(R u121 Z2974 121),Z4052⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4162 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u92 (R Z1444 u76 76) 92),Z2388,Z3322⟩,⟨(R u79 Z647 79),(R u37 (R u1 Z1677 1) 37),Z2592,Z3746⟩,⟨Z929,(R u37 Z1911 37),Z2806,Z3997⟩,⟨(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3041 121),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4090,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1154 u151 151),(R Z2167 u74 74),Z3105⟩,⟨⟨Z336,Z4167,Z336,Z336⟩,(R u21 Z1462 21),(R Z2406 u15 15),Z3385⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1704 65) 101),Z2613,Z3756⟩,⟨Z936,(R u101 Z1937 101),Z2815,Z4002⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4119,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u96 Z1219 96),Z2218,Z3178⟩,⟨(R u65 Z443 65),(R u96 Z1529 96),(R u79 Z2427 79),Z3501⟩,⟨(R u79 Z762 79),(R u36 Z1771 36),Z2649,Z3868⟩,⟨(R u92 Z1024 92),(R u101 Z1987 101),Z2862,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4135,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1288,(R u37 Z2284 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z478 10),(R (R Z1574 u15 15) u32 32),(R Z2482 u110 110),Z3560⟩,⟨(R u79 Z807 79),(R u36 Z1831 36),(R (R Z2699 u100 100) u120 120),Z3941⟩,⟨(R u85 Z1062 85),Z2025,(R u121 Z2935 121),Z4040⟩⟩,⟨⟨⟨Z173,Z4151,Z173,Z173⟩,(R u92 Z1372 92),Z2344,(R u96 Z3297 96)⟩,⟨(R u79 Z556 79),(R u96 (R u92 Z1639 92) 96),(R (R Z2563 u58 58) u178 178),Z3651⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),Z2770,Z3960⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),(R u121 Z2980 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4096 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1166 85),Z2181,(R u57 Z3117 57)⟩,⟨(R Z349 u69 69),Z1496,(R u79 Z2412 79),Z3427⟩,⟨(R u10 Z677 10),(R u36 Z1726 36),(R (R Z2619 u59 59) u179 179),Z3773⟩,⟨(R Z959 u20 20),Z1958,Z2827,Z4008⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1231 u120 120),Z2222,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 (R u10 Z460 10) 12),(R u96 Z1537 96),Z2437,Z3517⟩,⟨(R u79 Z773 79),Z1782,(R u36 Z2655 36),Z3901⟩,⟨Z1031,(R u101 Z1997 101),(R (R Z2885 u64 64) u184 184),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3239⟩,⟨(R u12 Z515 12),(R u96 (R u79 Z1585 79) 96),(R Z2487 u110 110),Z3608⟩,⟨(R u96 Z817 96),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u37 (R u21 Z2719 21) 37),Z3945⟩,⟨(R u85 Z1068 85),Z2031,(R u121 Z2939 121),Z4044⟩⟩,⟨⟨⟨Z287,(R Z4155 u120 120),Z287,Z287⟩,(R u92 Z1424 92),Z2349,(R u96 Z3306 96)⟩,⟨(R u12 (R u10 Z566 10) 12),(R u96 Z1647 96),Z2580,Z3666⟩,⟨(R Z904 u20 20),(R u101 Z1901 101),Z2778,Z3984⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),(R u121 Z3027 121),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨Z400,Z1510,Z2416,Z3472⟩,⟨(R Z718 u74 74),Z1737,Z2641,Z3817⟩,⟨Z979,(R u37 Z1969 37),Z2849,Z4012⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4127,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u57 Z1248 57),Z2261,(R Z3207 u110 110)⟩,⟨(R u10 Z469 10),(R u96 Z1541 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨Z777,Z1809,(R u36 Z2664 36),Z3908⟩,⟨(R u21 Z1045 21),Z2009,(R u57 Z2926 57),(R (R Z4030 u20 20) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1353,Z2332,Z3259⟩,⟨(R u12 Z522 12),(R u96 (R u79 Z1589 79) 96),(R u121 Z2516 121),Z3613⟩,⟨Z830,(R u37 Z1876 37),(R u101 (R u85 Z2745 85) 101),Z3952⟩,⟨Z1076,(R (R Z2060 u100 100) u120 120),(R u121 Z2944 121),Z4048⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4159,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 (R u92 Z1431 92) 96),Z2383,Z3318⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1659,Z2589,Z3701⟩,⟨Z924,(R u37 Z1907 37),Z2799,Z3992⟩,⟨(R u21 Z1130 21),(R u10 Z2124 10),(R u121 Z3038 121),Z4082⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R (R Z1208 u20 20) u32 32),Z2201,Z3155⟩,⟨Z405,Z1520,(R u79 Z2421 79),Z3489⟩,⟨(R (R Z722 u74 74) u110 110),(R Z1760 u100 100),Z2645,Z3824⟩,⟨Z983,(R u37 Z1974 37),(R Z2853 u120 120),Z4016⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4131,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1271 121),(R (R Z2275 u76 76) u100 100),Z3211⟩,⟨(R u12 (R u10 Z473 10) 12),Z1546,Z2466,Z3547⟩,⟨(R u12 Z795 12),(R Z1814 u100 100),Z2688,(R Z3914 u120 120)⟩,⟨(R u21 Z1053 21),Z2019,(R u121 Z2930 121),Z4034⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4147,(R u36 Z148 36),(R u36 Z148 36)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2340,Z3263⟩,⟨(R u79 Z550 79),(R u79 Z1598 79),Z2548,Z3641⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),Z2765,Z3956⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),(R u121 Z2975 121),Z4054⟩⟩,⟨⟨⟨Z332,(R Z4163 u120 120),Z332,Z332⟩,Z1447,Z2390,Z3323⟩,⟨(R u79 Z648 79),(R u37 (R u1 Z1678 1) 37),Z2593,Z3747⟩,⟨Z930,(R u37 Z1913 37),Z2811,Z3998⟩,⟨(R u21 Z1141 21),Z2145,Z3052,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4092,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),(R (R Z2168 u74 74) u110 110),(R u57 Z3106 57)⟩,⟨(R u79 Z343 79),(R Z1470 u157 157),(R Z2408 u15 15),Z3415⟩,⟨(R Z669 u69 69),Z1712,(R (R Z2615 u59 59) u179 179),Z3765⟩,⟨Z954,(R u101 Z1938 101),Z2823,Z4004⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4120 u120 120),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1220,Z2219,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u96 Z1530 96),(R u79 Z2428 79),Z3503⟩,⟨(R u79 Z763 79),(R u36 Z1773 36),(R u36 Z2650 36),Z3896⟩,⟨(R u92 Z1026 92),(R u101 Z1988 101),(R (R Z2880 u64 64) u184 184),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u10 Z1294 10),(R u37 Z2287 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z479 10),(R (R Z1577 u15 15) u32 32),(R Z2483 u110 110),Z3598⟩,⟨(R u96 (R u79 Z811 79) 96),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2700,Z3942⟩,⟨(R u85 Z1064 85),(R u36 Z2028 36),(R u121 Z2936 121),Z4041⟩⟩,⟨⟨⟨Z179,Z4152,Z179,Z179⟩,Z1393,Z2345,(R u96 Z3300 96)⟩,⟨(R u79 Z557 79),(R u96 (R u92 Z1643 92) 96),(R (R Z2565 u58 58) u178 178),Z3661⟩,⟨Z883,(R u101 Z1895 101),Z2771,(R Z3981 u20 20)⟩,⟨(R u85 Z1108 85),Z2086,(R u121 Z2981 121),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4097,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),Z2183,(R u57 Z3118 57)⟩,⟨Z353,Z1500,Z2413,Z3445⟩,⟨(R u10 Z683 10),(R u36 Z1727 36),Z2630,Z3810⟩,⟨Z969,(R u37 Z1959 37),Z2829,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4124,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,Z2250,Z3186⟩,⟨(R u12 (R u10 Z462 10) 12),(R u96 Z1538 96),Z2439,Z3519⟩,⟨(R u79 Z774 79),Z1785,Z2658,Z3902⟩,⟨(R u92 Z1033 92),(R u101 Z1998 101),(R u57 Z2923 57),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1316 92),(R u101 Z2322 101),Z3242⟩,⟨(R u12 Z516 12),(R u96 Z1586 96),Z2488,Z3610⟩,⟨Z818,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u37 (R u21 Z2720 21) 37),Z3947⟩,⟨(R u85 Z1069 85),Z2046,(R u121 Z2940 121),Z4045⟩⟩,⟨⟨⟨Z288,Z4156,Z288,Z288⟩,(R u96 (R u92 Z1425 92) 96),Z2351,(R u96 Z3309 96)⟩,⟨(R u12 (R u10 Z567 10) 12),(R u96 (R u92 Z1650 92) 96),Z2583,Z3668⟩,⟨(R Z906 u20 20),(R u101 (R Z1904 u69 69) 101),Z2796,Z3985⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R u121 Z3028 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1180,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z402,Z1517,(R u79 Z2417 79),Z3473⟩,⟨(R (R Z719 u74 74) u110 110),Z1755,Z2642,Z3820⟩,⟨Z980,(R u37 Z1970 37),Z2850,Z4013⟩⟩,⟨⟨⟨Z88,Z4128,Z88,Z88⟩,(R u57 Z1251 57),(R (R Z2271 u76 76) u100 100),(R Z3208 u110 110)⟩,⟨(R u12 (R u10 Z470 10) 12),(R u96 Z1542 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u12 Z788 12),Z1810,Z2675,Z3911⟩,⟨(R u21 Z1046 21),Z2011,(R u57 Z2927 57),(R Z4031 u20 20)⟩⟩,⟨⟨⟨Z139,(R Z4144 u120 120),Z139,Z139⟩,Z1355,Z2333,Z3260⟩,⟨Z528,(R u79 Z1591 79),Z2537,Z3632⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1880 37),(R u101 (R u85 Z2746 85) 101),Z3953⟩,⟨(R u21 Z1077 21),(R (R Z2062 u100 100) u120 120),(R u121 Z2945 121),Z4049⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 (R u92 Z1433 92) 96),Z2385,Z3319⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 (R u1 Z1666 1) 37),Z2590,Z3703⟩,⟨Z925,(R u37 Z1908 37),(R Z2802 u120 120),Z3995⟩,⟨(R u21 Z1131 21),(R u10 Z2126 10),(R u121 Z3039 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4116,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u96 Z1213 96),Z2205,Z3158⟩,⟨Z406,(R Z1521 u32 32),(R u79 Z2424 79),Z3491⟩,⟨(R (R Z723 u74 74) u110 110),(R Z1761 u100 100),Z2646,Z3825⟩,⟨Z1018,(R Z1983 u167 167),(R Z2854 u120 120),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1277 121),Z2276,Z3226⟩,⟨(R u12 (R u10 Z474 10) 12),Z1553,Z2467,Z3548⟩,⟨(R (R Z801 u15 15) u32 32),(R u36 Z1819 36),(R (R Z2694 u100 100) u120 120),Z3915⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),(R u121 Z2931 121),Z4036⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4148,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2341,Z3291⟩,⟨(R u79 Z551 79),(R u79 Z1599 79),Z2551,Z3642⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),Z2766,(R Z3957 u120 120)⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),(R u121 Z2977 121),Z4055⟩⟩,⟨⟨⟨Z333,(R Z4164 u120 120),Z333,Z333⟩,(R u21 Z1449 21),Z2394,Z3325⟩,⟨Z654,(R u101 (R u65 Z1692 65) 101),Z2594,Z3752⟩,⟨Z932,(R u101 Z1932 101),Z2812,Z3999⟩,⟨(R u21 Z1142 21),(R Z2164 u110 110),(R u92 Z3088 92),Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
