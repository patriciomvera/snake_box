import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966515908636) (lf 57349) (lf 57349)) (lf 8486322024707295297670) (lf 7315628109) (lf 1117024664621465768)) (node (node (lf 112709673787525) (lf 12214362166) (lf 112709673787525) (lf 112709673787525)) (lf 3288702993) (lf 14698569875) (lf 141303419363565)) (node (lf 3691175955) (lf 4228341787) (lf 123709890863261) (lf 8523833435)) (node (lf 12819030159) (lf 1614019) (lf 8634112179769926238370) (lf 3227943))) (node (node (node (lf 2483101701) (lf 12080930868) (lf 2483101701) (lf 2483101701)) (lf 1417379) (lf 6375989319) (lf 7584194605)) (node (node (lf 927837190414786694) (lf 15302418532) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 423386199232135190) (lf 1007699)) (node (lf 2214780949) (lf 499771) (lf 12913288357382577635406) (lf 69827176546398)) (node (lf 6509830161) (lf 125357547602052) (lf 8707908163813707907236) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 1925283) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 1712209) (lf 69826572574799)) (node (node (lf 7674638256168252833928) (lf 14362173526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170917) (lf 16644776150) (lf 2056403)) (node (lf 120407060603027) (lf 103916332482716) (lf 17114587343) (lf 9408965512754617893054)) (node (lf 55528894275589) (lf 1035941177349128326) (lf 128108608413863) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 1925288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 132505178595473) (lf 131407143362735)) (node (node (lf 1946329107) (lf 136354743648356) (lf 1946329107) (lf 1946329107)) (lf 12282290327) (lf 14698569883) (lf 16577781975)) (node (lf 121508719730837) (lf 17114325175) (lf 141302345474257) (lf 3326211)) (node (lf 1368103) (lf 12175328519692063703106) (lf 8121032807) (lf 11275468816)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 11342766217) (lf 15906513101) (lf 909419)) (node (node (lf 95118293049477) (lf 125356540198966) (lf 95118293049477) (lf 95118293049477)) (lf 97318524493969) (lf 6241689621) (lf 141303419363537)) (node (lf 5838921751) (lf 12819341499) (lf 123160135041180) (lf 16846119099)) (node (lf 999887088542466190) (lf 1613893) (lf 55531981545509) (lf 3195179))) (node (node (node (lf 4630683653) (lf 1335363) (lf 4630683653) (lf 4630683653)) (lf 1532079) (lf 7449731087) (lf 110016382146554406048989228)) (node (node (lf 44533509398537) (lf 1925187) (lf 44533509398537) (lf 44533509398537)) (lf 12550840499) (lf 119311441649815) (lf 679987)) (node (lf 2147663892) (lf 4094074909) (lf 123710025162959) (lf 141304358985967)) (node (lf 123705863938193) (lf 6912925767) (lf 1892455) (lf 3195211))) (node (node (node (lf 4764803079) (lf 16644333688) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 62128917192783) (lf 69826438291503)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 8255152219) (lf 1728691)) (node (lf 33537319477275) (lf 8523341883) (lf 53332622934096) (lf 141303956250849)) (node (lf 99517413531813) (lf 5436399625) (lf 9076870068535266394310) (lf 3178861))) (node (node (node (lf 139273) (lf 100067638165556) (lf 139273) (lf 139273)) (lf 12819243183) (lf 132506252353681) (lf 9372026984762365821102)) (node (node (lf 1946329093) (lf 131956831289446) (lf 1946329093) (lf 1946329093)) (lf 12282405033) (lf 6510321755) (lf 2039929)) (node (lf 8117414157133615939732) (lf 4228358177) (lf 141302345441441) (lf 3162395)) (node (lf 10847144907794593103878) (lf 1925325) (lf 8121098345) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 10469859356) (lf 1335431) (lf 1335431)) (lf 15637749925) (lf 13758931085) (lf 1958123)) (node (node (lf 9731956871) (lf 131953610063926) (lf 9731956871) (lf 9731956871)) (lf 132503030833321) (lf 50583038361620) (lf 141303419117745)) (node (lf 12282159251) (lf 12819325083) (lf 53332690001999) (lf 8255152189)) (node (lf 999903581216882830) (lf 565253) (lf 486445941139456036) (lf 3326251))) (node (node (node (lf 10000343173) (lf 15033172003) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 16040730831) (lf 130307497500845)) (node (node (lf 114908697059465) (lf 16107724912) (lf 114908697059465) (lf 114908697059465)) (lf 12550824083) (lf 9076798002144061571270) (lf 2007267)) (node (lf 1269787) (lf 499741) (lf 15101321423) (lf 141304358887615)) (node (lf 417827) (lf 56630687883271) (lf 61029808136231) (lf 3178833))) (node (node (node (lf 10134560903) (lf 12215189558) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 62128917192781) (lf 110621361574202983892762670)) (node (node (lf 10134659219) (lf 15772418144) (lf 10134659219) (lf 10134659219)) (lf 34088551858214) (lf 4501428942933745877018) (lf 16443547829)) (node (lf 3394471143134332092428) (lf 69823216705591) (lf 123710025212121) (lf 141303889133792)) (node (lf 125906229469349) (lf 468418346409820168) (lf 9076870068535266164902) (lf 3211631))) (node (node (node (lf 92368641532038) (lf 123157382692916) (lf 92368641532038) (lf 92368641532038)) (lf 11745419407) (lf 1728595) (lf 62129856946257)) (node (node (lf 172037) (lf 16108052592) (lf 172037) (lf 172037)) (lf 12215287976) (lf 794717) (lf 17249018089)) (node (lf 10805797015) (lf 4161241120) (lf 9445746397716005191840) (lf 3293467)) (node (lf 100616656707719) (lf 1794243) (lf 128108608659625) (lf 126453501706256)))) (node (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 483373) (lf 1695823) (lf 7584194661)) (node (node (lf 13892722831) (lf 14362894422) (lf 13892722831) (lf 13892722831)) (lf 1466419) (lf 51682885648454) (lf 9445818464107209818288)) (node (lf 14429642887) (lf 9224227824150620029082) (lf 69825364418639) (lf 8188035132)) (node (lf 53328528777233) (lf 6778560517) (lf 130307497681061) (lf 3309875))) (node (node (node (lf 13221601413) (lf 15435874339) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 13893165199) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 17047249022) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32988906012708) (lf 9076798002144061472918) (lf 2023651)) (node (lf 10537361555) (lf 103916399665309) (lf 17114587355) (lf 9445881521099734106302)) (node (lf 1466531) (lf 127007486173319) (lf 495453140528185382) (lf 3244383))) (node (node (node (lf 13355835527) (lf 15033761888) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 7583965201) (lf 140203907735759)) (node (node (lf 12013723795) (lf 126459138850916) (lf 12013723795) (lf 12013723795)) (lf 12282388647) (lf 14832853147) (lf 16712130743)) (node (lf 103914386186381) (lf 140200551866551) (lf 141302345490641) (lf 3227907)) (node (lf 125905692565637) (lf 647245) (lf 66527500755045) (lf 3187075))) (node (node (node (lf 9887797121271134814221) (lf 15772057652) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8781505959783715618958) (lf 6107619411) (lf 508967238281003088)) (node (node (lf 99516339626131) (lf 17047576702) (lf 99516339626131) (lf 99516339626131)) (lf 16644473000) (lf 761933) (lf 2056315)) (node (lf 12819062935) (lf 565315) (lf 1859683) (lf 3309861)) (node (lf 127005338427527) (lf 6241787981) (lf 136905372803301) (lf 136349106503696))))) (node (node (node (node (node (lf 548869) (lf 100066027552796) (lf 548869) (lf 548869)) (lf 11342766245) (lf 7315496973) (lf 1117024664621449384)) (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 7583703085) (lf 981902380672499858) (lf 132507192107217)) (node (lf 5838659603) (lf 8254906427) (lf 123160135155916) (lf 8523833403)) (node (lf 14966841495) (lf 1630403) (lf 1876069) (lf 3309863))) (node (node (node (lf 4630585349) (lf 12214255651) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 7449731143) (lf 7315693645)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 119311441748167) (lf 1007667)) (node (lf 1543675913) (lf 4094124085) (lf 123710025195735) (lf 69827176546366)) (node (lf 10805813393) (lf 1630279) (lf 9003056068993060733092) (lf 3227975))) (node (node (node (lf 1105927) (lf 16107044899) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 6510223439) (lf 69826572574767)) (node (node (lf 1543675923) (lf 15772336214) (lf 1543675923) (lf 1543675923)) (lf 12685058213) (lf 16644833497) (lf 2056371)) (node (lf 14698373275) (lf 103915929829532) (lf 9371954918371161194702) (lf 141304358969585)) (node (lf 10773132750418740527108) (lf 5436399685) (lf 131407143526599) (lf 3309923))) (node (node (node (lf 1122313) (lf 16107503728) (lf 1122313) (lf 1122313)) (lf 4228243471) (lf 132506252353741) (lf 140203773255855)) (node (node (lf 3556941843) (lf 139653278580836) (lf 3556941843) (lf 3556941843)) (lf 16577388711) (lf 16846119067) (lf 16577781943)) (node (lf 121508719730829) (lf 17114325167) (lf 123709890896033) (lf 3350935)) (node (lf 56628540203047) (lf 1695949) (lf 66528037642341) (lf 98965710602256)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 15637749927) (lf 14027432077) (lf 876643)) (node (node (lf 112710479093893) (lf 126456051843126) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849705) (lf 6174687300) (lf 141303419363505)) (node (lf 47832446984211) (lf 12685107355) (lf 1826911) (lf 1144052309766652090)) (node (lf 999903581619568790) (lf 630853) (lf 57731139018789) (lf 3244331))) (node (node (node (lf 4630814725) (lf 1597603) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 4058707078566841466894) (lf 132507057823949)) (node (node (lf 1771031555610981269512) (lf 1597547) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12148170899) (lf 122609976631495) (lf 67076786634802)) (node (lf 1476558856) (lf 499765) (lf 140202833862871) (lf 141304358985951)) (node (lf 1335331) (lf 5839052807) (lf 57731273252903) (lf 3244363))) (node (node (node (lf 2617434119) (lf 17046683683) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 53331750412305) (lf 61029808201775)) (node (node (lf 3422740499) (lf 125359358771296) (lf 3422740499) (lf 3422740499)) (lf 34638307680279) (lf 6376087635) (lf 9224480056518695862450)) (node (lf 33537050976269) (lf 4228309039) (lf 53332622934048) (lf 141304291852528)) (node (lf 95119098552453) (lf 7047094341) (lf 9076870068535266394278) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 12080144436) (lf 92918464454791) (lf 92918464454791)) (lf 11879702671) (lf 1080987069898670284) (lf 9372022478413690945710)) (node (node (lf 3557007381) (lf 136354877866086) (lf 3557007381) (lf 3557007381)) (lf 16711606453) (lf 6510321755) (lf 17249018101)) (node (lf 8117414157133615939724) (lf 4228259873) (lf 141302345375905) (lf 3195163)) (node (lf 100617059377319) (lf 1695939) (lf 13282196226605860044900) (lf 117657408552976)))) (node (node (node (node (lf 1597575) (lf 15771861020) (lf 1597575) (lf 1597575)) (lf 15637815465) (lf 15906611405) (lf 1925347)) (node (node (lf 96216999387271) (lf 136351656640566) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 6174572564) (lf 9445818464107210014928)) (node (lf 14429642899) (lf 16845889723) (lf 69825498701911) (lf 7315628093)) (node (lf 1318945) (lf 6778560517) (lf 468429893160960036) (lf 3178801))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 14027448463) (lf 1080994218402152652)) (node (node (lf 114908697043081) (lf 16643981379) (lf 114908697043081) (lf 114908697043081)) (lf 1482805) (lf 8191327264458147414166) (lf 2007251)) (node (lf 1270046982634954770) (lf 4094074925) (lf 17114603743) (lf 141304358756543)) (node (lf 811043) (lf 98531217821735768159698950) (lf 495453140528414790) (lf 3211601))) (node (node (node (lf 13355786375) (lf 1376323) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 53331750395921) (lf 140203907735783)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 34088551858198) (lf 14967087323) (lf 17114800375)) (node (lf 88521223397525) (lf 69823216672815) (lf 123710025179345) (lf 3162371)) (node (lf 125905424130181) (lf 57179302821896) (lf 9076870067985174806694) (lf 3285391))) (node (node (node (lf 92368641532036) (lf 125356405981236) (lf 92368641532036) (lf 92368641532036)) (lf 16040452263) (lf 712787) (lf 62129856946225)) (node (node (lf 434197) (lf 16643981419) (lf 434197) (lf 434197)) (lf 16644489396) (lf 6510321693) (lf 17249018073)) (node (lf 10805764239) (lf 4161142816) (lf 9445746397716005126304) (lf 3326235)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 136905372803303) (lf 9664552976)))) (node (node (node (node (lf 1089541) (lf 1376291) (lf 1089541) (lf 1089541)) (lf 483375) (lf 5436465223) (lf 62129722662989)) (node (node (lf 11745222791) (lf 15033172035) (lf 11745222791) (lf 11745222791)) (lf 3691421747) (lf 51682885648406) (lf 9445818464106941382832)) (node (lf 14429905047) (lf 1548349) (lf 105785658228184424664186958) (lf 7248511036)) (node (lf 6509830173) (lf 125907840311429) (lf 130307766132901) (lf 3326259))) (node (node (node (lf 11074183301) (lf 15436374118) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 16040845519) (lf 69826572574823)) (node (node (lf 7674638247921714299016) (lf 123159664394326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32988906012692) (lf 9076798001593970114710) (lf 2023635)) (node (lf 12550643867) (lf 103915996946589) (lf 140202699579599) (lf 9445881521099733975230)) (node (lf 1859747) (lf 127008023044231) (lf 495452590436827174) (lf 3293535))) (node (node (node (lf 11208417415) (lf 15302197348) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 101553901350691461298487312) (lf 140203907735727)) (node (node (lf 14161240211) (lf 15301697636) (lf 14161240211) (lf 14161240211)) (lf 12282388631) (lf 14967070931) (lf 17114783975)) (node (lf 121506572230797) (lf 17114325179) (lf 123709890961617) (lf 3252619)) (node (lf 125906229436549) (lf 630851) (lf 7047274597) (lf 3219847))) (node (node (node (lf 9887797121271134789636) (lf 131953475846196) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1450033) (lf 5839151123) (lf 508967238281003056)) (node (node (lf 99516339626117) (lf 136355548954736) (lf 99516339626117) (lf 99516339626117)) (lf 1531963) (lf 761885) (lf 1040507)) (node (lf 12819062927) (lf 581699) (lf 6913040483) (lf 3326245)) (node (lf 127005875298439) (lf 7315529805) (lf 132506789388457) (lf 139647641436176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879653543) (lf 14027432133) (lf 1925227)) (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 7583703057) (lf 6241804309) (lf 132507192107185)) (node (lf 3691175943) (lf 3959840795) (lf 123160135155868) (lf 17114816731)) (node (lf 14966841487) (lf 1728707) (lf 59930162520133) (lf 3326247))) (node (node (node (lf 1409392645) (lf 12215148598) (lf 1409392645) (lf 1409392645)) (lf 1925293) (lf 5302181903) (lf 7315693613)) (node (node (lf 44533509398541) (lf 15436636262) (lf 44533509398541) (lf 44533509398541)) (lf 92484965266054652776169490) (lf 122610110881991) (lf 811091)) (node (lf 2214780937) (lf 4094124061) (lf 140202833862875) (lf 69827176415294)) (node (lf 15100813469) (lf 5839118407) (lf 9003074083391570215076) (lf 3342663))) (node (node (node (lf 1543577607) (lf 16107462768) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 7583965263) (lf 62129856700463)) (node (node (lf 3422724115) (lf 131955757547606) (lf 3422724115) (lf 3422724115)) (lf 12148056213) (lf 1794139) (lf 1859795)) (node (lf 981886983818403986) (lf 1564735) (lf 1843297) (lf 141304358969569)) (node (lf 10773348927599370608674) (lf 7047012421) (lf 127008828350631) (lf 3342691))) (node (node (node (lf 73735) (lf 16644374648) (lf 73735) (lf 73735)) (lf 7449600047) (lf 123709085556881) (lf 9372026984762366017710)) (node (node (lf 172051) (lf 15435915366) (lf 172051) (lf 172051)) (lf 105015642742935) (lf 9224371956933029675162) (lf 16577650871)) (node (lf 6936696433977169445004) (lf 1144019321196298414) (lf 141302345441489) (lf 3178765)) (node (lf 56628540137479) (lf 1679555) (lf 7584161893) (lf 100065222246416)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (lf 11879653541) (lf 14832738501) (lf 1007723)) (node (node (lf 112711552966797) (lf 12214689846) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849681) (lf 6174687252) (lf 141303419347153)) (node (lf 47832446984199) (lf 16845873339) (lf 53332690034775) (lf 8255283293)) (node (lf 999903581619568782) (lf 6778626117) (lf 59930162274341) (lf 3260715))) (node (node (node (lf 2508919334607006007301) (lf 14362001443) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1925307) (lf 14027448519) (lf 132507057823917)) (node (node (lf 2951695242168969035784) (lf 1925315) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12550856883) (lf 118211661586583) (lf 2023669)) (node (lf 2147663880) (lf 4094009373) (lf 15101321431) (lf 141304358953199)) (node (lf 303139) (lf 6912794631) (lf 61029808365639) (lf 3293515))) (node (node (node (lf 4764917767) (lf 17046986878) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 6510223437) (lf 110620845065368920025317422)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 30239992635415) (lf 8255168603) (lf 16712114405)) (node (lf 3394471143134332141588) (lf 8523341879) (lf 53332622835744) (lf 141304291852512)) (node (lf 125905692598437) (lf 57179973926980) (lf 8781695141208057757862) (lf 3309933))) (node (node (node (lf 92918464454789) (lf 13087703092) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 1008921229322190992) (lf 1974385)) (node (node (lf 237589) (lf 139653412798566) (lf 237589) (lf 237589)) (lf 16711606441) (lf 761947) (lf 16712114409)) (node (lf 8117414155484147122316) (lf 4094042145) (lf 9445746397716005191888) (lf 3244315)) (node (lf 96218610196615) (lf 1794255) (lf 132506789404901) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 15906480269) (lf 2056427)) (node (node (lf 113809185431687) (lf 139650191573046) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 1761367) (lf 9445818464107210014896)) (node (lf 118209782145171) (lf 12550824091) (lf 69825498701903) (lf 8188166236)) (node (lf 270365) (lf 6778626117) (lf 486444291670442020) (lf 3211569))) (node (node (node (lf 13221568645) (lf 15301640227) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 14966972615) (lf 1080994218401956012)) (node (node (lf 114910844559501) (lf 16644595832) (lf 114910844559501) (lf 114910844559501)) (lf 33538661834773) (lf 9076798002144061571222) (lf 2007219)) (node (lf 1270064574820999186) (lf 4094074909) (lf 140202699612375) (lf 140204578824383)) (node (lf 1351843) (lf 127008023109831) (lf 495453140528414758) (lf 3293521))) (node (node (node (lf 10134610055) (lf 1597608) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488437388) (lf 7584096337) (lf 132507192058063)) (node (node (lf 14161191059) (lf 136354475212896) (lf 14161191059) (lf 14161191059)) (lf 30239925518358) (lf 14832853203) (lf 16712130791)) (node (lf 103914386186389) (lf 11732696719070832541742) (lf 141302345490649) (lf 3187075)) (node (lf 99517413499013) (lf 57179973926920) (lf 1908841) (lf 3342703))) (node (node (node (lf 1155085) (lf 126455917625396) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 745555) (lf 62129856716849)) (node (node (lf 3557007381) (lf 16644923512) (lf 3557007381) (lf 3557007381)) (lf 136351657132200) (lf 6510321741) (lf 16712016089)) (node (lf 12819112087) (lf 4026925088) (lf 9445746397715736690848) (lf 3178789)) (node (lf 127004935774343) (lf 1679437) (lf 132506789404841) (lf 15771762704)))) (node (node (node (node (lf 872488965) (lf 1376419) (lf 872488965) (lf 872488965)) (lf 10994736881380318609442) (lf 6376005711) (lf 62129722662957)) (node (node (lf 13892706439) (lf 15033983072) (lf 13892706439) (lf 13892706439)) (lf 3959857203) (lf 47834259308566) (lf 9445818463007429755056)) (node (lf 118209782145159) (lf 4094124085) (lf 12913153249393756520526) (lf 2089087)) (node (lf 270353) (lf 112163408068740) (lf 9003074085041039229124) (lf 3277119))) (node (node (node (lf 13221666949) (lf 1925155) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 16040714383) (lf 62129856897103)) (node (node (lf 7674638256168252850316) (lf 125358687682646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 29140413874196) (lf 136904298930391) (lf 2023603)) (node (lf 14698127515) (lf 103916332548268) (lf 14967038159) (lf 9445881521099197104318)) (node (lf 1351717) (lf 1035945575865442498) (lf 131407277777095) (lf 3318163))) (node (node (node (lf 13355901063) (lf 15436415078) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 132506252353743) (lf 140203773452495)) (node (node (lf 7748434236364146507923) (lf 15772450916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819292327) (lf 16846151899) (lf 17114783959)) (node (lf 103914386137229) (lf 12819292335) (lf 141302345474265) (lf 3260675)) (node (lf 6641602578041397330052) (lf 745549) (lf 66528037642343) (lf 85771570872336))) (node (node (node (lf 86321394720901) (lf 136351522422836) (lf 86321394720901) (lf 86321394720901)) (lf 3288719377) (lf 14698602707) (lf 508967238012370992)) (node (node (lf 98966046916740) (lf 139654083887216) (lf 98966046916740) (lf 98966046916740)) (lf 4228358203) (lf 6241755165) (lf 1007707)) (node (lf 14966546575) (lf 680003) (lf 106993846205060452603936802) (lf 3162407)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 136904835899561) (lf 10940022812))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 14832771277) (lf 893035)) (node (node (lf 112711552868493) (lf 123157516910646) (lf 112711552868493) (lf 112711552868493)) (lf 11216124826914795126800) (lf 5570600981) (lf 141303419363561)) (node (lf 5838659591) (lf 4501284810151336230938) (lf 121510666272924) (lf 17114816699)) (node (lf 855771900466610318) (lf 1859779) (lf 59930162520101) (lf 3162411))) (node (node (node (lf 2483200005) (lf 548899) (lf 2483200005) (lf 2483200005)) (lf 1433763) (lf 7449862223) (lf 7315497005)) (node (node (lf 44532435656713) (lf 876611) (lf 44532435656713) (lf 44532435656713)) (lf 12282405043) (lf 135804250415303) (lf 811059)) (node (lf 2214764553) (lf 4094074925) (lf 15101321435) (lf 69826371108926)) (node (lf 15100813457) (lf 6912860231) (lf 9003074085041038983332) (lf 3162443))) (node (node (node (lf 2617319431) (lf 16643981347) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 5436465169) (lf 69826438291535)) (node (node (lf 5570207763) (lf 136353804124246) (lf 5570207763) (lf 5570207763)) (lf 9002857884217955877012) (lf 6376104027) (lf 1859763)) (node (lf 1286173) (lf 4228341815) (lf 53332690051105) (lf 141304358904033)) (node (lf 10773348923200854310916) (lf 4765294601) (lf 131407143297191) (lf 3211625))) (node (node (node (lf 73733) (lf 17047027838) (lf 73733) (lf 73733)) (lf 11879702695) (lf 132505178579089) (lf 8855513644349823500462)) (node (node (lf 3556941843) (lf 15772467302) (lf 3556941843) (lf 3556941843)) (lf 9076653868811560468630) (lf 1810525) (lf 9372063017957162926262)) (node (lf 8117288054694580748428) (lf 4228358193) (lf 123709622460577) (lf 3277079)) (node (lf 10846928735012479320070) (lf 1794253) (lf 8121032805) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 11342749833) (lf 15906480325) (lf 1941739)) (node (node (lf 918828892453707908) (lf 15772074038) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 5503483924) (lf 141303419347121)) (node (lf 10256777044238822162438) (lf 12819325107) (lf 69825498701915) (lf 8255283261)) (node (lf 999903581619536014) (lf 827461) (lf 486445941139456068) (lf 3309867))) (node (node (node (lf 9463472261) (lf 14362632278) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 14966989007) (lf 132507057627309)) (node (node (lf 114908697059469) (lf 16107044931) (lf 114908697059469) (lf 114908697059469)) (lf 12282388627) (lf 122609976533143) (lf 2056437)) (node (lf 2147647496) (lf 499757) (lf 140202833862863) (lf 141304358887647)) (node (lf 319523) (lf 56630687948871) (lf 56631493189671) (lf 3342667))) (node (node (node (lf 4765048839) (lf 12080971828) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 7583965261) (lf 110621361578709332567638062)) (node (node (lf 3025491222364862709779) (lf 15033262176) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 34638307581975) (lf 6376087579) (lf 16712114357)) (node (lf 3394471143134332141580) (lf 8523341871) (lf 53332488618016) (lf 141304291786976)) (node (lf 99517145063557) (lf 43985163288584) (lf 9076843046387410583718) (lf 3342701))) (node (node (node (lf 92368171745412) (lf 117659824472116) (lf 92368171745412) (lf 92368171745412)) (lf 12819226791) (lf 1080978823360118928) (lf 62129856946281)) (node (node (lf 3556941829) (lf 16107044971) (lf 3556941829) (lf 3556941829)) (lf 16711590057) (lf 6510321741) (lf 16712114393)) (node (lf 8117414157133615890572) (lf 4161241136) (lf 8302034753247350751392) (lf 3277083)) (node (lf 127005338443943) (lf 1925327) (lf 136904835916005) (lf 125353990062096)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 1941613)) (node (node (lf 11745239183) (lf 14362001475) (lf 11745239183) (lf 11745239183)) (lf 1080961229026328744) (lf 52232641372183) (lf 8892402629997261095088)) (node (lf 12282159239) (lf 16845856923) (lf 69825364451415) (lf 8188166204)) (node (lf 6509830173) (lf 5167947781) (lf 486445941139210276) (lf 3309873))) (node (node (node (lf 11074117765) (lf 15302156388) (lf 11074117765) (lf 11074117765)) (lf 3288702989) (lf 16040714439) (lf 1067481769849749676)) (node (node (lf 6493974569610265067656) (lf 17046683715) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 29140480991253) (lf 9076770979996205891734) (lf 2056439)) (node (lf 1270064576834273307) (lf 4094009373) (lf 14967070935) (lf 9445881521099734106334)) (node (lf 1368227) (lf 118211393151111) (lf 468430992672604198) (lf 3211615))) (node (node (node (lf 11208351879) (lf 14362673238) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 6510223377) (lf 132507192058031)) (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (lf 34088551759894) (lf 16846135515) (lf 16712130775)) (node (lf 121506572230805) (lf 12819325111) (lf 123710025179297) (lf 3195139)) (node (lf 125906229502117) (lf 57179973910536) (lf 62129454243941) (lf 3252619))) (node (node (node (lf 9887797121270329483268) (lf 12080472116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452239) (lf 679955) (lf 62129722499121)) (node (node (lf 3556941829) (lf 17046683755) (lf 3556941829) (lf 3556941829)) (lf 16644489384) (lf 6510321693) (lf 9445854497302812360920)) (node (lf 10403111055) (lf 1597507) (lf 9445746396616225063072) (lf 3227941)) (node (lf 127005875364007) (lf 5436448837) (lf 136904835915945) (lf 131951059927056)))) (node (node (node (node (lf 1409359877) (lf 12080021539) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 7449747535) (lf 7584194637)) (node (node (lf 13892968591) (lf 15301640259) (lf 13892968591) (lf 13892968591)) (lf 3557187603) (lf 51682885550102) (lf 1007715)) (node (lf 963870385950048390) (lf 4094124061) (lf 12913288357932669026382) (lf 69826438225983)) (node (lf 794657) (lf 1026932878448541828) (lf 9003074085041039229092) (lf 3350935))) (node (node (node (lf 13221798021) (lf 1335403) (lf 13221798021) (lf 13221798021)) (lf 4094009357) (lf 8781650092566125265038) (lf 62129856897071)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32988905898004) (lf 15034163414) (lf 2056419)) (node (lf 102814874558611) (lf 103916332548252) (lf 17114587351) (lf 9445881518900173848766)) (node (lf 55528894341157) (lf 963883583311200390) (lf 131407277777063) (lf 3342687))) (node (node (node (lf 13356032135) (lf 1376363) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 123709085573265) (lf 140203773452463)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 12819292311) (lf 14967070875) (lf 17114783927)) (node (lf 121506572181645) (lf 140200551833775) (lf 123709890961569) (lf 3293443)) (node (lf 8412490009117514285188) (lf 745551) (lf 7584161895) (lf 10939924496))) (node (node (node (lf 95117487743109) (lf 139650057355316) (lf 95117487743109) (lf 95117487743109)) (lf 7583703087) (lf 14430134419) (lf 508966138500743216)) (node (node (lf 1237015) (lf 139654620758136) (lf 1237015) (lf 1237015)) (lf 4228341811) (lf 123709890977949) (lf 1007675)) (node (lf 14966841499) (lf 811075) (lf 15504023779) (lf 3211559)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 136905372803241) (lf 11275567132))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c92480c3a90931 0x11cc24d49038df6 0x1c54350848a920b 0x24263508724920f) (w 0x14c40c7805d087d 0xaea485c26904da 0x243e14d890d81e6 0x244636e853b0961)) (q (w 0x244e2db86a705a9 0x5b248ac0f30251 0x169a48bc411081a 0x71a2d0c5a10d62) (w 0x143a987550eea 0x246613b80a08b4f 0x246e35e86c70b95 0x1c8a48ec1090251))) (q (q (w 0x1b0439b491f8c76 0x1a409649218d76 0x249635182d29247 0x249e298852707e5) (w 0xb4a494c6a90935 0x11cc246492b8536 0x24be36e84b4925b 0x24c609c80f902c9)) (q (w 0x12ce25986bb0971 0x12e619480eb0575 0x24ce13782dd0401 0x1ea249ac57b0b65) (w 0xd8c11749378fb6 0x24ee35285929273 0x12d249ec6fb0e41 0x1a84390493f8a5a)))) (q (q (q (w 0x123a4a1c4991283 0x1bec391494588e6 0x74446e822e928f 0x1c924a4c1b50392) (w 0x253637d894b869a 0x1daa4a7c1f500c1 0xa6c15e476b8fb6 0x254e1a2837292a3)) (q (w 0xf843c787bd0f59 0x1b3c4274955843a 0x1094214894292af 0x8743b18790884b) (w 0x1e4648484988853 0x1c9a4a1c6a70b25 0x90c11749598c76 0x212445a801892b7))) (q (q (w 0x7cc37185d0916b 0x257e1ac822e92bb 0x123a4b0c7010e49 0x1e3c10e49638d52) (w 0x259609e81888f1f 0x1392335c4370cd5 0x1c6a0a0c4810282 0x1cac38549678c32)) (q (w 0x1cae115822909ba 0xdca4b4c6fb0e31 0xd34168496b869a 0x25be195896892db) (w 0x61c21a84df0a85 0x1f643c344df831e 0x1de03b821d0eca 0xae22a1c7090d95))))) (q (q (q (q (w 0x1aa415d4971866a 0x25d622a854c92e7 0x1f424bbc32b0e31 0x19344bcc3e1126e) (w 0x25f6351894a92f7 0xa6c168497f92da 0x260e3eb87589303 0x18d24c2c0050f16)) (q (w 0x261e2ce85a3049a 0xf8400289830f55 0x262614d82b89307 0x1c5a4c5c69f0b21) (w 0x144c24c498d8636 0x26461c7848a931f 0x26024c9c3890915 0x1a9c1684995869a))) (q (q (w 0x26660e8859e932f 0x63c0c4831106c9 0x1d863b187609337 0x163a3b1c2ab01b9) (w 0x267e245899d8d4a 0x1b2a4d0c6170e29 0x1bec38a49a3855a 0x269e0f0896c934b)) (q (w 0xefa4d4c19f0a95 0x14fc21a89ab8706 0x186444849ad80be 0x129425f49af9112) (w 0x26c639c86af0dee 0x26ce278897710f5 0xa6c4dac32b0575 0x21cc4dcc0f3136f)))) (q (q (q (w 0x26f622a854e9377 0x167c4dd49bf833e 0x13c438a86170c32 0x26ec4bb88689377) (w 0x18bc1f949bb89e2 0xe0c34d8695085a 0x270e08482d69383 0x8144e089bb1365)) (q (w 0x7f411782ef0406 0x1be4382870704de 0x1cdc39f86150d5e 0x17c0db86d5135a) (w 0x26b62e285c70b82 0x151416e89b10e7d 0x1a6c12386929363 0x1b544d889ac9367))) (q (q (w 0x1bda4d6c5c70b82 0x1cfc39c84a50d5e 0x26ee0cf83709363 0xcac1b849c58656) (w 0x271c4e18868938f 0x1a4c4d98636938f 0x272e21a83be9393 0x2736133820503f9)) (q (w 0x8ba4e7c9cb0e7d 0xcac1ba49d18e0e 0x2756084849e93a7 0x25d24ebc6210e2d) (w 0x276e28989d9833e 0x27763f381a31009 0xb524efc6730e2d 0x3fc09649e18536)))))) (q (q (q (q (q (w 0x27961c7849293c7 0x185c30c869510f5 0x27a6076880093cf 0x26924f5c4410a9d) (w 0xbbc102887f13ce 0x279e27885c70b82 0x80c4f6c9a10b3d 0x21fc43986fb0d9a)) (q (w 0x279c27885c50b82 0x27be17789b913cf 0x13c44f7896f1129 0x279e17789e703e6) (w 0x27924f7c9e51111 0x124f8c4f101e6 0x22523acc75b0eb2 0x1b342ce475b9372))) (q (q (w 0x26b44f3886693e7 0x3724b7c4f112de 0x1b2c00c870b09c6 0x8a416082c503b6) (w 0x7f417889f58456 0x213a4fbc6cd036e 0x102431b49f985d6 0x1c524fdc6950d36)) (q (w 0x27ec43189fd8c32 0x1bec0fe821f04ce 0x2184427886705d6 0x27ee278885b036e) (w 0x7741f382230e15 0xbac1ce86cb10f2 0x16744fb803f05b2 0x1bec38a86170b3e)))) (q (q (q (w 0xe2448349f7836e 0x167c2d1861713ff 0xbac0fe89f51403 0x13c40db89f710fe) (w 0x27de09d818a93eb 0x12fc25184a913e9 0x151436a83830dee 0x279c4b789fb0b8a)) (q (w 0x17c2e085c7135a 0x170402f89fb0d9a 0x25bc4d689e70b8e 0x26b6202839c92df) (w 0x185c2cf869703b6 0x26842ce49e78e2a 0x13c417886fb13ce 0x1a5c01f89ac93cf))) (q (q (w 0x11f42a149ad8b3e 0x18ac11783f30a87 0x16724fac60f0c5a 0x7dc16c89f5135a) (w 0x7724d6c1b713ce 0x16741758243007e 0x99c34781fd0b3e 0x1d3c0db86d5135a)) (q (w 0x1a3e37585450e3a 0x213a4d6c38f10e5 0x1f524f3c4f112ee 0x25b442849f58852) (w 0x280e30b869693f7 0x1aa44fd4a058882 0x27ba4fdc4f10916 0x121e354848712da))))) (q (q (q (q (w 0x143e887db0ead 0x41428a86090c9a 0xb5c4a587230362 0xe3c44449ef85a2) (w 0x281c1a689ee940f 0x121c24680e501e2 0x7f412b89fb06f2 0xe0c34789e705d6)) (q (w 0x17c0f081b70b52 0x1bec2e285c70b82 0x1d3c33684f1076a 0x121e4b785450e3a) (w 0x122c1c485a31359 0x21a41a682d10d52 0x121c0f982ef0406 0x17040f086eb12ee))) (q (q (w 0x25bc27886fb0b8a 0x1a3e1ff8714890f 0x124a4f3c1d110a1 0x7bc11749ef81be) (w 0x2826079895093f7 0x218a4c2c9850439 0x1d0c0cf8a0b937a 0x283e22b854e941b)) (q (w 0x3cc508c6a30575 0x213c509c9770656 0x285e2788a12942b 0x1d0c50cc9bd10f5) (w 0x87250dc87f033e 0x13c44de478b8f16 0x1c5250fc19f143b 0x163a510c48d0d42)))) (q (q (q (w 0x1eac1f04a238d3e 0xcec19c822e8f57 0x289e3508718944b 0x13c45064a298916) (w 0x21ea506c2ef10ce 0x283450d4a2b937e 0x25bc2788a17090e 0x28362f283cc890f)) (q (w 0xbbc4334a1b871e 0x4f42724a2d90fe 0x167a517c7050a72 0xfcc1178a318c62) (w 0x7f438287070406 0x129413782dd0e6e 0x6dc1c186f71362 0x1ba519c6cd00be))) (q (q (w 0x3cc15e40338066 0x28de0cf854e946b 0x9524f4c0f313d1 0xd3416b4a398106) (w 0x28f61c484929477 0x5ba51fc28512d5 0x4ec18c4a4180fa 0x291603487e09487)) (q (w 0xe242474a47825e 0x292e35187249493 0x12526c4ef0915 0x12323a9c7550ea6) (w 0x42424e475589e6 0x13c4079892c949f 0x294e07f849e94a3 0x215c0f98a5112ad))))))) (q (q (q (q (q (q (w 0x1bec4fe495783e6 0x13c4509886e94ab 0x293c4344a578d9e 0x255c52b847314a2) (w 0x293a4abc3a30d9e 0x279c2cf4a5788e6 0x152a4f3c617135e 0x9bc3a08a598a16)) (q (w 0x1c5437c82ef03fa 0x6dc36a886913ce 0x17142e385c100be 0xe8c52b819f09e2) (w 0x18544e849e78e86 0x279c0f989f893a3 0xbac44a495792ae 0xe8c52b895710fe))) (q (q (w 0x255e23983a3131e 0x279e0d681b11469 0x21ba4abca5112ad 0x25bc4ab8a1705de) (w 0x25bc4ab8857090e 0x7cc4334487890e 0x25be09e83f292af 0x27324fcc2ef10ad)) (q (w 0xd244fa49cd836e 0x1c8439282650c9a 0x296e033812e93eb 0xb5252ec6750a99) (w 0xbac4284a5f8212 0x127435482d494c3 0xd02532c10914c7 0x1d021a0c251061a)))) (q (q (q (w 0x3bc0974a6786c2 0x29ae142837494d3 0x1c62536c0830179 0x1da2537c2bb0d46) (w 0xa4c05e47698fb2 0x215c289886694e3 0x29d61ad874094e7 0x213a53bc9d1045e)) (q (w 0x34c0c44a7985da 0x29f606f848c94f7 0xc5618b83150d95 0x12be1c184af1395) (w 0x272e31083330e2d 0x24de1f089370f6d 0xc2c19e45218a42 0x7f41ac874094ff))) (q (q (w 0xd660db82290e0e 0x28253ac70714e9 0x13c42a74a8184e2 0xcfc11183429507) (w 0xd0e4d889ce867f 0xe0c0db81fd04de 0x299445d49b180be 0x25dc3f149cf910e)) (q (w 0x6742b980bf09ce 0x21ba4bbc9c70326 0x22124e3c9771302 0x1cfc1a289c712ee) (w 0xefc21a842d0872 0x1be41c183a3139e 0x1cda1dfc05f03c2 0x8241df89778a66))))) (q (q (q (q (w 0x121c4e689b105de 0x17c2e386d50b82 0x221c4ea88ba938f 0xefc39b850b138e) (w 0xbbc02f89cd0746 0x171c24389b10412 0x1c5a1dfc6d50b82 0x232c30c89c78656)) (q (w 0x270425e88d310e2 0x1c144e88a330dee 0x1cdc30a86af0df2 0xefc1da81b70a7e) (w 0x27344d882ef03de 0x17142e0805f0daa 0xd0a1dfc4870b8e 0xe0c36a83bf05ba))) (q (q (w 0xd0e2e385c100be 0x28b21dfca571191 0x255c1a188951372 0x10e44b743438686) (w 0xe0c493818f0316 0x219c0f9875a8b8b 0x255e207859e924f 0x249c516496f8b46)) (q (w 0xcc40ca8374924f 0x273e17788589363 0x121c1a189270e8a 0x28b44dc8870945b) (w 0x1d1442c81f3110e 0xd0e2438343124e 0x1c62493c19306e1 0x28ce19a8a2d89f6)))) (q (q (q (w 0x3d4542c4fb1259 0x1a6c2048694950f 0x2a2e258886e9513 0x2a3624e86a50b65) (w 0x2a12547c0ed1005 0x1b1c2d24a8581da 0x2a4e04b80be9523 0x123254ac63b0e41)) (q (w 0x15fc2e74a9789f6 0x5ba54cc6d50bde 0x197c1174a9b8106 0x2a7e29484b0953b) (w 0x2a8623e85230961 0x1b9408a847f096d 0x2a96299873a9547 0x28b2553c3890b49))) (q (q (w 0x10dc3344aa98df6 0x2ab6125816e9557 0x2abe323864912a9 0x16ca558c57f0b95) (w 0x26b42474ab38d3e 0x14b42ba4ab588e6 0x11742948574956f 0x2aee28085769573)) (q (w 0x2af629184ff0ae1 0x165a55fc6190e2d 0xe8c2e74ac18c32 0xea424f4ac383c2) (w 0xb9402d81fc958b 0xea446242e584de 0x2b261d4849c958f 0x63a4adc26912b5)))))) (q (q (q (q (q (w 0x1afc39c4acb8136 0x2b3e22c83d6959b 0x172a3b0c7610009 0x14ac2594ad18db6) (w 0x17b437085ce95a7 0x25c0c74ad58afe 0xd7e1af895e95af 0x19f24afc4fb0e35)) (q (w 0x16d256cc4590c76 0x18ec33d4adb8af6 0x2b7e31c874095bb 0x19fa570c30d0d95) (w 0x11a40604ae388b2 0x2b9e2bd85b695cb 0x1722574c0f5152d 0x91c2cf4aeb8afe))) (q (q (w 0x2bbe198880295db 0x1cfc39d865b13a1 0x2bce198880e95e3 0x194c53a893915e1) (w 0x1afc2d249398db6 0x8bc1ad873a95eb 0x1adc39f4af793a2 0x92c0ef473d8e7a)) (q (w 0x10f448c41df806e 0x246602b8a808e7f 0x77a172c1b705c9 0x185438541df836a) (w 0x199e30886668e17 0xef2332c6110cc9 0xe0c1e043bd8706 0x16061c385808783)))) (q (q (q (w 0xe72241c3850905 0xe041cf439d8702 0xe861c083a0873f 0x8020fec1b703f9) (w 0x6dc0ff4201836e 0x19a6308866883ff 0x18d2319c60f0c65 0x183c31b46358c1e)) (q (w 0x7760da81dc8c6f 0x19aa499c1b71265 0x6d44ad466b8c22 0x2a063088aaa92b7) (w 0x79a314c6070c51 0x6bc0f441e7835e 0xa960d882a483d3 0x70a1d9c37b0765))) (q (q (w 0x182432741c3835a 0x194630486508c9f 0x15f2326c6090c99 0x6b40e3457d8c16) (w 0x7160d681c4838f 0x17124e0c2251381 0x146421245c5834a 0x2aae3048aae884b)) (q (w 0x2b62485c26b1215 0x6b42d34aaf8bbe 0x1d7e3af80048b4f 0x123abc7570009) (w 0x1e1c10e40058eba 0x1e1e3c4821c8ebb 0xa9210ec78d0439 0x1e6c15247898f32))))) (q (q (q (q (w 0x1e363d383e0854b 0xf823ccc7a907c1 0x1ebc1f0479b8f5a 0x1e9e3e0857c87c3) (w 0x15f23d4c7c50af9 0x1f643be457d8f86 0x1d763ec875c8efb 0x1d5a3c6c7d90f19)) (q (w 0x1f6c3c347578fb6 0x1e663ed87988f0f 0x1e023bbc7d70eed 0x1f5c3d147818fae) (w 0x1e9e3eb87a68f47 0x872002c7d30009 0x1ef43b8421d8fa6 0x1eb63de87b48ee3))) (q (q (w 0x1d7a3d7c7bd0f75 0x1ef43cd475f8f7a 0x1dee3cf877a8f37 0x1e123b9c79f0ee5) (w 0x1e7c15247858f3e 0x1e7e4568018854b 0x621f5c3eb0031 0xe0400c4385870a)) (q (w 0x1ed645580188703 0x621bbc3770031 0xe1c00c43838706 0xf961f28018870f) (w 0x621f8c3f10031 0x228400c47bb90aa 0x1f0645c80188f7b 0x623e1c8b10031)))) (q (q (q (w 0x220c00c47c59132 0x1f5e45280188fa7 0x623ecc89d0031 0x1fa400c47db90da) (w 0x6640380188fd3 0xfca00bc01707e5 0x341f948079056 0x4e00983f2801b)) (q (w 0x1e7a1f9c841100d 0x6ec2c0479f9082 0x1ed641f87b48b03 0xe1a1bbc82906ed) (w 0x6cc3d443878376 0x15f60d9857c8f53 0x1eea3d3c1b30f4d 0x20dc3de47bb903a))) (q (q (w 0x1f0642687c08f7b 0x1f123e1c8450f85 0x20943e947c5905e 0x1f5e41d87d68fa7) (w 0x1f6a3ecc8330fb1 0x1f7c3f447db9042 0x663fe80188fd3 0x1ff638d86170b49)) (q (w 0x2612403c9430571 0x22d2415c29f053a 0x23d40068013002e 0x21b637185ce90ab) (w 0xa6c15d488383e6 0xa1430c8ae29133 0x22861d48874913b 0x229643d863b10e9)))))))) (q (q (q (q (q (q (q (w 0xdca455c38f11c5 0x178c44848ad850a 0x179c47148b19112 0x250e2f388889173) (w 0x2b6619583311001 0x246a57cc5e710e5 0x2b8a57dc6530bea 0x7cc2e54ae38bd2)) (q (w 0x1c8a57fc65315fb 0xa641694b018c72 0x2c1622080c09607 0x2c1e2c8869f0e29) (w 0x2c2623b84751305 0xaea585c0ed0925 0x4043ac4b0d92c6 0x25862878960961f))) (q (q (w 0x1126224845107c1 0x12da064c0c90269 0xaa452144518d82 0x181c304867a9623) (w 0x11fc08980dc9627 0x2c5607c81390556 0x1d9a58bc07d0f7a 0xb4a087c10f000a)) (q (w 0x2c0c16347678242 0xb4a581c0df0242 0x2c6e0808b198546 0x152a58ec4e90915) (w 0xb4a58fc4e90a1e 0x2440c74b218d52 0x2c9628587249647 0x16ca593c0e10ebd)))) (q (q (q (w 0x2cae2bd8b298c76 0xb42596c07d0181 0x3fc25a4b2f8d46 0x3400987c09663) (w 0x139c2464b3391f2 0x2cde30b8678966b 0x2da59cc1191645 0x30259dc0910106)) (q (w 0x109c33c40818102 0x2c3e0828b0e967b 0x227c59fc6190b1d 0x1c5a5a0c37906fe) (w 0x2afa5a1c6070c1a 0x104c12a4b458df6 0x3407d816f03aa 0x4ec3de8b17045e))) (q (q (w 0x24404c8097027a 0x237441b818f0316 0x183438a4b17962a 0x1c6437e8520968f) (w 0xa843554b4992d2 0x2d3637f87189697 0x1b743a04325864a 0x44c08c88b4969f)) (q (w 0x96c12e872296a3 0xdf41bc848a96a7 0xb1c15382f696ab 0x2d6623a899096af) (w 0x96c12c8b2f16a5 0x1ec63c687b0965f 0x2d6e12d825905ad 0x1c6a5a3c607168d))))) (q (q (q (q (w 0xe544cf4b5d846a 0x2d642904b5f8c46 0x2d5420e8b4716b3 0x2d361908b4c96c3) (w 0x267a5b0cb610a9d 0x16da5b1c62307ee 0x96456d4b65809a 0xe545844b6784ba)) (q (w 0x2da65aa848d0926 0x2dae21084270b65 0x1a6a5b2c04b16c9 0x15ec2c74b6d8ca6) (w 0xff4200859696df 0x1eac072875896e3 0x1834304872096e7 0xd24381872496eb))) (q (q (w 0x2de6329873c96ef 0x1c825bdc57b16c9 0x2df628a854d083e 0x2dfe31282350e2d) (w 0x1c5a5c0c34906e1 0xfc1c04b839446 0x2e1e3898596970b 0x2dfa5c4c34705a1)) (q (w 0xb1a4c5c6251316 0x4c3de4b7f81be 0x2d725c5c00d002e 0xfdc2454b5d8472) (w 0x1d043298750971b 0x6d45c24b8f8e76 0x2e4608d82e6970b 0x2e4e1d1850b0965)))) (q (q (q (w 0x163a5cac5150e49 0x1c8a5cbc6070c16 0x118405e4b998e06 0xed421f4b9b8132) (w 0x14f404c84610caa 0xfdc1fd8906973b 0x1e6c3e68628973f 0x19325d1c2411743)) (q (w 0xb9425d4ba58faa 0xcbc4c24ba78e82 0x2e061908b809753 0x172a5d5c34f06e5) (w 0x1f125d6c65703ee 0x230c00b800d0026 0xd563ce8354975f 0x1e76190834706e1))) (q (q (w 0x122a5d8c6bf0e81 0x25f41694bb388ea 0x2ed61c983d292fb 0x5ce06081730175) (w 0xe7a5dbc41d0a95 0x1afc2e5439f801a 0x17cc3a186530e6e 0x1cdc35f85c89773)) (q (w 0x2ee432984871777 0x2bc25dcc7430be6 0xcec5128bbd86c6 0x13dc1988718977f) (w 0x1454287879a9783 0x2c7623a8b1c9787 0x2cce47c80171665 0x1d025e2c53f116d)))))) (q (q (q (q (q (w 0x13c42a54bc7886e 0x2f2e229854e9793 0x23e25e6c4570a99 0x2f3e30886150e6e) (w 0x3fc5e8c3a30975 0x12ec36285ce97a7 0x2f5e30c899e97ab 0x77c0b24bd989e2)) (q (w 0x1bf438a41df858e 0x2f76197837497b7 0x7f24bec34d12f9 0x2f7e2e785c904e6) (w 0x199a2c0c6130b01 0x1bec48f4be184ea 0x2f9623f838497c7 0x2744117835b0e71))) (q (q (w 0x27225f3c293051a 0x2140b74be98cb2 0x2f9e5f3869a97d7 0x2fb636987430ded) (w 0x19a25f7c2ab058d 0x1e941d94bf18862 0xf34210854c97e7 0x216c174888897eb)) (q (w 0x110c2268b5897ef 0x8ba5acc54f0a96 0x1b2c15482c11472 0x194c3948a250b02) (w 0x70a2c0c6970cb6 0x163c1f083930ef6 0x1c6c34f86fd0476 0x2fd251cc715160e)))) (q (q (q (w 0x1940964b078886 0x214c2788b5897eb 0x2fe6174871d10be 0x2234440871d16b1) (w 0x15143a68bf909e2 0x1f43eb4b5997ee 0x2c5405f80c10122 0x1fc45a48af30346)) (q (w 0x152c2a7841d1146 0xf240964bf9968e 0x2d9e5b3837297f7 0x2ff61c686230b1d) (w 0x153c2a58b6316c1 0x1ddc0e14b618e3a 0x1d342ea8b6097ff 0x1f7c53b4b618a8a))) (q (q (w 0xa4414a828b0fea 0x2c541c247df8d2e 0x2bcc035806d0b02 0x18445fc883b0fe2) (w 0x142c3ef868b0ca6 0x1b742a784410a96 0x16cc1668bfa8b03 0x160456d857b0d56)) (q (w 0x132c5a487df0c72 0x28e429086170dfa 0x2d1c36e871d0566 0x10742858b630882) (w 0x16062a784570a96 0x18e432985b317f1 0xa5430b80630d2e 0xdfc3f3858f07a6))))) (q (q (q (q (w 0x11042c0837b06f2 0x16062a7845716c6 0x1d42345c53f0e81 0xbdc2a2874d0b02) (w 0x16065b08b590592 0xa5434b8617120d 0x110422b83cb0ff2 0x179c2ed88eb0ca6)) (q (w 0x160416482f70a9e 0x15143a6875116c2 0x25245bf458196b2 0x19c14c835b025e) (w 0x3fc58782d1162e 0xd2c1b98b5b04b2 0x1f2c0d1875d04ae 0xcc4314880d0f92))) (q (q (w 0x1c5438c82410636 0x14843f786fd052a 0x113422b84430a16 0x227c5a6854f0a96) (w 0x19b42c088db106a 0x15143a6871d0ea2 0x16065ac82c905ee 0x1f7e1bd83790799)) (q (w 0x28e61e680650765 0x153253bc4210799 0xe9c1e64b1796d6 0x28e651c83d69693) (w 0x241a2c0c4f10b01 0x153a5acc623072a 0x80410b4b61976e 0xd2c0f182d096ff)))) (q (q (q (w 0x2c3c0f282d4976f 0x2fe63c7878b0ebe 0x300620f841b0b65 0x67c2c04b17962e) (w 0x2fc01780bc8b03 0x17d43298696805f 0xa0614083749807 0x12c2602c6170e35)) (q (w 0x8f40e14c078a6a 0x2bfe2fa8afe9813 0x302e1cc80f10925 0x172a606c6390b69) (w 0x1b4c38e85c90686 0x303e21b83c08687 0x1412257c05d095d 0x1ffa282c50907ce))) (q (q (w 0x186433d450989f6 0x304e28584989823 0xf4a60ac6191705 0x18ac2d04c17871e) (w 0x306e00687ba9833 0x259a60ac32b1829 0x10d41e049678656 0x1b5c23f84b7096a)) (q (w 0x18f41d385b2983b 0x30862f0885c983f 0x218a611c0510f75 0x302612c85d0bba) (w 0x75c2cf4c278106 0x17a44314c298c5a 0x172424385ca9857 0x30b62bf859e890f))))))) (q (q (q (q (q (q (w 0x30be2f7857f13e5 0x30c608881170f75 0x1eea619c33112d1 0xe3c5854c3581f2) (w 0x17bc2bf84869617 0x10942154c378daa 0x1eaa212c641074a 0x30e60e1842b8eee)) (q (w 0x2b3a61dc38f0b25 0xe3c2474acf80d2 0x26764ce848e987b 0x152a61ac0fb1869) (w 0x26f261fc4eb0a1a 0x2d741ba4c4189ea 0xe5c2494c43865e 0x31163cc875709f2))) (q (q (w 0x132e26384cb0919 0x311e0d781b105a1 0x11a41e780690fcd 0xf3e1bc837b0882) (w 0x31261be837b149d 0x312e44f85e31681 0x313631c8345128d 0xdf4627c0f3091d)) (q (w 0x15fc3654c5186f2 0xd3445b4c538d9a 0x315e0ca812898ab 0x214a62cc57f1145) (w 0x31764358c5b85de 0x65c2a74c5f98a2 0x318609e8804832f 0x21aa631c4f116a9)))) (q (q (q (w 0x67c0944c6585de 0x31a6624889698cf 0x1aaa4efc9df0e45 0xdfc1be8c6b8536) (w 0x13ec6194c6d8df6 0x31be27d8b549867 0x63a638c65b0e79 0xb1a639c73d04ee)) (q (w 0x31541b84a919522 0xde42f1858e98ab 0x7441634c7586fe 0x31e60d3856e98ef) (w 0x31d263dc4690ae5 0x31bc6304c758c32 0xdd4052807698c3 0xcc42a7814f1886))) (q (q (w 0x229c41384f70336 0xb1a001c3db0006 0x194c39b407783b6 0x14bc39e40a58db6) (w 0x341bb414f8cb2 0x209e22e83db802e 0x2d52453c29b0971 0x1b8425b4c7d89ce)) (q (w 0x320612681dc98ff 0x1cf2413c463104d 0x2012641c6590a82 0x19d41ba4c8598de) (w 0x22bc45181270b66 0x17ec2f887df07a6 0x1aac2d187110baa 0xdf41bd82990d8e))))) (q (q (q (q (w 0x316233ac37f06f2 0x8541e985a30bc2 0xb1c0ac804100c6 0x76c1bc837b0cea) (w 0x1f9a0acc6d110a6 0xf4c22080690172 0x19d61bc837b0fbe 0x22bc0f783b515a9)) (q (w 0x19d42f085e91146 0x5bc0068a25013e 0x56401a80390736 0x139c454882910a6) (w 0x123c631889b034a 0xdf409c837716aa 0x3214624889706f2 0x34c07d837682b3))) (q (q (w 0x21aa0accc8502b2 0x31520acc15918a2 0x163c09387470e26 0x139c2f383d30ae6) (w 0x6941e78b55091e 0xde41be837b0a5a 0x22bc624889706fe 0xa54596467598ea)) (q (w 0xf4c3f389dd00c6 0x179c3ef844108ae 0x51c33a889b10a6 0x31d4457837906f6) (w 0x22046308159113e 0x1b743a38aa493bb 0xd3400188b71136 0xc5c18883710696)))) (q (q (q (w 0x5140ca833105f6 0x4c400489dd100a 0x31d44578c49112e 0x22046308159113e) (w 0xddc09c8c848007 0x317c45940038006 0x12f463440038006 0x516034812e8263)) (q (w 0x12da0acc45f0ae9 0x12d217dc4b5086a 0x4242504317964a 0x24fe25e893e8943) (w 0xdc24eec6d50ded 0xa445444b25869a 0x316631c85b298ab 0x2a52413c8a9104d))) (q (q (w 0x17cc37b4c618df6 0x17bc4ee4c698daa 0x1104273856e98eb 0xdf41bd84a0990f) (w 0x128429688968943 0x32260d385748943 0x322e258805d0969 0x323608c83b70965)) (q (w 0x2f12647c5df0b65 0x247a5e2c50b129a 0x10ec3344c91869a 0x324e2e785c903f2) (w 0x1b5c25e87490ded 0x12cc3598c93192b 0x16c25e8ad3096e 0x324e36b83bb0b9e)))))) (q (q (q (q (q (w 0x15c264bc39d0b45 0x283444f4c99834a 0x3242506c37906f6 0x22dc4578c918df6) (w 0x1cea64dc7450e92 0x1b4c5f0c73717c2 0x327e289894c993b 0x2fa650c2990d95)) (q (w 0x1b04645490b9216 0x6541b84ca38d6e 0x22ba653c331194b 0x11041e787df0bd2) (w 0xeec0fa8ad4879f 0x17a42f088af1146 0x20c144822e8fbf 0x1f9c04880b9017e))) (q (q (w 0x1f7c1e9806300d2 0x214c33a889f079e 0xde4454882906f6 0xf3e0d28c49112e) (w 0x22cc63788050276 0x226c440800318be 0x3fc0c5400398c6 0x1a41b8812d068a)) (q (w 0xddc03e87e7033a 0xce45e28b15079e 0x6940b481670636 0x22040018c49112e) (w 0xf3c06f848e879f 0x3144435837906fa 0x14cc2b943cf98fa 0xf3e1e78c848ceb)))) (q (q (q (w 0xf6a3efc013104d 0x22a43ef43db8026 0x22a41ed47df88ba 0x209e129863487b7) (w 0xdba56ac57f0b45 0x1c142724bc5869a 0x10c439e4c6f8a4a 0x149c1ed4c7d885e)) (q (w 0x2012654c531190b 0x32b62808cab8972 0x31b63a28c6d116d 0x15b428584a11101) (w 0x22cc14d8c6d195a 0x275a250c881079e 0x6942b749d7865e 0x128462e4cad8a02))) (q (q (w 0xb4a250c3cf1166 0x32c614d8caf869a 0x13fc6554cb38212 0x32262998c889957) (w 0x32d614284590cf9 0xde41be80f30921 0x15b462d886b09ce 0xf3c45984a11952)) (q (w 0x128612886348923 0x22042488c6d18b9 0x322a248c3cf1166 0xa6c6554c5b88fa) (w 0x1abc359886b09ca 0x1d242ff86f705de 0xf3c45980031102 0x1acc65584e498bb))))) (q (q (q (q (w 0x17f45a04ca98d5e 0xa6c65486f70baa 0x22bc00182ef10d6 0xf3c459852718ba) (w 0x319262ec8531102 0x220462e8c6598da 0x317642983cf1166 0xde41bd806907a1)) (q (w 0x1b3450643d18baa 0x31941e8c3d10dee 0x1f7c22f88af0fce 0x22cc4408c5d07b6) (w 0x214c2488441079e 0xdfc1bd8c8e87b7 0x228c36988b70c76 0x22cc1ed8a0d8daa))) (q (q (w 0x1bec5194c5d879e 0x13fc177880510d6 0x317445787df09ca 0x1adc42984910006) (w 0xf6c36988b70d76 0x3212001c3cf1166 0xe2488003085e 0x22cc4578a0d07a1)) (q (w 0x1f9c2318441079e 0xf46248800308ca 0x30bc44f85e51681 0x22bc1e88c9b1146) (w 0xc20284630812 0xf3c45988810922 0xc09888808007 0x302001c3cf1166)))) (q (q (q (w 0x226a098c467010a 0xdc2001c00318c6 0x196434d419b8336 0xf461e084b0879f) (w 0xb521edc4f10915 0x11f425a449181fe 0x1f9e1a2836e8fbf 0x193a440c6e505cd)) (q (w 0x1b7c5334a0d84c2 0x317614c82ba9683 0x1cda632c50b0add 0xdec5944c6d8a56) (w 0x92c0ee4b2986fe 0x32162f085b68497 0xb9a3d6c7ad0f05 0x2472647c6df06c2))) (q (q (w 0x11745f44c9b81e6 0xb525f4c74707c6 0xd6c5884ca99252 0x8bc4e88a251623) (w 0x2f92655c293051a 0x1b8425984b50776 0xeec048894e97cb 0xd1c0618984929f)) (q (w 0x26161688bb705aa 0x172265bc4730939 0x1b844d54cb98db6 0xf8265dc5cb0b9a) (w 0x268a65ec401098e 0x1b6c2e849a38dc6 0xfc0ee4cbf8ca6 0x16dc13081e69983))))))))) (q (q (q (q (q (q (q (q (w 0x15fc4414cc38b66 0x307e2ef8c1e998b 0x331e07380f70ec1 0x29ea664c4f11451) (w 0x17a44744a7b81a2 0x24a41694ccb8bc2 0x1d8465e4ccd8212 0x1c6415d8717004e)) (q (w 0x20ac15d4ccf8572 0x1b7423e8c069057 0x33461998718980f 0x1b40e5828f042d) (w 0x334e31885a48397 0x1c6a662c5f11989 0x10f43334cd5847a 0x335415c4cd784ee))) (q (q (w 0x8a419e4cd58666 0x13c24e4cd9843e 0x206a66dc10d05aa 0x100c03d4cdd85de) (w 0x337e2398ac88807 0x6b60d981ad1875 0x2ac2670c33106e1 0xba440d4ab183ee)) (q (w 0x25064a0849a99c7 0xe72672c1db0739 0x6bc4b64ce7801a 0x1ac4a74ce98362) (w 0x33ae1ff83cc929f 0x12ea676c40f0739 0x33be1d187410d82 0x33c60d881af14bd)))) (q (q (q (w 0x33ce37d85130e41 0x208a67ac4f11259 0x16ea678cce319e2 0x2f4631c86c117a2) (w 0x6cc0d7873d154a 0x33ba67bc53f0dba 0x17742da85b70c72 0x6bc67b87471086)) (q (w 0x1b7466e88470366 0x103c6734cef8a7e 0x17c40e885a30b3e 0x339e2f481ad106a) (w 0x1b0438284bb076a 0x211c41e86af0d7e 0xe7267bc6dd19ba 0x167c207822f0396))) (q (q (w 0x1b440e885a3062a 0x1cfc2f481ad106a 0x16f42e3818f0316 0x12ec2b485c30776) (w 0x211c41e81ab096a 0x11f467341ad99ba 0x211c41e86b30d8a 0x1cea39fc65d19ba)) (q (w 0x1d0432f873f035a 0x6b629f86dd19ee 0x6b4421874716f1 0x14fc40d8cef1072) (w 0x27420d6ccf1105a 0x7440f7859f0c5a 0x206c2f686bf0d5e 0x1afc2c085ed0b96))))) (q (q (q (q (w 0x194c3a0873d0d5e 0x20b429f86dd0356 0xd140d6883119e2 0x6bc16a80ff188e) (w 0x3374674884b0362 0x12d20d5cce31046 0x1d4439d86c10986 0x20b429f86dd0356)) (q (w 0x311c1a281ad19e2 0x6c40d782d501fe 0x208c66e8ce91096 0x303439e41ab99c6) (w 0x6bc42187510bba 0x160666e88470366 0x6bc39e8bd10e75 0x266239fc6dd0366))) (q (q (w 0x206c41a86b30d8a 0x16d41d185d90976 0x18e434086870b76 0x337442381b3035e) (w 0x12ec1d18c848b77 0x1cfc2dd87410d82 0x14fc36e81b30b02 0xd140d68cf1105a)) (q (w 0x6bc16a80ff188e 0x211c674884b0362 0x6b6671882319ba 0x6ae0d681ab1071) (w 0x193a0d6c0ff0975 0x10dc4d541af92f2 0x220c0d9c5cb0363 0x16ee32983428b03)))) (q (q (q (w 0x6ae0d589e7103d 0x1aaa327c42f0aed 0x1b8c55846878e02 0x206e0cf83748e7f) (w 0x25d22ddc5f30b75 0xdfc2be481f8a16 0x1e9e1bf87a68afb 0x209a3d4c37f0f51)) (q (w 0x17645734823882a 0x20b62ec8ada904f 0x2ee2418c5d916f5 0x1b5424348358db6) (w 0x20e636d8afe890f 0x314a41ec6d7127d 0x4644a748438daa 0x212e3038cbc908f))) (q (q (w 0x227249fc5d71655 0x13e45ac489d8bca 0x26660078c1c929f 0x2cfa4f3c3ef17d1) (w 0x8cc4c54ab18bc6 0x2b9e36e8ba69317 0x109257fc28317b9 0x1b6c5c744258a32)) (q (w 0x1c400380729657 0x173435c85d080e3 0x173627c8b5e80e7 0x2e7a2e8c3f916c5) (w 0x11142124b3f89f2 0x1034208816a884b 0x13a427783e096b3 0x6ac0748b2696bf)))))) (q (q (q (q (q (w 0x1d843d486aa81d3 0xeac1d4810b0596 0xc24c849b1206 0xe3c1c881ab0592) (w 0x2c9e239848b08e6 0x31ea5b1c1c10579 0x40c24e4b798e8e 0x15c25bdc3a908f6)) (q (w 0x265c2da4b8f8982 0x16ca4cbc25d04b6 0x2e9e2bd8b9f8752 0x2e2a5dcc1090255) (w 0x1a942464b8b91ba 0x2f7602381e697a3 0x126408183af1305 0x147a4c1c1ab120a))) (q (q (w 0x163a5f4c7990f6e 0xe36352838d0c36 0x186e36e847d0975 0x307608582a305a9) (w 0x1a3e27c868f0915 0x122c38c80291751 0xf525d4c1ab091a 0x6642a74c47883a)) (q (w 0x237a0ccc4f708ae 0x182629c5e90bce 0x1ca436543bd877a 0x115c3fb472d8e5a) (w 0x321632f874098f7 0x1b6c2e986111539 0x193e3278570953b 0x123424983911611)))) (q (q (q (w 0x32f60d587130c3e 0x337636e852b0975 0x338e23185010ae5 0x339e12c82610cf9) (w 0xa02674c32f0e31 0x44c5f24281833a 0x33be00a80090a5a 0x16441ff861d12a9)) (q (w 0x1c82678c1ab0b26 0x62267bc7010a2e 0x24943914cf9834e 0x2cd659a856e99f7) (w 0x6ac28b851912a9 0x33fe2f383cc99fb 0x32680c29d1219 0x152a681c46508be))) (q (q (w 0x267a682c54d07f2 0x6ac4fa4d078bb2 0x2aae0d58aaa93eb 0x123a9c1ab0ea5) (w 0x6ac3ab40058356 0x2c260d58b088eaf 0x1d623b0c1ab0ec1 0x6ac3af47598356)) (q (w 0x1e3e0d5878e8ebf 0x1e2a214c1ab0851 0x6ac3ae478b8356 0x1e1e0d587868ebb) (w 0x2da210ec1ab0439 0x6ac0874b698356 0x25560d58954821f 0x2c3a5b9c1ab16e5))))) (q (q (q (q (w 0x6ac5fc4b0f8356 0x31160d58c4497f3 0x20aa4c2c1ab1309 0x6ac667482b8356) (w 0x6ae0d58cc6999f 0x23a2663c44312a9 0x7a2684c6410c8e 0x1e3a3c1c75f0f06)) (q (w 0x1dd40e34d0b8ebe 0x7cc2f885ca9a1b 0x1e040f34d0f8afe 0x115433e41e78f16) (w 0x3400987d89a23 0xf82689c8d1002e 0x45425a4d158ec2 0x255268bc47f0dca))) (q (q (w 0x1c6c37f86fd0c46 0x9440b74d198e32 0x6dc4fd4d1b84a6 0x2f941e084b293f7) (w 0xaec01385a69a3b 0x7642d045a78572 0x1c8420e867883b3 0xe9424c4d1f8c82)) (q (w 0x8cc4154d218a32 0x4bc15f81070042 0x6fc15c4d238252 0x7d41dd85ce9a4b) (w 0x14343d54d278dc2 0x9743264d298a22 0x13ec07a8a6e9a57 0x34be1af87409a5b)))) (q (q (q (w 0x123a698c38b1a29 0x22a430285cd1612 0xa6c08482d29a67 0x34de0f985d29a6b) (w 0x343a69cc1e10b95 0x14c4d54d3b8dc6 0x2bf63718afc9a7b 0x167a69fc5ed0b95)) (q (w 0x17c2e44d418be2 0x26ac2e94d438b96 0x351e23989909a8b 0x30426a4caab0e45) (w 0x3cc0954d4b8c76 0x28f651e85a09a9b 0x2e7a6a7c62112a9 0x13c3ac4d518d4e))) (q (q (w 0xea41e64d538f56 0x355e36d87389aab 0x32a26acc3a300e5 0xe8c5294d5b8212) (w 0xf41ce4a5385ce 0x357e60888f09abb 0x33062cf8cc10b39 0xb1a6b0c21310c1)) (q (w 0x1644cd4d638636 0x142c5334d6580ba 0x286a533c6110c2a 0x25242cf4a1b8746) (w 0x183c116822b11ba 0x184457e4d678c26 0x292c1684afd8c26 0x35ae10285ca9ad3))))))) (q (q (q (q (q (q (w 0x293a6b6c20510c1 0x35be0848b219642 0xdcc0c98d651975 0x1cc36d88f9069a) (w 0x8ac3088d6d0b96 0xb2413d861307de 0x23e436d87409977 0x184430a8345069a)) (q (w 0x21841098cba9adb 0x35c625e89aa9977 0x35ce447821315f9 0x1e4265dc8611976) (w 0x223c36d88f9069a 0x230c6b08afd0b96 0x184c308805f0776 0xe8c65d850b10c2))) (q (q (w 0x1dfc11d87868f23 0x1a7c38081e919e2 0x252c02586410c86 0x25f45e28b770e4e) (w 0x22a4302834d1ad2 0x32ec28585a904f6 0x23c42f888dd0baa 0x23e2025c8610bea)) (q (w 0x35ac65d804b0a7e 0x1b8443086130c22 0xfbc3c889ab1ae6 0x1b8c69b479190c2) (w 0x23e24bec6130c22 0x8940398a9d0096 0x184c11688410c22 0x12e430897d111e)))) (q (q (q (w 0x81c65c897f11f1 0x25f4447804b03c2 0x142c43086130c22 0x240a025c7911976) (w 0xc9c69242078a16 0x81c46e825f03ce 0x167c2db8b6516ee 0x1a94174820d10f2)) (q (w 0x181424c849f0d52 0xb2428586130c1e 0x12c47383a90bc2 0x12c37488c30dce) (w 0x81a373c71d0d5a 0x1b9c372888f069a 0x30045db8954840f 0x1a7c38083fb0482))) (q (q (w 0x2b7433e8b990d46 0x18142ee863b123e 0x12c473827b1152 0x6743fa46e7869a) (w 0x1b9e37388f1052a 0x9ec1a68bc506e6 0x247c34f8b9e8f23 0xa5447885dd0c76)) (q (w 0x32ee02588e70fea 0x32ec13d819d06e5 0x1e4444786e51186 0x33c61d48a8c9977) (w 0x12c473863b0bba 0x6c11e882a9a4b 0x4e443c879f057e 0x63c0c582e90122))))) (q (q (q (q (w 0x349407f81070242 0xa5447885dd15ba 0x6740ca87f51026 0x9ec45486050326) (w 0xd141a7804b11ce 0x21e269bc27b06ea 0x34dc6b5c32b05d2 0x223c37288c31976)) (q (w 0xb1a103c2070f22 0x42409480df041a 0x293a3c8c31b06d2 0x1a8c35082d50b62) (w 0x23c430c8abf0cf6 0x4240ce87f5052a 0x176402588e704f6 0x1e441ba804b11ce))) (q (q (w 0x1b7c447827b1ace 0x23e436e88c30d7a 0x357a3c8c6ad040e 0xb5c3fa85b1052a) (w 0xdcc6b78109033a 0x9ec6b385d90f22 0x1b74461804b11ce 0x81c47c86df111e)) (q (w 0x151c68c47918d5a 0x1aac1d784cd0a3e 0x1d6423d849d0936 0x15ec45482d503ca) (w 0x18143c387b70f16 0x43416789849977 0xd1c0df81c11976 0xdbc1ba82b90576)))) (q (q (q (w 0x2edc13d88a90c0a 0xcac02588e70536 0x167c0de8a34837f 0x21e414d81bf11ba) (w 0x1b7c461888f0f22 0x1ab410388f90dba 0x2c320dfc6130c1e 0x81e1c481c181e6)) (q (w 0xcac307820d0b42 0xd3434588f88f23 0x185429587408d17 0x2441e04cbb8c22) (w 0x1b243fa84bb1a33 0x14b4173818f033a 0x23e45e2888f0236 0x64c0cf88d11976))) (q (q (w 0xcac1b78375068a 0x12c0df827b07de 0x2b6c30e81e69a6f 0x349431d8add020e) (w 0x6743fa829511e2 0xd341a7832b06ea 0x176413d86050692 0x1d0230ec04b11ce)) (q (w 0x187447c8add8a66 0x18763088615068a 0x9ec30e832b06dd 0x34960cf83728c3b) (w 0xcac40d4d5f84f6 0x34dc461861d11a2 0x6fc13d879111ba 0x14cc40d88d08c3b)))))) (q (q (q (q (q (w 0x184430a874104f6 0x1e4613d87e7037e 0x2f143f3c2e9111d 0x21e413d879111f2) (w 0x1b446b347918c3a 0x192467e4d3791ba 0x223c1a6894b128e 0x22a430286fb05d2)) (q (w 0xb5a6b3c04b11ce 0x147a6b9c827092e 0x2ea41d784f109da 0x1aac15182cd093a) (w 0x7940f188a90c0a 0x70a166c04b11ce 0x341c6bac5910732 0x1edc166870f0e22))) (q (q (w 0x78c3c587870eee 0x17642bd86051ae6 0xc84197804b11ce 0xb3602588e71202) (w 0x142c2998bc911a1 0xb341a283690e82 0x223c47c86110c2a 0xc842e68d6705d2)) (q (w 0x176443c8473065e 0x35ba166c04b11ce 0x9c0e1470f8752 0x34dc16687909a0f) (w 0x6fc30e88791186 0x18541a2868a859b 0x9042c8468b8c22 0x18646ba47918476)))) (q (q (q (w 0x67c0ce845b1562 0x1ecc3c587770ba2 0x18f43c886050f0e 0x186433d867f0c7e) (w 0x23443a388f10642 0x9ec29f8bcf033e 0x12c47385d90af6 0x9ec345837311f2)) (q (w 0x9ec34583730dce 0x1f9c13d868b06de 0x187443c8d37037e 0x1b7447c41bf859a) (w 0x31b2166c68b069a 0x187630886150dba 0x424345c19f1229 0xcac17788788dcf))) (q (q (w 0x23d413d819f06ea 0x1d144bb4bcf837e 0x184430a8bcf11a2 0x25de0df88f50da6) (w 0x2f3e36789b910f1 0x352a636c27b06e5 0xa544788d4b8bae 0x2374636819d0fea)) (q (w 0x183c5e7820d0b3e 0x12c473827b0c26 0x23e4176888f069a 0x12e0df88f512ee) (w 0xb9a0dfc32f12a9 0x21824bbc34501fe 0x13b438a404b8096 0xd845524bcf8dfa))))) (q (q (q (q (w 0x359e18d8bc498db 0x1f52025cd610095 0x17c1e04d618852 0x2184102804a9ae7) (w 0x35d61d488c28097 0x21826bbc1bd0571 0x18fc4aa4d799a6e 0x35f617688609af7)) (q (w 0x21e4195890f111d 0x35f64308d7d05de 0x25126bfc6fb0e2d 0x2afc6bc4d81871e) (w 0x360e5db8bf89af3 0x63c6c2c0590781 0x36260798c3c9b0f 0x1a430e8d7507a9))) (q (q (w 0xfbc1f487f508da 0x19c587446d8882 0x362e0718bf89aeb 0x1e2a6c6c4b31185) (w 0x4040944d8f961e 0x4ac06686aa9b23 0xe4c3ac80e3053e 0x30242c740cd87ae)) (q (w 0x191c39043938b26 0x67c5414c098a2a 0x184434b84411b27 0x3656478804b0c1e) (w 0x302c6218c390b25 0x1814278838f163a 0x2c5c5fe819f1152 0x23c42fd88dd0af6)))) (q (q (q (w 0x35f447a85e1033e 0x2c5e6ca8a1710c2 0x183c60184411505 0x239c430819f0096) (w 0x23c42a2874d162e 0xea46c6474d9afa 0x23d42f083d50746 0x2844cd4b179afa)) (q (w 0x223c08488c31a4e 0x3fc58b88e715fa 0x1fd4034819d025a 0x15642b5856508d2) (w 0x8ac30886970882 0x12c309860f07de 0x20c406640a18e8e 0x1e541438069025a))) (q (q (w 0xdd45a9878b0f0e 0x15ec45486051702 0x23d419587170c4a 0x2c32066c6fb1afa) (w 0xcac2acc0f3071e 0x2c5e1c783d68ad7 0x2c6c324898b1a15 0x18141a6894706e6)) (q (w 0x1f9c61ccb811152 0x21e458b806700ca 0x49c1d38d328fcf 0xf5c1e6806700ca) (w 0x70a58bc7e7071e 0x1d7c3128d338ef2 0xe3c078858f0b26 0x4b409780c31062)))))))) (q (q (q (q (q (q (q (w 0x15ec6be88f51152 0x1eb46614d8d91ba 0x1941e48c3908b6 0x30045fe806700d2) (w 0xf2646e8d8d0af6 0xe3c3d6c4ed1765 0x11e428b84989873 0x30e43cc4d8d8752)) (q (w 0xf240ce845b0f66 0x2ff42b58b171802 0x17ec47388dd0af6 0x181405085d50bea) (w 0x23443a388f91152 0x1d743e440a191e2 0x2c5e14f810e8793 0x21823d8c7b108b5))) (q (q (w 0x1fd2050c74d0142 0x67c0ce88d108d2 0x23e406687e68e9b 0x1d34220846908da) (w 0x23742fa88e70baa 0x1a5434c88610bf6 0x23c430786110096 0x33454188d0819b)) (q (w 0x28434c84410e9a 0x23c4025860f0c22 0x3361a48b988143 0x1c52236c2610851) (w 0x424482474d89f2 0x23c61b08adc8fcf 0x1c52541c6dd1975 0x24b25ccc6fd098e)))) (q (q (q (w 0x11226cac9050242 0x365e2a5854d09d6 0x366608181070ec1 0x25f26cdc4f512a9) (w 0x2a5424c88e70746 0x2184050870108f2 0x177457e88e69b3b 0x2846be88f50baa)) (q (w 0x79c2da4afd90c2 0x2a544a0869f020e 0xe344aa49418c76 0xe8c46e8499084a) (w 0x239c371897d1a1e 0x18441a48d9d1282 0x218405088a90c0a 0x25521c6cafd0592))) (q (q (w 0x275c1c64425846a 0x253437d834f111e 0x1b7c56e438d8142 0x23e41a286110c2a) (w 0x25524a0c8d1071a 0x16c41d7867b0c3e 0x35b44eb88e70bba 0x126c29986a108f2)) (q (w 0xd1c654834b093e 0x18144a0888f0212 0x23d405088d11152 0xe361c688f91afa) (w 0x11ec56ec01f0eb1 0x4b4094878b009e 0xd1c654849f0936 0xdac4a0888f0212))))) (q (q (q (q (w 0x18141c6828304fe 0x23c21c6c0a11152 0x23c636f86110c2a 0x240c66688f9111e) (w 0x26aa1c6c8d1071a 0x35ac55f494180ba 0x2a544738d0f11ba 0x1bec05088610c22)) (q (w 0x1b941a28cbb11f2 0x2bf61c688c311a2 0x234448188f111f1 0xb344614afd95fa) (w 0x2bf4447838d1953 0x23742f88d789977 0x21844878abf10f2 0x37c5204d6b8142))) (q (q (w 0x1a94423848f0f3e 0x1c5455887f509ce 0x218430c838f113a 0x1e7e6be88f50142) (w 0x1e7c46e85f11a6d 0x21e440981a5162a 0x35ac18d832b0662 0xe3c558479f90c2)) (q (w 0x172c2f888dd1483 0x1a8c34f82d103c2 0x28430986110f3e 0x1e7e4308d7d11ea) (w 0xd40b3817b016d 0x16941ce8039007a 0x252440987f50da2 0x6540ce84e711ba)))) (q (q (q (w 0x1c6455f88790326 0x8b4115890f06e2 0x12c309860f07d2 0x2b4a025c0a110c2) (w 0x5941e0855d02f2 0xe401e800702de 0x18741f783e9073a 0x29021f4c1a51506)) (q (w 0x1b442d243ef8af6 0x1fd646e89490c3b 0x21e440983e907de 0x12c18d832b0662) (w 0x239c43086130c1e 0x35f447a80a10f3e 0x1b74115822d1506 0xa0c1b7404b911e))) (q (q (w 0x1872409c32f07d3 0x282446e887903a2 0x123c1c4802b0732 0x1bfc5db8bf901e2) (w 0x183c30286a30d42 0x12c43088a90c26 0x1e7c47388131293 0x2c6c48188f90dba)) (q (w 0xe3446180a111a2 0x276465d8afd111e 0xe244a2438d8142 0x29060cf8bc893b3) (w 0x299a57ec10717e9 0x299e28988f90dbe 0x153a5fac2e910c1 0x11c5314bf989de)))))) (q (q (q (q (q (w 0x239a65dc1090092 0x1d841d183b112fa 0x48407280f1196e 0x2e3a4bec8611152) (w 0xf844be892d09ce 0x1bec28c85170d1e 0x181447888f90e96 0xe34285866d1152)) (q (w 0x230c2398d7d0142 0x354c16b497d8326 0x1bec1a685170d1e 0x42423988a90c0a) (w 0x3c4072838d0842 0x22a43028be89a6f 0x18641c487f49aa7 0x8ac2638b991766))) (q (q (w 0x2184309860f045a 0x336a115c0a1071a 0x1edc34787570d46 0x22a469b851f1aa6) (w 0xe342398a4f0842 0x183e11580f101ca 0xa8c0678301026d 0xf843b987611636)) (q (w 0x2ee427c8cbb0046 0x183c54b8945125a 0x223c0848a4f0842 0xe34454860512fa) (w 0x230c115847311a2 0x1fd65fa88788c1f 0x24941328b5d0f1d 0x13e433c867f0dfe)))) (q (q (q (w 0x1eac59f861f0d1e 0x108465d875f0eb2 0x223c0848a4f025a 0x181407280f10fea) (w 0x8ac239838d1152 0x23e23fac0a110f2 0x1d643d588f10a32 0x223c08181070046)) (q (w 0x2474094812f09f2 0x183c3fa8945125a 0xe3445486050456 0x8ae43c88c311a2) (w 0xa84307c7870efd 0xb4c321804f03d2 0x35bc5f1894705ae 0x181437d834d13ae))) (q (q (w 0xdac33e47f58142 0x107421084271ade 0x1c6c1fc867e96bb 0x32ee30f836906d6) (w 0x239c21084271519 0x34de2858d6d1aa6 0x333a4bec97d11a1 0x239c69b81e50dfa)) (q (w 0xb546b68cbb01c6 0x34d43fa8b5d1132 0x25f4447829b0212 0x142c45486050656) (w 0x8ac05088c3071a 0x1c541fc86788feb 0x3cc691497d8c3e 0x1814195837504fe))))) (q (q (q (q (w 0x8ac05088c31152 0x1b843cf422b8fea 0x252447c479f859a 0x2c6c3cf88e717c6) (w 0x2fd444782cd1026 0xb3611588d10142 0xe243cfc41d14ed 0x252630c86788feb)) (q (w 0x71c4738b6b0855 0xafc3728d0f0d4e 0x7041c8888f0576 0x237430f890f01e6) (w 0x25a455f8717098e 0x1814308832b13ae 0x8ac1c688611152 0x28437d82cd10f2))) (q (q (w 0x183e30781e890c3 0x12a46ec97d12a9 0x223c44c8121124a 0xd14195837111e2) (w 0x21e443088f91506 0x12e468822b059a 0x8ae1c685131951 0x275c4df8b811b35)) (q (w 0x2844548605033e 0xe3428a850f0df6 0x8ac39186430096 0x12c37d8bf5111e) (w 0x1d4439e422b8142 0x142c11582cd91f2 0x19b46be8611071a 0xd1402585450142)))) (q (q (q (w 0x78c4eb88dc90c3 0x78454e88e70b62 0xb4c16b83a30542 0x4244308d6f124a) (w 0x14442868a67111e 0x18141168841044a 0x12c1c688a90c26 0x89611588f90142)) (q (w 0x230c36e87510e6d 0x185411588f9044a 0xe34285866d0c22 0x35f4050804b0a8a) (w 0xd3c1a4878e844b 0x25f4116cbc30457 0x181437d871f1396 0xb34050838d1152))) (q (q (w 0x142c3368611068a 0x2840258545071a 0x271411288791afa 0x17a4025822510f2) (w 0x12e6be88f50142 0x1a3a050cab3123d 0x1c0c48f422588e6 0xe360f085b8859b)) (q (w 0x16d2302c1e105ad 0x13d45e546118d3e 0x97c13285b48c27 0x210601a839c8c2b) (w 0x622430c38f1275 0x3dc3ac487980b2 0x109c20e867c911f 0x3ec07c87bc9153))))))) (q (q (q (q (q (q (w 0x22b60ce88ac9187 0x1272468c3311459 0x239e48288dd8842 0x1d84478c3b10939) (w 0x187c33f48f59b32 0x9c40ff48f9967e 0x323c1b0818f00ae 0xc142684057834a)) (q (w 0xdc409088e683ff 0x1aac27682ff0f56 0x1e3c37f8b4d0642 0x3c4239875f0eb2) (w 0x14cc02b430581ca 0x239e211893c80af 0x2de249dc0f901b9 0x13b45a64a678a66))) (q (q (w 0x1c6253bc7ab0f16 0x2ace2768a838dfa 0x152c20d84e90f55 0x11cc2a684991a0a) (w 0x2f2e2e8854e96bb 0x86610c821b14ed 0x1f4006850102dd 0x26409c813d0f76)) (q (w 0x14cc3f0818f0316 0x7ec13188670156 0xb9c3c7807b0456 0xd1418d82fd065e) (w 0x1b8c42f837306ea 0x1ee02587ff034a 0xe94055cc3907c1 0x217c42984730932)))) (q (q (q (w 0x217c42980aa8437 0x173410d8497188e 0x3c442981231b32 0x1d84055421b9b02) (w 0x98e31287168157 0x10842e683ab0155 0x11cc10d8905093a 0x217c42980e501e2)) (q (w 0x7fc3c4421b9b02 0xbfc3c441ff8d46 0x4a46cc8b5e85ff 0x11cc24685470a22) (w 0x2fd637f871694ef 0x1c8a623c67911dd 0x16b43264ca9869a 0x1f4415289d70d56))) (q (q (w 0x99462283e112aa 0x13b449e89030846 0x214c1598b770df6 0x123424783fd10be) (w 0x40c08484730932 0x1eea152c905020e 0x4e461a8a2500ee 0x15c0c581fb03ee)) (q (w 0x219c1b08c8f0a66 0x20743ff81a5054a 0x3fc10d885b0da2 0x24140848851054e) (w 0x67c0ca804b10b2 0x123c24c83c7025e 0x4e460d407788e6 0x62c0fd8465027a))))) (q (q (q (q (w 0xd8464780570fc2 0xf544338b3500d2 0x106420e85190982 0x12543748d9907c2) (w 0x123c1fe885f10a6 0x132c2858473091a 0x1dc24b80ff034a 0x12c0848851054e)) (q (w 0xa96239848f0722 0x16b624e83c70255 0x151c59ac023025d 0x11cc247848d14ee) (w 0xa9454b87fe8a8f 0x1dc2d6854710b2 0x11cc247885f10a6 0xa962d6848e80ef))) (q (q (w 0x1bf435545ad88e6 0xe943d483e103fe 0xacc24483a90716 0x1264429875f10be) (w 0xbfc35541ff88e6 0x14cc26488670e4a 0x11041fc856f07c2 0xe941eb84c10f52)) (q (w 0x7fc24584e70752 0x11cc24a86e90932 0x214c3af885f0566 0x7fe3ff8859034a) (w 0xf741ff89a50a3d 0x9fc03d42ff87b2 0x33a45cc80570c52 0x145c4338b4d1752)))) (q (q (q (w 0xf5420e83e1099a 0x217c239848905fe 0x1f3c3df875f01be 0x214c3a98765054e) (w 0x125c1e987ff10b2 0x1ee42880ff03fe 0x34a45af8b8d0a9d 0x1d6403d8b5d0a22)) (q (w 0x41c09081231b32 0x217c42984730212 0x3b407280f10436 0x8643c4407b80ee) (w 0x15f41f084cd0d56 0xeac3af87610eb2 0x217c42984730752 0xb2417b41ff8842))) (q (q (w 0x7fe15986e903fe 0x7fa10cc5b105ad 0x11cc24e89050716 0xbfe142867e83ff) (w 0x394078821b03fd 0x1d820ffc07b00ee 0x217c42983e10756 0x13e4263849d0842)) (q (w 0x39407881ff0916 0x11cc03d890500ee 0x1ee0ed87ba80ef 0xf820ffc75f0f11) (w 0x145c28c86fb044a 0x1ba403b82f88437 0x13260cf812e80ef 0x2e3a131c32f04c5)))))) (q (q (q (q (q (w 0x1dec3d447898e8e 0x2d761908bf494ef 0x2e361c883a51a29 0xf5a60dc1fb0b9d) (w 0x182c3554c458f62 0x108c33c4cbb8c1a 0x1c041f04ccf8836 0x34de04880609a47)) (q (w 0x354e38182fd0e49 0x35ae329857f1971 0x1e6c2be4d6d8bda 0x35f636f82e69af3) (w 0x366e27c84ed0f55 0x1c52181c3030d55 0xeac5c64d9d8d46 0x6945c74d9f8716))) (q (q (w 0xde01b824a9b43 0x355a125c10b019d 0x194c69f4d578ca6 0x2c6269fc6db0afe) (w 0x34fc43d4b198216 0x368e439887f10ea 0x8ba6d2c01f07ad 0x12c512422f8096)) (q (w 0x261e0258986944b 0x27222e2c04b0b89 0x12c49c49c98096 0x256e025895a9273) (w 0x2bda1afc04b06bd 0x12c0064af78096 0x4e0258012801b 0x2efa00bc04b002d)))) (q (q (q (w 0x12c1cf4bbf8096 0x2f9e0258be6873f 0x340a655c04b1955 0x12c6974d038096) (w 0x12e02589fa9a5f 0x21344228d3f1075 0x2d2a4fdc1b7106e 0x343ed4b4b8dfe)) (q (w 0x36a62108be89b4f 0x1f4a6d5c34b0f1d 0x1f5a6d6c00d002e 0x36be00680170026) (w 0x12326d8c5f5197d 0x336a6d9c87f01e6 0x107459e4cdb8536 0x2cf630c8b9917d2))) (q (q (w 0x5c6d3c0131b4d 0x734316859e9b6b 0x18b42d04db78bf6 0x1ff26dcc5fb039a) (w 0xf7428f47fd8636 0x5c3dd4dbb87b2 0x367c5274dbd801a 0x31c61b18c709b7f)) (q (w 0x21a26e0c363045d 0x39447a4dc381e6 0x2d6a47ac47310ea 0x2c641b98759021a) (w 0x310c3c74dc58696 0x35dc2d04dc7969a 0x35de38c86170d46 0x330a6e2cdc51b8d))))) (q (q (q (q (w 0x1f40204b6596ca 0x371e2c681c69987 0x21a46e4c32b0e35 0x1c6c1b489249b97) (w 0x12424e4dcd844a 0x3946cc812d0ec2 0xf846e7c473033e 0xa45aa850d0a22)) (q (w 0x37326e8c4730916 0x3736239848b07fe 0x28da6e9c6a30571 0x11cc2458dd107ee) (w 0xba403b4dd1925a 0x375e0018be89bab 0x11cc24e83c70915 0x16bc21487a8878f))) (q (q (w 0x3074355834b0b0a 0x3712062c0c51632 0x147c6e687b90f5e 0xf741ec80290212) (w 0xf521ecc4730916 0x108420e849d0246 0x37442398dd70b0b 0x1b4454845af925a)) (q (w 0xc6c6a3888903a2 0x16bc5cc8ab30c2e 0x122c1c4892d01be 0x293a2d7c07708e6) (w 0x2c662398a918842 0x2ac31483c30cf9 0x1d645d487cb04c2 0xda41b682d7009e)))) (q (q (q (w 0x127406283c7025a 0x2e645598ce90212 0x2ae58c8be9099a 0xa40018dd10b5e) (w 0x2d3449684730916 0x316239848b0716 0x222a1e3c5f115a9 0x109c2d085b30be2)) (q (w 0x16345f488890842 0x1a8c34f82b9037a 0xcac30b87191566 0x374442888691b96) (w 0x31424583890006 0xa405545af88e6 0x2d34239848d0916 0x2ae0018dd10b5e))) (q (q (w 0x2ac1ff83d91b95 0x122c24680031ba2 0xdba055c473018a 0x31615c85a70466) (w 0xae618e83270f1d 0x1ffa1ecc58517d1 0x375405545858662 0x2b5607988708b5f)) (q (w 0xd840f98afb05cd 0x24d407f887b10ea 0x1074213849d1292 0xe540798be90842) (w 0x24b42458b551ba2 0x16bc6d986df00ee 0x57dc0ab08e6 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(23,7674638256168252850309),(25,92370050818182),(27,98967322140813),(37,1040433780048076967),(43,631418941572030871145016434838),(56,11275468937),(57,1071984270166769830),(59,92367097757783),(61,8449424029661579591814),(64,62871706577752443080212613),(80,38387564232378275183771710),(82,9445881521099398504670),(85,450648259927785785461477965911),(98,247607957420766206619247853574),(100,1270064574820999191),(102,8523726907),(116,1823994134915096582),(135,25994340335139282386731012),(152,72845344589573134576918664),(160,9224371956933029240979),(162,2147647505),(167,9445881516150522241214),(172,77379554490087314904318097),(185,7674638251220450508936),(203,53332488618013),(204,6509797393),(205,53330475188253),(213,1842008535035191302),(214,9076798001593970114583),(215,2555860942180513008015369606545454),(216,131406002446470),(217,609136625549358436973200851078),(223,262470492037476332793393266734),(224,4563894325),(225,1315079681447600132),(226,1315106070263595045),(227,1315106069726666756),(229,8560068465856640852101),(236,8707908163811694452869),(238,810742502202318980),(239,40546078726349731936860903593536077972),(243,32038674285319895036256262),(244,1324114368627269638),(254,819750800968704134),(255,163425616602537183589726994436),(256,1035927981531652230),(259,13220937781),(268,4095641094161963606038),(269,15053115179580162498626),(270,1806001728584532012),(274,8187994189),(277,1819524075560099884),(278,314468810091802611547632033836),(279,102266259734690),(293,26297162090371741957390355),(305,8188108845),(320,4026900497),(338,47834258915348),(348,1819512527668027438),(358,572019281995743291),(370,105014636109975),(381,9076770979996205965462),(383,508966138500743185),(385,441397847687389234),(386,2150178080531717778452544393224198),(394,9076897086833086128283),(395,609131789255712075314554159166),(402,6174498845),(415,12685050012),(416,138004615635100),(417,9408961004756541432034),(426,14757962747159199006766),(428,631423777755100320911433457798),(431,1148522920622260386),(443,80273342496835),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(454,752161617890566214),(457,88255422209552704338296836),(462,13691822212),(463,1026940575633998021),(464,15302434948),(473,12027736550504854511622),(478,569517103203430547493825347719),(479,1144031961552568375),(480,126457663250566),(483,9003051565391419875492),(484,1643872141999194156),(487,77380661380308926557970608),(488,609136020754362200886062203014),(492,171519927308705447703482316331417936085013),(493,6510231620),(496,15053020595190753755202),(498,923326993851793540),(500,62126568210477),(501,932334193106534532),(503,66528037625957),(504,986377388634980484),(505,119860593524899),(513,9887945740058838016004),(530,2150158270771006118243477641109550),(532,1842030525603495980),(533,10810269458237556883522),(548,123314603042287727034376258),(552,9261373529272213880982),(566,15089936610131060293671),(577,119861130453138),(579,9187550532977523703905),(584,83016819294246),(592,131957301805245),(599,14966907031),(601,999917878962077846),(604,3557179421),(612,6509723656),(613,6376087572),(623,628941247698974383220416757902),(642,15034196124),(644,11275567197),(656,311992929939422362203222278210),(673,74357940935341591244529842),(675,3911146645022921211924),(684,6778486837),(693,827445),(702,222108194734179),(704,4990047236500344315675665480597638),(706,11275567165),(720,1062977070777794724),(723,247607957346947703477347958790),(726,5838651412),(727,448172379849215024911679717463),(733,1148554810352263394),(738,8301953676907440742550),(742,6980149325),(744,57181383303245),(770,91813382119446),(775,32040297616812779986280454),(776,554003234286264358),(777,53331481591825),(778,468430992672546863),(781,9408839397120100843670),(782,8707894651363544965284),(788,13429734148748914294828),(793,131957302001868),(794,131957301805228),(795,130307430383788),(806,13503521126143398363182),(807,9445746396616225054880),(808,13503584176538181550126),(818,1144046262788341934),(819,1080995317645164718),(820,1144046262788145326),(821,1144045712428294318),(826,9445881507354093682848),(835,572011034853392434),(837,6509994006),(839,8187953229),(883,53332152868917),(901,139654822838458),(903,56630687809591),(917,141304090321071),(918,77682892848727232232439986),(926,1153061708313116862),(927,8781695141208258961583),(934,8188166221),(937,1751936540138848260),(938,53331817111572),(939,1769950938648330244),(940,1787965337157812228),(941,139650191573045),(942,1751958533056086060),(943,1823994134176776196),(944,1842008532686258180),(945,7748447747163028619411),(947,279253416822448149),(948,3186971),(949,3219739),(952,3318043),(953,3350811),(955,3252517),(957,3350821),(958,3186983),(960,3252519),(961,30830043577577798159613956),(962,3350823),(963,1769972931565568044),(964,631424382328704122712103764128),(965,1783483730447679532),(966,14352044320389790793794),(967,1819512527466643500),(968,468429893160902701),(972,14499618272979467206722),(973,14942340130748496445506),(974,3959873568),(975,57180980633668),(977,3252551),(979,218259904036963),(980,224307217989731),(981,14610298737421724516418),(982,745540),(983,3318111),(984,2271892347914856037619194541916176),(986,80273342496875),(989,92368775725188),(990,1026900988382969956),(992,1143994578694602878),(993,1080944183911415920),(994,963850593599782998),(1001,819735405523927094),(1003,1035908187637710950),(1004,1008886589873487968),(1005,810728206269186100),(1007,9076798003793396162710),(1011,6308945975),(1012,657604719426961424),(1018,108308875436111),(1022,73752924623199419241889884),(1027,3837377668281373466660),(1033,7583809581),(1037,6510051376),(1039,122603130593312),(1041,16108069005),(1043,544992186539229222),(1045,2150098844208105591415719610859524),(1046,544996034964398118),(1048,544992186538844167),(1050,9408961006405741690977),(1052,9408924972110828724393),(1054,1121520016703504534),(1056,13691822217),(1057,9224493560170953719986),(1059,1040449722765156487),(1061,15053034108739421585474),(1066,1117012568181407864),(1072,57181383319588),(1078,8560329705973257527462),(1084,8191250673024153862279),(1088,7932955736241568268438),(1089,8560329705973257527465),(1095,14647012061239258005510),(1100,32989040254996),(1102,7584129041),(1104,1035926876180766772),(1106,8855473082259450224692),(1107,3691421725),(1108,508963938873499696),(1109,139653278580805),(1110,7583809553),(1112,8855464076159304409142),(1114,1116972980930379896),(1116,1144039658134380649),(1121,8412530535465772695652),(1128,999453),(1134,427889798859579414),(1139,69825297244231),(1144,463918595878076423),(1146,1012704472011288622035422584836),(1148,62129386922032),(1152,56631157776466),(1153,8523595838),(1154,6308945942),(1155,7248511044),(1156,69825297276990),(1157,4564057206446336809721012212007047),(1158,4026966066),(1159,4026982453),(1160,9408812373322977894598),(1161,3837386676579804168214),(1162,3557031958),(1163,7564052382712138514580),(1164,113260906021007),(1165,1071984270166614182),(1166,47832447057940),(1167,572024230469492798),(1168,1153061708313116883),(1169,2147663889),(1170,67624126308374),(1171,10805035068),(1172,51682885394454),(1173,34088551882774),(1174,6174728212),(1175,9408839395470833500310),(1176,6936791011218812985484),(1177,126456656355462),(1178,495453140528439366),(1179,12950091770787864870978),(1180,77380661380308377741394082),(1181,63475284052849770200481939),(1182,8523726942),(1183,572019281996062790),(1184,117661570228375),(1185,1026920778719633462),(1186,5839028244),(1187,8523726910),(1188,508967238012543056),(1189,69827176415287),(1190,8523595831),(1191,827469),(1192,30240126828564),(1193,12818186272),(1194,262470492037476332793191841836),(1195,73753035317191154129739940),(1196,572019281996005438),(1197,105015844151461),(1198,8781695141206178586793),(1199,7248248861),(1200,69825498669118),(1201,4563820564),(1202,8191340745016902598798),(1203,62129185718325),(1204,8523579452),(1205,69822679744544),(1206,69822679760934),(1207,9003056068993060806820),(1208,29140413874205),(1209,45633759518740),(1210,62128917299232),(1211,9076622340864583655447),(1212,13540387581146570522690),(1213,2271904730338006202848682145497134),(1214,549501284328996941),(1215,69825297047590),(1216,34088551882790),(1217,17614360265099242864724736733840719876),(1218,17614360195764021198591594200123359236),(1219,73753330478608783041462468),(1220,32989040255012),(1221,57181383041069),(1222,12684574828),(1223,572010484829143110),(1224,6778749010),(1225,13221199954),(1226,69822679785510),(1227,3837386668333064380454),(1228,9187514495383337353363),(1229,76774980719648480066453646),(1230,486445941139210260),(1231,486445941139406916),(1232,15905800284),(1233,75566866777478066511241399),(1234,8523710556),(1235,91817744195634),(1236,6510329948),(1237,117661570228358),(1238,125356405727284),(1239,1080989267109191734),(1240,393245),(1241,9445818464106941382829),(1242,3557179412),(1243,3691421716),(1244,450613),(1245,6510067772),(1246,62128917282848),(1247,7584096348),(1248,633898146676441616215547707565),(1249,47832917008422),(1250,6510067765),(1251,8188166197),(1252,77380144857964065150599372),(1253,67077793030189),(1254,100067437764742),(1255,136904231526496),(1256,1148555905367113890),(1257,3557163040),(1258,51682885550135),(1259,8188207149),(1260,13221158932),(1261,69826572460119),(1262,9445854496202495418584),(1263,4686022496003333521457),(1264,30240126844950),(1265,10133700616),(1266,6778748948),(1267,9408924972660719100111),(1268,12080873493),(1269,114905475416096),(1270,73753035317191151377662044),(1271,9999974468),(1272,6778789941),(1273,9187541525778134745284),(1274,314473646348532946167048814636),(1275,8191210155471317213334),(1276,136903560437846),(1277,734156016010969188),(1278,67077793423452),(1279,13221331036),(1280,9003056068993060470876),(1281,8892402627796626964589),(1282,8892402627794478932049),(1283,125356539945014),(1284,3691421732),(1285,1080956276055965728),(1286,13503584177088541343783),(1287,53332488224785),(1288,67623992074260),(1289,753717),(1290,12080971868),(1291,794677),(1292,8855247856645999853600),(1293,109408991092816),(1294,7584096288),(1295,925793),(1296,7248510996),(1297,554002134774620228),(1298,851279847053607069),(1299,6174695484),(1300,6174572604),(1301,1080962873125732404),(1302,8187772957),(1303,1148538865957093533),(1304,73753035317191154129543332),(1305,8187715613),(1306,3557179428),(1307,6510313552),(1308,98531291680774055686422596),(1309,69822679662614),(1310,8707908163809546305556),(1311,572019278774272017),(1312,794718),(1313,9224227824150620029085),(1314,11275468809),(1315,92368640671764),(1316,13221117972),(1317,69825297104947),(1318,53331817504836),(1319,47834259308599),(1320,6510272565),(1321,609126650398519927660924878935),(1322,69826572492892),(1323,5839044663),(1324,122602056810528),(1325,2147647493),(1326,4169464113549619372064),(1327,47832447205414),(1328,136901345738806),(1329,391851654179504150),(1330,47833453879334),(1331,9408924968811890999441),(1332,29139205685253),(1333,62126433763345),(1334,62870636653085369849487502),(1335,50581561843732),(1336,72845455256526777146785932),(1337,1144031964371361887),(1338,1148553160883421371),(1339,161085299392611),(1340,136901480054836),(1341,999887088206897294),(1342,9999974482),(1343,103915929829531),(1344,1144046262788087982),(1345,6174761020),(1346,712733),(1347,5838905373),(1348,9445818464106941358256),(1349,609133602681335011797570863156),(1350,4058752127208035762198),(1351,100066027552789),(1352,427889798859579447),(1353,7674638264415596716168),(1354,572024230469492830),(1355,5503164436),(1356,1121523316177813670),(1357,66497856833787026402869393),(1358,631419243840446821342454792354),(1359,74357239914028594649227462),(1360,9076811514592278274246),(1361,972895730301067411),(1362,9445881521099733999806),(1363,9003074083391569952837),(1364,8523317277),(1365,314470321470415540720478142508),(1366,66497856833789775383339156),(1367,572019281995628561),(1368,544997684097597508),(1369,745532),(1370,1026919676925870100),(1371,9445746394417134698656),(1372,77380144799408473029337248),(1373,77379554463061318959366301),(1374,77379554476576516559077533),(1375,67077793423420),(1376,508963939276062756),(1377,9076843046387409543207),(1378,56631157776406),(1379,1080981565830127687),(1380,56630687973398),(1381,8191210148874247389319),(1382,9445881518900173889726),(1383,62129386848273),(1384,9408911461862038323366),(1385,9408852906269715513494),(1386,123157382692885),(1387,8191210148874247389329),(1388,12080873533),(1389,495453140528439334),(1390,14647012043646870560774),(1391,9408965512753543889007),(1392,74357940935336641697374386),(1393,544997684566949905),(1394,72846082459336082153635976),(1395,5172633490890096238072543470485671),(1396,5503361053),(1397,9076870068535266418886),(1398,73753035317191152250495140),(1399,100066027610166),(1400,633902378211998707192077582498),(1401,126454307012669),(1402,9261364533069014925476),(1403,77380661402821424854696098),(1404,1026919679208005684),(1405,2555883223589989132914679308042327),(1406,5838733319),(1407,7583670304),(1408,131400163344446),(1409,604171565363247440832281976853),(1410,6493974569610130817105),(1411,468427692862636064),(1412,32039596730626465721270276),(1413,6778748957),(1414,37387422310420),(1415,1787965339640979460),(1416,9408965480865357799581),(1417,62129588469808),(1418,118209647976595),(1419,212945636025596127444004290564),(1421,4161200147),(1422,6510305348),(1423,69825498669088),(1424,391851654649405462),(1425,8191210140627239051399),(1426,69823015346208),(1427,4686022485559986544695),(1428,572019282063188035),(1429,77078245489489180878422206),(1430,62870636594536924620849285),(1431,69822679752751),(1432,9076798002144061571095),(1433,1144034165945630846),(1434,37935298805765),(1435,1067415241476603984),(1436,8191322747111268819079),(1437,53199119357155448965890183),(1438,2555863416549360566830830879080514),(1439,663629),(1440,1148555359906676919),(1441,876604),(1442,69826572492860),(1443,876636),(1444,468430991464718404),(1445,53881573171255),(1446,753723),(1447,9408965508355497582782),(1448,1117010915222388856),(1449,69827176046639),(1450,753731),(1451,74962403673991226116571284),(1452,7564052382712339865754),(1453,30239858483222),(1454,884795),(1455,15053020599040051101762),(1456,53332488609824),(1457,454892702778163205),(1458,88859885128367218314625047),(1459,3837386693622704234528),(1460,32040260876464610472935428),(1461,468430992672809039),(1462,77380661380308928101482672),(1463,486445941273698372),(1464,468429892825489444),(1465,262470492037476332790708486148),(1466,8523702366),(1467,8523595835),(1468,77077913344508114605703313),(1469,6912925715),(1470,572024229395554336),(1471,4706088535477877643381044008779910),(1472,8523309088),(1473,486445941139210300),(1474,108312969494662),(1475,3837377682025805750308),(1476,32439284416550),(1477,1026940575633997924),(1478,2150158273491089234898790004178950),(1479,77380403053828803833544864),(1480,9076766462650871070886),(1481,972895727079120967),(1482,572024229395554366),(1483,58830852235332),(1484,7248535643),(1485,8892262985418631422092),(1486,1085494518219399313),(1487,495453140528414807),(1488,2271899778577775274351287710793772),(1489,2271899778577775274351287710793789),(1490,15053047628335000698926),(1491,495453140528439383),(1492,2474716442742151706773866986749958),(1493,69822209974304),(1494,74357830281905344559374511),(1495,981902380337037398),(1496,9408947493957323702462),(1497,6174761028),(1498,468429891281420293),(1499,56628540227631),(1500,47832446959624),(1501,633902378211985201893505482950),(1502,633902378211998707191070949538),(1503,5192928282312693409316950403989661),(1504,8188076061),(1505,122408425186410819356295234),(1506,69823015346224),(1507,77078245480477032680317118),(1508,6510329888),(1509,3837377684226439749664),(1510,53332622442513),(1511,884827),(1512,6644531220),(1513,9076798001593969074199),(1514,609136625549340423124380074134),(1515,508963939276259396),(1516,508963939276300356),(1517,7248511067),(1518,1324087980348203017),(1519,609136625549358428175966994566),(1520,633902378359595187678180262094),(1521,69826572509246),(1522,69823657410009289765077124),(1523,5192928282312693481398185753854097),(1524,311992929976338370547801489474),(1525,66498484090639526938181777),(1526,9408961008055680303320),(1527,9002857884217016221843),(1528,1144046262788169902),(1529,15053002578593220976646),(1530,7248248891),(1531,125356473090102),(1532,53331683287072),(1533,44534985916438),(1534,57181383442509),(1535,1787957642321502212),(1536,468430992672694351),(1537,77077913394052657503928489),(1538,15905554492),(1539,1148538315999994054),(1540,572024229798355023),(1541,6778748933),(1542,1076417492459208742),(1543,131407076188294),(1544,508967238012543024),(1545,122601385640006),(1546,508963939276062773),(1547,57181383213064),(1548,8892375604549394137252),(1549,74357498236005667501957255),(1550,47832447107091),(1551,62129319985231),(1552,126455112474729),(1553,756687760325156996),(1554,1080990365681393769),(1555,62870636653085369849487496),(1556,73753367372096930460377261),(1557,131952670613609),(1558,9003074085041173471396),(1559,1121526065091354820),(1560,100616589467780),(1561,1040413),(1562,815243902068105350),(1563,1121527164602982497),(1564,827483),(1565,57181383442468),(1566,6778667028),(1567,53332421566496),(1568,62128917159968),(1569,6174384160),(1570,152464114761132892237933292391890264653832),(1571,8854932610720404930640),(1572,5839020087),(1573,125352446664771),(1574,16040583295),(1575,5503483957),(1576,548917),(1577,131956697145449),(1578,77380144857964063606808745),(1579,1946337300),(1580,1076417492459208774),(1581,9076798003793396162695),(1582,98410317651988),(1583,2039875),(1584,69826572509278),(1585,794691),(1586,8302025743848535490655),(1587,6509740052),(1588,9445854496203099398360),(1589,549493036112338997),(1590,9445881521099733999799),(1591,9408852908469007302810),(1592,1153061708514443439),(1593,77380661294717441678770326),(1594,9445854496202428293336),(1595,73752924452054386326446228),(1596,8302034753247350751377),(1597,1080943082923106385),(1598,1153061706366836926),(1599,8523368657784919343254),(1600,1067452079008948356),(1601,1153061708514320574),(1602,77078245480481981489201327),(1603,8302034751044568457297),(1604,9445881507353825247377),(1605,9076798002144061571207),(1606,999917878962151559),(1607,1148518522240155798),(1608,69826572509239),(1609,75264192600716641195188359),(1610,9187577559523157352663),(1611,73753035317191154062360708),(1612,9445746397716005191837),(1613,47832447229984),(1614,633902378359608698477062373582),(1615,69825498636343),(1616,9224480056518695862323),(1617,1130525566757953671),(1618,4161241117),(1619,507933),(1620,69827176546359),(1621,77077913146324988097437841),(1622,8302034751047790600349),(1623,69822679760918),(1624,69822679785494),(1625,69824827285557),(1626,62129789796369),(1627,5839044630),(1628,9408911461862038323398),(1629,7181320242),(1630,279807396018141501457550180358),(1631,9408924972660920205478),(1632,604186074354943536044875022504),(1633,59243416400319521383055493),(1634,1040457421293019305),(1635,2150175605558518084890695901233196),(1636,6510116924),(1637,131956831363177),(1638,51682885484599),(1639,508966138500735047),(1640,67076383744045),(1641,73752924623204367514050724),(1642,50581092057133),(1643,131957436235919),(1644,12685050031),(1645,391858251249393671),(1646,9408852905719624155286),(1647,6912925718),(1648,4161011741),(1649,77380144799411770892746909),(1650,1031436478075805861),(1651,508963937866604583),(1652,8188035117),(1653,490949539357368390),(1654,15906414724),(1655,1040455223477985427),(1656,495453140528324630),(1657,69826371133527),(1658,6510272532),(1659,69826371084375),(1660,8302034716959037333646),(1661,572017629976780822),(1662,2576128491667288936085707345477676),(1663,544991085618315332),(1664,4027015221),(1665,1013429776952729733),(1666,53332622811168),(1667,1315079681447600149),(1668,1080990362929848399),(1669,262463237744553761983627837444),(1670,1747451633954234372),(1671,9076870067985376010409),(1672,508967238012510256),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1675,999917878961954963),(1676,1035941177348726927),(1677,8744747577974843482260),(1678,549710667369995814319500083332),(1679,4686022496006420889679),(1680,69824827506767),(1681,123315119627687931564097602),(1682,6510067760),(1683,8560329705974398263431),(1684,119687567288493311217205314),(1685,13503521126143398363185),(1686,4026966045),(1687,631424986976139917556459077794),(1688,262470492037444807593115566084),(1689,1819482839713095684),(1690,47832917008437),(1691,7305658333200229924999),(1692,9076870068535266394151),(1693,1071983720276615337),(1694,117661570228361),(1695,1148550411634647206),(1696,73753182900152593737392292),(1697,9076870068535266394247),(1698,609138438938087858917432672390),(1699,6778749015),(1700,2576168108166508387948204992708652),(1701,572019281996062768),(1702,3556950024),(1703,2292182188181057955849465059819566),(1704,495453140528324659),(1705,69825297096763),(1706,468430991934488644),(1707,9445881521099398504638),(1708,1071984270166507591),(1709,51682885427238),(1710,13691822229),(1711,11879063614),(1712,1652879341253935148),(1713,9002826357370357186621),(1714,76774980796214072717869191),(1715,103912372101168),(1716,572008833883758630),(1717,9408924972660920459462),(1718,1148550411634647238),(1719,47833453936695),(1720,9187491977934352736390),(1721,126457663250599),(1722,1787965339640979465),(1723,70126147029199707630436405),(1724,262474119626695511910847709250),(1725,18777597050402363529304283675741339692),(1726,9408695262138332397718),(1727,8523710524),(1728,6778707988),(1729,2150190453584585946954439795556356),(1730,126457663250575),(1731,69521425910060841983803542),(1732,6778667061),(1733,144296838723706290810587421937615167987716),(1734,69825901322327),(1735,262463237744594295481530769412),(1736,30238717411347),(1737,794704),(1738,51683221233697),(1739,123314603042287727302688800),(1740,1842020080779714564),(1741,1783483732796751938),(1742,7248511027),(1743,32039855025573145724076050),(1744,77380403053828803833544861),(1745,54407786769205916978675764),(1746,468418346275217413),(1747,8043708269822869651508),(1748,311992929976338370547667230786),(1749,14905446627756328017964),(1750,8043708269823003770934),(1751,1035947774888738918),(1752,9408924972108949561510),(1754,981897982156111924),(1755,9003096601389706879145),(1756,1085493417432424617),(1757,1576329145255452749),(1758,981897982156013702),(1759,262470492369544749367532380178),(1760,1148522920823586978),(1761,100067638165525),(1763,10773389469341865779204),(1764,7248511029),(1767,15089873549291453325316),(1768,477434893191315543),(1769,67623992074276),(1770,824258245732139095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc5aa8dd107b1 0x1efc6dd43d9925a 0xe8c66288f51633 0x12746cc8b1891eb) (w 0xffc6e4887311ea 0x2ac6e88afb07b2 0x11cc245802916aa 0xf6603b85af125a)) (q (w 0x11cc24585831359 0x23d62d7892d01e6 0x331457dcac910e9 0x21cc23983a3092e) (w 0xdcc12f85b89633 0x1aac13f86710afa 0x7fc5d4862907aa 0x48c08387cf0ebe))) (q (q (w 0x2c6424e8d990242 0x33a407280f311ea 0xf641ee84cd1732 0x2d5405582c900ee) (w 0x11cc2458029169a 0x1c62014c5af125a 0xeac24e40ab9ba6 0x15ec2c94123821a)) (q (w 0x16be1b18c7287b3 0x15ca47ac0f310f5 0x3cc4394b19834a 0x1b6c1b18c8496ab) (w 0x31ce0788dce9753 0xa4288800316be 0x32140018546990b 0x1e7c5f44c859baa)))) (q (q (q (w 0x13e426380031b67 0x200a6ddc0290912 0x22c6d64dc5949e 0xd8c565408b8fa6) (w 0x44009808d045e 0x4ec09c813d0116 0x22a2045c16902de 0x25c44887e5050a)) (q (w 0xd8c2d7818f0e8e 0x2441de41698a16 0x1f942f882150416 0x185c14281d10b42) (w 0x2cf433c88a91112 0x3ec3e987891122 0x2094512808b01f2 0x1ba444381a502d2))) (q (q (w 0x107420c80030a16 0x123c1c48a4f084e 0x32dc07f8dc51b76 0x11cc24a8be90842) (w 0x1dc00184c709ce 0xa427d802909f2 0xc841b8408b990a 0x1b440e883c682d3)) (q (w 0x22e6ea808a877b 0x131c27884f917d1 0x295c21080291597 0x32160d289e8967b) (w 0x36ee045886b1679 0x2fa26e2c097016d 0x31cc2a34dcb898e 0x21ac014851116be))))) (q (q (q (q (w 0x372c01445478116 0x1b46818b2c9b97 0x4e409e80910fb6 0xd843f1818b031e) (w 0x127413d828501fe 0x21ec6e584211152 0x11cc24a81a50f12 0x21ac273850b0dd2)) (q (w 0x21c46dd8869109e 0x13ec40084f90a8e 0x2282045c08b0052 0x23322a3c3a3198a) (w 0x1a9c64785b303e6 0x3fc19582bb0532 0x2b2c2108427093a 0x11cc56a8b3d110e))) (q (q (w 0x216444d808b0566 0x8ba565c02909e2 0x16b26ddc28b0522 0x8f46864dcd8212) (w 0xac38b87530b1a 0x70415d82bf0d46 0x163607981070206 0x2fa4210832b196e)) (q (w 0x2b2c2a2808b098e 0x22c628802909f2 0x169e07385a68117 0xd5e1ae8357045d) (w 0x2b2e44a8dd510fd 0x33144764d0d8116 0x372c2c688dc9b9f 0x13e427888b708e6)))) (q (q (q (w 0x3434045832b0052 0xa604588b7167a 0x123a045cd950a95 0x11cc6398d99166a) (w 0x153420d8b5e91bb 0x12641bd819f11ba 0xa4239808b120a 0x237621b87368117)) (q (w 0x2a9259ac0130fb5 0x9fc1824b3d8d86 0x19e433e857d0c42 0xf8420d84231292) (w 0x3c46cc875f1306 0x11cc24c804d06f6 0x3682182c9050206 0x1d1c24a88030a66))) (q (q (w 0x260e37e84d09293 0x1e2c13f88f90609 0x4cc4c18d951886 0x13407887590eda) (w 0x3b45a6849906f6 0x11cc4828103091a 0x4cc4c18d9e91f3 0x3b407887590eda)) (q (w 0xdec246848b169a 0x40c2398499009a 0x2e34247476d920a 0x25244488305860a) (w 0x139c27d84f909da 0x1341bd86e90eda 0x241408184730932 0x21d23b6cdd5110e)))))) (q (q (q (q (q (w 0x194c43986ab0af6 0x2a9439e8db90df2 0x7fc43d874715e2 0x2d3447c80f10712) (w 0x1341bd848d0916 0x40c41084730932 0x21ea47cc9050a66 0x20040d28789060a)) (q (w 0x139c27d84f909da 0x1b7c299836111f2 0x1db417988710206 0x241424c837b009a) (w 0xa43748473092a 0xa43f380770116 0x22e13d895280ef 0x1632182c2af0fb5))) (q (q (w 0x1dc4828c510656 0x366c24540778052 0x1db60098dbc8b1b 0x2b2a47cc0131b59) (w 0x252603b80290fce 0xe8c1d48dcf1155 0x12644a480f3091e 0xa423987e7112a)) (q (w 0xdca014c07710ce 0x7a203bc34b04fe 0xe441e9494984be 0x366420d83e092a7) (w 0x3c42a68b1f1a0a 0x260e1bd85130242 0x86a565cd990435 0x98402781e90f0a)))) (q (q (q (w 0x127467d82d70b62 0x7c1e94b8d88e6 0x34c2639c391091e 0x113c6d24d0d8722) (w 0x1f541cb864d091e 0x1dfc3c287990eae 0x108c2d8826103d2 0x42c3938d690e02)) (q (w 0x1264026834d1296 0xe5e014890508e6 0x252e07280f10ec1 0xdec10d83ab054a) (w 0xa960148473093a 0x123a698c23306e9 0x86c4a58d699a1a 0xa428c851708e6))) (q (q (w 0xa9408381030006 0x36561bc8d0c854b 0x37541524da5891e 0xd346248b8c854b) (w 0x28941634b8d8052 0x2e360848b8c9b5b 0x1c8a6dec3f90799 0x1141e94dcb8c86)) (q (w 0x36626e7c3ab093a 0x89427683e101e2 0x122c24c837b0df6 0xa44828473091e) (w 0x374601484731a42 0x36640ff87a90d0d 0x40c1c8838f1b3e 0xdec5bb83a91ba2))))) (q (q (q (q (w 0x24142398499009a 0xdec1cb8029054a 0xa9623982a50932 0x21ac6e7894b0435) (w 0x11cc014848f054a 0x33145408d0e8437 0x366424e46878dc6 0xe2c4d683e10a8e)) (q (w 0x86c43584730722 0x213c43485170a32 0x374410dc2a50052 0x343c2a389ac9a1f) (w 0x11cc434821b0932 0xe5a10dc2a5109e 0xa94435821b171a 0x86c2398c4e8437))) (q (q (w 0x1c8c339836e854b 0xcac38b89cb0456 0x34ac1b743978df6 0x11742b945478e46) (w 0xd5c4fb822e971b 0x367e5a9836e9a1f 0xafc11e802b1b8d 0x19ea6e3c32b0e2e)) (q (w 0x31cc5654dcf8c86 0xa423985ad092e 0x86c07982a506f2 0x3dc3ac8d9a854b) (w 0x2b2e247848b01ce 0x12246cd87771b8d 0x24f42118acb0df6 0x11cc6288499009a)))) (q (q (q (w 0x39c07b8d0a9597 0x25a42468cd11aa6 0x24f402682651596 0x240c62889050932) (w 0x86c01484730df6 0x2aac3934029854a 0xa9611d81c68437 0x23941c783bd11b5)) (q (w 0x217c3058609173e 0x31da565c3890052 0x12245cb88db0da2 0x2b2c2474b9f81be) (w 0x1c5c38a831b173e 0xa6442f88770c0e 0x182c239860d0d56 0x181c30689c70052))) (q (q (w 0x3fc64740298052 0x45c08888b49597 0x6ce0d985ce973f 0x2a042e54c738bee) (w 0x3346076881698ef 0x202a6e3c0ed1031 0x260c24c4dd181da 0x30324c1c473120a)) (q (w 0x335c0c64c0d8af2 0x375604481649ba7 0xa417682e910f9 0x376603487f89baf) (w 0x21526edc6570b95 0x338c22e8ddd89fe 0x21526efc5750ae2 0x2c426f0c45f08ca))))))) (q (q (q (q (q (q (w 0x2fa2588c22f13a2 0x2fec2a74a919522 0x2fa6084819f149e 0x2a5a507c1a1141d) (w 0x2fee40b847319a2 0x24126f1c53110a9 0x1ac59d4de58a26 0x379e134818e9677)) (q (w 0x37a62fb865f0685 0x18d2588ca251621 0x167a6f5c59f081e 0x37be2d18ded99da) (w 0xf826f8c4f11a8d 0x3b44a24df39296 0x167c01e8cec9beb 0xa3c59d4ced8b46))) (q (q (w 0x37de278848c9677 0x28ea6a7c61f1a9d 0x140400b4a3b8212 0x42466f4df989fe) (w 0x351c6438d549bf7 0x69424a84c1071e 0x424482850b17f6 0xa46eb88930052)) (q (w 0x17443c4c8785de 0x2154039813d1356 0x69422e868908c6 0x15bc273899090f3) (w 0x377c51d81e110f2 0xe3c6fa8817034a 0x142c23984950982 0x17d40148109120a)))) (q (q (q (w 0x375c4498c8711d6 0x3682643c2ef0052 0xa424a8bfb0e96 0x24142858c8709ce) (w 0x42447088d50e3a 0xa41778dd71126 0xa417788e11a8e 0x11cc5488904990f)) (q (w 0x351c27684f90212 0xbbc6eb88930006 0xa44708c870052 0x48c5b94c8785de) (w 0x11cc1c7894501e2 0x241427484ef0a22 0x224c0848c870006 0xa417788e11bae))) (q (q (w 0xbbc23988e11322 0x21e44754c878052 0x1d645c7856f11e2 0x28ec6cd81e1034a) (w 0x2fec08484730a32 0x3c4072850b09ce 0x21e624a84c10052 0x21e447f81a50f11)) (q (w 0x139c0148bfb092a 0x21e617785fb0a16 0x23c638e874b1931 0x2fec24a84c11b66) (w 0x13e4273802911aa 0x122443c850b09da 0x21e601482ef11aa 0x118c2d08841042d))))) (q (q (q (q (w 0x2e3c2b7868d0d22 0x2472346c4c10bf6 0x74424a868d0326 0x36fc6d9469189ce) (w 0x11cc24a84c111e2 0x13e427388d517f6 0x1a44014850b09da 0x21e416b8b1b03c2)) (q (w 0x235444981090006 0x1a46285802905de 0x11cc348834d1521 0xa417788930006) (w 0x224c3f384ed09f2 0x28ea348c02905de 0x1e2434688ff03c2 0x2fbc45a468d892a))) (q (q (w 0x2f4017806b02c6 0x1e2614a8099017e 0x2106034819d0259 0x42406f87890ff2) (w 0x13fc2808855125a 0x6946ef868d0ac2 0x13045fd81d10da2 0x2a42346c50b092a)) (q (w 0xe2c3c4c855098a 0x1fe4245845f08ca 0xa446a8473033a 0x117c232878890f3) (w 0x122c1c589230ff2 0x11cc0d2856f10f2 0xa428588d50212 0xa428588d511e2)))) (q (q (q (w 0x85410980be8f13 0x23c619d82c690f3 0x168c2d086c70c6a 0x264245838910f2) (w 0x67443cc7f908be 0x69406f81d10da2 0x21e251dc2ef11aa 0x1b440d28a3b1246)) (q (w 0x37c17788d503a2 0x1e2427f850110aa 0xa446a810908e6 0x2fec346892d05de) (w 0x1254260802911aa 0xbbc449800305de 0x42448286910052 0x1a3601482ef1126))) (q (q (w 0x144424581231a19 0x394239819f0a96 0x13c4348cc3f1bee 0xc239868d033e) (w 0x321c01482ef1126 0xe94527468d9bae 0x11cc091894b07c2 0xc3c4c4ed09f2)) (q (w 0x2ad43468dd710d2 0x1a344398d470d1a 0x11cc6df894490f3 0x1e2627687891636) (w 0x241636987450ded 0x340c491c39d130d 0x1f8a51dca6708ca 0x1c1451d8a919082)))))) (q (q (q (q (q (w 0x14cc0d285730d7e 0x21fc3698745154a 0x20043c48345069a 0x1b34438810909f6) (w 0x1e26273802910fa 0x1e2251dc12707ad 0x17f46eb88690006 0xa4346887d10f2)) (q (w 0x2ad6239848a8f13 0x37ec43a89a1185d 0x21e437d8ab50712 0x375c434878910fa) (w 0x2a4255ac0290d1a 0x2fbe084887b08d2 0x261c35f857f1939 0x1d14366846508be))) (q (q (w 0x2fbc3368a9117f7 0x15cc548c87f0212 0x2bea5f7c87f0e8a 0x37e459a4afb8afe) (w 0x8340e9869b0cb2 0x13fc28089870b46 0x122c1c48a9117de 0x11cc0d285330e8a)) (q (w 0x2bec43f85fd0d9a 0x21f4084847313d2 0x11cc55a848d0052 0x1a344388dd710d2) (w 0x13c4106c78910f2 0x67c23986908f13 0x21a410680030f12 0x2bda106c68d1bae)))) (q (q (q (w 0x14046ee468d977a 0x1e26154822e8d23 0x21e627f8df91b4d 0x376a548c06907a9) (w 0x367a55ac22f0096 0x15ac1064afb869e 0x2ef601488e1166b 0x18641c78a23157d)) (q (w 0x271a5f7c32b1447 0x373a643c32b1422 0x1940954d5584fe 0x368648788909b3f) (w 0x36826d3c32b1689 0x83419582ed17de 0x18e40394db38e92 0x373e1d4893e9b7f))) (q (q (w 0x22226d9cdb31779 0x36cc47182ed1966 0x2ef65de8745041a 0x343628c8d0d0381) (w 0x2b245bd8499020e 0x375e0ce87f89b67 0x11cc6eecac911d5 0x37f632e89aa9bbf)) (q (w 0x377c6628d3b00ba 0x1d026ffc49501fe 0x36ca700c18f19ae 0x12626d9c4730752) (w 0x34ec1d1868918ca 0x6946d988eb198a 0x2ef423988ff0e96 0x13b4273832b1166))))) (q (q (q (q (w 0x83450984fb102e 0x1a2624a84c10052 0x11943618919191d 0x335c21988550e82) (w 0x62c0c7856f027a 0x1b7c1b08533034a 0x73457682169233 0x1ad4156822f15db)) (q (w 0x197432f82e71a7a 0x17c40f98d3b0e62 0x37fc48c8cc50afe 0x130434487470dbe) (w 0x139c4248bbd092a 0x83450984fb102e 0x42c06246898052 0xcac1a68cb1021a))) (q (q (w 0xacc17940c58536 0x436344820d0217 0x167c2078d1b0c69 0x168a344cced0b46) (w 0xac58648499492 0x6f42bf88488057 0x2b2448cc2bf1116 0x2a52632c32b08e6)) (q (w 0x13b437d832b1a1a 0x40c08389191426 0x11cc0628dc318ca 0x83419585830566) (w 0x17f46d089198006 0x3196106832b0d9a 0x3194686c90f1129 0x2ef4106832b05da)))) (q (q (q (w 0x43608687490e8a 0x2ef635686b90b45 0xa4632ca1711a9 0x34f6176810d041a) (w 0x34f46d0c90f110d 0x285c106832b021a 0x11cc480410d841a 0x36ce0f082d49a7b)) (q (w 0x2552678c63b19e1 0x123a6ffc4f909da 0xf2431445898b12 0x380e231839c8793) (w 0x1a6a4fbc35b13ed 0x6745354e05840a 0x119447d87f914d7 0x193c293885508c6))) (q (q (w 0x381e26085770ae2 0x7cc343835d05cd 0x205c0d28e069c13 0x235450984e709f6) (w 0xa4195810d092a 0x381e1068a17041a 0x14646b44e0b85da 0x2b245bd8499020e)) (q (w 0x83407984730752 0xe8c6094b7b89da 0x376c63985cf1aca 0x80c36a85ff092a) (w 0x2dec445857f1092 0x156406288890d9a 0x17fc239832b1426 0x381c10680f30006)))))))) (q (q (q (q (q (q (q (w 0x834705875b1c16 0x1d6e1d18d6a818b 0x222a424c5591111 0x11cc564849d0eb6) (w 0x2bdc1038db88eb7 0x20943ad80ff0b5e 0x1b4c2ff85331092 0x434703890f05da)) (q (w 0x314106832b041a 0x243c5748802818b 0xbb40d2832b08e6 0x316703820d018a) (w 0x243c48a83691a69 0x64c09442078212 0x1d6e2998c988b5f 0x340c01e813d02cd))) (q (q (w 0x2fec232839d0072 0x6942b98a6b0fca 0x139c40188950a66 0x1b345098a871232) (w 0x243c44888890bfa 0x8341958e07021a 0x3160628e0b166a 0x4361958a171b41)) (q (w 0x31670580c5041a 0x3452424c6d518e5 0x36fa1d7c3b1075e 0x1b8c70449158746) (w 0x15cc22083cc9233 0x2cd61a38daa95d3 0x1b1c1568ddb045d 0x2dee371835705ce)))) (q (q (q (w 0x19fa5fdccb3110d 0x17f437b4c1386da 0x3456003839c98e7 0x35a621a842d0ae5) (w 0x1d526b5c1b117bd 0x7723aac80113d2 0x26c1174da18492 0x36fe02d85ce9b57)) (q (w 0x381e46985e31195 0x2382704c65f0b95 0x31dc2e74e0b8b42 0x2824152890e98ef) (w 0x28266358876854b 0x1b6c117804b1c11 0x2a4e1468a929c13 0x202a706c2430d39))) (q (q (w 0x38342cf4e0f832a 0xd245554e0d9982 0x3702708c7250e42 0xd5c0c74dc186b6) (w 0x38562f68c2c9c27 0x30405c826b052d 0x385e3cd822a84d7 0x123a70cc0071ad5)) (q (w 0x360442d4e1b8786 0x387e32f873e9c3b 0x120a6bdc63d1af5 0xc6406dc0db09c2) (w 0x3512270c2ad1346 0x26e04f809b04ee 0x31d204fc5350c35 0x69c53342778d9a))))) (q (q (q (q (w 0x299e3718bac8c37 0x34ba1bec37d1611 0x1b845ea4b098dbe 0x92e151824a975b) (w 0xeba5eac6071a9d 0x18246bd43af86f6 0x26e138809a98eb 0x265a138c6fb164d)) (q (w 0x2dd44fa499783c6 0x2c9e2ed8ba693eb 0x2cea125c47b0495 0xcd46964b3b8346) (w 0x2e9e3038cbc866b 0x32f61a2850b1999 0x512696c39d0b41 0x1b0c1734d2f833a))) (q (q (w 0x149c6f14d458d6e 0xd5c56b8d0e9a9f 0x35ee04b818c95af 0x1ffa328cd610ca1) (w 0x9bc69f4de381da 0x17bc32e83429c43 0x117c2b94e238afe 0x379e6f3899a9c4b)) (q (w 0x389e141827f0851 0x260e2898b751305 0x2842714c5e710b5 0x14943b64a1186d2) (w 0x38b61a688509c57 0xa2717c6590ed9 0x27047044e319172 0x178446c4e339b76)))) (q (q (q (w 0xb9c1a287269c6b 0x173c03986c70c72 0x263c24d83a301fe 0x21d24c7c5130dc6) (w 0x17844454e378bc2 0x2fa62398be89c73 0x38d271dc5e71195 0x194c5684e358bce)) (q (w 0x2b460db81bb109a 0x38f636382ad1c11 0x21d271fc2750d0d 0x22422eec87b0bba) (w 0x17a443d4e418bd2 0x32c607f8cb09c87 0x27d2722c29f0579 0x40c09449f596fa))) (q (q (w 0x392622f856e9c8f 0x8ba725c29905cd 0xd3c6e54e4d83ee 0x5dc68180b89c9f) (w 0x2640c74177827a 0x8741aa4e518a62 0x394e134822e86ab 0x16060f986e30b01)) (q (w 0x29a272ac195102d 0x25dc1b84e5780ce 0xca462e819518ae 0x1cc48d8a5298bb) (w 0x242439083450c72 0x1b8c289898f0d42 0xe1c1c188829213 0x263e71f8d3a9107)))))) (q (q (q (q (q (w 0x5de03e81a502ed 0xc7e18f832d0f1d 0x145c23c870109a1 0x134613e8d24865b) (w 0x133e267876b026d 0x294e1af82ad05cd 0x33ec31c8d591add 0x4246acc6050212)) (q (w 0x126c0a484ce9c7f 0x7a423d824b0efe 0x19403382fd0f06 0x2ee4094889904be) (w 0xc14d8d3505aa 0xafa0a4c1090592 0x2422125c3271a62 0x21ea23dc5f503e6))) (q (q (w 0x11ec427449b93b6 0x29e4434447b8936 0x133e0a080168937 0x219a3c1c19f0259) (w 0xd405c490985da 0xa143f049db8072 0x34c604880b89773 0x2a9a5d2c4291749)) (q (w 0x3ac0974aa78c2e 0x396e6d985ce9cb3 0x34ba72ec5250149 0xa846854e5f81d6) (w 0xfce1f983849cc3 0xa5a146c28d045d 0x1a844804e63848a 0xa0c59a4901952a)))) (q (q (q (w 0xbe254ac37506e2 0x2b7c33d4e658566 0x1c84132864c95bf 0x181c3048c468c9b) (w 0xc7e18f8a94988f 0x396a733c07502dd 0x174a24bc3a3092e 0x2cdc2ce4e5b8d7e)) (q (w 0x39a62f488fc966f 0x39ae20484050b39 0x17a440a4e6d88d6 0x31760758c5c9cdf) (w 0xb9a738c5e111d9 0x39ce36386b90406 0xb9a73ac1a70ae5 0x19c5da4e77822e))) (q (q (w 0x41c1d8849e976b 0x315c074831e9cf3 0x2ca44574e7b832a 0x2fde5fb88729653) (w 0x39f654682cf0b71 0x35bc562871f1519 0xd3471f4a8d8212 0x3a452d875e958b)) (q (w 0x39de0fd8e7694b7 0x1e4e143875d0f25 0x199a716ce2d10cd 0x12ec13985c7086e) (w 0x1cec39e86c11a8a 0xe3c5ec4e7f8dbe 0x13642814bd98bca 0x5bc0b284070ab6))))) (q (q (q (q (w 0x271c43b44d98182 0x3a06306860705d2 0x311a741c1a90ae5 0x217a623c8ef08aa) (w 0x2e5a740c88d1d02 0x13c438c4b97871e 0x181c30689c69d0b 0x2bae32a8aea9d0f)) (q (w 0x12c2744c11b0965 0xf0425d4e8b8d66 0x3a3e30b89c69d1b 0x18a2724c5311c91) (w 0x78c56d43ff87fe 0x172402f81fc95b7 0x176c5b741fd8b96 0x322c1e04e91871e))) (q (q (w 0x3a5617085ca9d27 0x3a5e0968bd307a9 0x114033829b162d 0x2c5e094812f0576) (w 0xd7417381eb05f1 0x2e3e0d38b8e9d33 0x2dba1b2c27506c9 0x2c2c42d4e9b871e)) (q (w 0x174c0db8e4c9d3b 0x4c1e04e4d8afe 0x11943b64e9f885a 0x56629481589d43) (w 0x1142745c6ad1d15 0x190439344518d6e 0xed465c4ea38a2a 0x245424c4ea58cba)))) (q (q (q (w 0x7c0944915927a 0xec4532401f825a 0xc8467e43b183ca 0x2d343c54a65865e) (w 0x8144404ea79886 0x2da2754c3570236 0x302c094812f008a 0x168c01a821696d3)) (q (w 0x17bc2e44eab83a6 0xc5a756c6d50afe 0xc5e35b86c10df2 0x1234022802306f9) (w 0x3abe094812f0926 0x4b402380490b6d 0x2d340df40499062 0x45406e4eb19452))) (q (q (w 0xdca759c47f055e 0x11c6854eb596b6 0xb5c00f812d0542 0x7e58d8eb505a6) (w 0x342e1c183850961 0x2f5275ac5ef0b45 0x31b275bc6ff0dfa 0x1682636c7450db2)) (q (w 0xaec0de86a31d1e 0x173a747c32b057e 0x36d275cc1b70376 0x31a275dc53b0a6a) (w 0x32044f94ebd8e92 0x3afe2fc86cd0b46 0x1eea760c5fd0f75 0x11946564ec3818a))))))) (q (q (q (q (q (q (w 0x6dc00881b2995b 0x17c43dd41b38376 0x3b1e56c89689d8b 0x14721fec3fd1b79) (w 0xd3467d4937926e 0x2d266008b489b7b 0x16e2073c0e7111d 0x1ef2447c1e5075a)) (q (w 0x1acc41e4c01871e 0x1b0432c8e8c907b 0x3b2636e873b0e7a 0x1232765c42d0781) (w 0x6d44b74ecd944e 0x167c31a896f8376 0x4a46ba812e9d9f 0x5417787ba9aeb))) (q (q (w 0x1f4a768c0110016 0x6e400a834d1722 0xd140db80110016 0x6d41108ece9da7) (w 0x187c4834ecf8376 0x17a40144ed58716 0x2f6e2758bda9daf 0x3b6635187110575)) (q (w 0x2a0276dc2e90fa5 0x17bc54c85cb120a 0x1f4a76ec6d50d9a 0x20741768edf9372) (w 0x1f6c00a80110016 0x4400580151da2 0x104420280c09da3 0x10240604ee1873a)))) (q (q (q (w 0x3b842d286351046 0x289c54b4ee18352 0x3b8e0768a9789f6 0x2c00c8ee58662) (w 0x3b82773c011002a 0x85617b82150426 0x6e4774c11b191d 0x288c3de4eeb836e)) (q (w 0x4400a800b0da2 0xa5c0378ee09ddb 0x29ac3f4821505d2 0x3bb451188371d9e) (w 0x6ec0da82210cda 0x3b9c50f8833044e 0x4400a800b1da2 0x85469787e8844f))) (q (q (w 0x85417487ba842b 0x1b4476782c701be 0x6d40dc82210cda 0x3b9c50f88330376) (w 0x4400a800b1da2 0x2ac210ac2270636 0x22d41c78c3d0d4a 0x4400a800b1da2)) (q (w 0x36742448ab09d9f 0x305a770c6190d4e 0x1d4c3c68065199e 0x2b0427681c30eea) (w 0x20fc414838f133e 0x3c42e686190566 0xcbc3de8ecf01ca 0x854008800b002a))))) (q (q (q (q (w 0x17a445a4215844e 0x4400a800b1da2 0x277c5e24215842a 0x3b7a113c6fb069a) (w 0x267e00580150022 0x1274263861f1b51 0x1aa449487190e2e 0x1c7441f88290d46)) (q (w 0x6e41b082e701fe 0x1f6c195899f0dbe 0x6dc50f800b042a 0xcac4868011002a) (w 0x5400582150fb6 0x19bc49e490d8022 0x139c5c780290a16 0x1d2c37d89690e2e))) (q (q (w 0x29ac3f4890d109a 0x287c419866d0656 0x22d424a82150fb6 0x4400a800b1da2) (w 0x24366b489aa8cdf 0x5444c8eeb0fa5 0x3cc19580110016 0x19bc3e282150fb6)) (q (w 0x24a600880150016 0x1f5a4cfc1051255 0x3b4c17c898f17c6 0x1f4c08d86e505ce) (w 0xcac55f8227106e 0x1f140db81b90df6 0x24a4336884d0cde 0x2c76882150fb6)))) (q (q (q (w 0x2b5a10ac011002a 0x12f4258466f8236 0x174c3eb484d8dae 0xb5c31c863b03c2) (w 0x3fc08d87d319f6 0xe141c183870976 0x3b145c54929842a 0x263a4efcc3d131f)) (q (w 0xe1c2e789df1dc2 0xf941f5838307e2 0x263e35481e1042a 0xe4403380f10059) (w 0x1dd43af8079038a 0x78c3ae878f0eca 0x263c3eb83ef03ca 0x1aa414d82a10d1e))) (q (q (w 0x249458d82d705a6 0x337407f811b0fa6 0xe0c1bb87b50dba 0x1f5a016c215070a) (w 0x24a403ccbe30dc2 0x654409802d0f82 0xe1442688b5033a 0xb629682150706)) (q (w 0xb40e2c19f1a25 0x8541f283eb07e2 0x1f4c1a687c0805b 0x712492c6e50dba) (w 0x1f4c08d84bb0a5a 0xe0c1f887c1069a 0x8541c283e507d6 0x1eea0e2c02d124a)))))) (q (q (q (q (q (w 0x1c5c30b85a503a2 0xe1c31c87410df2 0x24a636882150702 0x3adc4aa84ed0e31) (w 0x19ec59f84450c42 0x243c3ed89290cfa 0xd1c2f48a231716 0x21343e988b50696)) (q (w 0x344c2958cdd0236 0xdac49281c5033e 0x1ed4016834506d2 0xfac1c183f106ee) (w 0xb610a838507ca 0x3b6c54a832f1669 0x1eec07987db0f6a 0x3c409680650ebe))) (q (q (w 0x337407f812901ca 0x8541c1802d070a 0xc843c541c586ee 0xdcc1b8828304fe) (w 0x4b40328759038a 0x3fc09480e501e2 0xe0c1bb87b519ba 0x7160168215070a)) (q (w 0xe141c1881f0975 0x3b044c3481f842a 0x71450f8d12909b 0x8541f883e507d6) (w 0x1c9c52e8d12838b 0x12ea492c50b0a5a 0x7c07f892500f2 0x1ed41a683730506)))) (q (q (q (w 0xfac1c183f106ee 0xb410a838507ca 0x3b5203cc1c50f82 0x207c68941c589f2) (w 0xfc408d84bb0a5a 0xe141f283eb0706 0x1f4c372802d042a 0x3c43af402d80f2)) (q (w 0x9cc334407981ca 0x24da139c5cf0b92 0x59240fc4c709f2 0x92455649258106) (w 0x2132124cd1b0b4a 0xe041c3866d0d9a 0x3b0a426c21507ca 0xfac0168baf0f6a))) (q (q (w 0x179410a83f107ca 0x1c52426c84d0f7a 0x3b5c5d7492989ce 0xfc41f283eb005a) (w 0xf9642688b5042a 0x32e21f5c5231915 0x1afc38287071c66 0x1d1c05286530bea)) (q (w 0x1b2c271801687e3 0x1692426c57f076a 0x24f21a0c2c30682 0x26424c7c8a90c82) (w 0x1b1424349df8d42 0x277e4ef871494bb 0x2ab625c80f512c5 0x2d9a5e2c0e30ead))))) (q (q (q (q (w 0x1d6a5b3c57b0c2a 0x11945994ccf8e8a 0x21842454cfb88be 0x35a65b3895490c3) (w 0xc7e0808a5b063d 0x2baa719c44d17f1 0x10cc05b4eb7876a 0x18ac2ce44338182)) (q (w 0x144424f4ec18bf2 0x3b160ce87fa9d87 0x3b3e08981190f81 0x3b4621b843b0965) (w 0x2a7a6dfcdbf17bd 0xafa54fc6e1076a 0x8e41ba4ed38656 0x4140964edb8482))) (q (q (w 0x15fc4364ee180ca 0x34406b81649dcf 0xcdc310871a81af 0x59c53f816e866f) (w 0x3bae29187de94ff 0x3bb622e87490ad9 0xafc747858b11c5 0xa44a285d50712)) (q (w 0x162e19580f311fe 0x3ad6366857f1d69 0x2db2777c52d1a39 0x144c2a54b6d8e8e) (w 0x10bc2038db49de3 0x2b0c24f4ef389a6 0x213a561c1091ab6 0x117c6da4ef58bfa)))) (q (q (q (w 0x279c1e04ef788ca 0x1bb474580a51916 0x1bb636b86af0d66 0xd3477cc2ed10d1) (w 0x34bc3f14efb90fe 0x4640898d0a9dfb 0x118c6da4eff97ca 0x4543ed4f0188ba)) (q (w 0x3b2c2ba4f03823a 0x3bd677a86f69e0b 0x15c42bb85231ded 0x5642808db49e0f) (w 0x3c1e0d48f0709fe 0x322455287051ded 0xdc41a2834d10fe 0x3c1c4008ad9032a))) (q (q (w 0xbb4434889d0fc6 0x3c1e43986d7109e 0x1b5c78386cd1de9 0x338c43c85709deb) (w 0x14b40d288799572 0x325436686ec9e0f 0x14ac53c82f10bfe 0x3bd4783887a8ddb)) (q (w 0x25a427d88009e0f 0x21fc7838f0995b2 0x1bb677a887b0dda 0x31a477ac6b10b75) (w 0x3c2e376886e9e0f 0x21dc2f2884f041a 0x3c1c43d827710e6 0xeb41e94f0d8e8a))))))))) (q (q (q (q (q (q (q (q (w 0x12f4106886e9e1f 0x2b342434f1190ee 0x36c18a4acd8da6 0x142c2898a8a81b7) (w 0x3c4e09e818c9517 0x24f278ac9fd10e5 0x17c4864f178c72 0x17bc2bf8ead0b96)) (q (w 0x17c4e64ead8daa 0x3ada4e6c5c90b96 0x316c1e04eb78dc2 0x1b9425d4f19980e) (w 0x1943ac4f1b8236 0x67c4384f1d80ce 0x21c427389ea9e3f 0x21fa4f5c871033e))) (q (q (w 0xfc427f8ec79d8e 0x17a4427887b1e02 0x38dc77984e71042 0x26fc4384f2193d6) (w 0x2522791c87b09ce 0x1d5c16a82d30efe 0x123403286a908ee 0x13fc43489e90256)) (q (w 0x12d46da80ff0236 0x16a4273886b153e 0x20843708eff0036 0x17c408d82f48eaf) (w 0x26442e484b310e6 0x11f46da8431085a 0x156c3ab84710d8a 0x3bcc27386e11e46)))) (q (q (q (w 0x21ba17ac6e9080e 0x3c8417a87578052 0x12c41d18a9085eb 0x1354014886f0dc2) (w 0x156c2348f010fc6 0xbd47908ef30882 0x2a4651b887085eb 0x1d0217ac2f513d5)) (q (w 0x110451b49eb9ba6 0xe9c6ca4dd389ce 0x124c1ea8477075a 0x13144f48069091a) (w 0x11a478088790fc6 0x21c42b0855b0ac6 0x139c22088771ba6 0xbd443a8f211de6))) (q (q (w 0x16cc4f48bd08ac7 0x301c76348798746 0xc9419b8c7510f2 0x131427f88011daa) (w 0x21ec79084e710d6 0xc9617a88750ac6 0x32d219bc9211221 0x1f8c19b887f114a)) (q (w 0x36d477b8e9f0862 0x101c7798561064a 0xbd42b1887b1e42 0x11ac1f6850285eb) (w 0xbd62b1840705ea 0x110417a855b1521 0xbd6790875709ce 0x2abc43a82771e29))))) (q (q (q (q (w 0x3bdc43d87e3050a 0x156c2b084e71e02 0xc9617a887d0df6 0x158e27f89e91259) (w 0x21f478584e7064a 0xc962ad856105ea 0x158a43cc36110d1 0x21e22b1c87109ce)) (q (w 0x31f43f188410212 0x101c2b18db51dee 0x21c4192887f0ac2 0x10c421683368ac7) (w 0x301c7868eca866f 0x21bc19b8db518b6 0xc9443f86d30ac6 0x3bcc43885610ab6))) (q (q (w 0x374c17a887d080e 0xc9664f887e85eb 0x3b32050c63b0141 0x13ec198814713d2) (w 0x158e75d80a48863 0x3a2243cc1130fb5 0xe8c2d949118a16 0x24b623886a50962)) (q (w 0x86a027c04f03cd 0xe2c526421b96ee 0x2a462f68eb6949b 0x19ba326c64d0e49) (w 0x110c2a4466f8346 0x2cb262dc51516ef 0x93c0474b2d80da 0x15fc2f88d26811f)))) (q (q (q (w 0x15d417a8570849f 0x3c41be848a98fb 0x374e5da8b0e9a4f 0x2c9263fc3bb18fd) (w 0x32a44344e89833e 0x1bec42782ed1d6f 0x3b1e2fd86969d77 0x165a43cc11910f1)) (q (w 0x354c0df4ed58476 0x1bec392893d04ca 0x354e78e812e837f 0x2f82779c0910179) (w 0x8d400f4f0b8e0a 0x262e4c58d68803f 0x22026b4c1a90add 0x2cb2786c35f0406))) (q (q (w 0x2862596c2950346 0x129c3a04a1997da 0x9d433444a5894a 0x3c8e2f28cb49e43) (w 0x104601c84110739 0x26761c786191339 0x394a5e2c0ef1789 0x2542729c309048a)) (q (w 0x29a653480ef0042 0x246c03984af05cd 0x12be37185f503e6 0x2e42792ca450255) (w 0x12cc36483a3071a 0x2f1a1c6c11b096a 0xaf25e3c9ab086a 0x1d8a15ec48f0d52)))))) (q (q (q (q (q (w 0x9d41734f2785c2 0x1b8c0fb873f1e53 0x15fc0d8886c9e57 0x37ba0d8c47f001e) (w 0x1b442bf84e10586 0x37be23f86c10012 0x37bc16e81b10b95 0x26aa0d8c57f0dc6)) (q (w 0x172c1738437022a 0x1b2c189800f10da 0x1b8c2bf82a70362 0xb146764def8da2) (w 0x6c418a8def1e4e 0x6c6368857f0dc6 0x167c1288ced058d 0x7dc1178def83ae))) (q (q (w 0x5436882a70afe 0x18b47904f278362 0x8bc16287350b3e 0x35479582e70d96) (w 0x5436882a701a2 0x172c43684370362 0x3c86371857f1e4e 0x75c2cf8251058d)) (q (w 0x4447954f278da2 0x6c47908f27045e 0x6c6153857f002a 0xb1c117848315c1) (w 0x26ac676862d07da 0x1b4400381db0b3e 0xba4679885895c3 0xcbc71989549e43)))) (q (q (q (w 0xd3c38c850f0a2a 0x251c2788bc90692 0x230444b88bb033e 0xba443386fb1e42) (w 0xe6c79386349e43 0x2b842d1859f19da 0x6dc0fd838303b6 0x1b8c2e585c90e7e)) (q (w 0x6c436882a70afe 0x261c672859e8e7f 0x1b2c24183e70c6a 0xa9c2bf86e313a2) (w 0x1cfc32981b10da2 0xa9c2bf8dee95c3 0x1a0c2b64ce58da2 0xf9c1ce859d0d02))) (q (q (w 0x1b2c24184db09aa 0xb9c2608f210626 0x21b402e8a8105d6 0xa9c2bf86e303f6) (w 0x1cfc31c81b10da2 0x37bc44187ba9bdf 0x3394570822f0362 0x136c26a856c9107)) (q (w 0x1a0434186cb001a 0x130431a830d0caa 0xbac1cd82c71e42 0x76c2d1859f19da) (w 0x1b8c1178ae11106 0x18e436882a70afe 0x21b2441cce50e7e 0x7dc3308f2b1282))))) (q (q (q (q (w 0x1cfc153857f1106 0x251c4bb8cb68cc3 0x27ec4178eb90746 0x18e433081b7042a) (w 0x1b8c2d485830e7e 0x1b4461441b7854e 0x1cfe1f287c28cc3 0x1f0e37183bb1835)) (q (w 0x167c00686550c69 0x15fc1c08b850736 0x1ec2d148838da2 0x339411785431106) (w 0x33142e48eb903ee 0x1b4415386e30b9e 0x15fc0db87c30362 0x7dc6ed863480f7))) (q (q (w 0xe6c0068543045e 0xe0c0ed85a30b3e 0x1b4415386e319ca 0xed42bf87c30362) (w 0x325a03dc1b700f6 0x1ec00581b512de 0x211203dc6d10afe 0xb1475941b1842a)) (q (w 0x17b42f88862836f 0x3ec020488380f6 0xd7c0eb88f08083 0x2204365813f0e16) (w 0x45423f80f90ec6 0x1b44153857f0dc6 0x4fe03d85ed0362 0xb1c19d83571721)))) (q (q (q (w 0x4fc1c181db01f6 0x6c436882a70dc6 0xeec03d85c10bda 0x37c2d7413f87ce) (w 0x16bc1358f248b5f 0x102416380df0062 0x16941a088230c62 0xe0c36581db0736)) (q (w 0xb9c07f8115095a 0x1b44153857f0dc6 0x17042f681b10be2 0x4fe09f83bb00f6) (w 0x17b40d8863106ad 0x16921a0c13f00f6 0x16be36881db0736 0x1c2c15382df191d))) (q (q (w 0xb423f86cb0626 0x15fc37183410b5e 0x1ec2e086d1054e 0x4fc44183e70776) (w 0xc6c4938ae8827f 0x12d426183450e96 0x135c26e8b9105be 0xf436582c70e0a)) (q (w 0x342d2847d0712 0xa9c2bf86e303b6 0x17bc2f685d50da2 0xed403d85c10746) (w 0x6dc2d24341827e 0xb41ce847f109a 0xa9c2bf86e30682 0x4fc44183bb0da2))))))) (q (q (q (q (q (q (w 0x1ffc27d8714805b 0x3e40dbc6cb0df2 0x6da1a0c2a708fe 0xe0c00680fb08fa) (w 0x166c25082c70682 0x1b8c09f802d0c2e 0x17c436882a70afe 0xeec03d85ed0362)) (q (w 0xa442b402d876a 0x17c42f78864827f 0x1ec2f885d5027e 0x149c67c402d805a) (w 0x7dc79441b7827a 0xa9c371822f1c9a 0xb403d85ed0362 0x135e3838a9c8683))) (q (q (w 0x137638583ed0cd1 0x334a2cdc6e31ced 0x130a2d7c6d103ae 0x337438545c18a56) (w 0x1b2c261831509c6 0x138e23f8aa31d66 0x1d8e19c833b0681 0x15fc371811509c5)) (q (w 0x1ec2f786d1054e 0x14ac3a844e3805a 0x16fc0fd83590e72 0xd041af87071102) (w 0x17c42f782a70dc6 0xd0603d85ed0362 0x1ffc1accde3152d 0x1ec2f8831b0ec6)))) (q (q (q (w 0x174c62682e68b7f 0x1cfc1a081fb10ce 0x16fc16381db03ae 0x1b44153857f0dc6) (w 0x215c271802d0bda 0x1ec2ea80290be2 0x175401488570236 0x3b32271c07b0be2)) (q (w 0x1d8e27d85bf8662 0x1b2c2d784711491 0xd0432e87350eda 0xd144a38867013e) (w 0x7ec2e982e70c72 0x215c3b187ff186a 0xa9c2bf86e30052 0x17c401685d50da2))) (q (q (w 0xb627180df00f6 0xb4014811b10ad 0xb603d85f10baa 0x27e07c80fb0e7d) (w 0x17c42f7802d10c9 0xd8459e402d80f6 0x7ec54c82f880f7 0xb9a1a0ccc5005a)) (q (w 0x1cfa173c6cb0e6a 0x294c11743418682 0x17c41e38e1f039a 0xeec26044e38dc6) (w 0x120c03d82e68b5f 0x1b343a285ef0686 0x7ec2bf86e30b5e 0x1cfc1a0805d0776))))) (q (q (q (q (w 0x3ad46408c2e80f7 0xeec03d84be8b5f 0x219203dc73f0682 0x1d5c43e43419856) (w 0xb42d782f88e6b 0x11cc627884e8b5f 0x21bc50b88ba8eaf 0x1b342f789050eae)) (q (w 0x16bc1c4802d05f2 0x1ee39f83bb00f6 0xab42cf81cd1c11 0x1b8c27182e7081e) (w 0xb9e69d85f10afe 0x120c17386b5191d 0x6c41dd805d00f6 0x1ee39f801303f6))) (q (q (w 0xb9e54082290e15 0x25346aa8b9912a9 0x109c263897a89c7 0x1c94391825d0ce6) (w 0x271c2008b4306de 0x16be19589690df6 0x1c5c2a3840112f1 0x1c6426386fb12d2)) (q (w 0x251c48184270df6 0x1afc3838e088a8f 0x2b442fa881c909b 0x17844fd483b9076) (w 0x20ea441c2150bce 0x20ee10a88450e3a 0x23c64138a0d1269 0x13c478e845b07ad)))) (q (q (q (w 0x34bc61e849308ee 0x1f4447883ad1296 0x1eac1f087990f66 0x173461c857b1692) (w 0x11a474147d1871e 0x1fa400c84e7124f 0x14ac69787630926 0x5424984f11066)) (q (w 0x85442280110016 0x14ac5bc87e89283 0x20cc0c9819d09ce 0xc6c66483711452) (w 0x3cc41086d1058e 0x6e400a894101be 0x21140da80110016 0x220c41d87d1106e))) (q (q (w 0x1c74414883f042a 0x1b443fe82c69283 0x37c07984891042 0xe240dd81b50372) (w 0x208430b861c8373 0x6ec0da8a131442 0x18760d48b788377 0x13c441987fd8a56)) (q (w 0x1fa400c81bb09ce 0xe240dc8d2f0ec6 0x2114008800b002a 0x220c41d87d1106e) (w 0x1c74414883f042a 0x3ac412e892c8033 0x2c1c58e8e330916 0x130c692819f09e2)))))) (q (q (q (q (q (w 0x25043a387331066 0xd14374883b0032 0x854422883f1052 0x6636e871d1106) (w 0x220c00c8029105d 0x4841b840198e3a 0x15342758cc68373 0xb520ddcd050a96)) (q (w 0x30f210ac2d31292 0x1de43a9807908ee 0x153603280670eea 0x1d623b1cd270925) (w 0x1f466cd80e501e2 0x1be434f8c590e81 0x22a422789369053 0x20ee7758d02905f))) (q (q (w 0x20fe6958b2f1ac1 0xcbc1b782390e2d 0x26941fd8cea908b 0x99449e43fd87fa) (w 0x6324a0c903125b 0x2b440d849498276 0x25e63a18f0692ef 0x2baa4fdc1a71ca1)) (q (w 0x11f41f54a0d8bda 0x29263668ec087d7 0x2e4219bc53b066d 0x179c60b4a538dca) (w 0x2a8e3708efe953b 0x2e9226bc6bf09ad 0x68c56b4ad18c12 0x2b862bf8edc95af)))) (q (q (q (w 0x3b0a574c5e31445 0xe3c4304aeb874a 0x2cf60718e4490c3 0x1225bccb471d4d) (w 0x2dd40df40498bb2 0x182c504888c837f 0x27647474a098c1a 0x37224ecc0290baa)) (q (w 0xcac1c484891aee 0x208c68d8a7e96eb 0x3fc72586aa9723 0x1bec4a38cb7068a) (w 0xdfc6bc4ba588e6 0x1bec5d282250c16 0x11cc24c851919ee 0x341c18d6c86ff))) (q (q (w 0x2cce59980170026 0x305e3a387051cb9 0x2bc260dc7590b19 0xcbc1404c2986be) (w 0x30a636f8c288503 0x172a615c01906bd 0x1b6c35f89d104ce 0x2ccc2f38b8a84cf)) (q (w 0x305c4d9845d08c6 0x1d1c38e85d50ca6 0xb8c39d42218442 0x149410b82011266) (w 0x1c00680350e0a 0x1a7422e8463073a 0xa443168db9039a 0x87c1108c211c6a))))) (q (q (q (q (w 0x30a2110c7470baa 0x1d1c38e88830a66 0x2742171c0290442 0x29439e8e291c42) (w 0x1c74441865307e2 0x17846d749338e8e 0x220c6e0873c9667 0x88429987470e3a)) (q (w 0x17844074c4d8052 0x1c744418dc0989f 0x313a62cc0290442 0x31bc27f895101ea) (w 0x6f40e88e370286 0xb8c71c8e351842 0x1964599865b045e 0x2bc435d8933189a))) (q (q (w 0x220c299822118b2 0x50e3a380290e3a 0xd4342800716fd 0x50c5de859f073a) (w 0x316457886ad0d72 0x1d1c38e88830baa 0x24cc71a8c2105c6 0x196c01482210a66)) (q (w 0x13042b64143989a 0x118c24a86e90cb7 0x1a1629981430e8e 0x74471b80f512a1) (w 0x103462785a1037a 0x50c31586850a02 0x24cc6108e351c72 0x175411082e30a66)))) (q (q (q (w 0x1c03d40f58052 0x15fc6628581001e 0x27620a1c3e707c6 0x332c1de8e4311ea) (w 0x3d4374834118a6 0xb8e01485e90052 0x390c14d8cdb0b4d 0xc2c70482310676)) (q (w 0x6940b3816f0636 0x37c24584fb1cde 0x220c2ea8473128a 0x160c37483410e3a) (w 0xc6658c530afe 0x103401480f51c82 0x50c17183890822 0x1ba41a08c531996))) (q (q (w 0x125401485d501ea 0x390c4c983bc8287 0x314c3748341066a 0x1262171c4fb1996) (w 0x3902185ccc50746 0x314c665830b0fce 0x3d437484730682 0x6a4237430b8052)) (q (w 0x35f439885710cb6 0x130427f89870d6a 0x10dc0038013073a 0x7cc69d858100ba) (w 0x2592206c57f198a 0x196e4d5801300b2 0xa6407d86d11b59 0x2604168873f1c86)))))))) (q (q (q (q (q (q (w 0x172c0c481e10272 0x196c32e84390772 0xd146e08363039a 0x32dc07f81a50b8a) (w 0x390436d857f0746 0x11cc1718e6f081a 0x332c0a1830b0a16 0x1c74441834118a6)) (q (w 0x3d437484950baa 0x3439f465b8052 0x1cc609e81390d0b 0x1b4447ac09f1b59) (w 0x26041688e430532 0x734398818b068a 0x220c2ea89f71c12 0x15fc37483410e3a))) (q (q (w 0x23d2499cccb18a6 0xa6c72186d103a2 0x314c37483410532 0x69407f893291eb) (w 0x7bc32e88f505aa 0x173c65c81e103ea 0x39bc2068e410cb6 0x50c185850b05c6)) (q (w 0x314c665857f0db6 0x1c7444180f50682 0x175423986e9092a 0x4cc19640f58052) (w 0x1e9c3b8879b1b36 0xb4435583510afa 0x7bc60e88f51976 0x160c0d8847303c2)))) (q (q (q (w 0xc73786fb0b52 0xd0424a85811c82 0x314c2bf85d50dd2 0x1aaa099c0291996) (w 0x37aa0a1ccbb1af2 0x87c36883bd03a2 0x50c14d88f51c86 0x390409989150a2e)) (q (w 0x175424a85810006 0x15fc2c183410362 0x39bc66585a918a6 0x1bec11286e905c6) (w 0x4ce23980291a42 0x1b441de81d11bd9 0x45c48c42e38afe 0x50c14c829b1c82))) (q (q (w 0x145c1718e4318a2 0x4cc00381f5122a 0x16a437d82251a42 0x314c6658e690b06) (w 0x175423986e90682 0x18e45d241178052 0x331469d86e30746 0x36540d589448267)) (q (w 0x145c0998a0907c2 0x11cc48a82251a42 0x1a9c35180290baa 0x7d40218c51053e) (w 0xa42ea800705c6 0xe8c31c837e8617 0x16a46628d3b0dc6 0x145c3cd432d8b06))))) (q (q (q (q (w 0x1aac2be8d21122a 0xc44686fb044a 0x1ba42c5830b065a 0x16a401485d508e6) (w 0x522185c1f50b06 0x16a407a830b01e6 0x36544a589448293 0x15f409988690546)) (q (w 0x145c3cd814307c2 0x1bec11289151a42 0x52443b887f10d6 0x175423981f505c6) (w 0x1c2d480f50052 0x37ca099c5830086 0x145c138414990be 0x894021814909da))) (q (q (w 0x31242398d210df6 0x217c6ca41498266 0x13b40a182a304e3 0x31240a48945091a) (w 0x8942c180430b52 0x11cc0998d210df6 0x2144016884e8293 0x50c14f827085c7)) (q (w 0x2514246837909da 0x8942c180430b52 0xb8c2398d210df6 0xad45a183e084e3) (w 0x1ea432686ab0a2e 0x9c462881ab0faa 0x894690814905c6 0x45c33684730df6)))) (q (q (q (w 0x160c02185a901ea 0x3d409988670266 0xd142d78af88267 0x38a42d4859b05d2) (w 0x3c44a24149913e 0x250c1518d950eb2 0x1eac0a182990292 0x16a42f388db113e)) (q (w 0x348437d82250086 0x175423989150a2e 0x3d445c8e2903ea 0x3652099c1330052) (w 0x13b465b81430196 0x11cc4a2848d078a 0x32e01485e7044a 0x1f541f085170c99))) (q (q (w 0x50c4a580ca8287 0x34842f388db113e 0x22e437d822508e6 0x45c33685a90052) (w 0x41c65b414981ea 0x5260a482718756 0xa8e42f85811119 0x1bec4a283790195)) (q (w 0x50a065c4731a42 0xb8c2c080031296 0x125415180cb01e6 0xa42bf85a90baa) (w 0x1bec11284731a42 0x19b401485d5158a 0x52409980f5022e 0x39460d42a384e2)))))) (q (q (q (q (q (w 0x37341d283c501e2 0x219c2c08895149e 0x125415188f7116e 0x3d401485d508e6) (w 0x9c40a4857f0266 0x50e69181428267 0x50c091894b0195 0x239437d82251146)) (q (w 0x4cc73884731a42 0x45c33680290bc2 0x41c065414381ea 0xba471b80f30b5a) (w 0x178447281431c72 0xa40998e711842 0x131c38c40cb81ea 0x4144a540f58dfa))) (q (q (w 0x319a099c12f025a 0x19c0328b0f16e6 0x67c3d583e10266 0x36420a1c4ef09d2) (w 0x19c03287611296 0x8cc2c841498266 0x3c08a8e8c844b 0xee450642718dca)) (q (w 0x1b542bf8a490026 0xad62fc8c948547 0x222a171c5ab149d 0x132c49b430b8dca) (w 0x10fc13a8664865b 0xd0608c83b7031e 0xde622f85290add 0x1adc1f18ca307a1)))) (q (q (q (w 0x1084473437f8d82 0x107c20e893c8773 0xab46db822e87a3 0x394c0c6440d8d8e) (w 0x107e53d813902ca 0xa5e1118229052d 0x97e12f82650b71 0x15d2274c3a1082d)) (q (w 0x101c2ba457d866e 0x3c7478745818ae2 0x11dc5a487ab06fa 0x3a4c745458b88ea) (w 0x16ae2ff8c948b23 0x2742326c19d147d 0x1b1463f465b8cbe 0x26ac13946659926))) (q (q (w 0x31c1818b1a8ee3 0x1dd43ae87530542 0x2dbc013823d0726 0x1392063c57b07b2) (w 0x140a181c13d09fe 0x1e9e0b5818909a6 0x9d44d5805d09bd 0x26e54084370136)) (q (w 0x2f7c1f180071245 0x27aa13ac57f04e6 0x2b3226fc705027a 0x1cea3d4c7430ca6) (w 0x29fa473c7050a72 0x30bc2cf8411039a 0x23d62bf86cd1722 0x123423a84771b29))))) (q (q (q (q (w 0x3a46c849158926 0x2f5427a871481d3 0xc845ca883f12aa 0xb2400186fb128e) (w 0x8d41a68961165e 0x20fe0cf8e8912d6 0x1ec2499c5d916dd 0x2fca4a2c4ed09f2)) (q (w 0x11245fc49659296 0x365c288850d07c2 0x94c20a86369327 0x18943c88d7e84a7) (w 0x11b623687d4882b 0x1d323c8c3c11541 0x1bec65446238c46 0x21fc3eac6390e9b))) (q (q (w 0x12741d18db100e6 0x2766434810903c2 0x264a4f5c27f1a49 0x67c0b488130852) (w 0x282643b886b13d6 0x42409680471385 0x28fe2d488a09387 0x1e2c3c083a903d1)) (q (w 0x270c0b4837304fe 0x2c84197886910ee 0x42416b88690212 0x183a0f4c37110d2) (w 0x1bec16b8dcb17c6 0x7d454c88728f03 0x12741d188a10bca 0x42443b820d08e6)))) (q (q (q (w 0x1362450c84f10d2 0x7344248ced0412 0x2bdc14780831676 0x21cc43a857f1bd2) (w 0x17542f285df0dde 0x1d142998c7d1e22 0x136624a88210da6 0x21fc3c084730245)) (q (w 0xc6c190832f09b2 0x213c434810910ee 0x1f8c0c98a0910e2 0x7a40ca8801033a) (w 0x15fc30288488247 0x83424a85df10ea 0x4240918b4510e6 0x2284434884f10ee))) (q (q (w 0x7341288c2c8247 0x2bdc377887310ea 0x31f466c85e50bbe 0x1b4c3a2853309b2) (w 0x8342ea812310fe 0x21c442788771042 0x6743f181931412 0x29e40f481951002)) (w 0x1b344828efa8247 0x1e98bfa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,140200551669881),(15,262463237892195274617109348374),(20,8121024599),(21,270245117183557637),(22,127008962437301),(23,7674638256168252850309),(25,92370050818182),(27,98967322140813),(32,59244043621148172366184581),(36,4464575992131244785671),(37,1040433780048076967),(39,32039153918684608174850087),(43,631418941572030871145016434838),(56,11275468937),(57,1071984270166769830),(59,62126098341920),(60,222655533981702),(61,42374010715946587046437488984683856004),(64,62871706577752443080212613),(69,12819243040),(71,918838238302544004),(77,42207978933217037973738369961749438624),(79,1080963426908545158),(80,4685981958661636407358),(82,9445881521099398504670),(85,50581561843748),(98,92915846938711),(99,144297005627761386033050434917945397387270),(100,1270064574820999191),(101,15100485719),(102,8523726907),(107,6936696433976968110220),(109,9076897086833354563739),(115,1787965339506745350),(116,122406174453914507237548038),(122,6376087612),(133,16644489269),(134,15033876533),(135,25994340335139282386731012),(139,139654083846231),(145,9187289258768529342516),(152,72845344589573134576918664),(153,1842008535169499144),(159,117659019452520),(160,9224371956933029240979),(161,3911146643922805604407),(162,2147647505),(164,224854557515808),(167,9445881516150522241214),(172,77379554463065167384281233),(180,4161232928),(185,7674638251220450508936),(187,68007870329103000978653317),(203,53332488618013),(204,6509797393),(205,53330475188253),(213,1842008535035191302),(214,9076798001593970114583),(215,2555860942180513008015369606545454),(216,1966243),(217,1108013067185864867),(219,8302021207809422663822),(220,34088887181333),(221,262472608247911428357827690528),(223,38386863166017186210267197),(224,4563894325),(225,1315079681447600132),(226,925773),(227,1315106069726666756),(229,8560068465856640852101),(236,8707908163811694452869),(238,810742502202318980),(239,40546078726349731936860903593536077972),(243,32038674285319895036256262),(244,616563358869300024076214460468),(254,609138438975003871658447847592),(255,163425616602537183589726994436),(256,1035927981531652230),(259,5838921781),(262,761166618121920564),(266,10847144912743133528070),(268,4095641094161963606038),(269,314467903286734918135356833836),(270,1806001728584532012),(272,9408924968808736563305),(274,3984965149814423953453),(275,69826572156983),(277,1819524075560099884),(278,314468810091802611547632033836),(279,102266259734690),(292,4949474988141426546028659145416852),(293,29140078297108),(295,1040457422433755271),(297,15906668685),(303,468430990793498671),(305,8188108845),(307,631425288912419899384035377314),(309,594274089346039146732810502280),(312,69521425950599287018021011),(313,628947897750361596845895565510),(314,42207978943120860556392324711497253032),(315,1153058409308528856),(320,368657),(326,8892168410377017901201),(331,131953946140840),(337,75264524642111616764641415),(338,1315106070464995332),(346,9187577559522956026071),(348,1819512527668027438),(350,37386952409108),(358,572019281995743291),(369,3874280174074884186151),(370,105014636109975),(371,9372076524908358353095),(378,121510062096436),(381,9076770979996205965462),(383,508966138500743185),(385,9224385468831423414429),(386,6752319077325906935860),(389,1112515566226948150),(394,9076897086833086128283),(395,9261238420729274294334),(399,2292174748450272631196984434417670),(402,9371756690709531779124),(406,262472306053440095837630251028),(410,434205),(411,9445881502405955821775),(415,12685050012),(416,42207857213995476752897974104795234439),(417,9408961004756541432034),(426,38085074311363111413989420),(427,105015642783906),(428,92369446207517),(431,1148522920622260386),(434,1144045709810942134),(443,80273342496835),(444,68010194893611054184792209),(446,3911083585281550499844),(447,9261301474976778084557),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(454,4990022473165680848059291466006631),(457,88255422209552704338296836),(459,1819524076030214197),(462,13691822212),(463,1026940575633998021),(464,15302434948),(471,262474421489161483201370275844),(472,56630687752199),(473,12027736550504854511622),(476,8523472967),(478,1040457421158785193),(479,1144031961552568375),(480,126457663250566),(483,9003051565391419875492),(484,277331515939669825596911108140),(487,77380661380308926557970608),(488,8523489359),(492,468430992873914404),(493,6510231620),(496,15053020595190753755202),(498,80273342496881),(500,62126568210477),(501,9076811514592278274183),(503,66528037625957),(504,77077913371531361771659426),(505,65894242622850078675615876),(510,69825968316486),(511,13429734148748914237484),(513,9887945740058838016004),(518,604187585401330398467301122210),(520,1613965),(522,572014334059495469),(527,549698878387692531539994853516),(530,2150158270771006118243477641109550),(532,1842030525603495980),(533,10810269458237556883522),(536,1474589),(537,7637744768020833730696),(548,123314603042287727034376258),(552,1130522268155822230),(566,13540410107939457957927),(573,69822218401793570960498740),(577,119861130453138),(579,9187550532977523703905),(584,83016819294246),(587,4990047236500343779694526687797298),(589,136901277696052),(592,131957301805245),(594,77078245444445487419154622),(599,72846562322414615743881385),(601,999917878962077846),(604,3557179421),(612,6509723656),(613,6376087572),(615,75566055071188231870718099),(616,53330475081745),(619,77078282306397989200248994),(622,9372076524908358090926),(623,5172623587974540044272982874652829),(624,5071206585475893846501901630660791),(625,172882219932039913293757317620363153563692),(628,71335036063467013852463236),(642,15034196124),(644,11275567197),(656,311992929939422362203222278210),(673,74357940935341591244529842),(675,38387527320874627260465212),(678,161085232005129),(684,6778486837),(689,5192928283521619269478271419842612),(693,827445),(702,633902377437149884406499500192),(704,9445746397715736666272),(706,11275567165),(708,454917993693224980),(709,2150192940648704214791291052507140),(710,14610298733023677939778),(712,609140554521360683072675791054),(717,1040435979809603719),(720,1062977070777794724),(723,247607957346947703477347983366),(725,9187577559522687508649),(726,5838651412),(727,572013232198762549),(733,1148554810352263394),(735,6174253076),(736,1148554259388375255),(738,8301953676907440742550),(742,6980149325),(744,57181383303245),(750,8855473082259047522356),(775,32040297616812779986280454),(776,554003234286264358),(777,53331481591825),(778,468430992672546863),(781,1148550411231920273),(782,77077913344508114605678737),(785,8188108877),(788,13429734148748914294828),(793,131957302001868),(794,131957301805228),(795,130307430383788),(806,69826572115985),(807,9445746396616225054880),(808,311994441502579288907440308268),(813,9408970012505484394658),(816,8892375604550803300525),(818,616564265785066216123553464455),(819,1080995317645164718),(820,1144046262788145326),(821,1144045712428294318),(823,67103315912816914985099409),(826,9445881507354093682848),(834,8855419053362740609158),(835,76775645023141753464930473),(836,4949502224636011730343805072965789),(837,6509994006),(838,77380661402831873436385442),(839,8187953229),(840,9150598491985956544632),(883,53332152868917),(886,77380439947313652381941812),(901,139654822838458),(903,56630687809591),(917,141304090321071),(918,77682892848727232232439986),(920,8855365009064546492550),(922,1117010367412502580),(926,1153061708313116862),(927,131951194325124),(934,8523726903),(937,1751936540138848260),(938,810733701343887412),(939,98967321501764),(940,1787965337157812228),(941,9445881507354093748381),(942,1751958533056086060),(943,1823994134176776196),(944,1842008532686258180),(945,3911124117678197342214),(947,279253416822448149),(948,3186971),(949,3219739),(950,119860593524904),(952,5152341178370962201361577009594502),(953,3350811),(955,3252517),(957,3350821),(958,3186983),(961,6509740040),(962,3350823),(963,1769972931565568044),(964,815249950523097250),(965,1783483730447679532),(966,14352044320389790793794),(967,1819512527466643500),(968,609136020865056176677292982406),(969,33853833920188962826453008),(972,14499618272979467206722),(973,14942340130748496445506),(974,3959873568),(975,57180980633668),(977,3252551),(979,4543764887579419797257315358457996),(980,77078208564476386293039201),(981,14610298737421724516418),(982,745540),(983,3318111),(984,2271892347914856037619194541916176),(986,80273342496875),(989,92368775725188),(990,1026900988382969956),(992,1143994578694602878),(993,8560329705974398378119),(994,963850593599782998),(1000,3911128621277153239046),(1001,819735405523927094),(1002,16040058935),(1003,1035908187637710950),(1004,1008886589873487968),(1005,810728206269186100),(1007,9076798003793396162710),(1011,6308945975),(1012,657604719426961424),(1018,108308875436111),(1022,77077913344507014758506641),(1027,3837377668281373466660),(1033,7583809581),(1037,6510051376),(1039,32040076422542923026513986),(1041,16108069005),(1043,544992186539229222),(1044,631423777164660360175984369734),(1045,2150098844208105591415719610859524),(1046,544996034964398118),(1047,18777495633400469678147806670021476400),(1048,544992186538844167),(1050,9408961006405741690977),(1052,9408924972110828724393),(1053,609134509375722246812889915525),(1054,1121531012490911894),(1055,572015433638223927),(1056,180241),(1057,9224493560170953719986),(1058,8187789357),(1059,1040449722765156487),(1060,75264155684703894810968198),(1061,15053034108739421585474),(1062,77078282310919730769502370),(1066,1117012568181407864),(1072,57181383393316),(1078,8560329705973257527462),(1084,968372886065676340),(1088,7932955736241568268438),(1089,89618654371945),(1095,495453140528062471),(1100,32989040254996),(1102,7584129041),(1106,8855473082259450224692),(1107,3691421725),(1108,508963938873499696),(1109,139653278580805),(1110,7583809553),(1112,8855464076159304409142),(1114,1116972980930379896),(1116,1144039658134380649),(1121,8412530535465772695652),(1128,999453),(1134,77380661420849020725223623),(1139,1153061708849963198),(1144,7423673912400549873440004898406470),(1146,338961118999219282650166158327420095275156),(1148,981897982156128310),(1152,572019281996005463),(1153,8523595838),(1154,9408961008055076266200),(1155,7248511044),(1156,139654688333950),(1157,4564057206446336809721012212007047),(1158,77379554481079015601078406),(1159,4026982453),(1160,972895730301067359),(1161,3837386676579804168214),(1162,477432143270805510),(1163,7564052382712138514580),(1164,628946084029577244384978870422),(1165,1071984270166614182),(1166,47832447057940),(1167,572024230469492798),(1168,1153061708313116883),(1169,73753330478608783041462404),(1170,56825896815999337094086801),(1171,77380144799411771899355281),(1172,14832058476),(1173,34088551882774),(1174,69825297113135),(1175,9408839395470833500310),(1176,6936791011218812985484),(1177,544994935452770372),(1178,495453140528439366),(1179,262472306053458114634320543810),(1180,77380661380308377741394082),(1181,63475284052849770200481939),(1182,8523726942),(1183,572019281996062790),(1184,8523595823),(1185,1026920778719633462),(1186,277330608876338710703568863248),(1187,8523726910),(1188,8191210155471317213326),(1189,224854557237254),(1190,8523595831),(1191,827469),(1192,30240126828564),(1193,57179302330373),(1194,262470492037476332793191841836),(1195,73753035317191154129739940),(1196,572019281996005438),(1197,105015844151461),(1198,8781695141206178586793),(1199,7248248861),(1200,69825498669118),(1201,4563820564),(1202,30830781591473530024927238),(1203,62129185718325),(1204,8523579452),(1205,69822679744544),(1206,69822679760934),(1207,1099005867796832419),(1208,29140413874205),(1209,45633759518740),(1210,62128917299232),(1211,127558852305022),(1212,1148554810352263384),(1213,2271904730338006202848682145497134),(1214,549501284328996941),(1215,69825297047590),(1216,34088551882790),(1217,69825498636309),(1218,17614360195764021198591594200123359236),(1219,73753330478608783041462468),(1220,32989040255012),(1221,144297005627761392682585259239464449220640),(1222,12684574828),(1223,572019282062991408),(1224,6778749010),(1225,123314603042287726832926752),(1226,69822679785510),(1227,468430989786751023),(1228,9187514495383337353363),(1229,76774980719648480066453646),(1230,62129387118612),(1231,34088551882759),(1232,15905800284),(1233,75566866777478066511241399),(1234,8523710556),(1235,91817744195634),(1236,6510329948),(1237,117661570228358),(1238,125356405727284),(1239,1080989267109191734),(1240,393245),(1241,9445818464106941382829),(1242,3557179412),(1243,3691421716),(1244,450613),(1245,6510067772),(1246,62128917282848),(1247,7584096348),(1248,633898146676441616215547707565),(1250,6510067765),(1251,8188166197),(1252,77380144857964065150599372),(1253,67077793030189),(1254,74357719601440902302056625),(1255,136904231526496),(1256,1148555905367113890),(1257,3557163040),(1258,51682885550135),(1259,8188207149),(1260,40047699464031948774992718790811615271),(1261,7674732831760427630725),(1262,9445854496202495418584),(1263,7248584796),(1264,30240126844950),(1265,10133700616),(1266,6778748948),(1267,9408924972660719100111),(1268,12080873493),(1269,62128917037103),(1270,73753035317191151377662044),(1271,9999974468),(1272,6778789941),(1273,9187541525778134745284),(1274,314473646348514929019759984672),(1275,9408839379524223475862),(1276,136903560437846),(1277,1013423728363749521),(1278,67077793423452),(1279,13221331036),(1280,9003056068993060470876),(1281,8892402627796626964589),(1282,8892402627794478932049),(1283,125356539945014),(1284,6641336826625484374068),(1285,1080956276055965728),(1286,9076883578784258318534),(1287,6510313489),(1288,553977392339886100),(1289,753717),(1290,12080971868),(1291,794677),(1292,42374193289820367553351776662853156896),(1293,109408991092816),(1294,7584096288),(1295,925793),(1296,7248510996),(1297,62129387118652),(1298,851279847053607069),(1299,6174695484),(1300,6174572604),(1301,1080962873125732404),(1302,8187772957),(1303,1148538865957093533),(1304,73753035317191154129543332),(1305,8187715613),(1306,3557179428),(1307,6510313552),(1308,98531291680774055686422596),(1309,468418346275315733),(1310,8707908163809546305556),(1311,810704563614572596),(1312,794718),(1313,9224227824150620029085),(1314,11275468809),(1315,92368640671764),(1316,9187564042126802657476),(1317,69825297104947),(1318,6510231629),(1319,47834259308599),(1320,6510272565),(1321,968378385771675814),(1322,69826572492892),(1323,5839044663),(1324,122602056810528),(1325,14942159954874275610630),(1326,9187550532977523581025),(1327,47832447205414),(1328,136901345738806),(1329,391851654179504150),(1330,314468810017979606455774847022),(1331,8892375605650314944687),(1332,30240126795781),(1333,7583793169),(1334,62870636653085369849487502),(1335,50581561843732),(1336,72845455256526777146785932),(1337,1144031964371361887),(1338,1148553160883421371),(1339,161085299392611),(1340,136901480054836),(1341,999887088206897294),(1342,9999974482),(1343,66497561681378247422673036),(1344,1144046262788087982),(1345,6174761020),(1346,712733),(1347,5838905373),(1348,9445818464106941358256),(1349,4990007616071193459708759317930036),(1350,4685941425714160517175),(1351,100066027552789),(1352,1085494519158989007),(1353,8892267488468502978696),(1354,14905478176593353826336),(1355,4026769428),(1356,1121523316177813670),(1357,66497856833787026402869393),(1358,66527232049160),(1359,8523409190731657134287),(1360,9076811514592278274246),(1361,8523395679932774629508),(1362,9445881521099733999806),(1363,9003042556540749717573),(1364,8523317277),(1365,314470321470415540720478142508),(1366,4563836957),(1367,572019281995628561),(1368,544997684097597508),(1369,745532),(1370,4990069519723467428909853051265186),(1371,9445746394417134698656),(1372,77380144799408473029337248),(1373,77379554463061318959366301),(1374,77379554476576516559077533),(1375,67077793423420),(1376,508963939276062756),(1377,74357498236005660521848887),(1378,1044962115666501687),(1379,1080981565830127687),(1380,56630687973398),(1381,1148518522240155671),(1383,62129386848273),(1384,33854018585804027250196524),(1385,9408852906269715513494),(1386,123157382692885),(1387,67102135271651103778979985),(1388,12080873533),(1389,4058752127208975163439),(1390,14647012043646870560774),(1391,5172633493307947764658478781366320),(1392,616566683636723464728281989286),(1393,544997684566949905),(1394,72846082459336082153635976),(1395,5172633490890096238072543470485671),(1396,66528037609532),(1397,53332153065494),(1398,604184865318429917036764512392),(1399,100066027610166),(1400,633902378211998707192077582498),(1401,126454307012669),(1402,9261364533069014925476),(1403,77380661402821424854696098),(1404,1026919679208005684),(1405,69827176136751),(1406,5838733319),(1407,7583670304),(1408,131400163344446),(1409,604171565363247440832281976853),(1410,6493974569610130817105),(1411,468427692862636064),(1412,77078245444448234050519202),(1413,6778748957),(1414,37387422310420),(1415,1787965339640979460),(1416,9408654724793481052317),(1417,62129588469808),(1418,118209647976595),(1419,3173137251242355195924),(1420,9445746397716005126301),(1421,4161200147),(1422,6510305348),(1423,69825498669088),(1424,391851654649405462),(1425,8191210140627239051399),(1426,69823015346208),(1427,60480052568151),(1428,1080933736537448515),(1429,77078245489489180878422206),(1430,8892267485169766768773),(1431,69822679752751),(1432,9076798002144061571095),(1434,1819512527802261548),(1435,4949482416688577983917176231100496),(1436,8191322747111268819079),(1438,3557064723),(1439,663629),(1440,1148555359906676919),(1441,876604),(1442,69826572492860),(1443,876636),(1444,468430992672677956),(1445,53881573171255),(1446,753723),(1447,9408965508355497582782),(1448,1117010915222388856),(1449,69827176046639),(1450,125356405981205),(1451,74962403673991226116571284),(1452,7564052382712339865754),(1453,30239858483222),(1454,884795),(1455,15053020599040051101762),(1456,53332488609824),(1457,454892702778163205),(1458,88859885128367218314625047),(1459,468430992873742368),(1460,3911164657771558993940),(1461,468430992672809039),(1462,77077913376038260135559344),(1464,468429892825489444),(1466,1044961012262281237),(1467,53332622934095),(1468,217709476692000),(1469,596757225156310956348273868950),(1470,572024229395554336),(1472,8523309088),(1473,486445941139210300),(1474,108312969494662),(1475,3837377682025805750308),(1476,32439284416550),(1477,1026940575633997924),(1478,77380144799411771899764896),(1479,77380403053828803833544849),(1480,72544293924459573616550036),(1481,972895727079120967),(1482,572024229395554366),(1483,7181500517),(1484,7248535643),(1485,8892262985418631422092),(1486,1085494518219399313),(1487,1116993323036344440),(1488,2271899778577775274351287710793772),(1489,2271899778577775274351287710793789),(1491,34156176145638401780121606),(1492,1148555359436914863),(1493,69822209974304),(1494,70126220933327874010955926),(1495,981902380337037398),(1496,9408947493957323702462),(1497,6174761028),(1498,57181383213061),(1499,56628540227631),(1500,92368641335345),(1501,633902378211985201893505482950),(1502,1112516666678870180),(1503,5192928282312693409316950403989661),(1504,8188076061),(1505,122408425186410819356295234),(1506,1769950940997263366),(1507,77078245480472634096861318),(1508,6510329888),(1509,3837377684226439749664),(1510,53332622442513),(1511,884827),(1512,6644531220),(1513,9076798001593969074199),(1515,508963939276259396),(1516,7584129121),(1517,7248552027),(1518,1324087980348203017),(1519,609136625549358428175966994566),(1520,633902378359595187678180262094),(1521,69826572509246),(1522,69823657410009289765077124),(1523,5192928282312693481398185753854097),(1524,53332488675383),(1525,66498484090639526938181777),(1526,9408961008055680303320),(1527,62129387118645),(1528,1144046262788169902),(1530,7248248891),(1531,125351036895284),(1533,8264961069979492081717),(1534,57181383442509),(1535,1787957642321502212),(1536,1026900988382969925),(1537,77077913394052657503928489),(1538,15905554492),(1539,1148538315999994054),(1540,572024229798355023),(1541,6778748933),(1542,1076485112491466790),(1543,131407076188294),(1544,508967238012543024),(1545,4169450606598088532001),(1546,508963939276062773),(1547,1148550411634614491),(1548,8892375604549394137252),(1549,262468074185801074735138783236),(1551,62129319985231),(1552,126455112474729),(1553,756687760325156996),(1554,1080990365681393769),(1555,62870636653085369849487496),(1556,77380661380303427321823394),(1557,1148522920622260345),(1559,1121526065091354820),(1560,100616589467780),(1561,1040413),(1562,815243902068105350),(1563,1121527164602982497),(1564,827483),(1565,57181383442468),(1566,6778667028),(1567,53332421566496),(1568,62128917159968),(1569,6174384160),(1570,152464114761132892237933292391890264653832),(1571,131948576833633),(1573,125352446664771),(1576,548917),(1577,131956697145449),(1578,77380144857964063606808745),(1579,1946337300),(1581,69825498677327),(1582,1107986124787589149),(1583,2039875),(1584,69826572509278),(1585,794691),(1586,136354475212853),(1587,6509740052),(1588,9445854496203099398360),(1589,549493036112338997),(1590,1148555360644898999),(1591,9408852908469007302810),(1592,1153061708514443439),(1593,77380440041904638659330217),(1594,279808000370424893023302664236),(1595,628947897750361596845895303334),(1596,8302034753247350751377),(1597,1080943082923106385),(1601,1153061708514320574),(1602,123707139039253),(1603,7248191508),(1604,9445881507353825247377),(1605,9076798002144061571207),(1606,999917878962151559),(1607,1148518522240155798),(1608,69826572509239),(1609,75264192600716641195188359),(1610,9187577559523157352663),(1612,9445746397716005191837),(1613,47832447229984),(1614,633902378359608698477062373582),(1615,69825498636343),(1616,9224480056518695862323),(1617,1130525566757953671),(1618,4161241117),(1619,507933),(1620,69827176546359),(1621,77077913146324988097437841),(1622,8302034751047588880529),(1623,69822679760918),(1624,83021651173429),(1625,69824827285557),(1626,62129789796369),(1627,5839044630),(1630,122608365002807),(1631,9408924972660920205478),(1632,604186074354943536044875022504),(1633,59243416400319521383055493),(1636,6510116924),(1637,131956831363177),(1638,51682885484599),(1639,9408960997608910422173),(1640,136349911810069),(1642,50581092057133),(1643,131957436235919),(1646,9408852905719624155286),(1647,6912925718),(1648,4161011741),(1649,77380144799411770892746909),(1651,508963937866604583),(1652,8188035117),(1654,9003056068993060470933),(1655,1040455223477985427),(1656,4685981958661636546582),(1657,69826371133527),(1658,6510272532),(1660,8302034716959037333646),(1661,9371959419221404950654),(1662,2576128491667288936085707345477676),(1663,544991085618315332),(1664,4027015221),(1665,1013429776952729733),(1667,1315079681447600149),(1668,1080990362929848399),(1669,609133602681357510002217107588),(1670,1144014369366442037),(1671,549700692219197857197966205078),(1672,508967238012510256),(1673,1008926177124515936),(1674,13691822215),(1675,999917878961954963),(1676,1035941177348726927),(1677,8744747577974843482260),(1678,549710667369995814319500083332),(1679,4686022496006420889679),(1682,6510067760),(1684,119687567288493311217205314),(1686,8707908163812231250052),(1687,163857),(1688,7674566190327542120583),(1689,1819482839713095684),(1690,47832917008437),(1691,7305658333200229924999),(1692,9076870068535266394151),(1693,1071983720276615337),(1694,6912983127),(1695,1148550411634647206),(1696,73753182900152593737392292),(1697,9076870068535266394247),(1698,1130507972356915350),(1699,6778749015),(1700,2576168108166508387948204992708652),(1701,572019281996062768),(1702,3556950024),(1703,1117016417612955768),(1704,495453140528324659),(1705,1787965338097451026),(1706,572019282331631663),(1707,9445881521099398504638),(1708,70126220505415531538866198),(1709,51682885427238),(1710,13691822229),(1711,11879063614),(1713,9002826357370357186621),(1714,76774980796214072717869191),(1715,103912372101168),(1716,68010268698602297355378833),(1717,4990064567963310287404147288637574),(1718,1148550411634647238),(1719,47833453936695),(1720,9187491977934352736390),(1721,126457663250599),(1722,1787965339641053204),(1725,8191210148874247422097),(1726,9408695262138332397718),(1727,8523710524),(1728,6778707988),(1729,2150190453584585946954439795556356),(1730,126457663250575),(1731,69521425910060841983803542),(1732,6778667061),(1733,144296838723706290810587421937615167987716),(1734,69825901322327),(1735,262463237744594295481530769412),(1737,794704),(1738,3911115110478472429574),(1740,1842020080779714564),(1741,1783483732796751938),(1742,7248511027),(1743,1476558855),(1744,851279296895164548),(1745,54407786769205916978675764),(1746,32039855003058992589193222),(1747,69826572492853),(1748,311992929976338370547667230786),(1749,837764099563708551),(1751,1035947774888738918),(1752,9408924972108949561510),(1753,91812912316438),(1754,981897982156111924),(1755,9003096601389706879145),(1756,1085493417432424617),(1757,1085469776657326242),(1758,69826370789398),(1759,609136625549358428175966994583),(1760,140200551743650),(1761,100067638165525),(1762,6494042131851214160008),(1763,139648446742549),(1764,7248511029),(1765,572024230469156911),(1767,572019281996062807),(1768,123155772080149),(1769,119989724974421326877351959),(1770,56825896815999337094086789),(1771,136349106503713),(1772,136349106503689),(1773,74357830281905344559308966),(1774,9150620954450769625110),(1775,1117019159478853654),(1776,9150598490336890331256),(1777,11275567125),(1778,69825498636310),(1779,76774980719650129333895310),(1780,9408961000907847622825),(1781,604187283280763150675190579364),(1784,6778789975),(1786,5839028253),(1787,6510231572),(1788,1013431426018943123),(1789,6912925751),(1790,9408915964910768808070),(1791,32039965665502441817620524),(1792,5172633493308612027649046307143830),(1793,1085491219281780868),(1794,77380144857964063808102567),(1795,8855464099249048592480),(1796,631419546256495266526410383522),(1797,74962108724252676436459620),(1798,42540245369819033059736523455644205224),(1799,123155772080161),(1800,314473646016437503046470615084),(1801,67102135271651103980306574),(1802,9003096605238333579428),(1803,314468809833471633322033012780),(1804,4990064567963310287404147288637573),(1805,45085413138452),(1806,125355600568340),(1807,9408884439714383716527),(1809,1148554809681158351),(1810,77379554490089513927573649),(1811,1842034377115516977),(1812,125355600846953),(1813,9408852910117402280104),(1814,139650191917119),(1815,9408924976508338536616),(1816,1144039658134380631),(1817,6510190624),(1818,126459139006569),(1819,1035926878462746676),(1820,1035927977974374454),(1821,1026943868463816800),(1822,631419546256301607894142754978),(1823,8560329651539981877303),(1824,1080963974248079414),(1825,1080962874736451636),(1827,47830903455763),(1828,8302025743848468381841),(1831,69827176570927),(1833,105016045478050),(1834,136349911810081),(1835,3557031941),(1836,29139205857288),(1837,9261373541367915528358),(1839,3557007377),(1840,2150098842696874529921138170052612),(1841,1080967826297438376),(1842,16644374581),(1843,8117414157133615890445),(1845,9003056068993060839629),(1846,604187283280763150677002821838),(1848,1144040757646008425),(1849,8375677594009993519254),(1850,9445746397716005126289),(1852,56631157776391),(1853,279806487847933670800211755014),(1854,33249297426088228964261943),(1855,633902377990552206066352316566),(1856,876598),(1858,8188076092),(1859,876597),(1860,69825498415159),(1861,1103503968993730758),(1863,1044961020785106964),(1864,7248601189),(1866,74357719601440902302064791),(1867,609133602644441471966393925640),(1868,74962477438448973733290134),(1869,59380608065637),(1870,125355600609309),(1871,1035947775090065607),(1872,8302016732800855900305),(1873,572019281593229374),(1874,9408884439714182652111),(1876,64986515114355347831464098),(1877,604184865318429918686031954053),(1878,5192913424614001442187910292619424),(1879,3911124117678197047316),(1882,1121523316177797284),(1883,6715425560590380023860),(1885,1121495271785480244),(1886,9187577559523090243800),(1887,616566985794377865346520776836),(1890,139647641436193),(1891,72846562344935913623519401),(1892,5192928280801130306443336580513926),(1893,126457864577158),(1894,6174507028),(1895,1144032512986611838),(1896,1076479072627450006),(1897,3557064724),(1898,3984965149812410785837),(1899,8121098327),(1900,67626206666772),(1901,7315234848),(1903,819735405523927093),(1904,3691249671),(1905,491549),(1906,29),(1907,8560329707622524969126),(1908,1148536114761842854),(1909,9076811514592278274198),(1910,75264524615086170844102863),(1911,557138307605708095968894828676),(1912,572010485164728352),(1913,7674638256168252833927),(1914,1148554810620780775),(1915,8302016732799110881332),(1916,1121495274603593780),(1918,98965710602260),(1920,8892344073304956895284),(1921,7932924209393097015348),(1922,633894821650777292973083459718),(1924,98966516523060),(1925,633902378211994207992644591822),(1926,5172546818462992734596336759095446),(1928,75263934283223921951834164),(1929,8191340761509778399374),(1930,8412526012622275575860),(1931,16040058974),(1932,631423777459952433327488295118),(1933,999917328870719671),(1934,218257487446025),(1935,123157382332449),(1937,62129789771793),(1939,70126147164347284642439316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83226cc5df1e21 0x13640f488730bae 0x136643b88750246 0x7a443985e50419) (w 0x28c22ebc12310ee 0x2bdc4738db5039a 0x37a429987451c46 0xd34366857f10fe)) (q (w 0xbb42f2886910e6 0x1b542fb85d71e22 0x48c1a2882109b2 0xb8c16b4123909e) (w 0xb8e1a6810908e6 0x21ec2ff89d905ad 0x21d41a6810908e6 0x21dc106886905c6))) (q (q (w 0x295c43444d98246 0x36c42a98e048baf 0x21d41f889790ca6 0x1d2441083a3147e) (w 0x175c091887b0bfe 0x48e17684d910fe 0x2aea146c2930519 0x48c42744d9834a)) (q (w 0x21bc25e86ec8247 0x175e3a485538246 0x164215ac6cd0569 0x13ec58545918d66) (w 0x23d430b89288c0b 0x2a8c0e98ced0b3e 0x1b3425e85fd034a 0x1e43c746ed8afe)))) (q (q (q (w 0x1bb45f188748ddf 0x21fc37d88210a5a 0x213c0f485530e8a 0x21ec091886f097a) (w 0x1d1443f8f090bae 0x1bec78a41e98aa6 0x3bdc50d8aa08ddb 0x14b40d3856f0882)) (q (w 0x1f8c37684e710e6 0x1b5c0f48873113a 0x21fc2eb887b097a 0x48c43785530e8a) (w 0x7a643c84b48247 0xfb44bc83c1180d 0x115c59687e28aa7 0x2f04400854f0882))) (q (q (w 0x154c43f86fb09e2 0x48c438819f000e 0x1f7c2788a588aa7 0x21c40cf86d710f2) (w 0x21ea2a9c5530246 0x21c40cf8553143a 0x1b3463945538246 0x1c7433686ed0e9e)) (q (w 0x175e091887109e2 0x1bb60918d5f10e1 0x5bc0b6817105f5 0x167c2088d5d0d8a) (w 0x36d428189a10b42 0x2f0440081d30aa6 0x1b3437d89690636 0x1b5c2eb887b0bfe))))) (q (q (q (q (w 0x5c6091887109e2 0x5c4315839b0b41 0x175c43d85ff03a6 0x2aac56d41718dae) (w 0x2d3428a832f12aa 0x67c4b0854b12d2 0x13c41a6886b10ee 0xbee2ed812310e2)) (q (w 0x21d40b88873129e 0x195452e8a8a82e3 0x1b5c0918871076a 0x1e060a483e08a07) (w 0x341fa886b10ee 0x25842a585150a06 0x175c43d85ff0aa6 0x21c41a684f10dae))) (q (q (w 0x21c40cf81710246 0x48c78f41718246 0x21c43598a188a07 0x19644e445d78246) (w 0xf0476586cd07c6 0x1b5c2eb84b117da 0x25e43a18503000e 0x14fc4de887b0bfe)) (q (w 0x5c443f812310e2 0x13c443841718a06 0x5c477c45038246 0x17fc5f641718a06) (w 0x67c28189bc8baf 0x1c52450c12310e2 0x4c1fa82fb1742 0x145443a8385076e)))) (q (q (q (w 0x12d44cc84b3065e 0x25a42a5896117ca 0x21fc37d834d10f2 0x2084450887b0bae) (w 0x140c36b886b10ee 0xbb4434855302e2 0x29640918871033e 0x48c4388503033e)) (q (w 0x5c436b81e885f7 0x26a20b8c2fb0d66 0x7a609188710a06 0x27b20b8c1710a16) (w 0x213a17dc69f0af2 0x2bfc4aa417182e2 0xd1c1a589bf09ea 0x4245758c3f033e))) (q (q (w 0x21dc53c88691412 0x48c438819f10d6 0xe1643d817110de 0xbb45f6832510d1) (w 0x21bc09188710d9a 0xc961c285ff02e2 0x21bc0918df110e1 0x213c192887302e2)) (q (w 0xc9637d8eb682e3 0x121c1c2c6391d75 0x21c45ec887b0be6 0xe1461b44878246) (w 0x21c443f848710e6 0x16ec51543858246 0x48c4388503070a 0x48c5ec8870870b)))))) (q (q (q (q (q (w 0x121e1c2857f10e6 0x21fc41a8cbd0f51 0x21bc53c8869193e 0x21ec2f9812310e2) (w 0xd143768a888aa7 0x1d0c32987a90ac6 0x158e2f9812310e2 0x175e1a286ed0d35)) (q (w 0x18e42e18f1b0649 0x364c22085d70b87 0x48c43881e90a16 0x158c43f85f30d8a) (w 0x170c34d45d78d7e 0x110422b87e3051a 0x2b642858a431b26 0x20844b481e90636))) (q (q (w 0x1b14363812310e2 0x158c43f85030be6 0x5c437985d70d7e 0xe14243887b0aa6) (w 0xf840a4849a83d3 0x140c4a78b611872 0x21c40cf886b10ee 0x1d821c2c8730246)) (q (w 0x125425f448795fa 0x2aaa0b8c12302e2 0xd344b081691c66 0x21a44b4832f064a) (w 0x67c435887f05da 0x7a443a812310e2 0x28bc19f41698a06 0x95417a84051d3e)))) (q (q (q (w 0x1b14208869d0976 0x36dc0e68db90522 0x14fc6388af70c5a 0x1b340f4882101fe) (w 0x21ec3a183850bfa 0x5c44378503137e 0x36d20f4c12310e2 0xbd420289e9145e)) (q (w 0x1a5434e81290cb2 0x36dc6dc82910d8a 0x14fc6388af70c5a 0x21ec3a181e91042) (w 0x48c438819f137e 0x5c443785030d9a 0x213c0b483850bfa 0xf843148bce82d3))) (q (q (w 0x327c43741718f9e 0x1b4c36b886910fe 0x48c43881690db2 0x5a676d8d7e8247) (w 0x29c20f4c47b10fd 0x32c43842f58106 0x7a60f4812310fa 0x347c6cd823b17fd)) (q (w 0x295455f8ac101e2 0x21dc37d899d0c32 0x1f6a192c38f10d6 0x9b435a82af1d56) (w 0x1a1c2f8824f1232 0x46c0f9857f1a76 0x9b4192887284db 0x7a4437887b1c86))))) (q (q (q (q (w 0x9b6091887d10fe 0x33fc2208a030b1d 0x208408d8b7b0522 0x1b8c0f985cb0af2) (w 0x48c43e8af90746 0x160c2fa895d135a 0x14b426184b6864b 0xe8c2e78bad0d8a)) (q (w 0xe16091887d153a 0x1c8c61e80790455 0xe4a23dc69f0d4a 0x153423d8af9135a) (w 0x8c41c2806700ca 0xc9431c811b16f6 0x21ac43b88210b06 0x21f42fa81f30dc6))) (q (q (w 0x1ad420643258246 0x18e44a3834514a6 0x21cc2bf8d3b1bb6 0x7cc13685f5064a) (w 0x7a443786e31042 0x294a0f4c84f10fe 0x7a4410835f1c7a 0xbf41aa426d83e6)) (q (w 0x3c8c535837304ca 0x72c3f18285033a 0x1c7443b826d0462 0x9b616481f303d2) (w 0x99417e823f06a9 0x3c8c53580ad06e6 0x11640348285033a 0x14fc6a28740847f)))) (q (q (q (w 0x16f425d432586c2 0x14fc64783250d92 0x9b40f481f30dc6 0x9b608d887310f6) (w 0x19c2a686a50725 0x323a192c12f187a 0x9b47818847060a 0x21dc43d823f0fc6)) (q (w 0xb240f981e90e3a 0x28141e6423f90e6 0x30ac14889ad0b1e 0x48c43e857910e6) (w 0x9b4257874084db 0x36c42fa86bf0746 0x1b8c11f88390ca6 0x35f211fc1f303d2))) (q (q (w 0x9b678187db055e 0x1b410b8e3d1d51 0x208413681d30396 0x32d43f1824f0be2) (w 0x160c6d18d3b0c72 0x7cc0f4871d047e 0x72e0f483610b52 0x21f47218d3f15f1)) (q (w 0x72c39a423f8246 0x48c0f481f3047e 0x115427b81968397 0x8bc4e889a2832f) (w 0x19e4222878c83d3 0x171c3a0423f979e 0x72c427424f8976 0x9b620882548397))))))) (q (q (q (q (q (q (w 0x3c6a182ccb50fc5 0x36dc43943858d82 0x310c5d089a4881b 0x13c458f8c091c66) (w 0x38da23dc6fb033e 0x126e091887d0396 0x39cc78686b50b39 0x13de2fd85a11b72)) (q (w 0x15ec02481ff0d55 0x72c43a82c910d6 0x213a0ffc12310fa 0xe240ff887309ee) (w 0x11d45e78b1d0c2e 0x148407880e50dfa 0x38cc20e8b4d1d5e 0x67c5e48d9309e2))) (q (q (w 0xa443588771042 0x21fc1b0811b10fa 0x7fe091849b0e6a 0x1b046a28d730975) (w 0x21c43a38aa51906 0x21fc1b0853f03fe 0x1cd408d86e50396 0x343a0ffc1230936)) (q (w 0x27a46428831081a 0x210469780c3021e 0x21d4164886b1042 0x46c43e80290396) (w 0x48c24d87350a5a 0x69c0408db48187 0x6c06187e313f6 0x7c410282090fb6)))) (q (q (q (w 0x220474c8f0105f2 0x1b24362847f08fa 0x1cd408d86e50d66 0x34ba040c1230936) (w 0x27ec2e287e313d2 0x321477e40c387c6 0xf0402c818f034e 0x72c04084bb0186)) (q (w 0x1cd4296811b0dca 0x213a02cc1230936 0xf4c1c489ad1b72 0x18b4763408180d2) (w 0x7c62a683928187 0x26b42bd8bb5153a 0x21f443580c310e6 0xa4c42780c38246))) (q (q (w 0x19ac04087e308d2 0x1cd443a84bb0746 0x206438871d0246 0x3c40e187771b35) (w 0x30f44c883d91692 0x36dc43989ad0af6 0x213c118886b10ee 0x20435984710d8a)) (q (w 0x14b402c835d06ae 0x72c43a882110e2 0x126c39a811b0dca 0x86a02cc1ff0246) (w 0x130c71984b50a16 0x67c58f854510d6 0x30244c540818246 0x1bec23d894f1702))))) (q (q (q (q (w 0x3494104c19f163e 0x19b44358877068a 0x72c43a80590936 0x30c117429383fe) (w 0xe8c765843703d6 0x17c6b982f91486 0x86c44087551222 0x38cc18b86c908e2)) (q (w 0xc6c11a84c30102 0x208469289bb04f6 0x1cd408d86e510d6 0x67c58f85450936) (w 0x48c0e5887500b2 0x82202fc29303fe 0x72c43a886b10ee 0x7fc02c849b0cda))) (q (q (w 0x2f24197822c8103 0x21ac43b808106ea 0x17c02c819f03fe 0x16602c819f1c66) (w 0xd140c789fb1a31 0x17e0d383a30142 0xee44398dff05f5 0x80c2dc882d0b6a)) (q (w 0x22040f082f90416 0x3344eb8345069e 0x21dc45286fb17c6 0x46c43d887510d6) (w 0x72c02c85dd0e6a 0x1b24359812310fa 0x38040d287508103 0x21fc1b0853f0e76)))) (q (q (q (w 0x46c37286c10102 0x177421888010e6a 0x48c43e81cb00b2 0x6941f18d868103) (w 0x39fc25d87510b8a 0x46c37283610a7e 0x21c402f83048187 0x25f411584bb1786)) (q (w 0x1bec5f1850b13ae 0x30c43f88a518c2 0x46c21888010102 0x21ec2ee87350dca) (w 0x21d4435887700b2 0x166091887d0396 0xdcc12c825d0b71 0xfec38a405f84be))) (q (q (w 0x16da040c4f50a92 0x11c435282d517a6 0x16417940c38d52 0x65419240598246) (w 0x72e61c81708247 0xf5a0f5c121091d 0x4146cf41ff80ce 0x187c60987168413)) (q (w 0x15340e1420b889e 0x8b61f68f0a8437 0x2e32149c4391b09 0x14bc5d742f38a5e) (w 0x17b433042f98a4a 0x1c1439d42fb8afe 0xd4418343058db6 0x399a18bc7030542)))))) (q (q (q (q (q (w 0x37c53580ad0636 0xa140ce8069025e 0x149c2988b8a850b 0x2ce059843e86a3) (w 0x10fa1aec45f1215 0x238c3318279016a 0x2ce02980b2816b 0xd44465850b1481)) (q (w 0x58c52143fb810a 0x1ef438481410562 0x25c0488b8b045e 0x21404188370132) (w 0x2d20a0c3fb00fa 0x22f41ae88cb1bca 0x464028805d00b6 0x8bc07f8b8b0f7a))) (q (q (w 0x25240c7813d0272 0x68c41b8141031a 0xfec03e80850106 0x46464f88bc80b7) (w 0x10b422f80611196 0x9bc13480b3017e 0xd5c444822f06ca 0x18641b8dc111c6)) (q (w 0x1bec22f8b01087d 0x46445e8c9f1196 0x1841148d651336 0x238c1ab8889068a) (w 0x306a030c8371b82 0x16b407280f11b2a 0x22f4239894d0a32 0x4f40c480ff0232)))) (q (q (q (w 0x10c0308b8b098a 0x2140d1889f11b6 0x238c1ab888907f6 0x20dc041805b1b82) (w 0xb8c106885a80c3 0x396c26740b391b6 0xd9405f845f1356 0x77c0b183391ca6)) (q (w 0x1f404282e500de 0x236436a82ef01b2 0x1f43de88370166 0x23845aa86cf01e6) (w 0x222464f88cb0196 0x22f42d688bd11c6 0x4e40c480ff0226 0x68c03087bd14f6))) (q (q (w 0x37041ab83fb00fa 0x18641b808300b6 0xc3c06e815f09c9 0x8bc3de84810626) (w 0x25c048817b1716 0x16c03081810132 0x20c042807d07f6 0x285c465405b906e)) (q (w 0x8bc189830300c3 0x2ce0c28097106e 0x164030cdf900c1 0x2e8206cc0f9016b) (w 0x1c8c21389551b96 0x236c68089c71206 0xc6c50984f9113e 0x133c0b588e30df2))))) (q (q (q (q (w 0x2cc11880d9145e 0x16c0d18b8b098a 0x61404c83450272 0x2ce07c805901aa) (w 0xc24117825109d1 0x3666fc846502d6 0x232c06eca1700b1 0x3e405980d90283)) (q (w 0x4e402d81a3106e 0x2d2059c0970132 0x2cc0b28167144a 0x68c41b8099012e) (w 0x2e2a059c13900b6 0x134c05e8407085e 0x20dc0b281671ca6 0x16c1a887a6816b))) (q (q (w 0x50206cc1a30312 0x2d40b080d90a02 0x3660d1805b0312 0x1324465846506a1) (w 0x394c05b80bd00c6 0x37c07c80d902d6 0x20dc0598189016a 0x2ce09c805b0346)) (q (w 0x232a05ac45f1bf1 0x2f403180b50f06 0x34420f8167016e 0x2cc07f81810306) (w 0x4e402d81a3106e 0x142c6bd8a248167 0x20dc37389a900b2 0x63205ac4e70346)))) (q (q (q (w 0x232c6fc80990a62 0x22240b388bd016a 0x68c08880d10226 0x2d6059813900b6) (w 0x238444482ed10b5 0x22f447180cb129a 0x285c465852d0a66 0x142c04b8a2500b2)) (q (w 0x20dc05a818b030e 0x2d605981390346 0x61c02c809900c1 0x2d406b816b1262) (w 0x16c0d181390166 0x2e4035885a80c3 0x14045c5809908be 0x216a059c1a509fe))) (q (q (w 0x2f420f87bd00da 0x117c05c883706a2 0x14045c58099034a 0x16c059805b09fe) (w 0x6540ce880d0fde 0x52c01284028167 0x1f405d40258482 0x2ee29a822c816b)) (q (w 0xc0a06bc8991109 0x14d43ef40d98a4e 0x2d845b441418dba 0x47408a873e8297) (w 0x57e2958c28823b 0x23220b1c4130c6d 0x32c40441818196 0x6160658bae8307)))))))) (q (q (q (q (q (q (q (w 0xafa0efc0cb117d 0xccc6bf820d847a 0xac64c18cf484df 0x2122171c0291175) (w 0xec10180fd001e 0x17bc2bf86cd19da 0x3c6b581fc8407 0xec0ee80fd043e)) (q (w 0x33b42f7857f0daa 0x17bc2bf86cd0406 0xc0e17788508407 0x372101c4950406) (w 0x12f46768887058a 0x15fc3668203110a 0x1bec4e342038bde 0x167c30b8895058b))) (q (q (w 0x17bc2bf86cd039a 0x221a187c2ef00b2 0xc3c4828333942e 0xbbc02c85ef0d9a) (w 0x1b346f58eb4861f 0xc3e18785ef0afe 0x3b4a0a2c1450fc9 0x1646e1830f037a)) (q (w 0x1d24199430f85de 0x9dc1778059061e 0x19a421e8a6c861f 0x2142199c21f17e2) (w 0x29ac3f2430f861e 0xd764e6869a86a3 0xd721b2c03f1c05 0x76c66043fb8ace)))) (q (q (q (w 0x261c31a839d0b3e 0x87c0fc89ab07c6 0x15fc0fe85cb0b92 0x200c0d488f48807) (w 0x29bc19a87e509ce 0x1646e1832b14d6 0x17bc44882ef0406 0x80e428830f110e)) (q (w 0x1e6475685191e2d 0x13e427687c7034a 0x284c2f5880309ce 0x225402c80c5066a) (w 0x19b43a485bb05de 0x12f444288510406 0x160c2d486e9110e 0xc3c44680030afe))) (q (q (w 0xc3e17780dc8407 0x3402101c8510406 0xb406e4407863a 0x104e2d382ba881b) (w 0x7a220fc6351981 0x103410141e99c3e 0xabc23f8842881b 0x17bc2bf87c3170a)) (q (w 0xf8c0038770885f 0x3ad44c3824d03ba 0x15fc36686d5185e 0x12f442c44318bde) (w 0xcac07982be887b 0x3ad401681bd00b2 0x2a0410f841e887f 0xb8454c84ad0e5a))))) (q (q (q (q (w 0x15fc366827705b6 0x10f474a802d0bde 0x15fc36a811d0736 0x1d3a23dc43f0bde) (w 0xe6c00644819dd6 0x3304111870a8937 0xe7423f840f0d96 0xb64240849b0e7e)) (q (w 0xb436687c304ee 0xd0c2e5847b087e 0x17bc36a85c9076a 0x2a02240c43d0afe) (w 0x10bc10f84510e52 0x15fc366859f1982 0x10be13b802d0bde 0x107c139821f1501))) (q (q (w 0x10bc2078859120a 0x11ec240843d1da2 0x15fc36686d5087e 0x80c206802d0bde) (w 0x120c0048922885f 0xb641f6843f8d96 0x88c570866909ba 0x1b3436a841f043e)) (q (w 0x103c01685ef0afe 0x19a41f1892288a3 0x167c660803f043e 0x15fc366874f08a2) (w 0xfe01685ef04ee 0xfc228c74510b1 0x7a4218403f84ee 0x1b344c383e70906)))) (q (q (q (w 0x240d885ef0afe 0xb4617824d03ba 0x1c2c21f41dd9d6a 0xf8c1f6841f0446) (w 0xd0c0fd82d91356 0x77401f85cb0b92 0x17bc2bf86cd0daa 0xb64365403f805a)) (q (w 0x2411184830e16 0xf8c1f6839d083e 0xb43668d710862 0x17bc2e581fb0b92) (w 0xfc42c857f0daa 0x7a621b8d7083bb 0x137424182d91085 0x107c49182230012))) (q (q (w 0x9cc0fb83e307da 0x15fc36686d50b9e 0x107a0fbc02d0bde 0x2a0410f8cc1081e) (w 0x15fc366843103ee 0x7760ee802d0bde 0x1c49183e700f5 0x388c36681e9001e)) (q (w 0x7de2f7857f0686 0x248a0fdc5250609 0xe243ab424d801a 0x1cec4e8863113e6) (w 0x93429987450362 0x7dc2e782dd03f6 0x388c70f88590e8a 0x15fc36686d503ba)))))) (q (q (q (q (q (w 0x1034217803f0bde 0x10bc42b8203005a 0x3421c8a0c807f 0x13820eec4ff1292) (w 0xcfc28381f78e12 0x15fc2af855103ba 0xb1440c41dd805a 0x69453f41fb80b2)) (q (w 0x16419a81fa849b 0x12f41ab81dd049a 0xdc01d822f10b2 0x292430b862d036a) (w 0x1b546178eb51d7e 0x299c2dd802d0d9a 0x383201bc57f0bde 0x3ab20eec59f06ca))) (q (q (w 0x12f42ad85670d06 0xb740fb41fb8e92 0xcfc21d85cf001a 0x29fc2b98ead121a) (w 0x17bc2bf86cd0daa 0xcfa0fbc007005a 0xb840c8424d834a 0x283432a84390b96)) (q (w 0x17bc38483130936 0x1b54366857f01b6 0xfb46b88a9884e7 0x210c18c848305ba) (w 0x7dc2ab824d04e6 0x241568d5d0822 0x7ec315839d000e 0x774316822f01b6)))) (q (q (q (w 0x6cc533802d0e92 0x1b342bf84bd0bde 0x135442141f78daa 0xc340b241fb8e12) (w 0x7ec24185071346 0x2406d81f70abe 0x8bc6ae839d055a 0x6cc0ee862d0c56)) (q (w 0x1b5425e87490822 0x17bc533802d0d9a 0xde01b88590afe 0xfc01b8ebd10b1) (w 0xbb420682030d9a 0x18644ef40378406 0xdc4b38888807f 0x38c24340db80b2))) (q (q (w 0x7de09481dd81de 0x221c17784f101b5 0x31206dc2ed1122 0x36c25e88850bca) (w 0x224401b8889111a 0x281c24741fb85da 0x369c02c42039b86 0x1acc48282ef112a)) (q (w 0x224401b88890bee 0x93606d82ed03f6 0x15dc55e846511f1 0x200c44281a9153e) (w 0x284c19a80c509ce 0x2234375889d0fca 0x16401b88890bca 0x369c44a40c585de))))) (q (q (q (q (w 0xbbc02c80c5120a 0x22440fd80db049a 0xdc2fb82ed1112 0x36e2328576818b) (w 0x2a7c25986c51b7d 0x21420fdc3b50a52 0xcbc214424d818a 0xab6195897284e7)) (q (w 0x14b408d883b0add 0xb662b5885a858b 0x162062c037018a 0x93406282dd85d6) (w 0x37617580dc818b 0x93644382ed10b1 0x35c41f1845d1391 0x338c285893c860b))) (q (q (w 0x1afc36280d9001a 0x1cc43686390caa 0x7a41824313834a 0x13fc00641e98e92) (w 0x325408f43058a02 0x1c00486cf0633 0x242f98318867f 0xc4c3ff4319800e)) (q (w 0xdc63481e91466 0xbac02c86fb000e 0xbb42f9874905c2 0x1c4d54313818a) (w 0x172c43686550236 0x1b5417083130d62 0x200a189c0c50be6 0x29bc51984e71932)))) (q (q (q (w 0x370c25e852d0656 0xc4c19f8059023e 0x3142f987490df6 0x2252189c0070012) (w 0xc4c06283191dea 0x1ac42dd89088633 0x7a465f8866867f 0xcfc63482ed05c2)) (q (w 0x3143a485f3006e 0xc4e18c8313000e 0x80a0f4c05d03d1 0xdc181820388e6) (w 0x44c3e94319910a 0xc6464a86b11926 0x93406285f30626 0xbb408887ba8633))) (q (q (w 0xc4c358886d00ba 0x17617080c50be6 0x7a4436859b070d 0xb8416f82db0626) (w 0x17cc3a4805d18d2 0xc640888037018a 0x387442b405d849a 0xbac02c803701e6)) (q (w 0x20f464a41e985da 0x93402e81e905b7 0x22120f4c0c50be6 0x17cc02e82db0406) (w 0x7a401b824d018a 0x214201bc1e90606 0xda02ec037061e 0x1741758059142e))))))) (q (q (q (q (q (q (w 0x16402ec9b9006f 0x376a062c86705de 0xbbc02c41e983de 0x10a41a589ea8407) (w 0x67c16480031326 0x2a8a16dc19f0f3a 0x179460a42df8a7e 0xd742ad8eac85c3)) (q (w 0x15fc01b82c90daa 0xbc213bc2770bde 0xdc1648ebd0d9e 0xd341a5865085e3) (w 0x87c33481fc8607 0xc4e25c880c861f 0x1cb218cc0610e7d 0x3ad219fc65f0f12))) (q (q (w 0x13c44b4435792ae 0x25c1b1818c86bb 0x2c44512892486cb 0x3e409c8365081b) (w 0x4f45d4840c883f 0x20c588440d8e0a 0xfca217c36502ca 0x150439b43f3801a)) (q (w 0x38b465287fe8863 0x10ee1988808886f 0xdc1648585086d 0x4c342443785de) (w 0x216c5ec8862887f 0x17bc177885908f7 0x13fc21f448180b2 0x10fa243c5011bf2)))) (q (q (q (w 0x6a406d443f802e 0x2af40ac843e81b7 0x35a20acc1a901b6 0xc19244b588ca) (w 0xe3c2ea80370592 0x16417785ef10b6 0x175456744b99bc6 0x17bc42d838f10c6)) (q (w 0x562269c05905de 0x17545eb84e70de2 0x216c1c788630902 0xbbc26987e10bde) (w 0x16417784b900b2 0x2af46818ab682b3 0x1f842968aa30de2 0x64c0ca819d0ffe))) (q (q (w 0xbbc24081b102b2 0x1bc42b8415980b2 0x139c062894d0a16 0x22743f081a9007e) (w 0x17bc42d8df50ffe 0x38aa25cc2ef006e 0x1d14327857101b6 0x1f8427381a90972)) (q (w 0x37d444e803f0ffe 0x218c1c7815910ae 0xbbc2f7848110b6 0x2994511415980b2) (w 0x15bc22086790c86 0x186401f862309ce 0x1bec16480030bca 0x248a240c94d0a16))))) (q (q (q (q (w 0x12e62bf84031c32 0x68c25c848110b5 0x142c3ff87e1195a 0x3144a68c331082) (w 0x217c16486d5120a 0xdc42b810910c6 0x120450f88588903 0x1b3c0ac82ef10c6)) (q (w 0x36fc259448180b2 0x76c24d8eb489a7 0x388c0a08be509bb 0x29143c1885889c3) (w 0x208c123803502e6 0xaac2cf8eb51a16 0x12b419f872d03ae 0x134c27083bb01fe))) (q (q (w 0x388c1a18e6d0e5e 0xbbc0d886d50e8a 0x1b3c4ee80370592 0xb9c0fe41738afe) (w 0xaac23f88430e56 0x3bac26e873f1a3a 0x7ec36789dd0362 0x1b5417780370592)) (q (w 0x7f219fc57f1926 0x210c173870b0452 0x1cfc49182ab07ce 0xb2436782750afe) (w 0x18d20fec6d5006e 0x13742cf83e7061e 0xcfc25681fd03b6 0x1d3c13a81fb1926)))) (q (q (q (w 0xb2436a857f02e6 0x1b3c4ee82ef006e 0x59c03e846e82e7 0x1020fec0070e62) (w 0x102c038816f0586 0x15bc0fe84b5080a 0x10dc243809f034a 0xb2448281fb0a5a)) (q (w 0x1b3c36a82ef006e 0x14b46854071800e 0x6c4677811900e2 0xbbc0b9847b10b2) (w 0x1640ac84810daa 0x19940388eee8453 0x27740d8874f03f6 0x1b5401b82c90d9e))) (q (q (w 0x11ec114845105de 0x5644ee82ef02e6 0x1c624080590d9e 0x25842a585150f01) (w 0x67c0acc4f1129e 0x216c42c885f1c5a 0xb2417782f10006 0x1c46348743018a)) (q (w 0x5ce01b80590d9e 0x31401b87d5186d 0x5cc3678c690e86 0xbc442c807100b2) (w 0x1c602c82ef00e2 0x1bec31c8ca9006d 0x15fc2dd8173818a 0x1b541fd827683f7)))))) (q (q (q (q (q (w 0x17bc2bf80370592 0x1c425f81fb0e92 0x17bc2bf835683f7 0x196c17382748453) (w 0x8a40eb82c11086 0x1b3c25c83e70906 0xbbc6b5800f0366 0xdc16485ef0afe)) (q (w 0x1b5417784030daa 0x16436780370592 0x273a0d9c1fb0bde 0x1c402c81b3097a) (w 0xbbc21e80708367 0x6b409641fb80b2 0x27f20d6c5c90d8a 0x1f444c8422989f2))) (q (q (w 0xeac1d284731b02 0x295c01b82c90006 0x6f46b14275806e 0x16545a1829901be) (w 0xe3c23986ab1b02 0x9d4305860d0c0e 0x1644fc80590d9e 0x9d4101885a84eb)) (q (w 0x172a0d9c1fb0366 0x31ea04dc5cf0136 0x291a0fdc54f137a 0x245c0c980df0346) (w 0xa8c512831516b2 0xaa42a18a910026 0x16417d822f0d9e 0x1c425f8c370cae)))) (q (q (q (w 0x15fc36a81b30a8a 0x9d43608a4284eb 0xbec11782a9144a 0x6cc61b865700b2) (w 0xe0c18a893a84eb 0x9d45ef84a30952 0x8bc154854309ba 0x1b3c01b82c90daa)) (q (w 0x16417d857f0be6 0x151403884bf1522 0x1c60d98c370cae 0x6d44b7839d1d69) (w 0x16436780710016 0xd340ac40718be6 0x1c442d885f033e 0xdc16481b30006))) (q (q (w 0xc0a189bc80e3 0xd34751819f0592 0x6cc01b885f10c6 0x287c431407180e2) (w 0x1ea20dac1b30287 0x1c406281b50be6 0x6d2038c2030366 0x14fc42b41b58406)) (q (w 0x80c0388345199a 0x6cc41a850b006e 0x67c0d941b5836a 0x9de00983f284eb) (w 0x5620b9c1b502e5 0x5cc61b885b10be 0xdc16483450006 0x314038820304ea))))) (q (q (q (q (w 0x312038c1b3036a 0x30dc2dd86390e9a 0x13cc74e80370afe 0x282c0d980710ffe) (w 0x1ffc0d984f3033e 0x1e2a01bc20300e2 0x17401b407184fa 0x1760f08cbe806f)) (q (w 0x1642062c32b1649 0x5663578e8b11ba 0x19ec33f83f918e9 0x6ce1c48e8e82e7) (w 0xf6a0dac3511121 0x1b5c550427588e6 0x15c3618c6c8547 0x11cc24e803701fe))) (q (q (w 0x15e01b885d0752 0x215a06dc50101b5 0xaae285852d1202 0x4f40db80af02cd) (w 0x32b40fe876d1862 0x2162057ce490ade 0x121c0b740dd81ba 0x30404b80991cc6)) (q (w 0x68c01e803513b6 0x91c0ec42c180fa 0x1684280863483b3 0xcf4019803102de) (w 0x352c42d81d904d6 0x1f4003827b052e 0x5f405741d990c6 0x264018848702ce)))) (q (q (q (w 0xb040ec802f0182 0x216a0ecc1a300fa 0xea4250893f0b42 0x215c01e803b02d6) (w 0x119416281fd0e62 0x1bc40ec856108be 0x219c43186f305d6 0x217406e87450e92)) (q (w 0x68c00386d9006e 0x1b1406c40dd80fa 0x216c36685a50d7e 0xec02c856b0942) (w 0x7f40b580fb007a 0x119468184870e62 0x68c003846908be 0x11a43f0403b80fa))) (q (q (w 0xb0655c876c83b3 0xdc36985250459 0xb0e5a9867c845b 0xb163af87790549) (w 0xb9e2388b311255 0x1a64177c6f91341 0x36640fb42f18e6e 0x78c0f286ee83ef)) (q (w 0x44e08987ba861f 0x1a9c35285891469 0x14c765431581e6 0xa4c0418a6d016e) (w 0x3a145d189a4867b 0x143c37d84f107fa 0x5a4115433f8a2a 0x217401b886482d3))))))))) (q (q (q (q (q (q (q (q (w 0x165c60a81c28687 0xd5e2948eec86a3 0xe9627886cf1429 0xe3c5b08ee10ec5) (w 0xbac2fc885110b6 0x13c436b885f0dee 0xe9450b8059033e 0x10ac1c943a58e86)) (q (w 0x15ec5b08c391816 0x217c429838f0bb6 0x67c278803710ba 0x16821edc3f5142e) (w 0x8c40eb862913fe 0xfce29f868c87cf 0x214c0a487cf07ce 0x67c278866d103a))) (q (q (w 0x18ac175885110b6 0x1641ed885b0bf2 0x1d0c36b83f5142e 0x219c195835c87b7) (w 0x524428435d87b6 0x143c28a83e105d6 0x217c42984f10a96 0x219c1fa819f00b2)) (q (w 0xc846a443db87b6 0x13c437d8969065e 0x50c1ae83da87cf 0xd760848a608287) (w 0x3c407283af0939 0x28541ae848d187e 0x21741fa885f033e 0x215c2788473006e)))) (q (q (q (w 0xcac53741438286 0x6440a9818e875f 0x2f9c2628e2e82a7 0x110422185210fc2) (w 0x1bd46c98bc9141e 0x214c38e83a50e86 0x13c436b8495103a 0x64642f8a1f10c6)) (q (w 0x219c716896107cd 0x64401b885d10a6 0x38cc2788a1505d6 0x3c620a1c143033e) (w 0x152a0c8c3ed0a6a 0x19c0fb43a589d6 0x7761f081dd0992 0x2de0c68e53016d))) (q (q (w 0xbac4288aff05b5 0x216a0fbca1510be 0x12fc6a38bed0bf2 0x152c53981f710c6) (w 0x215c2a28a150d9e 0x7de0a184f1033e 0x63c65680910e61 0x61a16dc9fb0316)) (q (w 0x21920aac1551ca6 0xaac42e80370196 0x14b4299885710ce 0x69c698805102a6) (w 0xbda0a9c8630122 0x266a0c3c74b06c2 0x3f40c382eb0e8a 0x54c0bf82690ae6))))) (q (q (q (q (w 0x3c0ab813b051a 0x34c402880bd000e 0x3e40e8091034e 0x33e428085310ed9) (w 0x1440db800f02d6 0x3e0d380911a62 0x5540b585311bf1 0x1eec06880d314f6)) (q (w 0x207405e80b90062 0x30f442d40d3834e 0x3f620b862b055a 0x1db20a9c6af15e9) (w 0x9ac0c5852701fa 0x394c04c805901a2 0x2e461a87bb048a 0x37c40e8d310182))) (q (q (w 0x3f60ae8161034e 0x5520abc09100dd 0x207405e80d300a2 0x3f40ab815d034e) (w 0x6dc53d8c2281a7 0x1db429381a70162 0xb62058c45f08ca 0x368426784a102a6)) (q (w 0x24461a87bb00b2 0x1db429380b1016e 0x34c234846508be 0x69c40e816102ba) (w 0x139437c8a2c8163 0x2aa4116886681a7 0x3bbc42b80cb10ca 0x207406985610ab6)))) (q (q (q (w 0x1eec06a80d10a4e 0x2c43ff831b0122 0x117c232876d08d2 0x1eec02880b681a3) (w 0x34453d8cf9011e 0x119422f876d0a4e 0x23e05881a7103a 0x104a05bc6430585)) (q (w 0x272c191829d168a 0x178454640d18df6 0x743af40d38752 0x4bc0a881050202) (w 0x760ca8a950252 0xdc413f830106a9 0x53457f801d1362 0x54200ec331032a))) (q (q (w 0xcec02c40d589f6 0x5360ea805881fb 0x1620a9c1c900b1 0x3ec02c4155858e) (w 0x3e607c805881f7 0x1620abc6cf00b1 0x73c02c415d8da2 0x5fe174805882c3)) (q (w 0x1620c3c2a700b1 0xce402c41b78552 0x73e0e880588393 0x1620e8c1d700b1) (w 0xacc50a41d583b6 0x76e512805883af 0x162122cb1500b1 0x2d5c02c42699606)))))) (q (q (q (q (q (w 0xa765df8058851b 0x162153cc3500b1 0x230c02c42a99956 0xb0e1598ad48557) (w 0x162163c2b313d1 0x2c4402c42d9877a 0x106020805885d3 0x162175cf2700b1)) (q (w 0x27c02c43018cc2 0xb60168058813f 0x162159c2b31721 0x107c02c42fb85f6) (w 0xce620680588647 0x16219dc42f00b1 0x258c5b1405986ba 0x8415e435d8732))) (q (q (w 0x6f44b840238046 0xaf62ce85a102ba 0x1c8c4818427126d 0xee41ea43998df6) (w 0xac15f43bd87a2 0x10142d0402b81ee 0x10921edc62b0d3a 0x19ec5cc82fd16a6)) (q (w 0x24f44a38d7f1a3e 0x1ca17ec6fb12fa 0x257435f86c515ce 0xed429d8ea50cba) (w 0x1c1c0db86ca87cf 0x25541ca8bd687f3 0xe5630c8bcf1bfe 0xfee0ed8a9b05d1)))) (q (q (q (w 0x7260db81c902a9 0x76a139c32104e5 0x187219dc33b06ca 0x391a201c52509fe) (w 0x295447440e181c2 0x18a2202c8ed11b2 0x2e643e4875f176a 0xff4555875d0f1e)) (q (w 0xb4c2d881e50542 0x2c6c4a3864905ae 0x338a205c5e11206 0x5746a0440d834a) (w 0x8e411244138afe 0x107e295857c844b 0x10963cc87b70a35 0x12ea215c183102d))) (q (q (w 0x2182217c4b70aaa 0x18a221bc38f170e 0xcac38c89c70802 0x6ee5e181ba887b) (w 0xebc1958b751991 0x9944c0445189e2 0xdf46c4426584c2 0x18b40e885a088df)) (q (w 0x120635c8bb088f7 0x6fa246cc050b41 0xd7c39c41bf8102 0x1664250828c86bf) (w 0xa0456b87e0893b 0x2162250c81d0462 0x8e440d84a38196 0x35fc20088531c22))))) (q (q (q (q (w 0x35ba200c6fb0e32 0x4241a68ca90432 0x12b667984a28953 0xcbc0f38c210b6d) (w 0x126435284790802 0x12b438f83a91cf2 0x16a442f834f0692 0x128a200c6fb0952)) (q (w 0x100620089030a26 0x31e20b4c16906e1 0x53a23cc7e10882 0x3994016414f8e8e) (w 0x5540e882e88947 0x5340aa44a983b6 0x7440aa414d81fa 0x2f0c4968960895b))) (q (q (w 0x1f243e68ba10eba 0x12e6389862918b6 0x2b2225fc2650e45 0x50c42c405980b2) (w 0x7643494143856a 0x271c6ff86170502 0x21643a482dd03ae 0x17e40fb86390c8e)) (q (w 0x1bec49e8e2d0692 0x10044a0890310ca 0x1c74429885f10ae 0x10062348e7483b3) (w 0x1e40b8804d07f9 0x2104697822b0852 0x308420087e10502 0xd3c431885310be)))) (q (q (q (w 0x10ba200c52d0692 0xfd434785c508e2 0x10a44b481710b0a 0x1bec429885f1bfe) (w 0x33a42508508899f 0x1bec2968401099e 0x1b941a4834f068a 0x100638e8e2d0236)) (q (w 0x191c2008a4110b1 0x50c481893d10ca 0x218c0ec85a90b06 0xdfc3b641d998c2) (w 0x2ec2b6833717c2 0x14ac36e82b5097a 0x291422c8e968803 0x23443ff81a90fc2))) (q (q (w 0x180473585730326 0x2f8435f86c10df2 0x14ac36e8863184a 0x12861f1840110ca) (w 0xd663ff858506b1 0x12842318573034a 0x3a5a250c5a90a56 0x674220876d08fa)) (q (w 0x1f84522857305e6 0x30841ac861d034a 0x133e29586dd0b52 0x117c2b382850fc1) (w 0x14ac58c8441066e 0x218c05d876d06b2 0x100443284a1099e 0xa12250c6dd0b52))))))) (q (q (q (q (q (q (w 0x12d43f0856f0882 0x2b8c01280ac899f 0x1f845238a4508b2 0x2b60d284ce804b) (w 0x2a0a142c4590509 0x2c8a267c9551bfe 0xd1442887bb0236 0x105c1b78b350736)) (q (w 0x185c33b82450f36 0x2d345fa8d0109da 0x2141fa885310be 0xe8c1c2885089a7) (w 0xd1412f834b0e82 0x95c13f866706de 0x97e43186dd0b52 0x214c42f84d3099d))) (q (q (w 0x1be456f438587ea 0x275c31082831b82 0x97c1c244d38462 0x16a461284d307c6) (w 0xe1640e86dd10c6 0xcac0b7800f013d 0x11141c2800f8636 0xa143f080850a56)) (q (w 0x21943a3886306b2 0x219c52088590e8a 0x1b0474b438583b2 0x30466b80630e82) (w 0xdc413d8345017a 0x2fd226ec6dd06ea 0xe9c20b84cf0c2e 0xfd41eb83d50712)))) (q (q (q (w 0x25c15383fa882f 0x49c05c8d311056 0x105c031806700ca 0x3c26e84d304be) (w 0xa143f08085070a 0xf8c05685690aca 0x1b74429881d10be 0x218c61283590a56)) (q (w 0x12843a288650e8e 0x7644338a4110b2 0xd14240400f8b52 0x90c123836f0b3e) (w 0x3041358cd704f6 0xacc24e40ad8172 0xd401885a30b42 0x10ba018c06f0066))) (q (q (w 0x14402989230d8a 0x1292018c031000e 0x2fc31c829712b6 0x16a41d182930b66) (w 0x10bc08c81128067 0x1afc36285790066 0x1f441189870b42 0x180401880ad0822)) (q (w 0x6a429586dd0ade 0x30941ac8a6b0fc2 0x1d14432874710c6 0x1db2029c5a90942) (w 0x1be2b2845f0322 0x1b7453587e100a6 0x12842d4874710c6 0x1be36e806e80a7))))) (q (q (q (q (w 0xcc217811d05ed 0x168435f86c50af2 0x104403e8823130e 0x6a44328c250dba) (w 0x1d142d4860100de 0x35742d040338e8e 0x9ac0b78243048e 0x180401880330182)) (q (w 0x1b740d4806f0ade 0x1d143a383590a56 0x14c18d85a90942 0x1d9431f875c8063) (w 0x2ee442f8025196a 0xc4012c7e1033a 0x3094029832f0642 0x1d14432874710c6))) (q (q (w 0x3c018c5a90942 0x290442c81d910ce 0xce0798d2e801f 0xcac07981b30381) (w 0x1ffc30e860100a7 0x1b3401987e1066a 0x16a4295800f02ba 0x7644338a4110b2)) (q (w 0x3c69e8856801f 0x1c1423e80d8801f 0x128c01b82f680df 0x217405cc037015b) (w 0x3ec0b7400f801e 0x10740b8411380fa 0x49e7198c430292 0x13c450f819f1b26)))) (q (q (q (w 0x76622286788367 0x28e2121c0330fc1 0x2d7c4df425f8f42 0x9ae429885f0852) (w 0x177c13582831a21 0x9ae28a885d0c76 0x19f433c82390f0d 0x24dc28e844f0f6e)) (q (w 0x177c24a885310be 0x19bc71642978c76 0x378c079815d0492 0x1f842d981a70af2) (w 0x142c40e84590786 0x132c06f85df0e3a 0x1c8c2638bb30712 0x217431d800f099a))) (q (q (w 0xd9c26742b38172 0xacc33e86790472 0xa5c1ee84cd0e46 0x18ec2ef885310be) (w 0x2174007826b10b2 0x39c06742978172 0xaf4167815d026e 0x79c3ac859d0ede)) (q (w 0x1c8c30b821d0f16 0x15e433c8239008e 0xe44353869f0d4a 0x22a42dc83d50712) (w 0x10843cf8b6b088a 0x217c300829707be 0x177c336800f10a6 0x33e05c885d0c76)))))) (q (q (q (q (q (w 0x12f415183eb0781 0xe3471640e78dae 0x18ec38e80a1068a 0x21742ef850b0842) (w 0x3a8209bc6d7097a 0x69c262856f06f2 0x216424a850b0a3a 0x1f8411c87870f6e)) (q (w 0x217c65a867d0cf2 0x32d423c8859097a 0x216406784bd026e 0x177c007850b04d6) (w 0x33e05c885d0c76 0x4de1a482cd10b9 0x18ec2ef827f1a21 0x2dc673861083cf))) (q (q (w 0x79e0f3885c816f 0x24da05bc63b016d 0x2dc20e844f0566 0x177c24a885310be) (w 0x33c0f3885910ba 0x2de00780b9026e 0x33e324834f128d 0x3a7a09bc0b910ba)) (q (w 0x1b04258856d06fe 0x113451d8e3283cf 0x90448a8ba10716 0x3a1419f89a5075a) (w 0x1784287851509e2 0xeb456e421d8df6 0x2cfc1fe847707ae 0xffc31484930916)))) (q (q (q (w 0xf5211cc5e1134a 0x107465485b917ba 0x131c6ff8aab0842 0x1f3c3bf823909f2) (w 0xcbc13987870f16 0x8e637d85e10642 0x16e40c381e114a5 0x21141a2871f1c5a)) (q (w 0x9ae37d871d04de 0x2e841e484270199 0x1e7c244826a84df 0x13e413789370842) (w 0x8e46bf80f512d2 0x21942f08137043a 0x217c05b88630286 0x1254007858310a6))) (q (q (w 0x2e8205bc0b910ba 0x180411e8a4d0cda 0x372451380ab01ea 0x214c42f832b08a2) (w 0x4de0fb84f10b06 0x68c1e4825707f5 0x2f3c67480df0b0a 0x148426684cb01ea)) (q (w 0x219c429881d10be 0x364a0a1c4f1169a 0x26fc0a1421d889a 0x283c3f08137043a) (w 0x1254007858309e2 0x364a09bc0b70172 0x180209bc1370886 0x5742ce84a10e8e))))) (q (q (q (q (w 0x1c6438a832b0c2e 0x2dc433813710b2 0x50e05c885d0dd2 0x1d1c4318601166d) (w 0x216405b88670942 0x15e4374841d026e 0xe2421084270b66 0x21742f0800f0f3e)) (q (w 0x26d40ae421d8172 0xe240a18489043a 0x1e7c353869f0af2 0x2e442e85e10b66) (w 0x50e0078421084e 0x219c05c87450801 0x87609b8859016e 0x70407a838b0849))) (q (q (w 0x217c250815d0656 0x216424a800f10a6 0x50c05b8867026e 0x2e442e821d10ca) (w 0xc40d48bea8383 0x2d342f08359004a 0xc6c06f84cd19d2 0x132c5ba815d01ea)) (q (w 0x10942638bb30c02 0x7043a38863038a 0x214c42f84950286 0x219c09b8859001e) (w 0x217410e8865016e 0x16a461040258172 0x125c65b4031827e 0x214430b81091b3a)))) (q (q (q (w 0x15fc36d802d0b3a 0xe240ae803110ba 0x29cc278827508a2 0x4fc06585d510b2) (w 0xc60128857001e 0x214205bca850ffd 0xea405b8057149e 0xdc42e885708e6)) (q (w 0xc443281f710b2 0x37ec42e40b7804a 0x215c0188865006e 0x2ee45574025804a) (w 0x23c0b540b98fc2 0x1db456b813d0106 0x2bc25a839d1862 0x15c42b780dd1c92))) (q (q (w 0x2e437981a5103a 0x219c336803710ba 0x21940fb8859016e 0x23e007850b0062) (w 0x20c0b580b102cd 0xe743b68ad7027a 0xec232845f1862 0x207405c808f0ae6)) (q (w 0x219c0d2803710ba 0x21940fb8859016e 0xee007850b0062 0x1d24493824305b9) (w 0x94428803b10c6 0x21940fb88590a16 0x28b2007c00f0062 0x1bec00787ff0b0a)))))))) (q (q (q (q (q (w 0x1db2007c0b710ce 0x1d1405d8581083e 0x9636b84bd006e 0xc601b83ed01cd) (w 0x3c27385bf0ffd 0x23e78e83d48077 0x1cda01dcde30075 0x1c6443386f90cc6)) (q (w 0x207418d81db12d2 0x30ac08e8e7e815f 0x2c60ea81d102be 0x37c15380431229) (w 0x19244a340b790be 0x12ea05cc22b0f1e 0x376372847f022a 0x1eec02180791229))) (q (q (w 0x1bec67480b901ba 0xa340ea80b110ce 0x217c17b86e5015e 0x14a40ae8853103a) (w 0x2dc5a680cb10ae 0x75c43280ad10ba 0x140427f876d0832 0x2b6007855d09ce)) (q (w 0xa340ea82450f75 0x2b425383b7015e 0x215c294815d0aba 0x75c43280b70196) (w 0x140427f876d0832 0x2b600784e70076 0x219c37c86631611 0x76c07e89690e32)))) (q (q (q (w 0x1eec0ea828d0636 0x75c0ae881d1a2e 0x323417b800f09ce 0x215c29480b7015a) (w 0x1db420c88650196 0xec0eb850109fe 0x162056c00f09ce 0xdc42e885708e6)) (q (w 0x3c27381d7015a 0x219c7168be280b3 0x2bc0d28024815f 0xb74431803710ba) (w 0x2b402c8529056a 0x13fc3b684e703ae 0x96007803b0a02 0x18a42a4827f1151))) (q (q (w 0x1d743c687cf0886 0x17540e387750ef6 0x11440558a4d1b92 0x3a1435086fd0dfe) (w 0xebc07b832b0b06 0xec3518cd48077 0x12e201dc32b1d0a 0x67c4df83211c66)) (q (w 0x217c4b489a50482 0x3c273858310a6 0x12a202cc02510b2 0x10a44288257030e) (w 0x2d345e481710366 0x110c2268c43016e 0x67c4df815d0a9e 0x141402c886703ae))))) (q (q (q (w 0x160c429881d10be 0x9442c800f09ce 0x124c1fb8eae801f 0x1664f78154804b) (w 0x2d746aa8d1f0729 0x186437d80ab93ae 0x70c0138c3c815b 0x163c2cb86a5062a)) (q (w 0x17241d18a9c815f 0x163c05785790a9a 0x2c63cc825e815f 0x3c42d85e50159) (w 0xd72056c85f10a6 0x186442d40b781ee 0x18e411f40b9801e 0x275c1a880af0eea))) (q (w 0x180c429885f038a 0x219c36e866d0dd2 0x1a7c74d885d015a 0x163c3528c3d004e) (w 0x17941c780b90b2e 0x3a42056c00f10b6 0xdc42e885b0c32 0x2b60568865001e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,1805979735667294212),(6,119860593524869),(7,1876136),(9,119860593524871),(11,119860593524883),(12,140200551669881),(14,38085332759453619827482644),(15,262463237892195274617109348374),(17,29138400387077),(18,3911124119327598706708),(20,8121024599),(21,4026966021),(22,127008962437172),(23,7674638256168252850309),(24,136904298946775),(25,434193),(27,2040039),(29,8449086220651964416053),(31,7584129116),(32,59243416400315122732539956),(36,4464575992131244785671),(37,1040433780048076967),(39,32039153918684608174850087),(41,15571132469),(43,77078208492391849992101975),(44,73751411773994994248482868),(45,1026907036435193956),(46,9408924972660920205351),(47,468430990793367584),(48,8412422443576889213028),(55,1148541614736203933),(56,14610298719827592052753),(57,1071984270166769830),(59,62126098341920),(60,222655533981702),(61,42374010715946587046437488984683856004),(64,67076719624269),(69,12819243040),(71,14647183212871793786898),(77,42207978933214922353554044360693432480),(79,1080950232232017972),(80,4685981958661636407358),(82,9445881521099398504670),(85,314473646385435443713417191490),(86,14429782129),(88,17614380567315887108058750832987373634),(89,1026944424930476065),(90,62870636581019528467644549),(91,6778429445),(93,77380661402831324217827543),(97,609133602643964089856338354214),(98,69822679785504),(99,144297005627761386033050434917945397387270),(100,1270064574820999191),(101,15100485719),(102,8523726907),(103,8523669551),(104,4685981937767962550278),(105,572023680042459191),(106,270233571774595084),(107,7896026165962896482324),(108,1126023616599310493),(109,9445746394416463192209),(110,999917328065290387),(112,47830903529491),(116,122406174453914507237548038),(122,6376087612),(124,86321663205428),(125,86321663090740),(126,103915459944500),(133,16644489269),(134,15033876533),(135,25994340335139282386731012),(137,66497856775238581174181940),(139,139654083846231),(145,31435797858564309906595860),(147,18611342124024137111215696695056064544),(152,72845344589573134576918664),(153,1842008535169499144),(159,117659019452520),(160,1148538315999994006),(162,819734300642770964),(164,224854557515808),(165,3911164660521277587476),(166,73751042816591677388529716),(167,1148550411231813822),(169,95119098552372),(170,9002857882567748780084),(171,16712114228),(172,633902378212016725990781419735),(174,16443547700),(175,633902378027459205012183679138),(176,92919806599220),(177,130307430523052),(180,1819524075560075296),(184,1010192925890979660409793429548),(185,18777536198221792527885992874081648684),(187,68007870329103000978653317),(191,12282306612),(192,1144038014772559993),(193,1013427574372507676),(194,8302016735549635264633),(200,9408947489558740271319),(203,7584096285),(204,6509797393),(205,53330475188253),(213,1842008535035191302),(214,4990062092083231698629749809348616),(215,2555860942180513008015369606545454),(216,1966243),(218,1080963975791214646),(219,12550823988),(220,34088887181333),(221,67294743415103637411727715431889600544),(223,314473645795076574162090213437),(225,1315079681447600132),(226,925773),(227,1315106069726666756),(228,9002853371271070253108),(229,1010192925890939128013147095084),(231,125905424130100),(236,508967238281003087),(237,851275997957562420),(238,2150175605558739454832277765660704),(239,1035951623715627110),(243,42540387359063845367267926364443574487),(244,74357830281905344559308969),(245,45084540411927),(248,257522057164172486074785931268),(251,16711483489),(253,1080943081916432416),(254,4868323061667661521313334088073349),(255,57179973910533),(256,1035927981531652230),(257,16711491636),(259,5838921781),(260,3691151367),(261,549501283926122529),(262,490925348289355796),(266,10847144912743133528070),(268,4095641094161963606038),(269,30527812149698488684322820),(272,9408924968808736563305),(274,468429893160804397),(275,69826572156983),(276,67077793423437),(277,1819524075560099884),(278,9445881520549575532763),(279,102266259734690),(290,118208037281844),(292,4949474988141426546028659145416852),(293,29140078297108),(294,136904230830134),(295,42374213577181429352227435052864430230),(297,15906668685),(305,8188108845),(306,61026586763311),(307,631425288912419899384035377314),(308,604171564735598771315673407509),(310,8707750515283405938852),(311,172882053798822848574626307808197697978412),(312,69521425950599287018021011),(313,224857241919534),(314,6510272580),(315,981900731069595794),(320,368657),(322,990879889488748561),(329,15436669071),(334,5192928282312693409316949128880180),(338,1315106070464995332),(340,77077913128302342915104820),(341,8412422444675662381108),(342,5570469908),(344,8523620439),(346,1121528813736173783),(348,1819512527668027438),(352,5192893613643884288457756852420768),(353,123151745196053),(354,30225580708310576799989764),(355,10469416981),(364,1040457421158686772),(365,4868335444997432160694707304972433),(367,9408879927867479441540),(368,62129185521717),(369,1008923972396187744),(370,105014636109975),(371,609133602681357466565870018613),(372,9408623198495906701364),(373,70126147164345635039248436),(375,16846266460),(376,5192928282312693481392688195829852),(377,77380661380305079072579744),(378,72845455256526777952116878),(380,9408852910117939150934),(381,1085494519158644788),(382,38387564232380474408632386),(383,508966138500743185),(384,8892375604550803234868),(385,274854729019061315146927759404),(386,1013431426018943109),(389,1112515566226948150),(391,262474420603587151727434194965),(393,1026906483658760242),(394,6778806325),(395,571990141984759834),(396,72543961599320227121758308),(399,2292174748450272631196984434417670),(401,631416521395998294261552521268),(402,31435797858564309906620436),(406,262472306053440095837630251028),(409,628946084324486453285314863249),(411,9445881502405955821775),(412,42373828151974209093475267007879454772),(413,5172564143276018026594486747013172),(414,69520577224711166858862737),(416,42207857213995476752897974104795234439),(417,11275272294),(426,38085074311363111413989420),(427,75264524615085071064031439),(428,1376412),(431,633902378359595186575514108066),(434,9408839372927153684625),(443,80273342496835),(446,3911083585281550499844),(448,887298196832829572),(449,896305396087570564),(451,124804368744580),(457,88255422209552704338296836),(459,1819524076030214197),(460,314468810054886610900305330238),(462,13691822212),(463,1026940575633998021),(464,15302434948),(466,53332622925856),(472,56630687752199),(473,12027736550504854511622),(476,8523472967),(478,69825968332808),(479,1144031961552568375),(483,9003051565391419875492),(484,277331515939669825596911108140),(487,77380661380308926557970608),(488,8523489359),(492,468430992873914404),(493,77380144830940816575168676),(496,15053020595190753755202),(498,80273342496881),(499,9408884439713444389047),(500,62126568210477),(501,9076811514592278274183),(503,66528037625957),(504,77077913371531361771659426),(505,77380661402831872966623394),(508,77078097897519442973646900),(509,5172559195142712144406017662394420),(513,9408924968811823866001),(514,9372026979814159990876),(515,483381),(517,21103948881978190468940754798015512598),(518,9445818456959444689053),(520,1613965),(521,8707903660210255069236),(522,572014334059495469),(532,1842030525603495980),(533,1117016417008582684),(536,9445881521099734106319),(537,7637744768020833730696),(539,57181383139364),(541,117658213859389),(542,13429779186394455253036),(543,131956026753228),(548,123314603042287727034376258),(552,127558717546549),(566,13540410107939457957927),(567,32040260813413118392713220),(573,8892375604548789968948),(576,1148548762098712766),(577,119861130453138),(579,1080987620459790493),(582,8560320682279045922876),(584,83016819294246),(589,1031444175261311109),(598,73752924452052736723288116),(599,72846562322414615743881385),(601,999917878962077846),(607,4686022467965317193775),(612,6509723656),(615,262466865186185473316020928556),(616,53330475081745),(619,77078282306397989200248994),(620,9445746394416664912029),(623,5172623587974540044272982874652829),(625,172882219932039913293757317620363153563692),(656,311992929939422362203222278210),(673,74357940935341591244529842),(675,38387527320874627260465212),(678,161085232005129),(684,6778486837),(693,827445),(709,2150192940648704214791291052507140),(710,14610298733023677939778),(717,1040435979809603719),(720,1062977070777794724),(725,9187577559522687508649),(727,572013232198762549),(736,1148554259388375255),(742,6980149325),(744,57181383303245),(770,827421),(775,32040297616812779986280454),(776,554003234286264358),(777,53331481591825),(778,468430992672546863),(781,1148550411231920273),(782,77077913344508114605678737),(785,8188108877),(788,13429734148748914294828),(793,131957302001868),(794,131957301805228),(806,69826572115985),(823,67103315912816914985099409),(826,9445881507354093682848),(836,4949502224636011730343805072965789),(837,6509994006),(839,8187953229),(840,9150598491985956544632),(903,56630687809591),(926,1153061708313116862),(927,131951194325124),(937,1751936540138848260),(940,1787965337157812228),(941,9445881507354093748381),(942,1751958533056086060),(943,1823994134176776196),(944,1842008532686258180),(945,3911124117678197342214),(947,279253416822448149),(948,3186971),(949,3219739),(953,3350811),(955,3252517),(957,3350821),(958,3186983),(960,32039854985043497655394336),(962,3350823),(963,1769972931565568044),(965,1783483730447679532),(966,14352044320389790793794),(967,1819512527466643500),(968,609136020865056176677292982406),(969,33853833920188962826453008),(972,14499618272979467206722),(973,14942340130748496445506),(974,3959873568),(975,57180980633668),(977,3252551),(981,14610298737421724516418),(982,745540),(983,3318111),(984,2271892347914856037619194541916176),(986,80273342496875),(990,1026900988382969956),(992,1143994578694602878),(994,963850593599782998),(1001,819735405523927094),(1003,1035908187637710950),(1004,1008886589873487968),(1007,9076798003793396162710),(1011,6308945975),(1012,657604719426961424),(1018,108308875436111),(1022,77077913344507014758506641),(1027,3837377668281373466660),(1033,7583809581),(1037,6510051376),(1039,32040076422542923026513986),(1043,544992186539229222),(1044,631423777164660360175984369734),(1047,18777495633400469678147806670021476400),(1048,544992186538844167),(1052,9408924972110828724393),(1055,572015433638223927),(1056,180241),(1058,8187789357),(1059,1040449722765156487),(1061,15053034108739421585474),(1062,77078282310919730769502370),(1066,1117012568181407864),(1072,57181383393316),(1089,89618654371945),(1095,495453140528062471),(1100,32989040254996),(1102,7584129041),(1107,3691421725),(1109,139653278580805),(1110,7583809553),(1112,8855464076159304409142),(1114,1116972980930379896),(1116,1144039658134380649),(1139,1153061708849963198),(1144,7423673912400549873440004898406470),(1153,8523595838),(1155,7248511044),(1159,4026982453),(1161,3837386676579804168214),(1162,477432143270805510),(1165,1071984270166614182),(1166,47832447057940),(1167,572024230469492798),(1168,1153061708313116883),(1175,9408839395470833500310),(1177,544994935452770372),(1178,495453140528439366),(1179,262472306053458114634320543810),(1180,77380661380308377741394082),(1182,8523726942),(1185,1026920778719633462),(1186,277330608876338710703568863248),(1187,8523726910),(1189,224854557237254),(1190,8523595831),(1191,827469),(1192,30240126828564),(1193,57179302330373),(1194,262470492037476332793191841836),(1196,572019281996005438),(1198,8781695141206178586793),(1199,7248248861),(1202,30830781591473530024927238),(1204,8523579452),(1205,69822679744544),(1206,69822679760934),(1207,1099005867796832419),(1210,62128917299232),(1211,127558852305022),(1213,2271904730338006202848682145497134),(1214,549501284328996941),(1215,69825297047590),(1216,34088551882790),(1218,17614360195764021198591594200123359236),(1220,32989040255012),(1222,12684574828),(1223,572019282062991408),(1224,6778749010),(1226,69822679785510),(1227,468430989786751023),(1229,76774980719648480066453646),(1230,62129387118612),(1231,34088551882759),(1232,15905800284),(1234,8523710556),(1235,91817744195634),(1237,117661570228358),(1239,1080989267109191734),(1240,393245),(1241,9445818464106941382829),(1243,3691421716),(1244,450613),(1245,6510067772),(1247,7584096348),(1248,633898146676441616215547707565),(1250,6510067765),(1253,67077793030189),(1256,1148555905367113890),(1257,3557163040),(1258,51682885550135),(1259,8188207149),(1263,7248584796),(1264,30240126844950),(1265,10133700616),(1266,6778748948),(1267,9408924972660719100111),(1270,73753035317191151377662044),(1272,6778789941),(1274,314473646348514929019759984672),(1275,9408839379524223475862),(1280,9003056068993060470876),(1283,125356539945014),(1287,6510313489),(1288,553977392339886100),(1289,753717),(1291,794677),(1295,925793),(1296,7248510996),(1297,62129387118652),(1299,6174695484),(1300,6174572604),(1303,1148538865957093533),(1307,6510313552),(1308,98531291680774055686422596),(1310,8707908163809546305556),(1317,69825297104947),(1319,47834259308599),(1320,6510272565),(1322,69826572492892),(1323,5839044663),(1325,14942159954874275610630),(1327,47832447205414),(1329,391851654179504150),(1330,314468810017979606455774847022),(1332,30240126795781),(1333,7583793169),(1334,62870636653085369849487502),(1335,50581561843732),(1338,1148553160883421371),(1339,161085299392611),(1342,9999974482),(1346,712733),(1347,5838905373),(1348,9445818464106941358256),(1351,100066027552789),(1352,1085494519158989007),(1353,8892267488468502978696),(1354,14905478176593353826336),(1355,4026769428),(1358,66527232049160),(1363,9003042556540749717573),(1365,314470321470415540720478142508),(1366,4563836957),(1368,544997684097597508),(1369,745532),(1370,4990069519723467428909853051265186),(1377,74357498236005660521848887),(1378,1044962115666501687),(1379,1080981565830127687),(1380,56630687973398),(1381,1148518522240155671),(1383,62129386848273),(1384,33854018585804027250196524),(1385,9408852906269715513494),(1387,67102135271651103778979985),(1394,72846082459336082153635976),(1396,66528037609532),(1397,53332153065494),(1398,604184865318429917036764512392),(1399,100066027610166),(1400,633902378211998707192077582498),(1401,126454307012669),(1405,69827176136751),(1410,6493974569610130817105),(1411,468427692862636064),(1414,37387422310420),(1415,1787965339640979460),(1417,62129588469808),(1419,3173137251242355195924),(1421,4161200147),(1422,6510305348),(1423,69825498669088),(1424,391851654649405462),(1427,60480052568151),(1428,1080933736537448515),(1429,77078245489489180878422206),(1431,69822679752751),(1434,1819512527802261548),(1436,8191322747111268819079),(1438,3557064723),(1440,1148555359906676919),(1441,876604),(1442,69826572492860),(1443,876636),(1444,468430992672677956),(1445,53881573171255),(1446,753723),(1447,9408965508355497582782),(1448,1117010915222388856),(1449,69827176046639),(1453,30239858483222),(1454,884795),(1455,15053020599040051101762),(1458,88859885128367218314625047),(1459,468430992873742368),(1461,468430992672809039),(1462,77077913376038260135559344),(1464,468429892825489444),(1467,53332622934095),(1468,217709476692000),(1470,572024229395554336),(1472,8523309088),(1473,486445941139210300),(1476,32439284416550),(1479,77380403053828803833544849),(1481,972895727079120967),(1482,572024229395554366),(1483,7181500517),(1484,7248535643),(1485,8892262985418631422092),(1486,1085494518219399313),(1487,1116993323036344440),(1491,34156176145638401780121606),(1492,1148555359436914863),(1493,69822209974304),(1498,57181383213061),(1499,56628540227631),(1501,633902378211985201893505482950),(1502,1112516666678870180),(1506,1769950940997263366),(1507,77078245480472634096861318),(1508,6510329888),(1509,3837377684226439749664),(1510,53332622442513),(1511,884827),(1512,6644531220),(1516,7584129121),(1517,7248552027),(1520,633902378359595187678180262094),(1521,69826572509246),(1523,5192928282312693481398185753854097),(1524,53332488675383),(1527,62129387118645),(1531,125351036895284),(1533,8264961069979492081717),(1534,57181383442509),(1536,1026900988382969925),(1537,77077913394052657503928489),(1540,572024229798355023),(1541,6778748933),(1542,1076485112491466790),(1543,131407076188294),(1544,508967238012543024),(1547,1148550411634614491),(1548,8892375604549394137252),(1551,62129319985231),(1555,62870636653085369849487496),(1556,77380661380303427321823394),(1557,1148522920622260345),(1561,1040413),(1564,827483),(1565,57181383442468),(1566,6778667028),(1567,53332421566496),(1568,62128917159968),(1569,6174384160),(1570,152464114761132892237933292391890264653832),(1571,131948576833633),(1573,125352446664771),(1576,548917),(1577,131956697145449),(1578,77380144857964063606808745),(1579,1946337300),(1582,1107986124787589149),(1583,2039875),(1584,69826572509278),(1585,794691),(1586,136354475212853),(1587,6509740052),(1589,549493036112338997),(1591,9408852908469007302810),(1592,1153061708514443439),(1594,279808000370424893023302664236),(1595,628947897750361596845895303334),(1603,7248191508),(1604,9445881507353825247377),(1605,9076798002144061571207),(1608,69826572509239),(1610,9187577559523157352663),(1613,47832447229984),(1614,633902378359608698477062373582),(1615,69825498636343),(1616,9224480056518695862323),(1617,1130525566757953671),(1618,4161241117),(1619,507933),(1620,69827176546359),(1622,8302034751047588880529),(1623,69822679760918),(1624,83021651173429),(1625,69824827285557),(1626,62129789796369),(1633,59243416400319521383055493),(1636,6510116924),(1637,131956831363177),(1639,9408960997608910422173),(1640,136349911810069),(1646,9408852905719624155286),(1647,6912925718),(1648,4161011741),(1649,77380144799411770892746909),(1651,508963937866604583),(1654,9003056068993060470933),(1656,4685981958661636546582),(1661,9371959419221404950654),(1662,2576128491667288936085707345477676),(1663,544991085618315332),(1665,1013429776952729733),(1667,1315079681447600149),(1668,1080990362929848399),(1670,1144014369366442037),(1671,549700692219197857197966205078),(1673,1008926177124515936),(1674,13691822215),(1677,8744747577974843482260),(1679,4686022496006420889679),(1682,6510067760),(1684,119687567288493311217205314),(1686,8707908163812231250052),(1687,163857),(1688,7674566190327542120583),(1689,1819482839713095684),(1690,47832917008437),(1691,7305658333200229924999),(1692,9076870068535266394151),(1693,1071983720276615337),(1695,1148550411634647206),(1697,9076870068535266394247),(1702,3556950024),(1703,1117016417612955768),(1704,495453140528324659),(1705,1787965338097451026),(1707,9445881521099398504638),(1708,70126220505415531538866198),(1709,51682885427238),(1715,103912372101168),(1718,1148550411634647238),(1719,47833453936695),(1722,1787965339641053204),(1727,8523710524),(1729,2150190453584585946954439795556356),(1733,144296838723706290810587421937615167987716),(1734,69825901322327),(1735,262463237744594295481530769412),(1737,794704),(1738,3911115110478472429574),(1741,1783483732796751938),(1746,32039855003058992589193222),(1748,311992929976338370547667230786),(1749,837764099563708551),(1751,1035947774888738918),(1752,9408924972108949561510),(1753,91812912316438),(1755,9003096601389706879145),(1757,1085469776657326242),(1758,69826370789398),(1760,140200551743650),(1762,6494042131851214160008),(1763,139648446742549),(1765,572024230469156911),(1767,572019281996062807),(1768,123155772080149),(1769,119989724974421326877351959),(1770,56825896815999337094086789),(1771,136349106503713),(1772,136349106503689),(1773,74357830281905344559308966),(1774,9150620954450769625110),(1775,1117019159478853654),(1776,9150598490336890331256),(1779,76774980719650129333895310),(1784,6778789975),(1787,6510231572),(1788,1013431426018943123),(1789,6912925751),(1790,9408915964910768808070),(1791,32039965665502441817620524),(1792,5172633493308612027649046307143830),(1795,8855464099249048592480),(1796,631419546256495266526410383522),(1797,74962108724252676436459620),(1799,123155772080161),(1801,67102135271651103980306574),(1802,9003096605238333579428),(1803,314468809833471633322033012780),(1805,45085413138452),(1810,77379554490089513927573649),(1811,1842034377115516977),(1812,125355600846953),(1816,1144039658134380631),(1817,6510190624),(1818,126459139006569),(1820,1035927977974374454),(1821,1026943868463816800),(1823,8560329651539981877303),(1824,1080963974248079414),(1828,8302025743848468381841),(1831,69827176570927),(1834,136349911810081),(1835,3557031941),(1836,29139205857288),(1839,3557007377),(1840,2150098842696874529921138170052612),(1848,1144040757646008425),(1853,279806487847933670800211755014),(1854,33249297426088228964261943),(1855,633902377990552206066352316566),(1856,876598),(1859,876597),(1860,69825498415159),(1861,1103503968993730758),(1863,1044961020785106964),(1864,7248601189),(1867,609133602644441471966393925640),(1874,9408884439714182652111),(1877,604184865318429918686031954053),(1879,3911124117678197047316),(1890,139647641436193),(1892,5192928280801130306443336580513926),(1894,6174507028),(1895,1144032512986611838),(1896,1076479072627450006),(1898,3984965149812410785837),(1899,8121098327),(1900,67626206666772),(1903,819735405523927093),(1904,3691249671),(1905,491549),(1906,29),(1907,8560329707622524969126),(1908,1148536114761842854),(1910,75264524615086170844102863),(1912,572010485164728352),(1913,7674638256168252833927),(1922,633894821650777292973083459718),(1929,8191340761509778399374),(1931,16040058974),(1933,999917328870719671),(1934,218257487446025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e34057c79f16ed 0xcbc01381c30eea 0x33244a7849310c2 0x38a458e84f113e2) (w 0x214c42f81f710ca 0x2e6007885b071e 0x216a073c2411da9 0xd0a07bc00f129e)) (q (w 0x3c42d8e290bb6 0x69420682c0822b 0x2b443187490a5a 0x2e442c84bd0062) (w 0x3c403c8d32823b 0x21046978831026f 0x49423a8c448287 0x20c409b8325091e))) (q (q (w 0x4de2bd8b4907b2 0x123c09580210b15 0x162c3bb858c830f 0x4dc0c380f10386) (w 0x2b4429885f0286 0x15ec5a480f70172 0x24cc08a83d9047a 0x216c08e8865071e)) (q (w 0x162c247411d801e 0x217c08e80f3016e 0x15ec07b838f10a6 0x2de08a800f10b6) (w 0x401083b31539 0x1e643bd87a10726 0x1a9461d847507c2 0xf5c20d8a9c8003)))) (q (q (q (w 0x474010821a823b 0x30ec2c7823d0002 0x1254429885f0d4a 0x3dc007885b071e) (w 0x2dc42e803710ca 0x214c0f841b3822a 0x216c61e8027071e 0x86a0e0c115001e)) (q (w 0x214c0e0869f04c6 0x216c0d98c3d004e 0x1a7c13141c1801e 0xf843bd83930386) (w 0x9c3d681c1023a 0x3dc1c7885310be 0x3c42d81b3187a 0x2dc42e803710ca))) (q (q (w 0x13442041c1822a 0x366c4a287a30766 0x29c0548374809b 0x29c0268a9c814f) (w 0x1e8c3d98a3908b6 0x1363d68d9b0f32 0x1cf42e982e519b9 0x14ac3a386531242)) (q (w 0x1b841d183b910ce 0x1f843fe8866814f 0x29c67f844707a2 0x164c2bc8437009a) (w 0x6cc24584e70382 0xe3c24a885310be 0x2b4431800f10b6 0x219407b80b910b2))))) (q (q (q (q (w 0x45405b885d006e 0xadc24286aa809b 0x2c3451485870e1a 0xe3c1958b83100e) (w 0x454007885b014f 0x1c4c249404d809a 0xf843c28b64815b 0x1bec28b85190c46)) (q (w 0x2b24428805710ce 0x4541d48a4f0932 0x15ec239885310be 0x32c432803710ba) (w 0x3c42d804d10ae 0x2194714813e80af 0x13402b885903ee 0x3b4091400f801e))) (q (q (w 0x3c1ac404d955a 0x15e2988e24801f 0x2de42a80371b5d 0x236a05cc5ab001d) (w 0xd3465240f7972e 0x267c3074115902e 0x4fe0848cf08247 0x12fa0d9c6dd07e5)) (q (w 0x1ac45a41c186a6 0x33f20e8c00f00da 0x31844be80cd069e 0x1bec4eb863b17c6) (w 0x5fe0bf800e83ab 0x9520e6c1cd001d 0x17ec00741d78c66 0x7de27382f083e3)))) (q (q (q (w 0x3a10dc1f3001d 0x18d210ec52b07e2 0x15fc1e3859f0736 0x25b211cc1d30be2) (w 0x359c0aa423f9a72 0x246c085827b0d5a 0x90601b82170b96 0x1ee45af84c70a39)) (q (w 0x414587848b0ec2 0x25b416b84270d52 0x2c6c12081e112fe 0x18241a680031c7e) (w 0x15fc1c48035007a 0x34ec0e9801b0be2 0x2ef414d823e8483 0x8fe2f8857f05b2))) (q (q (w 0xd3411f8241128d 0xe8c1df423f83a6 0x172c03986e10db6 0x235c2788be880e7) (w 0x1b8436d88c90302 0x17a465a87ea8483 0xbec12388c5016a 0x29d470489b90826)) (q (w 0x2c52b88c91012 0x10d421c83a303a6 0x17c412085c9085a 0x172400389ab0afe) (w 0x15fc2f880350482 0xb440ae8ca08487 0x14d43a083451302 0x235a12bc47d0e0a)))))) (q (q (q (q (q (w 0x69427382fb03f6 0x5b402581930346 0x5740ed81c902ca 0x95c40c813d1372) (w 0x2c12183b5001a 0x1cc0f781e103a6 0x15fc2f882410b92 0xe601e80390736)) (q (w 0xb4416a834b1b1d 0x5b611882eb0532 0x20641fc84ab14e9 0x2e220fdc1c91012) (w 0x12c175816d0532 0x6c0ae8a5703f6 0xe8c69d800303a6 0x1cc0f082410b92))) (q (q (w 0x1824085857f0be2 0x34ec01b803d0072 0x4141624039847e 0xe416c89e10202) (w 0x160c11f807303c2 0xc00d85f10afe 0x13ec24940399a76 0x229c16c838901da)) (q (w 0x4143a940398072 0x11c10a403d8202 0x1df401e89e11a9a 0x173a023c2a50eea) (w 0x28f2039c5cb1bfa 0x74c0798a210c2e 0x241a076c4f10be2 0x104c30b838909e2)))) (q (q (q (w 0x3b607682d903a6 0xc243a084ab178d 0x38240db83f902aa 0x1b6c3298d6d109a) (w 0x57467680070016 0x15fc2f8830103a6 0x126c23e89aa83f7 0x2a442414215800e)) (q (w 0xc34365821507da 0x2455a85c9036e 0xc0416c815d0016 0x225210ac57f0be2) (w 0x202a11fcd7f0482 0x13042b688bb150a 0x126c23e84db09aa 0x1a0432a86830d96))) (q (q (w 0x8540ed81b7061a 0xc6c11f81e9156a 0x57416c80ed006e 0xc040e984130c2e) (w 0xb42f8857f0016 0x6dc55a41e983f6 0xc040f481550d7a 0x17c40ae8ced0016)) (q (w 0x5b20f4c57f03a6 0xbac14c896d11ee 0x221c0658884842b 0x23045ae816c847f) (w 0xc11f82d50212 0x8520b6c2eb0532 0xd1c25b84bb0b82 0xdc16a82d101fe))))) (q (q (q (q (w 0x78401680030036 0x1af416c803515da 0x33b417586c90532 0x17c42bf81d302ba) (w 0x139409e8802842b 0x14ac27384fb0936 0xbf444a89070cba 0x221c44688911c82)) (q (w 0x18e41c4802d0006 0x1b2436185c7042a 0x2bb40f0816d05d6 0x7a411c82d9006a) (w 0x57467684130c2e 0x6c076802d03a6 0x346a0b6c57f0be2 0x2b3c40187e50352))) (q (q (w 0x390448384e709f6 0x5b401c88871122 0xb407681e90472 0x15fc2f8815d19da) (w 0x104c30b82d90712 0x4f440b403983a6 0x241c27384fb09ca 0x17241da849b0a46)) (q (w 0x185c1c4857f006e 0x23fc2488cdc82db 0x5b42e3803712da 0x5b60f080371126) (w 0x1b240b68a5f118d 0x78435e82990d86 0x5746768aed05d6 0x74c20982d9006a)))) (q (q (q (w 0x17c42bf802d1126 0x3b601b80ed11aa 0x15fc0258dbb1d55 0x27b20b6c00b0be2) (w 0x5b40e4881709f6 0x8e40fd88ff0df6 0x574676803901da 0x74c2f8857f006e)) (q (w 0x3cc156848e8073 0x3424d8c1881db 0xe42f8805282db 0x11e14d80468073) (w 0x22140f4c2ed001d 0x80e101800e83f7 0x3a10ac45905fd 0x1aa461e42398bea))) (q (q (w 0x9cc5a98baa8483 0x2c7c3cd83e102d2 0x5a637d81a10c26 0x3a0d0c161001d) (w 0x7d4007424382a6 0x73e0e7800e83eb 0x152a0f7c1ef001d 0xba212bce330a42)) (q (w 0x97e54982a9184e 0x127c0f083a31b61 0x14fc45d81091ab6 0xdc085426b8a16) (w 0x2c3c42087ec851b 0x179c6018bb508ce 0x344c46586170f16 0x36dc38b82310746))))))) (q (q (q (q (q (q (w 0x1c1442685c91d4a 0x2cac24086af0df2 0x233c1a2834b068e 0x36ec01b88d51136) (w 0x1b6c13585f514ea 0xe7a14bc8330ca6 0x1b466183390262 0xe40b0c16101f6)) (q (w 0x9145ce88470fb2 0x64c0ce880b0fda 0x36ec14b8371194a 0x194c36d826b14ea) (w 0x5843ec40399066 0x36ec5ce81a3108e 0x20cc32986db14ea 0x374c3c54161848a))) (q (q (w 0xdcc0d6827d0746 0x1fb40ce80691082 0x233c46585e702c2 0xdc46a86db1136) (w 0x202c19783210bea 0x9ac32980390662 0x34fc17d804a82c3 0x1b6c1358a7502c2)) (q (w 0x3ec0aa404b8ca6 0x21346a181530fb2 0x2cac24086af0d86 0x202c122804b068a) (w 0xa3401c831b0662 0xdc36d86531066 0xe6443826b0bea 0x172c1d181e114c5)))) (q (q (q (w 0x172025c1090b92 0xd146b782d70746 0x194c084804b0902 0xe445d804b8db6) (w 0xe644385f504d6 0x344c3998c551855 0xdc46a8535095e 0xe42fa83e70ca6)) (q (w 0x20e435f86531682 0x194c5a0405d8072 0x54e01c88390d7e 0x54c2858acb093d) (w 0x246c1d1805d1176 0x17d401c81f312ba 0x22c54440398ca6 0xe4007405d8e72))) (q (q (w 0x22e2138ad08073 0x54e3518a4b1952 0x5860b7861d013d 0x1fe20d6c19f1c1d) (w 0x1fb20f9c7eb0196 0xf7428e426b833e 0x25bc029815c84fb 0x1cfc0f88381073a)) (q (w 0x85c007428d8742 0xa5e2ff800e842f 0x28a4151c31b00b1 0x13c41518cc8854b) (w 0x22645db82b88547 0x3b8434581010ebe 0xa9e14d819f1cae 0xbe213bc01704ed))))) (q (q (q (q (w 0x1d1411642a98a56 0x9ae0ce826a845b 0xbca05dc6dd0175 0x2403042ad8e8e) (w 0x64636e819080c3 0x15a159c1a71c91 0xdc64e4057834e 0x9c623f8270856f)) (q (w 0xd7a0afc74702bd 0x181c1e442bd8dbe 0xb1601b8b2a8583 0x25ea166c37b12c9) (w 0x182418142d98c12 0xb962f28a2285bb 0xc8a0acc6ad02b1 0x1b6c03942ed802a))) (q (q (w 0xbce2ec88f080e7 0x93a17bc53909bd 0x1bec57d424f8db6 0xbfe0d1833a85f3) (w 0x472180c1a307f5 0x2741a0411d8bce 0x8e0788022813b 0x1220f3c6b703cd)) (q (w 0xa3c00740498af6 0xa46148800e851f 0x3a181c5f1001d 0xa2c0074295852a) (w 0xa26144800e8517 0x3a109c213001d 0x1b40074205840a 0x1ae035800e80db)))) (q (q (q (w 0x3a108c211001d 0x74c00741ed83da 0x3e107800e83a7 0x7e1b9801f06e1) (w 0x168a107c17f0fa5 0x173a186c15d039e 0x3cc0e143238436 0x39c60589e50ef6)) (q (w 0x332427883e1086e 0x39e2f387ad0b9a 0xc8a192c1f10619 0x3cc74743238dc6) (w 0xcd639f81f1051a 0x172219cc5e70f79 0x1cfc32989770706 0x156219dc7c1070e))) (q (q (w 0x3cc1c78e91015a 0x1ef419c80a6815b 0x7a476f40a7866a 0xcea053c0a7116a) (w 0x1c6a19ac73f0472 0xcd219dc4f50c4e 0x29c101433f8db6 0x194c7644341916a)) (q (w 0xd343e087470e7a 0xd1409680ff0a5a 0xce461d43438e7e 0x1de41928d070f7a) (w 0x4bc19786a700f2 0x1cfc1bb837105a2 0xd040538387051a 0xd461a1812d020a)))))) (q (q (q (q (q (w 0xe8c2f68a9d0f79 0x1cfc37085d30b96 0xf4a1acc341070e 0x17842d883251802) (w 0x251c31c83590fae 0x29c1c3828d0e7e 0xd440f083430682 0x1ef41c780c68687)) (q (w 0x7942f08325025e 0x1cfc3da837703c6 0xd040538387051a 0x641c140c786a2) (w 0x1f5c32985d30e7a 0x1b743a3852b018e 0xe1c39f83430f82 0x83c1a881e10682))) (q (q (w 0x2d4c3c94019814e 0x83e053817e818f 0x2ff461c83a70f35 0x15ec5b389350f1e) (w 0x1f5c31c8c43169a 0x186c19a869909ce 0xddc38e86dd0e8e 0xd0419c87bd0f6a)) (q (w 0x18c0d380c104a6 0x1a43f4829508d2 0xe1c0538019064a 0x31a1a1c73f051a) (w 0x1bec4b58b8104c6 0x83c3e983430f82 0x1ef403483e50f6a 0xe1c0538019064a)))) (q (q (q (w 0x245200cc73f051a 0x414090832d09f2 0xa8413081528687 0x102c0a9c2d305ae) (w 0x251c42284270686 0xd0e37d834d129a 0x1f0436e83350fad 0x29c0bf87d30686)) (q (w 0xf941a084950a8a 0xd4600c83770f6a 0x18e45a4888f06f9 0x17342bd89911816) (w 0xa543de82f1071e 0x139c1a885e1064a 0x1f0436e87470c36 0x1fa4234852d0686))) (q (q (w 0xddc0bf819d0fa6 0xa3439f83e50f6a 0x12541a080a7070e 0x2de200cc0190a8a) (w 0x1245b382f18eb2 0x20fc37083348687 0x52c07283430fae 0x1ef419c8c0b033e)) (q (w 0x1cfc3da8377064a 0x29c2788387051a 0x643ec820f0fa6 0xc9439f420f8682) (w 0x29e0538387051a 0xac4146c33f0f81 0x29c3de85d90fae 0xd0401480cb0fb2))))) (q (q (q (q (w 0x54a053c20f0f8a 0x1bec1a68ca904c6 0x203403087ee82a7 0xa540d48ae480c3) (w 0x73410b42b180fa 0x1b406043358522 0x53203fc07f051e 0x53636186af01f6)) (q (w 0x37040bc80fd1ba9 0x1a5a0bac0fb02ea 0xdc472417983e2 0xa2c117433991e6) (w 0x64c782433f8522 0x142c6458e8b018a 0x32543598157129a 0x1d2436b8037052e))) (q (q (w 0x12f41ab4351897a 0x76631e81d886af 0xb121acc32707d1 0x2e4c050435d868a) (w 0x984307435f92b2 0x4ec6d5834086ef 0x4ee0c5818f0272 0x62e1a682270a8d)) (q (w 0x3b9a1a0ce3b0051 0x135a1bcc21b0606 0x376a0fcc1f90776 0x1a621bdc23903de) (w 0x73c2d0437d867e 0x11b4179437f83e2 0x99a179c827126a 0x99e3298b6d1366)))) (q (q (q (w 0x5c009800d014d 0x1a62009c45d001b 0x1e4200bc4630c5e 0x287c448438187d6) (w 0x1d421c2c8870707 0xec45e43878dd2 0xee01484f113e2 0x39fa1c5c0291109)) (q (w 0xe1c29f83610236 0x225c01d4387870a 0xb8c6658c470052 0xf8201dcccb070e) (w 0xec0bf42e39c4e 0xa3c6e0403b870a 0xe364dc803a870f 0x29c14c81a102a9))) (q (q (w 0x3fc08c82d3013e 0x3b440ed8395848a 0x6c439b8be10cc6 0xe3c0b8439b8dba) (w 0x38cc621841d0ec6 0x5247708bc91b26 0xc2788a1f033e 0x332c01d82c9188e)) (q (w 0x374418f8c56873f 0x233c16480031016 0x328c60784b08743 0x1b7439d873d0d82) (w 0x534651820e875f 0xebc1a28dc10736 0x566122875102b2 0x3b8403b853f0742)))))))) (q (q (q (q (q (q (q (w 0x22ec46981b10dd2 0x562107cccb0052 0x22ec10781ad0a7e 0x130c1c6839f0052) (w 0x1ba40d88ccb0076 0x71c3bb87ca8077 0x185c1c4837e82b3 0x30e43d68bcf1112)) (q (w 0x318c0148e810a42 0x153c2a5841d1c66 0x67c38e817f09e2 0x5240e58256841f) (w 0xb2400180290cda 0x10746218e33168e 0x72e278854f0a96 0x6cc6e08681169d))) (q (q (w 0xc341bf847b0d7e 0x72a12bc1f10a7e 0x285c38e820f033e 0x175422841cb8076) (w 0xf2c151420f9c6a 0xdcc12c82d10532 0x10740b884290696 0x152c7198c430a9e)) (q (w 0x13c45a38b4d18c6 0x5740bf8e39033e 0x38d42f3820f039e 0x72e01d866d0396) (w 0x29a107c2251669 0x340b684671de6 0x73c12b84111736 0x14a0b6c29503e2)))) (q (q (q (w 0xa8e05688cb03e2 0x344c2bc862b0b3d 0x26121bfc4191692 0x124c00d830f0532) (w 0xe745a68c43054a 0x5241f083f509f2 0xe361c487ad1dc2 0x6b413582ed02d9)) (q (w 0xe241bf838d0326 0x7c40e7815d04ae 0x5fc443853f1066 0xa445d889b119e) (w 0x341c0c3416d8bc2 0x50c1f081370ef6 0x3a4461d8b490c4a 0xe3c4a78c390af6))) (q (q (w 0x644151816d1196 0x178401488bb0986 0x72c44d88cf119a 0xee374803b0cda) (w 0x1e343e78c1f0879 0x1a9c0e387750ef6 0xaec15f84f9047a 0x3cc5098c871db2)) (q (w 0xcac559802b18a2 0x191433e40ad815a 0x1e343ae844504fe 0xafc11e81c70eea) (w 0x7140798407190e 0x2acc62888e905ca 0xcac01580ad0656 0x2f42056cccb1d0e))))) (q (q (q (q (w 0x4de60f81d90e26 0x63c01781190031 0xbe0d380970512 0x2fc0428095087d) (w 0x117c21f40959de6 0x337204ac09508ca 0x38040c786c10526 0x8ba0b6c6dd0a56)) (q (w 0x3bcc05f80830126 0xfb405d83810aca 0x1b740d8806b012a 0xbfc03681768127) (w 0x91429581190032 0x5b41c380928177 0x6d40d4811913ee 0x14ac0d8809f02fe))) (q (q (w 0xc042ad8ad2830f 0x5ec147833d14da 0x2ec0b68dc106c6 0x6c40da81a905fe) (w 0x61e0bf81870a56 0x6940c7c11902d9 0x11f463741ad813e 0x1ac04980950622)) (q (w 0xf5c1c88004812b 0xb4c09a81250ede 0x2d7415083070cee 0xb240018ab30dfe) (w 0xe9c04740059636 0xb2400189970f16 0xb8c22287f1011f 0x64c13d8095000a)))) (q (q (q (w 0x204c1b8836f1636 0x82427381ad068a 0x3b8c06f809f1d9a 0xb240018b431566) (w 0x332c53581c5030e 0x133c222867c812b 0xc5598b4318ea 0x19fa092c1c50592)) (q (w 0x188435088291c36 0x4a41b5812513ae 0x6d61a58347068a 0x20a433d85b105a9) (w 0x4944eb86210d46 0x72e1a58347068a 0xb8c047c445011d 0x6d407281cb0506))) (q (q (w 0x14ac3f8816d01fe 0xc5a18ab30dba 0x332c53581c50592 0x36920dac347068a) (w 0x41408086a103b2 0x72c4eb86210242 0x2acc5a18375024a 0x5b2092c34b068e)) (q (w 0xd140da81cb8176 0x61c0d280950362 0xb4c0f28e60836b 0x6407f801b05ae) (w 0xb24001818f02da 0x76612287f1034a 0x139c0b784110491 0x55413486c71d9a)))))) (q (q (q (q (q (w 0x5740ec8dc101fa 0x2d0c0d887ef039e 0x223a0eccb1b034a 0x165ae80050ce6) (w 0x3b8c002808f099d 0x71416480031686 0x9fc58d83711026 0x340c536400586de)) (q (w 0x24c6e0817b0032 0x2ec0e4813d02da 0x73c0ae824505fe 0x9fc0ec800511b2) (w 0x204c1b8836f04f6 0xb9404a81a5036a 0x61c29581b114d6 0x2ec3fb408f9996))) (q (q (w 0x63c07f809f1082 0x2560d281b102da 0x6427f8d0300fd 0x1fdc041809302c2) (w 0xdbc07e819d04f6 0xd146e0835b06e2 0x23c0d28245012a 0x4a2047c52b0362)) (q (w 0x3fc59a8ee100f2 0x4940b6828306d6 0x5fc4018005068a 0x205453587dd034e) (w 0x2d0c0478805101e 0x332c36e852b1dc6 0x2ee0bf87e4811f 0x122a092c17f1115)))) (q (q (q (w 0x19ec35283c30e26 0x18fc30a805f0cfa 0xcbc1b4836706aa 0x6b40e5405f8642) (w 0x1fa0bdc1a50362 0x58400c848708be 0x24a0b0c0830a56 0x37041ad8161051e)) (q (w 0x6c40d2824502f6 0x2ec0bf88030127 0x1c74092805f115a 0x3a04198831b1996) (w 0x17c0bf889080bf 0x1e2c03c8d7480bf 0xd9c7708b13166a 0xb24001834b06d2))) (q (q (w 0x1e2c03c8d528177 0x1dc77081258f1e 0x5ca0b0c2c90006 0x4dc5d38915179e) (w 0x4de16480030412 0x5ce090830f05ad 0x4de1648003026e 0x5ee40780930fe1)) (q (w 0x2c6c0b0836d026d 0x4de19783210176 0x4dc40880930fe5 0xc6c05d88ad02f6) (w 0x17c1908331065e 0x265c092417b9996 0xb240018ee106e6 0x24c3fb41259636))))) (q (q (q (q (w 0x2541a28125033a 0x5ec47788e9102a 0xcbc198832100be 0x332c01d808f0636) (w 0x56c698405f815a 0x63421f82b308be 0x47c02a80511e26 0xe2c002834505b6)) (q (w 0x14cc1768cad02fe 0x29ac0c181f3034a 0x32c46286e91dc6 0x4dc0bf823e800b) (w 0x77c46084c1000a 0x1514374805f118a 0x2b401d80cb1996 0x1460ac843c800b))) (q (q (w 0x156450982bf1db2 0xae195802b01e6 0xae015820d190d 0x14336832b01e6) (w 0x53c473800c80ab 0x2bbc54b405f8e8e 0x264006408f9006 0x11a420182f50127)) (q (w 0xd141b8819d0fca 0x6cc0d2840d00be 0x14ac3a38ee31006 0x95204ac8250dba) (w 0x1c14006862f011a 0x53c578873b0486 0x2b636e852b0e8e 0xf6c006845d079d)))) (q (q (q (w 0x47e3a381f1039e 0xa44316826d04ad 0xeb43b141258486 0x3a445a4871305e6) (w 0x281c09bc94f0af6 0xc840d981251112 0x222c04a831b065e 0x1d1c336871d104a)) (q (w 0xec7408055000a 0x38e204ac05502fe 0x254110888302be 0x256002803b0e3a) (w 0x4d437f82a1060d 0xa1c3ca876b0f0e 0x48412082d0826b 0x265c5ad825911b2))) (q (q (w 0xdc41b7819d026a 0x2b409283451636 0x1b74295866d053a 0xa441188b431566) (w 0x15404a8ee30366 0x2b6002803b0e8e 0x186c1ec81430fb9 0x1c6440684e7071e)) (q (w 0x1cec47386f9023e 0x4d20a1cee30e8e 0xdc41b7819d132e 0x203c0a183451636) (w 0x6cc1188291015a 0x19b45598ee31686 0x14ac02a80050e8e 0xb2400186dd0076))))))) (q (q (q (q (q (q (w 0x7dc1564095812a 0x1bc006845d0cb2 0x14ac3a381a5081a 0xe3c09b40ad8dba) (w 0x3dc0568af3101a 0xc840d98291024a 0x25418d832f0662 0x143a3866d0e3a)) (q (w 0x6202ac0550076 0x6600a800b0022 0x6402a82210365 0x6601d80050e8e) (w 0x15d427f845d0309 0x1d1c0d2840d0eb6 0x10ec77140558a66 0x6426080550856))) (q (q (w 0x1401d86e90196 0x663168d2c800b 0x362a01dc06f087d 0x206c44c83470506) (w 0x29a403b829b1376 0x3b944054055833e 0x302c07282f0812b 0x162024cb670092)) (q (w 0x16842cf83890d8e 0x2a3c047405982ba 0x2b630b8058811f 0x1ba4215843b12bd) (w 0x2c00880a6824b 0x289c6fb400b802a 0xe24246401189e2 0x13ec19880159452)))) (q (q (q (w 0x2b618d80ac826b 0x10cc12a840908d5 0xb7209bc0830182 0x11c46354143868e) (w 0x52c07f8711125e 0x53e079819f18ce 0x53a0acc01b05bd 0x3dc18a890f0a7e)) (q (w 0x564023858318a6 0x16a400586e90986 0x14fc173414f800a 0x53c4698c3d0176) (w 0x243c11d86db080e 0x160c62980f312a2 0x1ba42618159008e 0xe1400285a90016))) (q (q (w 0x39041c540478006 0x14a023c0471372 0x53e00280538606 0x2b5c0d1828f026d) (w 0x30f428587ef0626 0x18c00589751a5e 0x67c09480ff025e 0x6f407982bb0636)) (q (w 0x43c14f8b3d08ee 0x8c62882c9092a 0x67c0978129008a 0x11ba09bc14f01e6) (w 0x237c719838f160e 0x4a40118045026e 0xb24740819f025e 0x8e0a78c5301e6))))) (q (q (q (q (w 0x8c4698bef1195 0x8e023814f18a6 0x285c45d8ed711a5 0x2fbc44440238046) (w 0x1160298c531372 0x114023c9b91121 0x2fbc45e4045800a 0x4de46285e9029e)) (q (w 0xcac15d82991dd1 0x114002821b01e6 0x8e01180cb026e 0x140118a170071) (w 0x116231800c8073 0x29435f82671d4a 0x29660b87470a56 0xaf41548291002d))) (q (q (w 0x86c2e586bf0e6e 0x1d1c11c86530db6 0x5c4dc8884802f 0x8e401c80a50196) (w 0x5e00580050046 0xe12011c38f05c1 0x280201cc01702fe 0x15fc0e7813782ba)) (q (w 0x28dc22180e6829f 0x13c40a78a071112 0x5fc7408003110e 0x5c00280390472) (w 0x2cd405483728073 0x112c1f0879b0266 0x2a60cf82c90006 0x68c041828f0181)))) (q (q (q (w 0x2a622980a881cf 0x20a7c303029d 0x17344c8838f015e 0x12546298a1f11be) (w 0x13c45a382c90006 0x5c00285a9029e 0xc02057c03909e2 0x18d440587ed043e)) (q (w 0x103c27384fb042a 0x33b40a7830d0c2e 0xc0c0e7815d0b3e 0x5c002800b0afe) (w 0x56605788d30bd2 0x2ec3ba803d05a5 0x56e68386a7004e 0x163c5ae8597065e))) (q (q (w 0x1864172838f133a 0x5c2f481591196 0x2bc46982c90006 0x1b6c5dd40af8072) (w 0xdec35f8ba882b3 0x27441ae415f8db6 0x9ec148828b1a4a 0x14845e786170d2e)) (q (w 0x38cc220850b083a 0x1c740cf8d930a96 0x8e432982c90006 0x12540bdc4f1168e) (w 0x1405780390016 0x1f7c1da800c8073 0xb1431781750966 0xa44044814d04aa)))))) (q (q (q (q (q (w 0xba416f81db0486 0x130c04a853f02be 0x1b6c00b80af0dd2 0xe601c800b000a) (w 0x314c01489bf1189 0x5c00284f1029e 0x36a456140958072 0x221c27684f9149e)) (q (w 0x381c2bf802d029e 0x22ec01484730baa 0x1c7404a889b119e 0xe400b80050db6) (w 0x5fc4a1838a812b 0x13c40028017029e 0xf1452b40af8072 0x2bc0bd82750052))) (q (q (w 0x2be00280950016 0x221c3f3850b0095 0x8e405788bb02fe 0x5c0028039012a) (w 0x1ac08c8d368073 0x23a025c3bb03ea 0x103c1ce849b00de 0x5742cf85a31d4a)) (q (w 0x15fc0168303039e 0xb600280170072 0x1dd42a6811d0f19 0x10dc4ce80270386) (w 0x277c27c8b83065e 0x281c4d78889179e 0x314c74080031122 0xb600b802d02fe)))) (q (q (q (w 0xb541a280ff049d 0x1b0c36481e105a2 0xd40aa82170532 0x18d41238251073a) (w 0x167c2d18ced081e 0x15fc18181cf02ba 0x12c3f7408f800a 0x25606f82ab1a5e)) (q (w 0x27c697804b0fed 0x8440aa40af81be 0x12042e586af0d86 0x370432f81ef1752) (w 0x1fba0bdc6db05d2 0x3aba0c2c2850602 0x2d3420c816101ca 0x61427384870166))) (q (q (w 0x6940e2821f0462 0xba059cee5101a 0x29ac14687ef1a06 0x5ec5d4831b03f2) (w 0x25405982e91b82 0x1c74406806f048a 0x314c07b8ee50a56 0x1a9c3b38160805f)) (q (w 0xcbc19080bb01ca 0xe3c172899d1562 0xbe62980f7005e 0x67420c813307c1) (w 0x2343fb843f00d2 0xb24001816f0602 0x1064000408d843e 0x32c27384871322))))) (q (q (q (q (w 0x2340bd4001871e 0x1a404b87f6811b 0xe8c1098a9d04f2 0x7bc24085d30b96) (w 0x3f40ed8dc10cbe 0x1bc0578001011a 0x253c61c8815034a 0x16a401788df1dca)) (q (w 0xb24001852b0db6 0xb40478c5301ee 0x5c002800b0a56 0x5c0bf40018072) (w 0x6946768d1a805b 0x53c27384fb0306 0x167c2d1840f0c6a 0x15fc18181cf02ba))) (q (q (w 0xbe01c8017000a 0xcbc21b815b0b1d 0x225c574838f133a 0x5c30c85e316ba) (w 0x22f40168545047e 0x32c00088c5005e 0x81408f40018072 0x492016cc171a7e)) (q (w 0x32c02e819302d6 0x1d1c23186930c2e 0x355c12983110612 0x99c349833f02c6) (w 0x342318a891366 0x1d1c052802d13ce 0x43298239182e 0x5c00286db0016)))) (q (q (q (w 0xcfc4e040018072 0x14cc53a893902b2 0x305c11c86530db6 0x9ec58240058e8e) (w 0x9e200bc67b0cf2 0x7bc1b180970512 0x2a9c5e7402f8cbe 0x3f425640398f5a)) (q (w 0x6dc2a1405d82ba 0x1c5c27c82c0811b 0x1b439f408f8e32 0x7c410b409580d6) (w 0xc7c73d4097839e 0x2c3c4f040a580ee 0x3b840748a5a815f 0x2ee005821c8167))) (q (q (w 0x31a072c33d1e35 0x2fa074cb8102d2 0x24e0d181310126 0x4c404984610019) (w 0x32a47404093852a 0x1c9a05fc60d0c12 0x1c9a07bc35304ca 0x384a07ec7211422)) (q (w 0x118404c82f50a7a 0x47e00581a30236 0x1f40418dc10275 0x68c04941258016) (w 0x4c65e687f88127 0x362a099c1e91121 0x26dc1a38283004e 0x27141ba8bb71312))))))))) (q (q (q (q (q (q (q (q (w 0x112013c29b0656 0x118c26c40458062 0xd5c3a48031001a 0x79c15b413b897a) (w 0x8b4295856d066e 0x32c41af41598e8a 0x74c10b415b869a 0x14dc072866e82c3)) (q (w 0x39600581a308fa 0x221a028c39100a1 0x13c416181e9136e 0x117c232800c82c7) (w 0x5bc01987e482df 0x4ec0238c910062 0x7a425e852d0ade 0x26e44454031834a))) (q (q (w 0xdc0f48031008f 0x333c0f48d0c8063 0x56209dc4bd0656 0x4ea0acc4bd006e) (w 0xc627381630062 0x202c19488990499 0x3bb4022413b858e 0x1d1429581590ada)) (q (w 0xd444014045897a 0x11427d881903d2 0x7a4401415989ce 0x56440a8c9102c7) (w 0x11427d880f1032 0xdc27884e70276 0x37404a40318062 0x19bc14780e7067a)))) (q (q (q (w 0xcc3fc40458016 0x37603580a68067 0x19bc13880e700fe 0x14b4234800b023e) (w 0x26e4449411f834a 0x2354019811f0277 0x382a08fc03109e2 0x9440768389071e)) (q (w 0x3c053813902d6 0x19bc073807f0106 0x12c11c84690a5a 0x23540d28033023e) (w 0x2c01884e709e2 0x33b2007c0310276 0x1afc0b380e50606 0xa3c04181cd0d5e))) (q (q (w 0x19bc23e80d9027a 0x26e43fc88931bc2 0x15cc2b58a6b11c2 0x2354273852d034a) (w 0x1d2c47d832b09e2 0x2c38e8031001e 0x1d1c206800c801f 0x4ea019c1a5055a)) (q (w 0x29ac3fc8de1008a 0xcc19588fb034a 0x1ea072c52b00de 0x19bc19182af00fe) (w 0xc0c752821b1dd2 0x3784085800b0afe 0xcac0728a6b0ff2 0x23ec0d2856b11c2))))) (q (q (q (q (w 0x139c295806f0066 0xc446a800f11fe 0x13ec40b400f89e2 0x3712007c031001e) (w 0x2c3c09640318512 0xa4c25d407b9e3a 0x36409e86b70312 0xe440ff40d988fa)) (q (w 0x3b61d3851c81cb 0x76a085c00b045d 0x2c5f3411f8016 0x4e600582e8825b) (w 0x2b5a0acc00b1a1d 0x2c337416b8016 0x60e0058c2882f7 0x6ca0c2c00b05bd))) (q (q (w 0x2c18041878016 0x63e005825e831b 0x95a0d6c00b067d 0x2c1be41b18016) (w 0x5d600581748367 0x284a002c00b0009 0x7a4445400b801e 0x2e3c06d8d4e801f)) (q (w 0x29ac46a88170ff2 0x139c50b8a870982 0x2c463832b0e96 0xcac37d871911f6) (w 0x6ac09440db91fe 0x2bac1ea83e100ca 0x6d61d4819f187e 0xf8478e81ab0991)))) (q (q (q (w 0x67c61f85111a52 0x2c52888c68357 0x1edc5e289b6836f 0xec419580f50a3e) (w 0x86c18185ca837b 0x26ac1bc41cb8afe 0x238409d83610b36 0xbda0e9c00b0ad6)) (q (w 0x1b2409d81d306c2 0x378422f8a2f0d76 0x1304535856f0ff2 0x14cc273832b11f6) (w 0x13ec40b81a501b6 0x6dc46a800b1426 0x302427a81dc81b7 0x4ee0cf86fb1de2))) (q (q (w 0x6de03180931bb1 0x5420e9c1d10125 0x145c28c87ab09fa 0x21c02f41518656) (w 0x1d1c0c186df06c2 0x30403a815111fe 0x69c23482951e3a 0x4bc3fc810300c6)) (q (w 0x23cc4598e5f0252 0x224c2858c6501b6 0x231c40b80eb123a 0x224a03ac00b1caa) (w 0x21e00588c71936 0x17a060c0f3025d 0x1d1c36f8361081a 0x2a4c5cf815880bf)))))) (q (q (q (q (q (w 0xac4234815181ce 0x21c06080631bb2 0x1d40d2850b01b6 0x13042b7415998ca) (w 0x29b40e880991bf2 0x3fc0c1c16b01ce 0x32cc44980f30256 0x694285800b118e)) (q (w 0xa54632846900ea 0x36c0ac819d0ff2 0x7662608c888257 0x5420edc4690e8e) (w 0x32cc03188930562 0x11a40ed88ff0256 0x6940ac819d0ff2 0x319406d800b118e))) (q (q (w 0x21a03ac0750a16 0x17e02f81db1bae 0x21e40b8e551cb1 0x4445cf81d10561) (w 0x4ae0d281828223 0x156415f823d00a1 0x1461958c87161a 0x1420a8c2d91279)) (q (w 0x2f40be816701be 0x14c46a78691010a 0x11a414a81110256 0x224c060819d0ff2) (w 0x36c33686fb129a 0x21c0d280750016 0x14cc02f408598ca 0x36c005808511fe)))) (q (q (q (w 0x8aa02fc08718ca 0x3841b8875f0496 0x22cc40b8e5501d6 0x19c032832b11e6) (w 0x21600588c700be 0x39c088852702d5 0x253444980850126 0x3764234806300ea)) (q (w 0x1d606d8c6500be 0x3764234800b03b1 0x1d447f874700be 0x42a02fcc6501b6) (w 0x7c40b0407580fe 0x80468a85a080ff 0x7c419a81cd0c5a 0x661ed8018810b))) (q (q (w 0x17a043c5df027d 0x2c06b40bd83d2 0x2f454380eb0652 0x17c4dc8162817b) (w 0x5bc33a40bd817a 0x230444b80268183 0xdc45f81fb033e 0x2a52013c05f0016)) (q (w 0x31043cd800f0656 0x17c01b88a311ca 0x9c288850d033e 0x40c08381aa801f) (w 0x31047438c5f036a 0x67c02f85df08aa 0x67c4ba8027001e 0x34d431e8e7c801f))))) (q (q (q (q (w 0xea444d8c91037a 0x93401b88cd0bbe 0x17c007800b1176 0xea44ea824c804f) (w 0x17c01b88cd004e 0x3e007800b1176 0x1d640d5833b0f15 0x2edc3ce80ef01c6)) (q (w 0xcac14d891d1dc2 0x23bc0998027833e 0x231402f803711d2 0x4ca06bc8af0016) (w 0x23a456380d713aa 0x2c462805f006e 0x7ea007c00f11a6 0x2e4dc805f0016))) (q (q (w 0x11e01b81e9008d 0x18ec2ef8d510575 0x3043f240d78656 0x29ac3a2822d034a) (w 0xcac06b8dfb112a 0x7a450984e701e6 0x3c05e805f008e 0x243c099400f8016)) (q (w 0x3e02f800f0656 0x11e33686fb00a1 0x275205ec06d01b9 0x23dc46b83a9004e) (w 0x4ea013c00311da 0x32060c513074a 0x11c00740d78cb2 0x186c0a2404781e6)))) (q (q (q (w 0x139c53740db81e6 0x3c19580f301b6 0x2c1038895021a 0x338c06b40db808e) (w 0x14cc2348403025a 0x6540ce88030fca 0x225436980db0326 0x2c0868047040e)) (q (w 0x7a402f800f052e 0x32cc445404780be 0x35e02f800b006e 0x31444680c1110d) (w 0x3c02387490006 0x30606b805f0016 0x1d24060819f17f5 0x17c005800f008e))) (q (q (w 0x30401388948183 0x11c3a48743006e 0x7a4005800f00be 0x183c057400b80be) (w 0x3e16480030f16 0xd341a388f71dc2 0x26241b8823304b6 0x48a013ca6906ea)) (q (w 0x265405f896b165e 0x3a023c19f069a 0x23f447b8ee100ee 0x9c193831d008e) (w 0xaea013c19f14d2 0x133441740478372 0x393c59780f719ce 0xd64023831d0c1e))))))) (q (q (q (q (q (q (w 0x32bc6598995133e 0x235c46785e9069a 0xc14d802711a6 0x23f2013c00b0592) (w 0x1d7c15c80551d12 0x67c07780e31dc2 0xa6c62382a7176e 0x2c2f082c90006)) (q (w 0x22ec261815a808f 0x11c46988d701a6 0x2c01385e10dd2 0x11e50f88fc804f) (w 0x26c285833302f5 0x24f4181857f0396 0x1fb433988cb0346 0x29ac6bf8b4504f6))) (q (q (w 0x202c46b832b13a6 0x234c10d86e318ba 0x15650b8027110e 0x263c0e5884b1e2d) (w 0xd241b588cb0852 0x35fc5a282f91396 0xcac4b486fb0b5e 0x221c46686e300aa)) (q (w 0x17a444d88cf004e 0x2c50b88d311ae 0x7540798b16804f 0x17a444d88cf0656) (w 0x147202ac8d30016 0x3d41b587af131e 0x2f8c0ea8c61072e 0x17a401380550656)))) (q (q (q (w 0x234c46b88cf1136 0x2c000800b142e 0x156000800a804f 0x23da02fc6e10615) (w 0x18343048e811952 0x704068800e80ef 0x1bec4e58ee114d2 0x71c53b86aa801f)) (q (w 0x43c14f8b3d08ee 0x4a4097806500ce 0x1bec4e580f30046 0x238a007cc51001e) (w 0x8e476802300a6 0x263c267400f801e 0x82c17c836b0692 0x1bec4e5832b0b5e))) (q (q (w 0x3c0058c510bd2 0x3b2007ce870046 0xd3465480a10e02 0x13c2da40238c76) (w 0xda448f404f8b66 0x13c353869f0576 0x3f43c787af0046 0x18ec00585e9019a)) (q (w 0xcac58b402381e6 0x8a032c0f300a7 0x19437d89cb019e 0x8e00585e91652) (w 0x8c07988b700a5 0x3640b740538a8a 0x1fec44a80450236 0x6540ce89b71032))))) (q (q (q (q (w 0x64c2d480f30a5a 0x151401188c900a6 0x15403b800f004e 0x3c76b800a801f) (w 0x1bec0798050801f 0x2c007800111fa 0x3e00088ec8017 0x235a011c0011129)) (q (w 0x118c00940278002 0x11600088f68027 0x2c336832b0055 0x4471400b81e6) (w 0x14600088fc8057 0x33fa029c0011031 0xe6202ac3b907a2 0x9da032c4f909da))) (q (q (w 0x36345554077876a 0x2c046409b964e 0x36f407f835e811b 0x5fa050c63b069a) (w 0x1ac04b40af8016 0x306005828b03da 0x3492062c00b0405 0x67c4228b9501d2)) (q (w 0x1bec1648003069a 0xa841d5837681a3 0x2c8442282d70c12 0x34c1a68ca9195e) (w 0x45206bc1090df6 0x2b44d240db8662 0x342056c00b002a 0x2f22068c66d017e)))) (q (q (q (w 0x23dc2788d93024e 0x67c000858301a2 0x13c405640d18cda 0x73c00180d10046) (w 0xa1a068c00b03e2 0x252c03c84490f2e 0x153c28a80250152 0x8d408284f10a96)) (q (w 0x2c7c00f8371165e 0x67c1a680bf12d6 0xe0c0008047003f 0x162012c00301a2) (w 0xc6c023c00b1342 0x1bec0e7896900b3 0x23ec27881f10016 0x2c0d1818e8153))) (q (q (w 0x68c17681d081a3 0x142c50787f901a2 0x13c46c9854b0882 0x67c05488ff11f6) (w 0x42054c0250016 0x2a440b8cd10662 0x2c09b4011804a 0x31450f8010804b)) (q (w 0x2a632c84308023 0x70a068c00b02a9 0x2c0ab40dd8016 0x38e005815c81c3) (w 0x912074c00b023d 0x2c13440eb8016 0x3be0058bf681db 0x102079c00b0271)))))) (q (q (q (q (q (w 0x2c1c940418016 0x3de00582ea81eb 0x3e207ec00b05f5 0x2c04f40f98016) (w 0x3ee00580fa813f 0x63207fc00b0225 0x2c0e441038016 0x436005830c820f)) (q (w 0xa92087c00b039d 0x2c0d041118016 0x45600582428227 0x6c208dc00b0729) (w 0x2c192411f8016 0x49e0058d068247 0x532095c00b02e9 0x2c0a7412d8016))) (q (q (w 0x176005805c8267 0xb204bc00b012d 0x2acc137400b8016 0xb60b882731afe) (w 0x251c190832f0115 0x2b2045c5471206 0x43c0f88427103e 0x233c001894d1952)) (q (w 0x235c46984950df6 0x22ea09bc0110002 0x446b813701a6 0x2b1445d40d38022) (w 0x34c46685ed026e 0x44469800111ae 0x4de06288d481a7 0x1c92069c01101a6)))) (q (q (q (w 0x2b209cc701098e 0xc4a3860900ca 0x34209dc34d0022 0x167c6768617131a) (w 0x4fe07186b90d7a 0x18a406487690f91 0x43c0f8813a828b 0x9f20a7c495029b)) (q (w 0x1c543c782c10f5e 0x30cc40b4155908a 0x25e05e809682af 0x7840ce827b0ff6) (w 0x1c44168837106de 0x254a0acc0010d46 0x1e2c1d3875f1e3a 0xc1a0adcdff0f1e))) (q (q (w 0xc845ae82d3028a 0x7940ad41458542 0x36540f5415d83c6 0x16d412e864b06e6) (w 0x30c08286a702b6 0x5140ae82d705a2 0x13b40ac8845027e 0x7c4087858309f2)) (q (w 0x2c6c2d48e71008a 0xe446c141458002 0x1b1c02381110d46 0x945a6831b065e) (w 0x38c58d8145002a 0x11e02281f1021e 0x21043fd8295012d 0x6ba04bc1e1059e))))) (q (q (q (q (w 0x1a7c30885b70846 0x3b84080815a8223 0x23c1d383691226 0x23e1a3834b1bfe) (w 0xa542cf8c0d02f1 0x1c5c3fd861708d2 0x444047832f0502 0x38c2c184f909da)) (q (w 0xd2c00081f1021e 0x3440618a7c811f 0x9418d86b90d8e 0x11c04b808f002a) (w 0x38c0a380eb1ce2 0x14b42d481f1021e 0x14a00ac001008a 0x7c40878015026a))) (q (q (w 0x14ac0378032802b 0xf6c01a8084804b 0x47c63882910032 0x14ac0f8810f030e) (w 0x53c00a88ff0e8e 0x34c15a80030b52 0x18ac04680b6802b 0x1b841bd8e150216)) (q (w 0x23ac2bf80fd1522 0x14a00cc10f01c6 0x33b408584fb020e 0x3f4370837b0266) (w 0x6409d800f0afe 0x38c08781f1002a 0x3e06982b5092a 0x53200ac0fb014d)))) (q (q (q (w 0x34c00081810196 0x7bc03f4019801e 0xe740d6810b006a 0x48c676862b020e) (w 0x23ac2bf80fd1c2a 0x31446381571bf6 0x64071810f03e2 0x31c40794033801e)) (q (w 0x11cc0058ddc808f 0x31446388ff0212 0x34c00780190066 0x13b402c8ab28017) (w 0x43c24a813a801f 0x13e45a681548033 0x2114684802d0067 0x1bec4a38903019e))) (q (q (w 0x23bc00880030b06 0x2c2d4834d092a 0x1fe06288fa80b3 0x16447483030031) (w 0x24dc0a840198016 0x1fa02cc4f909da 0x66005801900a2 0x6446280cb00fd)) (q (w 0x2552005c0d30016 0x660348281077a 0x30408c80911335 0x1b603682b0810b) (w 0x643f28085014e 0x14b40d280eb0692 0xc2f080cf0732 0x3c38e8495111a)))))))) (q (q (q (q (q (w 0x13ec40184f90df6 0x43c15a8893015a 0x44443889103e2 0x41c085400f8016) (w 0x15fc07e837b19da 0x200c09f800f1116 0x7c437d80ad09f6 0x2c44880e3021e)) (q (w 0x21140168902801f 0x31444940198df6 0x3c042c23f005b 0xb2007c0110016) (w 0x2c00788950002 0x28418188cc8017 0x17a408784950276 0x1ba4261800b0022))) (q (q (w 0x45a007c011026e 0x19b400788bb0e3a 0x4409b80110016 0xb6648800a801f) (w 0x3b435c86c51d2d 0xcb401c8f1d0ce2 0xc841cc878b09c6 0x25346e586410636)) (q (w 0x251c11381c51026 0xd3458d852d0df6 0x3c008800301c6 0x19b4665810f092a) (w 0x23e01688e50016 0xc5c3b980c9195d 0x25541f082a10642 0x23c01688ea812f)))) (q (q (q (w 0xa644d3408f818a 0x18d410f80f718ee 0x33b42cf810d081e 0x23c2bf86e10606) (w 0x2c33680e3021e 0xc0c09d408f8e3a 0x23c007802d03be 0xb600780cb021e)) (q (w 0x15c40f9845f090d 0x21040d2850b0aea 0x19b40ab894d0e96 0x231c08484c10e3a) (w 0x3c005802d0143 0x2352007c0c5011e 0x4464402d804e 0x32c46b408f918e))) (q (q (w 0x65405240ad8002 0x1146e380530412 0x29c6f380b4814b 0x15cc243809d0132) (w 0x3ac29680d919f6 0xc40744099834a 0x3b3c08d807d013b 0x22b43fd80950132)) (q (w 0x2d60d280eb0cda 0x39418782cb1309 0x34bc42082811dc2 0xd1c2f4819d08b2) (w 0xc40748164816f 0x27c053807d02ee 0x1fec04a8b390132 0x23b405a8345016e))))) (q (q (q (q (w 0x3ac296866d0006 0x38c3444099834a 0x15fc09984e70606 0x2940d2874b0132) (w 0x43c336800301c6 0x2c00088c9008a 0x2660078011005a 0x494073803101e5)) (q (w 0x27e0d2809502de 0x2d44079817706c9 0x2540b7809f01ce 0x1bc0d280eb0a56) (w 0x27c45687f8813f 0x278c0b640a58cda 0x1fe40ce80a5068a 0x19b40d2809f1bb2))) (q (q (w 0x3a94207803a814b 0x15fc181859f0b46 0x2c33680e3014a 0xb447f88c7021e) (w 0xee0088099001e 0x2c00184fb0039 0x3c668881711e6 0x377a00ec0990076)) (q (w 0xa646d9403b8212 0x18d4003805d00e6 0x33b42d1840f073a 0xec2bf83030b3e) (w 0x19b40718a850856 0x23fc46a810f0016 0x3c0568109092a 0x1e062801d0022)))) (q (q (q (w 0xe42d287f50f35 0x185c115804f0af2 0x31844be82fd13ae 0x38c37d8be3019e) (w 0x334087888d0006 0x3904003800b0c76 0x224c011800b0cda 0x1d2007c007018a)) (q (w 0xf3424d8441011a 0x18e42e483a3076a 0xd40d38031002e 0x104410a839d0fca) (w 0x43430b840f0712 0x17c2bf83030b3e 0x43c071800f1116 0x224c005866d1c82))) (q (w 0x1c0088887018a 0x2bc0038011010a 0x62409e8092800f 0x68c08c809100d6) (w 0x17 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089081),(1,1491011),(2,140203907670241),(3,229),(5,8892330560853317394567),(6,14631420108),(9,132506252427473),(10,86321663197318),(11,396184641297983610593089519720),(12,2576143350272785988947850163634222),(15,69825498464311),(17,100064014835766),(18,9408924968811891450013),(19,123153759019104),(20,8121024599),(21,125352782274660),(22,136354475262048),(23,140203236122769),(25,166076406399541994005006542196494356168750),(27,2040039),(30,1751936542622015492),(31,7584129116),(32,7231862353554092130437),(34,8456708203),(35,9445881516150320627869),(36,299612925378856200212626800661),(37,127008022601863),(38,468429891147677725),(40,131949852041328),(41,85770363674652),(42,572023679908175940),(43,1153045214430617745),(44,21103766325435267948529954698478239790),(45,1026907036435193956),(48,1026901535856230416),(50,38387305914904800012025918),(54,1085491215791693957),(55,1148541614736203933),(56,14610298719827592052753),(59,8523377664984241242311),(60,222655533981702),(61,14647012062339507830788),(63,16107110512),(64,67076719624269),(67,572019281995948087),(69,38387527320874627260465198),(71,136353804173398),(74,131951194415241),(75,21103644591356310488466177260251349020),(77,314467903544975824368408412204),(78,6973589922123984502920),(79,631424382291810630712165539960),(80,74961702814780325429649463),(82,631424381922875749237974302833),(83,9798992004),(84,9445881521099734130895),(85,314473646385435443713417191490),(87,183),(88,17614380567315887108058750832987373634),(89,1823994136660017181),(92,1121530463808921815),(93,1148550411634614487),(94,9799082121),(95,1040491),(98,249),(99,314473646348532921974772826128),(103,8523669551),(106,270233571774595084),(107,69827109249079),(109,9150287691928849276957),(110,160531650748420),(112,2040053),(116,12685000861),(117,14429692051),(119,15301640246),(121,140199410892957),(122,10773366968939539103748),(124,10537312403),(127,8117414157133615865989),(129,9408830365177941754001),(137,1351813),(138,1417381),(142,544991085551190024),(147,160531650748437),(149,1148522918877257861),(150,138000320405637),(152,9150233644883486949408),(156,69825230233662),(160,1148538315999994006),(161,4095636594410694041644),(164,224854557515808),(165,3911164660521277587476),(169,4685977453962363068438),(171,136349911867512),(175,1148550411634589871),(180,4685950429614276362257),(185,2150190453584733534420577133273109),(194,1148544913069760644),(197,4685950432362250076215),(200,1148544363515281623),(203,7584096285),(204,6509797393),(205,53330475188253),(214,16174760113),(217,9445818464107209818298),(219,9150670547927438393353),(221,67294743415103637411727715431889600544),(223,314473645795076574162090213437),(233,74962293128621577064292472),(235,594280135155818921386615013516),(244,2039991),(254,4868323061667661521313334088073349),(263,1000287592114184734565871312945),(268,4095641094161963606038),(274,468429893160804397),(276,67077793423437),(277,1819524075560099884),(284,16175145191),(305,8188108845),(313,224857241919534),(320,368657),(327,11879686289),(354,9408965504507341160638),(358,3763523143490420776966),(369,279806488733480985624857493553),(375,16846266460),(386,1013431426018943109),(396,72543961599320227121758308),(406,262472306053440095837630251028),(412,8053940326),(416,1026943868463743063),(417,2454429084703589992141838750990340),(450,131956429209654),(453,963870383936438326),(460,314468810054886610900305330238),(496,15053020595190753755202),(503,66528037625957),(514,9372026979814159990876),(518,9445818456959444689053),(522,572014334059495469),(532,1842030525603495980),(539,57181383139364),(601,999917878962077846),(616,53330475081745),(744,57181383303245),(770,827421),(806,69826572115985),(839,8187953229),(903,56630687809591),(942,1751958533056086060),(955,3252517),(960,32039854985043497655394336),(969,33853833920188962826453008),(974,3959873568),(981,14610298737421724516418),(984,2271892347914856037619194541916176),(1056,180241),(1058,8187789357),(1102,7584129041),(1109,139653278580805),(1110,7583809553),(1112,8855464076159304409142),(1116,1144039658134380649),(1153,8523595838),(1166,47832447057940),(1175,9408839395470833500310),(1185,1026920778719633462),(1187,8523726910),(1190,8523595831),(1191,827469),(1194,262470492037476332793191841836),(1204,8523579452),(1205,69822679744544),(1206,69822679760934),(1234,8523710556),(1239,1080989267109191734),(1240,393245),(1274,314473646348514929019759984672),(1283,125356539945014),(1287,6510313489),(1295,925793),(1308,98531291680774055686422596),(1322,69826572492892),(1330,314468810017979606455774847022),(1338,1148553160883421371),(1346,712733),(1358,66527232049160),(1384,33854018585804027250196524),(1411,468427692862636064),(1415,1787965339640979460),(1421,4161200147),(1422,6510305348),(1424,391851654649405462),(1431,69822679752751),(1442,69826572492860),(1444,468430992672677956),(1445,53881573171255),(1446,753723),(1455,15053020599040051101762),(1461,468430992672809039),(1464,468429892825489444),(1470,572024229395554336),(1472,8523309088),(1484,7248535643),(1509,3837377684226439749664),(1516,7584129121),(1517,7248552027),(1521,69826572509246),(1534,57181383442509),(1544,508967238012543024),(1564,827483),(1573,125352446664771),(1608,69826572509239),(1610,9187577559523157352663),(1615,69825498636343),(1619,507933),(1620,69827176546359),(1622,8302034751047588880529),(1623,69822679760918),(1640,136349911810069),(1647,6912925718),(1648,4161011741),(1679,4686022496006420889679),(1687,163857),(1708,70126220505415531538866198),(1719,47833453936695),(1727,8523710524),(1758,69826370789398),(1767,572019281996062807),(1772,136349106503689),(1784,6778789975),(1789,6912925751),(1803,314468809833471633322033012780),(1816,1144039658134380631),(1817,6510190624),(1834,136349911810081),(1856,876598),(1864,7248601189),(1890,139647641436193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xdcc1a781bb0455 0x98c5be8169018e 0x3e37d8e331702 0x4661c894f0731) (w 0x222200ec4ef1795 0xc0cf801f001e 0x42007c007017e 0xc64658887069a)) (q (w 0x1c05f8003001e 0xc00f8384801f 0x2fc00780310cda 0x1fe2007c0070006) (w 0x2bc007401f83a6 0x5607c8014801f 0x224a018cc9f001d 0x20404d4035815e))) (q (q (w 0x15ec4818349082a 0xe637d85130bb2 0x27d201dc00701dd 0x22240cf803904c6) (w 0x1c37d85130006 0xd40078031015e 0x6fa01cc0c50062 0x178c68f8b4517b6)) (q (w 0x186437d85131896 0xc401d8035000e 0xc60628039001e 0x36f4590821902a5) (w 0x3a01cc109069a 0x13e00380310682 0x235401b8cdf1199 0x3c0188109009e)))) (q (q (q (w 0x13c0f488d4801f 0x3e018800f110e 0x33c21380330031 0x15141a6894d1952) (w 0x3c37d88db113e 0x1a3c1964019800e 0x25b416b81210d52 0x1514597826106e6)) (q (w 0x2534213834d001e 0x2b42018c6fb1952 0x15140188059169a 0x211446d889f0032) (w 0x32a44a68427069a 0x6600386fb001e 0xea019c0e10171 0xa8456840198032))) (q (q (w 0x32bc28c82610b62 0x35bc654884505ae 0x1bec1a68109129a 0x6600380ef0032) (w 0x2e036800b014d 0x3c45a581730685 0xcb423a81390af6 0xc44a780970116)) (q (w 0x109c0078545194e 0xc4a386091206 0x2c6c37d88450592 0x642f3834d0032) (w 0x30e402a8e168063 0x15140018a070022 0x1bec1318e81001e 0x640578007129e))))) (q (q (q (q (w 0xc05940118062 0x2bc44840318592 0x13e06288c68077 0x19202accd1025d) (w 0xb24001800f0a8a 0x37421b4059869a 0x1de402c8969065e 0x376409780f100f2)) (q (w 0x41447982c90006 0x3ac296800a80b3 0x67402c88408017 0x166007800b0ff2) (w 0x16440b8e5519c1 0xcc1a680190022 0xcc01a4059801e 0xce008800f00b2))) (q (q (w 0x25ac140807b00e1 0x2c6c078819d1702 0x37641a6819d025e 0x2bc00588930ff2) (w 0x4445988f3001e 0x224c06d8816806b 0x4401a815680b3 0xd40708c94806b)) (q (w 0xce00780330baa 0xce0198011009d 0x46019801100fd 0xe2c00cc0190072) (w 0xce0578011092a 0xcc00380191285 0x1c3c0084033815e 0x8e46ac4035869a)))) (q (q (q (w 0xd34084803511d6 0xcc05788930022 0x6401d4011818a 0xe3c02640118022) (w 0xc6408980408033 0x12c02d80950712 0x1fbc40680611472 0x4e430c8671080a)) (q (w 0x1e943df851d1732 0x19040c5833104e6 0x251c45686090c86 0xd3464885e91206) (w 0x19b400785450e3a 0xce00380030022 0x222445889af0155 0xc008866d1d02))) (q (q (w 0xce01980070df6 0x54053846503f9 0x12c07580570ae6 0x295447584e70a5a) (w 0x19343fc81a91d22 0x186438e866d0e96 0x1c007801111c2 0x2bc019889300b2)) (q (w 0xdb40974015818a 0x19fc06e8021024e 0x1d742e88b710eea 0x1904190832f12aa) (w 0x26946bf84c70c86 0x231c2f18903128e 0x18641a688c1112e 0x1c00a88bd0022)))))) (q (q (q (q (q (w 0xdc5f188be8043 0xd3400a80110042 0x560578015110a 0x22c41c5402181ae) (w 0x19b400a84950042 0x8605780070022 0xce00a8dcf0021 0x125400780a11125)) (q (w 0x3e0088021002a 0xdc008808711b1 0x304201ac007002a 0x299417186430bca) (w 0xcc19c80110642 0x253428b85190042 0xd41148b45002a 0x222a010c6fb0022))) (q (q (w 0x4401088891b9e 0x3c01b8003002a 0x2382007c0af000e 0x4600780070056) (w 0x67c00e8b1d0f01 0x13c4024814a802b 0x114001819f0bb2 0x329a00ec00f0022)) (q (w 0x6544d88031041e 0x2c76281488043 0x30e40288b4907c2 0x404783ef071e) (w 0x9c5fe802100a6 0x17640118045003a 0x3c008857b0006 0x761a584d08017)))) (q (q (q (w 0x23cc5af8b6b0261 0xa0400e8429141e 0x67c3ce88f30146 0xf5c22b801e803b) (w 0xe3c0c880eb036e 0x23fc2d488fb0986 0x4400585db118e 0x7e50f800f0a8a)) (q (w 0x741a582250f25 0xc0cd89b10f3a 0x176c44988f30af6 0x441988197033e) (w 0x76005801f102e 0x196405482ef0365 0x4c006822309ce 0x1bc2068047004a))) (q (q (w 0x23ec3a3852b0dba 0x23fc2d488c7014a 0x3c00e802d0016 0x3d401e8774801b) (w 0x15466880670252 0x176c1c7800d1caa 0x15ec001800b1126 0x1764014400b8022)) (q (w 0x224a006c00b0022 0x2bc005800d1bf6 0x4741668a9c8017 0x12c3fd80691a5e) (w 0x14c07580a70086 0x23b445c88ab0032 0x3c47188c90016 0x2c1c00a400d800e))))) (q (q (q (q (w 0x27407f4011833e 0x18c03487fb00fa 0x238c20c811d060a 0x4e003800f034a) (w 0x2f430c8143002d 0x1ec4169826300fa 0x2104353869f0ff6 0x2c43bb8b0f01ea)) (q (w 0x9c0d280130f56 0x6461c80530022 0x2400d88b91156 0x23dc005894f001a) (w 0xc003800f11c6 0x38c2001c00f112a 0xe0018007001e 0xa004c02f0205))) (q (q (w 0xd2c3c940018002 0xcc40cd879d06ea 0x24bc0a080768007 0x954095862f0966) (w 0x6b40968089058a 0x29d408980e901e6 0x130c29f818502be 0x23ac36d86530176)) (q (w 0x447f88c70016 0x8dc001400d801e 0xcc40cc80d506ea 0x67c006881719a2) (w 0x23cc33680bb005a 0x23fc00588eb1126 0xe0078001118e 0xc47d8bd911c1)))) (q (q (q (w 0x1fe2006c0070002 0x34016889d013e 0x23ec46388ff11c2 0x3c00380010006) (w 0xc30288168007 0xe003800111c2 0x1c00088e11be2 0x2c00288ea801b)) (q (w 0x400688d511fe 0x37c0044005801e 0x227448e84e70ff2 0x205c47588ff007e) (w 0x23840058893150a 0x400288fb0006 0x75a004c00f000e 0x32b408a828f0106))) (q (w 0xbc26080f301d2 0x14cc004819d0ff2 0x235447588ff000a 0x2a1440b8495001a) (w 0x1c00080030016 0x6280af001e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h28 h32 h36 h42 h44 h58 h59 h62 h64 h79 h92 h100 h106 h126 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3944,(R u1 Z3 1),(R u1 Z3 1)⟩,Z988,(R u37 Z1913 37),(R Z2698 u100 100)⟩,⟨⟨Z286,Z4051,Z286,Z286⟩,(R u32 Z1196 32),(R u121 Z2109 121),Z2887⟩,⟨(R u12 Z515 12),(R u21 Z1461 21),Z2370,(R u57 Z3117 57)⟩,⟨(R u79 Z767 79),(R u101 (R u65 Z1692 65) 101),Z2537,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1061 85),(R u37 Z1969 37),(R u62 Z2768 62)⟩,⟨⟨(R Z349 u69 69),Z4088,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),(R (R Z2196 u59 59) u171 171),(R u57 Z2924 57)⟩,⟨(R u12 Z566 12),(R u62 (R u32 Z1504 32) 62),(R Z2408 u15 15),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z797 32),(R (R Z1762 u100 100) u106 106),Z2590,Z3644⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,(R u21 Z1085 21),Z2011,Z2814⟩,⟨⟨Z405,Z4127,Z405,Z405⟩,(R u92 Z1316 92),(R (R (R Z2273 u76 76) u100 100) u106 106),(R u121 Z2940 121)⟩,⟨Z651,(R (R Z1550 u96 96) u126 126),(R u79 Z2428 79),Z3263⟩,⟨Z903,(R Z1814 u100 100),Z2630,Z3769⟩⟩,⟨⟨⟨Z139,(R Z4029 u20 20),Z139,Z139⟩,(R u21 Z1142 21),Z2047,Z2851⟩,⟨⟨(R u12 Z460 12),Z4145,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u92 Z1375 92),(R u101 Z2320 101),(R u121 Z3039 121)⟩,⟨Z716,(R u79 Z1598 79),Z2475,Z3327⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R u36 Z2655 36),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1023 92),(R u101 Z1934 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z290,Z4057,Z290,Z290⟩,Z1214,(R u42 Z2135 42),Z2893⟩,⟨(R u12 Z522 12),(R u85 Z1475 85),(R (R Z2381 u106 106) u126 126),(R u121 Z3150 121)⟩,⟨(R u79 Z772 79),Z1712,Z2551,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3991,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1066 85),(R u37 Z1974 37),Z2776⟩,⟨⟨Z372,Z4092,Z372,Z372⟩,(R u121 Z1268 121),Z2205,(R u57 Z2928 57)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u32 Z1512 32),Z2413,Z3239⟩,⟨Z818,(R u36 Z1773 36),Z2594,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4012,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),Z2019,Z2824⟩,⟨⟨(R u1 Z417 1),Z4132,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1341,(R u37 Z2284 37),(R u121 Z2944 121)⟩,⟨Z674,(R u32 Z1557 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3307⟩,⟨Z920,(R u36 Z1825 36),Z2641,Z3810⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4034,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u85 Z1157 85),Z2057,Z2856⟩,⟨⟨(R u12 Z470 12),Z4150,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u92 Z1422 92),(R u42 Z2330 42),Z3052⟩,⟨Z720,(R u32 Z1609 32),Z2480,Z3441⟩,⟨(R Z959 u20 20),(R u101 Z1892 101),(R u36 Z2664 36),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1030 92),(R u101 Z1938 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z331 79),Z4061,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1221,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2905⟩,⟨(R u79 Z550 79),(R u85 Z1487 85),Z2387,(R u62 Z3168 62)⟩,⟨(R u79 Z776 79),(R u42 (R u36 Z1727 36) 42),(R (R Z2563 u58 58) u178 178),Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3999,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,(R u101 Z1987 101),Z2798⟩,⟨⟨Z386,Z4096,Z386,Z386⟩,(R u121 Z1280 121),Z2217,(R u121 Z2932 121)⟩,⟨Z618,(R u62 (R u32 Z1516 32) 62),(R u79 Z2417 79),Z3246⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,Z2613,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4018 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),Z2025,Z2832⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2299 u173 173),(R u121 Z2981 121)⟩,⟨(R Z697 u142 142),Z1566,Z2462,(R (R Z3316 u96 96) u126 126)⟩,⟨Z924,(R (R u36 Z1841 36) u164 164),Z2645,Z3820⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4041,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u85 Z1167 85),Z2064,Z2862⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z4155,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,(R (R u92 (R Z1441 u76 76) 92) u96 96),(R u62 (R u42 Z2341 42) 62),(R u92 Z3096 92)⟩,⟨(R u79 Z751 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2484,Z3447⟩,⟨Z970,(R u101 Z1898 101),Z2677,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3960,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1046 21),Z1958,(R u62 Z2764 62)⟩,⟨⟨(R u79 Z335 79),Z4084,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2909⟩,⟨(R u79 Z556 79),Z1496,Z2399,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z792,(R u42 Z1732 42),Z2574,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4003,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z2806⟩,⟨⟨Z401,Z4102,Z401,Z401⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2221,(R u121 Z2936 121)⟩,⟨(R u79 Z645 79),Z1532,(R u79 Z2424 79),Z3259⟩,⟨(R u85 (R u65 Z873 65) 85),Z1810,(R (R Z2619 u59 59) u179 179),Z3753⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4025 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),(R u36 Z2030 36),Z2840⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1369 92),(R u101 Z2311 101),(R u121 Z3029 121)⟩,⟨Z705,Z1592,Z2469,Z3321⟩,⟨Z928,(R u37 Z1873 37),Z2649,Z3866⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4045,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1180,(R u57 Z2076 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z491,Z4161,Z491,Z491⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),(R u62 (R u42 Z2346 42) 62),Z3105⟩,⟨(R u79 Z762 79),(R u37 (R u1 Z1666 1) 37),Z2488,Z3495⟩,⟨Z981,(R u37 Z1907 37),Z2684,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3945,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1017 92),(R u37 Z1915 37),(R Z2699 u100 100)⟩,⟨⟨Z287,Z4052,Z287,Z287⟩,(R u32 Z1197 32),(R Z2112 u106 106),Z2888⟩,⟨(R u12 Z516 12),(R u21 Z1462 21),(R (R Z2376 u106 106) u126 126),(R u57 Z3118 57)⟩,⟨(R u79 Z769 79),(R u101 (R u65 Z1698 65) 101),Z2541,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3985,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R u62 Z2770 62)⟩,⟨⟨Z353,Z4089,Z353,Z353⟩,(R u57 Z1251 57),Z2198,(R u57 Z2925 57)⟩,⟨(R u12 Z567 12),(R u62 Z1507 62),Z2409,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z805 79),Z1765,Z2591,Z3645⟩⟩,⟨⟨⟨Z88,Z4009,Z88,Z88⟩,(R u85 Z1103 85),(R u36 Z2016 36),Z2815⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1325 92),(R (R (R Z2275 u76 76) u100 100) u106 106),(R u121 Z2941 121)⟩,⟨(R u79 Z660 79),(R (R Z1552 u96 96) u126 126),Z2429,Z3295⟩,⟨(R Z904 u20 20),(R u36 Z1819 36),Z2632,Z3773⟩⟩,⟨⟨⟨Z141,(R Z4030 u20 20),Z141,Z141⟩,(R u21 Z1143 21),Z2051,Z2852⟩,⟨⟨(R u12 Z462 12),Z4147,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1376 92),(R u101 Z2322 101),(R u121 Z3040 121)⟩,⟨Z717,(R u79 Z1599 79),Z2476,Z3328⟩,⟨Z954,(R u101 Z1889 101),Z2658,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1024 92),(R u101 Z1935 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z291,Z4058,Z291,Z291⟩,Z1215,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2894⟩,⟨Z528,(R u85 Z1481 85),Z2382,(R Z3155 u126 126)⟩,⟨(R u79 Z773 79),(R u42 (R u36 Z1723 36) 42),Z2557,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),(R Z1983 u167 167),Z2791⟩,⟨⟨(R Z374 u136 136),Z4093,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u121 Z1271 121),Z2207,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u62 (R u32 Z1513 32) 62),Z2414,Z3240⟩,⟨Z830,(R u36 Z1774 36),Z2604,Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4015,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),Z2020,Z2825⟩,⟨⟨(R u1 Z420 1),Z4133,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1353,(R u37 Z2287 37),(R u121 Z2945 121)⟩,⟨Z688,(R u32 Z1558 32),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3312 u96 96) u126 126)⟩,⟨Z921,(R u36 Z1830 36),Z2642,Z3813⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,(R u85 Z1158 85),(R Z2058 u100 100),Z2858⟩,⟨⟨(R u12 Z471 12),Z4151,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u92 Z1424 92),(R u62 Z2332 62),(R u92 Z3091 92)⟩,⟨Z721,(R u32 Z1614 32),Z2481,Z3443⟩,⟨Z967,(R u101 Z1894 101),(R Z2669 u20 20),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3956,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1033 92),(R u101 Z1939 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z332,Z4062,Z332,Z332⟩,Z1224,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2906⟩,⟨(R u79 Z551 79),(R u85 Z1488 85),Z2388,(R u62 Z3178 62)⟩,⟨Z777,(R u36 Z1728 36),(R (R Z2565 u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4000,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u101 Z1988 101),(R Z2800 u126 126)⟩,⟨⟨Z392,Z4097,Z392,Z392⟩,Z1288,Z2218,(R u121 Z2933 121)⟩,⟨(R (R Z639 u5 5) u15 15),(R u62 Z1518 62),(R u79 Z2418 79),Z3247⟩,⟨(R u21 (R u1 Z849 1) 21),Z1791,(R (R Z2615 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4020 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),Z2026,Z2837⟩,⟨⟨(R u65 Z437 65),Z4137,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R u121 Z3026 121)⟩,⟨Z698,Z1571,Z2466,Z3317⟩,⟨Z925,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2646,Z3823⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4042,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u85 Z1168 85),(R u57 (R u42 Z2067 42) 57),Z2863⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4156,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,(R (R u92 (R Z1443 u76 76) 92) u96 96),(R u42 Z2342 42),(R u92 Z3097 92)⟩,⟨(R u79 Z755 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2485,Z3449⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),Z2678,Z3912⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3981 u20 20),Z35,Z35⟩,(R u21 Z1050 21),(R u37 Z1959 37),Z2765⟩,⟨⟨(R u79 Z343 79),Z4085,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1239 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2910⟩,⟨(R u79 Z557 79),Z1500,Z2403,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u32 Z793 32),Z1757,Z2580,Z3561⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z2811⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2222,(R u121 Z2937 121)⟩,⟨(R u79 Z647 79),Z1543,Z2425,Z3260⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,(R (R Z2620 u59 59) u179 179),Z3755⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4026 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),Z2035,Z2841⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1370 92),(R u101 Z2313 101),(R u121 Z3036 121)⟩,⟨Z706,(R u79 Z1595 79),Z2472,Z3322⟩,⟨Z929,(R u37 Z1874 37),(R u36 Z2650 36),Z3868⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4046,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1182,(R u57 Z2080 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z502,Z4162,Z502,Z502⟩,Z1447,(R u62 (R u42 Z2348 42) 62),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3496⟩,⟨Z982,(R u37 Z1908 37),Z2686,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3947,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1020 92),(R u101 Z1932 101),Z2700⟩,⟨⟨Z288,Z4055,Z288,Z288⟩,(R u32 Z1202 32),(R u42 Z2124 42),Z2889⟩,⟨(R u12 Z520 12),(R u21 Z1464 21),(R (R Z2378 u106 106) u126 126),(R u121 Z3143 121)⟩,⟨(R u79 Z770 79),(R u101 (R u65 Z1703 65) 101),Z2547,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3986,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1064 85),(R u37 Z1971 37),(R u62 Z2771 62)⟩,⟨⟨Z369,Z4090,Z369,Z369⟩,Z1256,Z2201,(R u57 Z2926 57)⟩,⟨(R u12 Z570 12),(R u62 Z1510 62),Z2411,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z807 79),(R u36 Z1770 36),Z2592,Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4010,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u36 Z2017 36),Z2816⟩,⟨⟨(R u1 Z414 1),Z4129,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 Z1328 92),Z2276,(R u121 Z2942 121)⟩,⟨(R Z669 u69 69),Z1553,Z2435,Z3296⟩,⟨(R Z905 u20 20),(R u36 Z1821 36),Z2636,Z3774⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z4031 u20 20),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u21 Z1144 21),Z2052,Z2854⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4148,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,Z1384,Z2325,(R u121 Z3041 121)⟩,⟨Z718,(R Z1601 u96 96),Z2478,Z3372⟩,⟨Z956,(R u101 Z1890 101),(R u36 Z2659 36),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1026 92),(R u101 Z1936 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z293,Z4059,Z293,Z293⟩,Z1218,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2899⟩,⟨Z532,(R u85 Z1482 85),Z2383,(R u62 Z3166 62)⟩,⟨(R u79 Z774 79),(R u36 Z1724 36),Z2560,Z3522⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3997,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1073 85),(R u101 Z1985 101),Z2792⟩,⟨⟨(R Z379 u136 136),Z4094,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u121 Z1274 121),Z2211,(R u121 Z2930 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u32 Z1514 32),(R u79 Z2415 79),Z3242⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1775 36),Z2606,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4016,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R u36 Z2022 36),Z2829⟩,⟨⟨(R u1 Z421 1),Z4134,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1355,(R u37 Z2290 37),(R u121 Z2974 121)⟩,⟨(R Z694 u142 142),(R u32 Z1560 32),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3313 u96 96) u126 126)⟩,⟨Z922,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2643,Z3816⟩⟩,⟨⟨⟨Z179,Z4037,Z179,Z179⟩,(R u85 Z1159 85),(R Z2059 u100 100),Z2859⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4153,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,(R u92 Z1429 92),(R u62 (R u42 Z2335 42) 62),(R u92 Z3093 92)⟩,⟨Z722,(R u32 Z1620 32),Z2482,Z3445⟩,⟨Z968,(R u101 Z1895 101),Z2674,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1035 92),(R u101 Z1941 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z333,Z4064,Z333,Z333⟩,Z1227,Z2170,Z2907⟩,⟨Z554,(R u85 Z1490 85),Z2390,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u32 (R u12 Z789 12) 32),(R u42 Z1729 42),(R (R Z2566 u58 58) u178 178),Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u101 Z1995 101),(R Z2803 u126 126)⟩,⟨⟨Z395,Z4098,Z395,Z395⟩,Z1294,Z2219,(R u121 Z2934 121)⟩,⟨(R (R Z640 u5 5) u15 15),(R u62 Z1519 62),Z2420,Z3252⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,(R (R Z2616 u59 59) u179 179),Z3694⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4021 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1128,(R u36 Z2028 36),Z2838⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2307 101),(R u121 Z3027 121)⟩,⟨Z703,(R Z1579 u15 15),Z2467,Z3318⟩,⟨Z926,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2647,Z3825⟩⟩,⟨⟨⟨Z247,Z4043,Z247,Z247⟩,(R u85 Z1170 85),(R u57 (R u42 Z2070 42) 57),Z2869⟩,⟨⟨(R u42 Z478 42),Z4157,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u92 (R Z1444 u76 76) 92),(R u62 Z2343 62),(R u92 Z3098 92)⟩,⟨(R u79 Z756 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2486,Z3488⟩,⟨Z972,Z1905,Z2680,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3982 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z2766⟩,⟨⟨(R u79 Z344 79),Z4086,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2911⟩,⟨Z558,(R u32 Z1501 32),(R Z2404 u15 15),Z3211⟩,⟨(R u32 (R u12 Z794 12) 32),(R (R Z1760 u100 100) u106 106),Z2588,Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z2812⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,(R u121 Z2938 121)⟩,⟨(R u79 Z648 79),(R (R Z1548 u96 96) u126 126),(R u79 Z2426 79),Z3261⟩,⟨Z883,(R Z1812 u100 100),Z2626,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4027 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),Z2045,Z2849⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,(R u92 Z1372 92),(R u101 Z2316 101),(R u121 Z3037 121)⟩,⟨Z714,(R u79 Z1596 79),Z2473,Z3323⟩,⟨Z930,(R u37 Z1875 37),Z2652,Z3896⟩⟩,⟨⟨⟨Z284,Z4047,Z284,Z284⟩,(R u32 Z1190 32),(R u121 Z2102 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4164,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u21 Z1449 21),(R u62 Z2349 62),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u79 Z765 79),(R u37 (R u1 Z1677 1) 37),Z2511,Z3498⟩,⟨Z983,(R u37 Z1910 37),Z2688,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3948,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,(R u101 Z1933 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z289,Z4056,Z289,Z289⟩,(R Z1205 u20 20),(R u42 Z2126 42),Z2890⟩,⟨(R u12 Z521 12),(R Z1470 u157 157),(R (R Z2380 u106 106) u126 126),(R u121 Z3144 121)⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1704 65) 101),Z2548,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3989,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1065 85),(R u37 Z1972 37),(R u62 Z2773 62)⟩,⟨⟨Z371,Z4091,Z371,Z371⟩,(R u121 Z1265 121),Z2204,(R u57 Z2927 57)⟩,⟨(R u12 Z576 12),(R u32 Z1511 32),(R u79 Z2412 79),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z812 79),(R u36 Z1771 36),Z2593,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4011,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R u36 Z2018 36),Z2823⟩,⟨⟨(R u1 Z415 1),Z4130,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1339,(R u37 Z2278 37),(R u121 Z2943 121)⟩,⟨Z671,(R u32 Z1554 32),Z2439,Z3298⟩,⟨(R Z906 u20 20),(R u36 Z1822 36),Z2639,Z3794⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4033 u20 20),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1156 85),Z2053,Z2855⟩,⟨⟨(R u42 Z469 42),Z4149,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1393,Z2329,Z3050⟩,⟨Z719,(R u32 Z1608 32),Z2479,Z3427⟩,⟨(R Z957 u20 20),(R u101 Z1891 101),(R u36 Z2661 36),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1029 92),(R u101 Z1937 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z298 u69 69),Z4060,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2900⟩,⟨(R Z538 u15 15),(R u85 Z1484 85),Z2385,(R u62 Z3167 62)⟩,⟨(R u79 Z775 79),(R u42 (R u36 Z1726 36) 42),(R (R Z2562 u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),Z2795⟩,⟨⟨Z383,Z4095,Z383,Z383⟩,(R u121 Z1277 121),Z2214,(R u121 Z2931 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u62 (R u32 Z1515 32) 62),Z2416,Z3245⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,Z2610,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4017 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1110 85),(R u36 Z2023 36),Z2830⟩,⟨⟨(R Z429 u137 137),Z4135,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1358,(R u37 Z2291 37),(R u121 Z2976 121)⟩,⟨(R Z695 u142 142),(R u32 Z1562 32),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3314 u96 96) u126 126)⟩,⟨Z923,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2644,Z3817⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4040,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u85 Z1166 85),(R Z2060 u100 100),Z2860⟩,⟨⟨(R u12 Z473 12),Z4154,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u92 Z1435 92),(R u42 Z2340 42),(R u92 Z3094 92)⟩,⟨Z723,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2483,Z3446⟩,⟨Z969,(R u101 Z1896 101),Z2675,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,Z1957,Z2753⟩,⟨⟨(R u79 Z334 79),Z4083,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1230 u96 96),Z2188,Z2908⟩,⟨(R u79 Z555 79),(R u85 Z1493 85),Z2394,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u12 Z790 12),(R u42 Z1730 42),(R (R Z2567 u58 58) u178 178),Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1079 21),(R u101 Z1996 101),(R Z2804 u126 126)⟩,⟨⟨Z400,Z4101,Z400,Z400⟩,Z1296,Z2220,(R u121 Z2935 121)⟩,⟨(R (R Z642 u5 5) u15 15),(R u62 Z1520 62),(R u79 Z2421 79),Z3258⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,(R (R Z2618 u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4024 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u36 Z2029 36),Z2839⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2310 101),(R u121 Z3028 121)⟩,⟨Z704,(R u79 Z1591 79),Z2468,Z3319⟩,⟨Z927,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2648,Z3854⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4044,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1171 85),(R u57 (R u42 Z2074 42) 57),Z2875⟩,⟨⟨(R u42 Z479 42),Z4160,(R u42 Z479 42),(R u42 Z479 42)⟩,(R (R u92 (R Z1445 u76 76) 92) u96 96),(R u62 Z2345 62),Z3099⟩,⟨(R u79 Z761 79),Z1659,Z2487,Z3491⟩,⟨Z980,(R u37 Z1906 37),Z2682,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3983,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R u62 Z2767 62)⟩,⟨⟨(R u79 Z346 79),Z4087,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2923 57)⟩,⟨(R Z562 u76 76),(R u32 Z1503 32),(R Z2406 u15 15),Z3231⟩,⟨(R u32 (R u12 Z796 12) 32),(R Z1761 u100 100),Z2589,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1084 21),Z2009,Z2813⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2271 u76 76) u100 100) u106 106),(R u121 Z2939 121)⟩,⟨Z650,(R (R Z1549 u96 96) u126 126),(R u79 Z2427 79),Z3262⟩,⟨Z901,(R Z1813 u100 100),Z2627,Z3757⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4028 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),Z2046,Z2850⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,(R u92 Z1373 92),(R u101 Z2317 101),(R u121 Z3038 121)⟩,⟨Z715,Z1597,Z2474,Z3325⟩,⟨Z932,(R u37 Z1879 37),(R u36 Z2653 36),Z3899⟩⟩,⟨⟨⟨Z285,Z4049,Z285,Z285⟩,(R u32 Z1191 32),(R u121 Z2106 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,(R u21 Z1458 21),Z2359,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u79 Z766 79),(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3500⟩,⟨Z985,(R u37 Z1911 37),Z2691,(R Z3943 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
