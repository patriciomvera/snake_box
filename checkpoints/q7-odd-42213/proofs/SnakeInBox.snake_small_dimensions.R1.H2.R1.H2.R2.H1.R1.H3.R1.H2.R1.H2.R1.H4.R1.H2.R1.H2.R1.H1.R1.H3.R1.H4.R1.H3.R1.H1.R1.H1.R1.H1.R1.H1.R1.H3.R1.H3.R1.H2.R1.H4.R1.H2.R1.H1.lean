import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s2752834 : Store4 := (node (node (node (node (node (lf 155655) (lf 7583703087) (lf 1745101) (lf 3211615)) (node (lf 11745239183) (lf 136351858475176) (lf 1071984270166999206) (lf 11275567144)) (node (lf 10537361557) (lf 125907840311429) (lf 3080313) (lf 15435874371)) (node (lf 127005338427527) (lf 16040714383) (lf 3227941) (lf 127005338427527))) (node (node (lf 2483200005) (lf 92484965266054652776169490) (lf 14967038159) (lf 3506535)) (node (lf 10134659219) (lf 139100906021045) (lf 2056427) (lf 12215148598)) (node (lf 303139) (lf 127007486173319) (lf 16846119099) (lf 136353669906516)) (node (lf 8560118009301034123400) (lf 14698602707) (lf 3309867) (lf 8560118009301034123400))) (node (node (lf 4764803079) (lf 103916265447573) (lf 2105553) (lf 3408249)) (node (lf 117110136283283) (lf 140200551866551) (lf 69826572574767) (lf 117659019165736)) (node (lf 55528894275589) (lf 1794253) (lf 1153061709118423230) (lf 139653278580836)) (node (lf 11879686309) (lf 1540278906820018198) (lf 3440961) (lf 11879686309))) (node (node (lf 73735) (lf 105015777091751) (lf 1062977070778040484) (lf 1335440)) (node (lf 118209782145171) (lf 1614019) (lf 1007699) (lf 139650057355316)) (node (lf 56628003282983) (lf 1695823) (lf 3326211) (lf 17046683760)) (node (lf 7449468967) (lf 16711885013) (lf 3195211) (lf 7449468967)))) (node (node (node (lf 1335429) (lf 7583703081) (lf 1679517) (lf 3514795)) (node (lf 927837190414786694) (lf 12819341499) (lf 136904835916005) (lf 1597596)) (node (lf 10537312397) (lf 1026932878448541828) (lf 140754200363224) (lf 1597552)) (node (lf 1384489) (lf 7583965261) (lf 3211559) (lf 1384489))) (node (node (lf 10000343173) (lf 12550856883) (lf 1827023) (lf 3285391)) (node (lf 14161240211) (lf 139100905971869) (lf 62129722466349) (lf 14362632278)) (node (lf 1351843) (lf 4765294601) (lf 2089087) (lf 126458199326806)) (node (lf 1433773) (lf 1744981) (lf 3375413) (lf 1433773))) (node (node (lf 10134560903) (lf 828761849185206420) (lf 6913040483) (lf 3506553)) (node (lf 954848892909928580) (lf 17114325175) (lf 131407143362735) (lf 16912810024)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 17249067261) (lf 16913317990)) (node (lf 12684992677) (lf 122610110881991) (lf 3178821) (lf 12684992677))) (node (node (lf 335881) (lf 100617327796375) (lf 1892455) (lf 1179715)) (node (lf 118209782145159) (lf 1613893) (lf 679987) (lf 117659958689846)) (node (lf 56628540203047) (lf 7449731143) (lf 3514795) (lf 56628540203047)) (node (lf 11879702671) (lf 8255168603) (lf 3359055) (lf 11879702671)))) (node (node (node (lf 1597575) (lf 97318457376912) (lf 16980222109) (lf 3391845)) (node (lf 7674638247921714299016) (lf 16845889723) (lf 128108541542568) (lf 15436316774)) (node (lf 12819062927) (lf 6912925767) (lf 1153058409375531192) (lf 2064579)) (node (lf 1333088032240467976) (lf 5839167571) (lf 3375401) (lf 1333088032240467976))) (node (node (lf 11074117765) (lf 33538661834789) (lf 17114587355) (lf 3441009)) (node (lf 5704425491) (lf 4228341815) (lf 130307497500845) (lf 1335408)) (node (lf 1351717) (lf 180324605132808) (lf 1720444884026638398) (lf 16913186902)) (node (lf 1532067) (lf 186922681532436) (lf 3522869) (lf 1532067))) (node (node (lf 11208351879) (lf 34638307581975) (lf 1876069) (lf 3416479)) (node (lf 3691175943) (lf 516157) (lf 62129856946257) (lf 116560312827956)) (node (lf 125905424130181) (lf 1712333) (lf 3162371) (lf 16643981419)) (node (lf 15906349229) (lf 999917878962176198) (lf 3342663) (lf 15906349229))) (node (node (lf 86321394720901) (lf 828762948696850582) (lf 1612345298024710182) (lf 15302000740)) (node (lf 188425) (lf 6778691653) (lf 1859795) (lf 12214730806)) (node (lf 88859811120682653817520134) (lf 100949364644900102929432590) (lf 3277079) (lf 88859811120682653817520134)) (node (lf 16040452263) (lf 16846151899) (lf 3490133) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 3959857203) (lf 1576312102422495310) (lf 3359079)) (node (lf 1204243) (lf 1548349) (lf 1007723) (lf 16644276344)) (node (lf 122058542629014) (lf 56630687883271) (lf 16980599003) (lf 125358553464916)) (node (lf 6789194545579406164104) (lf 5839151123) (lf 3506473) (lf 6789194545579406164104))) (node (node (lf 13221798021) (lf 1387141674136125460) (lf 17114587343) (lf 3359091)) (node (lf 5704687637) (lf 8523341871) (lf 1957999) (lf 17046986878)) (node (lf 55528894308389) (lf 876635) (lf 141304358887615) (lf 15772450916)) (node (lf 4094042157) (lf 52232641470535) (lf 3522871) (lf 4094042157))) (node (node (lf 13356032135) (lf 1396149973036613654) (lf 1603340847750594596) (lf 3441023)) (node (lf 47832446984199) (lf 565315) (lf 1657386792662171696) (lf 12080472116)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 3252619) (lf 17046683755)) (node (lf 3288719399) (lf 999917328870719638) (lf 3457353) (lf 3288719399))) (node (node (lf 112711552868493) (lf 136901614297269) (lf 128108608413863) (lf 2064528)) (node (lf 14698127515) (lf 46734412128261) (lf 2039929) (lf 14228676692)) (node (lf 100616656707719) (lf 14966972615) (lf 3473689) (lf 100616656707719)) (node (lf 8781505959783715618958) (lf 2072795) (lf 3424599) (lf 8781505959783715618958))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288703017) (lf 2072789) (lf 3293535)) (node (lf 13892722831) (lf 136351858458792) (lf 1044962122311188646) (lf 12080873524)) (node (lf 10537361549) (lf 125908377182341) (lf 3080313) (lf 15436636262)) (node (lf 127005875298439) (lf 8781650092566125265038) (lf 3309861) (lf 127005875298439))) (node (node (lf 4630683653) (lf 12282405043) (lf 17114587351) (lf 3539303)) (node (lf 10403094675) (lf 139100906021021) (lf 1941613) (lf 1335363)) (node (lf 319523) (lf 127008023044231) (lf 9372081034554964132026) (lf 16913170516)) (node (lf 8560118009301034107016) (lf 14430134419) (lf 3326251) (lf 8560118009301034107016))) (node (node (lf 2617434119) (lf 101716973625493) (lf 17248755921) (lf 3424633)) (node (lf 99516339626117) (lf 17114325179) (lf 110620845065368920025317422) (lf 11275165736)) (node (lf 88253503491431971867082756) (lf 1695939) (lf 1153061708313116862) (lf 15435915366)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3506497) (lf 12685025453))) (node (node (lf 2751537159) (lf 105015777091735) (lf 1044961022799544484) (lf 11275468840)) (node (lf 12282159239) (lf 1630403) (lf 1007667) (lf 12214362166)) (node (lf 30239321546759) (lf 5436465223) (lf 3350935) (lf 16913465464)) (node (lf 91277957943850287122137102) (lf 136354006221012) (lf 3244363) (lf 91277957943850287122137102)))) (node (node (node (lf 1597573) (lf 97318524493969) (lf 2072733) (lf 3309923)) (node (lf 114908697043081) (lf 16845873339) (lf 128108608659625) (lf 14228357204)) (node (lf 12684861581) (lf 1630279) (lf 140754200363192) (lf 16643981379)) (node (lf 26940786663461) (lf 14027448465) (lf 3227943) (lf 26940786663461))) (node (node (lf 11074084997) (lf 12282388627) (lf 2089183) (lf 3342703)) (node (lf 7748434236364146507923) (lf 139100905906333) (lf 13429720636300764741676) (lf 15302156388)) (node (lf 1368227) (lf 5436399625) (lf 1720444884832075870) (lf 15772336214)) (node (lf 1532077) (lf 186922681647172) (lf 3391797) (lf 1532077))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 106993846205060452603936802) (lf 3539321)) (node (lf 1237015) (lf 17114325167) (lf 140203773255855) (lf 139649252048936)) (node (lf 125905692598437) (lf 1679437) (lf 17249067257) (lf 139653412798566)) (node (lf 11611185293) (lf 119311441649815) (lf 3293509) (lf 11611185293))) (node (node (lf 92918464454791) (lf 105015642742935) (lf 61029808136231) (lf 1597584)) (node (lf 963870385950048390) (lf 5704884293) (lf 1666398938913718322) (lf 125356540198966)) (node (lf 56628540137479) (lf 5302181903) (lf 3547567) (lf 56628540137479)) (node (lf 16040468655) (lf 1794259) (lf 3375445) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 97318323159184) (lf 1826911) (lf 3457381)) (node (lf 936845489248256140) (lf 12550824091) (lf 893035) (lf 1278059)) (node (lf 12819030159) (lf 5839052807) (lf 8523833435) (lf 17046683715)) (node (lf 1333091880732508168) (lf 6107603027) (lf 3408169) (lf 1333091880732508168))) (node (node (lf 13221601413) (lf 29140480991253) (lf 140202699579599) (lf 3457393)) (node (lf 46732801122323) (lf 8523341883) (lf 1135037413930598604) (lf 16644333688)) (node (lf 29140078370853) (lf 180325276237832) (lf 141304358985967) (lf 139652339056726)) (node (lf 1053944579064430754) (lf 117112149942421) (lf 3359031) (lf 1053944579064430754))) (node (node (lf 13355835527) (lf 1396149973036711974) (lf 59930162520101) (lf 3359103)) (node (lf 5838659591) (lf 516145) (lf 62129856716849) (lf 117659824472116)) (node (lf 99517413499013) (lf 15906513101) (lf 3187075) (lf 16644923512)) (node (lf 15906218125) (lf 999917878962176150) (lf 3375433) (lf 15906218125))) (node (node (lf 95117487743109) (lf 855785096552431766) (lf 1612349146650951718) (lf 15436218470)) (node (lf 153933104447496) (lf 5704818693) (lf 1859763) (lf 16912924726)) (node (lf 88859811120685952352403462) (lf 14027448519) (lf 3293463) (lf 88859811120685952352403462)) (node (lf 12819226767) (lf 14698569883) (lf 3539285) (lf 12819226767)))) (node (node (node (lf 1409359877) (lf 3557187603) (lf 1576329145188302926) (lf 3408231)) (node (lf 3422724115) (lf 4094124085) (lf 1941739) (lf 2064540)) (node (lf 122058542629006) (lf 98531217821735768159698950) (lf 16980598971) (lf 126458065109076)) (node (lf 8560118009301034123428) (lf 6107586579) (lf 3522857) (lf 8560118009301034123428))) (node (node (lf 7231862348606289805445) (lf 1387137825643986964) (lf 14967054545) (lf 3391859)) (node (lf 46732801122309) (lf 69823216705591) (lf 69826572574823) (lf 100066832859176)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 140204578824383) (lf 15301738596)) (node (lf 4094009381) (lf 52232641372183) (lf 3350935) (lf 4094009381))) (node (node (lf 7305658333200028598407) (lf 11437260579116744491030) (lf 1603336999258325028) (lf 3473791)) (node (lf 10256777044238822162438) (lf 581699) (lf 1657386792661942320) (lf 12080513076)) (node (lf 8412490009117514285188) (lf 1941709) (lf 3260675) (lf 17047576702)) (node (lf 4228259887) (lf 14564384981) (lf 3490121) (lf 4228259887))) (node (node (lf 918828892453707908) (lf 136901614297257) (lf 127008828350631) (lf 17046831230)) (node (lf 102814874558611) (lf 55531042021381) (lf 3080313) (lf 14362001475)) (node (lf 127005875314855) (lf 16040714439) (lf 3490073) (lf 127005875314855)) (node (lf 1450033) (lf 1794205) (lf 3473751) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 62125695672361) (lf 1745053) (lf 3318163)) (node (lf 11745222791) (lf 4228358203) (lf 1071984270166769830) (lf 12215091254)) (node (lf 12684861595) (lf 1026937276964839618) (lf 141303956185273) (lf 1925187)) (node (lf 6715398561535624495238) (lf 1712209) (lf 3326245) (lf 6715398561535624495238))) (node (node (lf 4630814725) (lf 12550840499) (lf 1827031) (lf 3309933)) (node (lf 14161191059) (lf 103915996946589) (lf 62129722662989) (lf 1597603)) (node (lf 417827) (lf 963883583311200390) (lf 139105067180221) (lf 139652204838996)) (node (lf 385069) (lf 14698569875) (lf 3522863) (lf 385069))) (node (node (lf 4764917767) (lf 846777897163571364) (lf 140752388292816) (lf 3449251)) (node (lf 117110136348821) (lf 12819292335) (lf 140203773452495) (lf 11275206696)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 1148555359906676926) (lf 15435956326)) (node (lf 11879686285) (lf 122610110882003) (lf 3522881) (lf 11879686285))) (node (node (lf 2751537157) (lf 101717107859607) (lf 1062975421309026468) (lf 12080775220)) (node (lf 14429642887) (lf 1728707) (lf 811091) (lf 13087719478)) (node (lf 56628540153895) (lf 6376005711) (lf 3416479) (lf 139654620758136)) (node (lf 11879702695) (lf 1794139) (lf 3293515) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 97318390276241) (lf 14295867549) (lf 3342691)) (node (lf 792713258540826760) (lf 12819325107) (lf 136904835915945) (lf 14362574934)) (node (lf 846763051944411276) (lf 5839118407) (lf 140754200232120) (lf 16644595832)) (node (lf 22542605918217) (lf 14027432081) (lf 3309863) (lf 22542605918217))) (node (node (lf 13221568645) (lf 12550824083) (lf 140202699612375) (lf 3375473)) (node (lf 1220629) (lf 1135011022429847708) (lf 139104127590605) (lf 15436374118)) (node (lf 1466531) (lf 5436383241) (lf 1720444884832075838) (lf 14362214486)) (node (lf 1532079) (lf 186922681647124) (lf 3473717) (lf 1532079))) (node (node (lf 13355786375) (lf 846777897163456660) (lf 15504023779) (lf 3187075)) (node (lf 3691175955) (lf 1144019321196298414) (lf 1076488969238724782) (lf 100067638165556)) (node (lf 99517145063557) (lf 5436448837) (lf 17249050873) (lf 917611)) (node (lf 15906218149) (lf 118211661586583) (lf 3342661) (lf 15906218149))) (node (node (lf 92918464454789) (lf 855785096552530086) (lf 1612349146651181126) (lf 14228258900)) (node (lf 188437) (lf 6778626117) (lf 2056403) (lf 126456051843126)) (node (lf 88858040197222780681601030) (lf 7449862223) (lf 3383707) (lf 88858040197222780681601030)) (node (lf 12819226791) (lf 2056411) (lf 3391829) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 1466419) (lf 69825364451415) (lf 3506533)) (node (lf 936845489248256136) (lf 16845856923) (lf 909419) (lf 1925276)) (node (lf 14966841495) (lf 6912794631) (lf 8523833403) (lf 17047249022)) (node (lf 1333091880732491784) (lf 5704933395) (lf 3424553) (lf 1333091880732491784))) (node (node (lf 11074183301) (lf 33538661720085) (lf 14967038159) (lf 3482023)) (node (lf 3556941829) (lf 4228309039) (lf 1067481769849749676) (lf 2064419)) (node (lf 55528357437477) (lf 180325276221448) (lf 141304358985951) (lf 126459138850916)) (node (lf 1417261) (lf 972894631594852500) (lf 3408183) (lf 1417261))) (node (node (lf 11208417415) (lf 1396149973036711958) (lf 55531981545509) (lf 3383707)) (node (lf 5838921751) (lf 175926021685296) (lf 62129722499121) (lf 125356405981236)) (node (lf 125906229502117) (lf 1679557) (lf 3195139) (lf 2064491)) (node (lf 8707709976289488437388) (lf 972895731106496662) (lf 3408201) (lf 8707709976289488437388))) (node (node (lf 95118293082253) (lf 855784546461073558) (lf 131407277777095) (lf 1179760)) (node (lf 10537361555) (lf 6778560517) (lf 1728691) (lf 139650191573046)) (node (lf 100617059377319) (lf 16040730831) (lf 3375385) (lf 100617059377319)) (node (lf 16040583343) (lf 16846119067) (lf 3359063) (lf 16040583343)))) (node (node (node (lf 2483101701) (lf 3959873587) (lf 14967070935) (lf 3424615)) (node (lf 3422740499) (lf 4094074925) (lf 1958123) (lf 17046929534)) (node (lf 122058542596238) (lf 127008023109831) (lf 17114816731) (lf 14227955796)) (node (lf 8560081976655523119240) (lf 14430150867) (lf 3195179) (lf 8560081976655523119240))) (node (node (lf 1105927) (lf 1387141674136010772) (lf 1777873) (lf 3252619)) (node (lf 10182981059645083369476) (lf 69823216672815) (lf 62129856897071) (lf 11274838056)) (node (lf 55528894341157) (lf 1695949) (lf 1153061709118554334) (lf 136354743648356)) (node (lf 7315234853) (lf 1540282755446358086) (lf 3375425) (lf 7315234853))) (node (node (lf 1122313) (lf 105015777091763) (lf 1603340847750348836) (lf 3539327)) (node (lf 12282159251) (lf 680003) (lf 1657386792527724592) (lf 136351522422836)) (node (lf 1368103) (lf 1679501) (lf 3293443) (lf 16643981424)) (node (lf 7449485359) (lf 136903762043093) (lf 3539273) (lf 7449485359))) (node (node (lf 9731956871) (lf 136901614280873) (lf 131407143297191) (lf 1277987)) (node (lf 981886983818403986) (lf 97926681115943859833552900) (lf 3080313) (lf 14362894422)) (node (lf 127004935774343) (lf 13893165199) (lf 3522841) (lf 127004935774343)) (node (lf 3288719401) (lf 14698586269) (lf 3490135) (lf 3288719401))))) (node (node (node (node (lf 1204357) (lf 7583703085) (lf 2072781) (lf 3342687)) (node (lf 13892968591) (lf 4094124083) (lf 1071983720075411622) (lf 1278019)) (node (lf 103914386137229) (lf 954875284410613892) (lf 141303956054201) (lf 917571)) (node (lf 8486285992611741450374) (lf 7583965263) (lf 3162407) (lf 8486285992611741450374))) (node (node (lf 9463472261) (lf 12148170899) (lf 17114587343) (lf 3342701)) (node (lf 14161207443) (lf 139100905971885) (lf 62129722662957) (lf 14228414548)) (node (lf 811043) (lf 1035941177349128326) (lf 1153060609606910140) (lf 125358687682646)) (node (lf 10994736881380318609442) (lf 8043744303020015894674) (lf 3309875) (lf 10994736881380318609442))) (node (node (lf 4765048839) (lf 846777897163571348) (lf 1859683) (lf 3473785)) (node (lf 117110136283269) (lf 140200551833775) (lf 140203773452463) (lf 136350717116456)) (node (lf 88255274414894044026257412) (lf 1794243) (lf 141304359002361) (lf 136354877866086)) (node (lf 15906250925) (lf 119311441748119) (lf 3547567) (lf 15906250925))) (node (node (lf 73733) (lf 105015642841255) (lf 1062977070777794724) (lf 12214992950)) (node (lf 14429905047) (lf 1859779) (lf 811059) (lf 116560447045686)) (node (lf 56627600613383) (lf 6375989319) (lf 3449251) (lf 17047715966)) (node (lf 12819243183) (lf 6376087635) (lf 3342667) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 97318457409704) (lf 16980287645) (lf 3375461)) (node (lf 936828446616682632) (lf 12819325083) (lf 136904835899561) (lf 15302099044)) (node (lf 10403111055) (lf 6912860231) (lf 136904768684216) (lf 2064451)) (node (lf 1333091880732508196) (lf 1728595) (lf 3326247) (lf 1333091880732508196))) (node (node (lf 10000375941) (lf 1482805) (lf 14967070935) (lf 3408241)) (node (lf 3556941843) (lf 1564735) (lf 139104127590573) (lf 1925283)) (node (lf 1859747) (lf 180325276237892) (lf 1720444884831944766) (lf 136353804124246)) (node (lf 1925295) (lf 1531270608053633044) (lf 3506485) (lf 1925295))) (node (node (lf 10134610055) (lf 1499191) (lf 8634112179769926238370) (lf 3219847)) (node (lf 5838659603) (lf 4228358193) (lf 1144045712696787118) (lf 13087703092)) (node (lf 125906229469349) (lf 7315529805) (lf 141304291885304) (lf 1925232)) (node (lf 12684992653) (lf 122609976533143) (lf 3211591) (lf 12684992653))) (node (node (lf 92368171745412) (lf 855785096552530070) (lf 1612349146651181094) (lf 14362476630)) (node (lf 1543675913) (lf 5167947781) (lf 2056371) (lf 12214689846)) (node (lf 88859811084653856798556166) (lf 7449731087) (lf 3326229) (lf 88859811084653856798556166)) (node (lf 11745419407) (lf 1794203) (lf 3473749) (lf 11745419407)))) (node (node (node (lf 873787397950718084) (lf 3691421747) (lf 69825364418639) (lf 3539301)) (node (lf 936845489248239752) (lf 9224227824150620029082) (lf 876643) (lf 1278064)) (node (lf 122056126677134) (lf 56630687948871) (lf 17114833147) (lf 117661971955796)) (node (lf 101716705222823) (lf 6107619411) (lf 3457321) (lf 101716705222823))) (node (node (lf 13221666949) (lf 1387141674136125476) (lf 17114587351) (lf 3539313)) (node (lf 5704425477) (lf 8523341879) (lf 1135037413930401964) (lf 2064547)) (node (lf 29139809902597) (lf 647245) (lf 141304358887647) (lf 15301697636)) (node (lf 3288703013) (lf 1761367) (lf 3506487) (lf 3288703013))) (node (node (lf 13355901063) (lf 1396146124410372118) (lf 1603340847750594628) (lf 3408255)) (node (lf 47832446984211) (lf 1597507) (lf 1657386792662171728) (lf 126455917625396)) (node (lf 125906229436549) (lf 15906480325) (lf 3227907) (lf 2064619)) (node (lf 1433647) (lf 999917878962077846) (lf 3424585) (lf 1433647))) (node (node (lf 112710479126669) (lf 101717107974313) (lf 131407277777063) (lf 16644178040)) (node (lf 12550643867) (lf 55531042086981) (lf 137454121795762) (lf 14227767363)) (node (lf 127005338443943) (lf 14027448463) (lf 3408153) (lf 127005338443943)) (node (lf 16040452239) (lf 1794261) (lf 3408215) (lf 16040452239)))) (node (node (node (lf 4630585349) (lf 3691405331) (lf 1827035) (lf 3457383)) (node (lf 5570224147) (lf 103916399665309) (lf 1925347) (lf 12080930868)) (node (lf 999903581216882830) (lf 118211393151111) (lf 17114816699) (lf 14227996756)) (node (lf 8560118005452542083208) (lf 14295916691) (lf 3244331) (lf 8560118005452542083208))) (node (node (lf 2617319431) (lf 103916265447589) (lf 2105561) (lf 3375481)) (node (lf 99516339626131) (lf 12819325111) (lf 69826572574799) (lf 116559507521576)) (node (lf 55528357404677) (lf 1679555) (lf 1153061709118554302) (lf 16913301604)) (node (lf 7315365933) (lf 1540282755446358038) (lf 3408193) (lf 7315365933))) (node (node (lf 2751537159) (lf 101717107957927) (lf 1062977070778040516) (lf 1278096)) (node (lf 14429642899) (lf 811075) (lf 1007715) (lf 16912908340)) (node (lf 30239724216359) (lf 15906480269) (lf 3318163) (lf 2064496)) (node (lf 4228243495) (lf 16711885015) (lf 3162443) (lf 4228243495))) (node (node (lf 113809185431687) (lf 101717040857256) (lf 1071984270166999238) (lf 1335452)) (node (lf 86322065875085) (lf 125908377247941) (lf 3080313) (lf 15302418532)) (node (lf 127005875364007) (lf 16040845519) (lf 3178789) (lf 127005875364007)) (node (lf 62125695688745) (lf 16980336797) (lf 3539287) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9323b4c3110779 0x1dae0618153054a 0x9323b6c22304dd 0xefa3b7c0c3029a) (w 0x138429747718722 0x47402b83828ee7 0x1dd60f381eb0852 0x8e23bbc6510c21)) (q (w 0x1dee10b87798172 0x17d23bec43307a1 0x1e062e9877f8caa 0x94a3c1c6550b65) (w 0x5140d382bd02be 0x154c2ac857f0b3e 0x1e1600185510aae 0x14b23c3c4f30901))) (q (q (w 0x13b429e47898976 0x1e363bf85748f17 0x16dc29784e304a9 0x17f42b385690cb2) (w 0x107c1a445678bf2 0x85c12a45698852 0x1e461c883ac8f1f 0x4323c9c6550ca5)) (q (w 0x11b23cac0f5017e 0x195431f47978892 0x17aa3ccc4ff0ca6 0x17823cdc5f50caa) (w 0x18e4275479d8c9e 0x18d42fd46398ada 0xb24139479f8c3e 0x1e8e272845a8f43)))) (q (q (q (w 0x17b23d2c2c904dd 0x10941e947a78ca2 0xef4270852a8f53 0x1eb628b85268f57) (w 0x6ca3d7c2b70a5d 0x85c11d47b18292 0x186432a862c8f67 0x157e2af85728f6b)) (q (w 0xcec2d086050bc9 0x5e41384573834e 0x1ee611382468f6f 0xdbe1b5836f0f55) (w 0x168e0d385630b45 0x1eae2d586510c81 0x1ef63d987bb89fe 0x16aa3dfc1c10365))) (q (q (w 0x1c3400b47c18ca2 0x18242d7470d8d66 0xebc11d87c38be2 0x184c31a85ee8f8b) (w 0x1f2622d83af0f8f 0x6ca3e5c2a9048d 0x18242f842c18582 0x1f362a3850a8be3)) (q (w 0x190a3e7c27d0a15 0x190e27e85c10c8a 0xf5a3e8c7a70c81 0x195430c47d3884a) (w 0x1f5627a82708c33 0x69a3ebc4e9075d 0x9c435045a18b42 0x1f2a3ecc12b025a))))) (q (q (q (q (w 0xfb427b47cb8446 0xfc429a85228fb7 0x94a0d7c1af035a 0x19442c943f1856e) (w 0x1f761ab84b68a6b 0x17e23efc52109ed 0x1f8632c85f98c8a 0x19142eb47e3877a)) (q (w 0x1f9e28b853c8fcb 0x167c3f4c63d0aad 0x73425b47eb8006 0x6ca3f6c45f08c6) (w 0x19142ca47ef854e 0x1fbe15087ee8b2b 0xcec00187e90bc5 0x1ec63d882488fd3))) (q (q (w 0x8da3f8c3030fd9 0x88c1244237842e 0x17b432885d48fe7 0x1fde27382528feb) (w 0x6ca3fcc21704a5 0xb32151c2a30556 0xaae08e8117051e 0x2aa2b0c5630ac1)) (q (w 0x71c3ee4563844e 0x53c23081a308c6 0x139422b47dd84fa 0x15942f686110756) (w 0xafc0e481b28c23 0x88c3b68249048e 0x1ff611484f68ff7 0x16dc3ffc6090bf9)))) (q (q (q (w 0x1ee605f87b89003 0x1f2a401c2290365 0x146427b48058186 0x150c1e48508900f) (w 0x20261bc83248793 0x65e0f281970309 0x6ca405c8090a85 0x8240c9480d8a3e)) (q (w 0x20464008256901f 0x1664409c6090bb5 0x15f62b5857c902b 0xcca217c42f07a5) (w 0xbc41d8481780d2 0x206e17883aa9033 0x155e2ac85570005 0xeb229ac5350bd9))) (q (q (w 0x16ac2f6823b09d2 0x16ae07b81188ab3 0xcc23efc3a10fbd 0xbc436a481d80d2) (w 0x5fc401826e903f 0x2e436648218256 0x209611182449047 0x16e22cdc56b0b35)) (q (w 0x5dc0d945b98ad6 0x20a605c87b2904f 0x69a2b5c56b0b61 0x55441245b18fd6) (w 0x20ae13c87f28fd7 0x118a2acc0b90ab1 0x15641d8813105d2 0x69a2acc0b90bda)))))) (q (q (q (q (q (w 0x137c22b459f8b3e 0x178e2f1833a905b 0x20be152829f0365 0x1284277828b0f61) (w 0x18ce31a86328f63 0x8ea418c2f1065d 0x204c19748338fae 0x20de01a8246906b)) (q (w 0x8ea41cc1c9048d 0x18d42ec483b8172 0x20f605c86828bb3 0x1eba41fc7f5075d) (w 0x16cc32983f109c6 0x9e4412456d8ada 0x210607b82968ca7 0x1db2421c0690cc5))) (q (q (w 0x12bc230484584f2 0xfc4271852e908f 0x212e3d385769093 0x15462a985510005) (w 0xeb22a9c0690321 0x16a22b2c5650bda 0x18d42cb484d8efe 0x204640883c08b2f)) (q (w 0x1512427c0d5042e 0x15ac41d48518592 0x2036250880c90a7 0x65a42ac0f90691) (w 0xb8c19241978256 0x215e10b8256864b 0x21661e084e904ad 0x216242dc30308c5)))) (q (q (q (w 0xab242cc5b30bea 0x64242ec1d10516 0x1d4049485f8272 0xe7c11584f690c3) (w 0x207440a885e90c7 0xb0c2a2481580d2 0x2196271823890bf 0x16ce2d986550b21)) (q (w 0xf4a051c0a3022d 0xa4c27b4867873a 0xf3c4044293852a 0x1e74300429585c6) (w 0x147c42f43cf8676 0x1e760f780888a3f 0x96e12d88010781 0x202a0e4c1c90559))) (q (q (w 0x6140f682ad8792 0xf2602c82e30256 0x1c8a400c391109d 0x1cc41f0884f0722) (w 0x145c28486df0de6 0x14f2404c30b02ba 0xf243e788090856 0x14221e4c47d08f2)) (q (w 0xf2623c83c907be 0xb8c1e482610559 0x142c23e847900b2 0x200439242ad88f2) (w 0x14241ef83e10e66 0x164440743c98616 0x35442c86550ec2 0x142403483df0e66))))) (q (q (q (q (w 0xf2437087cf0d96 0xab40ae86f50616 0x9e428543c988f2 0x200617888148a7b) (w 0x20260168033011d 0x64c2c986510ab1 0x20043a087610412 0x14241f0872500d2)) (q (w 0x5ec365853d0dc2 0xc2c0ae82ad0792 0x2152156c47b08f2 0x15a408e811906fa) (w 0x101434e43c985c6 0x1d9a2acc72508f7 0x11822b4c2ad0a9a 0x3ca370c46306ae))) (q (q (w 0x152c2b4480180d2 0x195430742ad855a 0x183e03481928ad3 0x202e1e084e508d9) (w 0x1432407c3e10a19 0x21c08d481587be 0x21560408094909f 0x196242cc4bb0a55)) (q (w 0x1134241485f8c8a 0x6ca435c48910d3 0x1fd419a486d898e 0x21be21083d08feb) (w 0x20de11188370ca5 0x21c61d0841d07a1 0x21ce07083a307a9 0x21d617887a3075d)))) (q (q (q (w 0x188243bc79b0759 0x10ac2a048798c12 0x11cc3cf83c090f7 0x176e43c85da90fb) (w 0x6ac112815b0489 0x21fe328861a90f3 0x220602b805904e1 0x11c2441c37b099d)) (q (w 0x1e04198488589ca 0x22262268480910f 0x1364445c6450c61 0x7b40c3488d8c3a) (w 0x223e27a87d504de 0x3f2448c62d09b5 0x223423743ef87de 0x1e443cd83c0911b))) (q (q (w 0x11c2449c3910622 0x17f427386090c42 0x225626f846c8bfb 0x96e1e085fd04b5) (w 0x115a195c32b09b5 0x128c29345fd8f8e 0x217e42f861c8f8f 0x17b230fc6350c3d)) (q (w 0x109422245ed90fe 0x184e31a861290ff 0x72231ac4890a1d 0x72612482470512) (w 0x7e22ebc88b0bad 0x1f1c22e488b8102 0x934123813109de 0x225e0bf826c8f8f))))))) (q (q (q (q (q (q (w 0x18fa442c8850781 0x13ec1df88998efe 0xf6c433489b8722 0xa4015824c90cf) (w 0x13ec3e883ac913b 0x116c2b485f48fa3 0x112418882f10782 0x17d60f387be8ad3)) (q (w 0x9223dfc4f30489 0xd7c03d489f89e6 0x15862b080029143 0x1192451c42307ad) (w 0x12c13848a5838e 0x22a60c18270914f 0x47212dc31104b5 0xb1c16048ab8102))) (q (q (w 0x22b60ab82488583 0x9b2457c3850889 0xb1c29f88b183e2 0x7b4138453f8a2e) (w 0x6cc0f6c2230eda 0x112423748b38a36 0x20e641c8248916b 0x136245bc83f0661)) (q (w 0x82433a48b98976 0x17162e385c49177 0x22f6188844908e1 0x1fea45fc1c1041d) (w 0xc4443e47fb83da 0x14fc3f7487d8976 0x1406448c18446 0x9b2462c00d1187)))) (q (q (q (w 0x217c29848c780aa 0x1876322861c90bf 0x20340d982c30a81 0x2326178873e8c8b) (w 0xc601881cb02b5 0xc20e5c0510f39 0x128429140318252 0x133624e84cc8943)) (q (w 0x113a193c2e3064d 0xb8418242e785ce 0xe9e17283a6860b 0xc22183c2e1060d) (w 0x4ac0c2430985c2 0x61e0958186830b 0x12ca227c49d099d 0x126c25a44b38936))) (q (q (w 0x126e24d84b6896b 0x5620adc12902b5 0x149442e41598252 0x133e09485f4896f) (w 0x12aa291c49d1105 0x48c0b844ab8926 0x5b6091816c82e3 0x5ba0b9c12302e5)) (q (w 0x49411041238246 0x5be16c82fc824b 0x50a110c2db0635 0x125426141438242) (w 0xc6e24b844a85fb 0x51a0a2c1210289 0x9e441b41478242 0x130e2a6880e8897))))) (q (q (q (q (w 0xdba0d8c1b110f1 0x7a43ba436f882e 0x48609087848beb 0xa2aec55d0005) (w 0x156c00145558aaa 0x69e2ce81a68007 0x4920f1c5a503c5 0x177c19d41258b4e)) (q (w 0x16762f0833a8ab7 0xcea2d2c5e50675 0x17a41b8433b8bce 0x169e306831a86e3) (w 0x13aa18dc60b0635 0x19541b844eb8c76 0x13ae32884ea86e3 0x78a2bdc6090af5))) (q (q (w 0x19342c341e38b8e 0x156e326855a8b0f 0x69a2aac64f0aa9 0x193c2ce41a78c9e) (w 0x160631e85808b3b 0xa2c5c63d0b15 0x18142e540038c52 0x172e30286028b8f)) (q (w 0x16922aec6050ab9 0x16ec2c245a58c0a 0x163e2dd858e8b0b 0x5a2b7c5bb0add) (w 0xb9400b43438686 0xb86170801685cb 0x5a16bc2d7002d 0xcfc00b42e385c6)))) (q (q (q (w 0xd1e1a38016867f 0x5a2ddc6ff002d 0x1c4400b45df8df2 0x179638a80168bc3) (w 0x5a2f3c709002d 0x1b9400b45e98dfa 0x181638180168c07 0x5a304c6cf002d)) (q (w 0x1a2400b460b8cd6 0x5600a8348802f 0xd22306c6a50691 0x441a4400b8016) (w 0xd26357860c8023 0xb5a173c12f05cd 0x49c2d342d78d46 0x49e093831a8b4f))) (q (q (w 0x177a18dc6ab0b75 0x1adc2f045bb8d4e 0x178635c85e48bbf 0x17a22f2c6b10bcd) (w 0x1a8430145e78d52 0x180e35686048bd3 0x182a302c69f0c11 0x19fc00b46098cc2)) (q (w 0x182e4108272802f 0x16c2306c48f0fb9 0x4dc314c21b0432 0x1c3231dc23d0472) (w 0x1d4c0058011002a 0x19360bd84828c7b 0x9b2327c5b904a9 0x1eac11c46518392)))))) (q (q (q (q (q (w 0x198610b865589fa 0x1d02335c3110dad 0x534124468985e2 0x1f540bc82e48d47) (w 0x159e2b387708d4b 0x232353c21504a9 0x9120f9c1e703e6 0x6c411286ad806a)) (q (w 0xe541c987e88363 0x1e9c3eb82388d5f 0x59c2d846cf8f82 0x145c2a0416182c2) (w 0x1b960ae818e8b63 0x6c611281b1048d 0x16ea37cc0cd0aad 0x13b41ea46fd817e))) (q (q (w 0xc2b880da8dff 0x15c611288408007 0x1c0e249849509b1 0x89c1d180df0155) (w 0x92a384c0bf01ea 0x1a9e05680ed0d4e 0x18962d286250955 0x33410fc21f04a9)) (q (w 0x1c562cb86468e23 0xd6c25a47538a06 0x1dd62748254896b 0x56a3c2c1310495) (w 0x594238479d8382 0x1f5e25d846c8f57 0xbc419a47dd8892 0x442f0480f80d2)))) (q (q (q (w 0x232410c75b0016 0x1be241bc07d00ea 0x2f407946f981a2 0x217607683ac817b) (w 0x21e606f80e50e19 0x76e0ed81dd0a59 0x77616e82d90755 0x93412582230501)) (q (w 0x232e07383d49107 0x16c2445c2c51115 0x125c22c48cd8592 0x12740f887ee919f) (w 0x11423848d18256 0x139c12a48d38086 0x235e224845691ab 0x236624c84950a55))) (q (q (w 0x236e15985150a5d 0xb82467c493119d 0x27c1d648dd8072 0x4418d409f8162) (w 0x65246fc00b002a 0x1922470c13b00ca 0x1d4c0ca48e39026 0x237609488dc8ea7)) (q (w 0xf5a472c0e704e9 0x115a473c30b0826 0x14b2474c493092e 0x80c2d048eb8a2a) (w 0x442f341fd83fa 0x1cae39580150016 0xcc2476c3930755 0xc2c1eb42f585ea))))) (q (q (q (q (w 0x23c6038809291df 0x9e4412844b02b5 0x23ce174833082b7 0xc223d1c7a30755) (w 0xc261da83550016 0x20821dac5b90c45 0x21223adc75b002a 0x1ddc47448218f26)) (q (w 0x23a607387a49093 0x23a247ac5470f59 0x4a412248e98446 0x13bc12448f7825a) (w 0x173e2e7822091f3 0x23ee065830b07b1 0x23f606280c7002d 0xc612580310219))) (q (q (w 0x1d3c00a80110bc9 0x23f606088fc8bcb 0x120c23f81f10309 0xb9e24f82e691ff) (w 0x93c1e687d9111d 0x1ab63568246893f 0x1f9c3ecc1f50999 0xd6c47a488f8b62)) (q (w 0x24061d182e491eb 0x56e13c88c102b5 0x91a481c2c5112d 0x232482c0c5105e) (w 0x734329490780fa 0x145c460815b0a4e 0x92a0adc2790a8e 0xfac27b490989ea)))) (q (q (q (w 0x24361ba844e9217 0x92a110c5d10441 0x77437b45d1818a 0x18542f883aa83bb) (w 0xad40b482528c2b 0x24460988248921f 0x9e04a80270125 0x50a489c17504d9)) (q (w 0xab42404143837a 0xc9a156c52908fe 0x15c14a491586f6 0x245e05383a6852b) (w 0x143248cc4eb0cad 0x152c286491b8a9a 0x247e1c887d0923b 0x14c2490c2f10661))) (q (q (w 0x113422f49238976 0x7d445849258912 0x249e0c1886a9163 0x231e11188c71089) (w 0x61a494c6191179 0x1224285492b80aa 0x24be25f852a925b 0x12fc186836f06e1)) (q (w 0x11b21b7c7930efe 0x24c61e183718f3e 0x2032499c79f08e1 0xb042a185411162) (w 0x112417887c8926b 0x1dfc30c880a926f 0x174e2e983329017 0x1faa49cc5fd075d)))))))) (q (q (q (q (q (q (q (w 0xe4443e47eb854a 0x24ee06188ac90fb 0x1f4a49ec0e304e1 0x88c44083df01d2) (w 0x24fe22484588fa7 0xf021f3c3e70759 0x1e0c31f494181aa 0x9544a2c4ff1287)) (q (w 0x252622684f6928f 0xeaa4a5c2170471 0xb6c198494d8f4e 0x1f0c11c494f85b2) (w 0x254647184fe8f87 0x254e16e82db0781 0xcc24aac05d0661 0xb5a471c4ff11c6))) (q (q (w 0x253a16bc0150016 0x150a4a7c06912a2 0x193c2ff49518856 0x145c165887a92af) (w 0xe2c22249598a9a 0x25761ee83d292b7 0x116a3d4c3df0f51 0x7722d6c5ad0c26)) (q (w 0x1bec4a085f70f4e 0xb7416d83df07c2 0x257e15b852c8df7 0x14224b0c4890a11) (w 0x1ffc4a049638a96 0x15c1e949658c42 0x25a621b896787a2 0x113a4b5c0b9075d)))) (q (q (q (w 0x120c23f818106fe 0x25be07283d892db 0xf7c451896d07ad 0x228e191848300aa) (w 0x19a24b6c30708c5 0x1e044a049718716 0xadc12a47818662 0x25aa4bac21712e7)) (q (w 0xfc24b5c2d905ba 0x138c4a343f18b72 0x17d62fa8094928f 0x254a4bbc4ed12cd) (w 0x77244cc4ff1132 0x13fc32087a7080a 0x4416b41dd8d0e 0x74c24d42d78e0a))) (q (q (w 0x254e22684628e0b 0xb523e1c7c3075d 0x213411c4979856e 0x10a420f82d6909b) (w 0x25f62a6870e92f7 0x11124bfc4090d0d 0x126a4bdc97f12f6 0xfec343497f83a2)) (q (w 0x1c2c4be897a9303 0x25c416b497b83ba 0x143a16bc97b1302 0x1f942e04971891a) (w 0xb5c1c686688b83 0x1bec37142d792f6 0x7760ee870b05ae 0x3ca16bc20909b5))))) (q (q (q (q (w 0xc9c1e846699096 0x10be1d0842e8dc7 0x13aa37dc2c904e9 0x5ec13842338466) (w 0xb7c16d87d68e17 0x25ee2c581728faf 0x25f613b814f0fe5 0x24022b8c2c30ae1)) (q (w 0x24061eb83d30646 0xcc24c0c1eb089d 0x260e45e8311031a 0x261615d82bd0ae5) (w 0x5624c3c3e10a11 0x7840b640398072 0x19324c4c46d08e2 0x3042b1498b889a))) (q (q (w 0x4e4255498d873e 0x28e05080a28957 0x1792147c28f01f9 0x17ca2f2c74f0016) (w 0xa40cc474f8b72 0x18a411c4035806a 0x18a625884648333 0x13324c5c48b1315)) (q (w 0x116a266c1f70702 0xe442b4498f85e2 0xd60e180348ad3 0x1eda351c0c70d45) (w 0x5fc44447b781d2 0x14044a182569113 0x26460ab83069287 0x211a33ec40b0cf9)))) (q (q (q (w 0x624140484782aa 0x217e42f846e9327 0xb44cac357060d 0x151427683d8932f) (w 0x266e1ef891c9333 0x183a4cec54b0a15 0xdec192499f8412 0x143a4d1c4811343)) (q (w 0x82c42a49a584f6 0x269e28984ea90ab 0x11c24a2c9450ff1 0x19f435a48ef91de) (w 0x49e16f81268cfb 0x1c122d3c2df0b4d 0x9e4463435f86be 0x1c161ce895c8d6b))) (q (q (w 0x12aa312c4930c49 0x105c1b744ab8376 0x8440d4821286df 0x84e1c3836e8423) (w 0xeba1b7c2790fa5 0x50411d42338466 0x231e2a487e68fa7 0x116a4aec27b0a15)) (q (w 0x18642ec86131306 0xe4440d85eb0bde 0x1e344a049838892 0x354034831101e6) (w 0xe6406783c09353 0x16b411d43998622 0x26ae06a88928b5b 0x11b23fbc7f708dd)))))) (q (q (q (q (q (w 0x26be22489ad8622 0x237a4d8c0d501e5 0x145c27b47398e72 0xfe4203873891bf) (w 0xf0402184729367 0x158409383130976 0x1394109833b0b4a 0x169633e86190efe)) (q (w 0xef406783170fd1 0x106a18bc67d0ee2 0xf023f4c59d0c02 0x129422b49b58622) (w 0xbb627282ed136f 0x51a4dcc3a107b1 0x131c2a249bb836e 0x121c24e886c937b))) (q (q (w 0x21b62a387e6893b 0x136a4dfc42307b1 0x24ba4e0c1d903c2 0xb2c427492f89c2) (w 0x12402683d6909f 0x144c20a852a9387 0x251e4a3852c938b 0x19224e3c2f9075d)) (q (w 0x1de241ac4ff106a 0xe2c00547798432 0x152446649c9871a 0x18ee33e863a919b) (w 0x15420b0c67d02c1 0x19f42aa45518cfa 0x1abe33e86ae8aab 0x155a2b0c67d0ac1)))) (q (q (q (w 0x19f42ae45578cfa 0x168633e85a08abb 0x167a2d1c67d0b45 0x19f40d3459f8cfa) (w 0xe33e8002834f 0x7f22b9c67d0ae5 0x19f437c41fd8cfa 0x261633e89848df3)) (q (w 0x26920ccc67d0331 0x123c39a467d891e 0x163409149cb891a 0x1e1c13849cd8aba) (w 0x5ec2458480939f 0x15742c149d1889a 0x162c0b649d3828a 0x21b4379416d8b3e))) (q (q (w 0x105c29849d58dea 0x27661ef891a93af 0xf4a4edc5610675 0x1a2a4eec3a301c2) (w 0x4ac41349df8172 0x240419383d6904f 0x278e13b882493c3 0x9cc13781751005)) (q (w 0xbac4ed480384f6 0x1a8e13b86a293cb 0x279e10b80d504a9 0xc924f4c15d090d) (w 0xc8c4b749eb809a 0x140438a819292df 0x27b60b287f88e2b 0x3ca4f7c0b901e5))))) (q (q (q (q (w 0x27ce32589f18afa 0x64a4fac4e71359 0x24ac13749f782ca 0xbc44c1492b84da) (w 0x1c5603487149307 0xe6230803908bd 0x183a4fcc0cb0c9d 0x16e441049fb8b36)) (q (w 0x2502410c64b0c7e 0x192c2dc80d50eea 0x1a523bac63f0efe 0xc9234ac7570816) (w 0x137c4d6475787be 0x8d41d849fd8f12 0x27fe0658274846b 0xc6618c80d91109))) (q (q (w 0x21ea2c0c5810b3d 0x13444d748858592 0xe4440d4a019062 0x39c3ea83d89407) (w 0x281e0348194940b 0x2e43674a098262 0x1ed63da89ac9417 0x283625384a50ae5)) (q (w 0x26b23f1c7e310b1 0x1f8c32c84e50c3a 0x1f8e18884bb10b2 0xeba42cc053064d) (w 0x1be42cf4a0f85e2 0x116c0a184569423 0x2e417886ce8287 0x4d410181948d9f)))) (q (q (q (w 0x33c05880f28407 0x4ec17d845a9427 0x285615988ea8277 0xd8e1b1892f0779) (w 0x155a50bc0690669 0x137250cc59f02c6 0x82416a4a1b8412 0x287e076891e943b)) (q (w 0x34c2b04a219136 0xabc2a14a23819e 0x289e260859e944b 0x1622514c0570649) (w 0x219a0d3c123034e 0xacc2d0486781ce 0x22543c44a2b8572 0x190e32182d4912b))) (q (q (w 0x1fe2516c4df08dd 0xc62517c2d50316 0x11c0c9416b82d6 0xdb41b284da8633) (w 0x233621588cc9463 0x61a519c5490b61 0xb2408e805103de 0x102c3a44a358df6)) (q (w 0x10ac51a4a378d22 0x28e61c88a0e946b 0x15841e0805f0631 0x1e9c50143199446) (w 0x283a501c5010c82 0x7640b94a3b8f4e 0x6420ecc191032a 0x34c02f83c1008e))))))) (q (q (q (q (q (q (w 0x1d9c11186fa80bf 0x6940b94a3d8de6 0x7644dd81470326 0x16242c18311034b) (w 0x2dc07785550aba 0x166c501822f123e 0x34c06780d50c96 0xe441de82db1136)) (q (w 0x28fe280863f0efe 0x17a520c7a70f21 0x161418c85611376 0x16242c181a48633) (w 0xc4418985550aba 0xbac19d41a580d2 0x22640d283c08b0b 0x18fc3bf80b70162))) (q (q (w 0xe44280864b0b36 0x251c24a8584834b 0x22643c98415056e 0x18fc3bf83c106ce) (w 0x6522c2c3910a02 0x85410e81fd1222 0xc4c2d3855d0c72 0xce41f480690622)) (q (w 0x93c14085850836 0xd9c05684f9034a 0xc643038a3f0782 0x2dc0588a1f1132) (w 0x166c31f877f123e 0xeac1178a030c96 0xe4428086410f4e 0xf0419480f2834b)))) (q (q (q (w 0x1b220fec391075e 0xcec20a86cb119a 0x1af435d83130ac2 0x1b2218cc3670d86) (w 0x18e410a82470552 0x1584093833b07d2 0xa0418883130aba 0xe4427c8319049e)) (q (w 0xbac1b386c30d7a 0xe443bf83c10ee2 0x2c405b80ad1406 0x18fc50f891f0d02) (w 0x1e9c1d581a50a02 0x49e1c885010c82 0x1b7a092c55d0249 0x2e441e81a58816))) (q (q (w 0x8f2093c91f024e 0x283a09ec29d027a 0xc661c882818172 0x276a0c5c18b1169) (w 0x167a194c2f3061a 0x1a54459433992f6 0x22660c184828b0b 0x8600d80210329)) (q (w 0x8f2459c40b0d09 0xcea488c133053a 0x14c429783690a26 0x85c099812092f7) (w 0x1f402d41218272 0x1bac46687409377 0x8140ff859e943f 0x816205868e83ff))))) (q (q (q (q (w 0xca251fc40b0d25 0x18e2194c2eb0626 0x4ac13642318462 0x18c1984639825a) (w 0x171c2c14a438626 0x87e06b821e8b8f 0xcba522c01b0669 0x1a540d9436586ca)) (q (w 0x1fc634a87f08367 0x1fea305c6950c15 0x1a5430647fb8d2a 0xa8e34a82a28c1b) (w 0x1fb2417c695105d 0x1a541e447ed8d2a 0x133e34a84ce8793 0x1fba160c6950581))) (q (q (w 0x1a5432247ef8d2a 0x230634a88c08c8b 0x42005c6950015 0x1a5400a40118d2a) (w 0xc2634a8308802b 0x56a482c6951209 0x1a5449a415b8d2a 0x272634a89c8926b)) (q (w 0x209a401c6951005 0x2c30246958d2a 0x209e07182728c0b 0x49a523c2b50b41) (w 0x1e9c40d4a498312 0x2936104875e9497 0x293e00580150bd1 0x180a528c0150bbd)))) (q (q (q (w 0x294e00580150022 0xd923e8c0b90fa1 0x1e6c4da436586ce 0x5400886048f37) (w 0x4b409482488c0b 0x295e16581b294ab 0xea52cc8d31311 0x9dc093403b80e2)) (q (w 0x2976245895294b7 0x1cfc0a783110e92 0x1e9c1d582e91406 0x292436489410c82) (w 0x13ec31f877f0de6 0x445284a5f8722 0xa742d04a518016 0x2e436f4a618536))) (q (q (w 0x19043d383ad14c7 0xe4452f8a6589f6 0x25f4056891e94bf 0x1b2452f8a030e7e) (w 0x247e1c88a651492 0x53c1888a5d0d21 0xe444a0840b0d1e 0x18fc3bf891f1166)) (q (w 0x19043d383ab05d2 0x49c50183910a02 0x4a42a48934824f 0x1f2c12488390d3a) (w 0x19043d383ad015a 0x49c1118a5b0a02 0x49e48f84130722 0x36606c83130781)))))) (q (q (q (q (q (w 0x1e9c1d6840b1079 0xe4409385010c82 0xb2c4de4127923e 0x24d60a78a5c923f) (w 0x278a4dec0810119 0xafc0d94a03829e 0x5244f14a5b858a 0x54008801694bf)) (q (w 0x49c5104a658016 0x288645986f2824f 0x2942533c5490ebd 0x29ae1c58a69871a) (w 0x274a527c011149d 0x276a4e9c025053a 0x88c38549db85f6 0x29be0ef812294db))) (q (q (w 0x209a538c2f30661 0xabc08e482782f2 0x29d614b81b294e7 0x29124f2c2f313c9) (w 0xbe417e83af0712 0x163c2ce85550c56 0x11ac0f081230b12 0x14c4410851306d2)) (q (w 0x292415b87af01ae 0x204c3c986410f4e 0xe441de80450c92 0x226c27d863f0efe) (w 0x2dc2b040d7824e 0xca41d542f98162 0x19043d383910162 0x49c16d841509f6)))) (q (q (q (w 0x15f41c883c103fa 0x1dfc32087a70c96 0x279217ec4fb0c7e 0x3b41d7846b85b2) (w 0xe4417e80cf01a6 0x105427d86410f4e 0x14b217ec127082e 0xe441d5458f8982)) (q (w 0x167627d86410f4e 0x288c09285a7134d 0x33c17982f10652 0x236c32083110b3a) (w 0xef402282db0f26 0x13ec31f877f0722 0x49609382fd1136 0x492093c14f12a5))) (q (q (w 0xbf41de82db01ae 0x13ec31f877f0722 0x296c2d581b281af 0xbf60ed82d4824b) (w 0x1f422cec4c109b1 0x51206bc0d70722 0x8ec11c85a78376 0x1ebe20b89e48c57)) (q (w 0x5740bd846f0e85 0x115a3e8c497092a 0x1d0c4c5873705e2 0x125c24a8493135a) (w 0x208652480d70d86 0x1d0c17889350e6d 0x1b0c24b8495135a 0xebc1748a4901ae))))) (q (q (q (q (w 0x53c46787369137 0xaa434948cf8262 0x1d5444d80ad0496 0x85431f86190f4e) (w 0x125c1c8849909d6 0x14043208777119e 0x35c52486c30db2 0xc2c4ff83c09137)) (q (w 0x8543bf87771042 0x13ac10b86ef0fa2 0x125c1c884990c82 0x1b0c31f86191136) (w 0x14b415780d71492 0x1e4c24a88cd0eb2 0x85c37787550c7e 0x190424b839109d6))) (q (q (w 0x35c24c889b09f6 0x1266111865081af 0x4a434f882b0d65 0x20bc52d89128ca3) (w 0x1a7e11182471072 0x1b0e07180dd0e19 0x1f464da879f1179 0x1234410c9a30905)) (q (w 0x120c29184809137 0x692467c48d117b 0x236e06b86510d3e 0x1a6442280dd002d) (w 0x92452d814d104e 0x20f405682231072 0x35c46d80ad0ca2 0x1e7c4da4827815a)))) (q (q (q (w 0x1e7e36b866b0f2e 0x143a46dc48f1339 0x194434f4913891e 0x232422d469f81ae) (w 0x29c172445b8e7e 0x297a49ac2e709ee 0x254e1628a5b105e 0x1c340bc86c304e6)) (q (w 0x1acc34f80bf0186 0x35c34c49a381ae 0x254c13649a39346 0x1adc111882f02ea) (w 0x24dc30149a78552 0x296c18d826d02f6 0x88c098839101c6 0x194c50188f70292))) (q (q (w 0x1a7c05f80c3134e 0x254a301c9a3104e 0x180c42282710256 0x296a301c9a30446) (w 0x24d234fc2231072 0x1ec60ba817b0f62 0x53434f86b504da 0x88c4be882b048e)) (q (w 0xd452d469f9346 0x1f44347403584d6 0x2232135c6910196 0x7ec22386970976) (w 0x119c0d184630946 0xe44348826b091e 0xd4136815d02f6 0x112c0a68029006e))))))))) (q (q (q (q (q (q (q (q (w 0xea434f80a10192 0x68e30189a30446 0x4c00480c914a9 0x68e30183a90346) (w 0xb9c052858509ed 0x194c50180c90292 0x1fec34d87ef0896 0x29b40f682710256)) (q (w 0x268c11183a90346 0x24dc3a541a38c06 0x142a173c74104d7 0xb04173848d0a9a) (w 0x25f41c8826d0932 0x20ac09882231072 0x88c123897d0f62 0x9aa173c82b029a))) (q (q (w 0x133c3a081a1091a 0x5e402482890582 0x20e409882e70d6a 0x19444be882b048e) (w 0x68611180d70722 0xd605080350191 0x194c2f081490581 0x88c13680350896)) (q (w 0x236c34740358142 0x1a741c886910fa2 0xd40bd815d0196 0x180c0d188270342) (w 0x230a01ac3a91346 0x24064426b8142 0x684050826b006a 0x180c4d188270752)))) (q (q (q (w 0x1fbc0e440358346 0xb2434e41a1848e 0x180c0d18035108a 0x133408d40359346) (w 0x19340fa85228347 0x13cc139848d0f0e 0xd40d2426b84e2 0x142a01ac0350d06)) (q (w 0x9dc36e41a5891a 0xd606b803504f6 0xeba173c3fb0c79 0x2b402e84678cd2) (w 0x18f224cc24d033e 0x15c22c2c38b071a 0x25022b8c1b3101a 0x102c34c46039266))) (q (q (w 0x35c334c7630c9b 0xe443cd881a8d3f 0x15ec3ff81fc8d6b 0x1e6e2da85b70f4e) (w 0x174a3d8c06b106d 0x9522e9c213061a 0x79c08e48278f36 0x15c64178570906f)) (q (w 0x2236231899508c1 0x115c461c4d1065d 0x18543e348db935e 0x1d7c4b287dc8c2b) (w 0xe4437987490622 0x66a3e3c73f006a 0x17a20cdc1770416 0x1dbc05f88cf02fa))))) (q (q (q (q (w 0x66c417824d0f7e 0x14a435086670d0a 0x292c2da45e9891a 0xe4406a82b704aa) (w 0x67a3b7c249042a 0x96402e88cf82ba 0x16e415b80d501e6 0xbc41d785f30afa)) (q (w 0x2b434f848d0722 0x1f1c01a85e90ede 0x236a2f4c73f0d3e 0x17ec3bb85d90c3e) (w 0x112418889b50bee 0xbc43a4875f01aa 0x1a723b7c6f30722 0x95a3e3c6b9105e))) (q (q (w 0x8540ae83af0e9e 0x9341228499015a 0x35433d819b0f8e 0x1dbc246899d0d12) (w 0x21ea0cdc3910de6 0x8542778255055e 0x2b44d544998492 0x26d42ff85b90932)) (q (w 0x152c4ce80d51396 0x17a40cd86eb0e82 0x66e34f80350722 0x18bc12c89c10245) (w 0x117430b87770b72 0x163419d84a50712 0xbe42ae830d082a 0xe4406c89410ee2)))) (q (q (q (w 0x2c406a856905e2 0x139c22d4123816e 0x17dc2dc877704aa 0x139c327445b8bfe) (w 0x48c1d787c90be6 0x26743b382b708b6 0x3542b48749091a 0xe4417886f30ebe)) (q (w 0x1a7c01a81dd0312 0x1e22091c19b0262 0x17fa0cdc9b50fc2 0x48c39f445b93e2) (w 0x1a1415486148247 0x17645004499815a 0xebc2f585ef0c32 0xc4437884991272))) (q (q (w 0x15340d286ed0892 0x1a4224cc2f10722 0x17a605686150552 0x18562a681a5146d) (w 0x1a7c30a80d50d69 0x48c34f80350932 0x1182091c123040a 0x1134093860d132e)) (q (w 0x126a093c14f091e 0x118c23081d106ae 0x53c247889f049a 0x118401b89948933) (w 0x174079460d88c6 0x11c40ae819f833e 0x17fc2fd857d0c3e 0xc4437980d51282)))))) (q (q (q (q (q (w 0x2b40a783910e92 0x123c24c860d088e 0x15341d48127029e 0xd4091848f0f9e) (w 0x246447541238d3e 0x14b2093c515043a 0x1e4c223c25509c6 0x5240d944998b72)) (q (w 0x20bc123824d044a 0x185610687b08a2b 0x12f625e816908dd 0x15a43e88131119d) (w 0x102400a46178722 0x48c36f464f87f6 0x5dc227847e8e9f 0xeaa3b7c89b064a))) (q (q (w 0x134436d45fd8bfa 0x11243cf832f08ae 0x1b5c1c886d5103e 0x123c28544578cd6) (w 0x17ec3bb85d908ae 0x19ac06a89410bee 0x1b341c8854d034a 0x48c36e874f006a)) (q (w 0x9f434f403581ae 0x23542fe4035806a 0xa9412541238b6a 0x17f6265854488af) (w 0x19ae06c8313110d 0xbe419d830d0f01 0x1a0a186c3910cd6 0x1a7e36f86838816)))) (q (q (q (w 0x1a7a366c3070fd9 0x7b43f74035806a 0x123c3e746d58196 0x1b6e26288c68daf) (w 0x185a173c40905cd 0xc4439f88c912aa 0xe444da85fb0bb2 0x187c4fa82548c2f)) (q (w 0x26d42ff85fb0b72 0x17dc3d382328dbb 0xbc41c889b50ad2 0xae417e42338892) (w 0x8f409e81410332 0x16fc32b85f30ad6 0x1d8a0ccc6cf075e 0x8042ce42fd81ae))) (q (q (w 0x16fe03080f28b3b 0x1b3c0cc857701a6 0xd232bc39105e2 0x23241d7474f8172) (w 0x1e7e11c85af0be2 0x2e43b3870f0cad 0x1e7a32bc54b006a 0x2e41c8865709c6)) (q (w 0x121232bc2fd006a 0x1d24296817b0972 0xf0430b830b05a2 0x5ec13544858722) (w 0x1e7e18887dc8c2f 0x12343bf87930909 0x8cc1d787490bd6 0x8ce05c83911192))))) (q (q (q (q (w 0xebc3e482310bd5 0x155c2ce859e8463 0x18cc11d87d308a6 0x17cc2f784e70ad6) (w 0xebc11880cf01a6 0x1c3c1c888c90466 0x152c3af80b90ece 0x195c14d829d05fa)) (q (w 0x13041954233806a 0x15cc07983c10402 0x15f43bf82130c66 0x17cc2f585ef094a) (w 0xe4446483af1272 0x1d7c01a80b90e1e 0xcae3b3851309be 0x12941098a230675))) (q (q (w 0x16b449c85eb0282 0x1c3c1c888c9075e 0x137c289832b0172 0xa7414d823309c6) (w 0x152c3af87670cae 0x16d2119c03505fa 0x114e4f3832b8aca 0x2e411986f3056e)) (q (w 0x152c3b380350722 0x2e4229423385fa 0x8cc13d86f3056e 0x152c01a83910ece) (w 0x1e6c4f3423385fa 0x1cfa242c2b701aa 0x13342a242338466 0x17c40fe4657823a)))) (q (q (q (w 0x16a42d7877f0af6 0x5ec44d41fd8ef6 0x200a2d7c44d0af7 0x3540fe47b194b6) (w 0x15d40cf41fd8172 0xc4443e880b02ba 0x16bc0a887490976 0x2e406e80e30bbe)) (q (w 0x1d9c24783b704f6 0x2e43cd41518196 0x1bcc10b82b704aa 0x1d9c01a80cb02a2) (w 0xabc26f819a82a3 0x57430f8273135a 0xe444da887d0bf6 0xe242d2419b8976))) (q (q (w 0xcc419789ad00ce 0xebc2ea861b0bd6 0x105c20a89e51416 0xc4425d80b90722) (w 0xef4271884c833f 0x2e41c8819f0fc6 0xae40b6419f8622 0x18643c984730f12)) (q (w 0x10544f283af0bd6 0x6241c887e3082e 0xef22d2c3110976 0x1e9c3ff83af0f5e) (w 0x144c4d6861b0c42 0xa7414d85a509be 0x66c06780d3033e 0x185c3a484bb0622))))))) (q (q (q (q (q (q (w 0x11441c8824f04f6 0x1d9c0a880b90e1e 0x12143794151806a 0x1d9c3af80b902a2) (w 0x8cc01a82fd0a96 0x9cc29c878682a3 0xb8a0cdc17b0e16 0x12340cd419f9102)) (q (w 0x37407185de8337 0x9ce22a83ae8467 0xc443b484df06e1 0xb0c2d543718fc6) (w 0x1696162827488ab 0x114a2bdc0e30af5 0x7f405c839105a2 0x16ae247895c88a7))) (q (q (w 0x24e22d7c27b0349 0x112418889af1186 0x18642ec85af0e92 0x23241d785eb0bde) (w 0x17ee1c885ab0e7e 0x7f43cd82d113cd 0x1d7c2fd86f301aa 0xbf40a880350172)) (q (w 0x7f6246874482a3 0x17ee20a85130fc5 0x6ca30bc2f713b5 0x255c3b8470b8102) (w 0x5162c081448ed3 0x139c27182310331 0x8c610d86170333 0xcec2cf84a50b39)))) (q (q (q (w 0x15ac3e985610aae 0x1f0c2f9829d0536 0x28aa30bc617075e 0x274c41d47878aba) (w 0x15da3cdc0b90472 0x28ec2fb47af9476 0xd405c83910ee2 0x159431786168f87)) (q (w 0x2e43c842318462 0x275c16784da8c2f 0x1e4c319823906c6 0x17ac2f7856b0efe) (w 0x8c425f86170be6 0x2e43e180cf01a6 0x78a167c391006a 0x28ac1b581710402))) (q (q (w 0x4f41de83170b42 0x15742b585f90b12 0xbec32e86590aaa 0x138c10c81990a56) (w 0x8c419b84bf059e 0xd405c81890722 0x1f0c06980cf01aa 0x1f4c3c3852e82e3)) (q (w 0x17ac2b58793027a 0x33c05c83190be6 0x66209ec51301a6 0x34c0b8813d05e2) (w 0xd405c83910f86 0x5c61928486827b 0x1eb20ccc2b1148d 0x102c0a841e3895e))))) (q (q (q (q (w 0x1dea118c0d70d32 0x1da416885ff0ad6 0xb3e06a82170ee2 0xc5e0a8854d0461) (w 0x22ca18cc4bb06e1 0x8c40fec1fd12ba 0x18aa19bc31702a2 0x16344c484e70892)) (q (w 0xcc4033855d0b06 0x17bc2b586190bb2 0x27941d785f30bd6 0x224c06780d306c7) (w 0x6241c883370622 0x105c383874f006a 0x1d3c01a8485082a 0x7f616781fc866f))) (q (q (w 0xef21b5c5ab0e75 0x138e188837190ee 0xd41c8833703fa 0x1d3c18b823102a2) (w 0x8c42d78a3683fb 0x22cc0a84337862e 0x17b43eb4337866e 0x33c069836312d6)) (q (w 0x105419b83111126 0xd40c48391082e 0x4f219bc1fd0e9e 0x16ac2d787350e02) (w 0xd8e0fe83170462 0x14c4214838114e5 0x11fc0be84b90ede 0xef4065830b10d6)))) (q (q (q (w 0x17ac3bf87930ee2 0x1234375844d0f22 0xd8c0ee86ed027a 0xe441db83370632) (w 0x7f43a785290462 0x7f613d850c827b 0x4f43a784850069 0x20c42688796827b)) (q (w 0x24e44a685d50c36 0x1d2a19bc2f10892 0x293a1b1c5af119a 0x1bb426283f9080e) (w 0xd8c1dec6f513aa 0x163452c44858826 0x33c069855d0c36 0x112435a8141129a))) (q (q (w 0x2e41c8893705e2 0xdac37841418622 0x5060c487070282 0xcdc50f85ab1165) (w 0xe4424283110282 0x8c418b813d0172 0xef20a0c03502a2 0xd8c37a83378856)) (q (w 0xe4405c814109c6 0xc5c0a88231006a 0x4f601a8453027a 0x1f12090c1370241) (w 0x1a3a0a0c13905e2 0x1f220a8c691125a 0x1dc20a0c14109ce 0x574435436388b6)))))) (q (q (q (q (q (w 0x162c0ff436b8616 0x5120ecc1d9032a 0xbc40a041458376 0x116c4da43bd8272) (w 0x1fbc0f1864488a7 0x6ca0f1c5b10596 0x2140d9445b9082 0x134602a8482890b)) (q (w 0x2222297c4c70901 0x5fc22d458983d6 0x169c3bd445b84ea 0x1a54297458b9052) (w 0x296c22d452f8366 0xb0e1618a5688b7 0x296a2c6c40b0d01 0x7a410745a780ea))) (q (q (w 0xeba0f4c097011e 0xbee17d88e10a6a 0x17a29ac55d14c1 0x23fa2d5c5930bee) (w 0x139c1f845af8616 0x9fa1f8c85f0cba 0x102c34e45b1919a 0xe441de82048bdb)) (q (w 0x12242d8850a8bef 0x16c62f680b90bee 0x17de1fc840714c9 0x138c16788cd0dd9) (w 0x33c0b042cf8722 0x8e411d829b026e 0x11cc273849705be 0x15ac30c8911135a)))) (q (q (q (w 0x1e4444985f30bd6 0x21b425c86910622 0x2e420582cf0826 0x8e62c685b10bda) (w 0x183a167c17f0b49 0x166c43582df82ba 0xebc45b85f30616 0x15942c944e380d2)) (q (w 0xba42318131032a 0x12241c8806909c6 0x1a3c34b8209089a 0xef61c883bd0816) (w 0x125c38187b50e85 0x33c2354497892a 0x1a444988b701a6 0x105c20a83110722))) (q (q (w 0x82424b86910632 0xef420583910d2e 0x15342c680b90472 0x84c25f88908473) (w 0x8e43414213870e 0xe24515897a8473 0x284c2ae83bb1446 0x119c407881d0406)) (q (w 0x8241c8806905f6 0x222217dc2f11486 0xfcc1d343bd898e 0x1ff414b80a98152) (w 0x4cc2d042978452 0x2140fb817087e7 0x10b44dc4085810e 0x10b611186a282e3))))) (q (q (q (q (w 0x1aba271c439109d 0x9ec0cd456585ba 0x145652a85148337 0xca22d2ca550ff5) (w 0x124c506432985b6 0x2160f780848927 0x174a0d0ca550341 0xaec09345b1870e)) (q (w 0x174e15487b8824f 0x56c2f081831279 0x23dc2e988050446 0x249a2fcc2790552) (w 0x12243e685e11102 0x9e440285d30bf2 0x56c34e45d38446 0x1fba2f0c27911ee))) (q (q (w 0x17e611186b91206 0x4c00480c90ca1 0xea42f085f902b6 0x17862e98279045e) (w 0x178424487cd0d39 0x174e11c85d304f2 0x23d4112890b0bc9 0x145c35887ef0366)) (q (w 0x8944858a4e8bc3 0x1a843f781b311ea 0x1a44d845e58a2e 0xebc2f9857d0bf3) (w 0x17fe37a83910d12 0x21ac0ae899f0ec1 0x1dfc2cb89410616 0x17fc2fc85750af2)))) (q (q (q (w 0x26ca2ffc3910dea 0x1e9c43684c5141e 0x17e41b185770826 0xcdc1c8806901aa) (w 0xdac307433788d2 0x15e43bf85971282 0x179410485f90aea 0xab426284c70bc2)) (q (w 0xcdc244844d108e 0x174c2c683910bfe 0x28413743378472 0x91c0aa80c914b6) (w 0x88c13c88250896 0x14fc164892a86d7 0x112e11182790a8e 0x22dc2f5818d1251))) (q (q (w 0x1d043448a0f126e 0xdaa0c6c3110722 0x32c0f687ef0816 0x9e435c806908a6) (w 0x112c3a586cb031a 0xcdc11c83910752 0x1b2c4d486f4831b 0x1baa225c3910e96)) (q (w 0x151c21581e31306 0x28da29fc6ed0d42 0x14fe29f83911352 0x112a0f1c42b03c5) (w 0xcdc0c6858d0a7e 0x55452d418d8472 0x12ec1f88922866f 0x176446c82fa87e3)))))))) (q (q (q (q (q (q (q (w 0xeec2be859b0f26 0x17cc2f585ef05b6 0xbc45078467116e 0x1a5c34780690722) (w 0x153429e84890816 0x114c36a836a85b7 0xbee13c87450d62 0xdae228827902a1)) (q (w 0xcc40ae89fb0bb9 0x33c069846b04e2 0xc6422984150196 0x16c424b836b0622) (w 0x124420582fb0412 0x9e4111853d05b6 0x153403483910752 0x21ac3a142db9166))) (q (q (w 0xebc18583290e6e 0x96410f894102ba 0x1e9c3c1877f141e 0xd8c2bb8575082a) (w 0xadc06a85f91352 0xb6e1c8806905b6 0x1dfc10f805f08d5 0x18dc31685b90b36)) (q (w 0x364235405f8722 0x16443c1877f043e 0x17c50d832d032a 0x117c23184a30262) (w 0x17e104839105d2 0x8e40c682db0b19 0xd636c803481b3 0x36606c8a3f0279)))) (q (q (q (w 0x9d20c6c41508d5 0xdec51442db89de 0x36606c864c85f7 0x492194c1bf09b1) (w 0x11c21b1ca5b1156 0x4dc11d436b876a 0x180c27388108897 0x25342ea445381aa)) (q (w 0x17c1868389142e 0x6c615081b080bf 0xc3621c82cb0bf9 0x113424484c50559) (w 0x1cd417885e888cf 0x125c3e88204892f 0x296c481826d02ba 0x6c441c80cb0366))) (q (q (w 0x9e411186510ff6 0x153406c80ad0722 0x102c3428239045e 0x292c25181228363) (w 0x167a091c2f10a4e 0x954101815f043a 0x292c2da859304b2 0x1a3c178866b0aae)) (q (w 0x2c406a80690d26 0x93c0ee8391016e 0x102c340840b056e 0x36420581b10d3a) (w 0x202c2c881948363 0x1a5c18884bb0412 0x4c4065806902a2 0x1a1413c882b0ff6))))) (q (q (q (q (w 0x102c33f869d0d02 0x546228854d015a 0x17a12dc16504b5 0x1a5c2b385b1082a) (w 0x96c348844d0912 0xe4406a869300d2 0x1a0415b824f03ba 0x3640a8840b0d3a)) (q (w 0x48a02fc1b10472 0x21ec4ac82af0fde 0x35434785170a9a 0x1a14205867f0722) (w 0x48e205867f02b6 0x48c205867f03c5 0x193411c805f0a9a 0x48e41b82aa80bf))) (q (q (w 0x17a0a8ca2d0f11 0xd606c80b9006a 0x26bc17888490c35 0x4f424a87430e6e) (w 0x9f42a686d7034a 0xc9201ac05f006a 0x8c402f40d98992 0x219201ac0350ea2)) (q (w 0x35c01a405f85a2 0x56e0658974806b 0x100c0d8c40b0d15 0x23ca11cc0350463) (w 0x4ac138425b8616 0x86411d4497825a 0x5fc0d941d983b2 0x14f615c858e8433)))) (q (q (q (w 0x7662b5859b03b1 0x3e408789c9011d 0x10a4041811c821f 0x9ec0cd826a8a7f) (w 0x79c0d9426b82f6 0x163e1c484d68a8f 0x163a087c071021d 0x163e4e2833b094a)) (q (w 0x174e160822904e9 0xb822f0c48d04fd 0xbfc1a48011002a 0x36424145e58606) (w 0x1234135895c81b3 0x17a601a81b084d7 0x23a207c40f0d09 0xe5c1df45fd805a))) (q (q (w 0x12a451343bf882a 0x7fc1c484dd09b6 0x57c3fc44a98bc6 0xe0402d42bd857a) (w 0x23a02dc321090e 0x5944a144dd80fa 0x13941b545ff842e 0x114c274881104ae)) (q (w 0xdae0b2831101aa 0x1b6a229c0ad01e5 0x62c49f4427884e 0x180e188881c8317) (w 0x1ddc45c84bb0315 0x18cc31f86190c82 0x20c08d418b8c8e 0x1f8c27083188c2f)))))) (q (q (q (q (q (w 0x13941dc846c8633 0x18de07182748773 0x1c1a17ac06705e9 0x1e4c4fe46518fae) (w 0xcc2335c4bb0c32 0x18042aa82ef00ce 0x12541b6841b0fd2 0x77440583c3072e)) (q (w 0x93c06a816b1282 0x1dfc1cc83110c32 0xbbe0c1863682d7 0xdb60ab830308c9) (w 0x13a41dc83b504a9 0x9ec0cd850a8733 0x12244b1419b891a 0x16b427487c8876b))) (q (q (w 0x258a1dcc13905e2 0xf6c1e843c387be 0xb7c13a441b873a 0x125651f875485bf) (w 0x6122d6c15f1431 0x616240847f00b2 0xb3231bc549111d 0xd436942cd83ea)) (q (w 0x1ddc46b46838da2 0x1a5617888d68d13 0x1134243812b0431 0x1a86210895a8433) (w 0x9d209fc13f08b1 0x1d3222cc2230d86 0x108c51946a38e06 0x8ac07080aa8d5f)))) (q (q (q (w 0xb941e846b18746 0xd437342e585c6 0x122423146b58dd2 0x182c0fa89ce8d73) (w 0x2212305c1a902fe 0x8e439146cb8a96 0x1b4e20b858e8da3 0x1b561dc84e5141d)) (q (w 0x1b5e095812f0905 0xd22341c4030d05 0x20821a4c40907f6 0x1b66097812b001e) (w 0x231a1e7c3cf0831 0x12b423246db8846 0xdf41c089988e03 0xe541d64703823a))) (q (q (w 0x1cde1b983268e0f 0x4be09781290dc1 0x3c09688fd0491 0xaec475412d8252) (w 0x1b5605c86d48dc3 0x21ac24089630a45 0x594307473b8912 0x139c21288ee8e87)) (q (w 0x1d3e12c82530196 0x19fa3a8c0e70df5 0xd8a3b4c6b70816 0xf7c1e8436381ce) (w 0xd1c2058a648edf 0x177c3b4833f0686 0x39c21283d8867f 0xca61038328868f))))) (q (q (q (q (w 0x15723b8c7991245 0x113a3c3c0b1016e 0x7c6241847f03e2 0x4323ccc06913dd) (w 0xf8448e47ad80ea 0xe443d785f88f6b 0x1ebe0e088a48bf3 0x259a3e1c4bb1359)) (q (w 0x13841e0441d883a 0x13dc1fa80148f8b 0x220a3e3c44d063a 0x25f40ab836d12fe) (w 0x12dc23247c9889a 0x11623e6c23f096f 0x60c22cc6b314b6 0x12fc1c382d68f9f))) (q (q (w 0xe2c1c6875a8fa3 0x1e9c3bb87a28eb7 0x1f4e1b5874a8f47 0x2323ebc16510ad) (w 0xf5a1bbc09706ee 0x23fa3eec37b06fe 0xff400544d189a2 0xc7443743fd881a)) (q (w 0x192c2cd8a06881b 0x5be1a6816e8fc3 0x8f21a6c44d0d71 0x18120dbc1b9036e) (w 0xfc20dcc38d0716 0x273a1f8c2b702ca 0x18161e5860b0a46 0x240407280df05c9)))) (q (q (q (w 0x16e430e87f685cb 0x19940dc887e8c17 0x1b7c2a683df07f2 0x286a0dcc6df0d06) (w 0x19c19a45d78bae 0x197430586588ccb 0x3e408d460b8a5a 0x120402c81968d07)) (q (w 0x212c3c8405988fe 0x1ae607b810c832f 0x155a3c8c0e707b1 0x15123f1c06700c2) (w 0xc3c23541a38346 0x1e2c3be47e9862a 0xf423bec37506e6 0x22521eec3dd073a))) (q (q (w 0x1fee25d86190f26 0x13941e8830b08d9 0x108c31b4803871e 0x204615c85a28c6f) (w 0x207e11580e104e1 0x1172344c6890c5d 0x1f4049445d8376 0x20de0fa844e9043)) (q (w 0x1a2625d868909b1 0xce0198359060d 0xd6614481c30a8d 0xb5c0c984b913d1) (w 0x210c07945478412 0x1c3c20186f69087 0x212e1d287da9093 0x88c12382650ac5))))))) (q (q (q (q (q (q (w 0x213e0fa8274909b 0x120a42fc17f1112 0xe8c006844d1342 0xa24130824690cb) (w 0x8fc446486d8446 0x1c22682970eda 0x29c1d1839f09da 0x21b44328480814f)) (q (w 0x29e22680a5014e 0x9d41bd80e10649 0xa4400684830902 0x113411180a709ee) (w 0x1db4121860c852f 0xa5c42680c10142 0x13dc149828b0522 0x29e111844d014e))) (q (q (w 0x74412580c10c19 0x5fc0d9815508c2 0x29c0098223089a 0x13dc29d88368487) (w 0x88c05080a504ea 0x90c240848306f6 0x74412540a5889a 0x217a121c15508c2)) (q (w 0x29412181b301ba 0x88c2268013014e 0xc8442f844e814b 0x60c241848100ae) (w 0x179a053c44d0446 0x29405385bb006a 0x5fc06c8888814f 0x55c306824b0fde)))) (q (q (q (w 0x88c22680a7000a 0x126c15081b2814f 0x183418082430496 0xb8c0ab846308c2) (w 0x11fc444812b0306 0x294111844d0902 0x2a43f78a7481b3 0x237c28b84c70582)) (q (w 0x88c2268847014e 0x264423040a781b2 0xd0424d87ed0517 0x113440684f7074e) (w 0xa5e05380a50446 0x11340aa860d0485 0xfac1d343218446 0x15c13a829109ee))) (q (q (w 0x88c22681830906 0xd0c0f8439f814a 0x294226839f05c6 0xa5e19082970366) (w 0x118c23083010935 0x29c226829702ae 0x28a424140a78642 0x29c0bf84c910be)) (q (w 0x1da406c8223089a 0x192c2cd8552814f 0x216c17040d98a02 0xb8c0ab829788c6) (w 0x1134240847f0306 0xd0e05386d9014a 0xa5c1cfc157067d 0x90c1d98462852f))))) (q (q (q (q (w 0x14ec16084f702aa 0x15c42f82750a46 0x113414b81830906 0x29c36c80a50446) (w 0x29414b40a78686 0x1a44714243889a 0x90e3b48242852f 0x126a1a1c3231131)) (q (w 0xc0412584610542 0x1134170803711ba 0xa841cf84628543 0x1b5c0bf83210366) (w 0x90c05282230906 0xa8622680a70686 0xe8427b85250935 0x1834180824b0016))) (q (q (w 0xb8c0ab846308c2 0x90c05282230642 0xa8418e844d0686 0x4bc4b640a5814e) (w 0x90c05280090252 0x29622680a70686 0x1f1c35880bf0d2d 0x1da419182e30746)) (q (w 0xb0425040a78446 0xd0414884b1095a 0x4be19b84648253 0x1da428c80150252) (w 0x29e1a080a68487 0xb1c406815508c9 0x29c00a84a10252 0xa4414b82e90486)))) (q (q (q (w 0x3841d1827509ee 0x1da4111844d05c6 0xc7419184790616 0x12243ae848b0d8a) (w 0xe8440340a7814a 0x2c18087008487 0x55c3af82430543 0xc74111844d014e)) (q (w 0xa860ab82a0814f 0x1af43f188ed0bc5 0xcc41978387052e 0x192440986410f4e) (w 0x1e5434c42c78a06 0x17742e282d50532 0x1b1c10480690662 0x2641748033058e))) (q (q (w 0xb1e1c680948133 0x12b41578099025d 0x38400a82750696 0x113412182a1067e) (w 0x1da424584890446 0xc8c05284790616 0x2660538495063a 0x1284160815508ad)) (q (w 0x158c13a84f701f6 0x113407083a3017e 0x239207dc7690446 0x30c12582a514b6) (w 0x88c07d82e302ae 0xc8c05284790ed2 0x7a442140fb8682 0x1a64281864b0afa)))))) (q (q (q (q (q (w 0xd4c12580ad0052 0x11943e6835f0962 0xb8c27b81570602 0x9d406580e1079a) (w 0x1224111844d04da 0x29423c87690916 0x3ee04c80fb0646 0x3ec3b484b114b5)) (q (w 0x55c1808464825f 0x88c13186fa85c3 0x13dc14884a1103e 0x4bc170833f0746) (w 0x29423c8223089a 0x3ec04c83410646 0x3ee4bf84648133 0x4be00583a10fb5))) (q (q (w 0xb86111884b0029 0x264170812f05c5 0xc8c3b48223089a 0x171c0b74099863a) (w 0x205c01281bb028e 0x166c40982d5140e 0x140c32586490b8a 0x9d41578209052e)) (q (w 0x4be111822f01c2 0x156c1f282a10e45 0x5bc1c483870b92 0x140c3248813102e) (w 0x1bdc2268451052e 0x1c8409782e30032 0x125405380990d7e 0x12242288323063a)))) (q (q (q (w 0x11e418587690916 0xe5c1e04099814a 0x17242e6855b1446 0x940b78389070e) (w 0x1dfc4098a07102e 0x192c31f86490b36 0x29e10482970a06 0x1c5c37b871d0616)) (q (w 0x122422886bf0e42 0x4be04c80a50916 0x1f2c0a3c0350d19 0x88c41c82c10942) (w 0x12da170c2910ed2 0x55c06186ad006e 0x13dc17080a105c6 0x9c41928345122e))) (q (q (w 0x88c226826d1102 0x264052876908f2 0xb8606b868c8143 0xd2e06183218d32) (w 0x119410880330bf9 0xaa4417897f03f2 0x55c1a5824b0642 0xdf419e876905c6)) (q (w 0xd2e02b832506e6 0x3ee11f82a901f5 0x35c28187e10d81 0x98c06e834a847f) (w 0x122c2448223089a 0x264052847908ea 0x92a1a5c12f0142 0xc1c19080bf01f6))))) (q (q (q (q (w 0x1c0068325067a 0x74c046867686a7 0x11e42448459038e 0x107c08b4373814a) (w 0x74c048439781f2 0x205c52d8385038e 0x13ec324866f1026 0xc2c1b980d70d82)) (q (w 0x14c026834b04ea 0xd4c19080c305c6 0x11e404c812f0142 0x113411184890916) (w 0x1cba048c0a50ed2 0x12821b9c6c1052e 0xa441b980350df6 0xc1c1a083a709ee))) (q (q (w 0x30c048846505d2 0xc841a582750616 0x26409780a106a6 0x294244848b08f2) (w 0x296a048c44d0446 0xc84048824b054a 0x4bc04c87690912 0x29423c834b04ea)) (q (w 0xd2c13a83370446 0x2943b484790446 0x1cb406b875c8123 0x122404c80910e3e) (w 0x3741714091814a 0x296c13a80570133 0x286111815702aa 0x4be04884030ebd)))) (q (q (q (w 0xc0c07d80fd0235 0xd141be80dd05c6 0xa5402b8325067a 0x6b4162826d04ea) (w 0x11e40488223089a 0x26207dc0a50ed2 0x15c192833d0f92 0x88c13682750482)) (q (w 0x1fbc23c80910912 0x266052876901f6 0x1a416a85c10661 0x1a02120c6430d8e) (w 0x119417482410412 0xa240d9815503a2 0x3ec4178099055e 0x122c244844d0532))) (q (q (w 0x4bc05287690616 0x1a0405085d08133 0x122c10480fb8446 0x244052876908f2) (w 0x29a0e8c099025e 0x18cc35180fb129e 0x122c22885030c8e 0x2943b484790616)) (q (w 0x26409780910752 0x11e405040a783a2 0x1a6207dc0a50ed2 0x29c07d824b018a) (w 0x24424482230132 0x10c05e4099814a 0x13640f081730002 0x173425185870ade)))))))))) (q (q (q (w 0x940b784650b92 0x183c50388170262 0x15f42cd88130c66 0x140c32586490c8e) (w 0xdcc104806905d2 0x93c04c86c10e5e 0x8bc226846908a2 0xea4185848b0912)) (q (w 0x609780a50122 0xdb41f6835b0015 0x4a405084648133 0x263413a87c705fe) (w 0x13dc04c82e301c2 0x4191831d073a 0x88c22684790122 0x92a000c0a50ed2))) (q (q (w 0x213a048c155054e 0x88c0d9821902fe 0x113a04cc0010ed2 0x18a2050c4a1068a) (w 0xb0441b40a782aa 0x3ee202869a817b 0x101434c41298806 0xfd44df84a0825f)) (q (w 0xe8c35884f70526 0x9d40fa882e82df 0x574346824b090e 0x5bc11f860f0262) (w 0x166c10480d70446 0x113406e84fb0c96 0x405287690916 0x1738ebe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1040457421360128181),(1,25994340335139282386731012),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,85771705958532),(16,1333091880732368901),(19,936845489248256133),(24,564557484106178380711255556244),(25,14228693133),(26,16979255381),(28,71335183677961894102401192),(29,59243416400319521383055493),(44,71939646596776408280121521),(45,69823804943402543954854023),(47,1387176309423513620),(66,1040455773099253903),(72,9335083925129450070164),(76,69823915529300741966889110),(79,186922681163795),(80,9372081034555299414190),(81,122055791108238),(82,1044962122512392373),(83,8449626711987857039533),(84,117661972979867),(94,8818471513772046778530),(107,8120885333),(108,66523205255204),(125,2064597),(135,5792975780109901430917),(144,421971238626495623837783361260723659489286),(145,9371945888629166096526),(146,67102135280663800927461526),(147,4685968444562810036279),(148,213),(150,117110337872035),(151,16644743288),(157,13134536697925339521029),(158,92915846799445),(159,13134568224772871004165),(160,250089580634885928402423152660),(161,881501563282706316697627066372),(162,262473513724754995070386872324),(163,139102583488597),(168,945894393560868001294238335014),(172,810742502202318980),(173,1396198906136027189),(176,2150190453584585897409895756611588),(181,15238487854838012633143),(182,262460819745340580137078677510),(183,5111726834005046477915067262337171),(184,1148538315932745878),(185,41875367670875146559677357652353654825),(194,71939646596776408078729384),(195,1035923583082487942),(197,113945944480639660375973929),(198,2576128491667288976624701799546886),(203,154487222870036),(204,1819512527802261548),(205,9408961000904961892502),(207,60150848751903525773131908),(208,57732997103667068974366868),(209,9408965503957450866842),(210,1153058409308160169),(211,262474118076930293647676858374),(215,1157563659545469103),(216,16980279380),(217,102266259734690),(219,1387137825576951828),(220,16711581748),(228,76169374120719644240347284),(229,113260906021007),(236,589387837002693854732814973197721404506118),(237,1720444884831576111),(238,1491011),(241,9445881522747860230306),(244,7674620246167789863048),(246,828762948898250902),(248,9371990951566763475142),(249,860283745827127432),(254,1153058408301519017),(255,14610330271413866733609),(257,1333121018059104264),(258,16980410468),(264,11879645328),(265,572019280922140720),(271,1396163717401862163),(272,15053002578593220976646),(280,2072660),(281,138550747259012),(282,12544168813478311010341),(283,1387141674270367780),(284,2072663),(287,7895963134811244462116),(289,1139534965237276850),(301,180333263233032),(309,1121523313090568342),(313,102762421355449467036540948),(320,1531279404348096565),(325,584377824689863854081204330677),(327,981889732597473426),(331,66525151658025),(336,76473007717344430653874309),(337,1139514621251829917),(341,9371945888628964769934),(342,9408961004756541432034),(350,11437553313092724973609),(352,1148522920622260386),(353,140200551743650),(355,923334690366144648),(358,1144045709810942134),(359,1040432131183337622),(363,1657386792661942313),(365,1130507972356915350),(367,89467521238487166968266793),(368,117658214146133),(369,896305396087570564),(370,8523395679932774629508),(371,136353267556472),(374,1603343596529541197),(375,1040435979809603719),(378,180326685523973),(380,1842018981268070406),(381,131406002446487),(382,138555108810837),(386,125358554316997),(387,116561924366468),(388,68916815471344631917691028),(390,140204511453359),(395,1157518020081016917),(396,572019281996005463),(397,1026900988382969956),(400,136353804419157),(402,117661570228358),(403,126457663250566),(404,1657386792661786669),(405,170979763044372),(412,262474118076966323544475885574),(413,15053020595190753755202),(415,9798992004),(417,8560329705974398378119),(419,118211594469559),(420,13825761437),(422,1121523316177797284),(428,105016045478050),(431,16913375373),(433,67103315912816914985099409),(434,180326282944580),(437,56630687752233),(439,1121514516997644423),(440,3468379745759724617748),(443,932341889620869256),(459,120407060562062),(460,272377941987911969985345806358),(467,981902380739747986),(474,1148554809681158360),(476,3726683702385613021204),(478,9408884439714383716527),(479,1540300897656692758),(481,140204444549335),(484,918843738142515350),(487,32040039506532928642973762),(494,1121518367436087494),(499,1531276106215890964),(503,102265051635858),(504,4685981958111276490793),(505,122105418752059091603234853),(510,117111814070405),(518,1040450275608510671),(519,139102516592694),(525,122060220833990),(526,986407080080064647),(531,140204712976591),(534,959367338091946117),(535,120411020517526),(547,115463853326540416083222550),(549,11363433067675876753413),(551,139654017433774),(553,153941627289608),(554,1148539963320803478),(556,74960153139684088222875768),(557,5071174386037333283627667668836502),(558,13134568224770857869357),(563,1148554809681158351),(565,32039855016569794759639046),(573,17047396478),(578,837764099563708551),(585,279807395833728110513388732462),(586,107),(587,101167352012950),(588,130881457555906122228359190),(589,138554371571884),(590,631419243840446821342454792354),(591,569517405619501529370367164550),(592,1144052860663316666),(596,65804250032558405567460275649184743465),(597,110016271317446433922424869),(601,138554371768524),(602,15906668716),(606,13208377720165357772847),(609,139104932765880),(614,16040902799),(615,105015844151461),(616,70126220951332925597876375),(622,936828446482432135),(625,140201625510042),(629,1878068121400131634),(650,6789217066326523355284),(655,140203706269883),(657,139654017376430),(663,631419546256495266526410383522),(666,262463237855265752722788368388),(670,1720444884832100399),(671,113812205387921),(675,7464659664470876563976334306779144),(680,1751936540138848260),(682,1769950938648330244),(683,1787965337157812228),(684,17046683732),(686,1823994134176776196),(687,3318039),(688,1842008532686258180),(690,32039670540121858879045636),(691,38386863152510234679238678),(692,3800484190580992409622),(693,3547445),(694,1860056471401062438),(696,9408654724793481052317),(697,262470492037476332793191841836),(701,75264155684703895750516887),(702,3547417),(704,1319612968828518444),(706,1117012568382251128),(707,3186983),(708,8560329707621518287023),(709,762659319474357768217977749508),(710,16979918888),(711,555404300916011507175164883964768922746946),(714,3449129),(715,3481897),(717,3547433),(718,1657394489444892719),(719,1783483730447679532),(720,1819512527466643500),(721,1842030525603495980),(722,828762948898046100),(723,7047480483959836647565),(725,15348082927576656674823),(726,2150098843603716459575852614696964),(727,70126220951324128565051463),(728,572019280922140680),(729,2548009),(732,3547447),(735,153933104447495),(738,3547457),(741,3318111),(743,14462706768234515324934),(745,77075920906969478210011286),(747,1481746407060275241),(748,3481929),(749,2941257),(751,138548264091780),(752,9187528014426543669428),(754,1031444175731146949),(755,963850593599782998),(756,16980279383),(758,17047724158),(760,3514709),(762,62871780360216891752513671),(763,16980230300),(764,3726634162789846163476),(765,572019281995980887),(767,4464575966839457521686),(769,1477237308465381417),(770,5152306513329225642186313446121638),(772,80274013601924),(773,38387896273771049448300582),(774,8560320698774942154901),(775,162730942472230),(776,1878060425020088388),(777,3481957),(778,779215654804922503),(779,999912929481670801),(780,3383655),(782,3449191),(783,3481959),(786,32946918338680239438708780),(789,762659319474213650280250245124),(793,3481969),(794,1121523316177961144),(795,1148557008637190350),(796,104465954168995),(797,51177427936563469212387987541813526534),(798,1117012568181407864),(802,9445881505701738938530),(806,16980574328),(807,13825712275),(808,196821105041475),(809,1121499673590669476),(810,544968543817842708),(811,9408965503957450866838),(816,544968543952085012),(818,180325276221445),(820,2031736),(821,15237582624166085582910),(830,1121522215793647785),(833,999919526551462030),(836,38387564223370526038982704),(842,1603340847884836949),(847,1474612),(848,1153040266292748433),(850,522466313918402277334697787524),(851,93698687811147172499873813),(855,140204712845502),(858,1139528367697477686),(860,846779544820154508),(865,1116993323036344440),(869,140204511797431),(870,76170886956420412948971652),(871,1878056575655444533),(872,14227791956),(873,555404300916011507175164883964769459691586),(874,1531279404347858985),(877,140204713033943),(878,33249260460539738191224854),(880,1720444884026351671),(881,69521425955105635693084806),(882,1333157302144147492),(892,1787965339640979460),(893,1148518522240155798),(894,64079746868077093224218708),(895,1130522268155822230),(897,9408839394920540651670),(898,1121518367436087446),(899,186922681139219),(900,118209647976595),(901,837764099563724943),(902,1116972980930379896),(904,170428463505427),(906,66523675041830),(917,981902380337037398),(923,126457864577158),(924,1026940575633997924),(925,75264155698221293917028518),(929,1333122118241878057),(935,886458767849314180980233658406),(936,1148536114761842854),(937,544961945942654984),(939,1121515618052923526),(941,1144034166146474110),(948,163),(949,828761848849604741),(950,855785096552554646),(951,1121518367436062918),(952,4686017992406457892926),(953,1720444882952806462),(954,1697904892972613687),(955,3416421),(956,1387155418501308469),(957,1387155418501275701),(958,77380661294731738014687439),(959,3383639),(960,3210102802482377187336),(961,3383607),(962,846776247694557221),(963,1824004582758588422),(964,14093884496544566927422),(965,1153061708313116883),(966,2810137),(967,1396149973036736534),(968,999917328870719671),(969,3383679),(971,1612349146651205702),(972,1261054628465025046),(973,51177306289150289357950901632423313414),(974,1026918033095172228),(975,13208440776058035019863),(976,1148519072331514006),(977,1878056575655510052),(978,1148519072331612310),(979,3416405),(980,136903627784342),(981,13208332681418425950249),(982,6936754980772325261457),(983,1031448572636569773),(984,9187302802008508219542),(985,1387138925356941332),(986,140204444393656),(987,7932928714643804070023),(988,846777897163399315),(989,2531449),(990,544965795038658580),(991,1022420481855627428),(992,3416373),(993,13208440776058034995287),(994,1540298698364862486),(999,614088081703954938262115614840),(1000,1657394489444655145),(1001,9371981886633818906665),(1002,950360688727212182),(1003,11437445226701668032534),(1004,131407076245695),(1006,1076479072627450006),(1007,1017933926738911410),(1010,3449161),(1011,1153061709319880926),(1012,32040334654437557770166290),(1013,8449437548707872874653),(1014,9298203974172413624516),(1015,1139514621721690274),(1016,76170886956420413016080517),(1017,828762948898160788),(1018,187472101801992),(1019,108210298332287599078989862),(1020,1396149973036736550),(1021,15237582624166085443646),(1022,1126024165750956215),(1023,3514711),(1024,153934379532308),(1025,108207052182773762571952211),(1026,9334881264245931221125),(1028,936857034120347781),(1029,15237506057473788264470),(1030,1148555905367113890),(1031,1477236208819634217),(1032,15090008667725433880620),(1033,3514697),(1034,140754200223928),(1035,180325276237865),(1036,186923755413524),(1037,186923755413586),(1038,180324605132841),(1040,936845489248239751),(1041,819754093932625941),(1042,846777897297813668),(1043,26297272802364131995992084),(1044,1387155418165714980),(1045,1121496924677243028),(1046,1603349094557589572),(1047,851279847053607069),(1048,1477236208819634246),(1049,102770058244436240212721684),(1050,66525822763076),(1051,139654017433791),(1053,1387155418031472676),(1054,98966516178965),(1055,1481731012152557588),(1056,9224227824150620029085),(1058,1121500773102297238),(1060,688195),(1064,1148555359906676919),(1065,1950105371452784676),(1066,936844941103079560),(1067,1396146124611698710),(1068,126457663250575),(1070,186922681647127),(1071,70126220964835477874401430),(1072,7674638263315883761806),(1073,1126024165952250003),(1075,122060220833975),(1076,1044962122512515238),(1077,1121523316177813670),(1080,120411020517574),(1081,972895730301067411),(1082,13135613059885548470292),(1084,1117010915222388856),(1085,140754603163838),(1087,140751985631440),(1088,896317493198864519),(1089,9150431836806961201300),(1090,140754603163831),(1093,8781474434586324025489),(1097,463918596079403028),(1099,8523251547150365376687),(1102,846777897163235461),(1104,1067447680156934276),(1105,9187523510829668032647),(1107,6789226075723526119559),(1108,8523224525002509566087),(1110,8449437547608159715461),(1111,140752388292689),(1112,1076461478293684399),(1113,16980033590),(1114,1612349146651205670),(1116,13577375657532561612848),(1117,9664077865),(1118,9371990951566763212966),(1119,97318457376933),(1120,633902378470018916152197423266),(1122,116558702747783),(1123,140204713033950),(1124,138553766617157),(1125,972895731106496695),(1126,17114833079),(1128,1139542110049312935),(1129,1612345298024325127),(1134,108312969494662),(1136,1333121018260430853),(1139,972895727079120967),(1140,1148536114828992693),(1141,1720444884026376251),(1142,186923084324932),(1144,7674638254518985408645),(1148,1130504673687797908),(1149,999917328869679127),(1150,117110136283270),(1151,70126220951332925597876358),(1153,1040432681274720431),(1154,64382089111547529435299997),(1155,792713258406576263),(1156,950362887616233620),(1158,139654017458350),(1159,1396172513025081391),(1161,1121522215793655977),(1162,131407076188294),(1165,139104932790456),(1166,140204444418232),(1167,1148555359436914863),(1168,1477236208819552264),(1169,14093884491596093440062),(1170,1121526065091354820),(1171,9187519006128649724039),(1173,69520245219352135872135336),(1174,1153058409308528824),(1175,14093884491595489370191),(1176,33249260510085932839911446),(1179,3800484189481279455252),(1181,8449437547608159789189),(1186,544969643463712806),(1187,115457101791187840623108118),(1188,1126026915805282482),(1189,1387141674270367764),(1191,8120721449),(1192,140754603065534),(1198,1153058409375260841),(1199,1720444884832075831),(1200,1153058409308528856),(1201,140204444549336),(1204,1148536666665402503),(1205,186922681524277),(1207,1040453574143393927),(1208,1121523315305283753),(1209,1396185707164614678),(1210,1396185707164639254),(1211,1130525566757953671),(1212,1441221703773904944),(1216,139654017433777),(1218,2576128490155799620174094440783916),(1219,140754200363221),(1221,1040457421293019305),(1223,1603336999258464292),(1225,136351858475049),(1229,140204444410040),(1230,140204444549304),(1234,1121523865061089449),(1239,1612349146651205719),(1240,1261055728110698504),(1242,1540287703248683030),(1243,13134590742771008118852),(1244,999919528229519510),(1245,7305658333200229924999),(1246,792729751416569992),(1247,1148536116573946006),(1248,1657386790648406055),(1249,999917878961578119),(1251,12544168821175965876229),(1252,119860794368133),(1254,252559716987521837668862312452),(1256,1071983720276615337),(1259,14093884489945752133694),(1260,139104932782264),(1262,999917878961954963),(1263,116558701961237),(1264,549710667369995814319500083332),(1265,846777347407683748),(1269,117661570228361),(1270,11437445230550093045801),(1271,1261054628464869384),(1273,207259418394632),(1275,10920936392637465042952),(1276,1950141655940522034),(1281,1031427681043259561),(1282,8191322751510926254246),(1283,162730942472228),(1284,162738794266665),(1287,1531279404348096532),(1288,262463237744594295481530769412),(1290,210015244632123),(1294,1441214007326769193),(1296,1490998),(1297,1842020080779714564),(1298,1153061708313116735),(1302,1612356293946564646),(1303,792375319181330021054232731685),(1304,1657386791655301168),(1306,9408875406123427233942),(1307,1884262),(1308,1531279404482338836),(1310,9297974255951700541494),(1312,229254013558804),(1318,16911835177),(1319,981897982156128310),(1320,138553096519884),(1321,1035947774888738918),(1325,105015642783906),(1326,1040457421158686884),(1328,1819512527668027438),(1329,138550545391637),(1330,119860593524892),(1331,17249067120),(1332,1135026966892232849),(1333,138553096544401),(1335,10847144917140509089798),(1336,1477227411719389189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752834,get4 s2752834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c419f80e9047d 0x7461118249115a 0x19bc19082a503d1 0x1194019802d01ce) (w 0xbbc19f81570496 0xb5c26c83850946 0x99413184870972 0x4111844d03a2)) (q (w 0x122410480d70252 0x1d7c27d86470c66 0x7460b980a50916 0xa6416a82af05bd) (w 0x78610482230496 0x16c24380bd04e9 0x63c19f805d02ba 0x4c40ab8155032a))) (q (q (w 0x43b48223089a 0xa7c152809880b7 0x74402d81e0817b 0x192c2e2859b02e6) (w 0x16e3af820909f6 0x5ba0b9c0bd0495 0x4111844d01c2 0x29424586c882df)) (q (w 0x7dc478405b80b6 0x38c417833f03d6 0x4c41c284870496 0x151c345866d02ba) (w 0x166c319860f140e 0x1a427d864b0c8e 0x43b48223089a 0x122c09486bf0412)))) (q (q (q (w 0x5ca0c7c0dd014a 0x166c503868b0262 0x8240c784fb0c96 0x4a4111805b0d7e) (w 0x16e052848b0ebe 0x28f431283e70a61 0x12e415784d9037a 0xe1c1c4848704ea)) (q (w 0x183c503854702ba 0x824111824f00d2 0x19043d3864b0b36 0x191c319863f0f26) (w 0x1c8c056894f0a06 0x422684510d92 0x294245875f0252 0x39c360417380b6))) (q (q (w 0x20020c7c6bf01ae 0x140c325857d0196 0x1a44f984fa83a3 0x2b40b980cb031e) (w 0x4a4052848b00b6 0x2fc061833e80b7 0x554276845a82e7 0x2f407a824b0156)) (q (w 0x1c820c7c7690446 0x4a40b7818f0642 0x5be052848900b6 0x55c0aa87cf067d) (w 0x1a620c7c0a50912 0x5bc0c7824b017a 0x294244805b0446 0x20bc26482e6817b))))) (q (q (q (q (w 0x92c13284870d32 0x1da4111844d0fe6 0x294244805b0002 0x55c361416f817a) (w 0x122402d80bd02de 0xcc23240bd814a 0x13c26c808f0946 0x121c0b984b90092)) (q (w 0x5741c281310d32 0x183c2a38a070cee 0x3cc2bc85970c66 0x1d74104844d0196) (w 0xce05686c700d2 0xcf404983070f5d 0x1164227890d00ea 0x60c03e84870df6))) (q (q (w 0x1a6416780c302e6 0x16c05e80330cee 0x122c2448223089a 0xce0948001014a) (w 0x16e05284890c9a 0x82450382a90f09 0x2b401a872d0d1a 0x166c11181d10362)) (q (w 0x1b0205ec5030c96 0x39c05e86bf006a 0xcc09480a50916 0x102c17040bd80b6) (w 0xd54053416f8362 0x146c2108099002a 0x90c1d184f707b2 0x4a402d80bd02de)))) (q (q (q (w 0x113411180330002 0x121c41b82748133 0x90c150833f0306 0x4a402d80bd02de) (w 0x113411180330002 0x10fc29340a78132 0x63c2578a5a831f 0x11dc26482750fde)) (q (w 0xf6427687690446 0x5bc053842107ae 0x40948033017a 0x64a0d8c05b014a) (w 0xddc33180691176 0x92c107802f0052 0xcfc0c78157095e 0x5740bf81830fde))) (q (q (w 0x192c2cd81b1090e 0xf641eb84ed0a06 0x2f40b787690842 0x122c000812900b6) (w 0x11341118033014a 0x242000c0a70132 0x102c16082a10192 0x26400086af084e)) (q (w 0xcc02d816f0486 0x113411187690252 0x13dc29d82748003 0xcfc20080108053) (w 0xa0c3ea89be805f 0x4071802f07c6 0xcfc0c1886b1316 0x52c2e981b2805f)))))) (q (q (q (q (q (w 0xce2458a5d077a 0x179401982830f41 0xc8c02b800107c6 0x97443d405b8306) (w 0xe9c496802909de 0xf842a58489055a 0x1da40c1844d00b6 0xcfc01780570646)) (q (w 0x1c8401a872e805f 0x41da828280b7 0x15c01781830f42 0x1794019402f867e) (w 0x11840a5852e8123 0xcc01483570452 0xe9c4e8848b089a 0xc8c02b802f0122))) (q (q (w 0xcfc00881830ed2 0x148c0d684a08053 0x91c113833e805f 0x95a019c24d02ae) (w 0x283a048c25514de 0x160c2a88787072a 0x19e03080670afe 0x219a04cc0f70235)) (q (w 0xe8420e40a5884a 0x2f6219877c814f 0x1cea064c4390e05 0xbc43d1416f889a) (w 0x6c616c879a831f 0x3d40e8c00b067d 0x3403741e181f2 0xa1412a41e9800e)))) (q (q (q (w 0xadc30541f7850e 0x8a613e89708433 0x8fe01a84030e35 0x46a120c3e7079d) (w 0x28c07a810d06b2 0x90e201869a8147 0x35412a84e70f85 0x16e430e84250e62)) (q (w 0x1d24491865d0cb2 0xf8415b89710ebe 0x102452842878826 0x2f605e84448513) (w 0x152c1ef83fb14a2 0x1112148c69b0846 0x152c211829106a2 0x1d5409e429187be))) (q (q (w 0x1c8c14ac6c90527 0xa8606587a8853f 0x26941f0813d0e45 0x1b243aa80d50de6) (w 0x288c36942d98e62 0x18b432d82f50632 0x188430c861f1026 0x24743b3879f0976)) (q (w 0x1d5414a872307c2 0x1d7c188873f0e1e 0xb64246848f0e92 0x1cc214ac7310d92) (w 0xe6436e429f853e 0x204429642d9856e 0x196c3e2858f142a 0x26bc310861f0ffe))))) (q (q (q (q (w 0x26940da848f0e7e 0x105c16c86f30f62 0xc44405862d0632 0x1cc435b870f0eaa) (w 0x1d2448e87670976 0x196c22342df92e2 0xadc311861f0b72 0xf8416f875e85c3)) (q (w 0xa5614a86c9053e 0x1cfc22482d91261 0x1d9c24786f30976 0x247428881fd0ebe) (w 0x1d24188829f07c2 0x32c39886c9034a 0xc5c39141a5852a 0x694364875501f6))) (q (q (w 0xb843cb41a58e62 0x1dbc0fec0cb0616 0x12ec1ef828707a6 0xe743af82910ece) (w 0xa5605286f2850f 0x1cfc4b88749050e 0x6941ef850f091e 0xc2c46542878d92)) (q (w 0xa040a1429f87be 0xe1c03080670aca 0xbd44188331094a 0x1e9c3bb88130d2a) (w 0x11243cb861b0c42 0x298c0a6882a80cf 0x39c3ea4143815a 0x17ac30c88b502ba)))) (q (q (q (w 0x1edc19f8143141e 0xa7c43984f5071e 0x2324033830b0de6 0x1d9c25d82870e46) (w 0x143c247873f0522 0x1d243aa870f0ebe 0x1b240d283df12e2 0x1a541f484928287)) (q (w 0x184c25e895f1246 0x17ac2f786190f26 0x112425d8127141e 0x27e432e429f856e) (w 0x13841c7895f07aa 0x1a2216cc2b709d2 0x75c2d08207094e 0x298c3c3869b0a2a))) (q (q (w 0xb64093829f015a 0xc2c18783150286 0xa1c39188c900ce 0x1d9c25d870f0eaa) (w 0x1cfc224875f0522 0x25c43a4850f091e 0x49e36481a507be 0xc2c18782d9053d)) (q (w 0x1d544648a6300ce 0x19e22884bb0e1e 0x1c8c38281fd07b9 0xcaa033c4bb00ce) (w 0x85c17082551006 0xeba0a1c4bb056e 0x1fec2d485eb0362 0xf4c1eb838f0616))))))) (q (q (q (q (q (q (w 0x50c06580cd01a2 0x298c15b821700ce 0xd7404b40678dbe 0x21542278a5100b2) (w 0xf5c4e484f1063a 0xb94036842f07a6 0x23241d840598d6e 0xa64086803714ba)) (q (w 0x1dec08780710262 0x1f043d3869b1052 0x16406582550b6a 0x1d2424682e500da) (w 0x3ec3918a6300ce 0x10941ef82170d6e 0x1d9c15b827d0dbe 0x49c13d86f30522))) (q (q (w 0xde3af86790d92 0x1b2401b82930e61 0x16607d8722806f 0x102434d4037806e) (w 0x107c2148a5100cf 0xe4440d873e824f 0x12942eb880e8287 0xc4c2b0833b0712)) (q (w 0x10543c080b70162 0xe442b388c90bf2 0x1a406a870f0eaa 0x1cfc1048213056e) (w 0x1e0400285ae834b 0x6c63f682e9060e 0x1d7c0d2844d0912 0xea4127818900ce)))) (q (q (q (w 0xdac3a480690722 0x263a0d2c059006e 0x80c09a85930eee 0x964273821d0b5a) (w 0x11440a1413584aa 0x20320a1c5b50f4e 0x15042a181b5098e 0xc4c2ae82af0332)) (q (w 0x2dc0588749026a 0xdac03485f90f02 0x1d54178814301aa 0x49c01b86b70e1e) (w 0xe440d287670a96 0x122403381b08163 0xdac0348749089a 0xea412780370312))) (q (q (w 0x19e058873f0722 0x10943b7838f1035 0x1cfc464881d0616 0x1cc440980370be2) (w 0x2c607d872300ce 0xb941a6815704fd 0x12ec30541278c6a 0x144c093874902ca)) (q (w 0xcc41c382e908d6 0x10941eb830b102e 0x1d5406580d1019a 0x1a412781890d6e) (w 0xdc3af82b707be 0x1cc414887671026 0x2c407d872300ce 0x183c2d98258826b))))) (q (q (q (q (w 0x49c12d886a8287 0x50c0ae81650e92 0x8240588135084a 0x62435b88130ebe) (w 0xadc1ef8069049e 0x19c39882910ece 0x2c601b80fb0e46 0x6e415081731211)) (q (w 0x15742d68a6103ee 0xb9434d80050032 0x4c40dd8299084a 0x281c16a816302be) (w 0x1d543af82090c1e 0x170c1ef86b70e1e 0x2c42db87110b32 0x1cc41488767056e))) (q (q (w 0xdc07d872300ce 0x1d240b2874e824f 0x2c42db8621024e 0xf7c1488767056e) (w 0x3ec39180670e62 0x240c3a44067806e 0x20bc2d280cb0ad2 0x20ac123869b0262)) (q (w 0x9e439886b7015a 0x2c639f81b90446 0x9c40ae8a4d0c1d 0x15f42cd80f30196) (w 0x1cfc0588a390be6 0xf7c398803700d2 0x88c13c83e10e46 0x49e03386f30372)))) (q (q (q (w 0x169452d87eb1189 0x1db40f68271030e 0x411186b70196 0x5744458678826b) (w 0x6540c888b103f6 0x91c34d8131105e 0x164407980ad1056 0x4d44da877f0aea)) (q (w 0x88c09380010e92 0x62435b81b904f2 0xdc03480670de6 0x1c8c1ef87310722) (w 0x1e343cc412787c2 0x1e9209ac391136a 0x50e2a5888509de 0x57e1c8883f0c05))) (q (q (w 0x17520ccc41708d5 0x17ec23541a59482 0x69440b875f070e 0x19c37981430ece) (w 0xdc0af87550622 0xc441c883708287 0x69420a8198834b 0x57c09a80d3019e)) (q (w 0x13bc51a41998172 0x141c0cc8767110a 0x32c06780d30286 0x6243aa8749026a) (w 0x1cc401b80670de6 0xf8439180b907be 0x221428e82888287 0x1a6c2a580670de6)))))) (q (q (q (q (q (w 0xb1c528419988ce 0x15c24083971302 0x1d5c4f5818300a6 0x122403386f303e2) (w 0x49c0a18199089a 0x2024183405387be 0xcf41c580830fda 0xf8433c869b00a6)) (q (w 0x49c0a1844d0912 0x232409c814080a7 0x49c05c80530e7e 0xf8439887230722) (w 0x214a029c03707be 0x1b541dc85f309ce 0x21d2093c0b90272 0x164c09cc7a70eee))) (q (q (w 0x1240f94141940e 0x20bc0b981ed112e 0x20ac33c869b020e 0x1adc0a08131104a) (w 0x49c0dc822304f2 0xdc10480670de6 0x2c407385a4820f 0x143c2488107015a)) (q (w 0x49c0dc82790ebe 0xdc03386f30312 0x16602c873f00a6 0x57433585910c1d) (w 0x8241378271055e 0x217c0c1816e8163 0x220424f41078912 0x13720a0c4f50c6a)))) (q (q (q (w 0x10944e1831f14d2 0x1fb404188088287 0x21fc204850514a2 0x5040a185df1392) (w 0x27741b184f100ea 0x10943d4842f07ae 0x62435b867901ce 0x1bcc0298059006e)) (q (w 0x16920a0c69b00ce 0x50e0568a6304f2 0x57c06780d30319 0x1a42d881350632) (w 0x27ac16383c8819f 0x21ac29f8589010a 0x18d412f825d02de 0x1d9c06787490912))) (q (q (w 0x13cc11186df0d96 0x1cc401b875509de 0x3ec39181430282 0x1bcc02980590cf2) (w 0xc940f8408580ce 0x5bc130853f01a7 0x113431a885f020e 0x9e40dc41078912)) (q (w 0x1d2405880cf026b 0xdc3aa8767020e 0x1c8c0a181410e62 0x14c02c867901f6) (w 0x2c604280670de6 0x2c42a589611469 0x1bcc01b8189010a 0x1a6c02c805300ce))))) (q (q (q (q (w 0x88c49d869a80a7 0x65c3cc408584f2 0x8cc04286df14c6 0x50439880530196) (w 0x16401b80fb0e46 0xde3af80670de6 0x14e2dc85c5145d 0x160202cc03705f9)) (q (w 0x143664067853a 0x11340f888ff067a 0x147407c81a2810b 0x147421885408163) (w 0x41e13c850e819f 0xeb41c9839508d5 0x88c13841418762 0x57e205868c8287))) (q (q (w 0xbe4110418d8e62 0x27404d80f2832f 0x21ac12d834c8137 0x64c503815d0262) (w 0x27603487e50b2a 0x262a0ccc8b11255 0x1ff20cdc19b0796 0x15120d1c1b3101a)) (q (w 0x195a0d2c3d908fa 0x11c20d8c2c9086e 0xe3c272825711f6 0x74c45041b989d2) (w 0x74e06885be8377 0x21620ebc0830c9d 0x101c39541f386fa 0x155c25441fd87f2)))) (q (q (q (w 0x100c06b87188427 0x8ce3dd877a8443 0x96e20f84290e71 0x17d2045c08b0705) (w 0xc6c00880490716 0x22e026808a84bb 0x2102143c07704b5 0xc6c290822d0216)) (q (w 0x20403e87390366 0x1dc03a86ab0106 0x9740d9410b80e2 0x26408e80f901ea) (w 0x1d4355810b0236 0x3e6143807100ee 0x79c045838b0129 0xb0c52d81b3059a))) (q (q (w 0xd439f408b8d56 0xaac072810b8e4e 0xb0c52d808b035a 0xfec39c408b8d56) (w 0x101438c808b00ee 0x22e03a80f9050e 0x3d408b80df0215 0x101438c808b0636)) (q (w 0x2aa045c28700e2 0xc6c1d2828d0212 0x1f408887390366 0x22c08980830102) (w 0x1d403b807101f2 0x14c11b408b8d56 0x96c08b40538ad6 0x2ae07a81d70812)))))))) (q (q (q (q (q (q (q (w 0x28c049838b0c9d 0x1aac0558113022a 0x10a408d408b8116 0x22c07a864f0106) (w 0x1dcc49789848117 0x2ae21287268147 0x37e347840b0e7d 0x3e639880590e45)) (q (w 0x4843d980ef0321 0x3442dc859b0ad6 0x17fc32582bb019a 0x3be0b28501128a) (w 0x42639980d70e49 0x42e34680d70d15 0x1c9a088c23f0e51 0x15344b041138442))) (q (q (w 0x101434241158de6 0xf841ef86b48243 0x55c01c4191822a 0x1fb424d830708c2) (w 0x6a40c08325067a 0x11340c2848108fe 0x1e9c2d581d88303 0xba409883af0be6)) (q (w 0x75e1c8845f08c2 0x71c01680970ccd 0xd6c3f6849b060e 0x1a7c41181d706be) (w 0x1bc403486e70dde 0x1024145845e838f 0x18c426c86850946 0x10f40e38209013a)))) (q (q (q (w 0x1bc4374844d08d2 0xf7c0c084b90d76 0x12240c8811507c2 0xf7c37386e9027a) (w 0x27608a86ef07c2 0x249208ac29b0ef1 0x11343f8830306b6 0x218c19f81818912)) (q (w 0x15ec1354191889a 0x75e24d8038838f 0xf1413785070a81 0x203416084f5078e) (w 0x122422683bd0346 0x79e1de81a283b3 0x262c0e3819b0c09 0x113413d817b0cfa))) (q (q (w 0x9943ee419b8912 0x8ac1d18948838f 0x1224226834311ba 0xcf400280d28443) (w 0xd343f681cd02b2 0x34e244844d124a 0x56425683f90015 0xd340008925039a)) (q (w 0xf5a116c037063a 0x258431a853704ca 0x122423f848303b2 0x71c31a41d9889a) (w 0x11fc0ec81f107be 0xd340e6822d0906 0x12243b4844d124a 0x766180800a838f))))) (q (q (q (q (w 0xe40d5854d0941 0xc1c1d1835709ee 0x10bc2f281d9067e 0xd0c4b0863504be) (w 0x120407381c70002 0x122423f831d055a 0x148a116c3df089a 0x8840d486ff0a66)) (q (w 0x122422684610072 0x148a110c9610002 0x258c0eb81f10352 0x1f7411083570a9a) (w 0x39c11683df12c2 0x4244844d038e 0x2a408f41c7813a 0xdfc1c0819109ee))) (q (q (w 0x284493825f04c2 0x6ac291816f089e 0x15340eb80a98352 0x42448635089a) (w 0xe208fc35712c2 0x11342a6811f0152 0x4244863512c2 0x21aa054c9610a96)) (q (w 0x18d4054826505f6 0xe9c0f380d28153 0x11343f681810682 0x56400387690912) (w 0xd340008925039a 0xe9c00386cc823f 0x6ac25084f70322 0xc9419e834503ae)))) (q (q (q (w 0x11fc156818304be 0x153408f80a90902 0x122422689610c6a 0x99c08e40a98002) (w 0x128427b811f84d2 0x75c00381ab074e 0xd141be8379060e 0xf843ab80d3067a)) (q (w 0x12040c1847f0002 0x566054844d0912 0x25220b7c37b0ead 0x1c05083a7023e) (w 0xe040eb86cd0356 0x5fc19e834506fe 0x1224226848303e2 0x75a050c3e10002))) (q (q (w 0x148c0d4803906ae 0x122422680d30142 0xe605481590002 0x1436683410051) (w 0xab4233816f001a 0xa61f08489089a 0x117a050c00b0d99 0x150440684b106aa)) (q (w 0x284215854b0ed2 0xa42418261019e 0xef41f0899d0a96 0x1224226803908ce) (w 0xa604e81c70152 0xa401cc23902bd 0xa604e819b038e 0x12344ae843f1349)))))) (q (q (q (q (q (w 0x1b9c09e86e8813b 0x27437783e107be 0x2a609086e68143 0x284284854d0de5) (w 0x293a04ec48d013a 0x1a84050c3fb0812 0x199c37483df0d0a 0xf5c27884d0819f)) (q (w 0x34e18e8421081a 0x33c28286850142 0x286374809d07be 0x162067c22f04fd) (w 0x1b9c0508059806a 0x276435a40a18242 0x2a405083a90de6 0x1a7c09382308143))) (q (q (w 0x274014858d040a 0x51c3454029806e 0x2764054c40b013b 0xdc050802904f2) (w 0xf62014c0370806 0x2182050c31d086a 0x1b4438b411f8106 0xfec204800a8243)) (q (w 0x1a2c06186fc824f 0x51e2a68508827b 0xb920acc5ed0ecd 0x113c0c2415f886e) (w 0x5419f416f8352 0x101c005c00b0022 0x204165811a802b 0x15c441787ac82ff)))) (q (q (q (w 0x60605f80f502fe 0x5fc08680750ae1 0x49c32782e28307 0x66e20180368323) (w 0x25404781c500f5 0x4600881d080f7 0x20740b18387032d 0x1764079860f101e)) (q (w 0x17cc2f7857d0b36 0x1a4178824f03ba 0x17a401b41978412 0x520e6c19b038f) (w 0xfec00841d187f2 0x65a008c4090c9e 0xe3c1eb83ab0196 0x54206831d0842))) (q (q (w 0xa4234803707f2 0x102c01b401585e2 0x37c00a8697032f 0x443454015831a) (w 0xdc2a686a083af 0x5600a866d03ae 0x66c0e68489031a 0x7340cb8680839b)) (q (w 0x3e20e6c69f0452 0x75e0e6819b028e 0x7660ab81d90699 0x25240d7802f0309) (w 0xcfc4f082270746 0x14243b4842f03b2 0x8a4014824f01a6 0x6120d7c44d1146))))) (q (q (q (q (w 0x252401784a1035a 0xcfc36682270682 0xa41278085089a 0xd040b7849a805f) (w 0xbc0ab81d908c2 0x34c45181af079a 0x93c2268963010a 0x52017c2290052)) (q (w 0x441148681076e 0x8a4014824f01a6 0x66c0e681d7005e 0x144c1e740158d3e) (w 0x14242a68014805f 0x2161ef8015839a 0x21401b80350319 0xd40e38716806b))) (q (q (w 0x10cc3f34035810a 0xf8401a4085898a 0xf840544015802a 0x2a621381fc806b) (w 0x159201ac3df0069 0x178428640d385da 0x8bc014824f0a12 0xdc2a68035002a)) (q (w 0xa613e869e802b 0xd62ae85830b15 0x139c27282731075 0x19043d3864b0ad6) (w 0x9c037416f8172 0x13439b406f812a 0x7cc03a8861011a 0x192c24c863e809b)))) (q (q (q (w 0x31434f4185856e 0x6be422869e818b 0x474204807d03c1 0x136a0e3c53f0232) (w 0x1c720e6c4c103b6 0x22e20ebc7550806 0xa9434f41bd837a 0x54e0a9869e83b3)) (q (w 0x1a7a0a4c1490d3d 0x92434f41db848a 0x79e3b5869e83c3 0x1a7a0f8c76d0d3d) (w 0x92c34f41fd848e 0x89e126869e8443 0x1a7a061c0c30d3d 0x30434f40bf817e))) (q (q (w 0x31e063869e8183 0x1a7a0a6c14d0d3d 0x88c34f422984ee 0x896112869e8447) (w 0x1a7a0a7c14f0d3d 0x55c34f415582aa 0x8b6117828282af 0x1a7a11bc2a90d3d)) (q (w 0x209434f423f854e 0x91e329869e848b 0x1a7a124c5a50d3d 0x20bc34f424b900a) (w 0x96e415869e849b 0x1a7a12ec89d0d3d 0x1fbc34f41c98392 0x986460869e84bf))))))) (q (q (q (q (q (q (w 0x1a7a0f6c1ed0d3d 0x1c2434f42678f7e 0x9ae353869e84d3 0x1a7a139c8830d3d) (w 0x241434f427791a2 0x9f647e869e84f3 0x1a7a018c0310d3d 0xdbc34f427f91d2)) (q (w 0xa1e3f5869e8507 0x1a7a144c93b0d3d 0x278c34f428b885a 0xa4651e869e851b) (w 0x1a7a149c22f1079 0x68434f429b8ae2 0xa7e3dc869e8343 0x1a7a150ca030d3d))) (q (q (w 0x4b434f41e383c6 0x8be1178a62825b 0x1a7a0b9c1730d3d 0x434f40338066) (w 0x50e0a1869e8003 0x1a7a152c8f90d3d 0x4f434f4107820e 0x6060c0869e827b)) (q (w 0x20ca0c1c1830d3d 0x179a00ec01f003a 0x112a00fc0e301ba 0x5fc12642a7816a) (w 0x139c3d541838306 0x18fc2dc861904a6 0xa5439842538c96 0x108c05e42958e46)))) (q (q (q (w 0x94e0b28252817b 0x862154c10b0d31 0x1594140421982ca 0x9340a982728503) (w 0xab602085608557 0x5b215dc1530441 0x6fc16a42c1808e 0x20ca103c20709b2)) (q (w 0x117c23082e90262 0x29c19342c78172 0x28b2053c3df10e2 0x186425d81cd1382) (w 0x191c319863f0f26 0x541a280a6839b 0xe8c07083d8814f 0x1a0420586c881c3))) (q (q (w 0x1fe4021878e859b 0x6fe0df845c85b3 0x63e3d38235031d 0xfe40a083610015) (w 0xbc40c74235880e 0x54529418f8c82 0x3f408b42df8c7a 0x25403781e90092)) (q (w 0xb96201809c80df 0x63e320818f0d9d 0xb9e01f80471241 0x542176c4b50a4d) (w 0x54625d86190f26 0xb3217ac4b303a9 0x1e2c1e942a18542 0xf7c4cd842304c6))))) (q (q (q (q (w 0x1f743ec42fb8a96 0xf7c4cd82fb04c6 0x6c15642fb802a 0x154200dc335065e) (w 0x242156c0cd01a2 0xab442b89ef007e 0xfe2c5857f0b0e 0x192c2dc857d0ad6)) (q (w 0x1642048c21709fe 0x3c417042ad82a2 0x53e0a782cc85c3 0x7f217ec4f503b5) (w 0x244c16642ff89de 0xa360a4828c8603 0xba142c28511d5 0x16744e0852d069e))) (q (q (w 0xd9c023816d03be 0x9b40ba824c82db 0x77e11482230c72 0x1e92181c2231469) (w 0xc0e11183030452 0xc4614d824d0575 0x9b40ba828d0535 0x88c11481df0c72)) (q (w 0x132c18841758592 0x30c0048951024e 0x7e40878210851b 0x55c14d8031010e) (w 0x2411081530056 0x41427140318186 0x242998031049a 0xc34155829a8063)))) (q (q (q (w 0xa3406180090062 0x19dc06b866c8013 0x2409340318cde 0x5d4111813504ca) (w 0xc0c07180dd067e 0x41408d40098592 0x24ac42881ef05fe 0x30c004826d0332)) (q (w 0x38c06e8175067e 0xc0c111842b0592 0x9c145820e8013 0x152c22084cd0552) (w 0x19fc0d986450a3e 0x3f430b40878856 0xaa420083f714ca 0x3f60d5815304b6))) (q (q (w 0x49e0d683ef02fd 0x2b413e88930279 0x1a44093808701fa 0x5c34682c90856) (w 0x197c07380e301ba 0x2618180cb0012 0x3e200bc8cd0d35 0x39c00b88cd080a)) (q (w 0x3d415d833e810f 0x464092824d02e6 0xb3c37d842b0256 0x3f611182c905de) (w 0x2600b8009010e 0x1c412e810f0219 0x43612580f8810f 0xa7c2f3804b09b9)))))) (q (q (q (q (q (w 0x7b452d824d00ea 0x43400f81f104e2 0x88c09080d70d52 0x4361c58010803f) (w 0x7e27c8031003e 0x9b4166815d01b1 0x7f4162813103be 0x314096827903c2)) (q (w 0x36200fc223003e 0x1a9412282cd0262 0x9340f3819f0f22 0x7c40f6815d14b6) (w 0x109413484970286 0x7e111801f01ce 0xcfc040810d004d 0x9b406e80e303ca))) (q (q (w 0x21a06cc223058a 0x38c126833f0186 0x21e06c876901ba 0x374304824b006d) (w 0x7c043867701c6 0x19bc1c88936810f 0x91c33881310506 0x934143866d0c12)) (q (w 0x2b406180c5017e 0x19cc24b81ed14b6 0x19dc00a81af0492 0x232062c087003e) (w 0x1440bc88bf0b4e 0x2fc061833f0096 0x9c40f6824d048e 0x88c0d78249092e)))) (q (q (q (w 0x1c32025c0c5010e 0x296c12681e7053e 0x1460f886b3058a 0x1854430879d03b5) (w 0xb1452d824d050e 0x1f41cb858503e2 0x12c3598051000a 0x88c00f8087018a)) (q (w 0x24c2678244803f 0x45c2148a6500f2 0x296c071800d051e 0x3603e82bf001e) (w 0x341a088a700f5 0x1f407180050446 0x285416b816c801b 0x1fec0a886330a62))) (q (q (w 0x18fc32387930cd6 0xe1434b84fb0976 0x24a025c6930d0e 0x12c00681c3039e) (w 0x197c34e869100fa 0x296c0da82af049e 0x88c4548009001e 0xda006c01f01c6)) (q (w 0x1a6412488c50986 0x7c400f80e3001a 0x39c0f8400d81c6 0x3e00f869b05ca) (w 0x4c40aa81390d1d 0x97c0d08245015a 0x190434d867f0446 0xb14052868b09fe))))) (q (q (q (q (w 0x722025c67f14b6 0x12c08582e504fa 0x3400f8223001e 0xdc261809c801b) (w 0x3c4ec8036801f 0x3600f800d0d32 0x71414781e9011d 0x1094041806f022e)) (q (w 0x101c1fc8a650716 0x39c33f8a5b057e 0x14fc2fb400f85ca 0x1a6c17280e7001e) (w 0x3e00682290cbe 0x98c08b401f8816 0x1014007404b8236 0x1be464829480a3))) (q (q (w 0x24c1b181c104e5 0x414081810107c6 0x20c1c5804b088a 0x3c11480110852) (w 0x7c004854f0ed2 0x19e4028800d026a 0x100c35a4009803e 0x3e02c8848801b)) (q (w 0x64200fc05903ad 0x15240f1404b8692 0x4e009818080a3 0x7203cc4310161) (w 0xb74051401d816e 0x20e10682cc80f7 0xb32043c1490599 0x122c166408d891e)))) (q (q (q (w 0x28e13d82cc813b 0xb32052c20b0599 0x1ac166406d80da 0x2c60a682cc80d7) (w 0xb3205bc2290599 0x5f416640bf82ee 0x3660bd82cc818b 0xb3206ec14b0599)) (q (w 0xa416640e382f2 0x4060ce82cc8053 0x1242081c189030d 0x62411641058312) (w 0x33e0c480ce821b 0x140208dc14f08c5 0x22c3384125831e 0x1094070408b8d1e))) (q (q (w 0x49e035806d0bbe 0xe2c21d89b914a1 0x49c04b838d0257 0x20c03a804d07ae) (w 0x1a6c073842506c6 0xea407c86b70de6 0x29c2093c67908d2 0x1e9c325856b003a)) (q (w 0x7632488130c82 0xa7448785810c55 0x49c3bd8217031e 0x16e41178755022a) (w 0x140400e864b0ad6 0x49e0b98226803b 0x1cc041806d012d 0xb8c08e808900e7))))))))) (q (q (q (q (q (q (q (q (w 0xdec08684430646 0x15140d183d30f22 0x13d4115891f10f6 0x9d414882db09e6) (w 0x5412786b70f42 0x1ba044c2c90a52 0x9bc14b810d0002 0x1e440d2830b09de)) (q (w 0xedc00a8763049e 0x604480d90592 0x21ec53382090e29 0x574164800109da) (w 0x543b1808901b2 0x1be03e81028003 0x226057821b0475 0x116020804501e5))) (q (q (w 0x1e4c49188e70ff5 0x82415681928207 0x3dc242833e825b 0x3d608c811d01ea) (w 0x1eca07bc3890c49 0x21a2011c0250046 0x241a012c0d9013a 0x5943fb411980d6)) (q (w 0x18fc30c864b0b72 0x4e627288d2826b 0x502042c08503a1 0x186407983ad0272) (w 0x190431f857d0f4e 0x4e603485010c96 0x4f621189690dc5 0x49639181250e7d)))) (q (q (q (w 0x1ba0a4c78b137d 0x374230406f8102 0x21c12240dd895e 0x38c07481428297) (w 0x8fc0a540e3816e 0xa8417640e9816e 0x1da428b826101d2 0x2dc13f40e9816e)) (q (w 0x2ec01183b08287 0x19043d3864b0ad6 0x2c4110402389fa 0x9540b9833f042a) (w 0x2ee13480cb01ca 0x13b44bb891507a1 0x1bca0a5c5410a86 0xc3c0a041438286))) (q (q (w 0x102c00e822f062a 0x140c32084950f4e 0x1d2200bca21002e 0x5e5108017119a) (w 0x45411980670b15 0x114420587550046 0x76281864b0ad6 0x243c00e840b0249)) (q (w 0x140c32585b9042e 0x63c0118144803b 0x1a4c3de8661022a 0x16e4487801d0526) (w 0x140c325856b042e 0x3e200bc017146e 0x3a4459401d8072 0x3a60a180678a92))))) (q (q (q (q (w 0x149c04980270375 0xb5412f865f03f6 0xabc26681f506ea 0x18dc35786db0816) (w 0x4963b485490a2e 0x47401380e5067d 0xcfa013c081014a 0x1d404180731042)) (q (w 0x1e453580270536 0x9e211876904d2 0x2a03cc2af0d36 0xf5c0b8812b023e) (w 0x1a5439f84b10176 0x1d402681d50946 0x9c161808703b2 0x1e416a81fb0d36))) (q (q (w 0x1da407481250cf2 0x192c2dc85c50846 0x3a628186410eee 0x263c09881270d35) (w 0x2dc150873f0892 0x19e03386f301c6 0x128c34a80510409 0x1da42a485170a4e)) (q (w 0x1e603c8678816f 0x26fc0b984f50441 0x1d4041804d0232 0x1da401380bb0586) (w 0x19e401382c3010e 0xa642dc876900f2 0x2dc34d85030c96 0x1ddc074829900ce)))) (q (q (q (w 0x7451b85030c82 0x1fc0054017802e 0x9e410809500ee 0x19e1c6838b0015) (w 0x7cc4df4027804e 0x108c32b811d09da 0x60c036810e80ef 0x1fe19683ae80f3)) (q (w 0x5c04ac2310e45 0x2de17b89b6802f 0x2a042c5490109 0x206404840bb8822) (w 0x140c32087a70046 0x7742348a210172 0x38e20586968123 0x24400b40e98ebe))) (q (q (w 0x607380008123 0x24400b8423119a 0x3e421381d08123 0x25a048c0170122) (w 0x26ea08cc0750106 0xc8c062806b01ca 0xa9448f829a818b 0x1cc385411f83ce)) (q (w 0x1c40368455011e 0x3140b9833f00f2 0x19e41fd801314d6 0x24404284230d36) (w 0x5a039c769002e 0x1cc07c80d70152 0x5c3918231002f 0x20405281f8802f)))))) (q (q (q (q (q (w 0x1ce26380bf0596 0x47416d806f0395 0x1be07381b10192 0x1ba03cc0b30e0d) (w 0x288400b84230592 0xabc065807680df 0x16e403789ed0fae 0x28dc00b85010c96)) (q (w 0x42c20580f88103 0x18da040c081011f 0x16b2048c549017a 0x4543078799019a) (w 0x21404040a98412 0x2cc00086f28167 0x2a2000c4230102 0x1d5441482a70266))) (q (q (w 0x93c0ee82170166 0x192c2b5859b0afa 0x600b800109fa 0x1d7a054c6f903fd) (w 0x60408001010a 0x600080d70319 0x108c262831d0291 0x114c08f833e8103)) (q (w 0x2ce13480cb01ca 0x10fc008831d07ad 0x20400840bd8846 0x20605980bd0023) (w 0x264c1048a070262 0x166c2be842309f2 0x403785030c96 0x2ce00b80690ed2)))) (q (q (q (w 0x1bc05980e701f9 0x1d42037c6850002 0x88c104860f02ba 0x140c325859b00de) (w 0x1d22037c001002e 0x166c20582090e86 0x5c03784fd0c96 0x8243a186908167)) (q (w 0x1bc27e864b0b36 0x652059c0b3002e 0x4c405682d700fe 0x15140ed81fd0972) (w 0x166c27684f5071e 0x18cc32087a70c96 0xca03fc2090c8e 0x1b94243403382e6))) (q (q (w 0x1fc0ed85390262 0x824325859b09ea 0x114c19180cb137e 0x108c133822702e6) (w 0x281c09880690afa 0x1fe104864b0b36 0x9442a284530549 0x93450e84c7055e)) (q (w 0x281c098807f0532 0x43b480690c1e 0x166c2be85c50846 0x2cc03784fd0c96) (w 0x26fa03fc0170412 0x114c19180cb05fa 0x289205ec22702e6 0xa641268a1d098e))))) (q (q (q (q (w 0x281c03f8131017a 0x43b4820900d2 0x166c2be85c50846 0x264c05984fd0c96) (w 0x13e400b806f049e 0x1fe11287de80df 0x2cc03780850d35 0x216000800880df)) (q (w 0x9641b480ed0271 0x183c169813504a6 0x192c2cd85b902ca 0x2ce3a6874509fa) (w 0x42040c4230101 0x9a419f80e5087e 0x272401580968023 0x440af402b80e2))) (q (q (w 0x4c450381fb0056 0x15f403486750102 0xfec27c89930b36 0x13f432587690d2e) (w 0x21437880010166 0xb5a000c06f002e 0x1a41c3833306d2 0x6000801c8023)) (q (w 0x600087230462 0x5e03280211361 0xcfa00ec06308d5 0x3ea010c06b00da) (w 0x4f420d837b118e 0xae00083db073a 0x434d83fd02bd 0x101400040638ed2)))) (q (q (q (w 0x10340e8806280cb 0x4015839d07b6 0x18e37c88568057 0x14c2015c4370055) (w 0xcca02fc52b00be 0x14d200ec32f003a 0xaf415b805305b2 0xb0c07a40538b72)) (q (w 0x1ae3b4807100ea 0x51a036c08d0a15 0x56c081406f820a 0x2a040c2b70f06) (w 0x3840104085895a 0xd8c0418119009a 0x2944de404d8ed2 0x2961798664812f))) (q (q (w 0x1fa2059c30f0831 0x21205ec3950726 0x1da40d94085863a 0x3863b482a28193) (w 0x1272073c7690499 0x1da414d40fd8ed2 0x1463b480508207 0xb0a085c76906c5)) (q (w 0x1da407a411d8ed2 0x38435c80c881eb 0x1fd41d840e1812e 0xeb405e8816823f) (w 0x15dc2bc87a70bb2 0x7205ec069023e 0xe4c18a88d30bb6 0xeb404f814109ca))))))) (q (q (q (q (q (q (w 0x27e1ef8668803b 0x51a08fc11d01e9 0x5451b408d811a 0x49e40c8230824b) (w 0x814093840b13bd 0x1112040c0810bd6 0x153433d842500ce 0x4944598081014e)) (q (w 0x246a040c403011a 0x19a404f80810146 0x19a400a80e30122 0x2063348037013e) (w 0x1e641b087a70039 0xb5c05e81d10c5e 0x15341188425115e 0x7609284bb092a))) (q (q (w 0x19a400e80b90461 0x27c04080e30bda 0x33a00ec669006e 0x152c0a5881505f6) (w 0x20400e80150846 0x120200ec669013e 0x20622680d9013a 0x19a400e8039006d)) (q (w 0x167c0d38062803b 0x1a12031c24f03ba 0x206348868f0102 0x15f403080450665) (w 0x11632488130c96 0x29402280790005 0x192440986410f4e 0xe05c801d09f6)))) (q (q (q (w 0x2dc4e083870501 0x18c01f894502de 0x8c0e982d1053a 0x15f42dc82170ef6) (w 0x18cc32087770f4e 0x15ac08a80b90c8e 0xfe00e84fb0c96 0x22ca022c0b90761)) (q (w 0x128c1634061807e 0x12e4226809d09ae 0xb1a031c0810d1e 0x113404e8025010a) (w 0x19043d3864b0ad6 0x42c0338118804b 0x10941ff80250ce2 0x15ac178806300f3))) (q (q (w 0x18cc32087a70c96 0x28dc00e84fb0c8e 0xe3c185834680c7 0x17403183af065e) (w 0x192c2be800313de 0x192440986410f4e 0xfc05c801d09f6 0x12e402f400380c2)) (q (w 0x192c2b5869d0102 0x8202ec63f0f26 0x1e401286710116 0x28dc05c805d07fe) (w 0xe1c1c482411032 0x2e401f80610006 0x13ec32087a70462 0x6a445e4003803a))))) (q (q (q (q (w 0x113404e80d90216 0xfc21288c90de6 0x1c8c34d8679008a 0x19043d380030e92) (w 0xe094801d09f6 0x1e9c001896b1091 0x63400e84fb0c82 0x1e6402182348007)) (q (w 0x1e9c2be82310172 0x166c30784950c82 0x7427d864b0412 0x25d40668052804b) (w 0x94001403f8b72 0xc740254025892a 0x10943798a050646 0x4dc0ae803f0d36))) (q (q (w 0x8240868a070c1e 0x943b387490e62 0x13e424a8003129e 0x7427d864b0b36) (w 0xe2401789228007 0x73415c853d070e 0x8f2012c63f0f26 0x2ca017c1b7037a)) (q (w 0xadc4af87fb0a26 0x11ba01fc4bb0f26 0x1e22021c46d0582 0x139c26f865505a2) (w 0x16842e5803f0086 0x192c2b58a1500be 0x12ec31f87930c32 0xfe00e84fb004a)))) (q (q (q (w 0x3b44ba82310529 0x192c2dc803f0172 0x25201fc01d09f6 0xca4094802f0172) (w 0x18cc325856b007e 0x12ec00e84fb0c8e 0x13ec31f86190ca2 0xba01fc003003a)) (q (w 0x100c392402f8652 0xb4438840438172 0x63c4a581d3006a 0x13411886f50046) (w 0x16e421283ff0eb6 0x13ec325856b0afa 0x10c389801d08d2 0x1ccc3b3867b0d3a))) (q (q (w 0x11ca011c003007e 0xba01ac31502ce 0xe24255402f8976 0x22410482d71172) (w 0x168c2af862701b6 0xbc31d82850b42 0x192c2b5857d01e6 0x1a432386330f26)) (q (w 0x186425d803501de 0x13ec4a780250c7e 0xfcc503402f803a 0x2bc2ae8209142a) (w 0x166c012802f016a 0xd44a787930c96 0x13ec31f86190976 0x8c0018159003a)))))) (q (q (q (q (q (w 0x10143464003892a 0x74011c0010056 0x3ec07c40038006 0x3a40018239076e) (w 0xe2400d86068007 0xd9447683cf0832 0x192440986410f4e 0x1ba401586f48037)) (q (w 0x1d9c0158730803b 0x3600686f2804b 0xae34e802b0d19 0x422017c0010e49) (w 0xeec3fd40358002 0xc03f403f8ee2 0x11c10940438192 0x1c4412c84bf03ee))) (q (q (w 0x6144bc83bf0eea 0x16e42e280d5056e 0x191c319863f0efe 0x15f4104859b002e) (w 0xaa00bc5030c96 0xf941e74045880a 0xc004404b8712 0xc01483008013)) (q (w 0x14e01b8762809b 0x176001802900d9 0x54202fc4bb0431 0x632030c2b702ca) (w 0xc0ec406380b2 0x1e600181da80db 0x7f203fc00303cd 0xc11040818006)))) (q (q (q (w 0x2260018226810b 0x31a045c0030181 0xc112408d8006 0x27e00181548123) (w 0x8da051c00302ad 0xc07340a78006 0x2ce0018268815f 0x9da05ac00304d5)) (q (w 0xc14440b78006 0x2f600181028173 0x41a028c00300a1 0xc00940c18006) (w 0x31e00181728027 0x46a061c0030185 0xc01440cd8006 0x33e001814e8053))) (q (q (w 0x21a058c0030161 0xc01940878006 0xce205802a8007 0x13206cc36b0e5d) (w 0x13d44b740db87be 0x38e0448079018e 0x144c1038a3101ed 0x16f431682d709b2)) (q (w 0x18425d83f100be 0xeaa030c209056e 0xc3c0b4857305d6 0x1fec0a884e10a26) (w 0x171415b82070f12 0x18cc32087a70c96 0x1e4c25d86e10c8e 0x2762073c4fd0c7e))))) (q (q (q (q (w 0x39c04a40ed8052 0x3a409481dd092a 0x155417c89c681cf 0xf3c20c86010c0e) (w 0x1384289846d06ce 0x1c4449180d109be 0x192c2dc89470a5a 0x1e4c30c86410f4e)) (q (w 0x34625d85030c7e 0x19a2073c0e7146d 0x212073c0e701b6 0x15b2048c0c90122) (w 0x574197800b0096 0x11fc240830b063a 0x2e1db84b9097e 0x81c0c286e11421))) (q (q (w 0x171415b859d0016 0x204c31f87930c96 0x125432386330c92 0xba425181dd09f6) (w 0x11841ab83070032 0x3340748129019e 0x2e073844d013a 0xc7405f804305bd)) (q (w 0x66234847f0902 0x10e05b80bf0121 0x10c45e81eb0201 0x2c3b180dd0032) (w 0xc1c016860d01b6 0x4a4067846106ae 0x113404e80cd0a52 0xb84516400b81ce)))) (q (q (q (w 0x59425d805f025a 0x3a451b8019856e 0x3fc040402d8016 0x13d408b81230126) (w 0x19c4b7807d01ca 0xe21283ff0006 0x58c09880b50281 0x2543078a070022)) (q (w 0x18cc50e84950532 0x16e42cd87a71026 0x190432486470b8a 0xadc09485030c96) (w 0x4600580e90412 0x264c05380030ced 0x1a6400a800b0a52 0xb400a801100a6))) (q (q (w 0x2e094808f0007 0x4a4005805b01f1 0x153407c400b8006 0xc094800b00ba) (w 0x3e403081108023 0x2c00a81dd08a2 0x4a407480030022 0x2e01787208007)) (q (w 0x4639780010e65 0xc015840b0049 0x46404b80bc805b 0xbe010806700d6) (w 0x21e405e810f02fd 0x84033802f0232 0x19dc1fd80b30846 0xc017c7650e5e)))))))) (q (q (q (q (q (q (w 0xb60168699005a 0x4a400180590015 0x10fc026402d805a 0x47a016c02d00ba) (w 0x92021c09f0146 0x4c43a580e3014e 0xac4c9875313ee 0x192c2cd83b70412)) (q (w 0x1094012c06909fa 0x3a409480030002 0x217412c404b805a 0x16443c185930f4e) (w 0x1360b282090c1e 0x21e412b82150171 0x13415780770196 0x16443c186190372))) (q (q (w 0x2c4c982090c1e 0x3a400187650846 0x12c3a381650252 0x13bc05c404d805a) (w 0x1b4165891f01ea 0x10c071405d815e 0x247c05e404380ba 0x21e405c807f09de)) (q (w 0xb402689930086 0xc02587650846 0x1d1a021c04b0d32 0xc094803501b2) (w 0x3f2025c043005a 0x26418380270f5e 0x15c02a80490d06 0x71c075804f000a)))) (q (q (q (w 0x1024009844d0252 0x2b441340058856 0x1b403c8089042a 0x14157811d013e) (w 0xb44c986990062 0x12c005872f01aa 0x4a402180350eca 0x1a740cb80058006)) (q (w 0x14401b40038006 0x2451080050006 0x22c046833e8007 0xbdc2528610800b) (w 0x251c0548a308027 0x9e25f86e10a62 0x9c29684df0275 0x18fc3c986410eee))) (q (q (w 0x12fc27e86470c66 0x1cf4089873e804f 0xc06f402d8006 0x141fb83088063) (w 0xe74212896f081a 0x173a002c00307b6 0x23840c9855502ca 0x3a201ac24f03ba)) (q (w 0xc37587350032 0xec20483048033 0x314063833f0162 0x34405987490042) (w 0x19e434d8405012a 0xee00180e9056e 0x100c04a80d1146d 0x10e07482b7092a))))) (q (q (q (q (w 0xeac476801b00f5 0x1e9c0df83b10026 0x1e4c24a86410eee 0x4e17880e90c7e) (w 0x10407889cd04b1 0x204c0528835066a 0x192c2dc87110c92 0x257a00dc2f109fa)) (q (w 0x6c26984d5105a 0xbc400982d50402 0x10c2348005012a 0x77415b87110076) (w 0x1ddc32585b90b8a 0x18fc3c984950c82 0x2884074803109fa 0xa5c0b180348037))) (q (q (w 0x9c46480690c1e 0x1c4434d84050e46 0x13f432585b90b36 0x8240ee87550e7e) (w 0xc15b80e90036 0x1a3c50480e2804f 0x166c50e80ab0532 0x64281864b0b8a)) (q (w 0x6600180e90412 0x1c4420180130129 0x192c2e285b9143a 0xadc013801909fa) (w 0x6c4c980e903ba 0x283c01e80d28027 0x103c05680c70dce 0x287414c80890d0a)))) (q (q (q (w 0x6600186eb1326 0xe6c289809b09d5 0x11240c581610926 0x192c2be864101d2) (w 0x1417386e6804f 0xacc01386ed0672 0x80c09880190572 0x1a43e88a070c1e)) (q (w 0x1ddc409863311c2 0x191c2e2859b0f4e 0x13f432586410c92 0x4c24a86eb0de6) (w 0x774074801b0412 0x4e00486690006 0x5401b806f01d9 0x634009800307be))) (q (q (w 0xadc01f863e8027 0x12ec00984fd030a 0x24006401981d2 0x4c1db80190037) (w 0x3a425f89d68033 0x124c09f40278026 0x139c10e81a7139a 0x25cc12c80470982)) (q (w 0x3543ba83bf030a 0x1ddc00c801f001e 0x16e410f877f0c82 0x18fc3c980270c96) (w 0xedc01680e909fa 0x5c15b84f90026 0x3a4009801f001e 0x3e00983b70036)))))) (q (q (q (q (w 0x14a009c2390025 0x114007c013001e 0xedc0b5800c8027 0x1924409863f0026) (w 0x1d9a006c00f09fa 0x2c00080590066 0x24334800f001a 0x1ccc002800a801b)) (q (w 0x16007800d0e96 0x2cc19f80c50cf5 0x1ccc006874b0056 0x28405d4013801e) (w 0x6d4070401787fe 0xb9c0388021034e 0x95c33d82b50562 0x13d400b80cb04aa))) (q (q (w 0x29c0618085042a 0x4c00380b10056 0x1ccc006874b000a 0x192c32488130b72) (w 0x3c3a0875909fe 0x1bd400787670006 0x11ec0054005801e 0x1600280d7001e)) (q (w 0x1400080650485 0x1a64007802f000b 0x140974007800a 0x20c03a82f48027) (w 0x2f40578409010e 0x1d1c3b2867700e6 0x4c34c83b700b6 0xc0028007001a)))) (w 0x1562002c009001e 0x1401487b5001e 0xf 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114497145),(1,229),(2,2031656),(3,14294876200),(4,183),(5,136353669955668),(7,127),(8,1117010369560166486),(10,2040039),(14,819724409534857270),(17,17113751638),(18,42208019453463148499656504366934188073),(27,2064633),(28,2072790),(49,1753173),(96,136904768684215),(107,8120885333),(118,139104932782120),(125,2064597),(130,128108541542441),(144,14363033684),(148,213),(151,16644743288),(163,139104932921560),(198,1753174),(205,2040021),(481,140204444549335),(573,17047396478),(820,2031736),(1001,9371981886633818906665),(1219,140754200363221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x1c39180ed0071 0x3b401b4007800a 0x16003800500c6 0x542a58105130d) (w 0x11ea003c0050006 0x8c097400d801e 0xe407d400d801a 0x3c005800d076e)) (q (w 0x6341ef81468017 0xf0c0c6400d806e 0x2c00a81050e4a 0x66c0078003000a) (w 0x30437a40138016 0x41400383e10fa6 0xc002800f002a 0x2c00983b70242))) (q (q (w 0x10940128760800f 0x1d9406b8011003a 0x4a40028007001e 0x433440098012) (w 0x32000c1290012 0x400a83b7020a 0x1c03180050006 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h62 h64 h79 h100 h110 h112 h120 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752834 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1191 32),(R u112 (R u110 Z2366 110) 112),Z3752⟩,⟨(R u79 Z334 79),(R (R Z1445 u76 76) u96 96),(R Z2642 u123 123),(R Z3943 u14 14)⟩,⟨(R u110 Z704 110),Z1757,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4089⟩,⟨Z981,(R u101 Z2000 101),Z3491,Z981⟩⟩,⟨⟨(R u1 Z43 1),Z1256,(R u112 Z2413 112),Z3791⟩,⟨(R u65 Z434 65),Z1533,(R u101 (R u85 Z2746 85) 101),Z3986⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R u121 Z3150 121),Z4121⟩,⟨Z1040,(R u121 Z2102 121),Z3524,Z1040⟩⟩,⟨⟨(R u1 Z92 1),Z1326,(R u112 (R u110 Z2475 110) 112),Z3859⟩,⟨Z495,Z1592,Z2815,Z4024⟩,⟨Z903,(R u101 Z1891 101),(R Z3260 u123 123),Z4147⟩,⟨(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3616,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1372,(R Z2589 u122 122),(R Z3899 u8 8)⟩,⟨Z554,(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),Z4049⟩,⟨Z943,Z1958,Z3327,(R Z4164 u120 120)⟩,⟨(R u21 Z1142 21),(R u112 Z2261 112),Z3663,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1200 32),(R u112 (R u110 Z2370 110) 112),Z3763⟩,⟨(R Z349 u69 69),(R u85 Z1475 85),Z2675,(R Z3948 u14 14)⟩,⟨(R u110 Z715 110),(R Z1761 u100 100),(R (R Z3099 u122 122) u123 123),(R Z4096 u120 120)⟩,⟨Z989,(R u36 Z2023 36),Z3500,Z989⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1274 121),(R u112 (R u79 Z2417 79) 112),Z3823⟩,⟨(R u65 Z450 65),Z1545,Z2769,Z3998⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1822 36),Z3211,Z4126⟩,⟨(R u85 Z1060 85),Z2117,Z3563,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1338 u122 122),(R u57 Z2490 57),Z3863⟩,⟨(R Z507 u76 76),(R u79 Z1598 79),Z2851,(R Z4032 u62 62)⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R u112 Z3293 112),(R Z4152 u62 62)⟩,⟨(R u85 Z1107 85),Z2201,Z3632,(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1381,Z2594,(R Z3904 u8 8)⟩,⟨Z558,Z1712,(R u57 Z2928 57),Z4055⟩,⟨Z954,(R u37 Z1970 37),Z3337,Z954⟩,⟨(R u85 Z1158 85),(R u37 Z2290 37),Z3680,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1233 u96 96) u120 120),(R u110 Z2375 110),Z3776⟩,⟨Z402,(R u85 Z1488 85),(R (R Z2696 u100 100) u120 120),(R Z3954 u14 14)⟩,⟨(R u79 Z764 79),(R u36 Z1773 36),(R Z3104 u122 122),(R Z4100 u62 62)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2067 57),Z3508,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z67 65),Z1293,(R u79 Z2424 79),Z3828⟩,⟨(R u12 Z463 12),(R u32 Z1554 32),Z2798,(R Z4010 u120 120)⟩,⟨Z883,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z3236 u59 59) u64 64),(R Z4131 u62 62)⟩,⟨(R u85 Z1069 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3570,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1358,Z2541,Z3875⟩,⟨(R u12 Z520 12),(R u32 (R u16 Z1609 16) 32),Z2862,Z4039⟩,⟨Z925,(R u110 (R u101 Z1933 101) 110),Z3317,Z4156⟩,⟨(R u85 Z1111 85),(R Z2217 u123 123),Z3651,(R u85 Z1111 85)⟩⟩,⟨⟨Z284,(R Z1391 u123 123),(R (R Z2618 u52 52) u59 59),(R Z3910 u8 8)⟩,⟨(R u16 (R u12 Z570 12) 16),(R u36 Z1726 36),(R u121 Z2942 121),(R Z4061 u120 120)⟩,⟨Z960,Z1983,Z3427,Z960⟩,⟨(R u85 Z1168 85),(R u101 Z2316 101),Z3713,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1242 57),(R (R Z2404 u15 15) u48 48),Z3784⟩,⟨Z406,Z1500,(R u37 (R u21 Z2720 21) 37),(R Z3958 u14 14)⟩,⟨(R (R u79 Z773 79) u80 80),Z1785,(R u121 Z3137 121),Z4116⟩,⟨Z1036,(R u57 Z2080 57),Z3514,Z1036⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1311 u28 28) u58 58),(R u79 Z2428 79),Z3833⟩,⟨(R u12 Z475 12),(R u32 Z1562 32),Z2806,Z4016⟩,⟨Z898,(R u37 Z1885 37),Z3246,Z4143⟩,⟨(R u21 Z1078 21),Z2181,Z3579,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1366 u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3883⟩,⟨Z532,(R u37 (R u1 Z1666 1) 37),(R (R Z2881 u52 52) u64 64),Z4044⟩,⟨Z930,(R u101 Z1938 101),Z3322,Z4160⟩,⟨(R u21 Z1130 21),(R Z2222 u123 123),Z3656,(R u21 Z1130 21)⟩⟩,⟨⟨Z289,Z1424,Z2630,(R (R Z3916 u8 8) u62 62)⟩,⟨(R u79 Z648 79),Z1730,Z3052,Z4082⟩,⟨Z970,(R u101 Z1995 101),Z3436,Z970⟩,⟨Z1180,(R u112 (R u110 Z2358 110) 112),Z3719,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1193 32),(R u112 (R u110 Z2367 110) 112),Z3755⟩,⟨(R u79 Z335 79),(R (R Z1446 u76 76) u96 96),(R Z2644 u123 123),(R Z3944 u14 14)⟩,⟨(R u110 Z706 110),Z1758,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4090⟩,⟨Z982,Z2009,Z3495,Z982⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1265 121),(R u112 Z2414 112),Z3792⟩,⟨(R u65 Z437 65),Z1536,Z2753,Z3991⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,Z3155,(R Z4122 u62 62)⟩,⟨Z1041,(R u121 Z2106 121),Z3525,Z1041⟩⟩,⟨⟨(R u1 Z102 1),Z1328,(R u112 Z2478 112),Z3860⟩,⟨Z502,(R u79 Z1595 79),Z2829,Z4028⟩,⟨Z904,(R u101 Z1894 101),(R Z3262 u123 123),Z4148⟩,⟨(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3618,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1373,(R Z2591 u122 122),(R Z3900 u8 8)⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1698 65) 101),(R u57 Z2925 57),Z4051⟩,⟨Z944,(R u37 Z1959 37),Z3328,(R Z4165 u62 62)⟩,⟨Z1154,(R (R Z2273 u76 76) u100 100),Z3665,Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1214,(R u112 (R u110 Z2371 110) 112),Z3773⟩,⟨Z392,(R u85 Z1482 85),Z2677,(R Z3950 u14 14)⟩,⟨(R u110 Z717 110),Z1765,(R (R Z3100 u122 122) u123 123),Z4097⟩,⟨Z990,(R u112 Z2046 112),Z3501,Z990⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1277 121),(R u112 (R u79 Z2418 79) 112),Z3825⟩,⟨Z455,Z1546,(R Z2778 u62 62),Z4002⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1825 36),(R (R Z3232 u59 59) u64 64),Z4128⟩,⟨(R u85 Z1062 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3564,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),Z2511,Z3864⟩,⟨Z512,(R u79 Z1599 79),Z2852,Z4033⟩,⟨Z922,Z1905,(R u112 Z3296 112),Z4153⟩,⟨(R u85 Z1108 85),Z2205,Z3639,(R u85 Z1108 85)⟩⟩,⟨⟨Z173,Z1384,Z2613,(R Z3905 u8 8)⟩,⟨(R Z562 u76 76),(R u36 Z1723 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4057⟩,⟨Z956,(R u37 Z1971 37),Z3339,Z956⟩,⟨(R u85 Z1159 85),(R u110 (R u101 Z2307 101) 110),Z3707,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1234 u96 96) u120 120),Z2382,Z3780⟩,⟨(R Z403 u80 80),(R u85 Z1490 85),(R u37 (R u21 Z2710 21) 37),(R Z3955 u14 14)⟩,⟨(R u79 Z767 79),(R u36 Z1774 36),(R u57 Z3117 57),Z4101⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2070 57),Z3509,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z68 65),Z1296,Z2425,Z3829⟩,⟨Z469,(R u32 Z1557 32),(R Z2800 u120 120),Z4012⟩,⟨Z894,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3239,Z4132⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2152,Z3572,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1363 u28 28) u59 59),Z2548,Z3880⟩,⟨(R u12 Z521 12),(R u32 (R u16 Z1614 16) 32),Z2869,Z4040⟩,⟨Z926,(R u101 Z1934 101),Z3318,Z4157⟩,⟨(R u85 Z1112 85),(R Z2219 u123 123),Z3652,(R u85 Z1112 85)⟩⟩,⟨⟨Z285,(R Z1392 u123 123),(R (R Z2619 u52 52) u59 59),(R Z3911 u8 8)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u36 Z1727 36),(R u121 Z2943 121),(R Z4063 u62 62)⟩,⟨Z962,(R u101 Z1985 101),Z3428,Z962⟩,⟨(R u85 Z1169 85),(R u101 Z2320 101),Z3715,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1245 57),(R (R Z2406 u15 15) u48 48),Z3786⟩,⟨(R u1 Z414 1),(R u32 Z1501 32),(R u101 (R u85 Z2736 85) 101),(R (R Z3959 u14 14) u62 62)⟩,⟨(R (R u79 Z774 79) u80 80),Z1791,(R u121 Z3138 121),Z4117⟩,⟨Z1037,(R u57 Z2083 57),Z3515,Z1037⟩⟩,⟨⟨Z87,(R (R Z1312 u28 28) u58 58),(R u112 Z2466 112),Z3835⟩,⟨Z479,Z1566,Z2811,Z4018⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),Z3252,(R Z4144 u120 120)⟩,⟨(R u21 Z1081 21),Z2188,Z3613,(R u21 Z1081 21)⟩⟩,⟨⟨Z139,(R Z1367 u59 59),(R (R Z2565 u52 52) u58 58),Z3884⟩,⟨(R Z538 u15 15),(R u37 (R u1 Z1672 1) 37),(R (R Z2884 u52 52) u64 64),(R Z4046 u120 120)⟩,⟨Z932,(R u110 (R u101 Z1939 101) 110),Z3323,Z4161⟩,⟨(R u21 Z1131 21),(R u112 Z2250 112),Z3658,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1429,Z2636,(R Z3917 u8 8)⟩,⟨Z650,Z1732,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4083⟩,⟨Z971,(R u101 Z1996 101),Z3437,Z971⟩,⟨Z1182,(R u112 (R u110 Z2359 110) 112),Z3721,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1195,(R u112 (R u110 Z2368 110) 112),Z3756⟩,⟨(R u79 Z343 79),(R u21 Z1449 21),(R Z2645 u123 123),(R Z3945 u14 14)⟩,⟨(R u110 Z707 110),(R Z1759 u100 100),Z3096,Z4092⟩,⟨Z983,Z2011,Z3496,Z983⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1268 121),(R u112 (R u79 Z2415 79) 112),Z3816⟩,⟨(R u65 Z441 65),Z1543,Z2765,Z3992⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1813 u100 100),Z3193,Z4123⟩,⟨(R u21 Z1044 21),(R u121 Z2109 121),Z3543,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1336 u122 122),(R u112 (R Z2486 u80 80) 112),Z3861⟩,⟨Z504,(R u79 Z1596 79),Z2849,(R Z4030 u120 120)⟩,⟨Z906,(R u101 Z1895 101),(R Z3263 u123 123),(R Z4150 u120 120)⟩,⟨(R u85 Z1105 85),Z2197,Z3619,(R u85 Z1105 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1375,(R Z2592 u122 122),(R Z3901 u8 8)⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1703 65) 101),(R u57 Z2926 57),Z4052⟩,⟨Z945,(R u37 Z1960 37),Z3331,Z4166⟩,⟨(R u85 Z1156 85),Z2276,Z3668,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1220,(R u110 Z2373 110),Z3774⟩,⟨(R Z400 u80 80),(R u85 Z1484 85),Z2682,(R Z3951 u14 14)⟩,⟨(R Z718 u80 80),(R u36 Z1770 36),(R (R Z3101 u122 122) u123 123),Z4098⟩,⟨Z992,(R u112 Z2052 112),Z3505,Z992⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1280 121),Z2420,Z3826⟩,⟨Z459,(R Z1550 u96 96),Z2796,Z4004⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),(R (R Z3233 u59 59) u64 64),(R Z4129 u120 120)⟩,⟨(R u85 Z1066 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3568,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1340 u122 122),(R u121 Z2516 121),Z3866⟩,⟨(R u12 Z515 12),(R Z1601 u96 96),(R Z2855 u120 120),Z4034⟩,⟨Z923,(R u37 Z1906 37),(R u112 Z3302 112),(R Z4154 u120 120)⟩,⟨(R u85 Z1109 85),Z2211,Z3641,(R u85 Z1109 85)⟩⟩,⟨⟨Z179,(R Z1389 u123 123),(R (R Z2615 u52 52) u59 59),(R Z3907 u8 8)⟩,⟨(R u16 (R u12 Z566 12) 16),(R u36 Z1724 36),(R u121 Z2940 121),Z4058⟩,⟨Z957,(R u37 Z1972 37),Z3341,Z957⟩,⟨(R u85 Z1166 85),(R u110 (R u101 Z2310 101) 110),Z3708,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1235,Z2394,Z3782⟩,⟨(R Z404 u80 80),(R u85 Z1493 85),(R u37 (R u21 Z2716 21) 37),(R Z3956 u14 14)⟩,⟨(R u79 Z769 79),(R u36 Z1775 36),(R u57 Z3118 57),Z4102⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2074 57),Z3510,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z69 65),Z1305,(R u79 Z2426 79),Z3830⟩,⟨(R u12 Z473 12),(R u32 Z1558 32),(R Z2802 u120 120),(R Z4013 u62 62)⟩,⟨Z896,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3240,Z4141⟩,⟨Z1076,(R Z2167 u122 122),Z3574,Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1364 u28 28) u59 59),Z2551,Z3881⟩,⟨(R u12 Z522 12),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2875,Z4042⟩,⟨Z927,(R u110 (R u101 Z1936 101) 110),Z3319,(R Z4158 u62 62)⟩,⟨Z1128,(R Z2220 u123 123),Z3653,Z1128⟩⟩,⟨⟨Z287,(R Z1393 u123 123),Z2626,(R (R Z3914 u8 8) u120 120)⟩,⟨(R u79 Z645 79),(R u36 Z1728 36),(R u121 Z2944 121),Z4064⟩,⟨Z967,(R u101 Z1987 101),Z3432,Z967⟩,⟨(R u85 Z1170 85),(R u101 Z2322 101),Z3716,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1248 57),(R u112 Z2409 112),Z3787⟩,⟨(R u1 Z420 1),(R u32 Z1511 32),(R u101 (R u85 Z2742 85) 101),(R Z3960 u14 14)⟩,⟨(R (R u79 Z775 79) u80 80),Z1808,(R u121 Z3143 121),Z4118⟩,⟨Z1038,(R u121 Z2093 121),Z3519,Z1038⟩⟩,⟨⟨Z88,(R (R Z1314 u28 28) u58 58),(R u112 (R u110 Z2472 110) 112),Z3854⟩,⟨(R Z484 u14 14),Z1571,Z2813,Z4020⟩,⟨Z901,(R u101 Z1889 101),(R Z3258 u123 123),Z4145⟩,⟨(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),Z3614,(R u21 Z1083 21)⟩⟩,⟨⟨Z141,Z1368,(R (R Z2567 u52 52) u58 58),Z3886⟩,⟨(R u79 Z550 79),(R u37 (R u1 Z1677 1) 37),(R (R Z2885 u52 52) u64 64),Z4047⟩,⟨Z936,(R u110 (R u101 Z1940 101) 110),Z3325,(R Z4162 u120 120)⟩,⟨(R u21 Z1133 21),Z2252,Z3660,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1435,Z2639,(R Z3941 u14 14)⟩,⟨(R Z669 u69 69),Z1737,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4084⟩,⟨Z972,(R u101 Z1997 101),Z3439,Z972⟩,⟨(R u32 Z1187 32),(R u110 Z2362 110),Z3722,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1197 32),(R u112 (R u110 Z2369 110) 112),Z3757⟩,⟨(R u79 Z346 79),(R u21 Z1452 21),(R Z2646 u123 123),(R Z3947 u14 14)⟩,⟨Z714,(R Z1760 u100 100),Z3097,(R Z4095 u120 120)⟩,⟨Z985,(R u36 Z2017 36),Z3498,Z985⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1271 121),(R u112 Z2416 112),Z3817⟩,⟨(R u65 Z447 65),Z1544,Z2766,Z3996⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1814 u100 100),(R Z3206 u122 122),Z4125⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2112,Z3560,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1337 u122 122),Z2488,Z3862⟩,⟨Z505,Z1597,Z2850,Z4031⟩,⟨Z908,(R u101 Z1898 101),Z3291,Z4151⟩,⟨(R u85 Z1106 85),Z2200,Z3620,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1378,(R Z2593 u122 122),(R Z3902 u8 8)⟩,⟨(R u79 Z557 79),(R u101 (R u65 Z1704 65) 101),(R u57 Z2927 57),Z4054⟩,⟨Z946,(R u37 Z1969 37),Z3333,(R Z4167 u62 62)⟩,⟨(R u85 Z1157 85),(R u37 Z2287 37),Z3670,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1230 u96 96) u120 120),(R u110 Z2374 110),Z3775⟩,⟨(R Z401 u80 80),(R u85 Z1487 85),Z2688,(R Z3953 u14 14)⟩,⟨(R u79 Z761 79),(R u36 Z1771 36),(R (R Z3102 u122 122) u123 123),(R Z4099 u62 62)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2064,Z3506,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z66 65),Z1288,(R u79 Z2421 79),Z3827⟩,⟨(R u12 Z462 12),Z1553,Z2797,Z4008⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z3234 u59 59) u64 64),Z4130⟩,⟨(R u85 Z1068 85),(R (R Z2141 u44 44) u58 58),Z3569,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1341,Z2537,Z3868⟩,⟨(R u12 Z516 12),(R u32 Z1608 32),(R Z2856 u120 120),Z4037⟩,⟨Z924,(R u37 Z1908 37),(R (R Z3312 u96 96) u120 120),(R Z4155 u120 120)⟩,⟨(R u85 Z1110 85),Z2214,Z3644,(R u85 Z1110 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1390 u123 123),(R (R Z2616 u52 52) u59 59),(R Z3908 u8 8)⟩,⟨(R u12 Z567 12),(R u36 Z1725 36),(R u121 Z2941 121),Z4059⟩,⟨Z959,(R u37 Z1974 37),Z3420,Z959⟩,⟨(R u85 Z1167 85),(R u110 (R u101 Z2311 101) 110),Z3712,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1239 57),Z2399,Z3783⟩,⟨(R Z405 u80 80),Z1496,(R u37 (R u21 Z2719 21) 37),(R (R Z3957 u14 14) u120 120)⟩,⟨(R (R u79 Z772 79) u80 80),Z1782,(R u121 Z3132 121),Z4114⟩,⟨Z1020,(R u57 Z2076 57),Z3512,Z1020⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1310 u28 28) u58 58),(R u79 Z2427 79),Z3832⟩,⟨(R u12 Z474 12),(R u32 Z1560 32),(R Z2803 u120 120),(R Z4014 u62 62)⟩,⟨Z897,(R u37 Z1873 37),Z3245,Z4142⟩,⟨(R u21 Z1077 21),Z2170,Z3578,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1365 u28 28) u59 59),(R (R Z2562 u52 52) u58 58),Z3882⟩,⟨Z528,Z1659,(R (R Z2880 u52 52) u64 64),Z4043⟩,⟨Z929,(R u101 Z1937 101),Z3321,(R Z4159 u62 62)⟩,⟨Z1129,(R Z2221 u123 123),Z3654,Z1129⟩⟩,⟨⟨Z288,Z1422,Z2627,(R Z3915 u8 8)⟩,⟨(R u79 Z647 79),Z1729,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4081⟩,⟨Z969,(R u101 Z1988 101),Z3433,Z969⟩,⟨(R u85 Z1171 85),(R u112 (R u110 Z2356 110) 112),Z3718,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1251 57),(R u112 (R u79 Z2412 79) 112),Z3789⟩,⟨(R u1 Z421 1),Z1532,(R u101 (R u85 Z2745 85) 101),Z3984⟩,⟨(R u79 Z776 79),Z1809,(R u121 Z3144 121),(R Z4120 u120 120)⟩,⟨Z1039,(R u121 Z2100 121),Z3521,Z1039⟩⟩,⟨⟨(R u1 Z91 1),Z1325,(R u112 (R u110 Z2473 110) 112),Z3858⟩,⟨Z491,(R u79 Z1591 79),Z2814,Z4023⟩,⟨Z902,(R u101 Z1890 101),(R Z3259 u123 123),(R Z4146 u62 62)⟩,⟨(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3615,(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1369,(R Z2588 u122 122),(R (R Z3896 u8 8) u14 14)⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1678 1) 37),(R u57 Z2923 57),(R Z4048 u62 62)⟩,⟨Z941,(R u101 Z1941 101),Z3326,(R (R Z4163 u62 62) u120 120)⟩,⟨(R u21 Z1140 21),(R u112 Z2255 112),Z3661,(R u21 Z1140 21)⟩⟩,⟨⟨Z333,(R (R Z1441 u76 76) u96 96),(R Z2641 u123 123),(R Z3942 u14 14)⟩,⟨Z702,Z1755,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4088⟩,⟨Z980,(R u101 Z1998 101),Z3488,Z980⟩,⟨Z1189,(R u110 Z2365 110),Z3724,Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
