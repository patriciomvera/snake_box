import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s2731451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136355548954736) (lf 57349) (lf 57349)) (lf 56627600613383) (lf 7449731087) (lf 8523833435)) (node (lf 11342520453) (lf 15906349229) (lf 1794139) (lf 3195179)) (node (lf 117110136348821) (lf 30239925518358) (lf 53332622835744) (lf 13087506460)) (node (lf 14966546575) (lf 125908377247941) (lf 132507057823949) (lf 15772074038))) (node (node (lf 873787397950718084) (lf 8486322024707295297670) (lf 62128917192783) (lf 140754603065534)) (node (lf 113809185431687) (lf 11745419407) (lf 6510321693) (lf 3342661)) (node (lf 14429905047) (lf 16711622825) (lf 59930162520101) (lf 1335363)) (node (lf 1319069) (lf 118211393151111) (lf 140203907735783) (lf 1597547))) (node (node (lf 13221666949) (lf 101716168319113) (lf 132506252353681) (lf 3260675)) (node (lf 7674638256168252850316) (lf 7583703081) (lf 53332690001999) (lf 3342691)) (node (lf 972878685320413320) (lf 4228309039) (lf 128108608413863) (lf 13087604776)) (node (lf 1351717) (lf 1695949) (lf 62129789599792) (lf 17047388286))) (node (node (lf 11208417415) (lf 1532067) (lf 51682885550102) (lf 3277079)) (node (lf 29139004465157) (lf 3557187603) (lf 17114603743) (lf 100065222246416)) (node (lf 414347110381682700) (lf 507936) (lf 1117020816129425576) (lf 123157382692916)) (node (lf 125906229469349) (lf 7315628109) (lf 679987) (lf 126459138850916)))) (node (node (node (lf 548871) (lf 88859811084653856798556166) (lf 16040730831) (lf 999532)) (node (lf 9887797121270329483268) (lf 3288719399) (lf 8255168603) (lf 3326251)) (node (lf 47832446984211) (lf 855785096552431766) (lf 141302345474257) (lf 125354795368476)) (node (lf 855771900466610318) (lf 954875284410613892) (lf 1067481769849749676) (lf 1736771))) (node (node (lf 4630585349) (lf 26940786663433) (lf 53331750395921) (lf 141304358969585)) (node (lf 13892706439) (lf 8781505959783715618958) (lf 123709890977949) (lf 3260747)) (node (lf 12282159239) (lf 12819341499) (lf 55531914428452) (lf 14362632278)) (node (lf 1843361) (lf 1035941177349128326) (lf 140203773452495) (lf 16643981379))) (node (node (lf 1543577607) (lf 6789194545579406164104) (lf 6107619411) (lf 3350935)) (node (lf 1543675923) (lf 97318524493969) (lf 69825364418639) (lf 3211631)) (node (lf 10537361555) (lf 69823216672815) (lf 1071984270166769830) (lf 125355600674856)) (node (lf 55528894308389) (lf 1695939) (lf 141303419314353) (lf 14362173526))) (node (node (lf 1122313) (lf 3288703013) (lf 999917878962077846) (lf 3326235)) (node (lf 14295408787) (lf 29140480991253) (lf 140202699579599) (lf 117657408552976)) (node (lf 103914386137229) (lf 1597507) (lf 909419) (lf 15772057652)) (node (lf 125905692565637) (lf 15906513101) (lf 2039989) (lf 139653278580836)))) (node (node (node (lf 1204357) (lf 100616656707719) (lf 13893165199) (lf 69827243663423)) (node (lf 95118293082253) (lf 3154436111) (lf 14967070875) (lf 3309873)) (node (lf 1237139) (lf 104465886920854) (lf 8302034753247350751392) (lf 131951865233436)) (node (lf 999903581619536014) (lf 6912860231) (lf 62129856897071) (lf 15033172035))) (node (node (lf 4630814725) (lf 26391030841352) (lf 62128917192721) (lf 141304291852528)) (node (lf 44533509398541) (lf 7583703087) (lf 123709890863261) (lf 3293521)) (node (lf 14563860617) (lf 103916399665309) (lf 61029808365607) (lf 1335403)) (node (lf 123705863938193) (lf 4698177544) (lf 9372026984762365821102) (lf 14363033686))) (node (node (lf 4764917767) (lf 8560118009301034123400) (lf 14832804037) (lf 3178765)) (node (lf 3422740499) (lf 132503030833321) (lf 123710025195735) (lf 3342703)) (node (lf 14698111123) (lf 17114325179) (lf 132506789404901) (lf 131952670539816)) (node (lf 55528894275589) (lf 1925339) (lf 9445818464107209818288) (lf 139652339056726))) (node (node (lf 2751537157) (lf 11879686309) (lf 123709622509781) (lf 3227941)) (node (lf 10537312389) (lf 3557064724) (lf 9371954918371161194702) (lf 131951059927056)) (node (lf 8117414157133615939724) (lf 811075) (lf 1958123) (lf 12214362166)) (node (lf 8412490009117514285188) (lf 1695823) (lf 2039929) (lf 136354877866086)))) (node (node (node (lf 1335431) (lf 127005875298439) (lf 8781650092566125265038) (lf 69827176415294)) (node (lf 112711552966797) (lf 4058562945784431820814) (lf 53332555816989) (lf 3350935)) (node (lf 1499287) (lf 136901614297257) (lf 9445746396616225063072) (lf 12080021539)) (node (lf 53328528777233) (lf 56630687948871) (lf 69826438291503) (lf 15435874371))) (node (node (lf 13221568645) (lf 101716705222823) (lf 132505178595473) (lf 3187075)) (node (lf 114908697043081) (lf 3288702993) (lf 995415378645057692) (lf 3211615)) (node (lf 972865490509791368) (lf 103915929829532) (lf 56631426072614) (lf 17046986878)) (node (lf 417827) (lf 630851) (lf 62129856716849) (lf 1736811))) (node (node (lf 11208302727) (lf 1433773) (lf 52232641372183) (lf 3293461)) (node (lf 10403111059) (lf 1080961229026328744) (lf 140202833862871) (lf 85771570872336)) (node (lf 18143888236565) (lf 17114325167) (lf 136904835915945) (lf 12080144436)) (node (lf 99517413531813) (lf 6241787981) (lf 1007699) (lf 15772418144))) (node (node (lf 92918464454791) (lf 12684992677) (lf 15101272277) (lf 3227943)) (node (lf 14295408773) (lf 34638307680295) (lf 53332689952801) (lf 92369446043676)) (node (lf 14966841505) (lf 6778626117) (lf 7584194605) (lf 123157516910646)) (node (lf 30239724216359) (lf 6375989319) (lf 1153058409375531192) (lf 16643981419))))) (node (node (node (node (node (lf 155653) (lf 139654083887216) (lf 155653) (lf 155653)) (lf 56628540203047) (lf 4058707078566841466894) (lf 8523833403)) (node (lf 11342585993) (lf 15906218125) (lf 6376104027) (lf 3244331)) (node (lf 117110136283269) (lf 34088551759894) (lf 53332488618016) (lf 14228357148)) (node (lf 14966841499) (lf 117111747289221) (lf 132507057627309) (lf 131953610063926))) (node (node (lf 1089541) (lf 1384489) (lf 53331750412305) (lf 140754602934462)) (node (lf 11745239183) (lf 12819226767) (lf 6241755165) (lf 3162443)) (node (lf 12282159251) (lf 1116994424628740264) (lf 59930162274341) (lf 1597603)) (node (lf 10805813393) (lf 127008023044231) (lf 132507192058063) (lf 1925315))) (node (node (lf 13221798021) (lf 128105521225897) (lf 1080987069898670284) (lf 3293443)) (node (lf 7674638256168252850312) (lf 62125695639569) (lf 69825498701911) (lf 3178861)) (node (lf 1269787) (lf 8523341879) (lf 131407143297191) (lf 14228455464)) (node (lf 29140078370853) (lf 1679555) (lf 62129655382064) (lf 123159664394326))) (node (node (lf 13355901063) (lf 1925307) (lf 122610110881991) (lf 3293463)) (node (lf 1243008891726479364) (lf 3959873587) (lf 140202699612375) (lf 9664225296)) (node (lf 414348759850450956) (lf 4161142816) (lf 1117024664621465768) (lf 125356405981236)) (node (lf 125905424130181) (lf 7315496973) (lf 67076786634802) (lf 15772450916)))) (node (node (node (lf 548883) (lf 88859811120685952352403462) (lf 14027448463) (lf 999516)) (node (lf 86321394720901) (lf 4228259887) (lf 6376087579) (lf 3178801)) (node (lf 47832446984199) (lf 104465954168998) (lf 123709890896033) (lf 126454307012636)) (node (lf 999887088542466190) (lf 1026932878448541828) (lf 1957999) (lf 1736899))) (node (node (lf 2483134469) (lf 26940786647049) (lf 7584096337) (lf 141304358969569)) (node (lf 13892968591) (lf 1450033) (lf 121510733455517) (lf 3293515)) (node (lf 14429642887) (lf 12685107355) (lf 59380406452260) (lf 15033720928)) (node (lf 15100813457) (lf 5436399685) (lf 140203773452463) (lf 16644595832))) (node (node (lf 2617319431) (lf 8560118009301034123428) (lf 5839151123) (lf 3178761)) (node (lf 1812111379) (lf 132503030849705) (lf 12913153249393756520526) (lf 3244399)) (node (lf 12550643867) (lf 11732696719070832541742) (lf 127558852591782) (lf 126455112319016)) (node (lf 55528088969221) (lf 1794255) (lf 9445818464107210014928) (lf 15772336214))) (node (node (lf 22541129293831) (lf 7315267629) (lf 122060287959190) (lf 3293473)) (node (lf 99516339626131) (lf 3557179428) (lf 14967038159) (lf 123154966773776)) (node (lf 6936696433977169445004) (lf 565315) (lf 876643) (lf 131953475846196)) (node (lf 125906229436549) (lf 13758931085) (lf 1876181) (lf 15435915366)))) (node (node (node (lf 1335429) (lf 127005875314855) (lf 16040845519) (lf 69826438225983)) (node (lf 112710479126669) (lf 7449468967) (lf 122060556427418) (lf 3326257)) (node (lf 12282159251) (lf 101717107974313) (lf 9445746397716005191840) (lf 136349911810076)) (node (lf 999903581216882830) (lf 6912925767) (lf 69826572574799) (lf 15033983072))) (node (node (lf 9463472261) (lf 26391030824968) (lf 101553901350691461298487312) (lf 141304291852512)) (node (lf 114908697059469) (lf 62125695688721) (lf 121510330736797) (lf 3162451)) (node (lf 14563942537) (lf 103915996946589) (lf 61029808136231) (lf 1925283)) (node (lf 15100813457) (lf 5369282568) (lf 1974385) (lf 15034122336))) (node (node (lf 4765048839) (lf 8560118009301034107016) (lf 990910679573102740) (lf 3326221)) (node (lf 3025491222364862709779) (lf 132503030833297) (lf 140202833862875) (lf 3252619)) (node (lf 14698373275) (lf 12819292335) (lf 128108608659625) (lf 136350717116456)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 9445818464106941382832) (lf 125359358771296))) (node (node (lf 2751602697) (lf 12685025453) (lf 14564384981) (lf 3309861)) (node (lf 12147990677) (lf 103916265447589) (lf 1843297) (lf 136349106503696)) (node (lf 8117414155484147122316) (lf 1614019) (lf 1941613) (lf 13087719478)) (node (lf 8412526037914533249156) (lf 5436465223) (lf 17249018073) (lf 139653412798566)))) (node (node (node (lf 1597575) (lf 6715398561535624495238) (lf 1712209) (lf 69826371108926)) (node (lf 918828891648401540) (lf 11879702695) (lf 6241869853) (lf 3178821)) (node (lf 1761431) (lf 16711622839) (lf 6913040483) (lf 12080930868)) (node (lf 6509830173) (lf 56630151012359) (lf 110620845065368920025317422) (lf 15436636262))) (node (node (lf 11074117765) (lf 128104984289447) (lf 132506252353741) (lf 3195139)) (node (lf 114909770817673) (lf 7583703085) (lf 1826911) (lf 3293535)) (node (lf 972878685320429716) (lf 1564735) (lf 60480052314150) (lf 98967321215016)) (node (lf 811043) (lf 745549) (lf 62129722499121) (lf 1925332))) (node (node (lf 13355786375) (lf 1532077) (lf 51682885648454) (lf 3326229)) (node (lf 84672462880915) (lf 1080961229026328720) (lf 15101321431) (lf 10939924496)) (node (lf 51129505521691) (lf 1144019321196298414) (lf 132506789388457) (lf 13087703092)) (node (lf 95119098552453) (lf 7315529805) (lf 1007667) (lf 131956428636256))) (node (node (lf 11342520455) (lf 11611185293) (lf 16711885013) (lf 3309863)) (node (lf 14295670933) (lf 34638307581975) (lf 53332555735073) (lf 98966515908636)) (node (lf 10403111055) (lf 5167947781) (lf 7315693645) (lf 125356540198966)) (node (lf 56628003282983) (lf 7449731143) (lf 1040507) (lf 16644923512))))) (node (node (node (node (node (lf 548869) (lf 139654620758136) (lf 548869) (lf 548869)) (lf 56628540137479) (lf 14027448519) (lf 8255283293)) (node (lf 756683911430455428) (lf 8707709976289488437388) (lf 6241869907) (lf 3260715)) (node (lf 7822230220957683957892) (lf 101717107859607) (lf 123709890961617) (lf 117658213859356)) (node (lf 12819030159) (lf 125907840311429) (lf 130307497500845) (lf 136351656640566))) (node (node (lf 1409359877) (lf 26940786663461) (lf 6510223437) (lf 1153061708313116862)) (node (lf 13892722831) (lf 16040583343) (lf 12839366271999406604316) (lf 3195211)) (node (lf 14429642899) (lf 1531963) (lf 59380406698052) (lf 1736739)) (node (lf 15100813469) (lf 1035945575865442498) (lf 140203907735759) (lf 16107044931))) (node (node (lf 7231862348606289805445) (lf 128104984289417) (lf 1008921229322190992) (lf 3318163)) (node (lf 7674638256168252833928) (lf 7583703057) (lf 69825498701903) (lf 3309933)) (node (lf 1270064574820999186) (lf 8523341871) (lf 130857454854342) (lf 117659019165736)) (node (lf 55528357437477) (lf 1794253) (lf 141303419363537) (lf 125358687682646))) (node (node (lf 13356032135) (lf 1053944579064430754) (lf 122609976533143) (lf 3326231)) (node (lf 10537312403) (lf 3691405331) (lf 14967070935) (lf 13087408144)) (node (lf 103914386186381) (lf 4161142816) (lf 1925227) (lf 126455917625396)) (node (lf 99517413499013) (lf 14027432133) (lf 2040037) (lf 131956697071716)))) (node (node (node (lf 9518817198302440767492) (lf 100617059377319) (lf 14966972615) (lf 884828)) (node (lf 95117487743109) (lf 7449485359) (lf 14967087323) (lf 3211569)) (node (lf 1252030384766599174) (lf 104465954168982) (lf 141302345474209) (lf 10469859356)) (node (lf 999903581619568790) (lf 1630279) (lf 69826572574823) (lf 14362001475))) (node (node (lf 2483200005) (lf 26391030841380) (lf 6510223377) (lf 141304358904033)) (node (lf 927837190414786694) (lf 3288719401) (lf 123709890928845) (lf 3342667)) (node (lf 14429905047) (lf 12819325083) (lf 1062977070777794724) (lf 15302156388)) (node (lf 10805813393) (lf 5436399625) (lf 131407143362735) (lf 17046683715))) (node (node (lf 4764803079) (lf 8560081976655523119240) (lf 12470404365078690807826) (lf 3211529)) (node (lf 5570207763) (lf 132503030849681) (lf 12913288357932669026382) (lf 3285391)) (node (lf 14698127515) (lf 12819325111) (lf 1071984270166769830) (lf 11275165736)) (node (lf 29140078338053) (lf 1925327) (lf 9445818464107210014896) (lf 131955757547606))) (node (node (lf 2751537159) (lf 7315234853) (lf 118761685827734) (lf 3178789)) (node (lf 117108525670547) (lf 3557179412) (lf 17114587351) (lf 125353990062096)) (node (lf 8117288054694580748428) (lf 581699) (lf 1007723) (lf 136351522422836)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 1876149) (lf 15772467302)))) (node (node (node (lf 1597573) (lf 127004935774343) (lf 14966972559) (lf 69827176546398)) (node (lf 112711552868493) (lf 4228243471) (lf 1810525) (lf 3211583)) (node (lf 14429642899) (lf 12416639157) (lf 9445746397716005126304) (lf 139648446742556)) (node (lf 1318945) (lf 5839052807) (lf 69826572574767) (lf 15301640259))) (node (node (lf 10000343173) (lf 97318121824421) (lf 132506252353743) (lf 141303889133792)) (node (lf 114908697059465) (lf 3288703017) (lf 1008927827197329612) (lf 3277139)) (node (lf 14564139145) (lf 103916332548268) (lf 60480052543558) (lf 16107462768)) (node (lf 303139) (lf 5369266184) (lf 62129856946257) (lf 15302557796))) (node (node (lf 9597689991) (lf 483373) (lf 1761367) (lf 3178773)) (node (lf 10134659219) (lf 132503030800529) (lf 15101321435) (lf 3187075)) (node (lf 981886983818403986) (lf 140200551833775) (lf 136905372803303) (lf 139649252048936)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 9445818463007429755056) (lf 126458870415456))) (node (node (lf 9740061023700435124228) (lf 11879686285) (lf 15101272279) (lf 3326245)) (node (lf 14295474325) (lf 846777897163456660) (lf 53332690051153) (lf 139647641436176)) (node (lf 8117414157133615890572) (lf 1630403) (lf 7584194661) (lf 14228570166)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 17249018041) (lf 16107044971)))) (node (node (node (lf 1335443) (lf 8486322024707362447522) (lf 6510223439) (lf 141304358887615)) (node (lf 918828892453707908) (lf 12819243183) (lf 6510321741) (lf 3227973)) (node (lf 12282159239) (lf 12416622761) (lf 106993846205060452603936802) (lf 12215148598)) (node (lf 6509830161) (lf 56630687883271) (lf 110621361578709332567638062) (lf 876611))) (node (node (lf 13221601413) (lf 101716168335497) (lf 123709085556881) (lf 3227907)) (node (lf 6493974569610265067656) (lf 62125695672337) (lf 53332690034775) (lf 3318163)) (node (lf 972878684649324680) (lf 4228341815) (lf 495452590436827174) (lf 100066832859176)) (node (lf 1351843) (lf 647235) (lf 62129789829200) (lf 16107864176))) (node (node (lf 11208351879) (lf 1925293) (lf 51682885648406) (lf 3211543)) (node (lf 1220629) (lf 3691421747) (lf 140202833862863) (lf 92368640737296)) (node (lf 51129505521685) (lf 4228259873) (lf 136905372803241) (lf 14228553780)) (node (lf 125905692598437) (lf 6241755205) (lf 811091) (lf 136354475212896))) (node (node (lf 9731907717) (lf 15906218149) (lf 16711950553) (lf 3326247)) (node (lf 99516339626117) (lf 34088551858214) (lf 53332622934096) (lf 100066027552796)) (node (lf 12819062935) (lf 6778560517) (lf 7315693613) (lf 126456051843126)) (node (lf 30239321546759) (lf 5302181903) (lf 1007707) (lf 17046683755))))) (node (node (node (node (lf 155655) (lf 88858040197222780681601030) (lf 14966989007) (lf 8188166236)) (node (lf 1155085) (lf 1433647) (lf 6376087635) (lf 3309867)) (node (lf 1237015) (lf 105015642742935) (lf 141302345474265) (lf 123155772080156)) (node (lf 14966513807) (lf 125908377182341) (lf 1080994218401956012) (lf 139650191573046))) (node (node (lf 2483101701) (lf 22542605918217) (lf 7583965261) (lf 140203706269886)) (node (lf 11745222791) (lf 16040452239) (lf 123709890978005) (lf 3244363)) (node (lf 118209782145171) (lf 549473243359494170) (lf 59380406698020) (lf 1736867)) (node (lf 1319057) (lf 963883583311200390) (lf 140203907735727) (lf 16107724912))) (node (node (lf 1105927) (lf 128105521160329) (lf 1080978823360118928) (lf 3326211)) (node (lf 1204243) (lf 91882494582086001678942224) (lf 69825364451415) (lf 3342701)) (node (lf 1270064576834265106) (lf 69823216705591) (lf 130857454854310) (lf 123156577386536)) (node (lf 29139809902597) (lf 1925325) (lf 141303419363505) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 1417261) (lf 122060287959238) (lf 3195163)) (node (lf 12147925139) (lf 1482805) (lf 17114587355) (lf 14228258832)) (node (lf 121506572230797) (lf 393248) (lf 893035) (lf 12080472116)) (node (lf 125906229502117) (lf 14832771277) (lf 2040021) (lf 136354743648356)))) (node (node (node (lf 1106053) (lf 127005338443943) (lf 16040714439) (lf 2089087)) (node (lf 112709673787525) (lf 4228243495) (lf 14832853147) (lf 3244337)) (node (lf 1252047976952643590) (lf 101167352037526) (lf 9445746397716005191888) (lf 15771861020)) (node (lf 999903581619568782) (lf 5839118407) (lf 62129856897103) (lf 14362894422))) (node (node (lf 4630683653) (lf 22542538801160) (lf 7583965201) (lf 141303956250849)) (node (lf 1187857) (lf 3288719377) (lf 123709890928797) (lf 3178833)) (node (lf 118209782145159) (lf 104466222637210) (lf 1892455) (lf 15436374118)) (node (lf 15100813469) (lf 5369282628) (lf 8855513644349823500462) (lf 17047249022))) (node (node (lf 2617434119) (lf 8560118005452542083208) (lf 121510599237829) (lf 3293449)) (node (lf 1812127763) (lf 97318390276241) (lf 12913288357382577635406) (lf 3309935)) (node (lf 12550627475) (lf 140200551866551) (lf 130857387475110) (lf 15771959336)) (node (lf 55528894341157) (lf 1794243) (lf 8892402629997261095088) (lf 136353804124246))) (node (node (lf 22541129293829) (lf 7315234829) (lf 122060220711062) (lf 3195173)) (node (lf 117110136283283) (lf 29140413874196) (lf 17114587343) (lf 15771762704)) (node (lf 8117414157133615939732) (lf 680003) (lf 1941739) (lf 139650057355316)) (node (lf 8412526040113757855906) (lf 8707854109071898083468) (lf 1745077) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 127005875364007) (lf 16040714383) (lf 69827176546366)) (node (lf 112710479093893) (lf 7449600047) (lf 6510321755) (lf 3277119)) (node (lf 1237127) (lf 12416639145) (lf 9445746397715736690848) (lf 11275624488)) (node (lf 2214830097) (lf 6912794631) (lf 69826438291535) (lf 15302418532))) (node (node (lf 11074084997) (lf 92919941079177) (lf 123709085573265) (lf 3162371)) (node (lf 97316510998665) (lf 62125695672361) (lf 1008927827197264028) (lf 3178845)) (node (lf 828750302433935496) (lf 103916332548252) (lf 60480052543526) (lf 16644333688)) (node (lf 319523) (lf 647245) (lf 62129856946225) (lf 15436775526))) (node (node (lf 10134560903) (lf 10994736881380318609442) (lf 52232641470487) (lf 3227925)) (node (lf 10403094675) (lf 797232803100295312) (lf 123710025162959) (lf 3219847)) (node (lf 1286173) (lf 17114325175) (lf 132506789404841) (lf 100067638165556)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 1007715) (lf 15033262176))) (node (node (lf 9731907719) (lf 15906250925) (lf 16711885015) (lf 3211559)) (node (lf 12147925125) (lf 1499191) (lf 53332690051105) (lf 10940022812)) (node (lf 14966595739) (lf 1613893) (lf 7584194637) (lf 117659958689846)) (node (lf 1368103) (lf 7449747535) (lf 141303956185305) (lf 16108052592)))) (node (node (node (lf 1597587) (lf 8486285992611741450374) (lf 7583965263) (lf 140754603065566)) (node (lf 9731956871) (lf 12819226791) (lf 53332555702301) (lf 3293509)) (node (lf 14429642887) (lf 16711622837) (lf 1876069) (lf 548899)) (node (lf 1297089471455658000) (lf 127008023109831) (lf 110621361574202983892762670) (lf 1925187))) (node (node (lf 11074183301) (lf 101716705222821) (lf 132505178579089) (lf 3252619)) (node (lf 7674566190327676371080) (lf 3288670225) (lf 69825498701915) (lf 3228003)) (node (lf 972878685320429704) (lf 8523341883) (lf 131407277777063) (lf 11274838056)) (node (lf 1368227) (lf 12175328519692063703106) (lf 62129789829168) (lf 16644735096))) (node (node (lf 13355835527) (lf 1925295) (lf 47834259308566) (lf 3227927)) (node (lf 29139004465171) (lf 3959857203) (lf 15101321423) (lf 98965710602256)) (node (lf 414348759850500108) (lf 507952) (lf 1117024664621465828) (lf 117659824472116)) (node (lf 99517145063557) (lf 7315497029) (lf 811059) (lf 139653010145376))) (node (node (lf 92918464454789) (lf 12684992653) (lf 1117015867454570708) (lf 3162411)) (node (lf 117108525670533) (lf 34088551858198) (lf 53332622934048) (lf 10469531676)) (node (lf 12819062927) (lf 11953940561512599404548) (lf 110016382146554406048989228) (lf 12214689846)) (node (lf 56628540153895) (lf 7449862223) (lf 1007675) (lf 17047576702))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1862403c39308b5 0x176430c48098bf6 0x20361f5809a9017 0x13fa407c4e908cd) (w 0xa9c0564811893a 0x20562c686169027 0x205e30c85db05fd 0xbfa40cc5e108b9)) (q (w 0x46c235481b85ba 0x44408b8020903b 0x20860d4813e903f 0x1a92411c51b0a69) (w 0x11e43a348258dae 0xd6413248278e86 0x1dbc276846a9053 0xd5c184482b8ebe))) (q (q (w 0x20be1ab830c905b 0x1852418c4db08d5 0x20d622d88338bb2 0x199a41bc3430c31) (w 0x197408646678dae 0x20ee0d081889073 0x20f637d80fb0e05 0xbf241fc65d021d)) (q (w 0x62a148c2950522 0xb7417742958342 0x191632286629083 0x198e3b780fb0f81) (w 0xefc34386bd0d55 0x100441a484384ae 0xcec18643fd87fa 0x95c32486888803)))) (q (q (q (w 0x20d62ef85288d13 0x4e2422c4ed1039 0x1b4c32f48478342 0x3cc07a875c8cbf) (w 0x1d5a41ec83d1093 0x1cf2425c73b062e 0x212e425831d062a 0x199608686490cc9)) (q (w 0x82426c27104c9 0x9923d5c7370f56 0x6bc09c484f869e 0x214e300861890a3) (w 0x145a343c68704ad 0x186a42ac1a909c2 0x202c22e48578b1a 0x1ca43c7881e90b3))) (q (q (w 0x1c9c40f485b8236 0xc3c38e485d8f16 0x44c010485f837e 0x21863d78787023a) (w 0xbaa431c4a10c15 0x219e0e4886585ba 0x1d72434c5fb0c15 0xd0c17e431f863e)) (q (w 0x3c4072802090d7 0x21be0e482ea90db 0x13c2438c0f10281 0x62420688738922) (w 0x1b5433f48758322 0x38c12b865510ef 0x95c43b865090f3 0x209436446518112))))) (q (q (q (q (w 0x21ee2cd8877877e 0x130c43585db106d 0x1a0c369863c90fb 0x127427e487f801a) (w 0x220e2eb85269103 0xbf2442c4c308b5 0x724294488785ba 0x62c196835a9113)) (q (w 0x1924323488b8322 0x19260e4822c8c8f 0x221a446c5fb0c0d 0x10ac280488f8686) (w 0x1dec2ba87829123 0x225621585029127 0x1734202858307a5 0x172a44bc3750ba6))) (q (q (w 0x187a13bc5d304ee 0x1ec244cc5f908c6 0x9dc2c4489b8bce 0x10341d342778b96) (w 0x182244fc61f113b 0x16dc30448a18af2 0x2296272846a9147 0x18f631f863d0019)) (q (w 0x17342e983e90b11 0x18fe0a5818c8b13 0x95a453c6890da1 0x176c176487f90fe) (w 0x22ae21583ae9153 0x1492341c68304ad 0x1a9c1df48ad8bae 0xccc19882648d4f)))) (q (q (q (w 0x22be2ec860a8667 0x139c458c14d0925 0x22d616086489167 0xcba45bc1810179) (w 0x110c06248b98296 0x22f62ed86189177 0x18dc00648bf90d6 0xd5c31346378c72)) (q (w 0x189a460c4bb0c73 0xdd41d348c389ce 0x166c19f88a6918b 0x229e30a8619052e) (w 0x8ba463c2dd0601 0x178418048c98392 0x117a466c45f1197 0x17943da48cf8bc2))) (q (q (w 0x234e0a4816e91a3 0x30246ac0651189 0x176c30548d78122 0xe9a46dc2ed11b3) (w 0x30246ec37508aa 0xe1c22948df85a6 0x1d14261875491c3 0x23960a480da91c7)) (q (w 0xd4431348e781da 0x30c049844291d3 0x4da475c1ad017a 0x1f405f48ed8232) (w 0x7dc43e877491df 0x21f4447877690fb 0x5340b748f183ee 0x23d60fb888e91e7)))))) (q (q (q (q (q (w 0x21b447bc1a10275 0x23e603483b290db 0x179c0fb888f0f81 0x1c0a47dc5e70eea) (w 0x179c43688fd90c6 0x17ce1ba85f50be6 0x4642f985fb0f81 0x15d430345f38bce)) (q (w 0x6fc2f988fa90db 0x119444e45f380ca 0xafc1b3446586ea 0x23fe21584fc91f7) (w 0x20961df88250d71 0x22c47744cf899e 0x2406195833491df 0x62a481c2a10159))) (q (q (w 0x23bc010881f0292 0xdd420684050822 0xd8e1628362903f 0xe9a482c42d0a05) (w 0x241e03283750822 0x1b9a484c5d908b5 0x66c0ce8703103e 0xb141b3481f832a)) (q (w 0x2332485c1a70dce 0xcec4858191020e 0x1ef41d3881f110e 0xe340df81f70bce) (w 0x18a4483806506ea 0x464417481f8be6 0x17d42f38775119b 0x227444d85f3103e)))) (q (q (q (w 0x21122fac06506ea 0x17cc2fa881f88ee 0x17d62f3875c8be7 0x17ce2f9889d8bd2) (w 0xcde19b825b0671 0x187c3ae88f10f81 0x17e423b83a7081a 0x86c19085e90bce)) (q (w 0x15040328375037e 0xc3219cc5f30a86 0x186419d88f18232 0x1ec43e084c30bf6) (w 0x11dc1d3840d0c3e 0xdd418d85e70bf2 0x17cc2a1854100ca 0x241e2fd8836874f))) (q (q (w 0x179c43e490b8986 0x1ed445a87bc90fb 0x17e418f85e50b12 0x7dc43e87b108ee) (w 0x179c3a187c10bce 0xa6c107829f0c42 0xe9c19c825904be 0x83e2a085430be6)) (q (w 0x1e1c3aa88670fd1 0xc6c19085e50ede 0x1f7c23e85f90bd2 0xdd444c889e863f) (w 0xc6c190821a8673 0xc7c310829f0672 0x150c2a08065037e 0x179c3e0431f841e))))) (q (q (q (q (w 0xe9e1bb84528673 0x18ac2c4c5e70f65 0xc7e107831f0672 0x17322f9c31b11e1) (w 0x14d21f4c5d307d2 0x21f622f85d38bba 0x30a44cc0ab031d 0x163430a489f8146)) (q (w 0x24362d58264916b 0x14fe2e8853f0ba9 0x14da2eac4e10c45 0x194187490f8a36) (w 0x103c2d8491180c6 0x165c2cc88428b63 0x24562ee85389227 0x4fa48bc29f043d))) (q (q (w 0x244448b491980b2 0x484236830f061a 0x246e2c6890e922f 0x145a48ec5d70a69) (w 0x17ec30a491f8976 0x248e21a85169243 0x217e48b812110bd 0x245e21a84d70a2d)) (q (w 0x153a492c5750c11 0x24a62c58927871a 0xc3a495c58b0c3d 0x484496c46d0a82) (w 0x24c6083830e925f 0xd609f80350275 0x24ce31785550bf1 0x1cc49ac42f0769)))) (q (q (q (w 0xaa605182a8926f 0x118249cc91508bd 0x11c4235493b8726 0x1ef42c687b6927b) (w 0x25061c9845e927f 0x158a426c29d1099 0x191c00645638a9e 0x250e02c830e8c8f)) (q (w 0x14ea4a2c219061d 0x28c0c849478726 0xd561aa884e9293 0x213e186829f061d) (w 0xc224a5c4d908d5 0x16fa4a6c1f70676 0xcec185494f8b1a 0x254e21785c292a3))) (q (q (w 0x14e24aac3550619 0x25661c989578a36 0x188a4adc5fb0c2d 0x176c17f895d8676) (w 0x9941a8862292bf 0xec13d81f092c3 0x204e20b881283e3 0x240a406c03d1019)) (q (w 0x6f40f8405d80ba 0x8760df821c83e3 0xe922d7c5710b5d 0xdd41d443a586ea) (w 0xe261b983888753 0x86a1c5c3730715 0x6fc110421b837e 0x87e0df821e8443))))))) (q (q (q (q (q (q (w 0x7b22c3c56f0b0d 0x6f40f941ed837a 0x7d60de81f483e7 0x23320f7c1bd03dd) (w 0x6f44264903862a 0x16c62b885b0909b 0x81a2bfc5670afd 0x6dc1054207836e)) (q (w 0x6de0db82088417 0xdfa104c36f0899 0x6d40e9437f86d6 0x11362b4859c83a7) (w 0x166a2cec5690b3d 0x15ac28e459b8ad2 0x7560da81d48a3b 0x21820ebc1b503ad))) (q (q (w 0x6b4477459f8e72 0x225e12e889690c3 0x244a1fec4c907f9 0xbdc42f48ef8ad2) (w 0x190e321800c90bf 0x3231dc63b0019 0x19fc12b400d8c82 0x19fe34082568c83)) (q (w 0xefa12bc68504ad 0x1a941df46818d46 0x1a8e35483be8d0b 0xefa352c6ab077d) (w 0x1ad410443bf8d5a 0x82635982088d53 0x1472355c6bf0a39 0x1b54320451d8d82)))) (q (q (q (w 0x1a0636a86808c83 0x19ba104c6d50411 0x1b5c31d466f8dae 0x19fe36b867e8c77) (w 0x195a342c6d70d09 0x1b4c33846578da6 0x19e636986788ce3 0x1aaa34ec6d30d39)) (q (w 0x1b3400646ab8da6 0x95e3668256801b 0x193a351c6cd0d45 0x1af432c464f8d7a) (w 0x19ae35e866a8cb3 0x1ac234fc6bd0d3d 0x1af435d46ad8d7a 0x190e35e86428d63))) (q (q (w 0x19d2352c6bd0d49 0x1a6433446758d32 0x19f634c867c8cd3 0x194a32dc6990cb5) (w 0x1a6434946538d32 0x1a663d180208d27 0x821e4c3c90041 0x1e84010437386e6)) (q (w 0xda61b480208d67 0x821bac3750041 0xf3c01043c38786 0x1ad63a08020879f) (w 0x8235dc7970041 0x1ebc01046bd8f16 0x1b063d380208d7f 0x82366c78f0041))))) (q (q (q (q (w 0x1e6c01046d38ee6 0x1b5e3c980208dab 0x823a0c75b0041 0x1c0401046e58dca) (w 0x7e00f83d28043 0xf4a380c72307a5 0x6c1e94015802a 0xf4e39987008037)) (q (w 0x1aca34cc7330d31 0x1c841b446b38e62 0x14760dd851c86d3 0x1ad20ddc1bb0d55) (w 0x1cb435d46ab8e2e 0x1aee39386bc8d6b 0x1b0235ec7390d7d 0x1ca436646bf8e6a))) (q (q (w 0x1b3638e86d28d83 0x1b5a369c72f0da9 0x1c6c3a046d58e56 0x1b6e36d86e48daf) (w 0xbaa010c6f70041 0x21fa372c1c9106a 0x71c37bc2e105be 0x1eaa380c2f105da)) (q (w 0x1fec00a801b003e 0x1c8e109854a8e3b 0x1d0626984dd0035 0x1aaa3adc2dd05d9) (w 0x254a3b9c0e901f2 0x1e3e162878b8aea 0x18f23c9c3930ec9 0x1174230844b072a)))) (q (q (q (w 0x1dac2c687648f2f 0x137421a850e8f37 0xc2c1a7884c8a1f 0x84c2ab8251049e) (w 0x47408986aa869f 0x1e8e10985468f43 0x1e9e49285db10dd 0xd9a3d7c42b0b85)) (q (w 0x12ec237484d8582 0x7ec100887e9227 0x259603480c492c7 0x1aea429c4bf10a5) (w 0x49406d496781d6 0x3ac4b5c14912d3 0x25be17282fe92db 0x188a4b8c4bf09fd))) (q (q (w 0x178417f497389da 0x25de276862692eb 0x25c24bcc09f0321 0xfac04e49718932) (w 0x25f60ff853892f7 0xc024bfc5db05f9 0x6c35e498183fa 0x3024c1c7ff002a)) (q (w 0x24405e49858302 0x16f24c4c09f130f 0x15d4292498b87fe 0x1e561b583710f2a) (w 0x26362b3856d0c11 0x181a4c7c5fb1249 0xb8c2f149918ada 0x26562ff860a9327)))))) (q (q (q (q (q (w 0x265e145828d0c2d 0x265a4ccc12d08d9 0x25fe145828912fe 0xaa24cdc6810d5d) (w 0xd5c31142a986a6 0x15ae2b58526933b 0xc0a4cfc5df0a71 0x26424d0c28b0512)) (q (w 0x22b430349918ace 0x14e24d1c57b07ae 0x146c29349a580a2 0xfe41ff8534934f) (w 0x269602789a49353 0x14924b9c35712e5 0x33410449ab8a36 0x15a430a4209890a))) (q (q (w 0x180c30c49ad8ada 0x146c4d249af867e 0x14041fb86149363 0x159c2b549b3898a) (w 0x26d62be86088ad7 0x178a4dbc33f06c1 0x1822290c6050a42 0x10741d948ad915a)) (q (w 0x51633381449373 0x199e2be88831369 0x1ad24ddc02d045d 0x26f600a801f0036) (w 0x18d24dfc26b0c19 0x270631186270b42 0xc424e1c5a10c4d 0x4b418849c58432)))) (q (q (q (w 0xe3425d8468938f 0x272e30186169393 0x273605284390181 0xc424e7c12b0d69) (w 0x1b142bf49d183ee 0x1b442cd49d38d4a 0x189c183846e93ab 0xab415a8686860f)) (q (w 0x5400d86c093af 0x18324ecc7cb003e 0x17f430549db8af6 0x1a5e34b834a93bb) (w 0x8ba4efc3550c45 0x26bc42149e183ee 0x27961be83b093c7 0x11a24f0c1c113c1))) (q (q (w 0x27a608389e7871a 0x10e425b81a3017d 0x187a4f5c3cb014a 0x12fc35249ed8b42) (w 0x7c4c149ef898a 0x13b43e049838ffe 0x27ce27687ac93e3 0x16fa4fac12d105d)) (q (w 0x103c31349f78b3a 0x27ee202844293f3 0x13fa214c4290a05 0x10b428049fd8942) (w 0x41c1c6846e93ff 0x280e1d1846c9403 0x40608081030041 0x1fdc00f801b0d7d))))) (q (q (q (q (w 0x3be07781008207 0x16ba080c343102d 0x205e311861f054a 0x9da502c2710179) (w 0x24c0ba42778b4a 0xb3405180c0940f 0x282e04f80bc9413 0x14920e9c67503a5)) (q (w 0xeba33ac3790af6 0x26a2506c36d06d6 0x26a42804a0f8a36 0x284e34f86c49423) (w 0xbf250ac0690499 0xc0250bc3410406 0xfcc29a4a19840a 0x28465088a1b87ee))) (q (q (w 0x30250ec6c90899 0x1c7250fc0c30066 0x81429c4a2187ca 0x15cc306439b8736) (w 0x289627184669447 0x151a513c1250d69 0xc7e3078545063e 0x312232c06308c9)) (q (w 0xa8c0564a29813a 0x1354515c18d0316 0x16344904a2d8796 0x28c62ba85be945f) (w 0x28ce08881170d55 0x22b251ac2c512a5 0x16c1d44a378aea 0x11d408d88309473)))) (q (q (q (w 0xc3c02c813c9477 0x28fe2ba860c947b 0x502520c12108d5 0x10c42e14a4380fa) (w 0x11ac20683a8948b 0x45c09f4a4788da 0x14d2524c077034e 0x502525c58f0722)) (q (w 0x312526c13b00ae 0x24544034a4f8122 0x41c18481f714a3 0xe4c404893b0676) (w 0x1514107854694a7 0x3c403e8136841f 0x295e0fb895894ab 0x100a52cc41b0ba1))) (q (q (w 0x164c1c783fd87fa 0x296e097846c8807 0x297624b84bd09fd 0xd9a52fc49d1129) (w 0x53437f4a61937e 0x21c6040887094c7 0xec240ec4771039 0xda2532c36b06da)) (q (w 0x228c30b4a6781ae 0xdbc16e85e29147 0x169c3124a6986e2 0x189415381908b4f) (w 0x299e07c8a6694d7 0x162c2d085350f31 0x178c2fd87ad0c3e 0xdbc1b687950f4a)))))))) (q (q (q (q (q (q (q (w 0xdb44554a6d86e2 0x66c53148ab86d6 0x29be220851494c7 0x1e22538c5fb0bc5) (w 0x12445368a738bd6 0x1e52248c77105ba 0x18b4536c7a514e6 0x178c2fd87ad0922)) (q (w 0x1dc41b8836f05ba 0x29ce2f787888923 0x1942248c4910eb2 0xd9c1a080b18162) (w 0x57c4ca8a6106c2 0x53437f84a10a06 0x1c7c248879114c6 0x1dc41dc80050f3a))) (q (q (w 0x2c41b344918286 0x66c281815f14c2 0x143ce871f0942 0x270c3cc40b18772) (w 0xdb43d2844d0a7a 0x22ac3d68371077a 0x29841dcc6890da2 0xd0419d879d0e3e)) (q (w 0xfba1dec33d0686 0x12cc1c187a5087e 0x2942b980151156 0x674371860d0116) (w 0x6840c8879f077a 0x28c37143bd8676 0x1c8413382b904ca 0x13dc1b383b90f3e)))) (q (q (q (w 0x5240c88369077a 0x2c437f814b0342 0x116c08382fb0976 0x1c7c1b7836d08be) (w 0xd0419d81430f3a 0x2c63c4833d0686 0x22121dcc4f706c1 0x21e21dec36f06da)) (q (w 0x66c27b89bf0512 0xd841af82ed0bfe 0xdbc16e88870bc6 0x2c002879d0e3e) (w 0x13e4506400586e2 0xdb4058845b06c2 0x2c63b8849106de 0x1e2429ec4731089))) (q (q (w 0x11cc3c446518f5a 0xda4078807d0272 0x67437f86e30292 0x211608d81950336) (w 0x21141b083430ca1 0x1e44058878d0f22 0xdb422f40b18ee2 0xe409c465186de)) (q (w 0x1e24533884588a6 0x22ae03483b090f3 0x1e224dfc36b06da 0x41c43c8a6388f2) (w 0x28ec3c681a90ca2 0x22ac09c48798162 0xda406b878908f2 0xdb4328810710f2))))) (q (q (q (q (w 0x6a451d878d06d6 0x137431240d78162 0xda22d2c5a510f3 0x299e21a801f002a) (w 0x215253ac79f07ce 0x17bc3ac4a778c5a 0x1eb453cc5fb14d2 0x35c5318a7514ee)) (q (w 0x1e243b884910162 0x102c0c840b194da 0x124621d8a6681af 0x4e2533c4e10c49) (w 0xce07881750066 0x29b6235840d08d9 0x29d60d38083026d 0x124253dc2bf06c9))) (q (q (w 0x241c3d644918f3e 0x29fe1a1861694fb 0x2a0620d84950a21 0x11aa541c4ad08a5) (w 0x11a2542c46700c6 0x27ca543c12b0742 0x20524f9c4bb120e 0x1842364a898686)) (q (w 0x2a360d785129517 0x2a3e16e834305fd 0xbb2544c5fb1511 0xcb44144a9181ba) (w 0x2fc0c880c304ea 0x1a437181a7013e 0x28341d8841b085a 0xdac3cf872106da)))) (q (q (q (w 0x14f43d648298976 0x29e63b8878914f2 0xef43d6882908b5 0x1e3408b836f06da) (w 0x1e32414c0b114f2 0x29e6083811f0ca2 0x1e2407d875b0eb1 0x26fc09c8a9381ba)) (q (w 0x2c453181a914f2 0x2c641487910ee2 0x146425d862d14f9 0x6c24848298a22) (w 0x106c0d488288923 0x20a65318771141a 0x21a419d85d50f59 0x1254286819506c2))) (q (q (w 0x65c1b3450d9052 0x10d43cf84908bab 0x29e625387888923 0x1eb2248c3e70921) (w 0x29f624a862d10d2 0xdb422d89f30f19 0x29f428b84bb06de 0x298c3b88a790922)) (q (w 0x4e2248c50d1052 0xa0c2c3450d81ba 0x1e942f687948b0f 0x1a409c44918922) (w 0x20a61a1835e8f2b 0x27ce20384090c49 0x15420580b51455 0x2992515c18b0272)))))) (q (q (q (q (q (w 0x1e3432881070f2a 0x1eb406e81a90a7a 0x1e2453485fb05da 0x1d643b882dd14c6) (w 0xdbc53844918922 0x6942884a6386e2 0x1702538c4b114d3 0xda253cc2c5085e)) (q (w 0xdb429a4a7d81d2 0x170254ac58d06e2 0x3e453e4a978582 0x2a6608382fe94fb) (w 0x10fc54dc0930189 0x2a7e06e875a953b 0xcec550c19b06c1 0x1619d80049547))) (q (q (w 0x1e42552c53d0f19 0x163b88491000a 0x119a553c11b0271 0x2a4c3b84aa98752) (w 0x41c3288aa49527 0x10b437181a70272 0xdb453283af00d2 0x298c3d6878906d6)) (q (w 0x1d64248879105ba 0xdae549877114e6 0x12ec0d380050319 0x194422d86e3020e) (w 0x11cc506878d085a 0x2c41b7836d06d6 0x1e4453987590f12 0xcec18840058922)))) (q (q (q (w 0xdae0fb82308163 0x1e32248c11d1479 0xdb4083812108be 0xd5c188477186de) (w 0x298e19d835e947b 0x1e6410c8a738622 0xbc4113822b0a72 0x130c46687ac8457)) (q (w 0xea23ccc45b000a 0xafc1194a9380ca 0x2aae109830e954b 0x2662556c1a90275) (w 0x26fc09f4aaf80b6 0x2ac6155835e937f 0x10041b04ab38676 0x1e3255ac0050803))) (q (q (w 0x11e423987910f32 0x2ad23ccc36f06da 0x1e663cc89bf032a 0x29f24dfc33b1389) (w 0xdc41b680dd0456 0x1cfc53283150eb2 0x4e40028799062e 0x1cc37181a700d2)) (q (w 0x1418b873f14ca 0x275c1b3422b8f32 0x13d427c8645132a 0x1e34328845b021a) (w 0x8ac23c84730f22 0x1e6418b873f141a 0x1e7438f836f06da 0x1417b800b0012))))) (q (q (q (q (w 0x4fa004c0050ee2 0x6bc09b400b832a 0x260048788821b 0x7b2115c4751295) (w 0x10d413b464584f6 0xc0213bc62d0782 0x7c35d46519032 0x1b8e3dd801b002a)) (q (w 0xccc38fc3511171 0x1dc616982cd04ca 0x1e3607380f70d75 0x1e6607280f10d75) (w 0xc0419e80c910fd 0xefa3cec2fd142e 0x153243fc3e10906 0xd24421454d8b42))) (q (q (w 0xa4c10348b9868e 0x5524e2c5350a72 0x206417f432d865a 0x29961948264941b) (w 0x40e3fb80150205 0x211a37bc6f705d9 0xcb40c54a7d822e 0x2ad62fd8862865b)) (q (w 0x75255bc47f0275 0x190c338810b1302 0x183255cc6870d06 0x105c2d74abb84da) (w 0x2aec17545af854e 0xc04029845e9577 0x130c42c4abd8216 0x6e417548598686)))) (q (q (q (w 0x1a1441c41b5836a 0x2afe109830a8373 0x17ca560c38d08c1 0x130c5294ac38676) (w 0x24be497885e94a7 0x1c92562c49510d1 0x4b418747258bde 0x2b261a98308958f)) (q (w 0x2b2e22081b30185 0xeba419c83308b9 0x10ac2e04acd87be 0x244e1c68912959f) (w 0x2b462fd84c30c29 0x29d2569c57f0c11 0x18b43114ad5863a 0x2b662c5897695af))) (q (q (w 0x2b6e2a3840f1189 0x2b7608e807b026d 0x6d639281b50e31 0xc7a38cc58b0b79) (w 0x11f42fc47258b42 0xe9e06e83a695bf 0x1c92570c4070a31 0x46c47b47258aaa)) (q (w 0x84c18b830e91ef 0x6cc220851695c7 0x6ee1b881ba95cb 0x161a1b8c3710a39) (w 0x3ec3c643ed87da 0x143e316850e8a3b 0x2b722c3c56710fd 0x5c523478d862e))))))) (q (q (q (q (q (q (w 0x9de1e6827690ff 0x27aa333c2690ccd 0x132420149eb8782 0x268e1ec89a28807) (w 0x2222201c41f0805 0x74417748898a36 0x29be3168a6e85df 0xeca56ec1ff0601)) (q (w 0xe4c29a4ae78836 0x26f2574c51b0a6b 0x12c10349bd8fc6 0x1ec108824e95d7) (w 0x47c08a86bc95db 0x5c007810495df 0x1a1435c84cc820b 0x64c0d0815495e3))) (q (q (w 0xb9418041938322 0x3dc5214af38212 0x454073813a9487 0x16ae2d5862681cf) (w 0x2bd62ba88831249 0x2bde08b81110da9 0x24362a785711219 0x11ba570cae10a25)) (q (w 0x12c428a4af989b2 0x121c27e4afb8876 0xa4c2e04487890a 0xd6444c4afd8512) (w 0xa8c13f8a649133 0x63414a816d02de 0xbf4027810e84ff 0x19423442a385fe)))) (q (q (q (w 0x16c2344a6580c2 0x4942354aff80ae 0x18042638614824b 0x131c26488429603) (w 0x6d44534b03836a 0x23be0da88ee914f 0x258a380c1b50e01 0x6d431b4963836a)) (q (w 0x360da800c8c6f 0x191a31dc1b50c75 0x6d431e4647836a 0x190e0da86428c7b) (w 0x1a22343c1b50d0d 0x6d43414689836a 0x19060da86408d07 0x95a33fc1b50cfd))) (q (q (w 0x6d43cb4257836a 0x278e0da89e28f2f 0x275a421c1b51085 0x6d43ce49d7836a) (w 0x22e60da88b88f3b 0x2ae237bc1b50ded 0x107442141b5836a 0x11ec23987ce9573)) (q (w 0x2c1e23b87b0960b 0x2c2607280f10f55 0x2c2e321867b036d 0x81a586c6430d0d) (w 0x3244d286430cf6 0x2c461cb8538961f 0xe542cd863d0d95 0x1b2e403888507f6))))) (q (q (q (q (w 0x2c1e2f88b05160d 0x19ca325c6370c95 0x81a589c1d50c86 0x1b52103c6830cf2) (w 0x1f6400f80150036 0x2c5e32383be962b 0xd841b3833d13ad 0x10741c783ae9633)) (q (w 0x2c760cd89fc9637 0x5ce0b9817702e9 0x17fc2fe857b1085 0x5d20bbc60b0c1a) (w 0x213a141c2830502 0x2bfc09c484f862a 0x1adc2524aff823e 0xb458944a58d02))) (q (q (w 0x116a35bc2eb05da 0x2c7e2648b13871e 0x1a5a41cc63b1071 0x73c175425784ae) (w 0x8541d1854a8d2f 0x130425e86a69643 0x2c96146859a9647 0x153a493c1f7124d)) (q (w 0x7dc2a74b278426 0x4dc06e88409653 0xbfc4438107044e 0x151a420c06905ba) (w 0x7241194b2b8aa2 0x151c0328544965b 0x24442a74b2f8ae2 0x502598c5710432)))) (q (q (q (w 0x221a06ac13f01aa 0x17ec40a4b3383fe 0x279e4f3853a966b 0x8c259bc5791085) (w 0x7241784b3983fe 0x2cf607c81409677 0x1da259fc5710a89 0x112c2f14b418392)) (q (w 0x2d1607881369687 0x23125a3c10908b9 0x18448c4b49823a 0x144426d88c480c3) (w 0xf340d9860b092a 0x97416c82d70882 0x1eea48cc5fb04be 0xf3446e4b4b8bde))) (q (q (w 0x18b448c87fe91bb 0xb642b784410b96 0x97c597825d05ae 0x48409f49198ae2) (w 0x237423a87ca969b 0x246659f8919165e 0x1eea5a7c3cd1189 0x2cbc5a78b5188e6)) (q (w 0x23062b888c0969f 0xdd246ecb2f11b9 0x6b409c80f101ca 0x1c3c0cd836696a7) (w 0x8c4034812116a6 0x7dc10d88dd0f96 0x2cfc5a78547165e 0x1ccc2b889190fb2)))))) (q (q (q (q (q (w 0x97416b874f0556 0xaac1b3421b84be 0x1f6426d8ae491bb 0x172416b88dd0336) (w 0x97c12e82d90436 0xc54596876891bb 0x1c3c5a98069125e 0xaac399812111ba)) (q (w 0x15443f182d70e9e 0x86c12f825d05b2 0xc3246ecb510746 0x7243b4831514c6) (w 0x1f8c1558121045a 0x15c446e854f03ee 0x97c12e82d90aa2 0x1da246ec74f0436))) (q (q (w 0x24be0e489199696 0x2cfe3f1874f0466 0x1784170883908bd 0x1e7c2f7876905d6) (w 0x1eec2f78b4105ee 0x23140238b3f00e2 0x1d3c15583cd071a 0x8b259fc7cb0fc6)) (q (w 0x2cfc2a781f7125e 0x1d3c155857111ba 0xb6410d85510fc6 0x188246ec25f04ba) (w 0x2ca4118492f8676 0x219c2f78768967f 0x1f8c46e87810f76 0x97416c821b0aa2)))) (q (q (q (w 0x231210dc74f04be 0xaac1b248dd965e 0x1e8a5a0c33b165f 0x3cc38747a38ae2) (w 0x2d4e5318626969f 0x1ffa5aac2ab0ae2 0x2d561558b551052 0xcec1a186270ffd)) (q (w 0x4b43c04b578ae2 0x1e8c1218aab16aa 0x2d6610d8b550f02 0x90c5ac8b311189) (w 0x1e0410987a30a9e 0x86c1e6857116aa 0x2d56555821a9663 0x110c07a809d017d))) (q (q (w 0x1ffc2708a75034e 0x1eec5aa8781106e 0x90c16d845b0bb2 0xf1c12f825d0aae) (w 0xe3425d821b079a 0x16c0078b3108ca 0x151c1d187cb00be 0x20a25aac57100ca)) (q (w 0x13b43ff4b598556 0x24b25adcb3116b2 0x2d6c3c087a30486 0x11945aa88c508c6) (w 0x118e598821b079a 0x1ffa3d1c571164d 0x1ccc12e890d16b2 0x86c3d1878104c6))))) (q (q (q (q (w 0x24b411d8544925b 0x86e231821b0ae2 0x2054231c5d70a69 0x464184492d8b1a) (w 0x5da598c317164f 0xe6424484cd09ee 0x112c22f845d0bc6 0x1e7c18082050c7a)) (q (w 0x19fc35c86830a36 0xbec3ce41778aca 0x73c0e881770216 0xd9c17582ed067a) (w 0xaac3cf856506be 0x86c3f682dd142e 0x12262f587ba82ef 0x2d561c88a1b075d))) (q (q (w 0x1ffa5adc3411085 0x2d7e1a18b5d92ee 0xcec2b88b310f02 0x1e025b0c2ab06be) (w 0xcec1a18b639662 0x2d9e270862696cb 0xcec5b2817716c5 0x1f8c5b087cb1562)) (q (w 0x77c34c41778912 0x2b5412781170222 0x1c3c37780f30106 0xc741b3819b033a) (w 0x189c27087d90556 0x298c0bb87690ae2 0xc4c18544898556 0x1ffc55988290f02)))) (q (q (q (w 0x5dc3b482ab0912 0x122622c830282ef 0x2d7a5b0c1071281 0x4da5afc5710676) (w 0xc740798b638236 0x15c4531862096cb 0x179c3dd4a638556 0x2b3a3fdc7fb16d3)) (q (w 0x202c4034b6b8b1a 0x2dbe08c830e96db 0x258a5accb590f01 0x1eea4b1c2df05c2) (w 0x2dce3ec8b7188f2 0x136c554ca851551 0xbaa5bac21b079a 0x269441c8769038e))) (q (q (w 0x17742258309062a 0x116c19d87810bc2 0x1e7c4048461120e 0x14425bbc21b0fda) (w 0x2ddc25d8b79958a 0x1d3c0d382d90882 0xb5e12f825d05ae 0x1e042f081ff10d5)) (q (w 0xb5c08381191282 0x1fb45ba87cb0726 0x1d3c3ec8b730436 0x267c43542d782ee) (w 0x46c539499f83fe 0x18ec41f4a738556 0x21ac036807105ca 0x7fc1a18b390606))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c22a8a730f02 0x5dc10d87ed0e9e 0x71c1194a738556 0x20e418a80710ed2) (w 0xcec18487810f3e 0x202c08389a50f02 0x11844cf85dd0896 0x1f2c2618393100e)) (q (w 0x1fb415582d714e6 0xb5e0bb874f0436 0x29ce1ab81190621 0x20fa5bac2d70ffe) (w 0xb9429c863b0726 0xcec18182fd0bbe 0x1e0410d87ed0f3e 0x20fe1c98a508a73))) (q (q (w 0x12ec41f84ed0f95 0x1b403885390c4e 0x2dd43c081ff0462 0x1fb43a782ab0ae2) (w 0x5dc16b87ff0436 0xe74085893882ef 0x14e625d84fc85af 0x1a62528c19b169d)) (q (w 0x21c606a8a4910e2 0x29d6072811114e9 0x1c3c43885f70c69 0x17de27981950336) (w 0x15c431384bb1121 0x17dc597833b0fee 0xb6c16c82450486 0x298c2e4825d04be)))) (q (q (q (w 0x19c4341417782ee 0xcec2b88b66848b 0x5dc3ec82ab06be 0x15c419d8a6682ef) (w 0xb6e2f0845a85b3 0x17262368a390271 0x2d6408c8ab30621 0x22fa0bbc1770ffe)) (q (w 0x7fc1a1899f0912 0x8740328a5a8913 0x194545421d843e 0xea427683068bef) (w 0x97c2b885f70442 0x11cc10d8177079a 0x21c62f587e2860f 0x1fb40bb81f712b2))) (q (q (w 0xc1c3e58a398436 0x298e26d8466860f 0x8741e682110752 0x97c10d817708e2) (w 0x8442fb82208423 0x86c0bb825f08e2 0x172a108ca390f96 0x1fdc16a84450c66)) (q (w 0x17ac3f1890f0b1a 0xf341e385710476 0x17c40bb81f70ade 0x1ffc10d87ed0422) (w 0x11cc10e4211860e 0x97c51c87cb0422 0x1b420bbc1770436 0x5dc3dd42118d12))))) (q (q (q (q (w 0x86e2c8884282ef 0x18220bbc1770ff5 0x15d44d342218bf6 0x10ac26184fc8477) (w 0x172e2f08806860f 0x185202fc05f0751 0x17ec27a849711de 0x1fee16f82ea8bef)) (q (w 0x1852487c2e305f9 0x189a51cc4c50b2e 0x15c44bb4a8b8676 0x26c64d886429567) (w 0xe4c22484c708b5 0x2d3e32086c2965f 0xf84135857f132e 0x1594434860906ce))) (q (q (w 0x275a5acc9b70bf6 0x275c1b34b758c86 0x71415a823296ef 0x266e4cd843296f7) (w 0x272a473c12311cd 0x7f431e49cb867e 0xb042e14b7d8d06 0x2e06160835e96ff)) (q (w 0x181a5b3c35716cd 0x18225c1c5fd0906 0x12744214b858bfe 0x1fb41c687a2970f) (w 0x2d9e2b88b669713 0x1e8c18480631189 0xd7a3d1c3cd0426 0x24ec3f64b8b8576)))) (q (q (q (w 0x130c46087fe971b 0x2e3e15888429183 0xd825c8c67f0ced 0x12ec5ab4b938676) (w 0x181c1ec85bc972b 0x15d42de4b978aee 0x2e465c881b69733 0x187a5cdc12d1279)) (q (w 0xcfc3434b9d8c6a 0x247440a4b9f868a 0x1bbc0cb83609743 0x46418a830c9747) (w 0x2e9e51d87ca974b 0x8c408580270c79 0xc0c5d4caf3045a 0x1b242cd8b250526))) (q (q (w 0x1e7c2b286a70d0a 0x26e04d81748b37 0x11e407a8033015e 0x126c3dd870f033e) (w 0x19ac30a8593077e 0xcfc5cf8b030d12 0x9741b3835f068a 0x17ec3cf8565078e)) (q (w 0xce3ec81a9092a 0x185430b833f1605 0x228401982b10b6e 0x21a41f0879f0aca) (w 0x1eea019c5fb0c12 0x27441184bab81d2 0x15825d6c35f0676 0x2d6428f88c91652)))))) (q (q (q (q (q (w 0x144425d880906ba 0x1bbc22088c50b9e 0x4e40348bad057e 0xf342b886991756) (w 0x21a424a81770ade 0x1da40d4811908aa 0x1d3c3fb8b691696 0xbc40e18700975f)) (q (w 0x2ece3cf85651763 0x4e438780770135 0xd145d980dd02ba 0xf1c12e836706be) (w 0x4e204dc047092a 0x1c0437780dd00ee 0x26c15a8997057e 0x1e7c2b28baf008e))) (q (q (w 0x6a408c88690bf6 0x1d3c5b88b4b0ed2 0xe42294bb5862e 0x1eec07c8844976f) (w 0x21a424a8b71176a 0x2dda422c1a90232 0x265c5d94b71936e 0x2ebc06e80470136)) (q (w 0x1d3c5b980350276 0x21140d488690bf6 0xcd43b481190066 0x1f645a5825d04c6) (w 0x1ec5d586988137 0x2dcc09f80350276 0x6a401988450136 0x97413183350232)))) (q (q (q (w 0x1f645d387d91696 0x120c0ae84a48067 0x1d6c30b836107fe 0xcc3c08343120e) (w 0x17ec304886907c2 0x2d2c3b4879f0aca 0x26e07f88e08067 0x1a64422c07714f9)) (q (w 0x5d40a4803d101a 0x12bc07a845302de 0x2d5c1af48e184ba 0x18b422085d094fb) (w 0xb0415f87f70dde 0x29f40bb856f0ae2 0x170a53ec7810e9e 0x9b455d82691502))) (q (q (w 0x1a0c2ff89249503 0x1e7c2b28a810d6e 0xa24027863d05d6 0x1e7c1af888705fe) (w 0xb74175802d0352 0x13842b88a8b0eb6 0x110416c8ba29503 0x2a043fb862d0ba2)) (q (w 0x1eec470870f01be 0x6a42708a7d0446 0x2d9c3c083350eb6 0x15bc131857104ba) (w 0xcc3ff87d902ee 0xce5b98b4b0ed2 0x1e045d2833b1011 0x1ffc26187ff120e))))) (q (q (q (q (w 0x164c5c342d98066 0x2b4443484971142 0xb041af83450bf6 0x130c4d7879f0aca) (w 0x1f663a780330ffe 0x64407a80b302e9 0x125438787bb088a 0x21a458e85d10676)) (q (w 0x1fdc19a86331012 0x15c412e81190fb2 0x5dc2b783c704c6 0xf441e684f309e2) (w 0xcc3ff84c308aa 0x1bba059cb6905b2 0xf460ca81a711f6 0x1b2c212837b0769))) (q (q (w 0x1f6444283fb0b36 0x202c30d88531082 0x223c1a1810903f2 0x1e0419184890202) (w 0x1e7c3a783d10166 0x2da401987ff0986 0x14da059c2d90ed2 0x163445a84f18bae)) (q (w 0x7dc41f87ec8b37 0xc5c22a8b310f46 0x22144038b888ba3 0x130c2e8833b1016) (w 0x73417545d18066 0x6dc33b867f0c76 0x186c44282930a66 0xd0c084810b1016)))) (q (q (q (w 0x159416e8101111e 0xcc26189af0f3e 0x4042e887808203 0x1da43ff80b30446) (w 0x4243cb40b385b2 0x1a0c32b80e28203 0x20641ca883885b3 0xbac1be82e105b6)) (q (w 0xbdc3cf81c90dca 0x151216dc0331182 0x21c43dd453391ba 0x1d3c481876905b6) (w 0xc5c46642db8166 0x2d1216dc0b305b6 0x66c28145d18102 0xbec560890c8caf))) (q (q (w 0x98c399825d03ee 0x1b2e24b8ab884bb 0x140a399c1ff107d 0x22ea3d1c49d084a) (w 0x2b5408b86990116 0x1c3c3778a750106 0xf1c0ca819b033a 0xcc2798177079a)) (q (w 0x127421443c7863a 0x1f6619e88428853 0x6d2420c2970b81 0xcf41a086830202) (w 0xd7c0e381c90386 0xb743cf856505d6 0x40648c82db0f02 0x1944438c10b0c79))))))) (q (q (q (q (q (q (w 0xcf434148bb95e6 0x89445d88871183 0x4040e381c3055a 0xb743cf856505d6) (w 0x1d3c48c82db0f02 0xd7c11288868203 0xb741758b5711bb 0x1e043a781010976)) (q (w 0x2e32080c91905b6 0x1e0405982fb04ba 0x9b43d740b385b6 0x2cc45d86830576) (w 0x1e7c2b2833d0682 0xcc17682eb005a 0x246416d878105ba 0x97632a80e28167))) (q (q (w 0x42c08486378c6e 0x1ebe1b082ff0336 0xbac016879f0166 0x1e0416e803305da) (w 0x14ca059c91905b6 0xf361e685710aae 0x1a34134819d058d 0xbec31d835f06c2)) (q (w 0x20fc102893b0212 0x1fdc1e687ed142e 0xbb4175802d0166 0x1e0416e84550f3e) (w 0x404111891905b6 0x81416b40b38066 0x1e045ca80b28203 0xb43cf87af05b6)))) (q (q (q (w 0xb7401982ed05d6 0x2ce48c82db0f02 0xb5e14782970a6d 0xb0452883c70e9d) (w 0x1fdc019835f06c2 0x1f44b6869885b7 0x4dc38786ef00b2 0x6540cd819d14a2)) (q (w 0xc3c19d83610066 0x1f2c0908315061a 0x121c1df43c78166 0x18441f083710bc6) (w 0x13f42e1858d0b26 0xbac0e4842b159e 0xdc6019879f0aca 0x8b40e3806d0c79))) (q (q (w 0xb841888bad03ee 0x1594344868306e2 0x2cc3e581210f3e 0x1da44d782c10676) (w 0x8b21b8c345078e 0xdc45ae43cd93a2 0x15c416083cd0386 0xcec05987cb0242)) (q (w 0xc321b8c3c70ed2 0xdc43a78487862e 0xcec05987cb0242 0x18cc2e643718fee) (w 0x2da40bb856f0ae2 0x27420bbc03309e6 0x2d4409c45338242 0x2d622b7c0dd00d2))))) (q (q (q (q (w 0x14cc2b7823106ba 0xcec05987cb0242 0xf461e883710b66 0x1c042ef82011621) (w 0x15443f683d105da 0x7240e187e302ee 0x1da41b8879f0aca 0x1ffc1a2874f078e)) (q (w 0x20442fb88a682ef 0xad44d984ff0a02 0xbac1e685db06ba 0x15943ff89af02ee) (w 0x2cc3e581210f3e 0xcc1b885b30676 0x25dc3a783c70ed2 0xcec05987cb0ae2))) (q (q (w 0x2cc3e58121090e 0x20243ff41778676 0x2cc3e58ab30403 0xd5c100435d82ee) (w 0x2c920bbc17706ba 0x153c368838d1372 0x186c0fb82290d12 0x2acc3ff88bf135e)) (q (w 0x2d7c2b285710a5e 0xad401980b30f96 0x22fc5ae4201855a 0x15c410087ed03fe) (w 0x80605987cb16be 0x8041ad853d0f75 0x97c16d85b306be 0x2cc3e58b5f04c6)))) (q (q (q (w 0xbaa100c1770f02 0xb741af8887044a 0x2d7c100876904bf 0x5dc3c080b30f96) (w 0xa8c00686608403 0xbac02780c9005a 0xb743ad881b110e 0x1bbc0418b650ed2)) (q (w 0x6540cd819d0e1e 0x2d7c019879f06c2 0x8043a780b30f96 0x29ea019c1770f02) (w 0x11cc2354177833a 0x2cc3e587bb0403 0x1f2c08d80330976 0x71434340338166))) (q (q (w 0xfd42e040b38d4a 0x42c323426387fe 0xb6e1fd89208547 0x2b4a1adc053045d) (w 0x1a0442186c30bfe 0xdc62de87f486bb 0x215a1e3c1cf05e1 0x26ea1e6c59b129a)) (q (w 0xb411943d1804a 0x70c1784025804a 0x14ce1358232890f 0x19a2b2c0091071) (w 0x16842a2456f813e 0x15922a8c5510ae3 0x19f4105459b8192 0x82e1c78393077e)))))) (q (q (q (q (q (w 0xeca2e6c3df0c19 0x105c31345f78092 0x18b44ce44178322 0x136026835a8c23) (w 0x117c0278049045d 0xec322404d809a 0x34e08480d286b7 0x2caa322c10908bd)) (q (w 0x1b41d846618b42 0x7fc29d468d872a 0x1b0e084896e8d33 0x992377c15d06c1) (w 0xcc19942658066 0xd5601983548667 0x2552387c03312c1 0xcc1a7474f8066))) (q (q (w 0x560198014869f 0x7a00dc0330035 0xcc3a0401f8066 0x1da601989de8e83) (w 0x9fa3b8c0330ee1 0x9b40eb40338066 0x1cd4330872e84ff 0x1e060df872d0e72)) (q (w 0x1b5a3cfc5ff1325 0xfe457847af802a 0xd0434347bb88be 0xa4c147895a8f97) (w 0x1fb645c8af08fc7 0x1fde00a801f0d99 0x1eba3ffc2dd1579 0x22ee00f88398036)))) (q (q (q (w 0x133245fc1190e9d 0x1aaa1ddc3b70776 0x169a470c015003e 0xd6413245a786b2) (w 0x2a41968190921b 0x26944e240a9822e 0x24660458044865b 0xd7a4a6c5db05d5)) (q (w 0x255617586b704d2 0x117a4b0c94d0c15 0x6424b7c10b072a 0xd6453549778b5e) (w 0x16ae1ac85aa9327 0x1c3a4cec58b0c49 0x6a438349bb9326 0x69c36c49d18342))) (q (q (w 0x28c05e49df8342 0x19b633681d494a3 0xd361a9834d04c9 0x187a4e2c51b1389) (w 0x6c0104a6b881e 0x1f4a53ac015003e 0xca53dc7610bda 0x154c2a240338292)) (q (w 0x2a060a486d694fb 0x2a2e27384ef1629 0x1fda470c01b11c1 0xa3c0db47f78036) (w 0x2ae657986c31567 0x2b0603d8117026d 0xd9a019c1110065 0xf641d74ad384d2))))) (q (q (q (q (w 0x2cae2ca86169623 0xbaa019c01d0065 0x16dc1af4b3184da 0x18244508b9f0c2e) (w 0x2c941af4b458bf6 0x18fc1324b258c2e 0x265c1af4b4b869a 0x2ab608c8aac96a3)) (q (w 0x152a5abc34d0619 0x2d662ac8adb95b6 0x208a2d8c5b10a8d 0x152a5aec7650f26) (w 0x2d7e2ac8b591222 0x1eaa5b2c1a10f19 0x18325b3c111022e 0x10f438e4b69892a))) (q (q (w 0x1c7c1324b73886e 0x2dde0ce89048e3f 0x28b25c3c4df0e39 0x139c38e4a2d82a2) (w 0x2e361ed83ae9713 0x6424c4c0791311 0x4443664b95853a 0x2e9e31785f89747)) (q (w 0xccc38f4bab8aba 0x2eb603d86bc8e3f 0xbd25d7c1110d69 0x2d6217ac0f30666) (w 0xd144044bb380f6 0x26261678988976b 0x2cda101c2030a6d 0x44436b45378aee)))) (q (q (q (w 0x2d6400781f4966f 0x3e127825104e2 0x2d6625484b1003d 0x16fa5dcc19d0dbd) (w 0x2eaa5ddc5c307ee 0x13bc5c44bab88fa 0x12a45ac88389713 0xba617485289073)) (q (w 0x18225a8c34516a1 0x44435f4bbd9152 0x3e5d9800e977f 0x2d7a5d9c58d15d1) (w 0x16a44624b5f8426 0x6442d786269783 0x2e8e08b8ba29787 0x2f1608b81110d79))) (q (q (w 0xdd25e3c19d0a05 0xcf45ad49119222 0x23e647c813696b7 0x18fa5a7cb4f0afd) (w 0x10d438e463f86a2 0x2f2e1a983109793 0x2eaa5e6c43b0a31 0xc645af4bab8642)) (q (w 0x2a362708a8c96bf 0x17ca5e7c14d02d9 0x19e45914bd186ae 0xe741cc8b1697a7) (w 0x8161028b0c873b 0x2a661a182dd1531 0xd8a4ffc19d13fd 0xb241324363833a)))))))) (q (q (q (q (q (q (q (w 0x9140ea4b17859e 0xcf41a08b0c97ab 0x2f66462854e97af 0x1f2a522c2c51489) (w 0xd3418847cb867a 0x2f7618c8aaa97b7 0x1fda5efc47d0a2d 0x2cca3fbc4e709de)) (q (w 0x29c1324be18686 0x16c62d8854a97c7 0xd8244fc2cd113d 0xcfc4774be58686) (w 0x24325f3c6190c2a 0x46409c435186a2 0xc6c08c813e921b 0x2fae27388e097d3))) (q (q (w 0x223a5f6c6a5173d 0xb7c4214bef83f2 0x2f2e10b8bca97e3 0x86a5f9c19b0df5) (w 0x25dc31c421b8b1e 0xfba4bbc3570232 0x70c1754bf58126 0x2fe6036823097ef)) (q (w 0x2f625fdc0770f55 0x29e05580a7054e 0x1e62153c03d12f5 0x138c237479981ea) (w 0x2ff62398a4092f7 0x2bb25d1c1191745 0x13bc44c4aed862e 0x34e17280d29133)))) (q (q (q (w 0x2a2516c0171459 0x159c29b40a9802e 0xe761b6839c8a6f 0x29a10dc5690435) (w 0x1c55c40a78542 0x82e1ca820a8543 0x34a453c9ad114d 0x68c4c440d38896)) (q (w 0x2a61e580a89313 0x82a019c0e50065 0xc8456f420b86da 0x2ae626a8b86935b) (w 0x25261a689491695 0x632108c2110b39 0x1f409c459d829a 0x222e5ca888a95bf))) (q (q (w 0x22ea40ac4f11029 0x7c3d74b8789de 0x1d0626e84d30e82 0x1ebe15d82b10d11) (w 0x6fc39c85a10a8d 0x2ffe1aa830a972b 0x6bc0824c018426 0x2cde08b8b369807)) (q (w 0x2012602c69f0f95 0x74437b4c078672 0xd821e3c3c705e2 0x179c3de46f7973e) (w 0x302e09186d69813 0x114a606c4370a21 0x6fc1874c0f807e 0x2cae1a28b2a9823))))) (q (q (q (q (w 0x6425abcc1116ad 0x304e26f8c11814a 0x2940c884070185 0x9b413485c2982b) (w 0x306614e8264982f 0x22ea60dc5e70ee9 0x2e7a60ec4ef09ce 0xdd43914c1f8576)) (q (w 0xd8460f83668e47 0xbbc1be8834983f 0xf941c542ef83a2 0x308603c856e906b) (w 0x20ca611c2df05d9 0x234a419c4611252 0x10dc37148d381da 0x2b4e56982f09253))) (q (q (w 0x42c180805308c1 0x6c00f837280a7 0xf4e1c3838107a6 0xdb61b6836f08b5) (w 0xb740e481c30369 0x2fa0dac2f7000a 0x11721b7c03d0072 0x2431b4c258892)) (q (w 0x18dc01682ea8c6f 0x2d1e2258b46984f 0x18dc2cd844b08b9 0x243601c890c9853) (w 0x30ae16082c50db9 0x30b618b81131555 0x2fa617c0730461 0x42c4c04c31813e)))) (q (q (q (w 0x1b941d382f09303 0x275634489d4874f 0x20b2619c0e10c85 0x3a435f4c358232) (w 0x30e616e8adc986f 0x30540c488730321 0x134c4f648738146 0x30f60ff89589877)) (q (w 0x30fe0e5837d0a51 0x190a620c4d30c45 0xbc4eb8c43809a 0xbc42f082df05c2) (w 0x7242b5886f0dca 0x31162c58ae88ad7 0x24ec40382fb1015 0x127c281480b907e))) (q (q (w 0x2e8c188449f884a 0x311e16682649747 0x201a624cb470c6d 0x22d645a8c4b8bb2) (w 0x95a626c58b0c41 0x9c0eb4c4f852e 0x2ce4341822d0ce2 0x1f2a0ebc59103fe)) (q (w 0x16461b383610576 0x4da628c15d05e1 0xcec3614c5380ee 0xdb45a382a298ab) (w 0x163c1cc88228547 0x3166225845e98af 0xd9a62dc41d0a01 0x126427f4c5d856a)))))) (q (q (q (q (q (w 0xb344394499897a 0x317e0ae875a859b 0x30da177c0e105dd 0x309c3ad4c3781f2) (w 0x16463528590984f 0x1faa438c10910e1 0xdc2630c56915d2 0x28721b8c5670ad2)) (q (w 0x2ba44ac86850526 0xa41bf4c6198c2 0x19fa631c3b3075e 0x1a745914c65867a) (w 0x21c462c4c6798c6 0xdf41bc8b230c7a 0x31661c98101075e 0x232e4b7804b1195))) (q (q (w 0x18dc322c44b0c89 0x18ea634c3930202 0xa403a864d0c8a 0xe4c08083af0766) (w 0xb7461346458012 0x309e04f86bc8c9b 0xc42635c44b0ac9 0x25d44a04c6d8252)) (q (w 0x31be2dc864492eb 0x2862638c4bb1275 0x1f2c341864310e2 0x3a45d64c73867a) (w 0x1e9654a87a4975b 0x50409f80f90b3d 0xc5c23c80830366 0xbec29d4a958f0e)))) (q (q (q (w 0x23542a34c7590fa 0x65428848d58a8a 0x31b610c8c6c98ef 0x18da63cc0771415) (w 0x130c45a4c7b8192 0xb1c320868a98fb 0x66c0ce86d88d17 0x3206038823298ff)) (q (w 0x320e3aa83430e79 0x50409d807d177d 0x2efe0d38a49186e 0x42c58581d105d5) (w 0xb7444386c305fe 0x202e261880a986f 0xf9c282848f0969 0x3216062817502d6))) (q (q (w 0xdc63fa842b06e1 0x8aa643ca930611 0x67447d422b8242 0xcec25d861a9913) (w 0x1822645c30908d6 0x9c1164c8d8a6e 0x7e60fc8b7c804f 0x18f4353849b0c6d)) (q (w 0x129c2884b7d8012 0x137c6064c8f89aa 0x137c06b8510981b 0x32460168bd481af) (w 0x15fa1f1c3e30111 0x177422d4c9387be 0x1eca50dca1b07ea 0x2db43db4c95956a))))) (q (q (q (q (w 0x325e261811915c6 0x20403d887f0d75 0x11b427583a89933 0x68464a87029937) (w 0x325c3d88c9917d2 0x2eac08c8ae30f66 0x17943da891b0f7a 0xc3c3e0833b03ee)) (q (w 0x2b8c3db882f0be6 0x2b218cc3190232 0x63441d841500aa 0x65c47d40558262) (w 0x4c60328310815b 0x158e1c6858b0ac5 0x17ce202801b0751 0x1512459c4ab1165))) (q (q (w 0xd7a47dc5a9073e 0x194330491b8f96 0x6644fe40658aa2 0x2fa66248c2895c7) (w 0x36a614c497077d 0x26841b24c49824e 0x8a45738510992b 0x2b9e305835f092a)) (q (w 0x1d0c2f48b3b0eb9 0xc6c2f287b51556 0x1e9c3ae4c9781ba 0x32662f287b50bd2) (w 0x1d0c2aa8c9d8f7a 0x46464b4c9f8ab2 0x187455f8742992f 0x1ed42fc831f0f4e)))) (q (q (q (w 0x17a43ae85e5193e 0xc6c3e087250f7a 0x187423b8b5e8c3b 0x2afe64c87428c3b) (w 0x1f0439287bd0c3a 0x4645ee8abe8c3b 0x85e10b830e957f 0x23f2499c47d1265)) (q (w 0x325c08c813b0342 0x24cc3d9861d0bf6 0x23f618d8abf0f7a 0x327c107858b15a1) (w 0x24cc3d988fd160e 0x187418d8abf0f7a 0x130c46687c08c3b 0x2f445b687c091fb))) (q (q (w 0x24ce30e87b71586 0x23f6499831b11f9 0x87c2488c0300c1 0x2eac186830f053e) (w 0x1eca030c31b08fa 0x187408c806111fa 0xc6c42f40618bd2 0x18458387b10c3a)) (q (w 0x1860308b070632 0x12462ff85fd0a6d 0xc643a180611939 0x31f45e887c08633) (w 0x1ef430e87b7160e 0xc6423e87b300c2 0xc6633a884280c3 0x93c57680810e45))))))) (q (q (q (q (q (q (w 0x187661683170426 0x138e27484e31175 0x1c9a274c9a9100d 0x29c2391c7370bce) (w 0x14f43934737887a 0x271c36683430d7a 0x64009801d0676 0x17bc38d485f837e)) (q (w 0x1b3417f82dd11fb 0x136449e8bfd020e 0x24ce00c8013003a 0xecc1558a150e2d) (w 0x6f42158acf152e 0x24cc3954a15837e 0x1af45ca8735142a 0x162c42f872712b6))) (q (q (w 0x6fc2a58547071a 0x1cbc00e80190026 0x6fc00c8ada90bf 0x2de242fc72f10be) (w 0x6a423c854f080a 0x202425d84c30e56 0x4c00e86bb037e 0x19d43c049338032)) (q (w 0xbf414488430a6e 0xd7c13586390d9a 0x175c2fe86270676 0x2654305860d0bb6) (w 0x7435e87310e42 0x116a50ac0130032 0x2c42538c4490906 0x199c5c74abf87ba)))) (q (q (q (w 0x154c2ab86b50e6a 0x4c00e89d70e2e 0x1cc439086a50032 0x15d42dd8c628ccf) (w 0x1aac2b588fc8b77 0x16ec35f87810aae 0x1aec1af8667170a 0x1c8455f86a70d3a)) (q (w 0x1cbc2a7838d14e2 0x4c00e8019037e 0x29cc366456b8e62 0x64009801d067a) (w 0x13dc57845bb837e 0x740c9810708c2 0xf2c398872104c2 0x16ec333836707e2))) (q (q (w 0x29c455f856b0676 0xe342068411142a 0x1cbc0df86bd0a9e 0xfc4009801d0032) (w 0xd0c5d186cc8327 0x64c49982618676 0x7442f872f037e 0x1ca45ec80190026)) (q (w 0x64e00c872f037e 0x11aa2b5c3e10949 0x115440484bb10b6 0x7400986bb08e6) (w 0x14f435e47298032 0x4c35d87290f03 0x1e02394c019003a 0xcec4e386cd0686))))) (q (q (q (q (w 0x740df86bb0e52 0x132a394c0190026 0x1ca40c944cb904a 0x15d42a9872c8327) (w 0x1ca654b85bd0e2e 0x199a3c0c85b08dd 0x24942df8b850bfa 0x107c2f586b50aea)) (q (w 0x168439a8729084e 0x162c00c8013003a 0x1ce4130895a8ccf 0x64c2c586bb0cce) (w 0x4c00e81bf10be 0x114a0c9c72f0032 0x2b9c163426196d2 0xd7c0ca8479032e))) (q (q (w 0xd84348872b094a 0x1a9425d84c30c26 0x15f42cc859713c6 0x1ad45748bb312b2) (w 0x182453883e10bd6 0x1cc439085fb10d2 0x7400c86bb0726 0x93438b46678026)) (q (w 0x106c1d980690452 0x6fc0de82ab0b9e 0x6fe17d893a837b 0x1a54226834b1352) (w 0x16ec344867f0da2 0x15f435f81bd06be 0xe4c39885730aea 0x162c28d86670d7a)))) (q (q (q (w 0x6457489590526 0xcb20dec013003a 0x1a9c33d81c510e2 0x116c1ff86a51086) (w 0xdf42ec85fd1282 0x26ac3048b850a4e 0x256433a8293037a 0x1cc4390851b15d2)) (q (w 0x17ac39641bd8726 0x6435d81bd038b 0x1aea0dec013003a 0x64009801d038a) (w 0x11e463b83608697 0x1a94630872b173e 0x125453884f50afa 0x1cc4390860b0c12))) (q (q (w 0x146c33a86bb0a5e 0x7400c8a1b0836 0x16ee25d83930026 0x14bc2fd85fd18c1) (w 0x15f44f18c608b9f 0x182c30485bb14e2 0x1cc43908a1b0b9e 0x146c33a83930a5e)) (q (w 0x16ee57489590526 0x73c3218b850d0d 0x31a443280df0a46 0x1b5c1e383af0052) (w 0x16ec1d9804b0bde 0x17c428f855f0b66 0x1aec1c981bd0a5e 0x256414987210e62)))))) (q (q (q (q (q (w 0x740c9834b15d2 0x173e39180190026 0x19dc22f844b0c75 0xf1c2e78aeb161e) (w 0xa402585ef0dae 0x16cc2dd83b3075e 0x15842af82930446 0x147c28d8ae912b2)) (q (w 0xe4c35d81bd0696 0x4c00e87310e42 0x64c29785f10032 0x326c5fe41bd8e46) (w 0x9821a5c4730242 0x1a8a130c3770a46 0x334354800d0736 0x1cc43908521090a))) (q (q (w 0x2d54421400d8a36 0x344ca860b0bfa 0x37413081d11356 0x19d4432875b039e) (w 0x146c23987310e42 0xd2c36682dd142e 0x4c29786c10d76 0x7140c9801d0032)) (q (w 0x64009801d0d76 0x4c00e86bb11fa 0x210a006c1bd0032 0x13b45e1401987f2) (w 0x6f634782c68327 0x114a0e2c4050751 0xf9c289439b895e 0x12162578a8c8753)))) (q (q (q (w 0x28da2b0c4a70a25 0x228c41445bb86ee 0x298a2e7c5fb0686 0x202435e466788ea) (w 0xdd423784bb09da 0x1a4622a885b001a 0x4b423684730d75 0xdd435e83430d9a)) (q (w 0x11ba096c691001a 0x115442d869189da 0x4b60068375025a 0x1a5622a83750f01) (w 0x1a8e213841f0995 0x210a354c09102d5 0x1c8624e84970982 0x170c2818501051a))) (q (q (w 0x73c4a647238b7a 0x18ac54647299142 0x11245c1845a8e5f 0x11e43cc84528e63) (w 0x125c24d8b1514ea 0x12f427e4735892a 0x17ac4de47818856 0x17f439a886d104b)) (q (w 0xf0c1e486bb06e6 0x1ad2414c00d079e 0x216e35d85eb124a 0x1aec30685751049) (w 0x341e783c30792 0xe6e23c839a904b 0x1c8c42184f71625 0x16f42e181cf051a))))) (q (q (q (q (w 0x1ad4215849d0a4e 0x114c23c85eb162a 0x175c41483690d66 0x216c30285ff0bb2) (w 0x209424a85ef0dae 0xf2409689d90d76 0x341b983cf0786 0x176c2f786d71522)) (q (w 0x2a2302c6bb10b6 0x2a12054c4df0352 0x18b44f6472389a2 0x20a62ec845e904b) (w 0x216e13185931241 0x43242fc7cb06c9 0x1dc36040f381e6 0x11e4242410d80fa))) (q (q (w 0x236443744858c5a 0x10dc21e89829147 0xa2c19e872091b3 0xd9c1b085030a02) (w 0xa845e98b468e43 0x24ce24e850291fb 0x2f250ac043181d 0x309a531c0c50816)) (q (w 0x69c09c80bd01d2 0x4fc5d6813a94e7 0xdc0a04a75978a 0x29d60d48a7501f2) (w 0x1182542c2b90f95 0x2bd43f44a8d8982 0x17ac3e04ac39006 0x12cc255801495b7)))) (q (q (q (w 0x2bb64b0876e95cf 0x2854587c4950bde 0x2c460e0847315de 0x285425684a70029) (w 0x2c562f781f29627 0x8725afc7c115b6 0x1e9c4e388030a7e 0xf9c0bc83230c66)) (q (w 0x11ac246840d1306 0x4e409e8a1508da 0xfc01b875508e6 0x964138827d0ede) (w 0x13cc5af85ef03de 0x2b6c58887e90be2 0x11aa01fc7c1180e 0x2c542388b1309ae))) (q (q (w 0x1f04588803f0fbe 0x20c539403f95b6 0x5cc38a8ae30dea 0x7d425d827104f2) (w 0x17bc22883eb08d6 0x10c41887df0716 0x10e239804315de 0x70433180dd05e1)) (q (w 0x1f0456d804302e7 0x2c3c229403f807e 0x1f0401f81c102e6 0x10e2568bcc807f) (w 0xfe3e08473007d 0xd9a0fac8650edd 0x15e4306421d84d6 0x9f6145825684b3)))))))))) (q (q (q (q (q (w 0x29d2228c4a11209 0x114426bc7df08f2 0x77c5e28ad50dea 0x21943b78663063a) (w 0x23c229fc7c10382 0xcec29f8787062e 0x2134401453f86c2 0xfd442146638eaa)) (q (w 0x127c24c8b1d132a 0x116a418c4a10a06 0xf6c21983f307ea 0xecc0f8896491e3) (w 0x210c2bf838f0a3e 0x28a2482c6890d8e 0xed40f581e700d2 0xf5433a83df0fd2))) (q (q (w 0x275c35688f1120a 0x18342eb85fd0ede 0x182c4b088af132a 0xaac0e087ad0ffa) (w 0xafc37a82b5055a 0x9ec15341e78eaa 0x17bc0fa820a83d7 0x314034822f0762)) (q (w 0x126c229837703d6 0x11040f384950946 0x20c43ef84790366 0xab415a86f502e6) (w 0x16cc1b382ab057e 0x55c29f87550cc6 0x1f440e087ad0ffa 0x7ca0b9c7c1007e)))) (q (q (q (w 0x260a0f3c5ef0bd6 0x7ae25984ab139a 0x7ac105c14902d9 0x1dc35e81ad01ea) (w 0xb0440182ab006e 0x1d5403481c10466 0x17ac0f841eb8106 0x7ae04181eb03e3)) (q (w 0x9ee0348aa50ea9 0x21941b089510f0d 0x90411b85ef0ede 0x7040f586f504f6) (w 0xce0d0803283d7 0x140c28084950976 0x21942cf4237885a 0x6bc2f781390ede))) (q (q (w 0x3d411b87df08f2 0x9ee5e28138846f 0x8de0f581c1046d 0x1e1c0fac31d03e9) (w 0x1af40d08b651582 0x8de07a81c1046e 0xae415782d905e1 0xbac1b382df05c2)) (q (w 0x8dc01181df0ede 0x1c543e081c10ffa 0x26d413e423782e6 0xd9c2ed82df06c2) (w 0x1dbc3f482eb10ca 0x7043fe81df03c6 0x167c18b813684fb 0x2f1409b42a78f0e))))) (q (q (w 0xa9c432876f063a 0x1bd40d6827d054f 0x7ac07a81c1046e 0x8de3e081730e2a) (w 0x9ee07a847904f5 0xcac13c82f30669 0x4dc0f8816d02ea 0xa520f8c0f5178a)) (q (w 0x200c05289eb02ce 0x12ec216842b0dea 0x12ac27f85031306 0x2f140f884950966) (w 0xf8c27b0fbe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,67),(5,972878684649226273),(6,163),(7,5050894465311373113924352566698150),(10,119860593524869),(12,2150170653798176453410861072367660),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,26391030702085),(19,216195324652363781),(25,122060555919507),(26,972878685320429701),(31,139652406485118),(33,77380144799408472895103136),(38,391858250309730311),(41,423386197420032007),(42,537323407446474334105320423561),(46,113260906021007),(47,126457663250575),(48,16711844023),(50,1148550411634647175),(77,8449599696438547423365),(83,127007955738767),(84,123708950937735),(86,2751701009),(88,100616455241791),(89,17614319690372888063741565640026431525),(105,391843405895991315),(106,972878685320405128),(107,68010194893606654997430422),(115,7969961814929628725395),(119,959366236432547868),(121,8301863595017074032776),(128,56630687752199),(129,1080983771162443888),(130,954862087519248519),(134,963850594338021462),(146,122060287959187),(150,118207298977924),(152,896320791733518471),(162,1769964133459124242),(185,1144005023517376541),(187,53330475032593),(201,77077876473534115019489430),(218,17614035657403322253988199937570127876),(219,10847144907794660253702),(220,2150158270771006118239627001348102),(221,218259904036963),(222,119687788433222472697184272),(223,3800452665382124576807),(226,126457864577158),(233,15089670863666976956420),(234,10773348923201055662084),(235,153826075036896165053637276562008182194217),(243,117109263999108),(245,76774648601684612236689440),(246,810742502202318980),(247,1026919682631073957),(248,42207309435414384064108294252191006752),(249,1026919682362613892),(250,9371779248292704477220),(252,2150098843603716459575852614696964),(256,122060220833942),(257,495452590436704303),(258,17614360195764928077432756408097587204),(259,262460819745340580137078677510),(260,1751951388109856789),(261,8117288054694178087052),(263,1121527164670107745),(264,311994441502579288907440308268),(267,1040432681274695830),(269,279808000370424893023302664236),(270,7315234848),(271,1035923583082487942),(272,1040492),(277,140202833797303),(283,1144007225158647840),(285,62129320009764),(290,1319612968828518444),(299,38085074311363111413989420),(300,7584055341),(302,1747412049991974916),(303,34088551882793),(304,7969952787933795229733),(305,62128782958640),(306,102266259734690),(315,9408924972660719100111),(319,10773389486384832880644),(321,8744747577974843482260),(328,30239925592079),(336,10847144930335655264275),(337,15089860038491833032708),(339,628924622976476608838943883300),(340,8781474434586324025489),(358,42207877481547381159018757182532493448),(363,56631426015279),(365,69825297244231),(372,3726683693039764267029),(375,55528894210053),(378,6789217066326187851933),(387,572019281593335895),(396,2150185511497016057562679470309420),(399,1148554810150944999),(406,88859848212345678522023959),(409,851279847053607069),(411,12685050012),(412,17047691390),(421,1035946126090887302),(422,105015642783906),(423,77077913371508819166044296),(424,140200551743650),(426,1148522920622260386),(429,98967322140813),(430,2271892349123781843721924651630636),(433,62128917037073),(436,80273342496835),(437,91812442480648),(438,6308945987),(439,7674732831760427630725),(440,16107004001),(441,887298196832829572),(442,896305396087570564),(447,1459221259950268420),(452,116561924366468),(453,125358017388676),(461,1013427027301343380),(462,262474421489161483201370275844),(466,126458200178887),(467,66498890031566696659361828),(468,77379554490087315038904480),(476,53332690051134),(477,1576329145255452749),(478,69825498636355),(479,15053020595190753755202),(481,923326993851793540),(483,32040260759357278010900486),(484,932334193106534532),(486,55617339886213690410459230),(487,986377388634980484),(488,22542538678277),(489,1031444175731146949),(497,9887945740058032709636),(500,9445818464106941358256),(502,16108069005),(510,38387453479846891496267846),(512,101167351906336),(513,69826572378191),(523,9408839390521353044118),(532,53331481591825),(550,13503584177088541343790),(552,53328461668369),(561,67627347927127),(562,14966907031),(578,1148550411231862941),(579,29140078370836),(580,572013783363805225),(584,4538408008819061309486),(588,436899197472735261),(591,53331481591837),(594,262472305979671133941301526556),(613,262472306053458114634320543810),(615,311992929939422362203222278210),(619,76774648687259604105543776),(625,9408843898519966613556),(628,463924643528065103),(632,67627347927078),(646,972865490509692949),(647,9408924968811891458255),(654,12147925126),(656,4021845122763840700453),(665,490917101146767368),(666,60480052543575),(667,34156176199688194714189870),(668,122602056810576),(670,17114521813),(678,9408924972660920205478),(680,1148550411634647238),(688,77379554490088964776173728),(689,74962256302693472711598151),(690,243207025469734916),(693,269902968640626434001976442908),(695,7305658333200229924999),(696,1148550411701772486),(703,13429734148748914294828),(707,15053034108739421585474),(708,16711942240),(712,279806488733480985624857468960),(717,243207025671061508),(718,8191340761509778399382),(722,9445881516150522241214),(723,1153061708514443439),(725,140203236507823),(727,131957436235919),(728,9372026980913873535142),(733,13221372005),(740,69521204589668200392867988),(741,56631157776435),(742,6174646341),(743,8523751479),(744,6789163015433608151173),(745,60480052420678),(746,3221463057),(761,1035947775090065607),(762,16711581748),(763,43985162919943),(770,80273342496881),(776,1148550411231936695),(782,8560329682331811217570),(795,126112335646474244),(796,140203706269879),(797,1769950938648330244),(798,1787965337157812228),(799,9408839379524223475862),(800,1751958533056086060),(801,1823994134176776196),(802,3800421136335905292304),(803,1842008532686258180),(804,454892702644117542),(805,1193490186344906756),(806,247727118442708998),(807,3318025),(808,423386197419933718),(809,3350797),(811,53332488618013),(812,3318037),(813,3350805),(815,3252503),(816,1148550411634647206),(818,1842001935952134150),(819,15101255878),(820,3350811),(821,3318049),(822,14315123785353289572356),(823,3219749),(824,3252517),(826,6778798157),(828,3252519),(830,3350823),(831,1769972931565568044),(832,14352044320389790793794),(833,1783483730447679532),(834,14499618272979467206722),(835,1819512527466643500),(836,1842030525603495980),(837,277330607474187983474303238160),(838,47833319546887),(840,140202162569366),(841,3350833),(842,8191322731717166416004),(843,55528894382125),(844,495452588557656105),(846,3252549),(847,3318085),(849,279806488954918483400961171522),(850,14942340130748496445506),(851,14610298737421724516418),(852,56825896815999337094086801),(853,756685010740740136),(856,3318111),(857,80273342496875),(858,1026900988382969956),(859,247607957088679772347728805894),(861,116558031536260),(862,1143994578694602878),(863,1080944183911415920),(864,963850593599782998),(865,47832917008403),(869,2150175606465212449601667782262828),(870,819735405523927094),(873,1035908187637710950),(874,1008886589873487968),(875,810728206269186100),(877,657604719426961424),(881,119860996194508),(882,55529901039657),(887,51131451678741),(891,1819524075559944224),(896,262463237560086321248075939846),(903,9445881505701738938530),(908,131399223705680),(910,1117012568181407864),(911,9408654724793481052317),(912,262472607989720066119327645728),(913,1013430327178879111),(914,140204444623079),(916,62129185398829),(919,9408960997608910422173),(920,59379735519302),(921,463922444504588329),(922,539806240029297679313022984283),(923,8302034751047588880529),(928,9408852910117267865652),(935,9408668240540165488790),(941,3691421716),(948,9445881505702342918306),(952,77077913146324988097437841),(953,959359089606967336),(960,508960090381574231),(965,62129185357841),(966,824251651279978631),(967,7584129041),(969,1035926876180766772),(970,972865490509791241),(971,14647138180723541983236),(972,10537312390),(973,8855473082259450224692),(974,17614360195764021198591594200123359236),(975,53881573171255),(976,824251100920053800),(977,6510190624),(978,131949919002691),(979,62129185398825),(981,1116972980930379896),(983,1842034377115516977),(989,20937491106743614927114551351960944662),(997,1819512527802261548),(1004,2150158270771006118244576951386156),(1009,8523210791),(1014,17614218290707897049534109230584750124),(1019,1148540514217672758),(1021,3959857188),(1023,391858251249393671),(1027,56631157776466),(1028,8523595838),(1029,572013784035156023),(1030,108313439240333),(1031,1148536666665377990),(1032,53332622811168),(1033,131401304367238),(1034,4685981961960171225126),(1035,9445881515601102094542),(1036,51682885394454),(1037,34088551882774),(1038,16711925975),(1039,17114800343),(1040,1013428675763421320),(1041,60480052568134),(1042,1148550411634614494),(1043,119308286689320),(1044,67625804152854),(1045,7969804170247281492020),(1046,1148519072331514006),(1047,140200082071702),(1049,8523143429417253658646),(1050,125358352932996),(1051,69827176415287),(1052,68010231742057156204273716),(1053,855770251199168654),(1054,9999646748),(1055,56631157776422),(1056,508950742586228783),(1057,262470492037476332793191841836),(1058,972863841108107399),(1059,972863841242349704),(1060,10537312308),(1061,101708449873960),(1062,7583637536),(1063,100617462079638),(1064,8302007697010540576904),(1065,69825498669118),(1066,1153061707440652496),(1067,572019281996005438),(1068,572010484828921878),(1069,69826572312624),(1070,14228316292),(1071,14905446623357610328096),(1072,936835043887792261),(1073,8188076061),(1074,3691421732),(1075,55529028624425),(1076,1040476),(1077,69822679760934),(1078,67077793423452),(1079,55528894382121),(1080,14647106643980540108804),(1081,42207532655818064223487422742362464392),(1082,628941247698974383220416757902),(1083,13540387581146570522690),(1084,9445881514501254799550),(1085,2271904730338006202848682145497134),(1086,495452589698629654),(1087,1035946675980648595),(1088,53332622835789),(1089,67627213692964),(1090,572010484829143110),(1091,34088551882790),(1092,463926291520200745),(1093,76774980719650129333895310),(1094,8523710556),(1095,69822679785510),(1096,62128917299232),(1097,1080989267109191734),(1098,62128917282848),(1099,633898146676441616215547707565),(1100,1148531716178313370),(1101,16711860310),(1102,2039860),(1103,8892267488468502978696),(1104,8188207149),(1105,55531511652393),(1106,120411020517526),(1107,38387896282777701094899756),(1108,8254824468),(1109,9194487876),(1110,7248584772),(1111,753747),(1112,122060556427421),(1113,140202431127709),(1114,572019281996005463),(1115,67404108418090684514402440),(1116,2576128490155799620174094440783916),(1117,981897982156111924),(1118,69825297104947),(1119,1148519072331563170),(1120,14610298722576773791788),(1121,140203706245310),(1122,117661570228358),(1123,30240126844950),(1124,454892702174330888),(1125,391843405627465735),(1126,17114267831),(1127,47833453846550),(1128,16711843940),(1129,8117526762517664342163),(1130,1071984270166900942),(1131,62870636653085369849487502),(1132,9371959419221404950654),(1133,6174449684),(1134,279253417023840293),(1135,72845455256526777146785932),(1136,981897982156013608),(1137,9371909852130196578344),(1138,86321730322579),(1139,117110270566547),(1140,140203706269883),(1141,594278926303732229409510375560),(1142,828762947488743560),(1143,314470321470415540720478142508),(1145,8117553784115428565140),(1146,91817744195637),(1147,972895729361330324),(1148,6789122477538799124550),(1149,1148545463832207567),(1150,2150187987074752483947930261454867),(1151,62128917299292),(1152,103915929829531),(1153,17114259637),(1155,8523595831),(1156,67626274054214),(1157,69825498636343),(1158,7969880749585170858117),(1159,34088820334630),(1160,7342632904284024488068),(1161,118207567093831),(1162,56630419439654),(1163,77380144799408473029337248),(1164,59243416400319521383055493),(1165,1819512527265333292),(1166,67627347927110),(1167,9445746394416664543327),(1168,8523726942),(1169,77380144799411771631329440),(1170,8188207205),(1171,130857386434599),(1172,8302016734450324963473),(1173,140754602934383),(1174,572019281995948094),(1175,140754603065407),(1176,101167352037399),(1177,53331683287072),(1178,62126970511368),(1179,62126970707985),(1180,463918595072901142),(1181,56631157776406),(1182,1013431976379195542),(1183,1080990368634232943),(1184,56630687973398),(1185,828762946817564807),(1186,1040432681274491015),(1187,60480052453414),(1188,549700692145365843807141281937),(1189,1148541614534877334),(1190,8254824484),(1191,572019282331623472),(1193,62129655119889),(1194,247607957420734679771917729798),(1195,56631627399206),(1196,56631627538470),(1197,8523726910),(1198,140754602934335),(1199,9445881505698315427862),(1200,6174449700),(1201,2150190453584401461496005454520324),(1203,7822234725107067043972),(1204,118207835963539),(1205,118208037290131),(1206,118209647976595),(1207,47834259185671),(1208,572010485097168925),(1209,140754602877111),(1210,463918594536169494),(1211,9408920467961177104544),(1212,8191210140627239051399),(1213,1148538315932745878),(1214,463924642386993193),(1215,69822679752751),(1216,391843407506776071),(1217,1144034165945630846),(1218,67405289081771745413832844),(1219,53199119357155448965939336),(1220,779215654804922503),(1221,508966137896763471),(1222,107),(1223,8523751525),(1224,876636),(1225,9445881505701805949078),(1226,753723),(1227,69827176046639),(1228,118761685827767),(1229,2271892347914856037619194541916176),(1230,1153061707239112815),(1231,572013782222954537),(1232,30239858483222),(1233,6778658893),(1234,56631425687559),(1235,59380540940324),(1236,56631426277455),(1237,59380540940356),(1238,1153058409375604905),(1239,8523595835),(1240,122407539720160235898421252),(1241,572024229395554336),(1242,8188108845),(1243,8523309088),(1244,53331616120840),(1245,77380661294707545201705110),(1246,1026940575633997924),(1247,1040432129303961663),(1248,9408956497308086419646),(1249,1148550411634589886),(1250,88859848225856477404135430),(1251,118210252169382),(1252,972895727079120967),(1253,8523726907),(1254,8892262985418631422092),(1255,8412683654554367066212),(1256,10805313564),(1257,2271899778577775274351287710793772),(1258,277332120402588641210264829996),(1259,1819512527466668073),(1260,981902380337037398),(1261,6778749005),(1262,753755),(1263,10804756496),(1264,91820294217736),(1265,2576128491365168170659189658861612),(1266,55530034888709),(1267,67103352950408152362049574),(1268,999917878961037335),(1269,72846045768535756489457800),(1270,1153061708514517214),(1271,122408425186410819356295234),(1272,122609976639614),(1273,1153061706366836926),(1274,140202162454711),(1275,906210194089666827543604756526),(1276,1148539964663324862),(1277,1080987069898653895),(1278,53332622442525),(1279,6510329873),(1280,122060219670551),(1281,1040450275608019079),(1282,52292129844532700460974216),(1283,66498484090639526938181777),(1284,8892267488468502978700),(1285,6493974569610130817159),(1286,423386197889835030),(1287,56631627604047),(1288,463924644199129120),(1289,2990405),(1290,990910679572848773),(1291,56628540227631),(1292,463901001544548359),(1293,463918595811434566),(1294,14462814868921438027822),(1295,7674638256168252850309),(1296,9150566960191495512184),(1297,1941596),(1298,1148538315999994054),(1299,8412683654553561759844),(1301,67103352923392055109140628),(1302,8302021209458690121872),(1303,69826572509278),(1304,62129789771824),(1305,92369111253032),(1306,7584186385),(1307,7584129092),(1308,572024229798355023),(1309,1843415),(1310,140200014823574),(1311,7584129116),(1312,122060287959223),(1313,7969822201690503389317),(1314,62129655521297),(1315,1035946675980648582),(1316,118759605018759),(1317,62129319985231),(1318,972878685320413319),(1319,62870636653085369849487496),(1320,6494042131851214160008),(1321,6789226047682825166935),(1322,6789122481387224572037),(1323,91816133959767),(1324,9445818464107209556049),(1325,972895730301067399),(1326,53332421566496),(1327,62128917159968),(1328,6174384160),(1329,7637744768020833730696),(1330,999917878961823879),(1331,1153061708313141438),(1332,8302034753247350751389),(1333,1153061707239252167),(1334,118761685901462),(1335,77077913344508114605703313),(1336,51133398310982),(1338,628941550004279310269401047166),(1339,1148550411231887568),(1340,7584202769),(1341,123152013983796),(1342,1071983720276738217),(1343,69827176546359),(1344,6641535016898080571444),(1345,8302007727800557535380),(1346,14905446627756126642193),(1347,999917878962151559),(1348,69826572509239),(1349,1148541065248735328),(1350,436896997912920086),(1351,69822679785494),(1352,9999654962),(1353,126457663250599),(1354,76775091539721760986349622),(1355,62129789599785),(1356,83021651173429),(1357,62871706577752443885592712),(1358,72845344589573134576918664),(1359,9999671349),(1360,6510067741),(1361,12818587677),(1363,972895727750643848),(1364,1035949974583173326),(1365,1040432681274646678),(1366,1013428675763691668),(1367,972895729294057607),(1368,1450046),(1369,10847144917140509089798),(1370,8523620381),(1371,614085967227608363418248200340),(1372,1117016417612955768),(1373,50581092057133),(1374,391858251249369095),(1375,6241755206),(1377,1144046262049292324),(1378,1810559),(1379,118209849516198),(1380,828762948495523990),(1381,8892344050210917433480),(1382,59928753053766),(1383,62129789739056),(1384,69826371133527),(1385,29140078297108),(1387,1148550411231936702),(1388,140202162503791),(1390,463901001544704022),(1391,7969714098256210960517),(1392,9445746396616225054880),(1394,9445818456959444779153),(1395,995412629462950021),(1396,60480052568151),(1397,10846928735012546469897),(1398,1144013269855076388),(1400,311992929976338370547801489474),(1401,47832447107091),(1402,7584129060),(1403,123155436830816),(1404,1148541614467629206),(1405,77380144799411770892746909),(1406,62127776063527),(1407,8191327264454791561351),(1408,69826371084375),(1409,2576128491667288936085707345477676),(1410,119311306784854),(1411,16711884886),(1412,1116979029250982008),(1413,252559716987521837668862312452),(1414,262463237744553761983627837444),(1419,837766848812695697),(1420,1819512527265275936),(1421,53332153065540),(1422,6510329885),(1423,69824827506767),(1424,1044962121572753543),(1425,119687567288493311217205314),(1426,110621398517234025747824702),(1427,104465954168998),(1428,130857387474983),(1429,69827176570927),(1430,454892702644117512),(1431,69825901322327),(1432,59926940893229),(1433,463904850171043881),(1434,69826572509246),(1435,98966181019700),(1436,463901001410486280),(1437,55528894308372),(1438,7969952807728964501637),(1439,8781690619454541864968),(1440,12819243040),(1441,549493036447842323),(1442,222109872562282),(1443,51682885427219),(1444,963883583311110295),(1445,549700692219197857197966205078),(1446,7969961814929762943112),(1447,277331515939669825596911108140),(1448,8523825199),(1449,140203706269744),(1450,56631426146372),(1451,101167352086678),(1452,1013431426018943123),(1453,262470492037476332793527459884),(1454,8486312982319238668340),(1456,83020040822866),(1457,968375085693042824),(1459,136349576364152),(1460,1810540),(1461,572019281996030000),(1463,12349530278),(1464,1819524075559919648),(1465,9150598490336890331256),(1466,262463237744567271133242507268),(1467,6510313489),(1469,55528357437448),(1470,262471398731841019023376564228),(1471,62129655382057),(1472,7583809577),(1474,884795),(1475,9408843900169234055220),(1476,1148554259388268664),(1477,7583809581),(1478,59928551669828),(1480,262474118076930293647676858374),(1481,1564704),(1483,67077793497165),(1484,62129789771856),(1485,1013431976379195575),(1486,9408956502256828285150),(1487,1819524075560099884),(1488,4685981961960171290686),(1490,12752183477),(1491,9187564043776003080376),(1492,982950687764386498554651525143),(1495,1026903737162039396),(1496,32038969428721474560229382),(1498,8523595823),(1499,8117540287059636330629),(1500,810727104273874977),(1501,62129655373872),(1502,7248191508),(1503,8855410050010434379888),(1504,9408915964910768808070),(1506,139648111247486),(1507,53332488618001),(1508,74962293160180313788874872),(1509,127005875363990),(1511,8117553768722064375948),(1512,17114800311),(1514,262473513614020486333089488900),(1515,262463237929061735117369688068),(1517,824253300950188182),(1519,9445854485756463677600),(1520,572013781216305193),(1521,837764099563708551),(1522,8523276320),(1523,314473646016437503046470615084),(1524,3468379714419549061124),(1525,9408843893572164190248),(1526,314468809833471633322033012780),(1527,571987392802971689),(1528,2150158270771006118239079124811820),(1529,810733701343641633),(1530,71334740861516989099909265),(1531,29140413947945),(1532,26391030841351),(1533,9150242665829321703544),(1534,122060220833975),(1535,9408668240540165521570),(1536,77077544224957611994587298),(1538,1463728157239992364),(1540,16712073328),(1541,6752319061932744146996),(1542,8302025743848468381841),(1544,8191286718314249896081),(1545,8301967182756507205777),(1546,62568921720526574835605640),(1547,62127776047141),(1548,860289795288826018),(1549,16711598134),(1550,1148540514217656372),(1551,1819524076030214176),(1552,7305671852795540676743),(1553,3959857172),(1554,51683154124822),(1556,123314344747336098625716290),(1557,92368641335345),(1559,26391030841361),(1560,7674566190327542120583),(1561,122406174444905658178486278),(1562,140200082071718),(1563,2069055869756977856147480488820776),(1564,463901001746030614),(1565,9445881516150925041883),(1566,463926292795285545),(1567,55531914207237),(1568,1153061707440677054),(1569,1002757728983297929059017834500),(1570,131398552559703),(1571,8892168410377017901201),(1572,968374535534575763),(1573,67626878091351),(1574,140754602672239),(1575,38085258972461381534007340),(1576,418863904819781661),(1577,6789122477538799657095),(1578,105009199374355),(1579,508963389520404559),(1580,2150190464164125894784522895507511),(1581,53332622827552),(1582,3020234784),(1583,418865005472260125),(1584,38217860739756093822885803305158148162),(1585,1459221260218761286),(1586,14499618258134516482092),(1587,2150183035314890539879303909785666),(1589,3210107297282891235332),(1590,127006345191559),(1591,279808000370411370678407462928),(1592,122602459422742),(1593,144296839149656701945826493130459018575876),(1594,4058747614811174461495),(1596,792721505079361671),(1597,126113435359428612),(1598,572019281996030039),(1599,85771571437601),(1600,26391030824965),(1601,1144014372185038888),(1602,36059609722020470617676920475280834696),(1603,69520835582720337681768598),(1604,6509895697),(1605,534855083523314634201018392686),(1606,36876406867773700033691694),(1607,8302021240249244057760),(1608,262473513614020486333089488917),(1609,13429734148748914237484),(1610,279253416621113366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731451,get4 s2731451 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731451 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9941558a510de9 0xcac13c83671912 0x9ee39c816d02ea 0x210c05f84290de9) (w 0x1eb43fe82870156 0x1dbc45187e88157 0x2bb20f2c1e503d2 0x9940a5816b0662)) (q (w 0x130420d80ab03ca 0x26542818983097a 0x12cc25584ff14c2 0x70439c827b092a) (w 0x12bc50a40ab8076 0x7c405587df08f2 0x7ac11b87550342 0x1f440b9871501ea))) (q (q (w 0xcd2055c7c1007e 0xcac13c81738bde 0x3d40ca816d02ea 0x12f429b41e58076) (w 0x8b427e8b7f15fa 0x200c05f82c10836 0xfc437a89eb014a 0x26543ef8983033a)) (q (w 0x125425784b30956 0x1eb401b803b03ca 0x79c3aa81950382 0x2ac3e0803f0fa2) (w 0x79601b81e6807f 0x2fc138803b0139 0x260c46c80a50186 0x28120f3c4ad094e)))) (q (q (q (w 0x1af41ad81ed013e 0x2f1409c80e901f6 0x11e40f281e7142a 0x65c0cd86f50fbe) (w 0x6543e0803f0e2a 0x7d453a403f8156 0x1bd43ef8479152a 0x70438a81970336)) (q (w 0x6540e082a683cb 0x5d20f3c1e501ea 0x76c0f4c16d1202 0x6540f3803b03be) (w 0x2b0a0f3c1e501ea 0x1bd401d81e313d6 0x1f7c4c1819d054e 0x79c25784b30956))) (q (q (w 0x79407a81950382 0x1bd40ce84d68077 0xfc01d82410106 0x114201dc7c10156) (w 0xf5c1bf403f8332 0x6661c389188157 0x15ba0f1c0f50735 0x27c43a88730536)) (q (w 0x12844ee86a683cb 0x1834137808883cf 0x19a4329814702be 0x2c7425e84f9077e) (w 0x10742508995007e 0x582044c7590ece 0xb40158669028e 0xdf458d8529077e))))) (q (q (q (q (w 0x51e25086568057 0x1d9c3ac802b0111 0x58c065815e8057 0x33c2cd81608113) (w 0x22427c8797168e 0xac001800707c6 0x10740f383bf0ca6 0x17f42bd857d028e)) (q (w 0x2654305860d0bae 0x1d8c3b38759007e 0xf9c45d40038942 0x2a0a015c48d080e) (w 0x129c45d40898702 0x10f421b88ba819f 0x58e2c58a6682c3 0x1bec0f3c2c50ba9))) (q (q (w 0x1c642a741eb8dbe 0x7c621c88ba83db 0x22ea0fac3e51175 0x144a11bc4350876) (w 0x90648b8afb1072 0x144c28c84d1046d 0x245c02180ce84df 0x296a067c47104de)) (q (w 0xb8c0fc426f8746 0x9ee21585bc84e3 0x22ea13ec14d031d 0xadc2e14287887e) (w 0xa6e2f5875c852b 0xe2a153c4790eb9 0xabe22983e50bd6 0x8f41d985490f25)))) (q (q (q (w 0x10242028085048e 0x4420d81611176 0xf9c2538069002e 0x2cdc09d8139055e) (w 0x1d7407480110352 0x5440a484b6802f 0x1dc36b8b370316 0xac05a807d0176)) (q (w 0x10e45dc408587ce 0x2ee08d846e816b 0x231211ec47308cd 0x1d72123c55100ca) (w 0xabe1f388bb094e 0x1cec1618073167d 0xaf418c42b78ed6 0x175c2fe85ff0566))) (q (q (w 0xace2ba886d0b86 0x1d641598a7d0ec5 0x10241f8841b0ece 0xadc21b86df080a) (w 0x102420284370dbe 0xabe3b58495055e 0x22c0b38b370315 0x2e743b742b3835a)) (q (w 0x1d842f88495060e 0xf9c15784430812 0x1d7a15bc76b0056 0xf2c25a82b7047a) (w 0xac157844313f6 0x21a43b742af87ce 0x125428489ed056f 0x2fca15ec2af0056)))))) (q (q (q (q (q (w 0x2d445d42d98956 0x106c3ae850305b2 0x1d8415783e7092a 0x27c0c540b5857a) (w 0xada157c1c500c6 0x123c08d82af12f6 0xf9c01584391176 0x106c05a8503032a)) (q (w 0x8f425a42af892a 0xabc22283cb080a 0x8f61f3802b09e6 0x46c0e281051455) (w 0x41457f42af8cce 0x8dc24782ae857b 0xac2828241019e 0x8f43b085090a16))) (q (q (w 0xaf40e240cf816a 0x71451282b6838b 0xac24a84a70952 0x29e20e2c50b016a) (w 0x1b7c407876f0f36 0x71445d81610be6 0x2d4067876b07ce 0x7144fd8466838b)) (q (w 0x71606783e70056 0x110c1e584730969 0xf9c06781c50a0a 0x140c0ca8976819f) (w 0x2a5a0e2c5b3092a 0x191462c82ab03ae 0xacc19d80bd1716 0x21445d840b13e6)))) (q (q (q (w 0x66c36f86fb1166 0x13f45e38635032a 0x1d9c3ac84f30a06 0x17c41f3802b0836) (w 0x16cc067875f0eba 0x125405a8765132a 0x5840f540858eae 0x2143b084af094e)) (q (w 0x102430f40858eba 0xac28484a71176 0x1d82067c75d07ce 0x106c04280cf038a) (w 0x7c2015c0b50056 0x66c36f86fb1166 0x125420d8503033a 0xac3b5875d07ce))) (q (q (w 0x2d62538236810b 0x1dac05a80850ec1 0x125415b875d0056 0xac2fa876c8057) (w 0x21620d85028057 0x1d8a05ac57516fd 0x1a7463140cf8bd6 0xefc15d81d2838b)) (q (w 0x292c05a85c30062 0x15d44d389ab0cea 0x1d9c3ac87630a36 0x1d742f584810836) (w 0x74e2c68ba0816b 0x3e422983771159 0x24f439180d9079e 0x124c2ba844308e2))))) (q (q (q (q (w 0x1c6c2f584e30ec6 0x16cc1e283cb0056 0xa4325807481b3 0xe340ebc3af0766) (w 0xb0406982151842 0x3741af87570646 0x64409c833b06ae 0x1dc08b8a49013e)) (q (w 0x17c43ac84790366 0x106c02380af0286 0x111c221802b0926 0x1d7c1e285b30796) (w 0x16ec3b140af81b2 0xf3c07c85eb08a6 0x110c0578479002e 0x1d7c1e283cb0e36))) (q (q (w 0x2d43b285b301b2 0x286200bc02b0eba 0x29445d40af934a 0x18541fd83ae816b) (w 0x30c2069c4c5083a 0xac28940d980ee 0x49c18741eb8a2e 0x7c607c8bb6824f)) (q (w 0x115408d8ac51055 0xe341d8421588e6 0x8de229837708da 0x1b5c11ec05b08d9) (w 0x8540f8823701d2 0x7c608d806908e6 0x11cc22a860f1055 0x3d442842158236)))) (q (q (q (w 0x1bec41e8846846f 0x46c0f88ab50483 0x7c610a876f08e6 0x7c60f88a3b0ec1) (w 0x25a210ac4ad1175 0x12ac45842af829e 0xade25085028567 0x2f3a15ec1db0089)) (q (w 0xaf413242d98956 0xf9404f80a30dae 0x52c58b80c5017a 0x24c38d81a302da) (w 0x1d9459a876a857b 0xc1e04f80c085e7 0xd9c195c26b0441 0xe6e38c86268663))) (q (q (w 0x5da10ac4a70429 0xfac1c441778686 0xfcc50d4389807a 0x47408986ba8747) (w 0xca41398c18878b 0x22842ed8bf687af 0x324c50980aa87c7 0xfee018826d0a46)) (q (w 0x3a204c52f18c1 0x3e2ac84770bd2 0x118422d85dd0659 0x231420689f8865b) (w 0xe0c04783ee8817 0x111630286be881b 0x16dc1ff848310f5 0xd7c30c8617051a))))))) (q (q (q (q (q (q (w 0x17ec30483e1131a 0x3e41e4445190d2 0x12b4470446f81d2 0x6a46474471894e) (w 0xa2c1ed8842891f 0x26541b383610c1a 0x176c43544b594c2 0x2c941f08876896f)) (q (w 0x120c2fd88690c12 0x20241ff85fb0c16 0x45c62944d192b6 0xe341d581ec89af) (w 0x14ac29385dd08be 0xeae2ec89b483db 0x14020d8c1b114dd 0x138e40884ff0d96))) (q (q (w 0x141617f8ab30601 0x1d9c284c5cf09a1 0x142e3ab83430eb2 0x190c446837b1719) (w 0x16644778687157e 0xd7c135860886f7 0x1e7c29882fc8a53 0x131c1bd845705c6)) (q (w 0x15a440486c312ea 0x4041c982f7000a 0x201c224837a88af 0x115c1a38613168e) (w 0x142b483930202 0xdf41d7437b85ee 0x100c1fb857f08af 0x2b32295c5690d4a)))) (q (q (q (w 0x14c655f888d07b6 0x14ac1fb85f70c79 0x116c224844b1086 0x2c0c363892108c2) (w 0x14ae34386890d06 0x14fe25384ad0e39 0x2a2a2a8c14b031d 0x136c5cd459f89c2)) (q (w 0x16ee272881c8b6f 0x8da2e7c1ab1825 0x13bc20b423788f2 0x66607f8198882f) (w 0x26ea2f9c56913a9 0x68c4a445f7801a 0x184e1c78a8c8c0b 0x32521b6c36d0f2d))) (q (q (w 0x12ec34a46198682 0x172653685c88c97 0x12d2020c0411219 0x9e40ba44b59322) (w 0x7a21adc35b03d2 0x7a2141c3ed0506 0x18b461d43ed901a 0xd5600683548ca7)) (q (w 0x1112331c4e11049 0x5340a48669802a 0x88413688648d2b 0xdd44cc86cc8d5b) (w 0x88459585368d7f 0x1b2e2fd84c9098e 0x1c662fe84830c15 0x7a40ba82790089))))) (q (q (q (q (w 0x149a13cc3e707ca 0x10d4318472384d2 0x7e221acae10a22 0xb8c2ed82f90a52) (w 0xfe416d473985ca 0x1e5e0ae886885b7 0x1e6e1fb83f51241 0x1eb614782970a75)) (q (w 0x20361d980ab0761 0x139c407c1a10b39 0x158626a85609023 0x145e28983e70a2d) (w 0x2bca40ec11b027d 0x285c639482583ee 0x20c62d0820e9057 0x232a41cc4e70c45))) (q (q (w 0x13bc0f248478092 0x135e0d384d683cb 0x214623a81151295 0x6e2436c4c31769) (w 0xe4c2988597106e 0x6e622584490bb2 0x18b4021874103d5 0x1d060d4876083d7)) (q (w 0x17f42bb821b0a69 0x86e305860d0bae 0x1d9415885a916a5 0x182c306821b0922) (w 0xfc43ac8259132a 0x149a10ac495042a 0x175c2fe82970166 0xfdc5c2892506be)))) (q (q (q (w 0x2dfc4d182c11462 0x2ce3ac87670aea 0x86e2c585a116b9 0x9661bc89a30769) (w 0x8ba1fbc38f1371 0xbfa0e5c1cb1652 0xe0c2294535919e 0x21ce1698c46906f)) (q (w 0x25f243ac1f10eb9 0xd0c55048778bbe 0x23162608c5a9163 0x237a465c91309fd) (w 0x15ac11048cf8122 0x2b437d456b90d2 0x1f401c86df03c6 0x114a46cc0f90272))) (q (q (w 0x12ec45348df958a 0x12b421d838f0a22 0x237c1bb838b0762 0xe2e2fd813900d2) (w 0x3a436b89bf09a1 0x6a44da88d90716 0x1d9c0f8875f0232 0xa9c2fd852f0eb2)) (q (w 0xa6c3b180b30ed6 0xe2e3ae876f0ec2 0xedc16d852b0441 0x1d9c05989b50be6) (w 0x21b456885fb0eb2 0x1d7c06784c3135e 0x14bc1c5875d03e2 0x212c555438b8ede)))))) (q (q (q (q (q (w 0x4641c5873b05ee 0x154c0ee861c8717 0x84c416838a83bb 0x7760ee8c008c3b) (w 0xaac167878b0dbd 0x84c1a782490ed6 0x1c6c1c581dd0ec6 0x15c0408c0a8f17)) (q (w 0x302a3c5c61d0f16 0x15d40f648d980ae 0x4bc09641ed8ebe 0x1dac08381ed024e) (w 0x7040ed88d9069e 0x7743b182130f16 0x300438d838b0c3a 0x212a096c38b0e36))) (q (q (w 0x4b617b812d0446 0x7aa097c07113c9 0x7763b082a70e82 0x4bc038838d0395) (w 0x3140fa8044825f 0x1b5c03e808b182a 0x20f447381a11166 0x1d7a0e5c1190df6)) (q (w 0xac1ad40038006 0x4b41c581cb018a 0x22c03e81a1107a 0x72e37d88e70dae) (w 0x7bc0f4844f0089 0x22c12081cb05a6 0x20f408c812d00fa 0x1bec47386d70342)))) (q (q (q (w 0x1b7c15f8c2e8397 0x1cec0fb82190396 0x31ac22d41cb825a 0xe3425d804708c2) (w 0x72c2a786270816 0x147c17b812f0006 0x1dac2d081dd0ebe 0x4b439d875d0166)) (q (w 0xa6c3b141cb8716 0x2b6454b41cb8396 0x72c3b5838b0856 0x252a096c12d0e76) (w 0x4840968761054e 0xe2c4e181cb0716 0xd5c0e5838b09da 0x3c456f412d8716))) (q (q (w 0x1b2c19f892c8397 0x7c43af8759116a 0x7763b587650eba 0x129463185d50865) (w 0x182c34d86af04d6 0x14c458186810442 0x13241a2879315d2 0x272c4908b010c2e)) (q (w 0x1d7c3b287590ece 0x16cc3ae81f10bf6 0x7b609681dd09e6 0x201c2ee89a50371) (w 0x7be3ac87671276 0x1b7c4ac807315d5 0x106c2208c630766 0x125415381a90a22))))) (q (q (q (q (w 0x1a04434867b0d36 0x7bc25d84c70d4a 0x1d643b387930a62 0x1d740f8875f05ee) (w 0x4b43b285970b32 0x77609681dd03da 0x20fc442804f0371 0x4b43b287931276)) (q (w 0x1d7c26187670eb2 0x130c490875d03e2 0x6e63ae81f10ebe 0x6e60dc81dd0ec1) (w 0x17ac51e8a570ec5 0x6e43b7812d0eca 0x4643ae81f10ebe 0x6e61d183be825b))) (q (q (w 0x12840eec4b50a05 0xa24146853a83db 0x181a0f7c7ad06ca 0x7d624e84fd07b6) (w 0xa5210cc3410c81 0xeac3e542418af2 0x265214aca0d08ba 0x7e4353829b892e)) (q (w 0x1a45bd83f704b2 0x190c14a8107026e 0x7f60fe8b470c7a 0x4dc591806904b1) (w 0x270214ac10710e2 0x12ec14a82ff0676 0x7f6097873903fa 0x176c2ef89b50631)))) (q (q (q (w 0xc0c180833d0682 0xa5626084bd052a 0x8c41df829b13ad 0x190c03483f704b2) (w 0x41c08582a3026e 0x7f457982950ca2 0x1bec09781a1107a 0x30f410d80030eca)) (q (w 0x1dbc3ac87670a3e 0x1d740f8875f0646 0x1d5c2fa873b0ec2 0xe3ae80cf025a) (w 0xc3b580b3019d 0x1d7a001c75d0e76 0xc0f880b39216 0x1d7409687610eae))) (q (q (w 0x33e21c82868007 0x2ca097c1bf107d 0x1d84096875710ea 0x108426084fc8167) (w 0xaf20dfc7610ed6 0x22ec04180930416 0x20f40ce88b30dbe 0x108424a85010eba)) (q (w 0x1dbc001876b037e 0x1bec0d083f10166 0x6fe3b084c1163a 0xb5404180cf1535) (w 0x22ec280819d0dbe 0x1d843ae88b3083a 0xfc4059876f0006 0x2c7437d81bf0342)))))))) (q (q (q (q (q (q (q (w 0x23f20dfc7610982 0x21c4323844b1282 0xe4c63a897483fb 0x1f2a10dc12d0eae) (w 0xc0c2ed8763136a 0x1d940db850500ca 0x1d9c30c844d0436 0x2cc3b780030446)) (q (w 0x16cc367867b037e 0x318a032c12d0eae 0x1b5c032845908ae 0xefc35281fd0046) (w 0x1274340869b0d4e 0x6fc24b87670eb2 0x1d5c001822309ea 0xeca032c761025a))) (q (q (w 0xcc0328395108e 0x4b43ab84bb09ea 0x1d8425086fb092a 0x30c04980b480cb) (w 0x68416a8083018a 0x106c21686df016b 0x19428080030ec2 0x1d74059876f1166)) (q (w 0x1963b084a10df6 0x1dac24b849d0b21 0x1d64096875700ca 0x1960df87610ece) (w 0xc11188190a09 0x4b43ab86a50cf6 0x125c24e806509ee 0x1d640df87670ec2)))) (q (q (q (w 0x17dc0498b8683fb 0x2a040b6421b83d2 0x1b7c10d80911312 0x41c459819d0c6a) (w 0x1254059876f0006 0x128441e86fb0eba 0x1940ca85f50ec2 0xe4c323802303fa)) (q (w 0x125c24e83bf072a 0x2d1c3b381bf0eb2 0x19427b812d0eae 0xa415141fd8ec2) (w 0x7f423083af0766 0x12741df812d0eae 0x6fc3ac8767092e 0x1d8403284fb09ee))) (q (q (w 0x22cc06780b48053 0xa40ce86df016b 0x12843ae86fb00ca 0x2cc3b780030ec2) (w 0x1dbc05a80028053 0x12f40f640658166 0x19437d819b163a 0x1d843ac8b770dbe)) (q (w 0x1963ae8029037e 0x75a05ac95f0c15 0x2d4085810908b2 0x10ac5bb84fd0976) (w 0x4b43ab87590c6a 0x2cc3b780030446 0x1dac01487610bea 0x21d43af400380ca))))) (q (q (q (q (w 0x11e40f540038006 0xc0d4875d0006 0x29fc1bd850a8053 0x7c43af85fb0a52) (w 0xa43b783430eba 0xc0a014c12d0eae 0xd0c0ff899f13d2 0xa400b876a80cb)) (q (w 0xac22983e5183a 0x2ce2fa876d0eba 0xe1c37d8b37046d 0x1a42ba876303ce) (w 0x1b7c16283b512a6 0x114c1bb80b302c2 0xa43b580030eba 0xa015c02b0836))) (q (q (w 0x5c45d40b38152 0xa43b58c1d0166 0x3e407486d701ea 0x17d43b6875d0056) (w 0x10f40f386de802f 0xc015883d002e 0x144200bc0290ed6 0x1d743b581ab042a)) (q (w 0xa400b80030ebe 0x29a2015c00309c2 0x79c37d84af09c2 0xa43b580030eba) (w 0x5e01586df002e 0xe3c2ec84491919 0x5c15380028057 0x205a001c8750ede)))) (q (q (q (w 0xa417940178796 0xc09687570686 0xa4297850a8053 0x2a9a001c003025a) (w 0x104402f40298352 0x2ce26e892280bf 0x2d626984dd13b1 0xd0c0ff84b70c2d)) (q (w 0xb8c1a38326819f 0x20c191412d8c06 0x23020b0c1390276 0x196407186c30682) (w 0xb40ea86730ce2 0x14e0298be8837f 0x2aec134836709ee 0x45c5d741d7837e))) (q (q (w 0x26f40f286b483d7 0x52c0a6814904ca 0x68c396883b0322 0x796049809103d6) (w 0x62404f80db0d69 0x61c15989bc81b7 0x1ad20f8c093014a 0x26f2094c8e70252)) (q (w 0x21620fec8b309de 0x4a6094877b020e 0x63c0fe82158fd2 0x22c0b480db03e2) (w 0x86e04981650346 0xa1e26a84df1379 0x1f1414ac12b144d 0x63c14387d30436)))))) (q (q (q (q (q (w 0x24c0d180db03e2 0x36e0b281690116 0x59627584e51379 0x36c194809102e5) (w 0x2e605c841881b7 0xe8414f82a500ce 0x534095801b0322 0x68c469816f0d6a)) (q (w 0x59405180db0116 0xa540c5412b8126 0x68c0b2812b02ce 0x4ae051808b0126) (w 0x8520b4c90b0ef5 0x26f43e9818b1132 0x59e25584af02ce 0x2e20b9c08b03d5))) (q (q (w 0x1014061405b80b6 0xa9414e805b00ce 0x6c0b98191053e 0x234c0b786b5029a) (w 0x22c04981a302ce 0x4ac3e280a301b6 0x22c14e81e480b7 0x12ac47940678146)) (q (w 0x16415481688173 0x19c0614059816e 0x4ac3e280a300b2 0xa1c3e981fd0fd2) (w 0x2e44de84070826 0x16c04981a301b6 0x1ad4473816880b3 0xa1c3f487d300b2)))) (q (q (q (w 0x4ac3e2805b03fa 0x63a02cc08b0126 0x273a02dc35109de 0x1dec48587c5055e) (w 0x1cb42a8818b069a 0xd340b440678296 0x4a40c440b78e5a 0x19c0b287c5016e)) (q (w 0x12bc3e9805b0fd2 0x164132814b02de 0x29404580910e5a 0x68c06d80b9137a) (w 0x1663da80f50126 0x16e42182b113a5 0x1ed2033c4b30f69 0x1fa403389bd1166))) (q (q (w 0x3940b6849510d2 0x52402c81a3014a 0xf9c20389bc816f 0x5b41eb848d0182) (w 0x62c072872d02d6 0x52402c81a3016e 0x19c4de40b783d6 0x624052818d091a)) (q (w 0x5b2033c1a30292 0x68c0f5806701ca 0x19e05b814900b2 0x280a05bc4ad106d) (w 0xb9413840b9823e 0x4a6088844481b7 0x1ab440481f51171 0x25fc14c412b8bf6))))) (q (q (q (q (w 0xc04147820482cb 0x6220b3c2dd1036 0x2d0a0b4c18d082a 0x9b4178416f85c2) (w 0x1c0a0f2c22102e7 0x139c2ce41eb8942 0x7f61c2801483e3 0x307a102c1a503d1)) (q (w 0x1e9c001421593de 0x9b62f380608437 0xe9a138c7a70e11 0x125445142878392) (w 0x2022143c287052b 0x10ac0a342998986 0xa6e0308c1a828f 0xe3c295429d8bce))) (q (q (w 0x1522151c8a7053f 0x1ed2152c5a3073e 0x3f44b342a78bce 0x1c640f640fd8e06) (w 0xaa625e8c2483db 0xace00a8ae7106d 0x6fa094c1290275 0x15dc02d42bd986e)) (q (w 0xaec30689950aea 0xbce24b84fc80b7 0x302218cc289186d 0x179c2f287b5131e) (w 0x7ac3cc88f6864f 0x21a4193862f0f66 0x179c3d88b071642 0x1eca194c5590642)))) (q (q (q (w 0xca4193862f1216 0x3a193c5e7053a 0xc9c2f285f911ea 0x3e2ac8321053a) (w 0xc9e215858b1731 0x26b43da87b3063e 0xce43928c090bca 0xc7e2ac85e7001e)) (q (w 0x1f2c085802d0c85 0x2bcc17582ed0d2e 0xbdc00288870602 0xc9c107430185ba) (w 0x1ed418f862b0f66 0x1c9460485e70bca 0x22742ac800f0672 0x47e08f8444801f))) (q (q (w 0xce2107c1951099 0xd04108431f8e4a 0x36c18143278686 0x36e17b800505fe) (w 0xca614e83430671 0xd3e23e83a917bd 0x26f21c2c5a910f1 0xd3c08188e10f4e)) (q (w 0x17a400184e10352 0x310439285e5070a 0x1f4a081c33b0c56 0x17942f487db0436) (w 0xca408187470e4a 0x1a42864103801e 0xa74081825e8437 0x40c2f387428207))))))) (q (q (q (q (q (q (w 0x47c2354103801e 0x40e081889c823f 0x47a194c5ef0005 0x98457a411f824a) (w 0xce2092c575115a 0x69c06c43859062 0xe2e2e380c481b3 0x97a1d0c0670889)) (q (w 0x242c18f43a78686 0x2f5a18fc103053a 0xbdc002825f1302 0x179415343a985ba) (w 0x3c3a2886f054f 0xe121d5c29d05ba 0x1554081829d0686 0xeae1d5889c870b))) (q (q (w 0x69c5248a430251 0xf9643387508253 0xc1f287a70e85 0x3c14e85e90bce) (w 0x220c30442a7854e 0xfde3e582fe87cb 0xc7e153831f0755 0x3944b443ab903e)) (q (w 0x36406083c30302 0x72c21f809308d6 0x11dc2dd811b11c2 0x7dc36e86f9054a) (w 0xc7c006888f04be 0x6740ca8aa10aaa 0x40c1af82ab06c2 0xa9c1c285e90006)))) (q (q (q (w 0xeac19c829d001e 0x40e0bb86e6801f 0x5de0518359031d 0x5dc38f83330d51) (w 0x1c7a075c0eb0292 0x63e0bb816b0122 0x30c05f82750139 0x2fe00d8668813b)) (q (w 0x9d62588b590952 0x132a05fc01f017d 0x12f4179429d87fe 0xa9e2c98536854b) (w 0xe6a18fc5eb0fa5 0x2cc430443398aea 0x119c5358aa8870b 0x21a40ae82ec8737))) (q (q (w 0x8621d5c2dd17ca 0x46452a4219867a 0x134c00b44058346 0x15dc6314017801e) (w 0x15ec35344078aea 0x38455e863d0d6e 0x18342ec85fd01be 0xb7455d860b0eb6)) (q (w 0x182c1f989088817 0x268442043f38816 0x104e2778bea8823 0x2e7a20ac4ef1821) (w 0x1c6426643318662 0xed451987948833 0x114c20d8377070e 0xe1e3a181a90a22))))) (q (q (q (q (w 0x65c4db821d1605 0x10861f084c9094a 0x65c10e829f13c5 0x320c08c880f0df2) (w 0x108440489af0676 0x18245a8886907c2 0x1b743aa84810bf6 0x10ec220862d11c2)) (q (w 0x1d3439f85110a26 0x1d1c0d48471104e 0x17bc1c28002853f 0x2c7c16d85e10a56) (w 0xe4c19644218bf6 0x1a1443d8677065b 0x99c1f582048867 0x17cc0f180f5174a))) (q (q (w 0x112424d88070df2 0x16cc3a6873f0866 0x108411043eb87aa 0x10841f588688843) (w 0xcec1ea874d0e7e 0x202419f83450686 0x23844048c831242 0x12ec27084d50eaa)) (q (w 0xa7e3a38471053e 0x50409c87a10645 0x10860d38ade87d7 0xa2c5698bf105d9) (w 0x13fa21dc36106ce 0x16c3a8444f892e 0x115e2f0838480b7 0x64439b809f0d29)))) (q (q (q (w 0x1aaa22cc5cf031a 0xa0446b840d013e 0x5240a5833504e6 0xa06049816d02ea) (w 0x52c0b883d70311 0x30c4060805710e6 0x3fc07686ab013e 0x3b604987170502)) (q (w 0x2de23c80f9016d 0x17020b8c3571071 0x25320c4c595132e 0x8741b3860904d2) (w 0xf5e21e8928866b 0xa206c5ed0005 0x3ec00141d983b2 0x3de07b800281f7))) (q (q (w 0xa18ec31d0005 0xc4c00141df83be 0xc5618a80028627 0xc8a0f0c1e10005) (w 0xb9c0f9432385ce 0xcde173833683e7 0xa199c3330005 0x25b400144679206)) (q (w 0x3be0778002891b 0xa256c51d0005 0x39c00144b18ee2 0x12d6521800281cf) (w 0xa082c2e70209 0x1c7c00144b7909e 0xbd617a80028997 0xa26acba50005)))))) (q (q (q (q (q (w 0xb9c0f440f381e6 0xd6e173835a83d3 0x9e21f6c2e707d9 0xb9c141427985ce) (w 0x58617381608507 0x81207ec0fd0005 0x4a4001420585ce 0x3ae07580028253)) (q (w 0xfaa001c18f0005 0xb9c140418f85ce 0x3b617380ec8503 0x972173c43f0189) (w 0x1eda104c209019a 0xb0c119425d801e 0x4160828a4c8467 0x17ec30b829d1011))) (q (q (w 0x1e6c16d83b2853b 0x7dc2b1852c87d7 0x7042b985c10766 0x254c217823106ee) (w 0xb0c03989350466 0x8ce11185b30be2 0xb0e11889270765 0x2fa272c5eb0f89)) (q (w 0x102a285c4ab0966 0xfcc27e450d8942 0x182c2b6850d0982 0xfce17b80050942) (w 0xe00181770665 0x13f60fc8bf90c85 0x15d42bc824504fd 0x8ee0e7823a848b)))) (q (q (q (w 0x6c626984a90361 0x1afa13fc3150619 0x21dc17e44a9801a 0x14360ff839305fb) (w 0x8b2289c26b0e45 0x12d2195c1c30656 0x7fc17e44b58366 0xcec4ce869885fb)) (q (w 0x70c299451d85fa 0xf2c25c8ae08387 0xf842bf43cb8782 0x14ce30586090973) (w 0x2ef229dc2c116d5 0x226c3e7454981ba 0x155610c866c8a9f 0x221a2acc2c5159d))) (q (q (w 0x2f522b1c293052e 0x2aec30685ff0aea 0x10dc04e456d8c16 0xb94087457f8782) (w 0xbf4435830300a2 0x1a0c2f9865f03fe 0x72425c42e58686 0x12e612a87fb170a)) (q (w 0x1be427f84c103d9 0x4c20f6c7450e8e 0x16d448e413180c6 0x116a2cec60d0c16) (w 0x13042c783990ba6 0x66c39f81ec8b47 0x55c25087470df2 0x138430841ed89e6))))) (q (q (q (q (w 0x16ee0f687470b53 0xe1c22984211069 0x27c23887730a22 0x1d440f386dd0b9e) (w 0x6a40c884f3104e 0x16ec27083570232 0xf4c41a43878b6e 0x78c06b85110082)) (q (w 0x22cc0d288270232 0x13841c386f9095e 0x1d2a020c35709e6 0x1d244e08627188a) (w 0x14f4020874506ae 0x11409a830c81af 0x3d41c180970566 0x7dc4ac874a812f))) (q (q (w 0x1aac1ab831118da 0x104c277835b012e 0xd5c19480d701ea 0x1be445988e70e92) (w 0x1154020874703da 0x25e19883608083 0x17ac1bb8a370e91 0x28404e40d788a6)) (q (w 0x6cc07a80f900ee 0x10dc1e0871708de 0x15f42bd87ec813b 0xd7c3a485fd08ba) (w 0x17ac30588af0c1a 0x1cfc3a681190e7a 0x28ec3a283f109e6 0x114c24a82ab020e)))) (q (q (q (w 0x15fc061836f013a 0x6cc04e84370272 0x17f453b805a813b 0x21a41af860b0eaa) (w 0x30342e784950676 0x1d3404e807d1466 0x6cc21b83f10e7e 0x12bc606405b814a)) (q (w 0x169202dc1b300b6 0x126c5f6409d8c5a 0x2743aa88690946 0xd843a882b90676) (w 0x1d340f381970baa 0x1b7437c83f10e7e 0x69421a40a180b6 0xca20d2c60f09be))) (q (q (w 0x1d24034809b031e 0x106c2e18575126a 0x78c0d783770a22 0x143c3a88c2b01ea) (w 0x12bc0d2875509ba 0x17c402d86dd0142 0x1d14279829e80b7 0x1d2204dc05b1476)) (q (w 0x2ef42ba80a18bd6 0x11c406b80dd01f6 0x11e404d805b0ea2 0x26e2fd82a280b7) (w 0x35e258808b1399 0x1a0c35288710551 0xcf43e5802d0846 0x10a4432875b0e42))))))))) (q (q (q (q (q (q (q (q (w 0x6741b083670516 0x10428f89d2831f 0x2e1424a8497118a 0x1cf412b8119132a) (w 0xd9c1b0828b031e 0x1d340ce8429066a 0x16c3a385f10e7e 0x106194860f0342)) (q (w 0x3b6259843f01d9 0x18fc1a8887311ad 0x10e44308a33082a 0x3b44708413014a) (w 0x1c5c2d980410dba 0x10645981a10652 0x17dc19d8ab111ad 0x6844308a33082a))) (q (q (w 0xaf443240ed814a 0x1cf4322875b0562 0xcec1ab8b8b06be 0x104c076841b13e6) (w 0x1be439f874d017e 0x9e2076c6dd0ea2 0x1aaa0c7c09300fa 0x524140818f18f2)) (q (w 0x5d40b681e904e6 0x1b7407684b30126 0x22cc0d080f50652 0x17c437c80410c6a) (w 0x6741b340ed80b6 0x1d440768175858a 0x1be402d87470082 0x21ec09784328083)))) (q (q (q (w 0xa9c0fa88090e9a 0x17ec3048869092e 0x1d1c568886d135e 0x26a076c73f00b6) (w 0x28e458f85e1070a 0x182424b82a701da 0x21b40fa8869135e 0x1d544718ad10bf6)) (q (w 0x115439f874d0082 0x7b4194805b0e8e 0x10602d874708aa 0x1d54020853d0e89) (w 0x4be25f844e81db 0xb410485210141 0xb7c3fd860b05da 0x2ad402085fb170a))) (q (q (w 0x28602d874701da 0xbac0e882090a41 0x6942ef82e8834b 0x17ac3a4845306ee) (w 0x11cc37c80f5092a 0x21ea0d2c0410e8a 0x2024477829701a6 0x1cf452084bb1242)) (q (w 0x263c2be81a50eb6 0x17ec39f874d0442 0xddc24b849d0142 0x12542f5874908a6) (w 0x3b455a86f901ea 0x1d14239805b0e8e 0x3b42fd860b0082 0x125c35240418652))))) (q (q (q (q (w 0x1042f3875280b7 0x28623a8a408083 0x3b62cc834512b5 0x274c5a783ff1395) (w 0x265c14484f0834b 0x82602f819083db 0x2e7c343859912b5 0x221c027881a84f3)) (q (w 0xa062ed8aba809f 0x1d0a03ac9ff00e9 0x13f434340418082 0x3192144c2f7000a) (w 0x141440d86770682 0xa7e16e80070192 0x20ac17d844b1281 0xb1a151c2f7000a))) (q (q (w 0x18dc347819718de 0xd841af86c310e2 0xe4c57482a30a6a 0xbdc0028a170202) (w 0xd0419e82888563 0xaf604f84ac8513 0x2c0a174c0330f55 0x28bc5cb89cb068a)) (q (w 0x17ec450858d166a 0xd6e581809a8663 0x1a4c1d98229058d 0x6942c3899b12ae) (w 0xe4c1358be70992 0x1a9c4cd81c4834b 0x165c26483fc838b 0x163440a42298f36)))) (q (q (q (w 0x236c648896084d7 0xd0c22842c7932a 0x221c1a082c686df 0x152a163c2dd1576) (w 0x8121c3c5471782 0x17441d43c184ce 0x30420b4c1a102d2 0x1a9404b43fd834e)) (q (w 0x25e0ce8429025e 0x102129c2530081 0x21a43e041e183c2 0x108e09084b68827) (w 0x227c2588a4f0995 0x10ce03087be8853 0x21fa03dc07b0081 0x45623b800f022a))) (q (q (w 0x27da127c24f0081 0x8942f185fb0922 0x1a2457981bb0da2 0x71c16e81b50d06) (w 0xc6444342258392 0x18845a083e88633 0xf960e483e487d3 0x10d609083150e9d)) (q (w 0x13c237c02d18f5 0x1eca248c81b08e3 0x4644a144bf8652 0x10343da44df862a) (w 0x1ec43db839312ae 0x65c373856f03ee 0x137c09b80fb0e06 0x2a44a28a3b074a)))))) (q (q (q (q (q (w 0x2a608c8315032a 0x46418a84ad026d 0x126c0d2835e874b 0x88419d84d116a2) (w 0x96418685fb10d2 0x1ee420687b5131e 0x1c0c0cb87b10f82 0x12b4556847908ea)) (q (w 0x46405483a500d2 0x2418a8467032a 0x278417a40a989e6 0x1a418a84b7061e) (w 0x464079800d0082 0x1e3435d40f3862a 0x11e40ca80f30ba2 0x21244728315155a))) (q (q (w 0x1c1a054c0a90232 0xbd463f86eb032e 0x4dc03e8037096e 0x3418a819501ee) (w 0x12fa01bc1190152 0x66c41e40f38152 0x1c540f5886881ef 0x3cc194819b08ce)) (q (w 0x1af43258808834b 0x2adc186833b11ca 0x227409b800d00ee 0x239436d4259862a) (w 0x69419482591286 0x3cc0ce80f7026e 0x2a418a8467032a 0x199a01bc0370232)))) (q (q (q (w 0x341b940a986ea 0x14ac1c9809a81e7 0x1c64227409b935e 0x26cc09789e281ef) (w 0x69608d8690825f 0x2d2077c0ef01f9 0x18ac00b40b589b2 0x3f62758a86802f)) (q (w 0x29520e5c1ad0395 0x48c4724259835a 0x3fe07f82b28247 0x3032033c01100cd) (w 0x15a410841ab8356 0xace2b38b4e8423 0x21ea1b9c00f1381 0x159c4e943a58ad2))) (q (q (w 0xc9e2b48326895b 0x7b200ec01d01d5 0x165415340eb851a 0x9162b3824483db) (w 0x1cd202ac13300a9 0x17ec5a841338902 0xe0d18002851b 0x8a2009c01301ad)) (q (w 0x71c0da40d78732 0x8a61908040836b 0x157402042a78bf2 0xb3e16780408643) (w 0x102168c2d10081 0x76402041db83b6 0xe662ad804083b3 0x10225bc5530081))))) (q (q (q (q (w 0xb5402044df8aae 0x8d611a804085ab 0x102165c2cb0081 0x90c02042c98592) (w 0x8e611c80408487 0x102041c0830081 0x1fc02040818102 0x1e603c804080ff)) (q (w 0x1020efc1df0081 0xc4c0204317862e 0x83610680408627 0x102109c2130081) (w 0xc74020423f847e 0x92e1258040863b 0x102124c2490081 0x934020425184a2))) (q (q (w 0x87e111821e8083 0xc8a0f9c22303e5 0x70c11042238446 0x9362f586ba8387) (w 0xc8e2cc82d70c2d 0x704275c8650651 0x191420d842889e3 0x10a60ab89df0106)) (q (w 0x1b044ac896305d5 0x269c366857d0696 0xda40e48c3f10ce 0x13f628d852f0d66) (w 0x1b044ac81f71869 0x13f4297834b062e 0x18f44ca868289fb 0x73c23780c90942)))) (q (q (q (w 0x1416432875b03a2 0x11cc421826116a9 0x178c3cf86c10bfa 0x19d435983691282) (w 0x128431b450f8a36 0x14ae06688af0a43 0x1acc1b485050a1d 0x74429580dd039e)) (q (w 0xb74057875b10ca 0x158c10140af8a36 0x1b5427e86cd015e 0x1b4a0e8c3290a36) (w 0xdd422281d10ae2 0x185432586c08407 0xdd42a2858b15a2 0xd2c36043758bf6))) (q (q (w 0x2bc366831714a6 0x74435e85fb0646 0x1ad427986d30a36 0xdd435e40af8bd6) (w 0x111405784df0406 0x2be27985eb0d6a 0x18b415889ed0da5 0xc044c1869709c2)) (q (w 0x1acc1d582dd0eb6 0x1e6c21d41d1888a 0x20bc1da81970d7a 0x15ec29181330db6) (w 0x2ef446d80690106 0x46406e882105e2 0xc5c3598369155a 0x2a436081d10d9a))))))) (q (q (q (q (q (q (w 0x11e40f1802105de 0xf2407980af0daa 0x1ad400683c3079e 0xa1c35a40218bd6) (w 0x843608473049a 0x13429086d48153 0x17841708479005e 0xa1c37288a305e2)) (q (w 0x1ad2057c1c910de 0x2a401080af0bd6 0x2a60368b748043 0x8635d80210651) (w 0x8a4190847d174d 0x3ce4cb868a815f 0x140c1fa871903b9 0x1bb20e8c4ff0267))) (q (q (w 0x82033c70900ce 0x49e18b8081024e 0x3120eec317158d 0x1fe04682cf00fe) (w 0x210a101c2d505cd 0x127426284f50312 0xb2c13241898bf6 0x2a4324424d85a2)) (q (w 0x46c0c940a99192 0xe0429641938342 0x27c10f42e78b02 0xc8e24d853685df) (w 0x35409f811d0041 0x4761c9893881ab 0x20ca1a5c5eb0fd1 0x821b4c2131262)))) (q (q (q (w 0xb40ea437580f6 0x19fc16f87fb05da 0x39401041d58cde 0x11b45368c868703) (w 0x4ec55783808787 0xe0601a8121027e 0xf263e98a370fb5 0x87a0eec21303b9)) (q (w 0xcec59943cf94ca 0x15dc352891a87eb 0x13f6305860d0bfa 0xdca1e1c1210785) (w 0x18a415345058676 0x37445480fa854f 0x2442287c125124a 0xc8415345218226))) (q (q (w 0x1d6c06e81248a47 0x12ec0fb89e68a8b 0xf362c683cd1916 0x74a104c20908d1) (w 0x3520e9c8571392 0x15c11e4469967a 0x49e109812680af 0x5240a58be30041)) (q (w 0x2bc211ec18d0322 0x12e401b455387b2 0x12922abc9b7132a 0x26d430581c50baa) (w 0x1b142ab827913ae 0xe4c59785310d4a 0x1e4419880d70bf6 0x9e624487790fae))))) (q (q (q (q (w 0x155e3c8821d0959 0xc941d9824d14b1 0x27142c588ef0096 0x17ec4ac8ae9136a) (w 0x65c2ab43258726 0x8842b98325038a 0xbdc30786330e56 0x35c59783bf0cfa)) (q (w 0x1f6c13c83930a62 0x16243eb87910662 0x9e4252860a84f3 0x17ec1c98b2f0a62) (w 0x9e63eb879101ae 0xd0c53f852906f5 0x9e62fd82790ef2 0xc96109831716dd))) (q (q (w 0x1eca2abc2790faa 0x2c0c04d455b8bd6 0x18241f087a7136a 0x1f4a04dc5fb0c16) (w 0xa3404d855b8ab6 0x155c25f8451067e 0x26e13c87d70f22 0x26c3bc879106dd)) (q (w 0xd0c284409b84f2 0x142607d87b284f3 0x1b0c50b831912a9 0xb7412f804f06be) (w 0x137c12843198682 0xc5c46645578426 0xa3c324855a8abb 0x1de42ae82ad06be)))) (q (q (q (w 0x1f7c3c884bf0632 0xfe422e456f8136 0x31c4313457388be 0x7541ff8a1c8af7) (w 0x1f5c4a38959100e 0x256453d856f0136 0x16cc18782130faa 0x1f7c18b874f04ce)) (q (w 0xc3a0eac72b0136 0x20b43ef457f8426 0x7522c3c1070136 0xe4c2c381f7122a) (w 0xc5c083857f0faa 0x84c08e87d483ab 0x2afc4ca411d83ee 0x1b2413386850cfe))) (q (q (w 0xffc2bd844d06aa 0x250449d858b0892 0x14821aac39310fa 0x155c2bf854d0102) (w 0x4741aa87d509be 0x1f5c395879103aa 0x26c3ef85b30ade 0x984055411d862e)) (q (w 0x191c1d983b10d42 0xe1c3ea81010726 0x20409a8021018e 0x1e44020806900f6) (w 0xb74548809b0fbe 0x1d6c01681c10f66 0x4743bc831d10ca 0x1a5c158404188aa)))))) (q (q (q (q (q (w 0x137c3e987d50602 0x1d6c01680410732 0x1f5c18e82dd10ca 0x1022020c11d0ef2) (w 0xec41d183fb0e62 0x70412480690766 0xbe415140ab8726 0x19d405584ea826b)) (q (w 0x137c3e987d50a36 0x16cc04d87910732 0x1043d9811d0ef2 0x2ac278824a8157) (w 0x4743bc87b30082 0x1f4c4ac87d48083 0x11fa055c39909be 0x4f42c4845509e2))) (q (q (w 0x219428481df15ee 0x5a20eac2530382 0xae42ea87070292 0xc0419d810b0d6e) (w 0x1bac16e8887118e 0x20c25f802115ee 0x1e440ea807b0102 0x7560fb8af30fae)) (q (w 0xb1c19a815d08dd 0x231c180810b0d6e 0xc7416e88650eb6 0x7dc57980ab03aa) (w 0x1e4408e87790082 0x41c0b440418fae 0xbd40a58351118e 0x1f7c39585d50e0e)))) (q (q (q (w 0x4760fb86eb0136 0x8d408e88bf0ef1 0x26c3ef872b0472 0x2bdc09d411d8556) (w 0x1560d0808100aa 0x1f4c3ea81cf0561 0x1f5c1cc84df0156 0x21943ad802d05ba)) (q (w 0xaac2ea87070996 0x1f7c39582d50dd6 0x10416582d10136 0xd4402a824e8157) (w 0x1d6c0e080dd0156 0x1c1c265814b10ca 0x1f7c5ff87790baa 0x47437582ab0136))) (q (q (w 0x1cac12682d50596 0x1fb202ac04105a2 0x112c38c83bb0ae6 0x1ac404d8791168e) (w 0x196407187d70f96 0x73c18087cb05f6 0x2ae432802d0fae 0x167c2ec8b610319)) (q (w 0x1ecc0df82e7070a 0x2ac3e986610faa 0x1c1c176835f0296 0x65c16e886506a2) (w 0x90c1b38779032a 0x15418e8317047e 0xb5416586eb023a 0x10415582d1049a))))) (q (q (q (q (w 0x26c3ef87d70e56 0xdf42be8b0c8083 0xf9402687fb05c2 0x1e440e4886f0dca) (w 0x10418f856f0fae 0x21bc18f40558f66 0x1043d980550bc2 0x1f2c4874041897e)) (q (w 0x152a02ac2b513ae 0x2e4204dc213096e 0xf1c18087290562 0xc455e84bf0f4e) (w 0x2bd41e485db0bb2 0x15bc3eb8791124a 0x156c2ba8b850a3e 0x161a018c0410fb6))) (q (q (w 0x315c2b987d50426 0xf742ec85fd1086 0x18343048729062e 0x1e4425f87a7146e) (w 0x15d45c2856f0fae 0x1de402087db0ab6 0x1e450540318062 0x248416b80188083)) (q (w 0x146c47786171046 0x73c29340198bf6 0x12ec39940798afa 0x4761c9851d0157) (w 0x5a603982bf1671 0xc0c1c6810715f1 0x75626c81ff0a3a 0x77e25384d30a29)))) (q (q (q (w 0x7c00d80150041 0x6e05182ee802b 0x7e03d80810041 0x1dd203dc31713e9) (w 0xc43e140818aba 0x8e63d783be846b 0x64a11fc1f71271 0x12840f584910676)) (q (w 0x1d6c50b802d0ada 0xb743db87bd10ca 0x64e3d9808106e2 0x10ac0bac1750c89) (w 0x8d43db87bd0f62 0x157a0c9c0810326 0x786124825103c2 0x23e2121c1d905e9))) (q (q (w 0x133c41e81a107f2 0x1e8c24184a103d6 0x92e21588910a06 0x17dc4c982430e05) (w 0x18d412581950336 0x17c422a89f10236 0xbdc002800d0c1e 0x64c3de8371063a)) (q (w 0x5d43d841938102 0x1edc3de842b0326 0x520bac7b30102 0x7c400a4193953a) (w 0x20c5b141f1882e 0x138c50788428497 0x1e8c07b833d0aaa 0xb7450b8361066a)))))))) (q (q (q (q (q (q (w 0x9463ad8865005a 0x20c19d8a9d03e1 0x1b9c381849105aa 0x9440ca819d0336) (w 0x1dd4432875b0236 0x1edc3c487b900f6 0x255c0f588ca80f7 0x1ed40ec81f705ea)) (q (w 0x10d42118037061e 0xc74393840d0242 0x1e240f581d084a3 0xd8428987ca83a3) (w 0x284407b86a506ce 0x1e8c20687b50a36 0x92a07bc7890f72 0x6740cd86e7107a))) (q (q (w 0x9443ba80f7032a 0x1edc0ba807b063a 0x1b9c214870280f7 0xd72125c19d0336) (w 0x23140f78a5d0812 0x7be1c983350f46 0x20c18b840501a9 0xb427c8be881ab)) (q (w 0x21943ad81010c8a 0x1b9c38180d50eea 0x7bc0ca819d0336 0x3da06ac7890f72) (w 0x35423387750496 0x17c403d847f0f62 0x1c9c0ba85b30c1e 0x26c40b3407b8f6e)))) (q (q (q (w 0xd8419e87cb0aaa 0x1eca06ac865066a 0xc5c5a6407b80f6 0x5d6270897681ef) (w 0x1f620f7ca3b00f5 0xd7c2bc82970b1e 0x92e1628a3514f2 0x1dd43ad80dd0051)) (q (w 0x214423a801f0142 0x6a40ba402989b2 0x2bc45a38b7c8143 0x2afc12586450746) (w 0xc64016856d14e2 0xb74080875b10ca 0x13cc30780a10eea 0x1ec41c987890f72))) (q (q (w 0x8fa0bac7bd0f6e 0xcec186830b020e 0xe4c189803706c2 0x101c2bc8c04847f) (w 0x312a125c42f146a 0x16d4538860915e2 0x92c32284270b3a 0x1e243dc8c750b1e)) (q (w 0x7dc4a3424b8726 0x191404185b903c2 0xd7c15582c50dce 0x8fc3ba831d0496) (w 0x1ef4279860f0be2 0x1ec403d81750f6e 0x45c409417583de 0x1b8c408827d0362))))) (q (q (q (q (w 0x6bc3168afb0c4a 0x2ef204ec4e1013a 0x29400a411782e6 0x6c626c8ad682e7) (w 0x55c04e8c550c6d 0xe8c322409d8f62 0x35462f81970816 0xb404e870301be)) (q (w 0x1e243dc88650eb6 0x132a04ec7b10202 0x31d206ac31d0486 0x4da0b1c33b02c6) (w 0x1b9c0418acb057a 0xd841af81970556 0x14d4083831d0352 0x27406a870302c6))) (q (q (w 0x18b404084e10b4e 0x7bc3d883930e4e 0x1ee03d81750f6e 0x20661182b31779) (w 0x69c40884150029 0x1c0c0cd81d0813b 0x11742b984cc82c7 0xb740eb41758bfa)) (q (w 0x7463ad8865005a 0x20b20ebc19b0931 0x1ec1098121062e 0x84c18b8c3483c3) (w 0x8fe109854683df 0x90e31684d913d9 0x8fe26f85a1047d 0x4460a08111003d)))) (q (q (q (w 0x68c04882cf0189 0x94626f85708497 0x38c24882190ca9 0x94e14f8219805a) (w 0x27c42d5870f04ce 0x1ec297800d0c1e 0x1d6c0b181570f72 0x18d44b9877510ca)) (q (w 0x1ea13ec7b30be2 0x23142c841ef83de 0xa5e0cd81d7093e 0x98c19e821d064d) (w 0xd8c52285590a02 0xa8e0ce82c50862 0x94a158c0410f31 0x21943ad81d1039e))) (q (q (w 0x55c0f78775039f 0x14bc13e87b102c6 0x9f63d987b900f6 0xa8633c82a10c79) (w 0x151c02e80831539 0x23a40f88191049a 0xcec4f881a111f6 0x34307811b0922)) (q (w 0x58c0ab875b10ca 0x7843ba84df0b42 0x17603d827d0f66 0x78603d823f04f9) (w 0x14bc0e7c3f3039d 0x1ec43d987b900f6 0x1760f0877500ba 0x152c1c38063061d)))))) (q (q (q (q (q (w 0x23b2031c213096e 0x1b9c06e81b30106 0x1ed42ba878f177a 0x17418b822b00c6) (w 0x172031c07b0f7a 0x1ffc5c840298052 0x24941808b850bb2 0x8120f0c5750e52)) (q (w 0x6fc29682670712 0x7043dc81570506 0x1552102c7b501ba 0x1c0c3778c5f066a) (w 0xb42b68495040a 0x1ee418c87bd0eb6 0xb7417587890f62 0x6a40f087b5096e))) (q (q (w 0x1e243dc852f0632 0x1ec01487b10f7a 0xa6031877500ba 0xb7417581e10aa9) (w 0x174331802880c7 0x16ac06a402980f6 0x183c0b189f100bb 0x1ecc014807b001a)) (q (w 0xc7441e812881ab 0x17c423f82a30dce 0x1ecc0b181570f7a 0x354014807b0a5e) (w 0x47a094c1ef0eea 0x1b9c18e8475096a 0x10343da87bd0f1e 0x47e014812909b2)))) (q (q (q (w 0xe3c20f898b08b5 0xdf44b782a10d4e 0x22b42ec85fd06f2 0x10343da8575124a) (w 0x1e243dc807b0a5e 0x1dd408f87b10052 0x35208fc7bd03de 0x35603d811f0486)) (q (w 0x68412884650275 0x58c18e884900ba 0x47c06a85f108fe 0x1ecc006807b0052) (w 0xa603d811f0cc6 0x84202ec95d1665 0x2b3c131822d0526 0x47e0d68a0681ab))) (q (q (w 0x1082094c92b159d 0x4a43de41e18236 0x1ef430782c113e2 0x1ecc2f886350052) (w 0x7d41ce41299476 0x118401185d90896 0x41c1e282a908ba 0x313456741ef8f72)) (q (w 0x17c431a82c1040b 0xd5c01487b30f7a 0x892115c7750423 0xc6419e84c11872) (w 0xb45f4852b08de 0x1d6c43282971702 0x8ac16e8bf71302 0x1ef409487b10f66))))) (q (q (q (q (w 0x89601487b90f12 0xa2412280d5168d 0x41c06d8411067a 0xb0c03480710272) (w 0x9045bf87b70b16 0x10ac08e8acf08fe 0x18d43d887b90c1e 0x1dd40d088490be2)) (q (w 0x1ef40b182c10422 0x4a43d98029044a 0x139c0a6800280e3 0x11140fe83ee81ab) (w 0xf5c04f85070b0a 0x24422c85cf013a 0x29c1198b4b0dce 0x204409487bd001a))) (q (q (w 0x4640c681490322 0xa403884e112ee 0x65438184e10c46 0xcec3d387b506ce) (w 0xa43de80711702 0x36e06882ec814f 0xdfc346859b0c7a 0x1a9c578869d06da)) (q (w 0x2a5c2df83db083e 0x183c24088c30b16 0x166c06d8564823b 0x206424d87ba81b7) (w 0x53617688db0bc2 0x22bc30586b902e9 0x53406f815d0c76 0xf540fb8bf901b6)))) (q (q (w 0x183c08e80bf0622 0x2e0419d87a706ce 0x2fc0e38c80817f 0x79c37381190b9e) (w 0x1ee45c0833b014e 0x1ec403884f30f12 0x1dd401487bd0252 0x1c6413187ec814f)) (q (w 0x6d43588b470776 0x219418c833d0f96 0x29c16e8bf71702 0x13cc3c487b90c1e) (w 0x1ef409487b100e2 0xa43de82c10052 0xa788ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,631416521395984781813470076980),(2,1491011),(4,67),(5,972878684649226273),(6,163),(7,2040039),(9,631422265453848430383857705012),(10,14631420108),(11,1148554810285105371),(12,2576128494085657147204922440630316),(13,1035919733248090153),(14,77077212075463598836686900),(15,9799016488),(16,9798992004),(18,26391030702085),(19,216195324652363781),(20,140201960611880),(21,34155364511419905811628078),(24,15033172055),(25,122060555919507),(26,972878685320429701),(27,12281348129),(29,17047003262),(31,6509797393),(32,6493974569610130808872),(33,77380144799408472895103136),(38,391858250309730311),(39,34088551882759),(41,28412966742138080242868228),(42,14905446623357677412390),(43,118761685328007),(44,1026907036435193956),(45,122407650382625126744686658),(46,77380661294669604869021737),(47,15436669071),(48,16711844023),(49,153825244188229535802678376907749548425220),(50,67103352950395507508174889),(51,1026901535856230416),(56,1148549861408931961),(58,79792683186276180993032196),(60,55531914305581),(61,1148544363044741160),(63,7674624745369370665000),(64,33853612640327070627758100),(65,9731907624),(66,114905475416096),(68,8449622214436684669076),(75,4685950429614276362257),(77,1040457421293019176),(78,9408758316379996864657),(80,1148549861811691703),(83,1148549860603388025),(84,2150185501824428796421192739340292),(85,1004359347591372841),(86,2751701009),(87,136905372737576),(88,100616455241791),(89,77380661380305078804144288),(90,1148541615004549206),(91,123709353992325),(92,127008090284167),(93,14899929286),(103,572017632728244265),(105,572024229395554372),(106,77077101404006355901227060),(107,69825901289551),(108,114358941220999),(115,7969961814928219332660),(117,69825900978223),(118,8523669551),(119,81922609283100),(121,2576168110887181696817338991837200),(123,7969961814378463428648),(125,14295408692),(126,118761685901447),(127,8043753310768690602117),(128,56630687752199),(129,7822068075424689610793),(130,65289816507427531120500789),(134,963850594338021462),(136,7969822190145027342376),(138,16711868563),(139,3557138452),(143,8117490733720443977873),(145,100615851245715),(146,972894627433422949),(147,8523364136588206456872),(148,1148549860804952185),(149,2576128492272010163367046256451637),(150,69822948237338),(151,21103969149529793234096127398755270688),(152,109414159147143),(153,436901396831813664),(154,262474421378372920821372215300),(162,1769964133459124242),(163,7584096285),(176,614083548195143307569361199157),(177,14228357217),(178,38387453335714109019439118),(179,17614360195764928077464281604348329988),(180,56628540153873),(183,549493036447866899),(184,140754602909879),(185,119860458823823),(187,9408839372927153684625),(196,21103786607843360406032374410059923500),(199,517520899773209454755183632437),(201,596752992993573569665619337352),(204,69218862224589580804358277),(210,17114521798),(213,1013430876934627473),(216,1148550411231879358),(218,2150150837085366486082543937691666),(219,10847144907794660253702),(220,1010191112391524742975638306882),(221,218259904036963),(222,119687788433222472697184272),(223,2150183032291100057640057381814293),(225,571986292754423816),(226,18611342124023834695230299157373141008),(229,972863841242325125),(231,32040297792475706180411432),(232,262473515053051177715343097884),(233,65289927034751441219412030),(234,633902377437118297076432035881),(235,53332421566493),(236,95118829191208),(237,95118829854760),(238,127008022913064),(239,77380661308244186030014624),(240,972895726945312901),(241,123709353918621),(242,69822545502228),(243,7583539217),(244,66497266479428222669914165),(245,116558702321757),(246,38387564236884622717763642),(247,64079820628006499047424087),(248,9408758316380198248598),(249,1026911433608568873),(250,67076719624269),(252,2150098843603716459575852614696964),(256,122060220833942),(257,72845344517507293060857896),(258,9445881488105458638896),(259,262460819745340580137078677510),(260,69521425955105634350530710),(261,8117288054694178087052),(262,100617059360808),(263,10805452841),(265,127005875298344),(266,314470926044037348120746016800),(267,1040432681274695830),(268,262459913014073369969427652626),(269,972865490508750857),(270,7315234848),(271,1035923583015108649),(272,1040492),(273,1116994424627699753),(276,16711622696),(282,15034138720),(283,1013427024684040328),(284,279806488733480985624857493553),(285,508963389520125997),(286,549702807765550169408197017732),(287,1148550411634270248),(291,9408924972111030304974),(292,6789194543930004275240),(293,7674624743720103247912),(295,8560118003803140194344),(297,2150187974379776855267828742455317),(299,38085074311363111413989420),(300,828748653166469253),(302,16711843942),(303,34088551882793),(304,7969952787933795229733),(305,62128782958640),(306,102266259734690),(309,572019281995743270),(310,2039991),(311,1040450275608289415),(312,8412417921279389409308),(314,1080987620459790493),(315,9408924972660719100111),(316,572015433637969975),(317,62129789829217),(319,104465886789684),(320,67626139557933),(323,972894624278814761),(326,1040431),(328,30239925592079),(330,121502813298729),(332,69825498636350),(333,16711843894),(334,314468810054886610900305330238),(335,262474117966281354402810994707),(338,53332421566544),(339,9408961006405808750632),(340,53332421566486),(343,118210050556051),(344,53198639728294335588958248),(345,33853944789819433645621292),(347,53331682918429),(356,97318524297256),(358,42207877481547381159018757182532493448),(359,97318390079528),(362,132503030603816),(364,8080633258976881049740),(365,8523472967),(370,172882053839387663550061946579649674182697),(372,74961592161353974550659192),(377,53332622925904),(378,6789185535631103860788),(382,463909248687333417),(384,3911164655021236592678),(387,7674638256168252833927),(394,12416639028),(395,12416639016),(396,391849455156371503),(398,12415565864),(400,136905372803112),(401,279807395538526155540900724765),(402,15503646760),(404,1744948),(405,571986292754423846),(406,10847149437785720930344),(408,4685981959761148174402),(409,851275997957562420),(410,3557138464),(411,12684853301),(412,9408839381170336342096),(421,139652271947876),(422,105015642783906),(423,9445854485756463653024),(424,140200551743650),(429,172882053798822849178794006654440054308908),(436,69822255308792517060386856),(437,91812442480648),(439,69825834008631),(440,16107004001),(441,1148544913606688958),(442,80273543823400),(445,4685972950911551987756),(447,1459221259950268420),(448,65289927187904618030145686),(450,67073766473773),(453,636374026791797746632246788232),(461,9445881510103007035607),(464,72543961599320227121758308),(465,56630687965263),(466,277332120254960645426268094510),(467,69822679785513),(468,262469584494457799543472930820),(469,69822679785501),(476,53332690051134),(478,69825498636355),(479,15053020595190753755202),(480,68010194627861838033231917),(481,8486475169636157948087),(485,77379554463063518116839580),(486,534855083523314625403381751911),(487,69521425955105633276846121),(488,22542538678277),(489,1031444175731146949),(491,1013429777154580625),(497,62125964107817),(498,59380406329385),(500,77380661380312226703450144),(501,8523472904),(502,544753163228583965060530044981),(505,3579060193707361107997),(506,860244157368016937),(507,14905446623357744545814),(510,999912929481638033),(512,101167351906336),(513,69826572378191),(516,2555860939762476901350322098241602),(518,1876020),(521,17047388252),(522,9408771827179080302737),(524,1576329145255452750),(529,118209782341684),(537,14228578424),(541,262470492037476332792856182804),(546,131951194325124),(550,13503584177088541343790),(551,53332622925856),(552,69825834008638),(555,67075779764269),(561,67627347927127),(563,17114259508),(564,7969952807730508202120),(567,166648580919173126),(568,18740379584585983353610261),(578,1148550411231862941),(579,29140078370836),(580,572013783363805225),(582,118208037281844),(583,1013430327178862800),(584,2287643992259031171093),(591,53331481591837),(594,262472305979671133941301526556),(596,7969961794035753451574),(598,277331515718263861816842534956),(600,77077913128302342915104820),(603,128108608659496),(604,13429734139950069620777),(616,4685977456161453523006),(618,12752183348),(619,101165003055239),(623,132506789404712),(626,117662039179350),(628,463924643528065103),(638,279806488807267956421399281708),(642,1148544913606688831),(645,1080985420899664029),(646,463918594536169513),(647,118761550913637),(651,9445746397715736666272),(654,77380661294669605875671081),(657,1148554810352140328),(660,8187789357),(664,8523456582),(665,1639377342089166892),(667,34156176199688194714189870),(668,122602056810576),(669,572019281996029993),(670,17114521813),(671,9150598491986426708088),(674,7969952768692341628981),(676,10000105525),(679,14362280022),(680,8191210155471317213326),(681,2555846082366163945044986089291842),(682,262473513798528459466831339524),(686,17114259496),(688,9445746396066469290144),(689,61026586763311),(693,38387305914903150207713308),(694,2292174756308216689737875060989956),(703,1040432681274490920),(708,16711942240),(717,243207025671061508),(721,508963389251969103),(724,140203907621047),(727,131957436235919),(728,9372026980913873535142),(731,123709488275639),(740,8486475169634144403604),(741,56631157776435),(742,6174646341),(770,67102135271651103778979985),(777,53332153065494),(795,126112335646474244),(796,140203706269879),(797,1769950938648330244),(798,1787965337157812228),(799,9408839379524223475862),(800,1751958533056086060),(801,1823994134176776196),(803,1842008532686258180),(806,247727118442708998),(807,3318025),(809,1148550411634614491),(811,53332488618013),(813,3350805),(816,1148550411634647206),(817,140203907670241),(818,1842001935952134150),(821,3318049),(826,6778798157),(830,3350823),(832,14352044320389790793794),(833,1783483730447679532),(835,1819512527466643500),(836,1842030525603495980),(838,47833319546887),(843,55528894382125),(846,3252549),(847,3318085),(849,279806488954918483400961171522),(850,14942340130748496445506),(851,14610298737421724516418),(856,3318111),(859,247607957088679772347728805894),(862,1143994578694602878),(864,963850593599782998),(865,47832917008403),(882,55529901039657),(887,51131451678741),(891,1819524075559944224),(896,262463237560086321248075939846),(910,1117012568181407864),(919,9408960997608910422173),(920,59379735519302),(941,3691421716),(948,9445881505702342918306),(960,508960090381574231),(967,7584129041),(971,69821203193877),(972,10537312390),(974,17614360195764021198591594200123359236),(977,6510190624),(978,131949919002691),(979,62129185398825),(981,1116972980930379896),(982,56629546967087),(997,1819512527802261548),(1009,8523210791),(1019,1148540514217672758),(1021,3959857188),(1028,8523595838),(1029,572013784035156023),(1030,1459221259547115524),(1036,51682885394454),(1037,34088551882774),(1038,972895729361354888),(1039,17114800343),(1042,91815059841043),(1044,67625804152854),(1046,1148519072331514006),(1047,140200082071702),(1053,855770251199168654),(1054,9999646748),(1057,262470492037476332793191841836),(1058,972863841108107399),(1060,10537312308),(1062,7583637536),(1065,69825498669118),(1066,1153061707440652496),(1069,69826572312624),(1070,14228316292),(1071,14905446623357610328096),(1073,8188076061),(1074,3691421732),(1075,55529028624425),(1076,1040476),(1077,69822679760934),(1078,69825498636335),(1079,55528894382121),(1080,14647106643980540108804),(1081,1085469776657268881),(1086,495452589698629654),(1088,53332622835789),(1090,572010484829143110),(1091,34088551882790),(1092,463926291520200745),(1093,76774980719650129333895310),(1094,8523710556),(1096,62128917299232),(1097,1080989267109191734),(1098,62128917282848),(1099,633898146676441616215547707565),(1102,2039860),(1104,8188207149),(1106,120411020517526),(1109,9194487876),(1110,7248584772),(1111,753747),(1112,69825498374173),(1113,140202431127709),(1114,572019281996005463),(1115,67404108418090684514402440),(1118,69825297104947),(1121,140203706245310),(1122,53332153065504),(1123,30240126844950),(1127,72845455256526777952116878),(1128,16711843940),(1130,1071984270166900942),(1133,6174449684),(1134,279253417023840293),(1138,86321730322579),(1139,117110270566547),(1141,594278926303732229409510375560),(1143,314470321470415540720478142508),(1151,62128917299292),(1155,8523595831),(1157,69825498636343),(1167,9445746394416664543327),(1168,8523726942),(1170,8188207205),(1175,140754603065407),(1177,53331683287072),(1179,62126970707985),(1181,56631157776406),(1183,1080990368634232943),(1184,56630687973398),(1191,572019282331623472),(1194,247607957420734679771917729798),(1196,56631627538470),(1197,8523726910),(1200,6174449700),(1201,2150190453584401461496005454520324),(1205,118208037290131),(1208,572010485097168925),(1212,8191210140627239051399),(1216,391843407506776071),(1218,67405289081771745413832844),(1219,53199119357155448965939336),(1222,107),(1223,8523751525),(1226,753723),(1227,69827176046639),(1231,572013782222954537),(1234,56631425687559),(1236,56631426277455),(1239,8523595835),(1243,8523309088),(1251,118210252169382),(1254,8892262985418631422092),(1256,10805313564),(1260,981902380337037398),(1261,6778749005),(1263,10804756496),(1265,2576128491365168170659189658861612),(1269,72846045768535756489457800),(1270,1153061708514517214),(1271,122408425186410819356295234),(1272,122609976639614),(1278,53332622442525),(1279,6510329873),(1280,122060219670551),(1284,8892267488468502978700),(1291,56628540227631),(1295,7674638256168252850309),(1296,9150566960191495512184),(1297,1941596),(1302,8302021209458690121872),(1308,572024229798355023),(1309,1843415),(1310,140200014823574),(1311,7584129116),(1315,1035946675980648582),(1316,118759605018759),(1318,972878685320413319),(1320,6494042131851214160008),(1321,6789226047682825166935),(1327,62128917159968),(1329,7637744768020833730696),(1334,118761685901462),(1336,51133398310982),(1339,1148550411231887568),(1346,14905446627756126642193),(1348,69826572509239),(1351,69822679785494),(1352,9999654962),(1353,126457663250599),(1355,62129789599785),(1356,83021651173429),(1358,72845344589573134576918664),(1359,9999671349),(1361,12818587677),(1366,1013428675763691668),(1367,972895729294057607),(1370,8523620381),(1372,1117016417612955768),(1373,50581092057133),(1375,6241755206),(1380,828762948495523990),(1381,8892344050210917433480),(1383,62129789739056),(1384,69826371133527),(1390,463901001544704022),(1392,9445746396616225054880),(1394,9445818456959444779153),(1396,60480052568151),(1400,311992929976338370547801489474),(1401,47832447107091),(1406,62127776063527),(1410,119311306784854),(1411,16711884886),(1412,1116979029250982008),(1413,252559716987521837668862312452),(1420,1819512527265275936),(1422,6510329885),(1423,69824827506767),(1427,104465954168998),(1429,69827176570927),(1430,454892702644117512),(1431,69825901322327),(1434,69826572509246),(1436,463901001410486280),(1437,55528894308372),(1442,222109872562282),(1443,51682885427219),(1444,963883583311110295),(1451,101167352086678),(1453,262470492037476332793527459884),(1456,83020040822866),(1459,136349576364152),(1460,1810540),(1464,1819524075559919648),(1465,9150598490336890331256),(1467,6510313489),(1470,262471398731841019023376564228),(1471,62129655382057),(1472,7583809577),(1474,884795),(1476,1148554259388268664),(1477,7583809581),(1480,262474118076930293647676858374),(1481,1564704),(1487,1819524075560099884),(1492,982950687764386498554651525143),(1496,32038969428721474560229382),(1501,62129655373872),(1503,8855410050010434379888),(1508,74962293160180313788874872),(1509,127005875363990),(1512,17114800311),(1517,824253300950188182),(1520,572013781216305193),(1522,8523276320),(1527,571987392802971689),(1530,71334740861516989099909265),(1531,29140413947945),(1532,26391030841351),(1533,9150242665829321703544),(1534,122060220833975),(1540,16712073328),(1547,62127776047141),(1553,3959857172),(1556,123314344747336098625716290),(1561,122406174444905658178486278),(1562,140200082071718),(1569,1002757728983297929059017834500),(1570,131398552559703),(1572,968374535534575763),(1575,38085258972461381534007340),(1576,418863904819781661),(1579,508963389520404559),(1581,53332622827552),(1582,3020234784),(1583,418865005472260125),(1585,1459221260218761286),(1587,2150183035314890539879303909785666),(1598,572019281996030039),(1599,85771571437601),(1602,36059609722020470617676920475280834696),(1604,6509895697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2731451 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eec306855308b9 0x15e42ec85fd16fe 0x8c205fc2c11142 0xbec5d44027804e) (w 0x21744bc802081b7 0x5361318418823b 0x53422e802b08c1 0x1f2c34186b101b6)) (q (w 0x1ec416084f30f72 0xa43c487bd0252 0xd0419e80710c1e 0x1a9a015c0a70eea) (w 0x2eec30680db07b2 0x15e405f85fd16fe 0x13cc3dc802b1142 0x1c405387750582))) (q (q (w 0x1e243de81290f62 0xb041af860f0052 0x1c02015c0290f7a 0x692038c001004a) (w 0x9fa02fc19100be 0x6c401540a78242 0x1f401040bf8676 0x4a603e8a9c81b7)) (q (w 0x7fc17e8a010605 0x5d616e8bf6829b 0x13b409081ad00bd 0x176276805c80bf) (w 0x58c644805f0dcd 0x1dd43d983570052 0x21cc094811c80bf 0x7c40a481690dce)))) (q (q (q (w 0x68408d863f031a 0xa4015800d0676 0x27c40148163029a 0x1edc3d9805f0c1e) (w 0x52406d80c480bf 0x26421f8873013e 0x18fc0c88605031a 0x2660d18119013a)) (q (w 0xac0068c890dce 0xd5c01487b302c6 0x272094c77501b7 0x87c51e409d8232) (w 0x24c50481ef01b2 0x1b9c00a81a3087e 0xac64484e709de 0x4a40b184bb0f6e))) (q (q (w 0xa43d987b10eea 0x8643ad412980be 0x2ce20a6c86502ea 0x47437382bf00de) (w 0x68442e818d0292 0x15442f40238046 0x8c19d850c80ab 0x1ee462e80550c86)) (q (w 0x4040ff8af30f12 0x1f40c940238052 0x1dc4c340138026 0x474010835102fe) (w 0x212400180d50026 0x67437384b1003a 0x55c0a68023032a 0x1ee4015800d02c6))))) (q (q (q (q (w 0x4a43db81ff15e6 0x17c3d880290f66 0x17c3d881290156 0x27c2001c0290f6e) (w 0x26140b640238c1e 0x274611809301ba 0xaac15681ad04ae 0xd9c24a841b0676)) (q (w 0xcd427f850106c2 0x12ec3ba87b90c1e 0x1560148c890dce 0x4e43da80691659) (w 0x19a02fc47f048e 0x84123816d052a 0x2a74060807d0302 0x3643cc805f0556))) (q (q (w 0x13bc04e843f0126 0x1540ca83570232 0x17c464486e70046 0xac001816302ae) (w 0x1dd406d80290f66 0x237202ac77508ce 0xc01188650a0a 0x1982011c02900aa)) (q (w 0x71c3da83a9104a 0x1ec443281750392 0xc3dc802b0046 0x3212001c02900aa) (w 0x211403b83330122 0x474010835906a2 0x354258801d0026 0x4e0d08849001a)))) (q (q (q (w 0xccc077818102d5 0x24c50483070182 0x139c2778015087e 0x1b9c0d184b10026) (w 0xc0b181571912 0x1ecc014802b001a 0x1dd401585a90007 0x18b405f81d48027)) (q (w 0xa4009802b0006 0x741c987b0803b 0xc31684e10a3a 0x4e00980290056) (w 0xc00986630f6d 0x124443240038056 0x7629e80028027 0x318a009c0130eb5))) (q (q (w 0xc5c1e140238d3e 0x1284099402988e6 0x17ac384402b963a 0x17e2f5877a80ab) (w 0xa015c19b0055 0x22b43bd40678bd6 0x94c3ad406f9126 0x2e12055c8650056)) (q (w 0x1a8205fc255095a 0x3d408f40c18cb6 0x36607c802081ab 0xcfc43481891121) (w 0x1f043dc87bd0576 0x120400e836706c2 0x3c435e40db8012 0x743e040ef81ca)))))) (q (q (q (q (q (w 0x9ec1f0821481e3 0x140c1b880f1127e 0x3e621580091122 0xe7c44884bb0175) (w 0x36c00a87bd01f2 0x22441b882148177 0x2405d83d501e2 0x48409b40bb8f7a)) (q (w 0x12c1d840db862e 0x26dc04b80f28097 0x3e62fd8367066a 0x3e2061c1730185) (w 0x1ee400480f98b66 0x1ee407c411d898a 0x3c408e8501083a 0x30a05dc0bb0012))) (q (q (w 0xb54061c1a3153a 0x10e400a40f18106 0x30e16a8a9d0186 0x7a07cc3170619) (w 0x158c30d411d8292 0x4740c6411f8692 0xb3c15880da823b 0x1b9c1a680830122)) (q (w 0x3e40068195033a 0xd0c00940db8242 0x1dd400e87c102ae 0x1c0a06dc0bb01b6) (w 0x2ee05d80db0336 0x36e54b8c4f1701 0x2d12058c0b11179 0x2a5c1f0859300b6)))) (q (q (q (w 0x1ee43de842b16fe 0x2cec299405b8f82 0x1f041a286890d8e 0x121c2d987b9003a) (w 0xee445e40f98176 0xbb42ed82df01f2 0x2ec00487c100b6 0x21bc15940f9803a)) (q (w 0x2a4159412997ee 0x271c0fb832b07a2 0xcec19f812905c2 0x2022099c5fb0c12) (w 0x127414681330772 0x2402d85b301f2 0x743e087b90176 0x1a7c1bf80d280b7))) (q (q (w 0x21bc36281c7095a 0xb7c5c284b90ff6 0x125c24e85fb04aa 0x16e02d877481a7) (w 0x8f207cc2131059 0x34045809106a2 0x7c0d0881c8267 0x30a0a6c229022a)) (q (w 0x3c437940c38346 0x1722078c41b085a 0x2c1407a811b0342 0x25ac010416388aa) (w 0x2e453688a501fe 0x115458280f50236 0x12840b1c71302c6 0x17ac3f341698f7e))))) (q (q (q (q (w 0x7ac583814c82d7 0x5360b484550bce 0x1c220b1c1630f7d 0x219c468416981ea) (w 0x179c0b9c4330eea 0x5360a684a102c6 0x58e26b82590041 0x5fe23b831b0701)) (q (w 0x68e0d081938242 0x6961a18a9903a5 0x6c621b843d0029 0x16220e9c5e70f6d) (w 0x1f720eac14d1476 0x5360a681d51476 0x2fd20eac2c914a1 0x5920f7c581087e))) (q (q (w 0x5961a4829115fa 0x7c625984ab0029 0x21a20fec9cd0e39 0x341324211829a) (w 0x87e006834c842b 0x2f6a112c00d05e9 0x341a8422b801a 0x8ce0068768845b)) (q (w 0x26211ec00d10e5 0x3a400f400d801a 0x90618b857e8133 0x1efc108853d1009) (w 0x4ec072801e8423 0x9643d540e5827e 0xf9c174424389ae 0x92c5318443031e)))) (q (q (q (w 0x63e58482cf0266 0x3ae0fd80eb0461 0xe6a0fdca3f0fd1 0x2a122c4d90c56) (w 0x8a423b85030236 0x1ef42158115003e 0x8440a685e70017 0x1de409083cc8497)) (q (w 0x1f543ed87df034a 0x8a423b800f0496 0x14f400541a58422 0x8440a681a50b12) (w 0x69643481fa8017 0x17940d288691005 0x3c0a6800b048a 0x222a005c21108ee))) (q (q (w 0x27c0d388eb0a72 0x172407780fd00ee 0x1bd40d386570e2a 0x9745f0811b16ee) (w 0x10ac007847705ee 0x68c38540778bce 0x64a077c00f0efa 0x1e1c38a86f5035a)) (q (w 0x195c0778b770a76 0xf3203bc42b00ee 0x2f843bc81210636 0x11dc03b87d50fbe) (w 0xe9c3f94077801e 0xfd410440ef801e 0x3bc08d84db0352 0x8440058477001e))))))) (q (q (q (q (q (q (w 0x41401a844481df 0x1fa42f5820f02fe 0x1e1c090831b0f4e 0x45423b80ef10d2) (w 0x534108800b00ee 0x3c5f087ee80ef 0x3bc136878281df 0x2c10880771006)) (q (w 0x1f4a005c211103e 0x179c20940778b6e 0x97407ec53d01df 0x148c314805c820b) (w 0xa6c082847701de 0x534108800b01fa 0xc1400d81908017 0x84c25b85468037))) (q (q (w 0x3be143816a80bb 0x35207ec01f026d 0x242c40240d58a16 0xda2082c00b0f9e) (w 0x1fc42618115862e 0x210a0a6c7cf18fa 0x16545c0833f1102 0x17ec450892105e6)) (q (w 0x20040a684030856 0x201426187f90f52 0x2c3e781050f0a 0x36607480d8829b) (w 0x239c07e40e9813e 0x3d418b81190342 0x20142618b1c81fb 0x2fea0b5c00b0f9e)))) (q (q (q (w 0x27ac0f8417f80fa 0xb4c54e81fc8327 0x68e07a82d903d2 0x68a0d2c3530599) (w 0x20ea0c9c4f30326 0x87c10a809f0296 0x64c04580910f56 0x1efc473817f034a)) (q (w 0x27fc37989df0232 0x4143c288050986 0x534279800b0f9e 0x110a082c16b0e26) (w 0x76c53180450706 0x116167807f011a 0xa1203fc08f0405 0x52e04681db1446))) (q (q (w 0x1c7405181530429 0x69c1fe8191031a 0x5ec0428a1e829b 0x5dc1978214810b) (w 0x52c116814d010a 0x128404181a700fe 0x50c0af407f85aa 0x27c020818b010e)) (q (w 0x1c7404a8202810b 0x28c0a78151042a 0x69c1fe8191031a 0x2140108b930106) (w 0x200416a807f16ce 0x69c19b84a1028e 0x41425d803f0de6 0xfe58e819b02ae))))) (q (q (q (q (w 0x1fc203fc19b1099 0x41456e83610a0a 0x21616e819b09e6 0x1c741ea86a51631) (w 0x36409b817f02a2 0xff40c8818d013e 0x12ec0cd87f90f52 0x2c3e784c1097a)) (q (w 0x7e2043c107034e 0x221c13385ff038e 0xcec116886305d6 0x1bcc0428109010e) (w 0x1fe43d484bb1912 0x1e143df82dd020a 0xfc111800b0f9e 0xe2c31c403f963a))) (q (q (w 0x8cc0a6808f087e 0x1f41ab8119034e 0x5c42e288c2810b 0xb4c0468155018a) (w 0x4403e808504b6 0xd5c08c81a7031a 0x91c0f982848023 0x1c7400d80950b06)) (q (w 0x20bc51e8215047a 0x44010814f02a2 0x6440c680a3013e 0x322437981a7082a) (w 0x55c03f8801066e 0xfc2ae811906ae 0x2c72008c00b020a 0x21f2008c0110976)))) (q (q (q (w 0x16bc1c98191020e 0x4438981a10fe2 0x162c00587cf0976 0x12ec082862506e6) (w 0x6e5c984f30c6a 0x11404581d50429 0x6842a8819116ce 0x16ba01fc0f50106)) (q (w 0x18d4312803f06e6 0x41400887130f7e 0x6140c7403f89e6 0x2441678041017a) (w 0x20c01fc03f045a 0x12ec00d819d0de6 0x1c4c0d0810509e6 0x2244400401b8022))) (q (q (w 0x68401f401b8036 0x6c0ce86f30106 0x13cc08280110e26 0x7a413988b6807f) (w 0x3d425980d502da 0x1efc020c0930342 0x20c01f8b8909de 0x41400d819d0de6)) (q (w 0x97a00dc0110e26 0x414567858b125e 0x1e1427986350582 0x10201fc8010036) (w 0x188c3df88e702fe 0xd5c08c809d082a 0x21340ca819d0de6 0x200400d8635007e)))))) (q (q (q (q (q (w 0x4438984f3020a 0xd8454283668037 0x130425e803f8d4a 0x1fe04180c2808b) (w 0x1fc37980450a01 0x1ea445980f11266 0x4438981050ff2 0x1efc00587cf0036)) (q (w 0x21e3d186a4810b 0x2c643d484bd0982 0x2c3e78785010a 0x82c121408d8ff2) (w 0x1c740f881070126 0x3d40d083f10c26 0x27fc22786f3010e 0x1ea44598b19011a))) (q (q (w 0x1c4c04282230ff2 0x2c08287cf0022 0x1efa042c7bf0f0a 0x1c4c082807f1166) (w 0x674379801b0022 0x27340f84087810a 0x90c31f8033047a 0x64a019c0f50266)) (q (w 0x1bcc0ca807d0116 0x44389801b033a 0x24c259816c80fb 0x1eac01981491712) (w 0x3d426b807d16ce 0x6c0088713020a 0x2140ce86f3032a 0xce3df80870446)))) (q (q (q (w 0x1f6008871301fa 0x2740bf80930325 0xd5c4738c890de6 0x1c4c00d80330342) (w 0x1efc03e81050022 0x12844ed803e8023 0x50200dc4c1097a 0x1a0a019ca4901b2)) (q (w 0x6c448f403f90e2 0x2f940cb86f3120e 0x11e438981a90ac2 0x1efc31880110fba) (w 0xce203ec785100a 0x124c54f816102fa 0x6a4288841b0362 0x1bcc5b4847909c2))) (q (q (w 0x20043f3857503ce 0x1f43c287130f7e 0x1efc2f580110fba 0x14645708a2080fb) (w 0x11e40d786310ac2 0x1f7403e81e3095e 0x1e3c3f340858022 0x14445b985eb0de6)) (q (w 0x6bc40088b309c2 0x443ee84af08f2 0x4e203ec07d010a 0x1f43df4085823a) (w 0x2b2c074816080fb 0x6a423c82d50106 0x10c2b08bc8810f 0x6a423c862d14ee))))) (q (q (q (q (w 0x29429f85108117 0x20c5658087030e 0x65c379844105aa 0x6a4045880517ca) (w 0x1f7423c807d0f0a 0x2f2428840878022 0x2dc01e8ab905b2 0x78c25781af08f2)) (q (w 0x239400f403d81ea 0x1f7401e8b67046e 0x21c38980f50022 0x11a201ec7bf00fa) (w 0xc5c0d48aad0132 0xf43df807d88f2 0x7a01ec0110fba 0x3e405040878226))) (q (q (w 0x1efa045c3170232 0x4600887dd08f2 0x4401e80ef0f7d 0xf60c088ce8023) (w 0x1c443858c7d0e29 0x1f4455a8704811b 0x23c4fe808c811f 0x246008800f0016)) (q (w 0x242049c42b056d 0x23e005808f0986 0x23404780931005 0x2340cd8011001e) (w 0x3c005854f0062 0x2c2a7408d8022 0x8a423d8032811f 0x6c37840338106)))) (q (q (q (w 0x8a42f28bbf0fca 0x6e23d819b0fea 0xd0419e80e1007d 0x2b74443875b02ea) (w 0x2c743de801b03fe 0xb740a387ef0fea 0x44007808f000a 0x6c0a387828037)) (q (w 0x6e008808d17a2 0x1144ef80330db1 0x1c3437f81eb093a 0x213421588950a02) (w 0x41c10d875a807f 0xcc1608add1672 0x65463f870308f6 0x3c38582dd007e))) (q (q (w 0xcc5e886fc8067 0x2c00d87050e22 0x8d200dc08d0022 0x74a00dc01b0016) (w 0x2a243ba4033801e 0xd3c1eb8446807f 0x5c27088550796 0x1f040d4847d0c56)) (q (w 0x4401985e7007e 0x9b400840178036 0x30240084017802e 0x4200bc0170037) (w 0x14dc4a740338bce 0xd1419f8403098e 0xfe16088b5166a 0x1160d0811101c9)))))))) (q (q (q (q (q (q (q (w 0x319a046c5eb0fc9 0x15dc306408f8726 0x2462158009011e 0x23e2158a5f011d) (w 0x24e019825d0021 0x2404784f70121 0x1a6c2d18680811f 0x23fc179849d18c6)) (q (w 0x10ac1c98009011e 0x2c2a78235131a 0x8ec1fb408f8126 0x1a9c35282dd10e2) (w 0x1841be83790eea 0x10ac62b8525054a 0x146c2ba80330022 0x24049808f131a))) (q (q (w 0x23e005854f046a 0x6a022c0dd0089 0x1143ad401b811e 0x1843ba847d0452) (w 0x6c01980170022 0x11401f8092808b 0xfe005854f0012 0x125413a83f109f9)) (q (w 0xa6c23e81750e5e 0x2416087b90f82 0xcc00d8045007e 0xcc3de8011002e) (w 0x6e1468700802f 0xcc3e0880b0535 0x44005854f0126 0x2ec461987ca807f)))) (q (q (q (w 0x7fc443834102ea 0x18627a8c66808b 0x3c3db847b054d 0x24ec2a7400f8642) (w 0x311430f408f8016 0x44314800b0a9e 0x42c3264091802e 0x2c7404780958212)) (q (w 0xa6c2a780910976 0x2c00785e50f6a 0x4400b803f0066 0xbfc1548b5a801f) (w 0x12f42608408807f 0x24022864c811f 0x2b7408581090f72 0xa6c04982dd001e))) (q (q (w 0x2c2a780110066 0x440b980ae801f 0x3c11a8033002e 0x158c0b2400b8016) (w 0x1124578400f85ba 0x5e24b87808023 0x3c08f86010d45 0x1e9c272400f9656)) (q (w 0x1162f586ec8067 0x23bc42187ad12b5 0x35c597853103ca 0x512048cc230726) (w 0xd840ac80cb0916 0x4b44d786770eb6 0x13c0078b91036e 0xb7443583431716))))) (q (q (q (q (w 0x13e004836e801f 0x166c22f801108c1 0xa3c1188bf9075a 0x36c12b841f084e) (w 0x945c083e30012 0x743e340118582 0xc3e040938fe6 0x1e1a050c00b013f)) (q (w 0x882051c777003a 0x1f8c11840a58afa 0x1f5a057c5fb132e 0x1e4205bc56915a2) (w 0x743ef40bd877a 0x743fe40c38f86 0x316c35240c58f92 0x32e24f897113de))) (q (q (w 0x11c417f40d58336 0x39616e83470ff6 0x3560cd80d50ded 0xeac3ad847110c9) (w 0x26da074c343151e 0x125c4f1884309ee 0x1e2077c5fb1472 0x13a45be40f18a36)) (q (w 0x73455f85d70bb2 0x21940848abb070a 0xe4c16e81010eb6 0x18f40cb81bc81f3) (w 0x1b0c1b0835f0c9a 0x2194016879d026a 0xb740808a170eb6 0x1bbc2b541058012)))) (q (q (q (w 0x24435280ef173e 0x14c4597886901da 0x182076c39301ae 0x24ec4a088af157e) (w 0x1842e540ef8726 0xe4c46d82ed00c3 0x1adc03089608213 0x424064839308de)) (q (w 0xeba085c00901de 0x476212849d0b9a 0x47e2fd84571109 0x2cbc04887970ad5) (w 0x20a41c2409181ae 0x3e61c982dd01f2 0x1b432a80af0c81 0xb84017863701c6))) (q (q (w 0x1fec17582f10dca 0x34c4ca40af8392 0xcfc1f0835a81a7 0x13441108869051a) (w 0x21b406986868267 0x1cc07588428287 0x2fe29881c5017e 0x2fc0e487fb0031)) (q (w 0x35c29886a50286 0x6e200cc393165e 0xe4c1598c630e62 0x8a05fc6890d42) (w 0x12e425686c50746 0x26545c28abf14e2 0x1cc0e240238726 0x6407881c3023e)))))) (q (q (q (q (q (w 0xe4c59780d70a62 0xab43d6835e8033 0x182c226846280e7 0x1a241db8abf0da2) (w 0x641c98023017e 0x21bc1be89628047 0x8e011888912b2 0x2fe3f4801d0f89)) (q (w 0x3ae3e6801d1005 0x3c63da809b0ee9 0x214c0f681891119 0x1c1208fc95b1012) (w 0x30a20a1c715003a 0xa043054145893a 0x26343d28330828f 0x45c04041498b66))) (q (q (w 0x15d42a481248103 0x103c5a48240822f 0x17404d81dd024b 0x53619287c68297) (w 0x1f442d0827711a9 0x240a6877706de 0x8d43e687c709be 0x30a0a7ca3b029b)) (q (w 0x1f540ee8779009e 0x5340a7800b02a3 0x53e4c787c4829b 0x1f140a9c479022d) (w 0x2c0a787d10006 0x28ec0a7c14d046a 0x55e004800e82ab 0x240ee800f0ef1)))) (q (q (q (w 0x1f543eb814f029a 0x3e00581550186 0x91c31684dd13d9 0x52c3bb836f0fa2) (w 0x3c00487c70f9a 0x84c593414b9476 0x1ddc19d814d862e 0x1f1c004836f08a2)) (q (w 0x16b45a48216829f 0x84c02e809b0b62 0x55a04dc4b7062e 0x183c04d87770f92) (w 0x3c0a585b30f8e 0x26c03387d08137 0x3e51d800f0016 0x19e3bc80e90185))) (q (q (w 0x2c00781510469 0x26e23c848e801f 0x5343bd80a50265 0x263400484510676) (w 0x224a0a5c04f001e 0x3c018822100fa 0x5360a5804f0b66 0x52c0a6898f0f69)) (q (w 0x44c00f824e8297 0x84c11f82410076 0xfa201dc4df062e 0x9dc00a8043032a) (w 0x1e1c329862d0b42 0x27c23c84df0076 0x22c3c1403b8016 0x12a01dc03b1006))))) (q (q (q (q (w 0xb41308b0b072a 0xc0443280dd053e 0x12e34b875b0632 0x11e400486630fd2) (w 0x27c01d898d05ba 0x2c00780310296 0x1fd402587e48117 0x2401d82dd0116)) (q (w 0xc40a5809f08f2 0x1dea01dc00b001e 0x1f404f408b822e 0x18c4aa41138016) (w 0xebc60b8395053e 0x114c28883770836 0xb4270856d092a 0xc6443287e901ba))) (q (q (w 0x11e400485450eb6 0x2c04f898d05ba 0x22c00780310352 0x27c23c803b0226) (w 0x2c00780310296 0x4fa031c5eb0077 0x172045c13b0132 0x147c3ba80f1024a)) (q (w 0xc02787c080bb 0x2c01d806300ba 0x1df201dc00f08aa 0x3c01887b700fa) (w 0xb74025404f8076 0x1fac00487e1009e 0xec01887b708f2 0xec3db85eb001e)))) (q (q (q (w 0xc61928776801f 0xc5c09081270279 0x12e0d381608077 0x11ac25d89ff0dc2) (w 0x2e406c803b0236 0x2c2f8803108e6 0x1fda018c52f001e 0x20c30f83f10082)) (q (w 0xf7437082390b16 0x2e1430685c30b7a 0x1bc215878f002e 0x17c43c188930c6a) (w 0x1bf43bd898d09e6 0x5e00580090056 0x27fc1b084bb0a09 0x5c03f86e1033a))) (q (q (w 0x1bf42f584f31166 0x3c01880090056 0x1c5200bc7870a5e 0x3f461a83091546) (w 0x5c10983170232 0x4ca00bc52f001e 0x4543bd80a5131e 0x242f580170986)) (q (w 0xc4297800f131a 0xc60e7800e802f 0xee00b852f131a 0x1a5c00780090155) (w 0xec06285eb017e 0x2c00b82dd0a5e 0xbac23782ec8077 0x14bc00484508083))))))) (q (q (q (q (q (q (w 0x5e00b803b0686 0xbb4175802d00a5 0x22cc03f403b85ba 0xc48587c0809f) (w 0x53c3e840538016 0x14bc007800300a6 0x5c05d800b002e 0x14e005852f001e)) (q (w 0x5c02981150ee9 0x284297800f0986 0x5c050814f002e 0x3c00b80bb0a5e) (w 0x276a00bc00b0a5e 0x12f434486a5028a 0xec19e87cb0982 0x285c0e886970026))) (q (q (w 0xc41f982dd0012 0x1bbc0df4031931a 0x1e742a2856d026a 0x2407c8101020a) (w 0x1d6c01682dd142e 0x263423c800f10ca 0xeca018c031046a 0xe4420e89a900ea)) (q (w 0x19d42f185fd1086 0x193c00380cd0a36 0x285c34382190aaa 0x1d6c432802d05ba) (w 0x240158013067a 0x305c02780ea800f 0xcd40ce84fb0dd2 0x21940a180071576)))) (q (q (q (w 0x1f4416e80090056 0x5c01880930f92 0x17ac05f40078016 0x2c24280eb02a6) (w 0x145c4ec40138fa2 0x28b4075862d0166 0x4e4374801f03ce 0x2c17b85f102c2)) (q (w 0x7e3e884e10352 0x2aec1348c5f06cd 0x41c40d833d02ce 0x4c38280df003e) (w 0x2a7c3ad8865005a 0x2400387c308f2 0xc404987c905ba 0x22a003c00b002e))) (q (q (w 0x922009c469010e 0x3740e082611156 0x1c2a00fc2ed05d6 0x1df4007802b01fa) (w 0x23a016c0170012 0x2449d8829124a 0xb7c10340318726 0xa4c01889a50082)) (q (w 0x1e457489590cea 0xc6004802b0a36 0x12440680c101c5 0x51a000c0c90002) (w 0x4085804100c2 0xe4c077811d0212 0xac01880418012 0x1c016898d0012))))) (q (q (q (q (w 0x10c05980148063 0x18b423c81a90ac2 0x13e3c387830093 0x7c18485e116c1) (w 0xd9c1b082ab0676 0x13c18b8013032a 0x11e4287895903ee 0x8d403e805f0726)) (q (w 0x4e003802d0062 0x50a00fc07d0469 0x1ddc004802b01fa 0xc60058013000e) (w 0xc4027c07d0f85 0x1e00980070eee 0x35c2be8b2f1085 0xb430489af0082))) (q (q (w 0x263443681f51216 0x17ec00484c310c6 0x317c2524013800e 0x159c1f084c9098e) (w 0x884434880906c2 0x872018c3430012 0x10611080ed0122 0x4c00780310efe)) (q (w 0xb2009c0070012 0x294a016c01305ee 0x1c016801f062e 0x13dc14e40138026) (w 0x21a440483e10906 0x1f2400483610442 0x3f4382401f8686 0x7c3bb80090056)))) (q (q (q (w 0x1ddc0278013000e 0x1e0098007003e 0x1dd454783ab0129 0x5c003807b0f82) (w 0xdbc3be40138016 0x1ec3e0401f8012 0xb60058017000e 0x1c00b8a530f6d)) (q (w 0x4e0168013062e 0x3c3dc80090081 0x3e01680070026 0x1e00780070f61) (w 0x58425d89ff0de9 0xcec08d81a1010a 0x17c401581430922 0x1d6c06e88650012))) (q (q (w 0x11540518473003a 0x30a007c00b000e 0x1c22a800f1476 0x584370400f8016) (w 0x25c08d81a101ea 0x7c0158a390dfa 0x11cc2f885fb01d2 0x5c009c98d0012)) (q (w 0x7e0058007001e 0x1c0748a3b0ef1 0x1dd2007c00f003e 0x3c3e0800f01d2) (w 0x3e0058007003a 0x22c014817917f9 0x2c00b80bb08e6 0x1c0078121062e)))))) (q (q (q (q (q (w 0x3dc0ca8400803f 0x1c0078121062e 0xa45578a468053 0x1c0078121002e) (w 0x5e23987b2801f 0x1c00f800f08ea 0x3e0818774800f 0x7e38188b10ee9)) (q (w 0x1c3db8be10ee9 0x66c62e80d48053 0xa4009800a805b 0x27fc06589de8027) (w 0x4ec25d819516e2 0x2e406c80090402 0x88c08d8007131a 0x4c00580070be2))) (q (q (w 0x4ec52487988027 0x3c00f811b035a 0x1c2f882230026 0x46c025400f8016) (w 0x1d6c64480dd0dea 0x11542f8800f0146 0x3e0058007003a 0x4e005845500cd)) (q (w 0x11cc3e083a70ee9 0x740038013001e 0x5e4098400f8016 0x291c2368bfd0b92) (w 0x2a4c0588a910242 0x12ec0908a6d08da 0x3fc254401397fa 0x277a00fc2f711ce)))) (q (q (q (w 0x225c3f24029956a 0x8c40e482ab0582 0x7dc2a08543045e 0x312410a81830622) (w 0x4845e58007055e 0x78455a86d88083 0x4e403480410952 0x18cc00f8c890052)) (q (w 0x9bc06c88a50bd6 0xbdc00e85f10026 0x11b45fe800b000e 0x4e007812114da) (w 0x72c42281230951 0xbdc02d8b770dce 0xb2014c00b0242 0x6a016c0070012))) (q (q (w 0x3743cc8487008e 0x4c01687030052 0x1c007898d0012 0x6e14380768027) (w 0x229402b8a6d003d 0x1c2f5801a803f 0x4e009800f0f66 0x68409c801f0141)) (q (w 0x6e00780130242 0x1f045fe84bb13f9 0x1f7c00d81430336 0x4c0058455003a) (w 0x3d43e0401b801e 0x2ec200fc00b003a 0x11c1b083670516 0x2634003800901b2))))) (q (q (q (q (w 0x50c0cd87c101ba 0x4c3ef801b003e 0x4e005801d08aa 0xbdc050805b10d1) (w 0x2c0098473001e 0x3e51d8013002e 0x1b02009c0ad000d 0x864063810d0332)) (q (w 0x70426b802b0286 0x219c43286e90f8a 0x2454f875b1912 0x2c0ba898d001e) (w 0xf7c1da4017800e 0xfc113860d07b6 0x1a2426088c7028a 0xd0419e803b08de))) (q (q (w 0x97c3ad82eb0056 0xb744c081750012 0x88c0748017000e 0x2c00385f1131a) (w 0x1443328144802f 0xb8440c8885163e 0x125c0f681290bc2 0x21a411081f5067e)) (q (w 0x17ec14c8ad10986 0x6e003800910da 0xb841be804d0c6d 0x21bc37282f10bc2) (w 0x17c00ec0070392 0x2400b87770056 0xa1c2724017801e 0x7e23c8007001e)))) (q (q (q (w 0x8401c81e300a9 0x37c4e88a4d0282 0xcf443281b5018e 0x1d6c54f82870682) (w 0x8d423c800704be 0x2634111801f001e 0x8d400580070be2 0x17a00fc00f002e)) (q (w 0x8d423c801f050e 0x5e003800f002e 0x4aa00fc0e51845 0xbec154846105b6) (w 0x1a0c3ad863d07a2 0x130c05b801f168e 0x245f78ab50532 0xb744c084f302ea))) (q (q (w 0x3a43e8401f800e 0x3c00b87750006 0x7c3e040218016 0x1dd400182350042) (w 0x7e005800f002e 0x13cc3e080310041 0x5c3ba8003003e 0x322400340178016)) (q (w 0x940368636803f 0x4a415a81c305c2 0x34c24e80810566 0x2414688690442) (w 0xf4c0f74021800e 0x1054459809d03e2 0x147c01087d106ae 0x7c3748119035a))))))))) (q (q (q (q (q (q (w 0x5c00787050f9a 0x7dc51e87d0803f 0xb842be80a9015e 0x21bc1f287fb06fa) (w 0x7c3e281c90dca 0x5c00380090232 0x3c3d8800f0f92 0x1a00fc00f046a)) (q (w 0x7c010c00f0066 0x1a00fc00f0f62 0x7c23c84e5050e 0x7e00787b1001e) (w 0xa600f80090055 0x26c06e808913b1 0x125425180810356 0x147c23c8869051a))) (q (q (w 0x7c00986e90882 0x3c3e68029046a 0x2d40d980428057 0xac3e8862d15ca) (w 0x11e400f80130dd2 0x3c3e68029046a 0x4c14387c48027 0xa411a8479000e)) (q (w 0x3c3d88021001e 0x322400e80448027 0x1c009800f046a 0x94000859a803f) (w 0x4740118081056a 0xbdc1c980ef00e6 0x1c0098009002e 0x7a401e816c8003)))) (q (q (q (w 0x27400684b3087e 0x1fa43f2835700b2 0x3d40d685eb003a 0xbdc00782350036) (w 0x7c009898d002e 0xd5c20a8246801b 0x44ef870b0232 0x1c4400f8c890a3e)) (q (w 0x8d400d800d0e2a 0x263400b82f7001e 0x4a000c0070026 0x4384401d803a) (w 0x1fa2000c01d001a 0x18d419d85eb040a 0x42d982c11702 0x17c411a801b003a))) (q (q (w 0x263400b82f7001e 0x60058013000e 0x2cc02181df0029 0x64099400d8c5a) (w 0xfb413380490fd2 0x1f940b4898d0012 0x1c2425781e3035e 0x4c23c82870bd6)) (q (w 0xf0200ac001000e 0x26bc1f082b300b2 0x12ec1108869051a 0x110400685110fd2) (w 0x1f940d784af002a 0xa1c2f5870902d2 0x36003800108f2 0x340f18377126d))))) (q (q (q (q (w 0xe8200ac001000e 0x1bb408c88450396 0x5c07a85eb002a 0x16cc0008479050e) (w 0x9c2000c007001a 0x1c00680010bd6 0x21bc1bf868c8003 0x38406f82df0c8e)) (q (w 0x1a9c21d88430d3a 0x317446282ad077e 0x66c4c68367093e 0x4003800903ae) (w 0x36009800f046a 0x57462e89b70565 0x21a414684a30102 0xc8a00ac0070442))) (q (q (w 0x21a4146885b067e 0xb045c080090442 0x541a5401d800e 0x1c0068479050e) (w 0x23400680490002 0x1c0068479050e 0x236c4ca8010802b 0x34279801705ee)) (q (w 0x740098007131a 0x18f2006c001002a 0x107c14786a717f2 0xbb406d825705c2) (w 0x31440ae81c71846 0x74006849b0946 0x245c082c1109a 0x541f1801705ee)))) (q (q (q (w 0x60038001131a 0xbdc007801b0469 0x1ee400187c1002e 0x3600580130002) (w 0x99c19581f70455 0x1ee400480190266 0x1c00187c10232 0x2c0098001002e)) (q (w 0x17841708c42801f 0xbc43fd8687005e 0x72405286e510de 0x1f0414687b90012) (w 0x1c00980010006 0x1ac1b540118016 0x6ec0b786430622 0xcec19f819f0d06))) (q (q (w 0x2e0442680710cd6 0x745a2814907c6 0x13cc008800f0582 0x17ec1468119001a) (w 0x1f0400380170012 0x4c00087b90006 0x12ec03240018016 0x1e00083288007)) (q (w 0x18ea005c0011139 0xb9432e82b5004e 0xe5c17180d1021e 0x267c2cc886b0606) (w 0x24067859703fe 0x4206400d8686 0x19f419683a4801f 0x21b405b8145092e)))))) (q (q (q (q (q (w 0x2b440fa84ff118a 0x462fd84f30986 0xe1a180031011 0x20f2006c98d0019) (w 0x424640138002 0x5e00080e6802b 0x135200cc0010449 0x418a401b8002)) (q (w 0x7e00080fa803b 0xda010c0010639 0x40ec40238002 0x9e0008422804b) (w 0x1efa000c001014d 0x342684029813e 0x1dd41a187b9000a 0x1a41f58096801b))) (q (q (w 0x6840b181370dce 0x22c43818013002a 0x1dd408d800d0042 0x3600280070f72) (w 0x34009c0070f61 0x5600387b2801b 0x2e4c000400d801a 0x36009800d0046)) (q (w 0x15d45c58b85023d 0x1ee43ba8343000a 0x34003800f0f6a 0xb040ee4005802a) (w 0x8c13583650f6e 0xc3c0fb80010676 0x34003801d0242 0x242c002c013000a)))) (q (q (q (w 0x1dd40118010801b 0x340028009000e 0xc5c1068ac8801b 0x21b462e812e8023) (w 0x2dc26185fb03ea 0x1dd2009c005017a 0x1448580130046 0x1ed2002c00d000e)) (q (w 0x36003898f001e 0x4ea002c015000a 0xd41ba400f8222 0x6a408d8017027e) (w 0x1ec400284750042 0xc2684013800e 0xe4c680090686 0x134425d852f079d))) (q (q (w 0x9c187833b1012 0x11d4090801d0002 0x11d40018775000a 0x26340038009000a) (w 0xcec00d40018026 0x1c00087b08007 0x256c1bd84d08003 0x241a185fb0a52)) (q (w 0x4e00080070f72 0x4400c802516ad 0x1c00987750232 0x7c00740118042) (w 0x3ca007c1a908f2 0xd7c0cb815b025a 0x17ec294836110d2 0x3c38187b90686))))) (q (q (w 0xc1b04013800a 0x4c001c7750046 0x840028011001e 0x42448278800b) (w 0x2400387b90006 0xa2000c00d000a 0x380010016 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h28 h30 h32 h36 h42 h44 h52 h58 h59 h62 h64 h76 h79 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2731451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4162,(R u1 Z3 1),(R u1 Z3 1)⟩,Z946,(R u37 Z1974 37),(R u57 Z3117 57)⟩,⟨(R u76 Z181 76),(R u85 Z1111 85),Z2276,Z3519⟩,⟨Z504,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3948⟩,⟨(R u79 Z765 79),Z1755,Z2791,Z4060⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z988,Z2019,(R (R Z3259 u123 123) u125 125)⟩,⟨Z333,(R u85 Z1167 85),(R u62 Z2345 62),Z3641⟩,⟨(R u76 Z548 76),(R u76 Z1440 76),Z2548,Z3991⟩,⟨(R u79 (R u76 Z804 76) 79),Z1809,Z2837,Z4093⟩⟩,⟨⟨(R u65 Z70 65),Z1029,Z2057,Z3323⟩,⟨Z403,(R u32 Z1200 32),Z2387,Z3774⟩,⟨(R u76 Z617 76),(R u32 Z1558 32),Z2630,Z4021⟩,⟨Z883,(R u101 Z1889 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4123 u42 42)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1069 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427⟩,⟨Z476,(R u57 Z1245 57),(R u79 Z2418 79),Z3902⟩,⟨(R (R Z696 u30 30) u142 142),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R Z2697 u100 100),Z4041⟩,⟨Z924,(R u37 Z1913 37),(R u57 Z2928 57),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z959,(R u101 Z1987 101),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z270 u5 5),(R u21 Z1130 21),(R u37 Z2290 37),Z3525⟩,⟨Z528,(R Z1388 u89 89),Z2475,Z3953⟩,⟨(R u79 Z771 79),(R Z1760 u100 100),(R Z2804 u126 126),(R Z4081 u42 42)⟩⟩,⟨⟨(R u1 Z39 1),Z995,Z2026,Z3295⟩,⟨(R u79 Z344 79),Z1180,Z2359,Z3666⟩,⟨(R u79 Z555 79),(R u85 Z1475 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3998⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1814 u100 100),Z2849,Z4097⟩⟩,⟨⟨(R u1 Z90 1),Z1036,(R u57 Z2076 57),Z3328⟩,⟨(R u1 Z408 1),Z1214,Z2399,Z3820⟩,⟨(R u79 Z645 79),Z1571,(R Z2643 u113 113),Z4026⟩,⟨Z898,(R u101 Z1894 101),Z2903,Z4127⟩⟩,⟨⟨Z141,(R u21 Z1077 21),(R Z2218 u105 105),Z3449⟩,⟨(R u76 Z489 76),Z1296,Z2425,Z3908⟩,⟨Z714,Z1659,(R u37 (R u21 Z2716 21) 37),Z4045⟩,⟨Z928,(R u101 Z1934 101),(R u122 (R u121 Z2976 121) 122),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z970,(R u101 Z1997 101),Z3226⟩,⟨Z287,(R u21 Z1141 21),(R u101 Z2317 101),Z3550⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1393 u89 89) u123 123),Z2483,Z3957⟩,⟨(R u79 Z775 79),(R u36 Z1771 36),Z2813,Z4085⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1014 u28 28) u52 52) u148 148),Z2031,(R (R Z3312 u96 96) u126 126)⟩,⟨Z369,(R u32 Z1191 32),Z2370,Z3694⟩,⟨(R u76 Z600 76),Z1532,Z2607,Z4007⟩,⟨Z818,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2856,(R Z4114 u42 42)⟩⟩,⟨⟨(R u1 Z103 1),Z1040,(R u122 Z2160 122),Z3372⟩,⟨(R u1 Z420 1),Z1221,Z2409,Z3825⟩,⟨(R u79 Z657 79),(R u79 Z1595 79),Z2674,Z4030⟩,⟨Z903,(R u101 Z1901 101),Z2909,Z4132⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1103 85),Z2250,Z3491⟩,⟨(R u76 Z496 76),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2429,Z3914⟩,⟨Z721,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z4051⟩,⟨Z932,Z1958,Z3052,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z982,Z2009,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z293,(R Z1154 u151 151),Z2333,Z3613⟩,⟨(R u79 (R u76 Z544 76) 79),Z1429,Z2487,Z3983⟩,⟨Z792,Z1782,Z2824,Z4089⟩⟩,⟨⟨(R u65 Z65 65),Z1020,Z2047,Z3318⟩,⟨Z392,(R u32 Z1196 32),(R Z2380 u126 126),Z3752⟩,⟨(R u76 Z613 76),(R (R Z1552 u96 96) u126 126),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4016⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1874 37),Z2869,(R Z4118 u42 42)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1060 85),Z2188,Z3418⟩,⟨(R u65 Z443 65),(R Z1230 u96 96),Z2414,Z3896⟩,⟨Z672,(R u79 Z1599 79),Z2682,Z4036⟩,⟨Z920,(R u37 Z1907 37),(R u57 Z2924 57),Z4136⟩⟩,⟨⟨Z173,(R u85 Z1107 85),(R u76 Z2262 76),Z3501⟩,⟨(R u76 Z500 76),Z1352,Z2444,Z3943⟩,⟨(R u79 Z760 79),(R u36 Z1724 36),(R u62 Z2768 62),Z4056⟩,⟨Z941,(R u37 Z1969 37),(R Z3103 u123 123),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4164,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,(R Z1983 u167 167),(R u57 Z3118 57)⟩,⟨(R u76 Z184 76),(R u85 Z1112 85),(R u37 Z2278 37),Z3521⟩,⟨Z505,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3950 u42 42)⟩,⟨(R u79 Z766 79),Z1756,Z2795,Z4061⟩⟩,⟨⟨Z35,Z989,Z2020,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u79 Z334 79),(R u85 Z1169 85),(R u62 Z2349 62),Z3661⟩,⟨(R u79 Z550 79),(R Z1442 u96 96),Z2560,Z3992⟩,⟨(R u79 Z805 79),Z1811,Z2838,Z4094⟩⟩,⟨⟨(R u65 Z71 65),Z1033,(R Z2058 u100 100),Z3325⟩,⟨Z404,Z1201,Z2388,Z3810⟩,⟨Z618,(R u32 Z1560 32),Z2639,(R Z4023 u42 42)⟩,⟨Z894,(R u101 Z1890 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4124⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1073 85),Z2201,Z3428⟩,⟨(R (R Z481 u12 12) u42 42),(R u57 Z1248 57),Z2420,Z3904⟩,⟨(R (R Z697 u30 30) u142 142),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z2698 u100 100),Z4042⟩,⟨Z925,(R u37 Z1915 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z962,(R u101 Z1988 101),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z284,(R u21 Z1131 21),(R u37 Z2291 37),Z3545⟩,⟨Z532,(R (R Z1389 u89 89) u123 123),Z2476,Z3954⟩,⟨(R u79 Z772 79),(R Z1761 u100 100),Z2806,(R Z4082 u42 42)⟩⟩,⟨⟨(R u1 Z41 1),Z1001,(R u36 Z2028 36),Z3296⟩,⟨(R u79 Z346 79),Z1182,Z2362,Z3668⟩,⟨(R u79 Z556 79),(R u85 Z1481 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4000⟩,⟨(R u79 Z812 79),(R u36 Z1819 36),Z2850,Z4098⟩⟩,⟨⟨(R u1 Z91 1),Z1037,(R u57 Z2080 57),Z3351⟩,⟨(R u1 Z411 1),Z1215,(R Z2404 u15 15),Z3821⟩,⟨(R u79 Z647 79),(R Z1579 u15 15),(R (R Z2644 u113 113) u123 123),Z4027⟩,⟨Z899,(R u101 Z1895 101),Z2906,Z4128⟩⟩,⟨⟨Z147,(R u21 Z1080 21),(R (R Z2219 u105 105) u123 123),Z3473⟩,⟨Z491,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u79 Z2426 79),Z3909⟩,⟨Z718,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z4046⟩,⟨Z929,(R u101 Z1938 101),(R u122 (R u121 Z2980 121) 122),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z971,(R u101 Z1998 101),Z3231⟩,⟨Z288,(R u21 Z1142 21),(R (R Z2325 u105 105) u125 125),Z3551⟩,⟨(R u76 Z541 76),Z1422,Z2484,Z3958⟩,⟨(R u79 Z776 79),(R u36 Z1773 36),Z2814,Z4086⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1015 u28 28) u52 52) u148 148),Z2035,(R (R Z3313 u96 96) u126 126)⟩,⟨Z383,Z1192,Z2373,Z3697⟩,⟨(R u76 Z609 76),Z1543,Z2613,Z4008⟩,⟨(R u76 Z821 76),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2859,(R Z4115 u42 42)⟩⟩,⟨⟨(R u1 Z104 1),Z1041,(R Z2165 u105 105),Z3380⟩,⟨(R Z429 u137 137),Z1224,Z2411,Z3854⟩,⟨(R u79 Z660 79),(R u79 Z1596 79),Z2677,Z4031⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),Z2910,Z4133⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1104 85),(R u76 Z2253 76),Z3495⟩,⟨(R u76 Z497 76),Z1325,Z2435,Z3915⟩,⟨Z722,(R u101 (R u65 Z1692 65) 101),Z2753,Z4052⟩,⟨Z933,(R u37 Z1959 37),(R u122 Z3090 122),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z983,Z2011,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z296 u69 69),(R u85 Z1156 85),(R u62 Z2339 62),Z3632⟩,⟨(R u79 (R u76 Z545 76) 79),(R u76 Z1430 76),(R u57 Z2490 57),Z3984⟩,⟨(R u32 Z793 32),Z1784,Z2829,Z4090⟩⟩,⟨⟨(R u65 Z67 65),Z1022,Z2051,Z3319⟩,⟨Z397,(R u32 Z1197 32),Z2382,Z3755⟩,⟨(R u76 Z614 76),Z1553,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4017⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),Z2875,(R Z4119 u42 42)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1062 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3420⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1232 u96 96),(R u79 Z2415 79),Z3899⟩,⟨Z675,(R Z1601 u96 96),Z2686,Z4037⟩,⟨Z921,(R u37 Z1908 37),(R u57 Z2925 57),Z4137⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1108 85),(R u76 Z2265 76),Z3505⟩,⟨(R u76 Z501 76),Z1358,Z2450,Z3944⟩,⟨(R u79 Z761 79),(R u36 Z1725 36),(R u62 Z2770 62),Z4057⟩,⟨Z943,(R u37 Z1970 37),(R u62 (R u57 Z3106 57) 62),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4166,(R u1 Z7 1),(R u1 Z7 1)⟩,Z956,(R u101 Z1985 101),(R u62 Z3166 62)⟩,⟨(R Z190 u100 100),Z1128,(R u37 Z2281 37),Z3522⟩,⟨Z510,Z1375,Z2472,Z3951⟩,⟨(R u79 Z767 79),Z1757,Z2798,Z4062⟩⟩,⟨⟨(R u1 Z37 1),Z990,(R u36 Z2022 36),(R Z3261 u125 125)⟩,⟨(R u79 Z335 79),(R u85 Z1170 85),(R Z2351 u42 42),Z3663⟩,⟨(R u79 Z551 79),Z1447,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3995 u42 42)⟩,⟨(R u79 Z807 79),(R Z1812 u100 100),Z2840,Z4095⟩⟩,⟨⟨Z87,Z1034,(R Z2059 u100 100),Z3326⟩,⟨Z405,(R u32 Z1202 32),Z2390,Z3816⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1562 32),(R (R Z2641 u113 113) u123 123),Z4024⟩,⟨Z896,(R u101 Z1891 101),Z2893,Z4125⟩⟩,⟨⟨(R u65 Z130 65),(R u85 (R Z1075 u69 69) 85),Z2214,Z3430⟩,⟨(R u76 Z486 76),(R u57 Z1251 57),(R u79 Z2421 79),Z3905⟩,⟨Z705,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2700,Z4043⟩,⟨Z926,(R u101 Z1932 101),(R u122 (R u121 Z2974 121) 122),Z4144⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z967,(R u101 Z1995 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z285,(R u21 Z1133 21),(R u101 Z2304 101),Z3546⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1390 u89 89) u123 123),Z2477,Z3955⟩,⟨(R u79 Z773 79),Z1765,Z2811,Z4083⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z2029 36),Z3298⟩,⟨(R Z349 u69 69),(R u32 Z1187 32),Z2366,Z3670⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),(R Z2590 u113 113),Z4002⟩,⟨(R u76 Z814 76),(R u36 Z1825 36),Z2851,Z4101⟩⟩,⟨⟨(R u1 Z92 1),Z1038,(R Z2086 u42 42),Z3352⟩,⟨(R u1 Z415 1),Z1218,(R Z2406 u15 15),Z3823⟩,⟨(R u79 Z648 79),(R u79 Z1591 79),(R Z2645 u123 123),Z4028⟩,⟨Z900,(R u101 Z1896 101),Z2907,Z4129⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1083 21),(R (R Z2220 u105 105) u123 123),Z3488⟩,⟨Z492,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u79 Z2427 79),Z3910⟩,⟨Z719,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z4047⟩,⟨Z930,(R u101 Z1941 101),(R u122 (R u121 Z2981 121) 122),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z972,(R u101 Z1999 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z289,(R u21 Z1143 21),Z2329,Z3608⟩,⟨(R u76 Z542 76),(R u76 Z1423 76),Z2485,Z3960⟩,⟨Z777,(R u36 Z1774 36),Z2815,Z4087⟩⟩,⟨⟨(R u65 Z63 65),Z1016,Z2045,(R (R Z3316 u96 96) u126 126)⟩,⟨Z386,(R u32 Z1193 32),(R Z2376 u126 126),Z3703⟩,⟨(R u76 Z611 76),(R (R Z1548 u96 96) u126 126),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4010⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2862,(R Z4116 u42 42)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1046 21),Z2170,Z3412⟩,⟨(R u65 Z434 65),Z1227,(R u79 Z2412 79),Z3866⟩,⟨(R Z669 u69 69),Z1597,Z2678,Z4033⟩,⟨Z906,Z1905,Z2911,Z4134⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1105 85),(R u76 Z2256 76),Z3496⟩,⟨(R u76 Z498 76),(R Z1335 u89 89),Z2437,Z3917⟩,⟨Z723,(R u101 (R u65 Z1698 65) 101),(R u62 Z2764 62),(R Z4054 u42 42)⟩,⟨Z934,(R u37 Z1960 37),(R u122 Z3091 122),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z984,(R u36 Z2016 36),Z3246⟩,⟨(R Z298 u69 69),(R u85 Z1157 85),(R u62 Z2343 62),Z3635⟩,⟨(R u76 Z546 76),(R u76 Z1434 76),Z2511,Z3986⟩,⟨(R u32 Z797 32),Z1785,Z2830,Z4091⟩⟩,⟨⟨(R u65 Z68 65),Z1023,Z2052,Z3321⟩,⟨Z400,Z1198,Z2383,Z3756⟩,⟨(R u76 Z615 76),(R u32 Z1554 32),(R (R Z2620 u59 59) u179 179),Z4018⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1878 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4120 u42 42)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1064 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3424⟩,⟨Z459,(R u57 Z1239 57),Z2416,Z3900⟩,⟨Z684,(R u32 Z1614 32),Z2691,(R Z4039 u42 42)⟩,⟨Z922,(R u37 Z1910 37),(R u57 Z2926 57),Z4138⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1109 85),(R u76 Z2268 76),Z3506⟩,⟨Z502,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3945⟩,⟨(R u79 Z762 79),(R u36 Z1728 36),(R u62 Z2771 62),Z4058⟩,⟨Z944,(R u37 Z1971 37),(R u62 (R u57 Z3111 57) 62),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z957,(R u101 Z1986 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z247,Z1129,(R u37 Z2287 37),Z3524⟩,⟨Z512,Z1384,Z2473,Z3952⟩,⟨(R u79 Z768 79),Z1758,(R Z2803 u126 126),Z4064⟩⟩,⟨⟨(R u1 Z38 1),Z992,(R u36 Z2023 36),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u79 Z343 79),(R u85 Z1171 85),Z2356,Z3665⟩,⟨Z554,(R (R Z1470 u30 30) u157 157),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3996 u42 42)⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1813 u100 100),Z2841,Z4096⟩⟩,⟨⟨Z88,Z1035,(R Z2060 u100 100),Z3327⟩,⟨Z406,Z1205,Z2394,Z3817⟩,⟨(R (R Z644 u5 5) u15 15),Z1566,(R (R Z2642 u113 113) u123 123),Z4025⟩,⟨Z897,(R u101 Z1892 101),Z2894,Z4126⟩⟩,⟨⟨Z139,Z1076,(R (R Z2217 u105 105) u123 123),Z3443⟩,⟨(R u76 Z488 76),Z1288,(R u79 Z2424 79),(R Z3907 u42 42)⟩,⟨Z706,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4044⟩,⟨Z927,(R u101 Z1933 101),(R u122 (R u121 Z2975 121) 122),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z969,(R u101 Z1996 101),Z3211⟩,⟨Z286,(R u21 Z1140 21),(R u101 Z2311 101),Z3547⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1391 u89 89) u123 123),Z2482,Z3956⟩,⟨(R u79 Z774 79),(R u36 Z1770 36),Z2812,Z4084⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2030 36),Z3307⟩,⟨Z353,(R u32 Z1190 32),Z2368,Z3689⟩,⟨Z558,(R (R Z1496 u89 89) u125 125),Z2594,Z4004⟩,⟨(R u76 Z816 76),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2855,Z4102⟩⟩,⟨⟨(R u1 Z102 1),Z1039,Z2154,Z3357⟩,⟨(R u1 Z417 1),Z1220,(R Z2408 u15 15),Z3824⟩,⟨(R u79 Z656 79),Z1592,(R (R Z2646 u113 113) u123 123),Z4029⟩,⟨Z901,(R u101 Z1898 101),Z2908,Z4130⟩⟩,⟨⟨Z153,(R u21 Z1086 21),(R (R Z2222 u105 105) u123 123),Z3489⟩,⟨Z495,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2428 79),Z3913⟩,⟨Z720,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z4049⟩,⟨Z931,Z1957,(R u122 (R u121 Z2982 121) 122),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z980,(R u101 Z2000 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z291,(R u21 Z1144 21),(R u62 Z2332 62),Z3610⟩,⟨(R u79 (R u76 Z543 76) 79),(R u76 Z1428 76),Z2486,Z3982⟩,⟨(R u32 Z791 32),(R u36 Z1775 36),Z2823,Z4088⟩⟩,⟨⟨(R u65 Z64 65),Z1018,Z2046,Z3317⟩,⟨Z391,Z1195,(R Z2379 u126 126),Z3742⟩,⟨(R u76 Z612 76),(R (R Z1549 u96 96) u126 126),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4012⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),Z2863,(R Z4117 u42 42)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 (R Z1059 u5 5) 21),Z2183,Z3415⟩,⟨(R u65 Z437 65),(R Z1229 u96 96),Z2413,Z3868⟩,⟨Z671,(R u79 Z1598 79),Z2680,Z4034⟩,⟨Z908,(R u37 Z1906 37),(R u57 Z2923 57),Z4135⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1106 85),(R u76 Z2259 76),Z3500⟩,⟨(R u76 Z499 76),Z1341,Z2439,Z3942⟩,⟨(R u79 Z754 79),Z1712,(R u62 Z2767 62),Z4055⟩,⟨Z936,(R u37 Z1961 37),Z3095,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z985,(R u36 Z2017 36),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u79 Z331 79),(R u85 Z1166 85),Z2344,Z3639⟩,⟨(R u76 Z547 76),(R u76 Z1436 76),Z2541,Z3989⟩,⟨(R (R Z799 u12 12) u15 15),Z1808,Z2832,Z4092⟩⟩,⟨⟨(R u65 Z69 65),Z1026,Z2053,Z3322⟩,⟨Z401,(R u32 Z1199 32),Z2385,Z3769⟩,⟨(R u76 Z616 76),(R u32 Z1557 32),Z2627,Z4020⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4121 u42 42)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1068 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3425⟩,⟨Z465,(R u57 Z1242 57),(R u79 Z2417 79),Z3901⟩,⟨(R (R Z695 u30 30) u142 142),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R Z2694 u100 100),Z4040⟩,⟨Z923,(R u37 Z1911 37),(R u57 Z2927 57),Z4140⟩⟩,⟨⟨Z179,(R u85 Z1110 85),(R Z2270 u100 100),Z3517⟩,⟨Z503,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3947⟩,⟨(R u79 Z764 79),(R Z1737 u42 42),Z2776,Z4059⟩,⟨Z945,(R u37 Z1972 37),(R u62 (R u57 Z3112 57) 62),Z4161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
