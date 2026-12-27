import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2755137 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1466419) (lf 17114603743) (lf 116560312827956)) (node (lf 13892722831) (lf 16980091067) (lf 139104396091565) (lf 13892722831)) (node (lf 14429642887) (lf 5369282628) (lf 16577650871) (lf 14429642887)) (node (lf 1324114369164140550) (lf 9002984002601856041108) (lf 3162407) (lf 1324114369164140550))) (node (node (lf 13221601413) (lf 32988905898004) (lf 53332622835744) (lf 139650191573046)) (node (lf 14161240211) (lf 12819292335) (lf 140203773452463) (lf 14161240211)) (node (lf 972878684850667656) (lf 14832738445) (lf 9445872513899808129212) (lf 972878684850667656)) (node (lf 26391030824968) (lf 9076770979996205891734) (lf 3277139) (lf 26391030824968))) (node (node (lf 13355835527) (lf 30239925518358) (lf 130307766132933) (lf 125359358771296)) (node (lf 14295408787) (lf 12685090993) (lf 9445818464107209818288) (lf 14295408787)) (node (lf 12819062935) (lf 6510223377) (lf 17249067261) (lf 12819062935)) (node (lf 12684992653) (lf 68725987057749) (lf 100065222246416) (lf 12684992653))) (node (node (lf 84122371432581) (lf 12416622745) (lf 9076870068535266394310) (lf 2064508)) (node (lf 47832447000599) (lf 125907840311429) (lf 2056371) (lf 47832447000599)) (node (lf 99517413531813) (lf 14698586323) (lf 3326211) (lf 99517413531813)) (node (lf 167129056083984) (lf 14832804045) (lf 125354526933016) (lf 167129056083984)))) (node (node (node (lf 9798992004) (lf 1378131176279400466) (lf 140202699579599) (lf 126455917625396)) (node (lf 927837190414786694) (lf 1548461) (lf 130307497500845) (lf 927837190414786694)) (node (lf 13745439023113) (lf 5369266184) (lf 17114816731) (lf 13745439023113)) (node (lf 127004935774343) (lf 52232641372183) (lf 3178801) (lf 127004935774343))) (node (node (lf 1105927) (lf 6936804533563976614036) (lf 141302345441489) (lf 126458065109076)) (node (lf 46730922074131) (lf 17114325167) (lf 1144045712428351662) (lf 46730922074131)) (node (lf 1532059) (lf 14966989007) (lf 1040478) (lf 1532059)) (node (lf 8560081976655523119240) (lf 119311441764505) (lf 3244381) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 100617327796375) (lf 9003074085041039229092) (lf 138553498501216)) (node (lf 14295441557) (lf 1153025970829459632) (lf 671794) (lf 14295441557)) (node (lf 122056126677134) (lf 123709085573265) (lf 141304224686305) (lf 122056126677134)) (node (lf 11879702695) (lf 139103322218715) (lf 125353990062096) (lf 11879702695))) (node (node (lf 756683911430455428) (lf 16845873339) (lf 9076870068535266164902) (lf 139654889193596)) (node (lf 10256777044238822162438) (lf 1630279) (lf 9224480056518695862450) (lf 10256777044238822162438)) (node (lf 125905424130181) (lf 981902380739747986) (lf 3211535) (lf 125905424130181)) (node (lf 132503030849705) (lf 1826911) (lf 138548666662936) (lf 132503030849705)))) (node (node (node (lf 2483200005) (lf 12550856883) (lf 9371954918371161194702) (lf 116560447045686)) (node (lf 936845489248256136) (lf 139100905971885) (lf 1135037413527748780) (lf 936845489248256136)) (node (lf 13745371906056) (lf 14631420108) (lf 1024092) (lf 13745371906056)) (node (lf 819750800968704134) (lf 51682885550102) (lf 3277107) (lf 819750800968704134))) (node (node (lf 1543626759) (lf 9002857884217955877012) (lf 1153045214564942032) (lf 139652204838996)) (node (lf 46732801155093) (lf 17114325179) (lf 7583957040) (lf 46732801155093)) (node (lf 14698373275) (lf 16040714439) (lf 9445881521099734106334) (lf 14698373275)) (node (lf 1532079) (lf 119311374647448) (lf 3342687) (lf 1532079))) (node (node (lf 1677795333) (lf 9076626847213796245654) (lf 9003074085041038983332) (lf 131956697071716)) (node (lf 12147925125) (lf 140750106329264) (lf 2007251) (lf 12147925125)) (node (lf 53328528744465) (lf 132505178579089) (lf 1157564759124345056) (lf 53328528744465)) (node (lf 11745419407) (lf 16980353243) (lf 138548129792016) (lf 11745419407))) (node (node (lf 11611021453) (lf 16845856923) (lf 132506789404841) (lf 11611021453)) (node (lf 12282175639) (lf 127008023109831) (lf 16443547861) (lf 12282175639)) (node (lf 125906229436549) (lf 50583239802900) (lf 3211543) (lf 125906229436549)) (node (lf 132503030833321) (lf 123710025195735) (lf 116559507521576) (lf 132503030833321)))) (node (node (node (lf 10000343173) (lf 33538661834773) (lf 53332689952801) (lf 126456051843126)) (node (lf 3025491222364862709779) (lf 21341134902) (lf 140203907735759) (lf 3025491222364862709779)) (node (lf 119307280490633) (lf 14832738501) (lf 139105067180221) (lf 119307280490633)) (node (lf 22542605918217) (lf 122609976533143) (lf 3277119) (lf 22542605918217))) (node (node (lf 10134560903) (lf 30239992635415) (lf 1876069) (lf 1753174)) (node (lf 10268876947) (lf 17114325167) (lf 141303419363561) (lf 10268876947)) (node (lf 120956615032972) (lf 16040714383) (lf 9445881518900173848766) (lf 120956615032972)) (node (lf 15906250925) (lf 14967070875) (lf 3219847) (lf 15906250925))) (node (node (lf 2751668233) (lf 101717107974313) (lf 6912786470) (lf 131956831289446)) (node (lf 30238247673875) (lf 6778560517) (lf 2023635) (lf 30238247673875)) (node (lf 55528894308389) (lf 5704933395) (lf 3227907) (lf 55528894308389)) (node (lf 16040452239) (lf 139103322218701) (lf 100065759117336) (lf 16040452239))) (node (node (lf 918828891648401540) (lf 12685107381) (lf 139104396091621) (lf 918828891648401540)) (node (lf 12282159251) (lf 117661570228358) (lf 17114783959) (lf 12282159251)) (node (lf 30239321546759) (lf 121510330671253) (lf 3293473) (lf 30239321546759)) (node (lf 16174686377) (lf 140202833862871) (lf 126455112319016) (lf 16174686377))))) (node (node (node (node (lf 1106053) (lf 3691421747) (lf 140202699612375) (lf 117659824472116)) (node (lf 11745222791) (lf 12685058221) (lf 132507057627309) (lf 11745222791)) (node (lf 14429905047) (lf 43985163288584) (lf 17114833147) (lf 14429905047)) (node (lf 100617059377319) (lf 9003002017000365523092) (lf 3211559) (lf 100617059377319))) (node (node (lf 11074183301) (lf 103915996995749) (lf 53332488618016) (lf 117661971955796)) (node (lf 7748434236364146507923) (lf 1564855) (lf 131407143362735) (lf 7748434236364146507923)) (node (lf 972878684850651272) (lf 15906480269) (lf 9335178535360133824700) (lf 972878684850651272)) (node (lf 97318121824393) (lf 9076798002144061472918) (lf 3342675) (lf 97318121824393))) (node (node (lf 13355901063) (lf 34088551759894) (lf 128108474179749) (lf 126458870415456)) (node (lf 117110136283283) (lf 17248526521) (lf 9445818464106941382832) (lf 117110136283283)) (node (lf 14966546583) (lf 7583965201) (lf 141304358904033) (lf 14966546583)) (node (lf 15906349229) (lf 191321466445908) (lf 116557896908816) (lf 15906349229))) (node (node (lf 92918464454789) (lf 12416524441) (lf 9076870068535266394278) (lf 2080894)) (node (lf 47832446984211) (lf 125908377182341) (lf 1859795) (lf 47832446984211)) (node (lf 125905692598437) (lf 14295916691) (lf 3350935) (lf 125905692598437)) (node (lf 167133284016144) (lf 16980353237) (lf 126454038577176) (lf 167133284016144)))) (node (node (node (lf 1089541) (lf 12282405043) (lf 14967038159) (lf 1474612)) (node (lf 2951623176328392572936) (lf 16980091053) (lf 139104127393965) (lf 2951623176328392572936)) (node (lf 18143619768329) (lf 1695949) (lf 17114816699) (lf 18143619768329)) (node (lf 127005875364007) (lf 51682885648454) (lf 3211569) (lf 127005875364007))) (node (node (lf 1543577607) (lf 9002857885867424759972) (lf 9445746397716005191888) (lf 1736788)) (node (lf 46732801122323) (lf 2089151) (lf 1974385) (lf 46732801122323)) (node (lf 1794203) (lf 16040730831) (lf 1040446) (lf 1794203)) (node (lf 8560118009301034123400) (lf 123709622509721) (lf 3342685) (lf 8560118009301034123400))) (node (node (lf 22541666164743) (lf 7010591510958326464662) (lf 8707908163813707907236) (lf 139653010145376)) (node (lf 99516071190661) (lf 140750240579768) (lf 2023669) (lf 99516071190661)) (node (lf 122058542629014) (lf 132505178595473) (lf 17249050865) (lf 122058542629014)) (node (lf 12819243183) (lf 15101305051) (lf 126453501706256) (lf 12819243183))) (node (node (lf 756688309476966532) (lf 12819325083) (lf 9076870067985174806694) (lf 756688309476966532)) (node (lf 10268893331) (lf 6912925767) (lf 16980549861) (lf 10268893331)) (node (lf 99517413499013) (lf 1744981) (lf 3178773) (lf 99517413499013)) (node (lf 11879702673) (lf 69825498701911) (lf 139648178307096) (lf 11879702673)))) (node (node (node (lf 4630683653) (lf 12282388627) (lf 1843297) (lf 117659958689846)) (node (lf 936845489248239752) (lf 16980091061) (lf 140203907735783) (lf 936845489248239752)) (node (lf 17593863946248) (lf 14027432133) (lf 1024060) (lf 17593863946248)) (node (lf 1035923583082487942) (lf 122610110881991) (lf 3195197) (lf 1035923583082487942))) (node (node (lf 2617434119) (lf 9002857885867424645268) (lf 1153045214564909264) (lf 123159664394326)) (node (lf 46732801122309) (lf 12819292335) (lf 7583957040) (lf 46732801122309)) (node (lf 12684845197) (lf 13893165199) (lf 9445881521099734106302) (lf 12684845197)) (node (lf 12483674284) (lf 123159866687640) (lf 3285391) (lf 12483674284))) (node (node (lf 22541666230281) (lf 9076653869361651826838) (lf 1892455) (lf 138553766936676)) (node (lf 14295408773) (lf 1613893) (lf 2007219) (lf 14295408773)) (node (lf 158336117121040) (lf 1080978823360118928) (lf 3162371) (lf 158336117121040)) (node (lf 16040452263) (lf 123709890928845) (lf 139647641436176) (lf 16040452263))) (node (node (lf 13758505101) (lf 9224227824150620029082) (lf 132506789388457) (lf 13758505101)) (node (lf 14429659287) (lf 118211393151111) (lf 16443547829) (lf 14429659287)) (node (lf 810742502202318980) (lf 46734747664404) (lf 3277079) (lf 810742502202318980)) (node (lf 11879686289) (lf 140202833862875) (lf 117659019165736) (lf 11879686289)))) (node (node (node (lf 11074084997) (lf 33538661720085) (lf 53332555735073) (lf 1490998)) (node (lf 10134659219) (lf 12819325111) (lf 140203907735727) (lf 10134659219)) (node (lf 828746454143238280) (lf 15906480325) (lf 9445872513900345131228) (lf 828746454143238280)) (node (lf 26940786647049) (lf 9076798002144061571270) (lf 3326271) (lf 26940786647049))) (node (node (lf 11208302727) (lf 34638307581975) (lf 827460) (lf 131955757547606)) (node (lf 99516071190675) (lf 12819308721) (lf 132507191877809) (lf 99516071190675)) (node (lf 120958896783508) (lf 8781650092566125265038) (lf 9408965512754617893054) (lf 120958896783508)) (node (lf 12684992677) (lf 14698569883) (lf 83572547584016) (lf 12684992677))) (node (node (lf 84122371432583) (lf 12416639145) (lf 6912786470) (lf 138553901154406)) (node (lf 47830433718291) (lf 1459221260487139332) (lf 2023603) (lf 47830433718291)) (node (lf 55528088969221) (lf 5839151123) (lf 3252619) (lf 55528088969221)) (node (lf 8781505959783715618958) (lf 15101305037) (lf 116558433779736) (lf 8781505959783715618958))) (node (node (lf 18119516166) (lf 1548475) (lf 132507057823949) (lf 18119516166)) (node (lf 14429642899) (lf 126457663250566) (lf 17114783927) (lf 14429642899)) (node (lf 56628540153895) (lf 9003002018649834406084) (lf 3178789) (lf 56628540153895)) (node (lf 132503030800529) (lf 15101321431) (lf 1376296) (lf 132503030800529))))) (node (node (node (node (lf 1204357) (lf 3557187603) (lf 14967070935) (lf 123157382692916)) (node (lf 13892706439) (lf 1548469) (lf 139104127590605) (lf 13892706439)) (node (lf 1253401) (lf 4698177544) (lf 16980599003) (lf 1253401)) (node (lf 127005338443943) (lf 9003002018649834291348) (lf 3227943) (lf 127005338443943))) (node (node (lf 13221666949) (lf 103916265447589) (lf 123710025179345) (lf 123159530176596)) (node (lf 1220629) (lf 17114325175) (lf 1080995317645164718) (lf 1220629)) (node (lf 2310171) (lf 8707854109071898083468) (lf 9445872510601273245884) (lf 2310171)) (node (lf 6789194545579406164104) (lf 9076798001593970114710) (lf 3178845) (lf 6789194545579406164104))) (node (node (lf 13356032135) (lf 105015777091751) (lf 130307497435301) (lf 1835104)) (node (lf 10268876933) (lf 17248493745) (lf 9445818463007429755056) (lf 10268876933)) (node (lf 12819062927) (lf 62128917192721) (lf 17249067249) (lf 12819062927)) (node (lf 15906218125) (lf 191323345518685) (lf 117657408552976) (lf 15906218125))) (node (node (lf 92919001325701) (lf 833265998702641304) (lf 8781695141208057757862) (lf 138554572243056)) (node (lf 47832446984199) (lf 116561924366468) (lf 1859763) (lf 47832446984199)) (node (lf 99517145063557) (lf 14698602707) (lf 3178765) (lf 99517145063557)) (node (lf 11879702697) (lf 16980353229) (lf 1245208) (lf 11879702697)))) (node (node (node (lf 1409359877) (lf 12550840499) (lf 17114587351) (lf 131953475846196)) (node (lf 792713258540826760) (lf 2072765) (lf 1080994217999302828) (lf 792713258540826760)) (node (lf 18143619751945) (lf 1794253) (lf 16846119099) (lf 18143619751945)) (node (lf 127005338427527) (lf 51682885648406) (lf 3244337) (lf 127005338427527))) (node (node (lf 2617319431) (lf 9002857885867424759956) (lf 1013431976714764496) (lf 131955623329876)) (node (lf 29138736029701) (lf 12819325111) (lf 925776) (lf 29138736029701)) (node (lf 14698111123) (lf 14027448463) (lf 8523595838) (lf 14698111123)) (node (lf 1433773) (lf 123709622493337) (lf 3277151) (lf 1433773))) (node (node (lf 1677795335) (lf 9076653869361651925158) (lf 9003056068993060733092) (lf 126459138850916)) (node (lf 117108257235077) (lf 140750240579760) (lf 2056437) (lf 117108257235077)) (node (lf 122058542629006) (lf 132506252353741) (lf 17249050849) (lf 122058542629006)) (node (lf 16040468655) (lf 139103053766869) (lf 1179664) (lf 16040468655))) (node (node (lf 17985282052) (lf 16845889723) (lf 132506789404901) (lf 17985282052)) (node (lf 118207768879251) (lf 5839052807) (lf 16980549845) (lf 118207768879251)) (node (lf 125906229502117) (lf 51132995510293) (lf 3227925) (lf 125906229502117)) (node (lf 16174686383) (lf 192420978090070) (lf 98967321215016) (lf 16174686383)))) (node (node (node (lf 4630814725) (lf 1482805) (lf 53332690051153) (lf 123157516910646)) (node (lf 1543675923) (lf 16980091053) (lf 132507192058063) (lf 1543675923)) (node (lf 17593863929864) (lf 14832771277) (lf 8389361724) (lf 17593863929864)) (node (lf 1384489) (lf 135804250415303) (lf 3309885) (lf 1384489))) (node (node (lf 4764917767) (lf 1499191) (lf 1153045214430691536) (lf 125358687682646)) (node (lf 10182836929063844724740) (lf 140200551833775) (lf 132507192107217) (lf 10182836929063844724740)) (node (lf 14832328845) (lf 16040845519) (lf 9445881521099733975230) (lf 14832328845)) (node (lf 11879686309) (lf 123159866671256) (lf 3252619) (lf 11879686309))) (node (node (lf 1677860873) (lf 9076653868811560468630) (lf 843846) (lf 139653278580836)) (node (lf 14295670933) (lf 6778691653) (lf 2056439) (lf 14295670933)) (node (lf 1351717) (lf 1728595) (lf 3187075) (lf 1351717)) (node (lf 12819226767) (lf 139103322218709) (lf 92369177608216) (lf 12819226767))) (node (node (lf 11610988677) (lf 1548349) (lf 131957033582760) (lf 11610988677)) (node (lf 118207768879239) (lf 127007486173319) (lf 16443416757) (lf 118207768879239)) (node (lf 1026915284316102788) (lf 50583239688212) (lf 3195163) (lf 1026915284316102788)) (node (lf 16174686381) (lf 15101321435) (lf 123156577386536) (lf 16174686381)))) (node (node (node (lf 13221568645) (lf 32988906012692) (lf 53332622934096) (lf 131953610063926)) (node (lf 14161191059) (lf 1564859) (lf 132507191861423) (lf 14161191059)) (node (lf 972861642219094152) (lf 13758931085) (lf 9445872513900345131196) (lf 972861642219094152)) (node (lf 22542538801160) (lf 8191327264458147414166) (lf 3350935) (lf 22542538801160))) (node (node (lf 13355786375) (lf 34088551858214) (lf 827428) (lf 138552827412566)) (node (lf 117108257235091) (lf 17248542905) (lf 132507057660081) (lf 117108257235091)) (node (lf 120958896783500) (lf 1712209) (lf 141304359002353) (lf 120958896783500)) (node (lf 11611185293) (lf 9224371956933029675162) (lf 92368640737296) (lf 11611185293))) (node (node (lf 92918464454791) (lf 12416639129) (lf 128108608413863) (lf 139653412798566)) (node (lf 30238247673863) (lf 125908377247941) (lf 2056419) (lf 30238247673863)) (node (lf 1315106069458231300) (lf 1522263958689046546) (lf 3260675) (lf 1315106069458231300)) (node (lf 1450033) (lf 16980386013) (lf 117657945423896) (lf 1450033))) (node (node (lf 9731956871) (lf 16980091067) (lf 132507057823917) (lf 9731956871)) (node (lf 118209782145171) (lf 5436399685) (lf 16577781975) (lf 118209782145171)) (node (lf 56628540137479) (lf 8117540287063797563540) (lf 3309861) (lf 56628540137479)) (node (lf 16174686353) (lf 140202833862863) (lf 131952670539816) (lf 16174686353))))) (node (node (node (node (lf 1204359) (lf 3691405331) (lf 17114587355) (lf 125356405981236)) (node (lf 13892968591) (lf 16980091061) (lf 139104127590573) (lf 13892968591)) (node (lf 18143619768341) (lf 5369282568) (lf 16980598971) (lf 18143619768341)) (node (lf 127005875314855) (lf 1761367) (lf 3309863) (lf 127005875314855))) (node (node (lf 13221798021) (lf 101716973625493) (lf 141302345490649) (lf 125358553464916)) (node (lf 29138736029715) (lf 1564847) (lf 1144046262788145326) (lf 29138736029715)) (node (lf 1269907) (lf 14027448519) (lf 2089087) (lf 1269907)) (node (lf 8560118009301034123428) (lf 123709622509781) (lf 3195229) (lf 8560118009301034123428))) (node (node (lf 7305658333200028598407) (lf 101717107859607) (lf 9003074085041039229124) (lf 131956428636256)) (node (lf 12147957909) (lf 104466222612656) (lf 679987) (lf 12147957909)) (node (lf 104463940632718) (lf 132506252353743) (lf 17249067233) (lf 104463940632718)) (node (lf 8707709976289488437388) (lf 123709890978005) (lf 123154966773776) (lf 8707709976289488437388))) (node (node (lf 92919001391241) (lf 12819341499) (lf 9076843046387410583718) (lf 139654083887216)) (node (lf 10256632912558071889926) (lf 125358017388676) (lf 1728691) (lf 10256632912558071889926)) (node (lf 125906229469349) (lf 14430134419) (lf 3260685) (lf 125906229469349)) (node (lf 97318524493969) (lf 9298167940976811344076) (lf 131951596797976) (lf 97318524493969)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 17114587343) (lf 139650057355316)) (node (lf 936845489248256140) (lf 12685058221) (lf 1135039063399170220) (lf 936845489248256140)) (node (lf 17593863946260) (lf 1794255) (lf 2072701) (lf 17593863946260)) (node (lf 127005875298439) (lf 47834259308566) (lf 3260721) (lf 127005875298439))) (node (node (lf 4764803079) (lf 9002839869819446395028) (lf 1153045214564942040) (lf 138552693194836)) (node (lf 46730922074117) (lf 140200551866551) (lf 925744) (lf 46730922074117)) (node (lf 14698111123) (lf 14966972615) (lf 140204578824383) (lf 14698111123)) (node (lf 1532077) (lf 123159866687700) (lf 3318163) (lf 1532077))) (node (node (lf 22541666164741) (lf 9076653869361651925142) (lf 9003074083391570215076) (lf 1867876)) (node (lf 117110136316053) (lf 140750240546992) (lf 2007267) (lf 117110136316053)) (node (lf 122058542596238) (lf 123709085556881) (lf 17248952545) (lf 122058542596238)) (node (lf 12819226791) (lf 14832853205) (lf 131951059927056) (lf 12819226791))) (node (node (lf 9731940485) (lf 12550824091) (lf 128108608659625) (lf 9731940485)) (node (lf 10268893319) (lf 6912794631) (lf 16980549813) (lf 10268893319)) (node (lf 125905692565637) (lf 50583239802948) (lf 3277077) (lf 125905692565637)) (node (lf 11879686313) (lf 192422991355990) (lf 100066832859176) (lf 11879686313)))) (node (node (node (lf 9463472261) (lf 33538661834789) (lf 53332690051105) (lf 125356540198966)) (node (lf 5570224147) (lf 1564735) (lf 132507192058031) (lf 5570224147)) (node (lf 119307280507017) (lf 15906513101) (lf 141304224768189) (lf 119307280507017)) (node (lf 26940786663461) (lf 135804250415255) (lf 3162431) (lf 26940786663461))) (node (node (lf 4765048839) (lf 34638307680279) (lf 15504023779) (lf 126458199326806)) (node (lf 10182981059645083369476) (lf 17114325175) (lf 132507192107185) (lf 10182981059645083369476)) (node (lf 103364428988556) (lf 14966972559) (lf 9445881521099197104318) (lf 103364428988556)) (node (lf 12685025453) (lf 14967087323) (lf 3187075) (lf 12685025453))) (node (node (lf 2751602697) (lf 12416639157) (lf 843814) (lf 1884262)) (node (lf 1237015) (lf 5704818693) (lf 2023651) (lf 1237015)) (node (lf 29139809902597) (lf 5839167571) (lf 3195139) (lf 29139809902597)) (node (lf 16040583343) (lf 15101305045) (lf 98966247473176) (lf 16040583343))) (node (node (lf 13758472325) (lf 21206900788) (lf 131957033566376) (lf 13758472325)) (node (lf 118209782161559) (lf 127008023044231) (lf 17114783975) (lf 118209782161559)) (node (lf 1368103) (lf 117112149942421) (lf 3211553) (lf 1368103)) (node (lf 11879653521) (lf 123710025162959) (lf 125355600674856) (lf 11879653521)))) (node (node (node (lf 11074117765) (lf 29140413874196) (lf 53332622934048) (lf 138550679928886)) (node (lf 14161207443) (lf 17114325179) (lf 140203773452495) (lf 14161207443)) (node (lf 972878684850667668) (lf 15906611405) (lf 9445872513900345000124) (lf 972878684850667668)) (node (lf 26391030841352) (lf 9076798002144061571222) (lf 3178821) (lf 26391030841352))) (node (node (lf 11208351879) (lf 34088551858198) (lf 6778552356) (lf 139652339056726)) (node (lf 12147925139) (lf 17248542897) (lf 9445818464107210014896) (lf 12147925139)) (node (lf 120958896734348) (lf 7584096337) (lf 141304359002337) (lf 120958896734348)) (node (lf 15906218149) (lf 1810525) (lf 98965710602256) (lf 15906218149))) (node (node (lf 92919001325703) (lf 12416622761) (lf 131407143297191) (lf 1966192)) (node (lf 47830433718279) (lf 117111747289221) (lf 2056403) (lf 47830433718279)) (node (lf 1315106070263537668) (lf 14430150867) (lf 3293443) (lf 1315106070263537668)) (node (lf 62125695639569) (lf 139103053717709) (lf 123155503644696) (lf 62125695639569))) (node (node (lf 11745239183) (lf 139100906021045) (lf 139104396091597) (lf 11745239183)) (node (lf 12282159239) (lf 4765294601) (lf 16577781943) (lf 12282159239)) (node (lf 1324114368224616454) (lf 9003002018649834406036) (lf 3326245) (lf 1324114368224616454)) (node (lf 8855234388183685070992) (lf 15101321423) (lf 139649252048936) (lf 8855234388183685070992))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x92e12584db04a5 0x8ca129c0b1021d 0xa3c114c22909a6 0x93a335c0d102d6) (w 0x594114466d8416 0xd5c1c6466f81a2 0xa7c15481b28ce3 0xaa618e8078853f)) (q (w 0x148629284cd0a41 0x149610180b10439 0xa14339c2610459 0x13e4204839a8ceb) (w 0x112c26784508cef 0x136c27284628897 0x136426f853088a3 0x11e401282e68cf3))) (q (q (w 0x141428d837b06fe 0xe3233dc36109da 0x13441be467d898e 0x137c1bf437d870a) (w 0x8fa1c2c4ed0a36 0x13e41cf467f8406 0x3ac07780088d03 0xe7426c83a28d07)) (q (w 0xa7415381b2873b 0x140c2a0851e853b 0x17c41d685f48747 0xa1c27783a28d0b) (w 0x1a262a3842e8d0f 0xadc125468b8802 0x1a3e15b824e8d1b 0x98c2f7469189f6)))) (q (q (q (w 0x96c2ea469384ba 0x93a349c6930bb2 0x80c10f46958a02 0x1a661fd839e8d2f) (w 0x1a6e130825f0ba9 0x15d234ec5030a39 0x15c407345758b72 0x15c626d822c81cf)) (q (w 0x6ca34fc0c70235 0x7e416846a183de 0x1a9623c85208d47 0x1a9e26984e10a39) (w 0x1aa627784ed0c01 0x30c355c20f0459 0x1abe0fc82c88d5b 0x147a358c1610451))) (q (q (w 0xb3a359c4ef050e 0xd7c1bf46b58556 0x1ae628381b28d6f 0x1aee06380c90c01) (w 0x1af61f184ed06fd 0x148235fc1b50365 0x1b0e1f286c188fe 0x84c362c1270145)) (q (w 0xabc0d946c78182 0x1b26151824e855f 0x1b2e26c84e704a1 0x10aa366c5050779) (w 0x131c1b946cf87b2 0x1b4e20084328da3 0xb4236ac50104a1 0x72416346d7851a))))) (q (q (q (q (w 0x31409146d9839e 0xcbc1dc84108db7 0x13a2208c14f028e 0x140c298450d8a1a) (w 0x1b7e02b85ba8dbb 0xef2370c2750a25 0x6ca371c12b07a2 0x1582372c281052a)) (q (w 0x83c05145618ac6 0x1b9e10884e88ac7 0x6ca355c0bf0d55 0xa6c16546e98422) (w 0x1bb613a82cc8dd7 0x12fc19384830621 0x142c0d944838986 0x1bc607083908ddf))) (q (q (w 0xb3c379c2890539 0x156400046f585a2 0x72416445598ab6 0x131c1b8455b839e) (w 0x72416646f7843e 0xc5c24846f9839e 0x44a248c4bf0986 0xd9428646fb80a6)) (q (w 0x1bf602c83048a1b 0x185a37fc2d50c0d 0x1ba4127470185aa 0x82c11546e98316) (w 0x1c160c281b28e07 0xc1a383c2970a55 0x4f2384c059067e 0x2c434b413d8252)))) (q (q (q (w 0xc0619f83008e17 0x1c3614782790365 0xef2387c4e10461 0x142420387118256) (w 0x122624484488e27 0x16f238ac1bb0459 0x1c5e02c85bd80aa 0x238cc4870891)) (q (w 0x52a2a9c5550aa6 0xa8c1634555824e 0x1c7606b83908e37 0x44a38fc4070a75) (w 0x844139472181ba 0x1c9628185328e47 0x902393c28d0df1 0xb8c22647298406))) (q (q (w 0x1cb6263838e8e57 0x672397c0ad0229 0x49c09d473182b2 0x1cd6171837c8e67) (w 0x17fa39bc0590e61 0x1b1239cc5f307d6 0xd8c36346c58182 0x1cee06b811a8d8f)) (q (w 0xe7a39ec12b0275 0xefc288473f86be 0x9c413784e88e83 0x9c60e8808884df) (w 0xe023a1c0d7071d 0xc5c25f474586be 0x6d411547478986 0x1d260dc851d09c2)))))) (q (q (q (q (q (w 0xe6a3a5c4a10365 0xb5421f474d87ee 0xb440da82288e9f 0xa941fc85348ea3) (w 0xa240d947538a02 0x100429a475584f6 0x8340ba822a8eaf 0xcc42534759835e)) (q (w 0x1d7621b84628eb7 0xb3a3afc17708ad 0xa843aa476183da 0x1baa3b1c2cf05a2) (w 0x7d40f681b30eaa 0x7d414e46eb8ec6 0x10ca3b1c2cb05a2 0xfdc219476587f6))) (q (q (w 0xba42354767868e 0x48400c811e8ed3 0x1db606382288ed7 0x15c3b7c3430611) (w 0x1dc60e482ce80af 0xb2c16881f30539 0xa840fa81b28ee7 0x1dd616582d10536)) (q (w 0x147a3bbc2eb08b1 0x6ca3bcc54d07ba 0x4a4139477b8536 0x13ec152824c8efb) (w 0x1cfe1d3873e8eff 0x6e00c801b0451 0x4ea3a9c5470ea5 0x11e428e47818252)))) (q (q (q (w 0x1e16175838e8f07 0x119a35fc1cb0d7d 0x83435f4787807a 0x8ce168822d0466) (w 0x8aa3c4c0cf0701 0xc223c5c4cf09ca 0x734299478d85a6 0x10d23c7c29f059e)) (q (w 0x15840004791862e 0x1e4e1fc839c8ac3 0x10dc23684fd08cd 0x1e5e1a184b28f2b) (w 0x1dc615087710499 0x1e6633381df0ba5 0x8ba157c2b5055d 0x9323cdc4f302e2))) (q (q (w 0x73c128479d83a6 0x19b20e7c20b0cda 0x1c54117479f89fe 0x1a061fc86808e2b) (w 0x92a3d0c1d1029d 0x7c09f41c98392 0xa9427d866c8f47 0x1e9e37785328f4b)) (q (w 0x1ea62e881df0cc9 0x1eae32881df0b91 0xdfa3d6c29d059d 0x73437747af87aa) (w 0x1ece21b84608f63 0x72615081c9059d 0x92a00ec01d0701 0x126c37747b58546))))) (q (q (q (q (w 0xb423dbc5390a6a 0x113a3dcc28303ea 0x1ef628d87bb89ba 0x8ce14382330595) (w 0x14de29b84d50a71 0x14e600f81bd02e9 0x9c2154c0210551 0x95c3d24271807e)) (q (w 0x19d606386748f4b 0x1caa38cc4eb0e31 0x13d43c4472b89e2 0x1ef627587bc8f13) (w 0x1ba23a4c2910e91 0x157c00046e989fe 0x155e2ab80008abf 0x822000c55d0001))) (q (q (w 0x16841ae42098b22 0xd762d1835c8abb 0x16022c8c5b70b2d 0x16e42c945818b6e) (w 0x165e2dc85a68b27 0x15b22abc5b90aad 0x16d42c2456d8b6a 0x159e2d985668b0b)) (q (w 0x22c7c5b30b1d 0x16bc2bc40018b66 0x157e2d7855e8af3 0x15fa2cdc59d0b35) (w 0x13bc3a4457f8b3a 0x1686374824a8b3b 0x10f22d1c30d0cf5 0x13fc23345a782b2)))) (q (q (q (w 0x147a2d9c1870b5f 0x137c2dac48d0386 0x13b41bf837d0636 0x8721c2c3d5070a) (w 0x33400445b78406 0x16d428d45b9817a 0x10ae1a3842a8b6b 0x14d429b81b70f61)) (q (w 0x103415582cf0596 0x7cc3bd41b789f2 0x19ee16882cb03d6 0x7ac374c2a1059d) (w 0x8fa33dc67b0dca 0x75404647498402 0x8c115477b8396 0x1d663ac820d0f63))) (q (q (w 0xb2c2ce81cb0366 0x4fa3dfc23305a2 0xc223e0c2290a72 0x55421f47c3867e) (w 0x10fe1ba80a50452 0x1ae2368c6d10439 0x1ae6290851f0372 0x1efa3e2c5030a69)) (q (w 0x5d23dfc28709de 0x8ac1168023037e 0x1f1e290851f09c2 0x1d6610687590459) (w 0x7ce0f981eb0365 0xb1a3e4c0d90ab1 0x16408a47cb852e 0x1f3e0bd84568f9b))))))) (q (q (q (q (q (q (w 0x1f460cf823b0221 0x8c424684e10a45 0x4fc29c807100e6 0x15cc07447d389de) (w 0x8343be40e98002 0x1b8a3eac5070ae7 0x1b8e282840506ca 0x83c1b380fb0145)) (q (w 0x17023ebc0bf024e 0x1d2411847d983e6 0x1b22083c0a5020e 0x140410582570206) (w 0x95c3ea87d88d93 0x1f560a882cb059a 0x18823edc4f90f89 0x1c0a3eec2a30556))) (q (q (w 0x71415447df84ae 0x148c09f83830fa6 0x1f4e27783e301aa 0x35409f85390461) (w 0x1f4c27084ef07c6 0x103415587da8fa7 0x6d40ba47e18a82 0x1f4e1af87d28fc7)) (q (w 0xc6c118802705cd 0x147c290838309c2 0xd7c27783e301aa 0x1f9e1f185228fcb) (w 0x14b23f4c0590341 0x147a3f5c39b07d2 0xb5418447ed863e 0x5e412047ef80b2)))) (q (q (q (w 0x1fc62a087c482f3 0x1c6a3f9c2ab0599 0x3743e447f584ae 0x2dc08847c98482) (w 0x56c3e48237040e 0x144211bc56d033a 0x1c1c166456d8782 0x19823fbc1dd0f93)) (q (w 0xc7c0e347f98a26 0x1ff617487088ff7 0xb323ffc33f0959 0x841734801852e) (w 0x20161c18803863a 0x201e27a80d5027e 0x102c1ce480986be 0x20362af857c9017))) (q (q (w 0x1fca407c5410d39 0xb5421d48118a8a 0x205614e82cc9027 0x1f4c31648178902) (w 0x2417983108fa7 0x137c1f2816b0fd6 0x147429081c709aa 0xa74318848100e2)) (q (w 0x170c1da82970556 0x1b8c2a587e5059a 0xa1c27787d30fae 0x65420981050fd7) (w 0x1ffc330815103ba 0x152c3e448199026 0x95c116481b8c3a 0x15ac05b481d8416))))) (q (q (q (q (w 0x14f436e481f8aa6 0x208e15b87c49043 0x78a40dc2871035 0x10ec16c85530b12) (w 0x454089809501ba 0x77440d82d980b2 0x78a2c4c3410d92 0xd041f785ad0b1e)) (q (w 0x1ffc20f84230b12 0xd0416c43ef9032 0xfbc364861f083f 0xfbe3ff88190846) (w 0x18c22c4c59304ed 0xfba2c9c62d1022 0xd422c43ef8a22 0x206e38682289033))) (q (q (w 0x2072412c0590339 0x2062413c4ef050e 0x103433448198066 0x13bc14387029053) (w 0x20b6330882b84ae 0x20be30f854b0c39 0x14aa416c1551059 0x20b421e48318532)) (q (w 0x19b612b866c905b 0x20ce3ff882d105d 0x20d606e80d90aad 0x56c0f181130b16) (w 0x1b404548378336 0x154c2b4856500f6 0x44c06e80d90aae 0x10f40cd815b106e)))) (q (q (q (w 0x10ea03dc417082a 0x90c11b856586da 0x16340cb819b0222 0x78c2c5883503c6) (w 0x8de0a8843d02b6 0x1ec11b841f0841 0xfbc3ff82151066 0x14b414b87d4883f)) (q (w 0x8dc416861f050e 0x105c20f87ff042a 0x205c290423787de 0x20b430f861d050e) (w 0x1ee03d83bf03ba 0x187c14388010a59 0xb660ee82d9105a 0x8c42b4c4e10a3d))) (q (q (w 0x1f5627782870b1b 0x1ec210834105b1 0x8dc20f83ef0ffe 0x1984343866280f7) (w 0x15042a58666846f 0x19942a2866885b3 0x13bc2c642d985b2 0x16362498536883f)) (q (w 0x8da40bc4f50c5d 0x1ee1f7807b077e 0xe0a416c2930461 0x164183483386be) (w 0x162c2c487f8906b 0x143c10a815103c6 0x78c1a0808a8b13 0xc42b3858f00da)))))) (q (q (q (q (q (w 0x25405b881f0ade 0x8542c48113022a 0xc60ad819b0782 0x22036c095103d) (w 0xd04184408b804e 0x1ec018843c816f 0x1c82018c7ff07de 0x440ce407b8096)) (q (w 0xc6018864e8337 0x13e0ad804f0341 0x1b20adc1990481 0x67c08981150066) (w 0x78e27788168333 0x85402780590331 0x159408a404f8062 0xe0a0ccc04f00b2))) (q (q (w 0x164a1f7c35f01aa 0x18b42e181fd0a52 0xc24169828507de 0x54420d8059082e) (w 0x4ea2b2c7ff077e 0x35c0a18111014a 0xed414283a10736 0x159426584d109ea)) (q (w 0x41402c830705d2 0x66420d83bf0826 0x6660cc841b0fde 0x18ba027c813009d) (w 0x1f9431845659012 0x1f643f5456785b2 0x15be0a88413020a 0x141c2b787d10a55)))) (q (q (q (w 0x1f7c1d185670a3e 0x1f4c2a587d5014a 0x5541428565032a 0x16428881e30342) (w 0x1ffc0188199009e 0x20bc3f245659026 0x1b722b3c61f0c22 0x120434e456f8932)) (q (w 0xcea2c4c4ef0522 0x2041a5849505e2 0xf8c32d83110816 0x17422c5c3cf07c2) (w 0x1f4c332459387c6 0x5442c585928ba3 0x18bc0fe87ea8b17 0x5ec2e8858b0b86))) (q (q (w 0x5540f187df0ace 0x204c0d0819f0a22 0x13c0a8828500b2 0x104c08281990aca) (w 0xc601887ff032a 0xb32027c17704a9 0x151415587b703ea 0xc6018864e8333)) (q (w 0x159624b818b08c5 0xc422b3c53d0b11 0x35440e458b881e 0xc601886388b27) (w 0x148a2e8c4dd0a75 0xa7c3db47218a0e 0xa7c3d347d18a8a 0x1e9e2a281f503da))))) (q (q (q (q (w 0x164e27a82850b25 0xb323e9c17b0339 0x1bc04747d983fa 0x1fae283851c8fcb) (w 0x14ea348c1030d21 0x7b40d947ef8662 0xd04210480983ea 0x16262c4829e902f)) (q (w 0x35c40fc2e90749 0x10fc13a8514905f 0x20de0958136887f 0x12923d8c7b10459) (w 0xd9c004483983ae 0x20f6039813e9077 0x8c241fc07d0119 0x15405b437986f2))) (q (q (w 0x210618d82e6816f 0xbea421c4030735 0x54440b48458662 0xa7c1418750902f) (w 0x13bc11947518a8e 0x1c92423c54d0467 0x152428d484989f6 0x21361ea837c9097)) (q (w 0x7fa427c4790a35 0x1b9416548518372 0x214e07882a30392 0x214616888510a41) (w 0x9f437288090dd1 0xb5421f48558eea 0x13dc24987a6887f 0x215e01e82fa8f4f)))) (q (q (q (w 0x1a661d580f30d31 0x1c923c3c03b0f0d 0x152c42a48598a82 0x108619f842090ab) (w 0xe8242dc07f028d 0x12ca42ec0f70d96 0x1e3c3aa4345868a 0x7340ff478f8512)) (q (w 0x1ee414f82ca90bf 0x47c01c812290c3 0x21960dc852290c7 0x1162433c4f50459) (w 0x5b4224486982ee 0xcfc20e486b88fa 0x21be21b844890db 0x223cec1d70f39))) (q (q (w 0x1bd2438c0f901fe 0xe8a13dc27b03e6 0x12ba439c28d07c6 0x9ec3b9487583ba) (w 0x21de0f982c684f7 0x1ada43cc1550879 0x1543b746b7874e 0x21ee1ea85208edf)) (q (w 0x4e243ec2d506e9 0x3841c7487f8286 0x1a8e12f86a29103 0xdfa441c43709d1) (w 0x22a442c37b004a 0x221e114822d041e 0x35414288898706 0x2236146851e9117)))))))) (q (q (q (q (q (q (q (w 0x14c2447c1670461 0x10b2448c4f70926 0xff429b4893867a 0xe8244bc499112b) (w 0xa34290489989fa 0x59c12f82289137 0x227e2228382913b 0x228624c840f0a6d)) (q (w 0x14723f3c4ed0fcd 0x121c27585030516 0x1ebe27687ae9147 0x472452c4850a45) (w 0x5e062813f002e 0x229e1cf832f0741 0x22a61bf83190701 0x22ae1cd8043073d))) (q (q (w 0x22b608082f30739 0x44a457c1010749 0x20e429a48b180aa 0xbcc1d248398a62) (w 0x22ce14e82c685e7 0x53a427c4eb109d 0x137c4554085810a 0x1e4429048b589aa)) (q (w 0x22e6142813a916f 0x1faa45dc36306fd 0x10dc22647eb88f2 0x1b361f886cc917b) (w 0x21ca3c1c4eb0f05 0xcac29b487389da 0x22ac00448bf8652 0xdec26f851a9183)))) (q (q (q (w 0xc4e2768313062e 0x24a461c3651155 0x1a921a8c35100e6 0xcac25f48c58526) (w 0x127425f48c7898a 0x232617d839a893b 0xe7a465c365073d 0x952466c365080a)) (q (w 0x233e27d84e7056e 0x1a92468c33d0861 0x97442a48d38a92 0xf54276837a91ab) (w 0xec01e885c91af 0x13cc117485d8a02 0xff42b7422f8416 0x236633e82408adf))) (q (q (w 0x20ea158c2b10ae5 0x13f41ce839f05ee 0x2e406280088ae7 0x236e0e684a69077) (w 0x8ae0b3820d0455 0x932350c1e50d41 0x13dc23048dd89fe 0x119427e82f891bf)) (q (w 0x13fc37348e188c6 0x124c27b84688dcf 0x2396013817291c7 0x6da2d9c4370b65) (w 0x152c29041b78a8e 0x1b9439048e7851a 0xd9436647218366 0xabc42446cd8792))))) (q (q (q (q (w 0x38433e823e9093 0x70c13381b28cfb 0x210a474c51f0a36 0x472421c4f906ca) (w 0x2f41c048eb81de 0xbc419b83a491db 0xebc08f40898112 0x3dc1d5839c91df)) (q (w 0x16ce23785b291e3 0x23ce0ec83390949 0x1d543c784e10ee1 0x97415285470596) (w 0xdc1c7477189f6 0x23c23c7c0e50482 0x134405148f187f2 0x1d760c5875c91eb))) (q (q (w 0x14761ec848d0a39 0x23de24984f70e49 0xe9247cc31b05c9 0x14a247dc53b09be) (w 0x13dc29a48fd87d6 0x240606b83a491ff 0x2386232832711c1 0x97c27982790455)) (q (w 0x1c3414f87608457 0xbe23b0c8610f72 0x11c40d547b98662 0x9d4408486183f2) (w 0x2416108824c9207 0x241e146825d0595 0x242619181c50919 0xe0a485c3e30a3d)))) (q (q (q (w 0x98c165490d89be 0x242e281890a921f 0x10d2488c49b0dc9 0x13fc3ae49138652) (w 0x131419584a88ebb 0x128c23044a9897e 0xd34262491585e2 0xf6445b44c588fe)) (q (w 0x245e14686c2916f 0x4fc1be84f11005 0x974375480386fe 0x228e2a088a29233) (w 0x245a47bc53d11ed 0x13d41f749178a96 0x246e0fe881087df 0x1faa189c3150625))) (q (q (w 0xf342d147eb89d6 0x1f1e27787c68b47 0x16223b0c5450ec1 0x13d444445898a8a) (w 0x19ee2a6867a9113 0x222445c4f51115 0x135c234408989fa 0xf74462446588ca)) (q (w 0x107c26f889e88d3 0xa4c1f1851f0a42 0x9c42048c581aa 0x107c29084df0706) (w 0xf8c06a82930d66 0x16436f441f89da 0x2476484813e8dbf 0x14fc36e491f8a42)))))) (q (q (q (q (q (w 0x248e0bd82409243 0x10ba18dc31b0a41 0x13ec41149258762 0x9c22182e69047) (w 0xbac22a49279152 0x24ae07081109253 0x23fe281854111fd 0x24b627c83650749)) (q (w 0x2d62a9856b0169 0xd0619f83410b9d 0x22ca2b5c4a10a75 0xa14114816103ca) (w 0x46a497c261019e 0x6ca498c05f01de 0x584116820d125e 0x33c14282610452))) (q (q (w 0x1d2c235492f89ea 0x244c217474b89ee 0x24ce1e0841c9227 0x24d627c83f90749) (w 0x24de1a683db0861 0x24e6151825b0495 0xe723abc2ab0ead 0xc4249dc039007a)) (q (w 0xd3e1a7893d8692 0x5fa49fc0c10011 0x5722c3c55f0b0e 0x1a6c357480d901a) (w 0xcd4188469b8baa 0xc7c3e88859076e 0xa1c277880f0d0e 0x1dda1dbc5670b12)))) (q (q (q (w 0x17642ee856782f6 0x178c1db84fb09f2 0x15042c488f70d36 0x21d42f343b7850e) (w 0xedc1438541059a 0x3f41cf43b78556 0xc6a2c4c3670a02 0x56410f431b8632)) (q (w 0x1a6e48888588d0f 0x7160e281c3027d 0x136407b825d049d 0x6e416646af89ce) (w 0x155c07347778386 0x96612c870281cf 0x1da204ac0950169 0x38411f40b582ee))) (q (q (w 0xf417c47038406 0x203e064811e8ed3 0x682488c46d08c5 0x139c3c4494182b2) (w 0x33c431822d110e 0x114230478989ea 0x164495488788c6 0x251613b85129287)) (q (w 0x11aa457c2f7115d 0x5ec11e494785f2 0x2c408849498406 0x253627b85329297) (w 0x11ac12a82e90e39 0x94172471d89fe 0x9042638880929f 0x111a4a8c0e11103))))) (q (q (q (q (w 0x2162472c44911ca 0x1040a7485989ee 0x13b41af888492a7 0x1b2c1cf495587aa) (w 0x255e079811a8d97 0x11624acc1030495 0x215c08e445982f6 0x11417d48578742)) (q (w 0x25760aa822092b7 0x1b423fec7fd0735 0x1dac2b9495f8162 0x10417d496181e6) (w 0x259616a837292c7 0x1bc20b9c02302e5 0x4c03646f187d6 0xfec1d3842c80db))) (q (q (w 0x84c07c86c492cf 0x65c21e46c586c6 0x1fd20cbc4af08ae 0x16408847f5850a) (w 0x20960bd882492d3 0x14ea184c0590611 0x1af24b5c4f90556 0xa5c3a4496d8766)) (q (w 0x1404081873e8e93 0x25c603c813e92df 0x25ce2a683dd1135 0x23aa39ac0d30e69) (w 0xf5c1be48eb80b6 0x25de14682cc92eb 0x203a027c201009d 0xf41d2480f8752)))) (q (q (q (w 0x12c06f811092f3 0xe2c01a809492f7 0x1f1201ac3570ce2 0x82426440958a7e) (w 0x25f61ab82098002 0x23da4b2c35712c9 0x6040ce497f856e 0x260601b819c8303)) (q (w 0x12e06f804b071e 0x1f1a4c1c5110cc1 0x24924c2c2870a9a 0x23fa4c3c54d07ba) (w 0x152423448ff8556 0x36c070820888d3 0xdcc16b80df0413 0x26263388357042a))) (q (q (w 0x15f4175815f0301 0x4242ab855f0b06 0x204c10a8989015e 0x19c406f80db01c2) (w 0x186a2bec3570716 0x540d081dd0fea 0x8540708209001e 0x561ab837312f6)) (q (w 0x25a2104c4ad0cbd 0x8544be4015802a 0x37c07080a9015e 0x57c02540df802a) (w 0xf12025c57f0ac2 0x157c2ca85ab128a 0x2a4025838f05da 0x12e1ab8215015e))))))) (q (q (q (q (q (q (w 0x12b433084690cbd 0xbf432786450a22 0xd5c1c7804b06de 0xf1621686448097) (w 0x8da0afc15f0339 0x197a11bc3bf0782 0x12b4142842d9236 0x44c0a886630b9a)) (q (w 0x8dc1b7805905fa 0x37c1c7804b07d6 0x204c1ab857d002a 0xe3c17f8110802b) (w 0x17ea025c35706e6 0x13ec32e4015802a 0x198a06fc25109fe 0xec432285290d16))) (q (q (w 0xe1c1b58371077e 0x182a11bc357020a 0x8de11b82fd8162 0x8da1b7c54d12ed) (w 0xcf41e24237802a 0xe1c1c488350762 0xdac02583e9020a 0x8dc1ab8371077e)) (q (w 0x66414487b68097 0x5417e804a8333 0xa3421686628097 0x198429485cd095a) (w 0xbfc08a841b02a2 0x2c41b883730782 0x8de1ab838b0c16 0x1504165882304c9)))) (q (q (q (w 0x182a17ec2ab051a 0xbf433142ff802a 0x2c41b883c10cc2 0x8dc1f483eb05fe) (w 0x41400a83570096 0x1ae437c8254802b 0x153428f82cd09aa 0x542fd404b89d6)) (q (w 0x128415c8724846f 0xa143e042fd89ee 0xb4217fc261018e 0x19d21c5c2870a9a) (w 0x193c26484f30402 0x25941e2c5e50c16 0x17aa216c357046e 0xede2eb85e9076e))) (q (q (w 0x119a234c25d0d1d 0xa840d9457d831e 0x1a3e127857f8536 0x15a20cdc00d0335) (w 0xb2a025c04b09d6 0x9743ba4569853a 0x1a3a392c6170ca2 0x187426a84e104ba)) (q (w 0x13ac46984870a3e 0x1a3e2a685210e4a 0x1c9612e82a30595 0x19423bac2030991) (w 0x1a3a3dbc61711aa 0x1f4023468f851a 0x124c21b88de8f83 0x80423447f588da))))) (q (q (q (q (w 0x186c33184c909f6 0xd5c33880d70bca 0x952234c529046e 0x97408f48d389f6) (w 0x186c3b886629237 0x1e0a4a2c5e50c8a 0xd5c3ba49658dca 0x25f614682ca92ef)) (q (w 0x25dc21682370069 0x8e4264403588d2 0xd40068011033a 0x11a43388977085a) (w 0x1edc2f0401186ae 0x188448c8666806b 0x98411442398bd6 0x13ec15787c4885b))) (q (q (w 0x213c28d861d090e 0x208a234c4eb0a06 0x185c32886718a7a 0xc4437288a48f6f) (w 0x4ac19c88f30942 0xadc0a5814f0a76 0x11a429e861d09f6 0x229628187b709d6)) (q (w 0x124c469803f0325 0x14d429b84e10936 0x3c430e48d389f6 0x2294234853d0bce) (w 0x25743de48a58f6e 0x1ef623c86a504ea 0x25924aec3dd0c89 0x77419e84c10936)))) (q (q (q (w 0xcc015819f060e 0x11e4281838901ce 0xba43fa865681cf 0x14f4073838f0f0a) (w 0x234c0a740e786ae 0x18521c4c0f1056e 0xbc4c047859046 0x208e411861c805f)) (q (w 0xe3c019802b0339 0x11a4333402b805e 0x1952017c6650ca2 0x187a019c7bd114a) (w 0xcc33485e90712 0xdcc1df82d3005e 0xb641f4835706e2 0x1edc0738822805f))) (q (q (w 0xe24332403387d2 0x8e401985e90c3e 0xb6401780b30156 0x974429402f87d2) (w 0xd414686a48067 0x2ce23c88e6806b 0xd62a5895d0069 0x187407883dd0d1d)) (q (w 0xd601a85e70c8e 0x1994324854f1231 0xfac01a85e90c3e 0x4411b85a7005e) (w 0xd63c2864a805f 0x39e27d82a50fe1 0x13ac28f42398c2e 0x192a11cc5030472)))))) (q (q (q (q (q (w 0xf7411c43898a9a 0x241c3104239851a 0xd43ee82390bd6 0x187c3b88648806b) (w 0xe2211cc6690bd2 0xfa411c80350a82 0x8e620a84ac806b 0xa341c4c8750599)) (q (w 0x67a234c5410fba 0x46c0ee81770092 0x3c414682c70496 0x17ac31087dd04ba) (w 0x3c4477446988d2 0x11a42f4861f04ba 0x104c11c8371014a 0xd5c1c3836b006a))) (q (q (w 0xd60178011046e 0x8e62d285911061 0x153432288d10959 0xfac1f4864512ba) (w 0xd601780350022 0x9d422781b9058d 0x11a61b9821d05a6 0x12403087a9033d)) (q (w 0x5bc23480a50236 0x80426982130012 0x10dc27f85a1049e 0x5dc01f81d10326) (w 0x974151824b029e 0x17a4329861f01e2 0xfa411b8357006a 0x169c01784ab0022)))) (q (q (q (w 0xbe07180988023 0x4201ac4931299 0x2512008c3570eea 0x81400085991062) (w 0xd5c1b883c10992 0x85c28787f8807f 0xd5c01f84c90056 0x14ac12e87ca8057)) (q (w 0x7742f289450c36 0x3c11081a104ea 0xdcc1e0802b02ae 0x1fe2007c35706e2) (w 0x3e007850f0432 0x13dc21b84931221 0x8dc00784c88057 0xd5c3ba83570022))) (q (q (w 0x18544158604801f 0x11b422340118c92 0x9843a882ca807f 0xfe21b803e80c3) (w 0x26630788ff0c11 0x38e07282ed071d 0x19d20b7c0eb0011 0xd5c1e2419389e6)) (q (w 0x3e0ca800f002a 0x562ef82ff0c09 0x191a007c813001d 0x1e3a0cfc5470a8a) (w 0xba43a142058406 0xb440f7829e846f 0x77437a438f8596 0x11a635082c6878b))))) (q (q (q (q (w 0x9f43504591853a 0x16662a086b5071e 0x1ae411585070a39 0x1a8c0f2859d0d42) (w 0x147627782870716 0xb44165829b0d41 0x1b9435086e88537 0x15c214dc29b04fa)) (q (w 0x2c42ec45718996 0x1a3e23788bc8ceb 0x15ae27b82b90ad5 0x1a8e00480770621) (w 0x1a3e27981670d1d 0x6ca374c07f0119 0x6ca0f4c1e903e2 0x4ec03881f18252))) (q (q (w 0x9623a1c6e5027e 0xa6a12cc4f302ce 0x4a4234429b84b6 0x101e203858a88d3) (w 0x4ea2c5c18711b9 0x4a42c8446988d2 0x1e23a8c13b0b23 0x4dc163832103ee)) (q (w 0xc862c8829d0ea2 0x192228ec54d0a39 0xa6a2c8c615104e 0x7bc14e47518a9a) (w 0x1eb23b8c90f05a2 0x1dc4145827d0d42 0x192442a864684fb 0x15241a384308ee3)))) (q (q (q (w 0x1bae2a786ea8f0b 0x23ba3c7c6e510a1 0x202416647a984c6 0x195c14b858a8f5b) (w 0x195a2c5c9290a56 0x1ede0bb818708ae 0x16cc411c8130c9d 0x3c2fd89290cae)) (q (w 0xb54347864e8b67 0x3c2fd89290cae 0x13cc447468f85a6 0x2941b6843b0c9e) (w 0xdce347837286db 0x144c288827506da 0x80400785fb0c16 0x193a1b6c3570992))) (q (q (w 0x1a3e0aa8167087a 0xdcc27780a51059 0x1324100836d0cc2 0x17ec305868f06ae) (w 0x8dc06f436d801e 0x8042c589290b66 0x1324101861b0f6e 0x3c2fd836d06ae)) (q (w 0x1324101861b04b6 0xdb400785fb06ae 0x3400987c2801f 0x4e0b18718801b) (w 0xa1433786b10641 0x8de24b846281bf 0xac60d986ef0561 0x2fc09388f50459))))))))) (q (q (q (q (q (q (q (q (w 0xffc3c24321841e 0xdb618b843086af 0x1db21b9c549109d 0x121c0d9458b8526) (w 0x113447c84488b67 0x1a3e063881a8cdf 0x1ac62da87910a35 0x1134224802511f1)) (q (w 0xf2c1ed83108e33 0x1e461ee842e8edb 0x206e44e878b0e31 0x1d54144849b0921) (w 0x20c61ec8310905b 0x13408848518792 0x53c479853a90a7 0x11a40a0813a90ab))) (q (q (w 0x1f2e13a87ca88d3 0x223e35082bf1209 0x10ba44ec34d0869 0x1d5416848a58802) (w 0x1b940f4849c917b 0x7a446342818502 0x11cc23c82810fd6 0x84411b81b28503)) (q (w 0x13fc2bf825509ca 0x231e372851e893b 0x6820e5c1cb0d71 0xc9c21848d183ba) (w 0x228c14f48d3865e 0xe8a479c5351147 0xcd43e248f5851a 0xa72299c5030a66)))) (q (q (q (w 0xe2e1c582cb0b3a 0xa7a2cec1510df5 0x1df40d946fb8902 0x23dc37d84be8efb) (w 0x9f225fc7a70926 0x128442c427d84c6 0x1a8438281a68df7 0x10dc11581670026)) (q (w 0x69e07881c88027 0x72609485070e45 0x1b94145829f0df5 0x1bee14e87ac8457) (w 0x20220aec15d0e15 0x59c40d47238fd6 0x125418847ad84be 0x206e24081b28f8b))) (q (q (w 0x1b9414a849b1091 0x14141e88522852b 0x2166236886e9093 0x482437c57f0b41) (w 0x141c2d948f981e2 0x12141f2851a8b67 0x146c26e88e491ff 0x147c2d9852091cb)) (q (w 0x6ec22745b38dca 0x24161ee85b28377 0x9cc05083bb06d1 0x251a050c2110dce) (w 0x766043808303b2 0x2552139c4031259 0x14fc2b74369874e 0x15be27988c48777))))) (q (q (q (q (w 0x1312373c5470ead 0x13fc2b244c58a92 0x1d5e27588fe8acb 0xba365c5010d95) (w 0x1c34158402f840e 0xac612f851c840f 0xa5225fc545097d 0x13ac2d942958a7a)) (q (w 0x16ce27589048a3b 0x182462c3fb12c1 0x97c06f40618a8e 0x223e162888e81bf) (w 0x1eb2009c46f0025 0x7440ec47ad89e6 0x666155819883a3 0x20b20ecc5410535))) (q (q (w 0xa4c355482d8a8a 0xc42046ab89de 0x139c1c184451112 0xf8c11684e10a46) (w 0xa4c06a822909de 0x107e2b7841e8007 0x2312017c35b005d 0x97c009456f8756)) (q (w 0x6662a281988027 0x15c2416c28d1059 0x1f1a444c293018e 0x11823e3c29307ba) (w 0x141c40d48c5864e 0x206e372851f0a42 0x95247fc0550229 0x22482c4d509c2)))) (q (q (q (w 0x1fb434e4907831e 0x243e095814a8fdb 0x10ba488c3490861 0x147a48cc3c907ea) (w 0x16d2496c4dd099e 0xf7c18845b58a0a 0xfac04c43df879a 0x39c39c409987d2)) (q (w 0x39c2f5494587d2 0x226a4a3c3e907d6 0x8ac1d1489b87c6 0x2576220837a92ab) (w 0x258616681eb0d71 0x2596316897f0c61 0x1dca4bbc7cd0bf5 0x7ca3b9c5c1051a))) (q (q (w 0x170c14682cd0392 0x3c1f181c98546 0x2606146896092ff 0xa3440d81ed0599) (w 0x13841f5871c9313 0x147c2e981cd0316 0x24b44b082cd0d72 0x724276828d12aa)) (q (w 0x5444bf800f0546 0x25fc132877292ff 0x148a3b9c97702a2 0x25de43786e50902) (w 0x1f344a284210bf9 0x10863b983870a96 0x108621087cd0bdd 0x4a409a81f3011d)))))) (q (q (q (q (q (w 0x20420e8147067a 0x170c318831107d6 0xefc1f183e507a2 0x3c315408f801e) (w 0x148c4ae8466826b 0x954482841109ce 0x1cd4004818f00fa 0x1b1c27684ff086e)) (q (w 0x1cd610082548bdf 0x564398804f043d 0x18342e785ef0ca2 0x241c12a404f89fe) (w 0xdf41bd80d309ce 0xecc02787c305a6 0x23c09a84ed0d8e 0x104c1c380d70216))) (q (q (w 0x15042a584ff02a2 0x1dcc210828d0546 0x13e30d85fb12d2 0x8742bf818b0e69) (w 0x13fc13a828b0dca 0x42e0c581b2811f 0x192a027c04f0bc9 0x60210ec5490a7a)) (q (w 0x34c09f421f82ae 0x2040a7442180de 0x169c02586268bdf 0x35c15183dd051a) (w 0x153400785f10c02 0x3c2f8862512d2 0x1ae40c589048d8f 0x191235cc2cd0a3e)))) (q (q (q (w 0x23c35c4731809e 0x1ae2047c0d70546 0x13b406b82a3051a 0x1ae64b4854d07aa) (w 0xf5427689610b79 0x444151828d0a9a 0x13b435c85ed011e 0x1b1c398854d07aa)) (q (w 0x72c168408f809e 0x153414681cb8596 0x13b435cc3d50b7b 0x23c30882650c2a) (w 0x11aa047c04f001e 0xc440c584a311a6 0x178424384850366 0x147c28385050b4e))) (q (q (w 0x17542eb887b125a 0xf54276854d09fe 0xa3400785db0bbe 0x13e027808f0bb2) (w 0x55411082750e35 0x12414d888f034a 0x24e2047c25b0222 0x61c27f808f01ae)) (q (w 0x166447e860e811f 0x96c3a8808f0c0a 0x1e1c3e0408f809e 0x23e047861a8443) (w 0x14a2092c5750249 0x17ac3a885df128e 0x13c04785d903b2 0xbc0928582809f))))) (q (q (q (q (w 0x134028858702fe 0x38410182411256 0xf542a68980805f 0xe341ad8586811f) (w 0x181404c812591b2 0x16fc2958297011e 0x24ac026805100aa 0xbc354860101c2)) (q (w 0x3c229804f032a 0x134439860e809b 0x114c007802f0c02 0xba026c195009e) (w 0x384101869702b6 0x23c4a185ec811f 0x13c229804d1256 0x13e0608732809b))) (q (q (w 0x532047c0e10249 0xcac19481db03e2 0x255429983de824b 0xdc1c8415b8556) (w 0x17920f8c0e50482 0xc4c188404d809a 0xf5448c8913086a 0x13b41f188c68653)) (q (w 0xe36174830486b7 0x11921efc1851035 0x12f425a81a90ed2 0x6a623884310f0a) (w 0x125418881e90989 0x1374283850508c6 0xc420f4c47109aa 0xb7423384630662)))) (q (q (q (w 0x141c28283830e0a 0x10dc27684d509be 0x1e225ac3d508de 0x121c218813f127a) (w 0xc42262c3d510f6 0xb7418845758a0a 0x5660ac81808b33 0x147c48f84870969)) (q (w 0xa341f1818192e6 0x12d6276829b0c2a 0x1314197833508c1 0x247c2cc82e30882) (w 0xe0c35e831b0766 0x147c49684df0a0a 0xe1c14683e31136 0x72a18dc4ff09da))) (q (q (w 0xc6c146826507c6 0x13b402680a5096a 0x147c1ef81e88637 0xfa43c283b283d3) (w 0x15d426f85290d7a 0xa341f189170a3e 0x29418d84ed070e 0x137c4b6431b809a)) (q (w 0xe1c14683e30a3e 0xc6c20984ed014a 0xec4489431b809a 0x4fc1dc83230622) (w 0xf744b989870276 0x205c0e44323851a 0xc8c31283eb001e 0x3c1c3831b0c22))))))) (q (q (q (q (q (q (w 0x25820e4c04d014a 0x4fc0e282a90afe 0x11a449c41c5851a 0x88218dc18704b6) (w 0x171c1748441031e 0xc14173800910e2 0xc7401087e700ae 0xdf426f84e305a6)) (q (w 0x13fc1d980590d7a 0x191c027813f07c6 0xc6c2fa83e3051a 0x189430a828d07c6) (w 0x134052800f070e 0x23f40e4854b0a9a 0x147c0e2890c80af 0xf8c146854d12e6))) (q (q (w 0x1c420e4c0a5038b 0x8861f1850506c2 0x13b41c182d30605 0xf74218833d130e) (w 0x25b431243038a9a 0x1bc41c883e90606 0x814016803706aa 0x3c1c381950b0e)) (q (w 0xc0e10180e10482 0x23f4322854d0595 0xa5c1818265051a 0x2b411a80a50e06) (w 0x15340c0431b814e 0x1bc20c0c3e3051a 0x38446c808f006e 0x7ac3a1403787d6)))) (q (q (q (w 0x114c18d408f858e 0x602191c04d00ae 0x3c3548601014a 0x114c0068036866b) (w 0x183419a8605032a 0x152c14681e8801b 0x23f4302803787aa 0x3c3548601001a)) (q (w 0xa341f1808e801b 0x19f42df8297011f 0x38405280990b3a 0x181204cc00f0c02) (w 0x9942f680990d72 0xc8c30086a9001a 0x114c0078057046a 0x714310400d809a))) (q (q (w 0x29427688730c96 0x16f202bc04d001a 0x6060c0809984ca 0x13b443983e30c96) (w 0x340528057046a 0xf744524057809a 0x18c431283b10a7e 0x34007838700ae)) (q (w 0x140c17e835a80af 0x71401b809883d3 0x15c1f184ed014a 0x7a43254037809a) (w 0x3402b821d006e 0x184414a86c2806f 0xfa41f9867d0622 0x23dc44883bb052e))))) (q (q (q (q (w 0x18c4312850309ee 0x3c02b821d006e 0x1ffc3334037801a 0x15e4398037001a) (w 0xb6a04cc35512d9 0x155c2cf858302b2 0x1c2418482ed0aa6 0xcfc0ec85f100b2)) (q (w 0x8d4007863108a6 0x1fc20acc0a7015a 0x9ea0e2c1f107d2 0x167413285c30a82) (w 0xa5c0e28587032a 0x38410187030482 0x18b427b81590c22 0x114c00780570c62))) (q (q (w 0x13405380ad001a 0x1f744c44057806e 0x15c00683e30a96 0x8120acc23509da) (w 0x26620983870132 0x1674132808f0ba5 0xa5c04c8587032a 0x38410187030482)) (q (w 0x3405284530c42 0xdc02680a7015a 0xaac47b403782b2 0x184201bc057006e) (w 0xa5c1f4867d12ca 0x140c29e88f71122 0x15c25580370c62 0x180201bc00d001e)))) (q (q (q (w 0x34307800f10e6 0x13b40e4400d806e 0x60201bc00f0bb6 0x29401b83d509da) (w 0x177c00785db009a 0x7240264037801a 0x3c00685db09da 0x99438281a880af)) (q (w 0x210414e82cf004e 0xe0c098828b097a 0xef428f851b06e6 0xd34188850506c2) (w 0xd5c2a484ed0862 0x125c260402787aa 0x21ec28386e51012 0x1094188847f1096))) (q (q (w 0xd5c02b802707ea 0x13405283870652 0x3c2ed83d509da 0x177c01b8549001a) (w 0x342f588fd001a 0x13b42a0815a804f 0x3427b800f0bb6 0xde0648027804e)) (q (w 0xbd42358339008d 0xe144898598809b 0xd8442683d50a9a 0x9c01b83ad0f5e) (w 0x15e0728178806f 0x1912047c2631261 0xd341884037806e 0x10d448985a30133)))))) (q (q (q (q (q (w 0xdc2a483ad07aa 0x120437d40e5804e 0xf8c28f85210a0e 0x56e072864482b3) (w 0x53a0bcc2e711ad 0x13ac42c4181884e 0x7160ad81348353 0x5620e4c2031245)) (q (w 0x16720acc28d09da 0xde422741d981c2 0x7c620f860e83d3 0x816145829f0d35) (w 0x87627683e31119 0x5ce22781730705 0xc4213dc0cf0ce5 0x11fc359850506ae))) (q (q (w 0xa561ea828710f6 0x5e214fc2ab1141 0x5e61ea84ed110a 0xb6e0bd82eb12a1) (w 0x244a173c5a70ca1 0x95c4c242eb875a 0x11fc26f817885db 0x13b4146887b0a3e)) (q (w 0xc4c21a42fd87aa 0xbf435884df02f2 0xc420bcc3d509da 0x166446b84df0eae) (w 0xc2606a85d685fb 0x1fca0d3c25d034d 0xe8c18f848d0372 0x17fa18fc4ed0d3a)))) (q (q (q (w 0xe1c18f87390a52 0x19542d381f0863f 0xc7c1f184ed0746 0x7c60ac828d11fa) (w 0x242a18fc7770919 0x21d43f9432389da 0xc8a194c5fd0bfe 0xd142e94323851a)) (q (w 0xa744b086670f32 0x1e3219ac521090e 0xf8c19a4345867e 0xa34194832309da) (w 0x1ed20f8c1f102b2 0x63c46e432381e2 0x14b40ee88008653 0x197c1f5833f0966))) (q (q (w 0x7c614681f102b2 0xa34276890b0c95 0x1fdc257433583e2 0xa340ac81f10c8e) (w 0x137c40241f1866a 0x32448e813f0fce 0xcd614683e309da 0x247429c870f0fcd)) (q (w 0x1e221abc0d5027e 0x6bc43b435b84c2 0xf8c48e87e6835f 0xf8c276835686e7) (w 0x14a43314357851a 0xa8c0d785a086f3 0x77c25941af84ba 0xe4619e84ac870b))))) (q (q (q (q (w 0x198a1d1c54b04f9 0x137423543b987d6 0x2b405385608777 0x21cc1dc837887bf) (w 0x5662a581588773 0x197a1f5c0e70c35 0x116a213c61b0ce2 0x97c001444185d2)) (q (w 0x11a601385e2889f 0x29405680a70605 0x11fe2a5889a8607 0x5ca259c549083d) (w 0x24a432141738376 0x24a42fc41bb8772 0xb9e173860c896b 0x24a430485a70c99))) (q (q (w 0x246418844c1896a 0xbac1d684350626 0xc6c4a142eb87aa 0x704472431388d2) (w 0x1094242832510f6 0xfd417e85990622 0x7061ea84ed07fe 0xcf41c289810b95)) (q (w 0xa8c0e086590862 0xc4c30c83d509da 0x1824439865d05d6 0x56423a84c11252) (w 0x6ec2a684b50376 0x6ee0dd854d083e 0x9520e0c3610e25 0x153417540ff81fe)))) (q (q (q (w 0x24a42f183b90c86 0xf5427688f485d7 0xc4e1dc89290c86 0x4140ca8303005d) (w 0xc0c3a886188607 0xc0c15886088607 0x190c0dd83130cba 0x6ee17589290772)) (q (w 0xbae1b984df100d 0x152c1dc83350bbd 0xca4004430383e2 0x82c15182570046) (w 0x85430a80110b22 0x32008c5910186 0x152c181810506ae 0xda011c1bb03e2))) (q (q (w 0x6ec2ef83a3125e 0x3201bc0230772 0x8c01b8105089e 0xee4072400d8376) (w 0x32011c00d0376 0x3fa01bc0230966 0xf5417540e5831e 0xdc011800d0526)) (q (w 0x56a006c02301aa 0x148a011c1bb0772 0x8a427084e7113e 0xa1c276826104f6) (w 0x148c2228230806f 0xdfc1be84df09ce 0xa1c27680370766 0x8c006838707c6)))))))) (q (q (q (q (q (q (q (w 0x177c4a18010806f 0x143c01b80a5019e 0xee401185f50376 0x6ec009815a8023) (w 0x3600883b9001a 0x342a6841f0045 0x117c19884a4801b 0x137c48283a503a6)) (q (w 0x4627d85350a6e 0x159423084830365 0x253426e85090a16 0xa942a284930f4e) (w 0xb3413a87f88027 0x19141fc854701ce 0x8240ee82a5067e 0x18e4331865f095e))) (q (q (w 0x1e9433140238c36 0x39e2d3864e806f 0x1404011801308da 0x186c31c86630cae) (w 0x197c19f820881ff 0xde081803682b7 0x140401184710025 0x195c30d86390cc6)) (q (w 0x182a011c0ff0bf6 0x18e430d8023006e 0xba443486ca8047 0x3fe1fc88f1006f) (w 0x18e40ddc1030c35 0xa943af824a83a7 0x8c30d81d30cc6 0x44404b80e883a7)))) (q (q (q (w 0x85c10d81570992 0x1514104409780b2 0x13220f8c41b059a 0x29c10c80010aba) (w 0x7740f881150e5e 0x17ec02c80970342 0x144c13a82a504b6 0x260c1e0845505de)) (q (w 0x74c30d86630cc2 0x95c30540018046 0x186c0e98001012f 0x420683ea8003) (w 0x631c86630bca 0x232c268883111d1 0x1f6c28185010d02 0x233c49a41d387f2))) (q (q (w 0x115422b82e902ee 0x74a0f8c6450c36 0x14fc3ed8331056a 0x1e4c1fc85011242) (w 0xd7c1d3839a83a7 0x40dd81f08413 0x601186630c72 0x109a0ddc25d0c35)) (q (w 0x198c206815b0956 0x19141d581d283e3 0x186c07b866303e2 0x3dc1d580fe83a7) (w 0x3dc01b839c81ff 0xf044c14037881a 0x191401b83a90c56 0x6ec0e9866101fe))))) (q (q (q (q (w 0x186c33180230002 0x203c31540018c72 0x97407b89830782 0x217400440238cc2) (w 0x246c3b581210172 0x191412e83ab01ee 0xf9418840238046 0x56c3718977006f)) (q (w 0x134c270818b05e2 0x3dc280824f0496 0x256c199814e81ff 0xe941d5864501fe) (w 0x92c01183e9073e 0x3dc280824f09ce 0x974383852706f2 0x12543d940238c36))) (q (q (w 0x6ee14b866c81ff 0xfb414c859b0b61 0x104c293852b06f2 0x6ec29541d38002) (w 0x6ee31c85010206 0x7c608187b71271 0x18ac27683e31065 0x1f344c180a50162)) (q (w 0xc1420c841505a6 0x1642938379106a 0xe941af83b4842f 0x17ec10b82e9073a) (w 0xde41f4810303e2 0x19142f285270a02 0x8c0e981bb0c16 0x630d80010c72)))) (q (q (q (w 0x1232011c3c9085d 0x20bc18341bb89d6 0x1b8c49241d38226 0x1b9a0f8c2210792) (w 0xcc308421789f2 0x1a140e286290ace 0xeac311841304fa 0x14141e486b3075a)) (q (w 0x243a019c02303e2 0x23a20e2c0f10566 0x14141de814b09a2 0xf2407881c50256) (w 0x147c2688710838b 0x7c61e485050dca 0x86637f843b0c0d 0x88615987a104a9))) (q (q (w 0x9ee1b581030761 0x9ec11084e70e21 0x8c01981c503e2 0x1c420e2c5050792) (w 0xf2428281c509b2 0x7c60228254838b 0x1204110c28b0a41 0x15341f881c484f7)) (q (w 0x18040078602838b 0xce1fa803284fb 0x18d414d85a70be5 0x13ac359827d001e) (w 0x8741e4828d0a3e 0xa4e2a681c50a0a 0x189c14d85a70be1 0x9f427582930533)))))) (q (q (q (q (q (w 0x714146821d0a3e 0x153428283c90d66 0x1acc2d3827c838b 0x87600683870a9a) (w 0x9f614d82570f7d 0x872149c00d0c01 0x342f8862707ba 0x223210ec54d0536)) (q (w 0x153410e84eb07ba 0x18b43cb85c2843b 0x77439181f30567 0x14ac14b828d059a) (w 0x140c2a6800d0c62 0x189a10ec21d0a0e 0xa6414942b58b4e 0x342a6821d04fa))) (q (q (w 0x93426a8778843b 0xb2439181ff0ab6 0xa1c2a6816d0afe 0x95c33d882b0416) (w 0x78c0ffc2570f8e 0x5e20f1c54d0a1e 0x18d20bcc54d074e 0x5e430185f30b4e)) (q (w 0x17c415a860082f3 0x5e610e81e302f2 0xcf41a483850b85 0x17c43c284310c5a) (w 0x12144b9427d87ee 0x15341ee827d0622 0x5e410e8623038a 0xfdc2c488c084fb)))) (q (q (q (w 0xd7c1d3836905fa 0xe142e242938a02 0x10c431d833d0692 0xffc2f983d50f0a) (w 0xa4e2a681c50526 0x21ec26e84df02e5 0x166418884850a36 0x13ac13e83d50526)) (q (w 0x7142a681e302f2 0x180a0b9c751043a 0x3c05280b1104e 0x153427781fe82f3) (w 0x14c08841e38ea2 0x258402585c501ae 0x121c2bf83dd051a 0x17cc2d3863509d6))) (q (q (w 0x5e40f189730c06 0x5cc3a8800f0bba 0xfec21840538a9a 0x78e40985f682f3) (w 0xd242e487ab0f2d 0xfdc3c2843105ce 0x15fc1c441ff8a9a 0xc44361848b05ce)) (q (w 0x25cc14681c503fe 0x14c1ee82ed03c6 0x7162a681730ea2 0x78c0e285a70431) (w 0x1d441ee82ed02e6 0x15fc081804a82e7 0xa344b9848700a6 0x42c235404b8a9a))))) (q (q (q (q (w 0x12c0b94053886e 0x1e5c2e2404b87ba 0x69c3c7410b8c76 0x153446a829b0cf6) (w 0x12e1ee804b04ba 0x10ba0b9c4f91241 0x15341d583dd07f6 0x8e1f88022838b)) (q (w 0x237a0e0c3cf0381 0x2520f1c49f05e2 0x1a5204ac4f907f2 0x11401541ff8546) (w 0x35435b40458fea 0xd0c1c2421989ea 0x9f63aa82ca843b 0xa4e25883430b8d))) (q (q (w 0xa66007800d0c49 0x6a214dc4030621 0xeac21941a988f2 0x5ce1fc8172856b) (w 0x13e4199833911f5 0xbbc22d42e7829e 0xd641b8417d82fa 0xfe415a40ab8156)) (q (w 0xfe439f42b58a8e 0xbb618a842e85d7 0x862177c3c7085d 0x2bc2af421987ae) (w 0x1644a540a98152 0xb2c35f82d0815f 0xc0e1d6897485fb 0x8b2067c0cf10cd)))) (q (q (q (w 0xc4e27784e10a2e 0xe0207fc2f101fd 0xcb4046431b924e 0x11ec22340938126) (w 0x3ec0808008864b 0xce61e78310866b 0x74a1abc2e908a9 0xf8419c41d380b2)) (q (w 0x13f4178874c8673 0xda61e3831086b3 0x22721b8c0c90bd5 0xa5c33f438187a6) (w 0xe2621b85ae870b 0x15421d1c8e10985 0x10142cc43b19012 0xf961e7837e8773))) (q (q (w 0xc42181c0c90605 0xcd42b9434b8696 0xfc41a38098866b 0x258a04cc42f086a) (w 0xe041b443338666 0x2661d380990ece 0x1d5416643698a9e 0x666206819887d7)) (q (w 0x1d5414484970921 0x1d8c0f687548833 0x13e40cc441b8dea 0x7b437287228333) (w 0x3fe27e80fe884b 0xbee42188c305f5 0x109e08185010749 0x1163fa804505f1))))))) (q (q (q (q (q (q (w 0x19da21ac5451121 0x111e19583270cf2 0x1016202840b0621 0x14ca212c54b0849) (w 0x23ca227c4f91146 0x113a22dc54109f2 0x9241d2444f8a82 0x10141ce424989ce)) (q (w 0x13e4410446981e6 0x134c14e877c88eb 0x239c40d8481099a 0x11d223dc6e50a96) (w 0x3fa23ac4990812 0x13e43e840ff88da 0x124617b88988907 0x2200ec0cd0039))) (q (q (w 0xc1400e82d311da 0x24ec1cf82e90996 0xea41af840508d2 0x7607983e10092) (w 0x132c169838d0741 0x1aec1af837f06fa 0x1241d4836b003a 0x1aec08e401d81e6)) (q (w 0xea4079801d06d6 0xc16069893e803b 0x4f21bfc1511161 0x4f60f581f30eaa) (w 0x20ca0f5c5091071 0x1632202c4f105c6 0x40417944698a8a 0xe4c1ca853a85e7)))) (q (q (q (w 0xe560eb84a68727 0xb96010831d05c9 0x26c00c80390011 0x9c613881468033) (w 0xc76108812904aa 0x1fba24cc7170221 0x18f2197c2f9065e 0x158a252c62f001e)) (q (w 0x91e105822d048e 0x62c3ae81d704a9 0x1ee42d744a789fe 0x12c61b38007086e) (w 0x82c13382450459 0x1e7c112866e848b 0x1427984370142 0x27c1b3836309be))) (q (q (w 0x9142588462800b 0x10dc27f809d000a 0x3f417c400589e6 0x16bc23182550662) (w 0x14274826d000e 0x13cc27f84370416 0x1e7c1138718800f 0x1c12380c30136)) (q (w 0x13a4137826904da 0x82c21b84ff000a 0x2fc118400589e6 0x6cc0b684490386) (w 0x13cc10584370316 0x11f41ca4007800a 0x6cc113852f0892 0x129c12a825109d2))))) (q (q (q (q (w 0x13cc105809b013a 0x118c2d78331000a 0x1e27f8437000e 0x5b422481c30461) (w 0x3e4253409d89e6 0x14003809d0366 0x1e6a002c20b086e 0x2427981710e32)) (q (w 0x10dc15182570652 0x18c2003c0050416 0x27204fc63f001e 0x82c21b816d0e32) (w 0x13cc43540a189e6 0x1664192831081f3 0x95413684e906c2 0x82c22f82f90086))) (q (q (w 0x159407c81b309e6 0x125427f8007086e 0x70e0b8800881fb 0x1cac0044225831e) (w 0x8960c78225044f 0x10dc00280fd08ce 0x89a07ec4ff000e 0x118a113c00902e2)) (q (w 0x1c0028437044a 0xddc226422589fe 0xabc274816d013a 0x129c12a875b0a5e) (w 0x89c0c785af0086 0x14279820b086e 0x3f411284ff000e 0x141134007844a)))) (q (q (q (w 0xbdc2be409d886e 0x125424740fd89fe 0x8c4224831104fe 0x24012808b05c2) (w 0x1132012c4f3086e 0x6cc28680250386 0x119c230818b0142 0x14279820b09fe)) (q (w 0x10dc00380fd013a 0x8dc28c848e804b 0xd940d984e90316 0xb8411883110a1a) (w 0x5c422684490e32 0x82c27f80a10012 0x3f404e800509e6 0x1c01282f1086e))) (q (q (w 0x95c15188dc800b 0x16002845d0416 0x13cc0b682910461 0x963ce8052800f) (w 0x207438a82790e1a 0x13cc10584ff04ae 0x13fc0724053800a 0x1c340b687de8117)) (q (w 0x75c04ec4f30afe 0x10dc27f818f08d6 0x22e105808b000a 0x13fc3cf81cf0139) (w 0xa0c01240a184ae 0x243d882790e1a 0x14c04580a10136 0x13cc10584ff04ae)))))) (q (q (q (q (q (w 0x3440044005800a 0x3c2ee4025817e 0xc6421840538bb6 0x26e058862a8117) (w 0x286143854d0715 0xb1a05fc48b0441 0x131c07140e584c2 0x3f6278888281c7)) (q (w 0x9020c7c4f905d5 0x151414f417f82fe 0x73e27a86ac8387 0x7fa110c3fb12dd) (w 0x102422341ff8206 0x276150809c844b 0x4a113c3dd0b79 0x103c173401389f6))) (q (q (w 0x6be07881ae8483 0x215a0f4c4f303d1 0xcb40924245914e 0x91e0078626824b) (w 0x10b2128c0f50011 0x1eec3c142678196 0x9a6275854b08f2 0x9b627c83f91155)) (q (w 0x1d92137c0c11175 0x18a213cc3fb05da 0x259a141c00f001a 0x18dc31483dd069e) (w 0xa0c31b86e30506 0xf742a681788523 0x1b8c1a7800f0c6e 0x5e6148800f0c6e)))) (q (q (q (w 0xfec141c2830c6d 0x1932148c54d0f22 0x1dbc15382d50a3a 0x19643cb81dd06de) (w 0x25cc18b83110f0a 0x5e42e583dd0852 0xeac2f183a70c52 0x10c414186e30522)) (q (w 0xa0c1fd854d07ba 0xa461fa82ee82f3 0xef214fc4a10ddd 0x76a150c12b0796) (w 0x11b40c684650082 0x4841fd893a8083 0x82c36a42af8756 0x3b41b3868085ab))) (q (q (w 0xf8c1f742e18756 0x244c45b831085cf 0x8fe396823e85d7 0xf9a176c2df06f9) (w 0x2162177c30b061e 0x11b4009432589e2 0x4608180108027 0xca61d2845f0a75)) (q (w 0x1fa2196c0a512e9 0x70c022436783ba 0xd1c1fe843086ef 0x374429438b8a9e) (w 0x7ae18781ea872b 0xef630582610ec1 0x182a1e5c70d0c15 0xd1c1884287850e))))) (q (q (q (q (w 0x5b41144347878e 0xf1e153829d0e1a 0xff621b846d01f1 0x10a627b85090a69) (w 0x1b3a02bc0e300ad 0x4f437440e38a92 0xf3c39e413d8eaa 0x4cc42d8754879f)) (q (w 0x111e19f89328267 0x7aa224c0f50921 0x11f425441eb8806 0xaee15d829d054e) (w 0xa82160c2c10831 0xeec29d42a187ea 0x1ea4047816e8777 0x51a047c42d02ca))) (q (q (w 0xb520a3c14b066e 0x2c437b416f84ae 0xec01c824a84af 0xcde364860a85ab) (w 0x20ca1fac5930c15 0x1d543c0441989e2 0x99a0f6c1ed1012 0x1f2c28a444d82d6)) (q (w 0xa64319445d8a5a 0xfce1f984288533 0x117e210804f0011 0x10ee30b87010875) (w 0x21fa018c0310c15 0xc4449b83db00ee 0x30c11842a18542 0xce417640c3841e)))) (q (q (q (w 0x103419a42ed8622 0xf6e24f8894866b 0x15ca128c2510ae5 0x202a128c25101da) (w 0xd841f2446781e6 0x3f4111852287cb 0x3f628283cd06c2 0x53603f82b90299)) (q (w 0x53409b8071040d 0x127c20486dc8447 0xde1e8803686c3 0x18d21e1c3c30a21) (w 0xf5c13743cd87f6 0x14840dd851e84df 0xf46142860a8377 0x16d21bdc59906f5))) (q (q (w 0x3cc08f430d861a 0x103407d85548917 0x1494305448f8556 0x2432142c275050a) (w 0x8643054491899a 0x35606a860a8433 0xfa071c34d01c5 0xd3627884790b32)) (q (w 0xbea063c0c70c15 0x182a17dc30f0806 0x34315420f841e 0xc3a253c661061f) (w 0x152c13d430f801e 0x986130860a84f7 0x182a254c46f0f59 0x151c112435b86b6)))))))))) (q (q (q (q (q (w 0xa3c3054225856a 0x5ae0b5860a851f 0x182a0b0c1610c15 0x8b430544b18cd6) (w 0x8c6118860a845b 0x182a114c2290c15 0x2ec30540d181a2 0x32e065860a8177)) (q (w 0x182a259c4ef0c15 0x13cc30544b589ea 0x97e12f860a8983 0x182a0b2c1650c15) (w 0x834305420b8416 0x9fe13f860a841b 0x182a0b3c1670c15 0x5c4305416d82da))) (q (q (w 0x99610a826482e3 0x182a00dc01b0c15 0x1f5c30544c38f16 0x131e3ac860a898b) (w 0x182a119c2330c15 0xfbc3054107820e 0x13663ef860a87df 0x182a274c8070c15)) (q (w 0x22e430544ef8faa 0x13d6359860a89e7 0x182a27dc88b0c15 0x24bc305422f845e) (w 0x10fe21f860a8a27 0x182a20fc41f0c15 0xbfc305406180c2 0x64e0c9860a85ff)))) (q (q (q (w 0x182a103c2070c15 0x96430543218642 0xac6158860a84b3 0x182a28bc8470c15) (w 0x37c30545198ae2 0x146e347860a81bf 0x182a28ec58b0c15 0x222430540038006)) (q (w 0x14ce355860a8a5f 0x9a0f4c1e90c15 0x10b43054027842a 0x10b634f860a842b) (w 0x182a067c0cf0c15 0x73c30543138626 0x27604e860a839f 0x182a050c0a10c15))) (q (q (w 0x3e430540e581ca 0x1e003860a81f3 0x182a012c0250c15 0xb9c3054005800a) (w 0x99e133860a85cf 0x182a047c08f0c15 0x30c30543c7878e 0x1136226860a8187)) (q (w 0x182a14ac2950c15 0x5bc30543fd87fa 0x3f607e860a82df 0x182a111c2230c15) (w 0xeac17d44a98952 0x244c2ba851e85f7 0x1534175453d916e 0x1b8443c822885d7))))) (q (q (q (q (w 0xd7c278837a8a7f 0x5341e5437b874e 0xc3c311414d8446 0x142420185308447) (w 0x253c11843cb89f2 0x1e0c134831909c2 0x1304143854b0d4a 0xc66002803084d3)) (q (w 0xfe415a83150d11 0x100e07983a4856b 0x8b2298c1550e9d 0x1d2a2aac287018e) (w 0xebc4314557841a 0x7c602181f08ab7 0x17420c6c18d046d 0x25c125423789ae))) (q (q (w 0x150c44b44d7813a 0xa3c0b582308abb 0x15861f0883c8abf 0x158e03780d1027d) (w 0x94421782c3002d 0xeac1fd856f01e6 0x16c07a811a802f 0x159e0b8823080b7)) (q (w 0x1b022b8c0c70429 0x3c31c457387b2 0x15341ea89128aeb 0x160e1ff89108afb) (w 0x15f41d3800d0c71 0x98e13185fa8afb 0x15f40e285750445 0x162614b897c8b0f)))) (q (q (w 0xe922c5c4d1044d 0x25242f184fd05e2 0x162433f80d70b16 0x15f402983f70a9a) (w 0x8d42c382650bf6 0x162e40985e08b13 0xa0421883910bcd 0x153440985e107ba)) (q (w 0x176c2c4805307ee 0x1a82029c5870afa 0xffc1b7814b0252 0x10c41c8862c8503) (w 0xa0415383dd08f6 0x15f41ff854d01ae 0x503 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,704566),(1,139102516609076),(2,127008962437172),(3,9335083923479846879284),(6,16980287575),(7,712789),(8,77380661375799829842084023),(9,1148550411634647223),(10,68917036850263168278495256),(11,1040455223746420889),(12,10134659209),(13,846777894210412596),(14,118211795427380),(17,9445872500154771898583),(18,10000318516),(19,1139537709519003701),(21,1148550411634647206),(23,30830818381368988665061396),(24,8412152194057900466201),(25,1153060607929049172),(26,9445881521099398504638),(27,16980353230),(31,9003096605238333579460),(32,596759038545247553771170816135),(34,9408924972111030304974),(37,16980385975),(38,609136323133350497794323972231),(39,120960574783635),(41,9335065925016336375832),(43,47832447131655),(45,7932928698149116190855),(48,9408852890872391565364),(54,3099363781346339233798),(61,247720521641435143),(66,999912929481638023),(68,571993285661066193087746924678),(69,9445746397715199795397),(71,554661822953466002717451386932),(73,932341889620869256),(74,1148557008301646014),(75,12416639028),(76,1153054010859249877),(77,116551789518869),(78,125906900672564),(79,139652339761278),(80,139103321915444),(84,1824004580007124998),(85,50583239565331),(87,382835108136296470),(89,139104396026076),(90,9076870067985173766183),(91,53330877554705),(93,84122639949876),(95,1153060607593390253),(97,9002970478055991173172),(99,10268876852),(101,84122639835188),(103,7859159753297231028276),(104,10000310324),(106,14295408692),(111,11342610484),(113,9335137992517187469517),(114,855787295105818676),(115,15301255209),(116,3173083187703512612868),(124,8892375604550803234868),(126,42041825443646537109557233356562014260),(127,1085494519158989007),(131,4949373458314025134617996554346517),(133,1080981567977472048),(146,7711671372398875476134),(153,855787843116736653),(154,1736791),(158,990895831602266248),(163,113812205420694),(166,9408839361381476212788),(172,16980517077),(173,1966177),(174,722987209224346665920328048644),(175,88255274414892394825711620),(176,95119098552372),(178,92919806599220),(179,125905424130100),(181,95118829854772),(182,125905692565556),(183,968374536339898420),(184,125905155432500),(185,1148557009174143191),(188,139103657795686),(190,6912663559),(191,88859811125191751070040070),(192,9482639883112631419022),(198,74357830281905344559308935),(199,1148541614467752086),(201,125906028011572),(203,62129320009769),(204,17114734807),(205,22542538678277),(207,141304357847136),(211,140749770711193),(212,1139543212379906212),(215,1040434880297771153),(219,140202833797304),(221,633901773896658347768967299244),(224,17114554581),(225,17114734799),(226,139103322169497),(228,463901001746030614),(229,9445872510600199241912),(231,959370087072161844),(232,9076838540038198648975),(233,609133602644441458769637146649),(236,3579060193706555678737),(241,9408884439714182652111),(244,4787215711312250152694669764755508),(245,77380661402831324217827543),(246,132505916547220),(248,9076694405056833142919),(249,12483698833),(255,118209849516210),(258,1148557009711145149),(259,140199410892852),(260,9076811516241478590662),(261,12282388532),(262,12550823988),(263,12013690932),(266,846766900167999540),(267,140204511600855),(268,123709488275508),(270,7583637521),(271,727939572700690847966047551493),(272,123709488275639),(273,139102583947348),(274,9408852906269715587225),(275,139104597319864),(276,846777896022474804),(277,140204712976573),(278,9002857885867223187508),(279,8449437548706731819060),(280,9002857882567748780084),(281,1153060605177004084),(283,1148548762098712766),(284,23422033974),(287,391851654649405462),(288,1148536116372553878),(290,609136020532996765649315479700),(291,125358553464919),(292,74357129229051205103542439),(293,855785096552431766),(296,8523395679932774555780),(297,382835107532316694),(299,414377898519330841),(300,1031427681043161140),(303,12416524340),(304,12416393268),(305,12416393256),(306,833265997897203765),(307,846766900167876660),(308,9335137994715539210292),(310,9408852906269715611783),(311,1099002018633785491),(312,7600914334117092573328),(313,1148538315932745878),(316,1153045214162247885),(317,139104395952301),(318,140750240546990),(319,139100906020916),(320,9335065925023987040279),(321,139103657705574),(322,103909553528857),(323,16980090932),(327,12684992564),(328,1153045214363582677),(329,1008885488952279088),(330,9445872508951267549236),(332,139103255052384),(333,1148540514956067020),(334,1564844),(335,1148555909729673388),(336,5192915901400552931151704545722501),(340,108313439240333),(343,8302003208254521524359),(344,139103321792564),(345,1080980468465827888),(346,9408852906269715570841),(349,633902075796035834801705967801),(352,633901471333126028036807303353),(362,855785096552194183),(364,141295700902000),(365,463918594066292761),(368,1148541614467260563),(370,14228693133),(371,1139528917520515124),(373,9335065932174102036668),(374,8043753310768690528389),(375,1135030266232471759),(377,9076798001593970188423),(381,77078097834468499038855321),(382,1153024871183614117),(383,1026941672595071028),(384,62128917102660),(385,123709353918617),(386,14295408774),(388,959350293513273368),(390,77380587606847829990670555),(391,2072663),(393,9482766002593492795444),(396,69822218027972258880102425),(397,73753072152125359902728340),(398,74356538820644808399437968),(399,9445813959957289730238),(400,846777895082942516),(401,101167352037529),(402,8892393620049025999012),(404,42374213577181429352227435052864430230),(406,1013428677709955093),(407,77078245480472634096861318),(409,15436669071),(410,1148544913069760644),(411,14429904948),(412,14832804046),(416,131951059804241),(418,108309479432200),(419,8892344074954493010124),(421,1085487370991141009),(422,76473450461726245939486926),(423,123709689569425),(424,1085480221950484616),(427,1630311),(428,8523409190731657134287),(429,972894630118105140),(430,1837515932604981266),(432,77380661434359820211380431),(435,97309530816537),(436,132506252402901),(438,9445800442560935329997),(439,139103321964720),(440,1144031413340717080),(441,76473782543651419266187412),(443,1148550411634647254),(444,2080862),(445,69219305198682468769243342),(446,990910679573102740),(447,53327991848977),(448,9445818456959042101453),(450,105007051874326),(452,8560329707622524969126),(453,1148550411231920335),(454,13355221000),(455,1153061704957362345),(457,77078245444445487419154622),(458,30238247649287),(462,999917878962077846),(465,5192893617573409778599405383106694),(472,9482770506745560645809),(475,684616420914790424),(476,8449613206687674122437),(477,631423777755140872551546732710),(478,140203907031092),(481,191323412627540),(482,17181376561),(483,1031429330377539636),(485,1153061708313092311),(486,1026944425064693846),(487,120410818969748),(488,1548340),(493,9445881510652964102334),(495,1842001386330562566),(498,1098998720098902164),(501,140750240481454),(503,990910129817288756),(505,9445881510652964200638),(506,14295687220),(510,1085494519158644788),(513,9076798001593970114713),(514,8449599695888791535749),(515,17114587340),(520,76775054650753708889129102),(524,8449599695888791928980),(525,17181843640),(527,140754468642868),(528,990909028627521669),(530,139104396026033),(531,999917328870719671),(532,9445881510652762874046),(533,77380144799411771899838671),(534,828746454143139892),(538,1148555360108077278),(541,125356540076086),(543,6788964824610048221236),(544,13355507750),(547,563012082338611285),(548,8523368657784918974599),(549,1062977070777794724),(550,846771847970201652),(551,1148557008570081487),(552,1071984270166614182),(556,56629546901545),(557,9408979025751919280343),(558,6789194522486909943900),(559,990909028627521670),(562,1071984270166769830),(563,972895730905170073),(564,1148550411634589886),(570,1148557009375387855),(575,139104396083413),(577,1148550411030552748),(580,73753035317191154129543332),(581,972895729361297556),(583,17114521747),(584,1130524467044843668),(588,756683903913345044),(590,72846340961463739788607638),(594,138552828133500),(595,8322211924),(596,8523427202929331085364),(600,101166680678452),(601,16980549684),(602,16443416628),(607,1148557009375527143),(608,16443547700),(609,1022420481855488052),(610,14429610036),(611,73752887558569537844871220),(619,1031424931123085364),(620,1098981675453677620),(628,8412706206641659805748),(631,9445872497402301284404),(633,120956615032884),(634,1153060609606778932),(637,8117526774613902671924),(646,74357940935341591244529842),(649,117109331009588),(651,1139534413132103732),(652,1112492474402766900),(653,828757999954894900),(654,1139511871801598004),(656,1153060608667254972),(658,382838957366747161),(663,1139546507760050228),(664,11073790037),(665,139100570148916),(667,1153061708313116862),(668,125355601207437),(670,77380587606839583116558524),(671,828743703686062132),(681,213856219611140),(682,9335151480773127905332),(683,631419243840446817494164095028),(684,218254266122244),(685,67707742059747067812806791),(686,1148550411231813822),(687,9002812843821622140980),(688,959379433189441681),(689,990895281846394932),(690,8892375605650314944687),(691,73752924452052735045443636),(692,140750106329260),(693,1148555359436914863),(694,8389402709),(695,1040455223410622617),(696,103365100118068),(697,9445872508951267483836),(698,1753173),(700,3318049),(702,139103322153167),(703,12819292332),(704,3186983),(705,1153045214430617745),(706,3252519),(709,125354526810136),(711,3285297),(715,3219805),(716,1031444175731146949),(723,6778429481),(729,1153060608197533870),(731,32989040254996),(732,117108257235078),(759,999912929481638033),(826,6715299436706505596949),(831,34088551882774),(833,10268893316),(835,454892702778335252),(837,140202833838296),(838,1148519072331514006),(840,1148536114828992690),(841,101708449775640),(844,1108009217821393049),(848,12483698857),(849,981897978263478406),(850,9445872508951536042172),(851,1153060608666992819),(855,968389931113570457),(858,140754602623152),(866,14295687315),(870,1139534415481462938),(872,382843355748802580),(873,1153061707440652496),(875,140754468405424),(876,103366442475687),(877,972878684850552965),(879,83572547723273),(880,1548413),(881,16980336855),(883,140204511772897),(885,132506252148919),(886,140750240481341),(887,140204578291884),(889,1564861),(890,17181376688),(892,140750106255527),(894,38487470710809),(897,391847256133115929),(901,382836208453320729),(910,4827785482278566801817606686490711),(911,9408965512754617868478),(912,9335151509363248971948),(914,140750106321049),(915,140754468331687),(916,30240126844950),(917,8560320698775009263749),(923,454892702174330905),(925,828746454008922135),(928,1810557),(930,9002984003701568995476),(931,9445818464106941358256),(932,105015373389846),(935,6778691620),(937,1148555359034204343),(938,1548462),(949,972878684850667653),(950,15101305038),(952,8264970107966951653472),(954,5503377461),(957,860283745827127432),(959,1148519072331612326),(961,9445872513900143747260),(962,9335137992517187502287),(963,9076843046387410083975),(966,13221101576),(970,8892371100950437871782),(977,990895283188695173),(990,633901773564567414845756317716),(993,62128917086216),(994,1085498917339742412),(996,140750106263679),(998,22542136057876),(999,6912663593),(1001,463901000940683272),(1004,1153054008510218385),(1006,12818825270),(1008,17114833111),(1009,1026918033095172228),(1010,936845489248256133),(1013,9445872508951535780027),(1014,77380661434362020106969276),(1017,140754602655920),(1020,2064444),(1021,66800715545551981398753420),(1022,4990022473165680938092800233512985),(1023,925793),(1024,140750106263615),(1025,8117540287063797498004),(1028,16174760113),(1030,3689528979069178265604),(1032,140203907317936),(1033,827477),(1034,140750106263724),(1036,6912401415),(1039,9076798001593969721415),(1041,1867861),(1042,463901000940683289),(1044,1135029716073300092),(1046,9408924972660718805168),(1051,120409140920460),(1053,10268876934),(1055,792713258406576263),(1058,131407076188294),(1060,1139544861982810300),(1063,9445872513900143747292),(1064,139103322218702),(1066,631424986976148929156377723030),(1071,8855513613009849483408),(1072,8892371076208338976904),(1073,972878684850651271),(1074,76473782561661418051346605),(1078,62128917299292),(1079,1040432681274671254),(1083,855787295777161361),(1085,9445872506202488479932),(1086,55531511914516),(1088,3210048751038498021398),(1091,9076870068535266394247),(1097,1013431976714764369),(1107,9076770979996205965462),(1108,9002984002601856114836),(1110,999917878962151559),(1111,9076838537839242788999),(1113,103366442483884),(1114,1130525566757953671),(1118,140749837828270),(1119,1153061706366836926),(1122,74357719601440902302277839),(1124,609136020754362200886062203014),(1126,1108005919353659542),(1128,97309530816520),(1130,139104395649177),(1133,1144046262788145329),(1137,9408924972660920205478),(1141,972861642084851847),(1143,67707742059747067812823188),(1148,972878686863958152),(1150,8523620439),(1151,17593863929873),(1152,9076798001593970114583),(1153,140203907219517),(1156,131957302001805),(1162,74357498236005668643004591),(1163,16980517069),(1172,843863),(1174,1153060608063275196),(1178,9408852905719624155286),(1179,1153054010859307213),(1184,454892702644117512),(1185,391843406902665236),(1188,463904850171043881),(1189,382835107062530056),(1193,999908531435126919),(1195,968375085223280776),(1196,968378385838825638),(1199,382843355748802585),(1200,77380587606836832323993745),(1203,1013430876867567824),(1205,1148555359906676951),(1208,66498447197157975984832644),(1209,16980476129),(1212,74357129229057799958372487),(1213,391835709247488007),(1217,2064476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755137,get4 s2755137 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755137 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7740fc81f70565 0xa0433f829706de 0xf144a042818afa 0xa042fd826500b2) (w 0x14c082854d046a 0x99435081248503 0x121c0d882a70e4e 0x25cc2d982270862)) (q (w 0x13ac1ff812587ba 0x153411a82810c4e 0x6c602981050afa 0x8d4275854d0249) (w 0x15d41fb8053020a 0x14e0d888230362 0xc42092c0330621 0x12f440a41b18792))) (q (q (w 0x6c413d85210862 0x1534292827507f6 0x213c2c541b180a6 0x6c418883c90a0a) (w 0x4942ba80530a9a 0x6c6029854d122e 0x6c40e2830f0c71 0x1a8405f88148363)) (q (w 0xcc28382650622 0x8d4146851f0396 0xf541b580530a9a 0x18c004403389da) (w 0x5141d2808d007a 0xd94484831f0282 0x236097813103e6 0xf6429084850b15)))) (q (q (q (w 0xcc2ed828d0a9a 0x6ec243858a825f 0xc441e485050a42 0x15342ed828d025e) (w 0x4be01981b100a6 0xb441a9808d04c9 0x121c0dc84cb0862 0x141429081bb0a3e)) (q (w 0xc441e483f10d9a 0x6c4029854d046a 0x4c6097852504ea 0x121418b83cd0861) (w 0x153409883d90a42 0x4bc2928275070e 0xf641b685208263 0x132c04683528283))) (q (q (w 0x1b3418685210862 0xfec0a083110792 0x10e434385fb0a9a 0x2c429282750262) (w 0x4bc0d880530406 0xfec1468140811b 0x14c2a6808d024a 0x2341118575011b)) (q (w 0xeb429e40338066 0x2144315854d09da 0x14c01981c50aea 0x9840504033851a) (w 0xcac46240538066 0xffc0cb84310506 0x18d423b83110c76 0x24b424380bf001a))))) (q (q (q (q (w 0xac42fd84d510f6 0x141414382eb074e 0x153401983d509ea 0x774006810a811b) (w 0x23414e82cd12c2 0xa1c25982eb074e 0x15341ea84f50a0a 0xcc2a682950066)) (q (w 0x594114408d8c56 0x8742dd40a184be 0xcc15840bf8bce 0xc441fd81408217) (w 0xf7427a8505050e 0x1232092c54d0066 0x6fc1fb830b0f0a 0x10c41a48970825f))) (q (q (w 0x13bc0df812f02e2 0xf741438521014a 0xfdc185854d0066 0x240424c412f824a) (w 0x10c41a48327017e 0x13d426f84d500a6 0x17ec2a6803307ba 0x4bc09283f70216)) (q (w 0xf7409283f70f0a 0x176a019c08d0aea 0x9642fd4053801e 0x36406e8552811b) (w 0x252c016817e817f 0x15ec2c080bf0e52 0x9c2016c20302ba 0x12c30940d9828e)))) (q (q (q (w 0x7431c40dd8066 0x5c43a78640803b 0x32c143821502aa 0x10fc1df80148217) (w 0x85405081710c82 0xf440658261020a 0x74312810b0cc2 0x541d5848a802b)) (q (w 0x5631c82610196 0x8a2050c54b0465 0xa1c11640cb87a2 0x1314004410b8966) (w 0x5631c8015024b 0x4be26784e50459 0x8a4163815511a1 0x12402f85fb07a2))) (q (q (w 0x3d406382610236 0x3d402f842c8263 0x14c4320414184c2 0x8f410081930a36) (w 0x9840a085fb02f6 0x12e43234141852e 0x11ac0ee81df117a 0x12401d87870342)) (q (w 0x46c09781550b8e 0x984063851b00b6 0x190c17b84fd01ea 0x51631281310282) (w 0x13415f838f11b5 0x218426181a508d6 0x12a432085310312 0xbdc0a285fb00be)))))) (q (q (q (q (q (w 0x3d40a0864309fa 0x13631282610262 0x138c09781190741 0x13f417b846b008e) (w 0x1f4c2fd414181ea 0x17ea0a2c04900be 0x1164320815d82ce 0x51402382e90e9e)) (q (w 0x504321857102aa 0x13436c81d703aa 0x1894130813101ea 0x5bc01d842c808f) (w 0x98407a80470c2a 0xf4431c801d002a 0x98400a80f5055e 0x31c24540158c72))) (q (q (w 0xf4400d401d84c2 0xf44190404784c2 0x11c08b82610012 0x139c1164047803a) (w 0xfa428c83a509a2 0x13628a845d04ea 0xf4417f83c7058d 0x198c130804d077e)) (q (w 0x46408b8047007a 0xb1a00ec1dd003a 0x98400e83d10556 0x85200ec63903ba) (w 0x6840aa80c707a2 0x762fd8049003a 0x255a023c28f0899 0x18e4130801d018e)))) (q (q (q (w 0x6c4bc8068803b 0xdc07989570816 0x155429782ff09ce 0x12cc31c8261018e) (w 0xde00e8661050e 0x148c09f848500f1 0xe941f4841d077e 0x2407a811b007a)) (q (w 0x139c0b8816d0682 0x14bc11980a10626 0x31c29985550a3a 0xdc14384b304c2) (w 0x5431c801d0cc2 0x2ec107810a802b 0x5c4133403784c2 0xb1c3bd81b2807b))) (q (q (w 0x7cc00d8047003e 0x147402d820d0012 0x98400a80c70aaa 0xdc14384b30c72) (w 0x37a00ac01d0cc2 0x198a00ac015018e 0xb1c14b801d8a56 0x7e10a87e304c2)) (q (w 0x541c38513011d 0x24006855a806f 0xb2c10688090aa2 0x5b41e3822d1166) (w 0xe1c130801f0982 0x7e01b8215002a 0x7c0e780eb11dd 0x7e1308015070e))))) (q (q (q (q (w 0x12d400684c70761 0x22cc09182cb075e 0x11c01e801b053a 0x98400a8387003e) (w 0x1384116401f806e 0x98429f4047899a 0x42c33080cf048e 0x54130822d0982)) (q (w 0x4dc0a1811a809b 0x6e0ba85390036 0xebc19c85990705 0x6c01e800910c6) (w 0x39438f840f036a 0xe1c155853b006e 0x9840238519002a 0x139c269821500c2))) (q (q (w 0x217a00dc04d041e 0xaac0728877036a 0x8540308261006e 0x6c1de804d041a) (w 0x5406781348037 0x14fc313403784c2 0x5428b8661001e 0xeb41ad401584c2)) (q (w 0x20c0c08862809b 0xf1c00481b301de 0xbf4107803d02da 0x98410a8037041a) (w 0x6c00f804d002a 0x17ea00ac0c707a2 0x137421a401b80be 0x220200fc40903c6)))) (q (q (q (w 0x118423182e902ee 0x7d40e3403781c2 0x1361d58224807b 0x1fb202dc5490ae5) (w 0x3442b3405f8a06 0x1e6174845880c3 0x11fa047c25f0bf5 0x3c25340a188f2)) (q (w 0x30e25a80c28177 0x922063c40b1159 0x13e40f540cf89b6 0x39606982ec81bf) (w 0xad2077c4f706c1 0x140c22d410b8756 0x10624b8040822f 0x4ca08cc4f905f5))) (q (q (w 0xab418e41318de6 0x4de27b83288267 0xb0207ec4b301f9 0x7bc2fd41418586) (w 0x5160b085fa8287 0x17ea0b0c1e50bf5 0x7e42fd416783ee 0x5fe23985fa82df)) (q (w 0x17ea0c0c46f0bf5 0x96c2fd419388e2 0x6d60fd85fa8343 0x17ea0dcc1e70bf5) (w 0x19c2fd41a38346 0x19603285fa80cf 0x17ea031c0630bf5 0x5942fd405d80ba))))))) (q (q (q (q (q (q (w 0x60e0c185fa82cb 0x17ea0c2c1850bf5 0x61c2fd41898312 0x58e0b185fa830f) (w 0x17ea0b4c1690bf5 0x6ac2fd41a5834a 0x6460ca81908357 0x11da0bac19502e9)) (q (w 0x65403441bb832a 0x1ae0ca806a80d3 0x1ad20cac19504c9 0x6fe2a2816f04c6) (w 0x294086878d0921 0x71625a8230821b 0x138426680d10abd 0x72e04782c8838f))) (q (q (w 0x53c26f83330805 0x3cc27c840d10aa 0x61c0d0877e839f 0x14dc14f853483ab) (w 0x32e06a80ca83af 0x79647c82d50011 0x9e1c380270505 0xdf20f3c04b0bb1)) (q (w 0x1caa0f5c3e105ba 0x5a60c0843702d2 0x17ba0f7c2e30e89 0xccc0a741f58816) (w 0x57411741f7873a 0x7ee0b081b283f3 0x8060c381810711 0xa6a107c05d107d)))) (q (q (q (w 0x3bc275811700be 0x1f8414c40ef8456 0x5bc13186d6822f 0x81627c8204842b) (w 0x20320e5c2ab0395 0xfdc215422385ae 0xcc0258610844b 0x9d4169895e844f)) (q (w 0x10ec05886a50f7a 0x9b4464422b8bb2 0xc42117c4f907f2 0x1222119c0df0216) (w 0xc4425081b302c6 0x10a429b84cd0a16 0xfca11ec4370a6a 0x13408583110556))) (q (q (w 0x9260268232848f 0x82429b8331045d 0x8be1fc835f074e 0xc42086c33d0219) (w 0x14d212cc3db07e6 0xf4c2008431021a 0x1b9a086c4f704b2 0x10ec308425989c2)) (q (w 0x13408c831084b7 0x97e1ab82728233 0xb9436882750079 0x58c23e844b05a6) (w 0x184433a825b02fe 0x42e0858118807b 0x10ba08cc3ad0865 0xeb408c8381068e))))) (q (q (q (q (w 0x96e0d086ea8233 0xe0414883ff0621 0xe8a08cc3ad0232 0x64c24b81850082) (w 0x11f41924041886e 0x34c150416382c6 0x1394271800904aa 0x744043808309ba)) (q (w 0xfac24b818b03b6 0x26415184ff0d8a 0x1041f540838c3e 0xa5c083404182de) (w 0x1940044087859a 0xadc008401b8036 0xa5c0e74011881a 0x22d4422839a820f))) (q (q (w 0x13e429a853709be 0x5e60bc865a83a3 0x53c26f83331269 0x40427c83f910aa) (w 0x1204428852084ab 0x1b32130c54308ea 0x126c18881b304d6 0x5cc23a805b04c2)) (q (w 0x204188405b812a 0xc443a0838a812b 0x73e15581ce82e7 0xb1c0a18161040d) (w 0x98604783d10556 0x6fc132c15b0c89 0xaac20681d084cf 0x9942a28267076a)))) (q (q (q (w 0x79e0f385e884cf 0x1982135c3870001 0x50c0fd42718066 0x14d4166850b03f7) (w 0x149413a82ab04e7 0xa062a385e504f7 0x9ac140808f036d 0x151c12483f909f2)) (q (w 0x96c30f424984ce 0x16e102805a8503 0x151c01e82a507d5 0xfe424181ad02de) (w 0xf6133810b0492 0x19fc06b825f02e5 0x17a449b83eb052e 0x6b40b785470bc6))) (q (q (w 0x42c02d83f90906 0x16c481852480b7 0x99c124816f007a 0x151c14781ca807b) (w 0x924241803d02de 0x4201ec26707f2 0x1b8413940118a8e 0xfe42a384f90556)) (q (w 0xf413382270c5e 0x188a02dc575007b 0xf402d86291252 0x37c02f8310807b) (w 0x16e2a0844f09d6 0x16a02fc167058d 0x58413e405b850e 0x2c19a40df859e)))))) (q (q (q (q (q (w 0x6840c389588017 0x42e01e861b054a 0x14ec1c983990241 0xb1c0a181a30dde) (w 0x11840c2875504c6 0x3ba0b9c4f708c6 0x77414940ef8a82 0x12843aa82c700be)) (q (w 0x60421b826302e6 0x2c01641738556 0x19040b983b50bbe 0x42c0ad86471026) (w 0x6a005c03d08a6 0x3ae08f812301d6 0xc42005c00b0ae9 0x124c2a283cb003e))) (q (q (w 0x7c2b684a4803f 0x64c3228747097e 0x2c0b785450926 0x151c123400b807a) (w 0x7542708752803f 0x78c3ee823c8217 0x204c30b84370302 0xfe42a384f70a4e)) (q (w 0xf400585750216 0x60413d858a8217 0x13dc2a383f90216 0xf40058575003e) (w 0x78c155823c8247 0xfe400f858b086e 0x42c13d84f70a8e 0x15d427b854707f2)))) (q (q (q (w 0x2e091803d0016 0x10dc00280370c29 0x2e0058260800b 0x624394883b0e75) (w 0x2c315403d82ee 0x1fc0dc81da8017 0x42e25081850572 0x48e00787e10c71)) (q (w 0x5ce1f484471051 0x25220c2c00f0001 0x1e41ce4107820e 0x149c0b98079876a) (w 0x72406b81070016 0x195c0c2800b0246 0x3a2083c00f0c72 0x95c05781571032))) (q (q (w 0x3c31c81cf0bce 0x48c33283c10156 0x2be083800b0cb2 0x35c20681cf00f1) (w 0x3c31c80af0392 0x191400581070cb2 0x1342a3823280f3 0x2be0ca81b6809b)) (q (w 0x134057801100f1 0x1362ba80790016 0x198203cc5a70c2d 0x4da074c56d0fc2) (w 0x1912083c68d09ce 0x7c02640e981d2 0x1384083401f81d2 0x2ba026c6910206))))) (q (q (q (q (w 0x7c00580e90022 0x7e00a80118aea 0xedc1c3805b0061 0x44005801f0a4e) (w 0xed43fe405b822e 0x1f3c30f40af8c92 0x196c0058011066e 0x3bc018405b80b6)) (q (w 0x440058527076e 0x45c02d801f070e 0xcd4273806081d3 0x17a427c83b5015e) (w 0x187c142840d0982 0x19242f483190062 0x4400f805b01d2 0x15b402dc00b070e))) (q (q (w 0x2be19b861480c3 0x3a606887a30461 0x4432187cf015d 0xc42057c0610016) (w 0x20dc09f82c50ff6 0x5ac03a80d10962 0x1d403f820680eb 0xc540f987f30fca)) (q (w 0x4ac09482ef07ce 0x3442e3814d0ac6 0x2c1da8335043a 0x7c00883d10a1e) (w 0x103402d8061015e 0x5541b382cc8017 0x13041e882310556 0x16e15581d6803f)))) (q (q (q (w 0x73400481c7040d 0xaac3f982550a6e 0x151c1e884c5042e 0x18600583f90022) (w 0x24d203ac20d0a19 0x71c00482f70202 0x16c262821709be 0x1841fc84f90a8e)) (q (w 0x2e32f80110016 0x4603d80a90f99 0x2e315800b0ae9 0x2fc084857b02bd) (w 0x1dac0f2405b8336 0x3c0cc863880c3 0xadc30f400b8016 0x2e005862a80f7))) (q (q (w 0x7441cf80d70709 0x1fe005835f09f2 0x2a602e80630011 0x22057c0650db5) (w 0x24a05fc01b0db6 0x1a8c09e409380de 0x4040e0845f0152 0x18541bf85c101f6)) (q (w 0x346005833901ae 0x17040b380a90125 0x90400480d706fe 0x18543ee82f3091e) (w 0x2c1af84f90a4e 0x74403f87dc8127 0x149c13283a70a8e 0x23fa03fc2610016)))))))) (q (q (q (q (q (q (q (w 0x2bc12840a982a2 0x1fc00583a904c6 0x42c3aa845e815f 0xbdc18380550b82) (w 0x34419c83a505d2 0x18742ec833f0126 0x2c03f835f09f2 0x5dc1dd4055815e)) (q (w 0x35c33f8729052e 0x13e424f82f1074a 0x1242049c00b06be 0x123c00480d305be) (w 0x1d52068c8af015f 0x1dc057813f0ad6 0x123c188800901a6 0x24c45783390382))) (q (q (w 0x1fc1af84f900aa 0x1dc09f40558016 0xc44004875501a6 0x22bc0e0848f0ad6) (w 0x2c19c835f09f2 0xc4203bc07f0126 0xce403b850901a2 0x13e402a86150126)) (q (w 0x156005807f06be 0x2c19a81c101c9 0x1fc1af83a706b2 0x13202ac00b00aa) (w 0x15403f82a50342 0x62417b8556809b 0x13ec0a2822d025e 0x32c1e880d50672)))) (q (q (q (w 0x15604784b506be 0x154023849f12d5 0x1fc00583d101aa 0x11e0cc804d011e) (w 0x7ba026c0d30809 0x542f2405589e2 0x19140cc815a80ef 0x33402a807880ff)) (q (w 0x9b42ec82e10012 0xc4202ac3a706be 0x8bc1f983db04f2 0x15433f82970a8e) (w 0x63c06b83a709f2 0x156023800b00fe 0x164169832d0221 0xe9c02380550dfa))) (q (q (w 0x824174818f01ae 0x86400584f900fe 0x2c110807f0016 0x1062023c40d00fe) (w 0x61c47140558b32 0x1fe023866280f3 0x1984049c54b0429 0x260a057c4230782)) (q (w 0x2bc20a80cd8126 0x11c1bc815b0bca 0x24604a8090815f 0xb204ac0af0c55) (w 0xba422a80011026 0x35c1c383e9073a 0x2c408a805104a6 0x242016c04706f2))))) (q (q (q (q (w 0xb4315405186a2 0x104c04a8105076a 0x1461a58050805b 0xde2048c1b506a2) (w 0xb40238095882e 0x2bc066815a815f 0x21f411140af8bca 0x254055c0ab06ea)) (q (w 0x11c135870b072a 0x18ac05780b1005a 0x25609480d8805b 0xb1c27084d310c9) (w 0x208c0598660815f 0x3361df83c102b6 0x1094146854b1001 0x56c41189830a56))) (q (q (w 0x18ac066c0cd00fe 0x34e20583b881a3 0xc4206cc5490131 0x15240718023044a) (w 0x38e15382cc8047 0x3be18284050011 0x49c02786f30295 0x18c09e410781f6)) (q (w 0x4e2031c42100de 0x304093804f0262 0x30627e88ae80df 0xdea084c953084d) (w 0xc42085c3f107ee 0x212439084dd122a 0xe9208ac4fd0a46 0x424044411781f6)))) (q (q (q (w 0x42c0114089829e 0x6a011c3a707aa 0x3cc090848b017a 0x47c05c801a817b) (w 0x50c2b440b98242 0xa5c0fb41098dea 0x42437980de8217 0x61c0c0846281bf)) (q (w 0x51c099411f886e 0xa8c0fe88090252 0x61c24e412187d6 0x4e414482a88247) (w 0x49c1b1804f0706 0x1c940d38754809f 0x46e00d811a825f 0x13fc15180af049d))) (q (q (w 0xdca057c86f0516 0x4fc0b480210922 0x2be07880ae8043 0xb1c0fe80951011) (w 0x25615180f10496 0x20440e1833903d9 0x4c61a7835281e3 0x3aa099c2ab0ab9)) (q (w 0x154406f41378192 0x5dc22080ce8273 0x40c294824b07d2 0x18b2067c2a303fe) (w 0xa0c32d4103819a 0x37606e863c827b 0x9940a1c2710001 0x163c0ca81e0828f)))))) (q (q (q (q (q (w 0xfb414b85ad058e 0x8d41a1827503ba 0x1fe425785290a56 0x143c0008663095a) (w 0x51e1328413028e 0x18820a5c2270c5d 0x18e20a6c0330096 0x15620a3c147008e)) (q (w 0x51a0a7c585043e 0x8440fd41578176 0x684151824d058e 0x1fe427f818704ea) (w 0xbc28786570c36 0x53c2d483c2805f 0x250c4bd811101b6 0x3c209802f00b2))) (q (q (w 0x51c13281571252 0x117c0148552805f 0xefc13a85a50b9a 0x14443fc83c30686) (w 0x2b400784ad0c56 0x51c0ab850f014e 0xbe01782650826 0x2b625683430b99)) (q (w 0x197a060c0c10011 0xcc2f4402f805e 0xbc2f2403383ce 0x18940168622805f) (w 0x153c04c863881b7 0x192c066863e828f 0xb20a7c00b0c62 0x50c0abc64502b2)))) (q (q (q (w 0x57e01786390cc2 0x5ae33480470c79 0x1c0c2a782970081 0x48a020c387027a) (w 0x80424a82f90086 0x10430f84ff023e 0x23f432484a502c6 0x1061c3813d0326)) (q (w 0x5bc06f81410599 0x187c381854f052e 0x4f40c988fd0c92 0x1924020825b070e) (w 0x57c017802711fa 0x137416c80348083 0x12ac3818037052e 0x4f424984f70326))) (q (q (w 0x7c41974043870e 0x118c22884dd00f6 0x10c30f818700f2 0x64c33484f70926) (w 0x9c0208387027a 0x18a2020c02f02be 0xbc0ac8043819a 0x5e432140798c6e)) (q (w 0xba43ca407980f2 0xb4c0ce86fd02ee 0x11e40d4803f02aa 0x10208fc05909d6) (w 0x104017811f01ce 0x18ba03cc63900f2 0x1e43304123819a 0x486151812080f3))))) (q (q (q (q (w 0xbc0ca854f0835 0x35e06b81208283 0x44405281ed0105 0x1642a783d701ae) (w 0x8d447e8649094a 0x15941c3813d09fe 0x19240a0843708da 0x104013802f11fa)) (q (w 0x35e03c8387027a 0x25040ee854f0105 0x50411a80d70ca6 0x16401788fd0c92) (w 0x9c252813d0082 0x106a041c079070e 0xbc255819505b2 0x1cdc0bb871c81af))) (q (q (w 0x194c1f484dd09c2 0x1ec0098469006a 0x19a424984ab05b2 0x10401780d7046a) (w 0x9c0418387027a 0x41c004401380f2 0xefc0b483e9115e 0x193c29484fd06be)) (q (w 0x1732013c6390a22 0x41c054800900c6 0xefc1f4821b115e 0x14a421e835509fa) (w 0x1dd431c85110ff2 0x2aa013c0270a1e 0x2c438583c1072a 0x191432b802701b6)))) (q (q (q (w 0x74a013c0010026 0xfa420b841506aa 0x144429484c909fa 0x184201ac2030c72) (w 0xd40004041819a 0x191401380130cae 0xd611a8000804f 0x14ac2a7816f1001)) (q (w 0x18e41b4862b050a 0x18e0008027005e 0xd40318141004d 0x18e47e8644804f) (w 0x5bc3764079804e 0x1c0c14b87f90a9e 0xbc03c861b0a1e 0x1e203dc0270026))) (q (q (w 0x1e6017807b04b6 0x250c1ef85ab0785 0xf0a02bc00f00ae 0x18c20980570472) (w 0x9c0098079001e 0x9e03f86388027 0x20b440840578026 0xbc0c9816f06ee)) (q (w 0x198c02b83870cae 0xddc07340638026 0x4c01786570cc6 0x4e0318057070e) (w 0xbc31c81570cc1 0xb3415d82d080af 0x1494329827502fe 0x6c40a3862f1026))))))) (q (q (q (q (q (q (w 0x5bc2a7852708a6 0x52c1ee822a80c7 0xbc2a7804b01b2 0x4c01780630502) (w 0x53a025c0570c72 0x18e4023814d02b2 0x12e017804b02d6 0x29c1ef856d06b9)) (q (w 0x115c20b823b021e 0x14a43ba852b02fa 0x4c00086450a22 0x9d43e4404b8096) (w 0x5bc04c809b0b6e 0x12c31c80010a9e 0x4c4948027005e 0x4c3e78000805f))) (q (q (w 0x60098929005e 0x112009c0ff0699 0x42f2402f8266 0x11606e86328003) (w 0x101406982f30011 0x18e2025c35f0b32 0x2c04f40578176 0x1e60a1864480c7)) (q (w 0x15ba03dc00b0c61 0x2fa041c00104c6 0x98c05c80ed01ea 0x26e2a781188133) (w 0x191432b80830c71 0x26604c80008107 0x19141d68263026d 0x61c191409f8002)))) (q (q (q (w 0x3c04f862a814f 0xea404c40838106 0x198c0df815a8133 0x27e22980830002) (w 0x27c22988fd0105 0x134c3a0804e8157 0x1a0c1b181270146 0x324032801b00ce)) (q (w 0xf40d5401b8002 0x64c00082630036 0xea405e401b82de 0x413180de807b) (w 0x20c209801b0aa2 0x143c04f852708a6 0x24c04c863c8037 0x13e00d80ab0002))) (q (q (w 0x434181270235 0xf8c14680210276 0x98c00d80ab0c7a 0x404c80010192) (w 0x29c309401b809e 0x2ac00d81050d26 0x414349803d0002 0x1a0a00dc0010036)) (q (w 0x98c05c80eb018a 0x104c1d780218002 0xb400d84530106 0x195c00d84530106) (w 0xb200dc6391252 0x4131801b007a 0x841d58644805b 0x6e016801b0002))))) (q (q (q (q (w 0xea41d581230c91 0x1f3c00d40218002 0xe34233402d8cae 0x22a43a2831105a6) (w 0x91402484cb07ca 0x407980c9023a 0x42c295403d86be 0xf4020861507f6)) (q (w 0x3cc01680470c42 0x10430a403d8002 0xb401e83ab0752 0xbc4233402d8002) (w 0x240378068807b 0x229c08e80e50672 0x13f400d80f3119a 0xb41af84490b72))) (q (q (w 0x10606880010752 0x5e01e876d002d 0x191201ec21d0b8d 0xeac00b40418082) (w 0x5e000802d0082 0x6bc43683e90111 0x62c057828b077e 0x40c067804310de)) (q (w 0x53c01088d50646 0x140435786990752 0x7fc1098061070e 0xa8c00080f704ba) (w 0x6bc01e402d802e 0x33c321886f0516 0x840a7802d0ee2 0x84c34c80610752)))) (q (q (q (w 0x6c15181ff0d5e 0x3dc280825d070e 0x252010c001002e 0x1a6409785510dc2) (w 0x8428782a30d5e 0x400b825d0a02 0x8602b8017808e 0xa441e988bf0261)) (q (w 0x1a2c04d82ab0da6 0x1584028402d8a8e 0x5c31c403d879e 0x24a41bb86568083) (w 0x23f433180e702b6 0x5e00d80170082 0x5c322809b0cbd 0xfa444940438002))) (q (q (w 0x144429484ad077e 0x5c32283ad0086 0x23ac00440478002 0xc0c13785d305c6) (w 0x19541b884f1043a 0x41d6801b020a 0x11c00083ad005a 0x191400d80430b4e)) (q (w 0x102000c021002e 0xc42000c001026a 0x5200bc3cf0ac2 0x403a40158002) (w 0x8604780ca8037 0xb32016c00102ba 0x41eb83d103da 0x198404780028083)))))) (q (q (q (q (q (w 0x3f40d440438002 0x423c84fd0026 0x71426d804a8027 0x1b8c1f180d505ce) (w 0x302023c0010186 0x1261af82e301a6 0x3bc00b810103e9 0x41f180d5098a)) (q (w 0x109c0f88124809f 0x14041af82e301a6 0xb9c000820b0afe 0x1e000820b000e) (w 0x67414e87d90dbd 0x13740f4815502da 0xa1c35287830d4e 0x4c2f1817b0a96))) (q (q (w 0x178a009c00108f2 0x34c08b40518f9e 0xb4c18082e90092 0x14417384fd06be) (w 0x4e00080130bce 0x4c2ec8309000d 0x5402186610002 0x1c01985de800f)) (q (w 0x2843304007802a 0x20940aa80468027 0xb4c1734033851a 0x14600086590f86) (w 0x110c0de84450229 0xb9c09f804705ba 0x426083e301aa 0x164146803300a2)))) (q (q (q (w 0xb9c1a2861c8067 0x164019800107ea 0x10c00386610026 0x148426e81e88067) (w 0x152c14387830d4e 0x423c882502aa 0x25c04e82c8808f 0x18542a58425050e)) (q (w 0x8c08f8643008e 0x198402180070066 0x13c2e340078002 0x107c32382bd043a) (w 0x410c8003050e 0x1bf407d881e8047 0xd7c16980d30092 0x8c330404789fa))) (q (q (w 0x1e00380330086 0xb4c1f180d506f9 0x104c1d980590f86 0x177402180130c76) (w 0x54330800d000e 0x3400380450002 0x9fc3f540078cc2 0xe5c042400d8002)) (q (w 0x200c02a80d30012 0xefc1f7804d0096 0xd7c00382970a22 0x406a83cf098a) (w 0x153c06a80408027 0xf4400b40238002 0x403b40338002 0x8fc05a82428083))))) (q (q (q (q (w 0x40b8872a8087 0xdfc03680a8808b 0x82024c001016e 0x124c00240218002) (w 0x4236864b09ee 0x18dc009852a8097 0x9c00087cf07a2 0x8ec015801c8027)) (q (w 0x1f34089805b02ee 0x400980590872 0x6cc0c68008803b 0x15409d801b025a) (w 0x130406a83d10672 0x10dc236804507fa 0xae00084fd01fe 0xe401d841108c9))) (q (q (w 0xf424a808100d6 0x3541e881fd0066 0x54401585c5053a 0x1141fe81050826) (w 0x4293843708da 0x18cc14e80228073 0x41fe80390056 0x4e009801d004e)) (q (w 0xfba00ec7cf0cb1 0x400380470e82 0x4e009863b003a 0x1ffc00082190c89) (w 0x128c0d940138026 0x4a417a80710676 0x4fc1ff83490102 0xf5c01984f308be)))) (q (q (q (w 0x7600080d507a2 0x10401680130c71 0x21c0b6829c8027 0x8c1eb81ed0a9e) (w 0x130432c864307a2 0x8a013c001014a 0x197c322852b052e 0x165c1e1402b91fa)) (q (w 0x44c3ff81530aee 0xdac0158059043a 0x10400980e1005a 0xf440784007800e) (w 0xae00086590cba 0x1f1401b84f70cc5 0x10dc26081eb07ca 0x71201cc00108da))) (q (q (w 0x14ec26f84e10636 0x127c20780370077 0xf4415584f70066 0x10dc01c86670b9e) (w 0x104c0ec83b30056 0xb6c1c381050982 0xb40038943014a 0xae00080410026)) (q (w 0x9e02c80270225 0xe1c025802f0cc5 0x7c3a4810c805f 0xbc3338647033e) (w 0x9c02c8113014a 0x407082db1286 0x104009802d0056 0x101c01d4027800e))))))))) (q (q (q (q (q (q (w 0x127c0218005052e 0xf440f583e50622 0x190c1d984f7086e 0xe1c08284c10c96) (w 0x29407082db000e 0x4c01387ff1286 0x160008041005a 0xf5c2a385830065)) (q (w 0x174a015c65d0b96 0x96400f402f803a 0xbc000854709ee 0xb6c00380050056) (w 0x9c4a180a5043a 0x16020802d0026 0x186a003c00107e9 0x1600083f5000a))) (q (q (w 0x4e00584130271 0x7e002801500a5 0x340b680e30365 0xa1c13484250a96) (w 0x9e002862a801b 0xb1c26180f90539 0x574047816f07a2 0x1982015c00102fe)) (q (w 0x9c1df80b30782 0x4002800d1306 0x40478012801b 0x36006815a8027) (w 0x8b2016c0010961 0x404b402f8002 0xee00082288073 0x9da01ec00101a9)))) (q (q (q (w 0x425a40438002 0x11e00084c0808b 0xa1a025c0010419 0x4262404d8002) (w 0x14600084d8809f 0xf42029c00109d1 0x401840558002 0x15e000809c8063)) (q (w 0xff2012c0010049 0x4001405b8002 0x18600084d68007 0x23a032c00102b9) (w 0x40b240678002 0x1ae000814480d3 0x7e2036c0010119 0x40e2406f8002))) (q (q (w 0x600080e880e3 0x118c44386f90321 0x1de006864480eb 0x1e61c3800d00f1) (w 0x1d2040c7cf0055 0x13f423684370dc2 0xc44045803e80eb 0xb3400d84b70976)) (q (w 0x1d424b87550366 0x3fc27e83fb053a 0x153c32b843700b6 0x1e403b80470102) (w 0x4d431c401b8056 0x186c32f801b000a 0xae13880768037 0x2b4033827500bd))))) (q (q (q (q (w 0x143c29582970ff2 0x16e00d8079007f 0x462bc81530021 0x1fe400885950085) (w 0x34013821d0082 0x6c015850f00b6 0x3600281350c72 0x34002806300fe)) (q (w 0x6403040058c36 0x1d540b08183034a 0x684037806d00ca 0x7c01a400d800a) (w 0x5541b34011800a 0x11c02a8051058e 0x3401c80570022 0x4ac0484005800a))) (q (q (w 0x40403e805d0292 0x4602a88b2801b 0xbc02581b302c2 0xf4010805500d6) (w 0xea00cc04500ce 0x176a00dc00900d2 0x4200fc0150032 0x424035855102de)) (q (w 0x8602a80670042 0x149c001c0670006 0x1cc0b3820e804f 0x31c02483110b86) (w 0x9400d40298052 0x13c37183b50052 0x18bc0268067002a 0x8200dc01f004e)))) (q (q (q (w 0x170a010c5270a1e 0x2941f4800d0152 0xa5c01d80090a5a 0x44163806b005a) (w 0x5bc0338055009e 0x6c28780210026 0xc3124009803e 0x102001c5270012)) (q (w 0x191400180050062 0x2600288228007 0x1c2001c6390006 0x23f4001400d837a) (w 0x1432740038c8a 0xc1b4862a8023 0x139c00640098012 0x8c09f8053053a))) (q (q (w 0x141eb803d00aa 0x197c0048638801b 0x3600680028013 0x403881bd02e9) (w 0x1401e8045027e 0x3c006862a8003 0x139c00040098012 0x2432f400180a6)) (q (w 0x1e003861c8013 0x22006c1430005 0x208c315400f807e 0xefc256833d12ce) (w 0x2400680030a22 0x2ec006c639000a 0x742e6400f801e 0x4d4257865703be)))))) (q (q (q (w 0x2400881970006 0x2001c00d001e 0x6002805507ae 0x1ea004c0030cc5) (w 0x2a006c0030032 0x36004800d06d6 0x3e02a803d01e1 0x22008c755002d)) (q (w 0xb6c018400f801e 0x1ea009c005001a 0x42007c003001e 0xda008c49f0942) (w 0xcc008840f046e 0xaac4a185cf014a 0x13dc0dd811302a2 0xc400980e10cb2))) (q (q (w 0x199c00a85e700b2 0x34007862d0c8e 0x18b40038003000a 0x40064005801e) (w 0x1ffc001800500f6 0x403d40058c8a 0xdac0068003000a 0x400580088003)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h64 h78 h79 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u29 := (R u53 (R u21 Z1057 21) 53)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u39 := (R u53 (R u37 Z1880 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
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
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u97 := (R u53 Z4093 53)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755137 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1235,(R u79 Z2418 79),Z4039⟩,⟨(R u79 Z335 79),(R u78 Z1536 78),Z2794,(R u79 Z335 79)⟩,⟨(R u79 Z556 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z3041 121),(R u79 Z556 79)⟩,⟨(R (R Z962 u17 17) u23 23),Z2167,Z3498,(R (R Z962 u17 17) u23 23)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4064⟩,⟨(R u65 Z450 65),(R u96 Z1584 96),Z2850,(R u65 Z450 65)⟩,⟨(R Z616 u80 80),(R u101 Z1940 101),Z3208,(R Z616 u80 80)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2220,Z3703,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2579,Z4133⟩,⟨(R u78 Z492 78),(R u96 Z1643 96),Z2909,(R u78 Z492 78)⟩,⟨(R u79 Z762 79),(R u36 Z2029 36),(R u96 Z3294 96),(R u79 Z762 79)⟩,⟨(R u85 Z1110 85),Z2341,Z3902,(R u85 Z1110 85)⟩⟩,⟨⟨Z178,(R u96 Z1432 96),Z2641,(R u53 Z4158 53)⟩,⟨Z522,Z1757,(R u121 Z2941 121),Z522⟩,⟨Z920,(R u121 Z2096 121),Z3327,Z920⟩,⟨(R (R (R Z1203 u22 22) u23 23) u32 32),(R u78 Z2373 78),Z3932,(R (R (R Z1203 u22 22) u23 23) u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1256 u17 17) u29 29),Z2425,Z4043⟩,⟨(R Z349 u69 69),(R u96 (R u78 Z1540 78) 96),Z2798,(R Z349 u69 69)⟩,⟨Z567,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z3143 121),Z567⟩,⟨Z972,Z2188,Z3545,Z972⟩⟩,⟨⟨Z88,Z1335,Z2478,Z4117⟩,⟨Z463,(R u96 Z1588 96),(R Z2858 u117 117),Z463⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1986 101),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1038,Z2253,Z3745,Z1038⟩⟩,⟨⟨Z141,Z1381,Z2589,Z4139⟩,⟨(R u78 Z498 78),(R u96 Z1654 96),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),(R u78 Z498 78)⟩,⟨(R (R u79 Z772 79) u80 80),Z2046,Z3304,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1156 85),Z2358,Z3910,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1482 85),Z2645,Z4167⟩,⟨(R Z538 u15 15),Z1765,(R u121 Z2945 121),(R Z538 u15 15)⟩,⟨Z925,(R Z2112 u97 97),Z3384,Z925⟩,⟨Z1215,Z2382,Z3938,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1274 121),Z2429,Z4054⟩,⟨(R Z404 u80 80),Z1544,(R Z2804 u117 117),(R Z404 u80 80)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z983 u81 81),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3559,(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z99 1),Z1339,(R Z2485 u80 80),Z4123⟩,⟨Z475,(R u79 Z1595 79),(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184),Z475⟩,⟨(R u79 Z660 79),(R u101 Z1996 101),Z3258,(R u79 Z660 79)⟩,⟨(R u85 Z1066 85),(R (R Z2273 u100 100) u124 124),Z3757,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1391,Z2593,Z4144⟩,⟨(R u78 Z502 78),(R u96 (R Z1658 u80 80) 96),(R u121 Z2933 121),(R u78 Z502 78)⟩,⟨Z795,Z2053,(R Z3311 u124 124),Z795⟩,⟨(R u85 Z1167 85),(R u78 Z2365 78),Z3916,(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1493 85),Z2680,(R u78 Z287 78)⟩,⟨(R u79 Z544 79),Z1808,(R u121 Z2980 121),(R u79 Z544 79)⟩,⟨Z929,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3424,Z929⟩,⟨Z1221,Z2409,Z4023,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1294,Z2444,Z4058⟩,⟨(R Z429 u137 137),(R (R (R (R Z1574 u15 15) u23 23) u29 29) u32 32),Z2840,(R Z429 u137 137)⟩,⟨Z606,(R u101 Z1936 101),Z3193,Z606⟩,⟨Z992,Z2214,Z3610,Z992⟩⟩,⟨⟨(R u65 Z116 65),Z1355,Z2541,(R u53 Z4127 53)⟩,⟨(R u78 Z486 78),(R u79 Z1599 79),Z2890,(R u78 Z486 78)⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z2000 101),Z3262,(R (R u78 Z719 78) u80 80)⟩,⟨(R u85 Z1106 85),(R u101 Z2317 101),Z3868,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1422,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4150⟩,⟨Z515,(R u36 Z1728 36),(R u121 Z2937 121),Z515⟩,⟨Z898,(R u57 Z2074 57),Z3321,Z898⟩,⟨(R u85 Z1171 85),Z2369,Z3924,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1527 96),Z2790,(R Z296 u69 69)⟩,⟨(R u79 Z550 79),(R (R Z1813 u97 97) u100 100),(R u121 Z3037 121),(R u79 Z550 79)⟩,⟨Z944,Z2161,Z3473,Z944⟩,⟨(R u96 Z1226 96),Z2414,Z4027,(R u96 Z1226 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1239 57),Z2420,Z4040⟩,⟨(R u79 Z343 79),(R u96 Z1537 96),Z2795,(R u79 Z343 79)⟩,⟨(R u79 Z557 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u121 Z3132 121),(R u79 Z557 79)⟩,⟨Z967,Z2168,Z3500,Z967⟩⟩,⟨⟨(R u65 Z69 65),Z1319,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4114⟩,⟨Z455,(R u96 (R u79 Z1585 79) 96),Z2851,Z455⟩,⟨(R Z617 u80 80),(R u101 Z1941 101),Z3209,(R Z617 u80 80)⟩,⟨Z1021,Z2221,Z3706,Z1021⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2583,Z4134⟩,⟨Z495,(R u96 Z1645 96),Z2910,Z495⟩,⟨(R u79 Z763 79),(R u36 Z2030 36),Z3298,(R u79 Z763 79)⟩,⟨(R u85 Z1111 85),(R (R (R Z2351 u14 14) u38 38) u45 45),Z3907,(R u85 Z1111 85)⟩⟩,⟨⟨Z179,(R u96 Z1437 96),Z2642,(R u53 Z4160 53)⟩,⟨Z528,Z1758,(R u121 Z2942 121),Z528⟩,⟨Z922,(R u121 Z2100 121),Z3328,Z922⟩,⟨(R (R (R Z1206 u22 22) u23 23) u32 32),(R u78 Z2374 78),Z3933,(R (R (R Z1206 u22 22) u23 23) u32 32)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1265 121),(R u79 Z2426 79),(R u53 Z4044 53)⟩,⟨(R Z375 u136 136),(R u96 Z1541 96),Z2799,(R Z375 u136 136)⟩,⟨Z570,(R u101 Z1889 101),(R u121 Z3144 121),Z570⟩,⟨Z980,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3546,Z980⟩⟩,⟨⟨(R u1 Z90 1),Z1336,Z2482,(R u53 Z4118 53)⟩,⟨Z469,(R u96 (R u79 Z1589 79) 96),Z2859,Z469⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1987 101),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1040,Z2256,Z3749,Z1040⟩⟩,⟨⟨Z149,Z1388,Z2590,Z4140⟩,⟨Z499,(R u96 (R Z1655 u80 80) 96),(R u121 Z2930 121),Z499⟩,⟨(R (R u79 Z773 79) u80 80),Z2047,(R u96 Z3305 96),(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1157 85),(R u78 Z2359 78),Z3911,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1487 85),Z2646,(R Z191 u100 100)⟩,⟨(R u79 Z539 79),(R u36 Z1773 36),(R u121 Z2977 121),(R u79 Z539 79)⟩,⟨Z926,Z2117,Z3412,Z926⟩,⟨(R u96 Z1216 96),Z2388,Z3939,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1277 121),Z2435,Z4055⟩,⟨(R Z405 u80 80),(R u78 Z1545 78),Z2837,(R Z405 u80 80)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1932 101),(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R Z985 u81 81),Z2201,Z3599,(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),Z1340,(R Z2486 u80 80),Z4124⟩,⟨Z479,(R u79 Z1596 79),(R (R (R (R Z2885 u52 52) u54 54) u64 64) u184 184),Z479⟩,⟨(R u78 Z705 78),(R u101 Z1997 101),Z3259,(R u78 Z705 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2274 u100 100) u124 124),Z3823,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z158,Z1392,Z2594,Z4146⟩,⟨(R u78 Z503 78),Z1712,(R u121 Z2934 121),(R u78 Z503 78)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R Z2060 u100 100),Z3317,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1168 85),Z2366,Z3917,(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1496,Z2686,(R u78 Z288 78)⟩,⟨(R u79 Z545 79),Z1809,(R u121 Z2981 121),(R u79 Z545 79)⟩,⟨(R Z930 u81 81),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3427,(R Z930 u81 81)⟩,⟨(R u96 Z1222 96),Z2411,Z4024,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1305,Z2450,(R u53 Z4059 53)⟩,⟨(R u65 Z434 65),(R u96 Z1580 96),Z2841,(R u65 Z434 65)⟩,⟨(R Z612 u80 80),(R u101 Z1937 101),Z3205,(R Z612 u80 80)⟩,⟨Z1001,Z2217,Z3612,Z1001⟩⟩,⟨⟨(R u65 Z117 65),Z1358,(R (R (R (R (R Z2562 u49 49) u52 52) u54 54) u58 58) u178 178),Z4129⟩,⟨Z488,(R u96 Z1637 96),Z2895,Z488⟩,⟨(R (R u78 Z720 78) u80 80),Z2009,Z3263,(R (R u78 Z720 78) u80 80)⟩,⟨(R u85 Z1107 85),(R u101 Z2320 101),Z3895,(R u85 Z1107 85)⟩⟩,⟨⟨Z172,(R u96 Z1425 96),(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z4152⟩,⟨Z516,(R (R Z1737 u33 33) u38 38),(R u121 Z2938 121),Z516⟩,⟨Z899,(R u57 Z2080 57),Z3322,Z899⟩,⟨Z1180,(R u78 Z2370 78),Z3929,Z1180⟩⟩,⟨⟨(R (R (R (R Z326 u5 5) u15 15) u23 23) u39 39),(R u96 (R u78 Z1529 78) 96),Z2791,(R (R (R (R Z326 u5 5) u15 15) u23 23) u39 39)⟩,⟨(R u79 Z551 79),(R (R Z1814 u97 97) u100 100),(R u121 Z3038 121),(R u79 Z551 79)⟩,⟨Z945,Z2164,Z3488,Z945⟩,⟨Z1227,(R u79 Z2415 79),(R u53 Z4028 53),Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),(R u79 Z2421 79),Z4041⟩,⟨(R u79 Z344 79),(R u96 (R u78 Z1538 78) 96),Z2796,(R u79 Z344 79)⟩,⟨Z565,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z3137 121),Z565⟩,⟨Z969,Z2169,Z3501,Z969⟩⟩,⟨⟨(R u65 Z70 65),Z1325,Z2466,Z4115⟩,⟨Z459,(R u96 Z1586 96),(R Z2855 u117 117),Z459⟩,⟨(R (R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29) u45 45),Z1957,Z3210,(R (R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29) u45 45)⟩,⟨Z1036,Z2222,Z3742,Z1036⟩⟩,⟨⟨(R u65 Z130 65),Z1372,Z2586,(R u53 Z4135 53)⟩,⟨(R u78 Z496 78),(R u96 Z1650 96),Z2911,(R u78 Z496 78)⟩,⟨(R u79 Z764 79),Z2031,(R u96 Z3299 96),(R u79 Z764 79)⟩,⟨(R u85 Z1112 85),(R (R (R Z2353 u14 14) u38 38) u45 45),Z3908,(R u85 Z1112 85)⟩⟩,⟨⟨Z181,(R Z1444 u124 124),Z2643,Z4163⟩,⟨Z532,(R (R Z1760 u97 97) u100 100),(R u121 Z2943 121),Z532⟩,⟨Z923,(R u121 Z2102 121),Z3372,Z923⟩,⟨(R u96 Z1213 96),(R u78 Z2375 78),(R u53 Z3934 53),(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1268 121),(R u79 Z2427 79),Z4046⟩,⟨(R Z400 u80 80),(R u96 (R u78 Z1542 78) 96),(R Z2802 u117 117),(R Z400 u80 80)⟩,⟨Z576,(R u101 Z1891 101),(R u121 Z3150 121),Z576⟩,⟨Z981,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3547,Z981⟩⟩,⟨⟨(R u1 Z91 1),Z1337,(R Z2483 u80 80),Z4120⟩,⟨Z473,(R u79 Z1591 79),(R (R (R (R (R Z2880 u52 52) u54 54) u55 55) u64 64) u184 184),Z473⟩,⟨(R u78 Z651 78),(R u101 Z1988 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u78 Z651 78)⟩,⟨(R u85 Z1060 85),Z2262,Z3754,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1389,Z2591,Z4141⟩,⟨Z500,(R u96 (R Z1656 u80 80) 96),(R u121 Z2931 121),Z500⟩,⟨(R (R u79 Z774 79) u80 80),Z2051,(R u96 Z3306 96),(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1159 85),Z2361,(R u53 Z3912 53),(R u85 Z1159 85)⟩⟩,⟨⟨(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),(R u85 Z1488 85),Z2674,(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38)⟩,⟨Z542,(R u36 Z1774 36),(R u121 Z2978 121),Z542⟩,⟨Z927,Z2135,Z3415,Z927⟩,⟨(R u96 Z1217 96),(R (R (R Z2404 u15 15) u39 39) u45 45),Z4017,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1288,Z2437,Z4056⟩,⟨(R u1 Z408 1),(R u78 Z1546 78),Z2838,(R u1 Z408 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1933 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z989,Z2204,Z3603,Z989⟩⟩,⟨⟨(R u1 Z103 1),Z1341,(R Z2487 u80 80),Z4125⟩,⟨(R Z480 u14 14),Z1597,Z2888,(R Z480 u14 14)⟩,⟨(R u78 Z706 78),(R u101 Z1998 101),Z3260,(R u78 Z706 78)⟩,⟨(R u85 Z1103 85),(R (R Z2275 u100 100) u124 124),Z3854,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1393,(R (R (R (R (R Z2615 u49 49) u52 52) u55 55) u59 59) u179 179),Z4147⟩,⟨(R u78 Z504 78),(R u36 Z1726 36),(R u121 Z2935 121),(R u78 Z504 78)⟩,⟨Z883,Z2064,Z3318,Z883⟩,⟨(R u85 Z1169 85),Z2367,Z3922,(R u85 Z1169 85)⟩⟩,⟨⟨(R u78 Z290 78),Z1500,(R (R Z2698 u100 100) u124 124),(R u78 Z290 78)⟩,⟨Z547,Z1810,(R u121 Z2982 121),Z547⟩,⟨(R Z932 u81 81),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3443,(R Z932 u81 81)⟩,⟨(R u96 Z1223 96),(R u79 Z2412 79),Z4025,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4061⟩,⟨(R u65 Z441 65),(R u96 (R u79 Z1582 79) 96),Z2842,(R u65 Z441 65)⟩,⟨(R Z613 u80 80),(R u101 Z1938 101),Z3206,(R Z613 u80 80)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2218,Z3613,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R (R (R Z2563 u49 49) u52 52) u54 54) u58 58) u178 178),Z4131⟩,⟨Z489,(R u96 Z1639 96),Z2901,Z489⟩,⟨(R (R u78 Z721 78) u80 80),Z2011,Z3292,(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1108 85),Z2325,Z3900,(R u85 Z1108 85)⟩⟩,⟨⟨Z173,(R u96 Z1426 96),Z2630,Z4153⟩,⟨Z520,Z1755,(R u121 Z2939 121),Z520⟩,⟨(R (R Z906 u17 17) u22 22),(R (R Z2086 u33 33) u45 45),Z3323,(R (R Z906 u17 17) u22 22)⟩,⟨Z1182,(R u78 Z2371 78),Z3930,Z1182⟩⟩,⟨⟨(R u79 Z331 79),(R u96 Z1530 96),Z2792,(R u79 Z331 79)⟩,⟨Z554,(R u36 Z1819 36),(R u121 Z3039 121),Z554⟩,⟨Z956,Z2165,Z3495,Z956⟩,⟨(R u96 Z1228 96),Z2416,Z4030,(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z1251 57),(R u79 Z2424 79),Z4042⟩,⟨(R u79 Z346 79),(R u96 Z1539 96),Z2797,(R u79 Z346 79)⟩,⟨Z566,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z3138 121),Z566⟩,⟨Z971,Z2170,Z3505,Z971⟩⟩,⟨⟨(R u65 Z71 65),Z1328,Z2467,Z4116⟩,⟨Z462,(R u96 (R u79 Z1587 79) 96),(R Z2856 u117 117),Z462⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1985 101),Z3211,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1037,Z2250,Z3743,Z1037⟩⟩,⟨⟨Z139,Z1375,Z2588,Z4137⟩,⟨(R u78 Z497 78),(R u96 (R Z1653 u80 80) 96),(R u57 Z2928 57),(R u78 Z497 78)⟩,⟨(R (R u79 Z771 79) u80 80),Z2045,(R u96 Z3300 96),(R (R u79 Z771 79) u80 80)⟩,⟨Z1128,Z2356,Z3909,Z1128⟩⟩,⟨⟨Z184,(R u85 Z1475 85),Z2644,Z4164⟩,⟨(R Z533 u15 15),(R (R Z1761 u97 97) u100 100),(R u121 Z2944 121),(R Z533 u15 15)⟩,⟨Z924,(R u121 Z2106 121),Z3376,Z924⟩,⟨Z1214,Z2376,Z3936,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R u79 Z2428 79),Z4049⟩,⟨(R Z403 u80 80),(R u78 Z1543 78),(R Z2803 u117 117),(R Z403 u80 80)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1895 101),Z3158,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z982,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3548,Z982⟩⟩,⟨⟨(R u1 Z92 1),Z1338,(R Z2484 u80 80),Z4122⟩,⟨Z474,Z1592,(R (R (R (R (R Z2881 u52 52) u54 54) u55 55) u64 64) u184 184),Z474⟩,⟨(R u79 Z657 79),(R u101 Z1995 101),Z3252,(R u79 Z657 79)⟩,⟨(R u85 Z1062 85),(R (R Z2270 u100 100) u124 124),Z3756,(R u85 Z1062 85)⟩⟩,⟨⟨Z155,Z1390,Z2592,(R u53 Z4142 53)⟩,⟨Z501,(R u96 (R Z1657 u80 80) 96),(R u121 Z2932 121),Z501⟩,⟨(R (R u79 Z775 79) u80 80),Z2052,(R u96 Z3310 96),(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1166 85),(R u78 Z2362 78),Z3914,(R u85 Z1166 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1490 85),Z2677,(R u78 Z284 78)⟩,⟨(R u79 Z543 79),(R u36 Z1775 36),(R u121 Z2979 121),(R u79 Z543 79)⟩,⟨Z928,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3417,Z928⟩,⟨(R u96 Z1219 96),(R (R (R Z2408 u15 15) u39 39) u45 45),Z4018,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1293,Z2439,Z4057⟩,⟨(R u1 Z421 1),Z1553,Z2839,(R u1 Z421 1)⟩,⟨Z600,(R u101 Z1934 101),Z3188,Z600⟩,⟨Z990,Z2206,Z3606,Z990⟩⟩,⟨⟨(R u1 Z104 1),Z1353,(R u121 Z2516 121),Z4126⟩,⟨(R Z484 u14 14),(R u79 Z1598 79),Z2889,(R Z484 u14 14)⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1999 101),Z3261,(R (R u78 Z718 78) u80 80)⟩,⟨(R u85 Z1104 85),(R u101 Z2304 101),Z3866,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1421 96),(R (R (R (R (R Z2616 u49 49) u52 52) u55 55) u59 59) u179 179),(R u53 Z4148 53)⟩,⟨Z512,(R u36 Z1727 36),(R u121 Z2936 121),Z512⟩,⟨Z897,(R u57 Z2067 57),Z3319,Z897⟩,⟨(R u85 Z1170 85),(R u78 Z2368 78),Z3923,(R u85 Z1170 85)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R (R Z1521 u14 14) u22 22) u29 29) u32 32),(R (R Z2699 u100 100) u124 124),(R u78 Z291 78)⟩,⟨Z548,Z1811,(R u121 Z3036 121),Z548⟩,⟨Z936,Z2152,Z3470,Z936⟩,⟨(R u96 Z1225 96),Z2413,Z4026,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4063⟩,⟨(R u65 Z447 65),(R u96 Z1583 96),Z2849,(R u65 Z447 65)⟩,⟨(R Z614 u80 80),(R u101 Z1939 101),Z3207,(R Z614 u80 80)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2219,Z3632,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z4132⟩,⟨(R u78 Z491 78),(R u96 Z1641 96),Z2907,(R u78 Z491 78)⟩,⟨(R (R u78 Z723 78) u80 80),(R u36 Z2028 36),Z3293,(R (R u78 Z723 78) u80 80)⟩,⟨(R u85 Z1109 85),Z2329,Z3901,(R u85 Z1109 85)⟩⟩,⟨⟨Z175,(R u96 Z1431 96),Z2639,(R u53 Z4154 53)⟩,⟨Z521,Z1756,(R u121 Z2940 121),Z521⟩,⟨(R (R Z908 u17 17) u22 22),(R u121 Z2093 121),Z3325,(R (R Z908 u17 17) u22 22)⟩,⟨Z1201,Z2372,Z3931,Z1201⟩⟩,⟨⟨(R u79 Z334 79),Z1533,Z2793,(R u79 Z334 79)⟩,⟨(R u79 Z555 79),(R u36 Z1822 36),(R u121 Z3040 121),(R u79 Z555 79)⟩,⟨(R (R Z959 u17 17) u23 23),Z2166,Z3496,(R (R Z959 u17 17) u23 23)⟩,⟨Z1231,(R u79 Z2417 79),Z4033,Z1231⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
