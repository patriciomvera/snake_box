import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772467302) (lf 57349) (lf 57349)) (lf 62125695639569) (lf 122610110881943) (lf 2023655)) (node (lf 113809185431687) (lf 68723570860085) (lf 6510338135) (lf 3350935)) (node (lf 14698373275) (lf 5302181895) (lf 56631426072614) (lf 3309935)) (node (lf 15503581351) (lf 16040714383) (lf 7584210991) (lf 136351522422836))) (node (node (lf 4630683653) (lf 3557187603) (lf 136354476007636) (lf 16846119099)) (node (lf 3422740499) (lf 12685058221) (lf 53332690051105) (lf 3309867)) (node (lf 423355958903881742) (lf 4698177544) (lf 136905372803303) (lf 131951059927056)) (node (lf 1433773) (lf 123709085573265) (lf 62129789829168) (lf 14362001475))) (node (node (lf 4765048839) (lf 32988905898004) (lf 1810525) (lf 9445872513900345131196)) (node (lf 46732801122309) (lf 17248559281) (lf 9445746397715736690848) (lf 3342661)) (node (lf 1859747) (lf 5436448837) (lf 1925347) (lf 15302156388)) (node (lf 7315365933) (lf 14295916691) (lf 811091) (lf 16913031292))) (node (node (lf 2751537157) (lf 16711688361) (lf 16980353243) (lf 141303956250849)) (node (lf 5838659603) (lf 6778691653) (lf 130307497681093) (lf 3244381)) (node (lf 125905692565637) (lf 5436465223) (lf 132507057823917) (lf 11275165736)) (node (lf 7449600047) (lf 121510599237829) (lf 1859795) (lf 136353804124246)))) (node (node (node (node (lf 1335429) (lf 16107044971) (lf 1335429) (lf 1335429)) (lf 106114751783057) (lf 8191327264458147414166) (lf 17249018101)) (node (lf 2951623176328392572936) (lf 106115557187765) (lf 6376087639) (lf 3178789)) (node (lf 990879889287708812) (lf 56630687948871) (lf 128108608413863) (lf 3219847)) (node (lf 26940786647049) (lf 5436465169) (lf 132507192058063) (lf 14228652116))) (node (node (lf 10000375941) (lf 12148170899) (lf 8255152219) (lf 68727731888189)) (node (lf 12013707411) (lf 9298023808194401697964) (lf 53332622934048) (lf 3260721)) (node (lf 6509830161) (lf 12175328519692063703106) (lf 136905372803241) (lf 11275624488)) (node (lf 1433763) (lf 132506252353681) (lf 132507192107217) (lf 15301640259))) (node (node (lf 10134610055) (lf 1466535) (lf 53332555767885) (lf 9445872510601273245884)) (node (lf 117110136283283) (lf 565315) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 29139809902597) (lf 7315497029) (lf 62129722662989) (lf 16107462768)) (node (lf 12684992677) (lf 8043744303020015894674) (lf 2023669) (lf 126458065109076))) (node (node (lf 335881) (lf 4094124083) (lf 139103322218701) (lf 1157563659344281824)) (node (lf 117657878806662) (lf 55531042021381) (lf 9003074085041039229124) (lf 3228003)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 139104127590605) (lf 138549740404776)) (node (lf 16040468655) (lf 9002984002601856041108) (lf 16980582645) (lf 15033262176)))) (node (node (node (node (lf 1597575) (lf 16912449643) (lf 1597575) (lf 1597575)) (lf 132504104607917) (lf 9076798001593970114710) (lf 2056315)) (node (lf 7674638256168252850316) (lf 139100906021045) (lf 778327) (lf 3211559)) (node (lf 990895282853150860) (lf 127007486173319) (lf 9076870068535266394278) (lf 12886081552)) (node (lf 26391030824968) (lf 7583965261) (lf 1080995317913600174) (lf 15436611686))) (node (node (lf 13221666949) (lf 1482805) (lf 14832853203) (lf 68727664771132)) (node (lf 7748434236364146507923) (lf 12953575611) (lf 123710025113761) (lf 3178813)) (node (lf 123708011454609) (lf 1925325) (lf 1117024664621449384) (lf 1335363)) (node (lf 1925307) (lf 5839167571) (lf 9445818464107210014896) (lf 1925187))) (node (node (lf 13355901063) (lf 1107989973884518550) (lf 12839366271999406669900) (lf 8188051518)) (node (lf 117110136283269) (lf 1614019) (lf 59930162520101) (lf 3260747)) (node (lf 55528894275589) (lf 15906513101) (lf 62129722466349) (lf 12886278184)) (node (lf 15906218125) (lf 46734814781461) (lf 2007219) (lf 136353669906516))) (node (node (lf 92368171745412) (lf 4501284810151336230938) (lf 14832804045) (lf 3162371)) (node (lf 2214764553) (lf 125907840311429) (lf 9003074083391570215076) (lf 3195245)) (node (lf 56628003282983) (lf 4058707078566841466894) (lf 8855504637150434525356) (lf 116560312827956)) (node (lf 12819226767) (lf 52232641470535) (lf 16980549845) (lf 138553498501216)))) (node (node (node (node (lf 1089541) (lf 138555109113976) (lf 1089541) (lf 1089541)) (lf 132504104607889) (lf 136904298930389) (lf 1007707)) (node (lf 1543675923) (lf 139101174472885) (lf 123160269373646) (lf 3162411)) (node (lf 6375612439) (lf 5436399685) (lf 9076870067985174806694) (lf 123154966773776)) (node (lf 483373) (lf 6510223377) (lf 62129856946225) (lf 16644571256))) (node (node (lf 4764803079) (lf 33538661720085) (lf 14967070875) (lf 141304224768221)) (node (lf 46732801122323) (lf 12953559217) (lf 9445746397716005191888) (lf 3350935)) (node (lf 811043) (lf 1794243) (lf 876643) (lf 14362001443)) (node (lf 4094042157) (lf 5839151123) (lf 9445818463007429755056) (lf 16107724912))) (node (node (lf 73735) (lf 1581225) (lf 139103322218715) (lf 141304224751809)) (node (lf 5838659603) (lf 1613893) (lf 59380406698020) (lf 3293521)) (node (lf 125905692598437) (lf 15906611405) (lf 110016824881924623630434348) (lf 117659019165736)) (node (lf 4228259887) (lf 46734747664404) (lf 2023603) (lf 126458199326806))) (node (node (lf 13758505101) (lf 12550824091) (lf 1826911) (lf 3252619)) (node (lf 2147647496) (lf 1026937276495052932) (lf 56631493189671) (lf 3162479)) (node (lf 127005338443943) (lf 16040714439) (lf 7584211047) (lf 126455917625396)) (node (lf 26941189333009) (lf 47834259308566) (lf 16443416757) (lf 131956697071716))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131956831289446) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11215841098488869093392) (lf 119311441649815) (lf 2023639)) (node (lf 113261375774854) (lf 68723570810925) (lf 6510338127) (lf 3260685)) (node (lf 119859250946194) (lf 6912925767) (lf 60480052314150) (lf 3342703)) (node (lf 15503515783) (lf 1712209) (lf 7449927759) (lf 138550545711156))) (node (node (lf 4630814725) (lf 11289668610479358230546) (lf 1794139) (lf 1135045110511911098)) (node (lf 5570224147) (lf 139100905971885) (lf 53332689952801) (lf 3326251)) (node (lf 1318945) (lf 5369282568) (lf 132506789404841) (lf 136349106503696)) (node (lf 1417379) (lf 132506252353741) (lf 62129789599792) (lf 14362894422))) (node (node (lf 10134560903) (lf 12685058213) (lf 53332555817045) (lf 9445872513900345000124)) (node (lf 10182981059645083369476) (lf 17248559265) (lf 9445746396616225063072) (lf 3162439)) (node (lf 1351717) (lf 6241787981) (lf 2056427) (lf 15436374118)) (node (lf 11879686309) (lf 14698602707) (lf 811059) (lf 117661971955796))) (node (node (lf 2751602697) (lf 136352328220840) (lf 123709890928845) (lf 141303956250817)) (node (lf 5838659591) (lf 5704818693) (lf 130307766132933) (lf 3277149)) (node (lf 125906229436549) (lf 6376005711) (lf 139104396091597) (lf 15771959336)) (node (lf 11879702695) (lf 9003002018649834406084) (lf 1859763) (lf 138552827412566)))) (node (node (node (node (lf 1597573) (lf 16108052592) (lf 1597573) (lf 1597573)) (lf 132504104607919) (lf 9076798002144061571222) (lf 17249018073)) (node (lf 6493974569610265067656) (lf 12953559227) (lf 6376087639) (lf 3227941)) (node (lf 990895282853200020) (lf 56630687883271) (lf 127008828350631) (lf 10939924496)) (node (lf 26391030841380) (lf 62128917192783) (lf 132507192058031) (lf 14362869846))) (node (node (lf 11074117765) (lf 1532083) (lf 6376087635) (lf 68726792364093)) (node (lf 10403111059) (lf 1564735) (lf 53332622835744) (lf 3326257)) (node (lf 12953329809) (lf 1695949) (lf 1080992019110461608) (lf 12080930868)) (node (lf 1532079) (lf 1008921229322190992) (lf 132507192107185) (lf 15302418532))) (node (node (lf 11208351879) (lf 1466519) (lf 68725987057749) (lf 7449862207)) (node (lf 12147925125) (lf 581699) (lf 15504023779) (lf 3162443)) (node (lf 55528894308389) (lf 7315628109) (lf 62129722662957) (lf 16644333688)) (node (lf 11611185293) (lf 1744981) (lf 2056437) (lf 14227955796))) (node (node (lf 92918464454791) (lf 8254890043) (lf 15101305037) (lf 1157563659344281792)) (node (lf 2214780949) (lf 97926681115943859833552900) (lf 9003074085041039229092) (lf 3309923)) (node (lf 8412526040113556504708) (lf 5302181903) (lf 139104127590573) (lf 12886376500)) (node (lf 12819226791) (lf 9003002017000365523092) (lf 16712114405) (lf 15772418144)))) (node (node (node (node (lf 1335443) (lf 16913358972) (lf 1335443) (lf 1335443)) (lf 106114751733905) (lf 123709622509781) (lf 1024123)) (node (lf 7674638256168252850312) (lf 16980091067) (lf 778319) (lf 3227943)) (node (lf 4228128795) (lf 127008023044231) (lf 8781695141208057757862) (lf 13087408144)) (node (lf 11342766245) (lf 5436448785) (lf 1076488969238724782) (lf 1572971))) (node (node (lf 13221798021) (lf 33538661834789) (lf 16846135515) (lf 563017030879117372)) (node (lf 1220629) (lf 12953575599) (lf 123709890961617) (lf 3244349)) (node (lf 303139) (lf 1695939) (lf 1925227) (lf 1597603)) (node (lf 1053944579064430754) (lf 6107603027) (lf 8892402629997261095088) (lf 1597547))) (node (node (lf 13356032135) (lf 1581237) (lf 12839492374438441861196) (lf 7382745150)) (node (lf 954862087049461892) (lf 1630403) (lf 55531981545509) (lf 3293515)) (node (lf 88253503491431971867082756) (lf 14832738501) (lf 68726792429645) (lf 11274838056)) (node (lf 8707709976289488437388) (lf 51132995510293) (lf 2056439) (lf 138552693194836))) (node (node (lf 1207006484530044932) (lf 12685107355) (lf 16980353237) (lf 3187075)) (node (lf 2147663892) (lf 125908377182341) (lf 9003074085041038983332) (lf 3244397)) (node (lf 56627600613383) (lf 14027448519) (lf 9298240007368015970476) (lf 117659824472116)) (node (lf 16040583343) (lf 52232641372183) (lf 16980549813) (lf 126459138850916)))) (node (node (node (lf 1409359877) (lf 8855234388183685070992) (lf 123159866687700) (lf 1007675)) (node (lf 1812111379) (lf 12953559213) (lf 122610177982670) (lf 3195179)) (node (lf 6375858209) (lf 5436399625) (lf 132506789404901) (lf 125353990062096)) (node (lf 385059) (lf 7583965201) (lf 62129856716849) (lf 16913006716))) (node (node (lf 1543626759) (lf 32988906012708) (lf 14698569883) (lf 139105067180253)) (node (lf 3556941829) (lf 12953559201) (lf 8302034753247350751392) (lf 3178821)) (node (lf 1351843) (lf 1925339) (lf 1007723) (lf 14362632278)) (node (lf 7315267629) (lf 102157552558725185994768402) (lf 1007715) (lf 16643981379))) (node (node (lf 2751537159) (lf 2040001) (lf 15101305051) (lf 141304224686305)) (node (lf 188423) (lf 5704884293) (lf 55531914428452) (lf 3162451)) (node (lf 125906229469349) (lf 15906480269) (lf 110016824868412175078228012) (lf 123156577386536)) (node (lf 7449485359) (lf 50583239688212) (lf 2056419) (lf 14362173526))) (node (node (lf 13758472325) (lf 16845856923) (lf 6510338139) (lf 3260675)) (node (lf 1269787) (lf 1630279) (lf 61029808136231) (lf 3211631)) (node (lf 15503532199) (lf 13893165199) (lf 62129856897103) (lf 12080472116)) (node (lf 62125695688745) (lf 51682885550102) (lf 16712130791) (lf 136354743648356))))) (node (node (node (node (node (lf 1106053) (lf 136354877866086) (lf 1106053) (lf 1106053)) (lf 11216124826914795126800) (lf 122609976533143) (lf 2039929)) (node (lf 1187857) (lf 1423171021246464044) (lf 6510338127) (lf 3178773)) (node (lf 12684894363) (lf 5839052807) (lf 495452590436827174) (lf 3252619)) (node (lf 1384489) (lf 6510223439) (lf 7449927727) (lf 1572931))) (node (node (lf 10000343173) (lf 1482931) (lf 6376104027) (lf 2072701)) (node (lf 10134659219) (lf 16980091061) (lf 53332555735073) (lf 3178801)) (node (lf 270353) (lf 5369266184) (lf 136905372803301) (lf 138548129792016)) (node (lf 1532077) (lf 123709085556881) (lf 62129655382064) (lf 15033172035))) (node (node (lf 11208302727) (lf 12148056213) (lf 68725987057755) (lf 9445872513899808129212)) (node (lf 12147925139) (lf 9445602264933595480224) (lf 1859683) (lf 3211591)) (node (lf 29140078370853) (lf 7315529805) (lf 1941613) (lf 1335403)) (node (lf 12685025453) (lf 14430134419) (lf 679987) (lf 123159530176596))) (node (node (lf 139273) (lf 1531963) (lf 139103322218709) (lf 141303956119745)) (node (lf 14429642899) (lf 6778560517) (lf 130307766132901) (lf 3293533)) (node (lf 6641602578041397330052) (lf 7449747535) (lf 139104396091565) (lf 131952670539816)) (node (lf 12819243183) (lf 8117540287063797563540) (lf 1728691) (lf 125359358771296)))) (node (node (node (node (lf 1204359) (lf 16643981419) (lf 1204359) (lf 1204359)) (lf 132503030833321) (lf 9076770979996205891734) (lf 16712016089)) (node (lf 7674566190327676371080) (lf 139101174472891) (lf 778331) (lf 3309861)) (node (lf 990895282853200012) (lf 98531217821735768159698950) (lf 131407143297191) (lf 92368640737296)) (node (lf 22542538801160) (lf 53331750412305) (lf 132507191861423) (lf 15033958496))) (node (node (lf 13221601413) (lf 1466515) (lf 4501428942933745877018) (lf 68727664902236)) (node (lf 12013723795) (lf 516155) (lf 53332488618016) (lf 3227955)) (node (lf 15100813457) (lf 1679555) (lf 1117020816129425576) (lf 1572899)) (node (lf 1925295) (lf 1080978823360118928) (lf 132507057856721) (lf 15435874371))) (node (node (lf 13355835527) (lf 1564839) (lf 68725987057741) (lf 8188182622)) (node (lf 14295408773) (lf 680003) (lf 8634112179769926238370) (lf 3195211)) (node (lf 55528088969221) (lf 14027432133) (lf 68727060930637) (lf 16912769148)) (node (lf 15906218149) (lf 51132995625029) (lf 2007267) (lf 15772319828))) (node (node (lf 92918464454789) (lf 4228341811) (lf 16980386013) (lf 1157563658807279808)) (node (lf 1543675913) (lf 125908377247941) (lf 8707908163813707907236) (lf 3342691)) (node (lf 1368103) (lf 7449862223) (lf 130307497500845) (lf 12080144436)) (node (lf 11745419407) (lf 9003002018649834291348) (lf 16712114389) (lf 131956428636256)))) (node (node (node (node (lf 1597587) (lf 136355548954736) (lf 1597587) (lf 1597587)) (lf 132504104607913) (lf 136903762043093) (lf 8389615707)) (node (lf 7674638256168252833928) (lf 106115557138605) (lf 123710025195735) (lf 3309863)) (node (lf 6375612443) (lf 963883583311200390) (lf 9076843046387410583718) (lf 116557896908816)) (node (lf 128104984289447) (lf 62128917192781) (lf 1974385) (lf 1925312))) (node (node (lf 1105927) (lf 33538661834773) (lf 14967070931) (lf 68726725247036)) (node (lf 3556941843) (lf 105565935583406) (lf 141302345474265) (lf 3277117)) (node (lf 319523) (lf 1794255) (lf 893035) (lf 14227767331)) (node (lf 1417261) (lf 5704933395) (lf 9445818464107209818288) (lf 1925315))) (node (node (lf 1122313) (lf 1482921) (lf 12839492372788973043788) (lf 141304224751857)) (node (lf 1237015) (lf 1728707) (lf 59930162274341) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 68726792429613) (lf 13087604776)) (node (lf 1433647) (lf 50583239802948) (lf 2023651) (lf 123159664394326))) (node (node (lf 9731940485) (lf 16845873339) (lf 16980353229) (lf 3195139)) (node (lf 1476558856) (lf 954875284410613892) (lf 1892455) (lf 3309933)) (node (lf 10846892702916925472774) (lf 14966989007) (lf 9298226494919463764140) (lf 123157382692916)) (node (lf 16040452239) (lf 51682885648454) (lf 16443547861) (lf 15301697636)))) (node (node (node (lf 2483101701) (lf 1466419) (lf 136354006221012) (lf 16980599003)) (node (lf 3422724115) (lf 139101174472877) (lf 1843297) (lf 3244331)) (node (lf 4228079639) (lf 5436383241) (lf 136904835916005) (lf 9664552976)) (node (lf 483375) (lf 101553901350691461298487312) (lf 62129722499121) (lf 14227767363))) (node (node (lf 2617434119) (lf 32988906012692) (lf 16846119067) (lf 139105067180221)) (node (lf 5704425477) (lf 17248559293) (lf 9445746397716005191840) (lf 3227973)) (node (lf 1368227) (lf 1053962173398220994) (lf 1941739) (lf 15033720928)) (node (lf 4094009381) (lf 14430150867) (lf 1007699) (lf 16644595832))) (node (node (lf 2751537157) (lf 2039977) (lf 139103053766869) (lf 141304224686273)) (node (lf 712727) (lf 6778626117) (lf 59380406452260) (lf 3277139)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 139104396091621) (lf 125355600674856)) (node (lf 4228243495) (lf 119311307530437) (lf 2056403) (lf 15772336214))) (node (node (lf 918828891648401540) (lf 9224227824150620029082) (lf 6510338139) (lf 3293443)) (node (lf 12550627475) (lf 5839118407) (lf 60480052543558) (lf 3244399)) (node (lf 127004935774343) (lf 16040845519) (lf 62129856897071) (lf 15772057652)) (node (lf 26941055115281) (lf 119311441748167) (lf 16712130775) (lf 138553766936676))))) (node (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 132503030849705) (lf 9076798002144061571270) (lf 16712130777)) (node (lf 44533509529617) (lf 1423205656064114732) (lf 794719) (lf 3277077)) (node (lf 12684894357) (lf 6912794631) (lf 131407277777063) (lf 3187075)) (node (lf 26940786663461) (lf 7583965263) (lf 110620845065368920025317422) (lf 1597632))) (node (node (lf 13221568645) (lf 12550840499) (lf 6241869907) (lf 68727732019293)) (node (lf 10403094675) (lf 16980091053) (lf 53332622934096) (lf 3211569)) (node (lf 794657) (lf 745549) (lf 132506789388457) (lf 11274616867)) (node (lf 1925293) (lf 132505178579089) (lf 141303419363565) (lf 15033983072))) (node (node (lf 13355786375) (lf 9002857884217955877012) (lf 68725718605909) (lf 9335178535360133824700)) (node (lf 14295408787) (lf 1597507) (lf 6913040483) (lf 3227975)) (node (lf 55528357437477) (lf 6241755205) (lf 68727060930661) (lf 1925283)) (node (lf 15906250925) (lf 14698569875) (lf 67076786634802) (lf 125358553464916))) (node (node (lf 2751602697) (lf 4228358203) (lf 15101305045) (lf 141303419248833)) (node (lf 14429642887) (lf 55531042086981) (lf 130307497435301) (lf 3318163)) (node (lf 8412526040113757855906) (lf 6375989319) (lf 132507057627309) (lf 136350717116456)) (node (lf 11879702671) (lf 9003002018649834406036) (lf 9224480056518695862450) (lf 126458870415456)))) (node (node (node (node (lf 1335431) (lf 16644923512) (lf 1335431) (lf 1335431)) (lf 106114751766673) (lf 9076798002144061472918) (lf 9445854497302812360920)) (node (lf 7674638247921714299016) (lf 12685107381) (lf 6376054863) (lf 3326245)) (node (lf 990895282450497676) (lf 127008023109831) (lf 9076870068535266394310) (lf 98965710602256)) (node (lf 26391030841352) (lf 6510223437) (lf 131407143362735) (lf 15302393956))) (node (node (lf 11074183301) (lf 12550824083) (lf 14967087323) (lf 68727664902204)) (node (lf 14161240211) (lf 516143) (lf 141302345490649) (lf 3277107)) (node (lf 15101075617) (lf 1794253) (lf 1117024664621465768) (lf 1573027)) (node (lf 1532067) (lf 1728595) (lf 9445818464107210014928) (lf 15436636262))) (node (node (lf 11208417415) (lf 1368215) (lf 68725718556749) (lf 8188182590)) (node (lf 14295670933) (lf 811075) (lf 1876069) (lf 3244363)) (node (lf 55528894341157) (lf 14832771277) (lf 68727060930605) (lf 98967321215016)) (node (lf 15906349229) (lf 51132995624981) (lf 2007251) (lf 131955623329876))) (node (node (lf 79174032212100) (lf 8254906427) (lf 139103053717709) (lf 1157561459784024256)) (node (lf 2214780937) (lf 117111747289221) (lf 9003056068993060733092) (lf 3178861)) (node (lf 25841275035655) (lf 7449731087) (lf 139104127393965) (lf 13087703092)) (node (lf 16040452263) (lf 1761367) (lf 16980549861) (lf 136354475212896)))) (node (node (node (node (lf 873787397950718084) (lf 138554572243056) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030800529) (lf 136904298930391) (lf 8389615675)) (node (lf 1204243) (lf 12953559221) (lf 123710025162959) (lf 3326247)) (node (lf 4228128791) (lf 1035941177349128326) (lf 9076870068535266164902) (lf 117657408552976)) (node (lf 8560081976655523119240) (lf 7584096337) (lf 62129856946257) (lf 16107700336))) (node (node (lf 2617319431) (lf 29140480991253) (lf 16846151899) (lf 141304224768237)) (node (lf 5704425491) (lf 12953575601) (lf 141302345441441) (lf 3309885)) (node (lf 417827) (lf 1925327) (lf 909419) (lf 14228414548)) (node (lf 3288703013) (lf 6107619411) (lf 9445818464106941382832) (lf 16107044931))) (node (node (lf 2751537159) (lf 2039989) (lf 123709890978005) (lf 141304224751841)) (node (lf 188435) (lf 1859779) (lf 59380406698052) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 13758931085) (lf 110016382146554406048989228) (lf 116559507521576)) (node (lf 3288719399) (lf 50583239802900) (lf 2023635) (lf 125358687682646))) (node (node (lf 11611021453) (lf 16845889723) (lf 9298167940976811344076) (lf 3227907)) (node (lf 2147663880) (lf 1026932878448541828) (lf 61029808365639) (lf 3342701)) (node (lf 10847144907794593103878) (lf 14966972615) (lf 1957999) (lf 125356405981236)) (node (lf 1450033) (lf 51682885648406) (lf 16443547829) (lf 15772450916)))) (node (node (node (lf 2483200005) (lf 3959857203) (lf 136354476007638) (lf 16980598971)) (node (lf 5570207763) (lf 16980123837) (lf 53332690051153) (lf 3260715)) (node (lf 6375858199) (lf 5369282628) (lf 128108608659625) (lf 15771762704)) (node (lf 10994736881380318609442) (lf 132506252353743) (lf 62129789829200) (lf 14228676692))) (node (node (lf 4764917767) (lf 29140413874196) (lf 9224371956933029675162) (lf 9445872513900345131228)) (node (lf 5704687637) (lf 12953460897) (lf 9445746397716005126304) (lf 3293509)) (node (lf 1466531) (lf 1679437) (lf 1958123) (lf 15301640227)) (node (lf 7315234853) (lf 14698586323) (lf 1007667) (lf 16912449603))) (node (node (lf 73733) (lf 12953493673) (lf 14832853205) (lf 141304224555201)) (node (lf 5838659591) (lf 5167947781) (lf 128108474425541) (lf 3178845)) (node (lf 125906229502117) (lf 1695823) (lf 132507057823949) (lf 126455112319016)) (node (lf 7449468967) (lf 117112149942421) (lf 2056371) (lf 131955757547606))) (node (node (lf 1171471) (lf 1548349) (lf 6510338135) (lf 3326211)) (node (lf 14698111123) (lf 6912860231) (lf 60480052543526) (lf 3285391)) (node (lf 11745419399) (lf 14966972559) (lf 7584211023) (lf 131953475846196)) (node (lf 62125695672361) (lf 122610110881991) (lf 16577781975) (lf 15435915366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x191a40dc30307e9 0x184c328481d88e6 0x20861d883f6903f 0x208e31685bd07a9) (w 0x1f2412c5bd0ca1 0x172c322482786ae 0x12041fd46458c92 0x20a605f823c8c93)) (q (w 0x13ca415c44d0951 0x1442276c4ed0b9a 0x193a279c5d90bc6 0xc417b482d8af2) (w 0x18fc1f183e70aba 0x20be1df85f10c3a 0x42408882730205 0x20ce2e283f69063))) (q (q (w 0xf9c01880c7002d 0x173c1f2483587c6 0x17741f343e587da 0x20de2f8863f07db) (w 0xc5a41cc3b107ad 0x20ee204840b0bfe 0x103a41ec6130c61 0x1922204c4090bae)) (q (w 0x15743bb440f81ba 0x1f1a324c77f0f06 0x20fe3e787d30aba 0x210632c86570f19) (w 0x21043f886650f35 0x211626384fc9087 0x183a423c7090d99 0x17b430748498bd2)))) (q (q (q (w 0x21362e084da9097 0x1932427c6130c99 0x214e1fa88518b7a 0x191a42ac6130c9d) (w 0x191242bc4410a8a 0x17c43e848598aba 0x17c43b8485b8bd2 0x1b9c369485d8be6)) (q (w 0x217e0cf83290d42 0xdae1b5836f10a5 0xdbe2f982990c85 0x1a8e0cf86810d45) (w 0x136a430c3bd07cd 0x17cc32148638b86 0x187c0d94865854a 0x21a62bc865290cf))) (q (q (w 0x21ae23985f107cd 0x21b622f84710679 0x5a437c1c30365 0x190a3dec74b0f7a) (w 0x158c32248718b9e 0x145a43ac47510e7 0x151432248778c02 0x21ee30c865090f3)) (q (w 0x194243ec55d0b5d 0x187421f487f8b7e 0x220e23484b89103 0xf62442c4610679) (w 0x1a840cf48878b8a 0x222623688648d43 0x10fa445c5d10c7d 0x20d2446c3c701fe))))) (q (q (q (q (w 0x184c317483590da 0x223e0a5823a90db 0x18e62f3863907cd 0xfd2448c6210bcd) (w 0x171411e489388fe 0xca442386fa912b 0x1c1433b48478b0e 0x2266001869d112f)) (q (w 0x13a427781cd0ae5 0x227622083ea9137 0xca400188970d9d 0x227e179889a912f) (w 0xf52450c5bb09b1 0x15a427548a385c2 0x229e03c808c914b 0x6ca454c4870955))) (q (q (w 0x2212455c293054e 0x7b4041488588ea 0x22b60a584da83db 0x2c233fc6810cfd) (w 0x170426b46818452 0x179a458c3d5115f 0xf0c31088b38456 0x22de24384a6916b)) (q (w 0x18b245cc14b0315 0x18742f348bb8c26 0xec417d8892917b 0x23060a584dc917f) (w 0x1e3a461c3970955 0xe5c25648c585c2 0xdcc2b3833c918f 0x159e16985b70b62)))) (q (q (q (w 0x23262db81c70b5d 0x232e2f684150c1d 0xc8a466c25b0f15 0x23461cb88cf80d2) (w 0x3da469c2fb0ea2 0x1a409388d581ba 0x235246cc75111af 0x96c46c48db80d2)) (q (w 0x1e2246cc17b119a 0x236446588dd84b6 0x3da465c5090bf6 0xe5c2d248df81aa) (w 0x238e034818c91c3 0x239627585450c59 0x19de33c86770005 0x13a233cc5eb11c9))) (q (q (w 0xb841ed48e78bd6 0x8fc2e283d691d3 0x7ac0f182c491d7 0x1a409380f883d7) (w 0x232c477c0bf11db 0x23ce12d875091e3 0x1d3a478c17b11e2 0xb8419048f584ae)) (q (w 0x23e612b877691ef 0x23d447dc0690641 0x188a47ac8f905c2 0x1df40b2832f034a) (w 0x92412b82f50bce 0x151427584e90066 0x189409e86130c5a 0x16da47cc44b0796)))))) (q (q (q (q (q (w 0x121c25448fd8706 0x106c1fe88f891ff 0x23d424e83cb0c1e 0x232c0bd88f105f6) (w 0xb4c2fd85090a16 0x5ec17d88f50bd6 0x2242465c8f11196 0xb843bb48918786)) (q (w 0x18b247ac8fb11e3 0x5e40d948f98692 0x151c331877e9203 0x193a481c7770ed6) (w 0x22640cf49058556 0x112c481862c9133 0x240c05f88e89207 0x232e22586131196))) (q (q (w 0x232c474c25b0f1d 0x19e40a188ea9197 0x1daa33cc613017e 0x232c33c890384b6) (w 0x95c225850b0a12 0x232e05f88ea8cf3 0x18b234ec69d033d 0x135a483c3d70b7a)) (q (w 0x1b3c19449098b76 0xa2614481b28d9f 0x1e54150828f0365 0xf542de86309217) (w 0x243e170831e921b 0x78c0d9861f1165 0x78e09e85b71192 0x2194464c5df048d)))) (q (q (q (w 0x90c0e481649223 0xcc17a83530c8a 0xb8447d491391ce 0x90c0e48166922b) (w 0x19142a1888482cf 0x4f448981670c82 0x59e0c985e90796 0x96c46288fb0ea1)) (q (w 0x9242f348858326 0x15a419e861d1227 0xb4c0b3853d110a 0x183c1fe85e905f6) (w 0xc3c28585090bf6 0x23443cb41678bd2 0x221c11f48858ea2 0x19540c98884922f))) (q (q (w 0x59e17d81670cb2 0x8fa0c9c9150f1d 0x5ec4694885817e 0x246609388a891a7) (w 0x246e03480650e19 0x13aa469c25b11a5 0x714322491d8ad6 0x15bc0f1834f0ace)) (q (w 0x7140c98764838b 0x187c19e81b3114a 0x9242f385430c3a 0xbec169860b04b6) (w 0xb4c41d85e9027a 0x143428480530bf6 0x7160c0830f0a16 0x1d9419e88a50325))))) (q (q (q (q (w 0x183c32c86551016 0xbec16983c307fa 0x13ac0c941e38bd2 0x9243b285e70c6e) (w 0x17a430786590caa 0xffc20181c48327 0x17ec17d81e30326 0x234c187850b0a12)) (q (w 0xa0b3c16702f6 0x3e20c9c6730ce2 0x96c3cd41c5817e 0x59e33c816703c7) (w 0xfea1fec0dd01e5 0x22fc466440381aa 0x95c3b9416782ce 0x159e09380f68a17))) (q (q (w 0x12aa31bc1490319 0x9f2338c4830716 0x11fc25446738456 0xff609183fc8cf3) (w 0x230a18ac2d30629 0x52c0c6483b88fe 0x234e17984ee917f 0x18b248fc06901ed)) (q (w 0x2ec07c49218a8e 0x59e0b388dc9247 0x18c241ac7951069 0x249e11e89258b7e) (w 0xc3c20a83bd1069 0x4f4169825b11b2 0x59e0b385ed00a6 0x207a41ac2f307c9)))) (q (q (q (w 0x1a407c48d9890e 0x8f405983ea9253 0x24b603488be9257 0x179a497c47f0eb1) (w 0x1d42498c3c1045a 0x184c319493382f6 0x24d632a85b68c67 0x179a49bc3bd0815)) (q (w 0x18ba13cc27b04f2 0xaa213dc54f0506 0xa54144427384e6 0xa2c14d81b28513) (w 0xa6e2c0864c852b 0xaa6277835509d5 0x136249cc2d907c9 0x24f611f893b8b86))) (q (q (w 0xfea49fc069031d 0x13f24a0c3030922 0x19324a1c3f90b82 0x132c28a49458af2) (w 0x101a4a3c5fb0a3a 0x12542034949892e 0xf14206494b8786 0x1ef24a6c60301ca)) (q (w 0x4bc088494f81ca 0x254e2dd862c92a3 0x204c144495589ae 0xb6427842898532) (w 0x256646283d892af 0x217a4adc3790b21 0x14024aec5830b0a 0x110425c495f8b82))))))) (q (q (q (q (q (q (w 0x258e265851092c3 0x16824b2c57909f9 0x4c425f49678af2 0x25ae2dd84fc92d3) (w 0x130218cc31907a9 0x12f24b6c39f092e 0x18ba4b7c49508b6 0x12443f149718a8e)) (q (w 0x25d622083e492e7 0xfea4bbc39b0649 0x11b432149798606 0x25f6209893692f7) (w 0x1f224bfc55d0c81 0x22224c0c7cf0af2 0x79443748898cbe 0x21be023851483cb))) (q (q (w 0x20824c1c5190a5d 0xb6419249858922 0x26261a884c2930f 0x145233fc67f0005) (w 0x262e265851b0bfe 0x140a4c6c0670649 0x15e42d1498f8606 0x15142da49918736)) (q (w 0x265626384fe9327 0x16924cbc2750bcd 0xea404a49998736 0x267626385009337) (w 0x267e3fc82010e35 0x6ca4d0c46507cd 0x143a4d1c29d051a 0x15dc28c49a58996)))) (q (q (q (w 0x18fc2ed84f0934f 0x26ae248881e9353 0x26b601581cb02d1 0x7b2413c02d104d) (w 0x4ec4d6404b8096 0x188e2a1862283db 0xc5a2c9c53f0b25 0xb5c266431785a6)) (q (w 0xf2616a83c8899b 0xbda17ac2d105e9 0xb4417c42f785a2 0x164629f859085f3) (w 0x15ca2b8c53d0ae1 0x14f42ba45738a7a 0x5a609d81688aeb 0x5aa0b2c13b02c9))) (q (q (w 0x4ec0f2416b8276 0x256e29f895a83cb 0x15622adc5350ab5 0x14d42ab45598a6a) (w 0x5d609a81748aaf 0x88a0bbc13502ed 0xb341dd4137826e 0xbae16482ea8447)) (q (w 0x54a186c2cb0619 0x14dc2c341538266 0x132629c84c88777 0x55a0aac13302a9) (w 0x17bc45241578266 0x2296397890a8b0f 0x234a485c5ef1239 0x3744a048d38bea))))) (q (q (q (q (w 0x25062f789a8923b 0xdaa417c339105d 0x17d444f436b891e 0x18e62f88638913f) (w 0xa4aec53712b9 0x19d4001467d8cfa 0xe33d80028ceb 0x67a33dc699033d)) (q (w 0x1a7c0cf46998d36 0x1a6e3568136833f 0xca209bc6af026d 0x1b34194469f8d96) (w 0x1abe36883288d5b 0xca2365c6d30651 0x1b7411143298daa 0x88e36d82228d9b))) (q (q (w 0x1322368c6e90991 0x1bac26446d38dda 0x1b0e38386c28993 0x19ea36ac7070df1) (w 0x1c1c34f467b8e0e 0x88e38382228d3f 0x19d236dc7090de1 0x1c2434c46758e12)) (q (w 0x1ab638486ac8d33 0x1a4a345c7050d15 0x1c1435e46938e0a 0x1b1e38286c68d7b) (w 0x1b4234dc7050d35 0x1bfc34146d18e0a 0x1aa637f86a88d07 0x67a001c6ff0005)))) (q (q (q (w 0x1bfc357419f8dfe 0x1afe37386be8d5f 0x1b9236cc6e70db1 0x1b9c33e46dd8dce) (w 0x1b2e37386ca8cfb 0x1a5a347c6b90d1d 0x1ae435546978d72 0x1ae63da80168d57)) (q (w 0x5a199c333002d 0xb4400b42d585aa 0x1b963d9801685a3 0x5a163c2c7002d) (w 0xb5c00b42d385a6 0xcb6196801685af 0x5a19cc339002d 0x1eac00b46e78eaa))) (q (q (w 0x1bae3cf80168dd3 0x5a376c787002d 0x1ee400b46f18f82 0x1bfe3d180168df3) (w 0x5a382c7af002d 0x1dbc00b47078f4e 0x5e38980168e13 0xcf200ac0150679)) (q (w 0x2c19e47138e66 0x46008833c8017 0x1ae219ec7470e25 0x50426646b98e8e) (w 0x1b963a286e4899b 0xb5a163c731058d 0x4e436942d78282 0x132609c84c88da7)))))) (q (q (q (q (q (w 0x1b9a368c1390da1 0x1d0437446e78e52 0x1bae39b86ea8dd3 0x1bc2376c72f0dd9) (w 0x1d2437c46f18e9a 0x1bfe39d86fe8df3 0x1c1a382c7430e09 0x1cac38447078e7a)) (q (w 0x5e38580168e13 0x24f2385c32f105d 0x218c11d47138296 0x22623a3c14b0e67) (w 0x8f40a48221043e 0x543de47558482 0x1dbe407800b0022 0x14523c3c93b0475))) (q (q (w 0x1e8e0bd879f8c02 0x1e9e2af83a30b5d 0x1eae2b881cf0c85 0xf9c1f283550bba) (w 0x11943d7c8370be2 0x1ed618187788f67 0xfec1dc83050ced 0x15e43bc47b987ee)) (q (w 0x1eac31f47c18efe 0x203e1cf84b88f57 0x642417c17b0a21 0x24f6100893b80c6) (w 0x223a4d4c2d907d5 0x9fc4d6c9710b7e 0x26c60f68110935f 0x225a4a9c95309b1)))) (q (q (q (w 0xc9244bc3b50766 0x7342b849b3872e 0x26de443823c936b 0x191432181c710cd) (w 0x5c40b9889890cf 0x26e609188fe9133 0x83e10782090365 0xca24ddc47b10f5)) (q (w 0x19324dec38b072a 0x177c32349bf8c32 0x1dc03c82470ae2 0x17cc4e0c11103da) (w 0x27162ee840c9387 0x166c4de847b137d 0x193c30d86a2937f 0x271e4dd859b137a))) (q (q (w 0x215e25688570b49 0x1e224e4c47d0951 0x4cc0c549cb84a6 0x1bd42ad49cd826a) (w 0xecc1eb49cf8d96 0x1124241832893a3 0x26f64de84ad0956 0x274e05b80d701e5)) (q (w 0x27224eac44307a9 0x110443c49c98886 0x91a4ebc4ad0b4a 0x276611280b30286) (w 0xb3c3d483d909b6 0x275a4edc2cd0592 0x12743378127072e 0x190a4ebc2530b2a))))) (q (q (q (q (w 0x27244de49dd8c3e 0x270c0e88826937b 0x33c323811107d6 0x277e2ef85f308e6) (w 0x33c08881ed048d 0x270a4f0c5f308e6 0x270e38b8473019e 0x1a1a4efc9df13c1)) (q (w 0xef44ef49e18006 0x1a7c36f845493bf 0x27962bc899493c7 0x50c4f3c0690321) (w 0x11cc06783e693d3 0x131c4b249eb8be6 0x4400a86ec93db 0x13542d249ef8016))) (q (q (w 0x1a41cb83250322 0x275e15289d693e3 0x217a4f9c0750129 0x129c2bf861b0892) (w 0x27d64dd86530ca2 0x27de03482e10649 0x12b24fcc5450b3d 0xab432849fb872a)) (q (w 0x27fe30d848713fb 0x1cb43c989bd0d46 0x276c0ff81fb04a6 0x36c07b49bd8be6) (w 0x171a500c05713b7 0x136439f43cd879a 0x275a39fc1330272 0xa9409389cb137a)))) (q (q (q (w 0x48c4ef89c2937b 0x275c1008595030a 0x9bc35149bd937a 0x166c4df89c70c9a) (w 0x7fc0fd84870956 0x9be3c9872d0f0a 0xb6444ec0b31139 0xe5c19280f9095a)) (q (w 0x94c13749bf80d2 0x9be15289d7137a 0x135a4dec44b1175 0x1ea43df89c38a8e) (w 0x25c23d4c2c9059e 0x151c4de49c78c26 0x94c3cd878f0f12 0x275e3588284937b))) (q (q (w 0x26f2135c26b0cf6 0x2cc1f349bd84de 0x17e409389be93bf 0x14ec13549bf877a) (w 0x91a135c6350c5a 0xb417b4a03844a 0x4441f58a0586ae 0x26f2503c5f9019e)) (q (w 0x185c31849bd937e 0x91c2f28a06937f 0x4ac503c11103da 0x1f0c2fc80cf052e) (w 0x1e2c13584410896 0x8040fd81ff0e2e 0x151c39c81850462 0x1f5c3f189f10fae)))))))) (q (q (q (q (q (q (q (w 0x22ea135c26f137a 0x39c4a7426f8a8e 0x253e09388c68e73 0x26f60ec81db0c9d) (w 0x27c60ec81db0ca5 0x15c07b803d0319 0x282e09388fe9413 0x8142ac86db0d4d)) (q (w 0x156236dc1bb068a 0x283629a869f0dde 0x2832507c2fb0645 0x50c0c64a118376) (w 0x28561dd864c9427 0x285e102867b0d49 0x1b5a50cc02109b9 0x6ec2ac4a1b8d3e))) (q (q (w 0x287e01080f8943b 0x288616582c911f5 0x1a72511c53909b1 0x1bc2512c26d0d36) (w 0x22c2513c0e701ca 0x2552173c55305ce 0x30a4aac5530682 0x49c25449e193c2)) (q (w 0x28ae01f85009453 0x28b602e80bd01f1 0x13f2517c4c709b1 0x287a1b6c36706da) (w 0xf45154a1f80ba 0x66c36d873e9457 0x1cfe26384d68337 0x2862518c17711c5)))) (q (q (q (w 0x94c3c94a19829a 0x28d61a58a0c9467 0x28de1a3834b09b9 0x19dc37180b708a9) (w 0x1e1251cc6cf0d5e 0x1efe3df87b70cba 0xf3c213809f0445 0x171c26383ba813f)) (q (w 0x19443268a2506ca 0x186c04c86d5013e 0x285c07b80f90d4a 0x6dc0c48a33040a) (w 0x28c2512c9f10462 0xd941dd87030d2e 0x28bc26c85bb0c9a 0x1b6c0cd8a251412))) (q (q (w 0x280a0cdc4ab13e2 0x177c32146db854a 0x12ac1cc819a944b 0x49c505826b090e) (w 0x287435186f68337 0x14dc3264a1d8a6a 0x17cc4884a318a76 0x28ee2638a2a9223)) (q (w 0x3d251ec3bd07d5 0x171c111809f0146 0x9b4133862f09a2 0x207c51886a5142e) (w 0x112c09484a1040a 0x6dc30989bd088a 0x127c1c68a14813f 0x1aa403982050112))))) (q (q (q (q (w 0x1a1434386d50d06 0x2784061803b1476 0x27c07b80f90132 0x112c0db8189029a) (w 0xee30989bd089a 0x1a6424182ad103d 0x131c0bb86910d5a 0x286426d85350376)) (q (w 0x3e404c89e1143e 0x184c4de818d01ee 0xd9432640739412 0x288a044c4830956) (w 0x6e4317409f8a6a 0x1ca061c5550147 0x1a7c352820500c6 0xec04f81270112))) (q (q (w 0x1114226844b0462 0xee30980c3137a 0x17e41de80cf1351 0x4cc09c873509b6) (w 0x27e26a832480e7 0x4e631384d10b8d 0x2782111c9090c5d 0xcc168438d8132)) (q (w 0x1a0e1cc83248c4f 0x30e2aa88a10185 0x112c51080730075 0x9ac50584410336) (w 0xec129878e8077 0x1ce00f818c8077 0x2c00a80110dd1 0x9ae2ab862c8337)))) (q (q (q (w 0x1a160a6805d0321 0x3dc07c803d0719 0x2362343c9cd031e 0x1a434346a58556) (w 0x1a1e11886851442 0xa22354c16d031d 0x1a1a144c2990e9a 0xabc0bb46878076)) (q (w 0xd842dd865309fa 0x1b3c348808906ca 0x127c4e986770cea 0x280c0a1818b1152) (w 0x1cb43c284430892 0x1e6c15285f30f26 0x62e02b805d0896 0xaac3c8818304a1))) (q (q (w 0xd842dd865309fa 0x1b3c255808906ca 0x35406b8677090e 0x32c06280f30dda) (w 0x17402b818b0166 0x1cb43c284430892 0x62e11286030f26 0x62c07c89d90321)) (q (w 0xec3cd85f3054a 0x49c34382530896 0x62e4d88a028077 0x189a343c2ab0ca1) (w 0x47c07946278276 0x1cd63ca89ee8dab 0x26c61a083451161 0xeea01dc03b11fd)))))) (q (q (q (q (q (w 0x49c01d48ff8dfa 0x273630d864e8077 0x276606a816d04a1 0x208a01dc03b0f1d) (w 0x155a4f7c341068a 0x704504c6cb0dea 0x287e38183ba942b 0xee3c582530075)) (q (w 0x144236dc0cf0db5 0x1bfa511c58b0302 0x1f7400a800b0022 0xee129803a947f) (w 0x290630187390815 0xf52521c2d90641 0x187c3234a458766 0x29261878518948f))) (q (q (w 0x1932525c2e50641 0xcac24c4a4d8aee 0x294603a8090949f 0xf9c1f4835305ed) (w 0x295630f864094a7 0x19da28bc58b0a2d 0x280650089d3145a 0xbda01dc2570075)) (q (w 0x11ec3654a578016 0x11ec3674a598906 0xecc4ea4a5b8906 0xef420a83e693ab) (w 0x297e08f80f694bb 0x6ca530c44b0951 0x1042531c2110416 0x299e06a8a6585f6)))) (q (q (q (w 0x18b2534c0c905a5 0xa941234a6b8c2a 0x13362a084cc94db 0x188a416c6131059) (w 0x61c2d04a6f8866 0xb520c3c4d9132a 0x1e40884995878a 0x131c2bc818694e3)) (q (w 0x29ce364830c830f 0x12aa341c0650d05 0x29de18f8a7586ce 0x29da53cc68f02a5) (w 0x154c26b4a77870a 0xd5417b4a7b85ba 0xc7c02c830c94fb 0xdb42554a7f864a))) (q (q (w 0xd941b084fc86db 0x1bb21b6c36d1503 0x171a541c06b00da 0x12142554a85843a) (w 0x2a1e0df8152890b 0x2a2617480bd07b5 0x1441bb84050629 0x2ae05581029517)) (q (w 0x12aa546c2770c45 0x2a460948a8f8732 0x1682549c5ed07d1 0x196c31f4a958a8e) (w 0x2a6623283e4952f 0x21ba54dc55d0c7d 0x151426b4045808a 0x15ec17f84fc90df))))) (q (q (q (q (w 0x2a7e17d850e953b 0x206a550c56b0c8d 0x57c275495f92be 0xe0c0494aa38ac2) (w 0x143c0b38510954b 0x2aa626584ea954f 0x2aae28e84cb11cd 0x26aa556c3bd0819)) (q (w 0x60c4a34aaf8556 0x14742658aa69563 0x2fc1eb4ab38bf6 0x2ade2bf864c956b) (w 0x1ee406c80df0cfd 0xdc255cc6cf0652 0x15fc17e836b86d6 0x270e26389c286e3))) (q (q (w 0xf8a55dc68b0d9d 0x104c4304abd85b2 0x2afe032897690c3 0x19124c2c0dd1309) (w 0x39c5564ac188ca 0x2b1645783d89587 0x2b1e212842b07ad 0x2b262bb82ab10a9)) (q (w 0xb34565c0bf07b1 0x94c3b64acd8592 0x132c2f34acd959a 0xc41f34acf8bd6) (w 0x2b4e2f68ad187c6 0x2b5616782c909ad 0x12fa56bc12d0975 0x12ea56cc65b0752)))) (q (q (q (w 0x1ec4184adb8706 0x2b7e1c1831e95bb 0x592570c5ff0819 0xa7c3224ae3839a) (w 0x2b9e27383ea95cb 0x268240ec5f11039 0xe842604ae98be2 0x102c1bb840c95d7)) (q (w 0x17f420a840a95db 0x2bc632b849895df 0x2bce20683770931 0x268257ac5fb0c1d) (w 0xfa257bc5e90832 0x183a57cc3e706a6 0x2bd257dc5fb0a42 0x4bc25f4af58a3a))) (q (q (w 0x101c028840a95fb 0x17f41de841515ff 0x15410b81969603 0x105c330860e9607) (w 0x15742754b058bfa 0x2c2617a84ee960f 0x2592585c04f0819 0x183a4b2c2cf0596)) (q (w 0x20dc54c85d709c6 0x15742b182f6961b 0x2c4603280f6961f 0x20c2438c5dd10e1) (w 0x17bc54d4b1380f2 0x26264c486449537 0xf9a58ac3a30975 0x157452a4b178782))))))) (q (q (q (q (q (q (w 0x2c6626584ee94ab 0x25fa440c4951101 0x2bfc169497f8bde 0xf8c2ee863e9637) (w 0x2c762f8834d06a2 0x15ca58fc1570321 0xf0c57f4b21839e 0x2c9603c80949647)) (q (w 0xa9442c4b27874e 0x2cae0a184ec9653 0x293a596c1850a59 0x293e301840b065e) (w 0x102a597c2ab04a1 0x2b8c2744b318786 0x2b8e2e785e109de 0xb34165849107e9))) (q (q (w 0x2cd632d88589667 0x140259bc60304a1 0x8dc2e34b3982da 0x2cf602983169677) (w 0x2cfe23285f107c5 0x5da49bc603126d 0x72c0b24b418d26 0xf1c07f80b08397)) (q (w 0xf1e4b287b681ff 0x1e1451082590ea5 0x2c00a86ea92cb 0x26525a1c7cd0022) (w 0x17fc204840b0626 0x11ac03c8108932b 0x2d1e0f48590968b 0x22ac2c582070b61)))) (q (q (q (w 0xec41fc4b498c8a 0x144c2ff83149697 0x10941944b4d8a22 0x18044594b4f8696) (w 0x212e20c884a9167 0x7245a8c03302c9 0x18fc2ed84eb11ce 0x2d4e32a855d10b2)) (q (w 0x13f428081df02e9 0x2d5e26587a296ab 0x99c0cf86b5050d 0x3bc255419f83c2) (w 0x197432246b58646 0x22ac5234b59853e 0x112c4864a478366 0xf040648680921b))) (q (q (w 0x11641e1888096b7 0x2fc23987ce9103 0x7c33f8b4e96bb 0x8ec318823d0c5e) (w 0x2d86141863096bf 0x2d5a2b6c56d09e1 0x6fc31a4b578a3e 0x136231ac2830476)) (q (w 0x4d44714b638a8e 0xb8426d41338266 0x2d9606e80f4826b 0x258a099c1330e4d) (w 0x151426c47278302 0x214642883f692c7 0x191a5b3c15f1215 0xd2418f4b6984fe))))) (q (q (q (q (w 0x2db635786cc96d7 0x25125b7c35505e9 0x11fc3264b7188f2 0x5e428b4b738c26) (w 0x144c1b98b4c8a2f 0x2d361bc83148a27 0x2dde3d18b758a22 0x21e233cc1270cf1)) (q (w 0x7442b84b7984fe 0x11244fd4b7b86b6 0x2df6239864293f7 0xfaa5bfc3e11555) (w 0x2cc49c4b818bba 0x2e161ba84c29707 0x224a5c3c34308a9 0x2e2604483610b7a))) (q (q (w 0xbd2393c6010e4d 0xe8c2dc4b8b8066 0x11a44c44b8d8ac6 0x17c420989a09313) (w 0xa7c43a49a1877a 0xf942fa8a04971f 0x15ca502c3e70222 0x9643964b9186b2)) (q (w 0xb3c26441338266 0x1b4616786d08993 0x2972167c2cf0da5 0xef457746d38bda) (w 0x297632e8b8e8e5b 0x2c72553c5fb154d 0x17bc52a4aef869e 0x2b3e2fd8ace94ab)))) (q (q (q (w 0x2d12561c6031585 0x14d45a74b1d825a 0x145e2918516968b 0xb9a385c45d0e15) (w 0x14d44e742e7889e 0x2d3e2f58b52939f 0xdc2061c1b70185 0x148c5a44371891e)) (q (w 0x26c61a189b09693 0x25525a7c525169d 0x113c4f749558686 0xdc61c3837093df) (w 0x2d4e22184490651 0x285a5c7c4c71159 0x2e4e09982810506 0x2b9a594c46d1651))) (q (q (w 0x190c32289110bba 0x33c1528473172b 0xfac0198a7c972f 0x219448886450bba) (w 0x17c423980cf054a 0x2e6e5bd81109733 0x54411f4b9d8c8a 0x5cc02b818c973f)) (q (w 0x187423088649743 0x2e961aa86449747 0x2e2a5d3c57711f9 0x2eae2758ba986a6) (w 0xc0c1dc80d907f1 0x2ebe20e84bc975b 0x131c5d8c30309f9 0x66e3fb819a9767)))))) (q (q (q (q (q (w 0x2ed62b282a30c89 0xfe25dbc0d907ed 0x152426b4bb98606 0x29a25ddc5c105ba) (w 0x6dc0ab4a6981a2 0x22864508970977b 0x2e461f08b9109d1 0x136c26b81bf0ab1)) (q (w 0x5400b4bbf8b82 0x2f0638f80110016 0x225a5c2cb850979 0x15341eb83db05c6) (w 0x191a5e1c1330c56 0x11ac25f4bc588da 0x77c2d14bc78746 0x16f455b4bc983ae))) (q (q (w 0x2f2e2098b3e956f 0x273a5e6c0bf0e25 0x2f3e2cf85a30376 0x1022215c42b0d99) (w 0x1932027c04f00a6 0x21425e8c6190912 0xfda5e9c0dd0922 0x217a245c0dd0916)) (q (w 0x2f560998489091e 0xfaa5ebc21f1051 0x12a25ecc5cd0bc2 0x21225edc4ab0686) (w 0x2572424c5fd0caa 0x4cc4fa495d8266 0x1d56099875493eb 0x64a44cc1331131)))) (q (q (q (w 0x4cc00141938266 0x19d609986748007 0x19fa44bc133112d 0x4cc33b467f8266) (w 0x19f6099867c8cef 0x1a8a350c1330d41 0x4cc34e46a38266 0x19ee099867a8d3b)) (q (w 0x1ee234cc1330d31 0x4cc42f47b98266 0x285e0998a1690bf 0x28e2500c1331401) (w 0x4cc4f04a398266 0xe36099838c93c3 0x2ae250ec1331439 0x4cc0cf4ab98266))) (q (q (w 0x4ce0998b5e833f 0x200a5afc0c70dcd 0x1b8a5eec57f0b06 0x1a825c3cb870d5e) (w 0x19dc37e4bdf8cfa 0x224c1b483050776 0x147c28846fd9036 0x16ca5f0c4cb02f6)) (q (w 0x40c0874be38b26 0x43e003802f0056 0x5d25f2c67d0d19 0x168a0bac69d0d26) (w 0x443834be7872e 0x2fa63f580150016 0xc7a5f5c67f0651 0xb125f6c38505fa))))) (q (q (q (q (w 0x3942054bef8256 0x2e925f8c3c50c06 0x52c11f4ba586a6 0x222e2ef888a97e7) (w 0x2fd60e881cf0221 0x21dc480c13d1201 0x1a7c36f845097ef 0x73c0e382c497f3)) (q (w 0x19341b1859e97f7 0xc4c28a4bfd8afe 0x2faa0bec5ff02fa 0x3441f54bff85b6) (w 0x3741fb4c018bf2 0x1902602c4911807 0x301e29e85430bde 0xcc42748b8b09d5))) (q (q (w 0x2f82604c5410a7a 0x119c25e4c0b8c02 0x14fc300882e981b 0x52c0c8482f8a82) (w 0x150c2f98640981f 0x15e45f34c118a7a 0x305609280f89827 0x66c475c14b11d5)) (q (w 0xcc43228c070882 0x305e29e833b066e 0x179a60cc48717d1 0x50c4ab4c1b844a) (w 0x14f40c8832512af 0x19c1cc8c1d8a82 0x308609280f6983f 0x94c1ec80bf0ef9)))) (q (q (q (w 0xe4c0c78173112e 0x19c00c8c1d0712 0x1ec429982d905ea 0xcec19b8bc10ec6) (w 0x24ea611c7cd0662 0x308c49dc4f10286 0x2f043b185410a7a 0x308e198833b066e)) (q (w 0x150429e81f71275 0xcec19b82191782 0x253435c493b8662 0xc0c51f84131586) (w 0xcdc198832105f6 0xbcc3f580670676 0x308c49d82d9183e 0x8645e0876303ee))) (q (q (w 0x1ae6198833b066e 0x35449dc0bf01e9 0x63c0b68251183f 0x17d43be87cd00ce) (w 0x1ae42e485d10bee 0xcc40fb82191782 0x1d8c15b833b066e 0x308e2bc8bd28d73)) (q (w 0x1932609cc1317d1 0x15e4612c613090e 0x30a614f8c06984f 0x5cc3be82391785) (w 0x1a449f85f70322 0x1104318852f1812 0xe0c23c8363097e 0x184c4b385a30c9a))))))))) (q (q (q (q (q (q (q (q (w 0x13d43d885330af2 0x1f343b1880b0fee 0xae460388131826 0xcdc19881f7057e) (w 0x1fdc35c880b0676 0x14bc5c84bc38582 0x11e41c184c1097e 0x69c098864d0b46)) (q (w 0x184c40585f50a82 0x309c5f444c19026 0x15e461488130982 0xcdc19881f71786) (w 0x69c10d84f50676 0x1fdc35c880b035a 0x153c42f421b8582 0x86e12d821a8583))) (q (q (w 0x305a260c0690ec5 0x30443e6877d017e 0x1df235cc53d1582 0x2f0e0a58b9184a6) (w 0x7dc0a584c10321 0x9645c8821b0ec6 0xef430185e68437 0x894260c5410a86)) (q (w 0x49436a4c078bf2 0x304e09884c29813 0x1c7a60bc2fb10ed 0xc8c3b180650426) (w 0x24fc3b14c2b919e 0x14440b6817b185b 0x15040fb8c2f8c02 0x30c629f821b1002)))) (q (q (q (w 0x30be2a0853f185d 0x3072619c069130d 0xbec2014c3580d2 0x180428c840384a2) (w 0x5b40ca8c2c986f 0x307c3e6419583ee 0x17dc2fa82510efa 0x50c16c84f10ba2)) (q (w 0x14c403481910642 0x146417d853d03ee 0x20043008541032a 0x96c29f82b70436) (w 0x2f0c0c842b78ec6 0xadc28d819b00d2 0x86c40081f70ec6 0x30c419883370676))) (q (q (w 0x202c1cd8c2a856f 0xadc10982151782 0x30c40ca851905f6 0x14fc19883370676) (w 0x86c40086010a82 0x6444ab8320832b 0x150429e853100d2 0x20e401d42138ec6)) (q (w 0x197c3238be90882 0xcec19b83310a86 0xa24608421b8a7a 0x13a20d6c813035a) (w 0x69c144c4eb16a2 0x14c215bc5410a7a 0x6543ca4839899e 0x255e23384be832b))))) (q (q (q (q (w 0xc525a8c0cb05a5 0xef45e54bc1882e 0x17c41de8ad09787 0x3540794bcb88ca) (w 0x30ae05f89b69823 0x2cba616c23907b5 0x7c0a94c3181aa 0x6f40e084d89873)) (q (w 0x87c11088989877 0x30fe2fa84ea987b 0x18b24afc30312bd 0x232620c615088e) (w 0x14c5854c4380ea 0x15f62be885e80a7 0xfea585c25b0f29 0x1ad61cb83030d6a))) (q (q (w 0x2d565aa867d0d29 0x129a622c1430481 0x312623f8c47872e 0x25124f6c30313d9) (w 0x99c42f4c4b890e 0x43e0878168989b 0x5a62a5854910bd 0x254c05982d912e9)) (q (w 0x52c2a3823f1182 0x313e026831692eb 0x2d8e263814b16c5 0x2e42628c2e107b1) (w 0x180428c816d117e 0x1d8c03488cf05f6 0x150428d85230fee 0x16d41c185b10f2a)))) (q (q (q (w 0x65429e880b0a7e 0x30740dd855698a7 0x1f3434f85f50dde 0x18bc222844b068e) (w 0x1a94162827f107a 0x30a440986130256 0x233c267832505fe 0x9643b1852d00d2)) (q (w 0xcdc19887eb0756 0x1e5458587b10a66 0x14fc2da83830b62 0x20040ca853d1016) (w 0xf4c379826a8d4b 0x307407c8a0103fa 0x1fdc29385f70ec6 0x301c3e682e105b6))) (q (q (w 0xc9418187dd024a 0x1ec40d686130646 0x1c7c03283830b62 0x14f429f85b50752) (w 0x592135c80b032a 0x13c41f48c07805e 0x69c2fa8413077a 0x305260ec5410a7a)) (q (w 0x14b460e87cd017e 0xc0c16c87dd04b2 0x9ac3be8323064a 0x1a941d4871f00ca) (w 0x16d41c18c531002 0x65429e853f0b62 0x9ae585880b0f2a 0x296c3678445094d)))))) (q (q (q (q (q (w 0x283a352c7b10a66 0x18043b1850f00d2 0x20be2a0853f105e 0x135433b80b50481) (w 0x5c43528b9305ca 0x22fc16e8a2f0322 0xc943d885330296 0x233c17f830700d2)) (q (w 0xbc15e81108d4b 0x17d40b2847700ea 0x1a943fb82b709da 0xcec0d3877d0256) (w 0x1a419282d9010a 0xcdc1d582590ec6 0xe0c41788010662 0x14f429f81950b66))) (q (q (w 0x199c3f5865d1026 0x1e54129880b0f2a 0x136c54384d6856f 0xa0414188988663) (w 0x8fc11d8019016a 0x69c0a18165031a 0x1df43b187b10a66 0xcde05a8bea834f)) (q (w 0x2ad21d5c5f50981 0x17141d587cd0896 0x225c1eb4477843a 0x2fc16d82e30983) (w 0x13c42fa87cd0896 0xb643ee8477034e 0xc94183830305fe 0x150429e8533119e)))) (q (q (q (w 0x1df43b180690f62 0x11144ae864c834f 0x193223bc613093e 0x1bd433d8a590b0a) (w 0x11dc31685570dde 0x1ec429982810506 0x24c408144778c26 0x1f742fa810b0c06)) (q (w 0x3e455c87cd0166 0x1294222844b1246 0x11dc41e8441093e 0xaf40d3838f070a) (w 0xcec0d885430586 0x1a43d885410a66 0x1974409877d0ec6 0x133c40586670fd6))) (q (q (w 0x96458584f50a5a 0x6c610f823a834f 0xc3219dcb93142e 0x296c01f84778d8e) (w 0x22407b82dd08fe 0x4a43418a91119e 0x26f4061833b0732 0x146c3fb814b0322)) (q (w 0x14cc3be81a71002 0x197440986130f62 0x1d8c03486670fd6 0x202c3ca82b704b2) (w 0x19320d3c79504a6 0x9aa15bc4830b06 0x841c641a7834e 0x2fc17089b684d7))))) (q (q (q (q (w 0x1a960618bde8677 0x202e17084471489 0x2a1e1db848907e9 0x19ec3774b938606) (w 0x286e50d839c97d7 0x30760a580bf0481 0x30a60a682e909b5 0x26760b9830b1339)) (q (w 0x1b3c07980a10ced 0x28b44e480bf110a 0x12b2516c7b10a66 0x314e1c78325068e) (w 0x1ae2532c60314c9 0x30ba35cc65f053e 0x2c2c0d385951072 0x166c298882e9073))) (q (q (w 0x184c26785950c9a 0x1fac3ca86b91026 0x69c3b188391616 0x14cc4fb8bf8905f) (w 0x23045c84c2f8f62 0x10945fe8c2f068e 0x204c30985470c5a 0x69c3f587950d72)) (q (w 0x217c1338854985f 0x109461789550b36 0x20e40fd81ff105e 0x2ff44b887b10a66) (w 0x204c30985470c5a 0x69c3f587950d72 0x61c400482f8ec6 0x1ae44098547105e)))) (q (q (q (w 0x1d8c0d387eb0f2a 0x20e6156885e905f 0x30be3d88533088e 0x18c262ac5f51869) (w 0x1604617c613185e 0x10b262bc1a70afe 0x18ac42f83b30226 0x31543e68c5704ce)) (q (w 0x14cc2d2854f0a9a 0x15fc2c0881f0f62 0x31660d386130c9a 0x111c42f81bd13cd) (w 0x316e1a187b10a66 0x84c348804102ed 0x50c0de84eb0d32 0x17d449f80690322))) (q (q (w 0x18bc1338c5b0f9a 0x15fc62c85970c5a 0x14cc40f864d0b02 0x184c2ca85410a7a) (w 0x1fac3ca86b91026 0x1fdc3b181a71616 0x3c40c84c59905e 0x217c1408bd698bb)) (q (w 0x17dc3be80bf158e 0x16042bf87cd186a 0x168c62a854f0a9a 0x69c3d885330b4a) (w 0x165c08d885498bf 0x1ae440986130c5e 0x31860d387eb0f2a 0x8407880bf163d))))))) (q (q (q (q (q (q (w 0x19ec5228ac70d12 0x2c7e3d8853310be 0x17402b80f10981 0x18ac58f81dd031e) (w 0x192c13385a10a9e 0x13060d387b10a66 0x46458fc06901e9 0x13242e383cf18c7)) (q (w 0x109462d86cb04d2 0x21542c085970c5a 0x14cc4f78c610982 0x317c1b186130f62) (w 0x1e5435c88130fee 0x1462260c1a70fd6 0x84c17d8c5f8c02 0x5b40c8814309d6))) (q (q (w 0x1f342fa893f00d2 0x14fc4008c590982 0x2c2c2ca85410a7a 0x20bc3fb8763034e) (w 0x251408d882c8427 0x204c30982130983 0x69c3f587950d72 0x113c62642138ec6)) (q (w 0x1664316862f088e 0x14cc40f864d0afe 0x215262cc6130f62 0x10942cc885f055a) (w 0x1ec4299883d0c5e 0x306a630cc590c26 0xebc2fb87dd0bfe 0xa042e3877d1356)))) (q (q (q (w 0x1b2c42f84c904d2 0x21542cc862d084a 0x14cc2a18c610236 0x1fdc30987b10a82) (w 0x7ec0ff8c591002 0x1fac3ca86b91026 0xd9c4674c1b834e 0x1534227862c98c3)) (q (w 0x31646308c1b18cb 0x1e5435c88130c26 0x69c0ff81fb0fd6 0x6340b68c5e9837) (w 0xbec16c84f10286 0x17d403488cf064a 0x14fc4008c1b0f9a 0x14fe3fb85410a7a))) (q (q (w 0x14fa2a0c42517f1 0x1ae440986130982 0x84c41787eb0f2a 0x1932260c1a70ec6) (w 0x13042cd88550236 0x1ae440986130426 0x1d8c0d387eb0f2a 0x193462b881e8427)) (q (w 0x130635c88130c26 0x13041338a010d39 0x207c3d885330a9e 0x204c309864d0b02) (w 0x316a260c1a70d72 0x18b431785a504ce 0x1534260453f834e 0x19342c0857f0a7e))))) (q (q (q (q (w 0x1ae44098613103e 0x280436744c1834e 0x1ac405f82848a7f 0x14cc42f867b158e) (w 0x123429f48018f62 0x1e5426087b10a66 0x15fc2d1482f8fd6 0x31944174c1b86c6)) (q (w 0x204c30984c11836 0x69c3f587950d72 0x165c62a87f68983 0xe32417c1a70a8e) (w 0x64401e801f0472 0x24fc03480f701f2 0x1ec4326882f0c5e 0x1e5435c88130c26))) (q (q (w 0x150262ac7cd0ec6 0x217a2a0c7b10a66 0x1ec42998c57891a 0x316c0ee893e98b7) (w 0x21542a0883d04ce 0x204c2a7854d105e 0x306c3e687950d72 0x1fac10984c118aa)) (q (w 0x2fe22a0c1a70ec6 0x18b42d284250686 0x130462a8c1b0a82 0x204c30987b10a66) (w 0x69c3f587950d72 0x2002260c2130ec6 0x21542498c2f04ce 0x7ec62c85990a9a)))) (q (q (q (w 0x1e5435c881303fe 0x113c29f4541834e 0x15045fe862d084a 0x184c3d8853318b2) (w 0x7fc0fd86b91026 0x15063f58795034e 0x14cc41e84251071 0x15340ff81fb0f62)) (q (w 0x13042cc864d10aa 0x1e5435c88130c26 0x153e0d387630fd6 0x14cc2a7826718ad) (w 0x15340ff81fb0f62 0x166442a86130c9a 0x1e5435c88130982 0x31843b181a70fd6))) (q (q (w 0x184c2cc859d0c9a 0x1fac3ca86b91026 0x153e3b184c1034e 0x8d6389823512e9) (w 0x1fdc3688a850755 0x122c3ee8413046a 0x1a743168427050a 0x18bc133867b0d62)) (q (w 0x1e5435c88130c26 0x8d62998763034e 0xd1c142c0690649 0x1a8411a86cb0757) (w 0x251432682670b36 0x7ec3d88533103e 0x18bc3168bfd03fe 0x1e5435c88130c26)))))) (q (q (q (q (q (w 0x2fe211ac763034e 0xa123eec7b10a66 0x10943ee83470686 0x153c5fe862d046a) (w 0x84c26085410f9a 0x1e5435c88130c26 0x84e3f581a70ec6 0x217c2f98bd70ef9)) (q (w 0x129c22084430c8e 0x14cc2a185810b2e 0x15242a587b10a7a 0x135462e4235834e) (w 0x12942de83d507ae 0x8d2260c5a30c9a 0xa7c0d384c10afe 0x2f5c42f42358f2a))) (q (q (w 0x168c01d85810efa 0x128c23d848308fe 0x133c2a58549046a 0x8d60d387b10a66) (w 0x30d22a0cc47034d 0x191c22085410946 0xa7c11a87f70bde 0x8d63ca853d0a86)) (q (w 0x14fa2a7c1dd031d 0x1ec429984ab0716 0x1ae60d385491392 0x11fc01d8c1d0ef9) (w 0x191a3eec4cf0d72 0xa7c42b47eb853e 0x1fdc2f783970a86 0x204c0d382350fba)))) (q (q (q (w 0x67c4fa42358f2a 0x14cc26085810b2e 0x8d40e081a70f62 0x1df405f88ea833f) (w 0x67c250847f0076 0x15c516419f899e 0x1df405f814b01f2 0x1ae4241847f0076)) (q (w 0x69c2678549033e 0x273c1ca8c34833f 0x11042a0847b0906 0x67c3fb85ef0c8e) (w 0x150c11a827f0382 0x204c0d387b10a7a 0x8d60938212833f 0x27343be826717ad))) (q (q (w 0x120c23f885f0076 0x13063d8853308f6 0x8d610982350955 0x69c26785490981) (w 0xf6c05f8b908983 0xd2c25644a18942 0x13045e783490942 0x1e5411a847b0906)) (q (w 0x7ec0ff85990b3a 0x1d8c10987b1033e 0xa7c40e419f834e 0x8d629e85430f2a) (w 0x67e0cf87cd1026 0x17cc10d80eb1041 0x2f343be81ad0076 0x204c3ca829f099e))))) (q (q (q (q (w 0x86e4e4853e835b 0x217a250c8e1034d 0x166c32686190c36 0x1ec429983950716) (w 0xa7c2f786468983 0x129c0d684410fee 0x14f42a184c10956 0x1e540ff81fb1026)) (q (w 0x6b624381a70942 0x204c0d682350f99 0x67e3b18213033e 0x6b622584870a81) (w 0x69c3268599105d 0x6b43e684870c26 0xb14095871e835b 0x217c0de8795127a))) (q (q (w 0x207c14d82ab04ce 0x19a40ca87b10a66 0x2ff42ca849d0c4a 0x18bc13f844d088a) (w 0x184c0d381ad0c5a 0x84c0cf84871616 0x109431641958ec6 0x37c33f419f8c2a)) (q (w 0xa0431741a781b2 0x84e42f81ad8c2e 0x6563ca82590329 0x217a11ac5810d39) (w 0x14418a44a18372 0x14ce30989448983 0x114a29ec44910bd 0x19da2a0c6af0dc6)))) (q (q (q (w 0xd1c2a04543860a 0x166622484ac8a93 0x153431683430b3d 0x197c2368ae48c2f) (w 0x1c7e06688348d73 0x31223b1c3a90b69 0x16ec27f477d8882 0x1ec62bc89450f2b)) (q (w 0x1f3633d86b1050d 0x1f760ee81e109fd 0x21323fbc1d710bd 0x112c41e480185c2) (w 0x208606086769027 0x20be02b80df01e9 0x69c33f830b07f1 0x20d62128a4487f3))) (q (q (w 0x213a214c4290b8d 0x18c241cc36706d2 0x75c0bb484d8c2a 0x1cd242bc18d0322) (w 0x2eba470c45b08d6 0x23ae097865f08da 0x25d632386110c99 0x14524e7c65b1651)) (q (w 0x167c40449f58ba6 0x6345de818e945b 0x2a163158240948b 0x942585c11901e9) (w 0xb142e9886703d6 0x6542f7865f0c86 0x2ca65a0869c83d7 0x1ca5a0c1830a29)))))))) (q (q (q (q (q (q (q (w 0x14e42e340738036 0x1a4442b4b918a76 0xd841b4859e975f 0x14d445d8810977b) (w 0x27f630d89fc979b 0x28925e7c1bb0321 0x1942512c1eb0bde 0x132260ec61b04ce)) (q (w 0x7ec34e4c2f8d96 0x111c3674c3583fe 0x11b43c64c47889e 0x6c614081b098ab) (w 0xc0c194869702ed 0x16fc316469785fa 0x9fc622894098af 0x1e324a0c55d10b2))) (q (q (w 0x2d62622c65b0cba 0xac0e54c598aba 0x72e5b4823c8057 0x13a25b4c2210cfd) (w 0x15ac0b24c5b8a36 0x316e2658c5a98bb 0x1de4324877f0bde 0x6540d94c5f8eee)) (q (w 0x227e0ca889e8367 0x226a455c1951155 0x65414a489b832a 0x7960ca81e4852b) (w 0x2a4d1c1951345 0x654433400b832a 0x83e0ca820e90cf 0x52008c1950021)))) (q (q (q (w 0x65452b4015832a 0x298e0ca8a6294af 0x291a5a4c1951691 0x6545fb4a47832a) (w 0x6560ca890097ef 0x1c22480c1c10aad 0x77442a4c618016 0x19ec4eb4c6583be)) (q (w 0x319e14f8b9c93af 0x54630c01118c1 0x5642b084ea98d3 0x1b9a636c52718d7) (w 0x8ea637c00b002a 0x147c58c4c718b7e 0x31ce63886309633 0x2c6263ac4c709b5))) (q (q (w 0x6ca58cc5f702b6 0x55263bc207041a 0x2d5c3c84c798d12 0x31f612c876a98f7) (w 0x10b263fc1c90c89 0x44637442d8c2a 0x320615881b298df 0x3202641c0a50e11)) (q (w 0xb8c5ff4c818566 0x2dc05e867e97ff 0x321e2c0864e990b 0x2f82644c3430649) (w 0x2f863008b5712b6 0x322e32d839f097d 0x3236333865b0f35 0x2b2a647c5810b41))))) (q (q (q (q (w 0xd0c18f43b18762 0x14ec248864c9597 0x2dd428a4c918a6e 0x324e4ad851096eb) (w 0x78464ac1c113ad 0x326632b897a992f 0x1c8a0acc1591215 0x162c2884c9b80ca)) (q (w 0x327e07e81b2993b 0x16d2650c3a90985 0x196c54d4ca38b1a 0x25ae2bc896a994b) (w 0x329e2ae852709d5 0xbd2654c56b0365 0x24244904cab86a6 0x32b623c881a9213))) (q (q (w 0x32be2778b6f09d5 0x2a7e2bb8a9f0641 0x2dba647c9bd191d 0x2dbe27784eb0062) (w 0x52160c54d0581 0x2642658c45b08d6 0xa7c3b54cb383ee 0x32de17a889a996b)) (q (w 0x318622d8cb118c1 0x32e622c846918d1 0x26da65dc57710ed 0x17542774cbd8046) (w 0x111c42f45d58b92 0x134c1ec4cbf889e 0x33061bd876e89a7 0x2fae2ad861b17d5)))) (q (q (q (w 0x3ca661c3a30985 0xbec65d4cc5824e 0x197c23f87ee9977 0x15241eb4cc78f32) (w 0x6f43e6454987b2 0xe442a04cc984ce 0x332e45586428a83 0x329e09d8ca70e91)) (q (w 0x12fa666ca4d154d 0x3312667c37706e6 0x1a4c61a4cd181ba 0x2ffa669c8570322) (w 0x17a464c4bff8592 0x2de43894c99853e 0x7340874b798482 0x43e48886450c3e))) (q (q (w 0x25ea488c1ed1191 0x3174277497b853e 0x2c1a62ec5ef09d2 0x29545314b078bde) (w 0x1164234873494ab 0x335e230864299ab 0x288a66cc5650365 0x18043238a470bb6)) (q (w 0x172c080843e948f 0x70c2dc4cdb8b9e 0x132c5d58aaa8387 0x70c2754bab8a4a) (w 0x5b465d41c38512 0x187c51181b29977 0x21e426b4cdd8bb6 0x2e945c548798882)))))) (q (q (q (q (q (w 0x25fc2ed88e709d6 0x14942ae86550bd2 0x337e30e8c6e92ff 0x3332554c51b1551) (w 0x32a2666c5db0c22 0x11d431f4ca98c3e 0x176c1444ce18ad2 0x15c07b4ce38c7e)) (q (w 0x33961a887aa80af 0x1912673c12d0125 0x32a645586431952 0x3172672cce50c7d) (w 0x31fc4854c5d85ea 0x5844854c7f8ad6 0x33a62368ca89217 0x63a2bdc57b0af9))) (q (q (w 0x10e4081457d82e2 0x2bc21d83c899d7 0x2be11588b304fa 0x2f2a13ec05b031d) (w 0x17ac57a48b38826 0x2e5e2fb8b9695eb 0x329a5c6c65b1719 0x18045114bcb8282)) (q (w 0x329e2f78ce09447 0x287244bc2cd112d 0xedc2454a1d8376 0x317e3128c5e8917) (w 0x33a2654c5ef1951 0x14d41604ce18bde 0x5a629a81688583 0x1a5a2bdc5370af5)))) (q (q (q (w 0x2e5c5cc4697860a 0x2e662f78bca972f 0x336234bc2cb0d2d 0x2f2e32186450c3e) (w 0x177c12848ab9156 0x7042d04cd98ba6 0x33b60a4823e99d3 0x2702677c61910bd)) (q (w 0x2e8c08749c1854a 0x43e152846d10ca 0x2e6c08889111789 0x196c152846d0be6) (w 0x5a426b410f821e 0x2f1605f877a9223 0xbd2678c65515f5 0x7241444cf3869a))) (q (q (w 0x194a67ac4cb1552 0x178c2bb82510556 0xbec06a851510ee 0x11fc300889307ee) (w 0x258623c896099ef 0x2e642ae846d1691 0x6ca5a4c65b0b2a 0x27762f982a513ba)) (q (w 0x2e662ed85cd0c85 0x1d3a67cc1f317c1 0x87c50e4cfb80d2 0x2de60a58b78943b) (w 0xfda67ec221047d 0x195c4254cff81be 0x1fec3e387e51a03 0x2d3c5bf841a9a07))))) (q (q (q (q (w 0x2eaa5bfccf10aba 0x15745a78b7f1096 0x2d3e28e85fb0caa 0x2dfe06383c110d5) (w 0x1e5a5d5c25b0f19 0x11cc5724d0584b6 0x341e2c585b695cb 0xbcc469802f07c9)) (q (w 0xb1410488669a13 0x1baa433c2b30413 0x4c004800f08e6 0x22ac10582c49a17) (w 0x2e242554d0d853e 0x334c10f823e9a1f 0x344e0c081b29a23 0x25d435881e10cf5))) (q (q (w 0x152c60e828710fe 0x1c4c120823f0a8a 0x215a2a5c6250296 0x33408846b18292) (w 0x37458f4d1580ea 0x1d5a68bc751163f 0x24a68cc985163e 0x2c7c3ad4d1b86ea)) (q (w 0xaac1044cd199a2 0x1c341fb829f104a 0x37407981250922 0x11942f88b1f0e52) (w 0x346466883fd0cbe 0x18045bb43fd9a2e 0x5744694b1f82f6 0x13cc2014b778996)))) (q (q (q (w 0x1934155857710ee 0x11fc67b85bd104a 0xb4c3d144038c02 0x33e460547a385ae) (w 0x15dc60b83fa99a3 0x5ec06e8bd30922 0x2eec55c4c1787fa 0x124407a83f700be)) (q (w 0x1e141b880dd0916 0x1e3c29187970f26 0xb944314cf78a3e 0x1b3a431c151173e) (w 0xfdc3dc83b71776 0x345e23f837119f3 0x305a68cc34d05ed 0x230a60bc3fd19ee))) (q (q (w 0x96460b4cf7824e 0x87c11e43fd87fa 0x34760638708982f 0x338a649cc93128d) (w 0x11cc6654ce398fe 0x163c28c4ccb8be2 0x4f40bc88aa9a3f 0x3c63b8b8c9a43)) (q (w 0xfac2c4831514ae 0x187c30e85110a2a 0x17c42e985db0bba 0xc5252bc52308ca) (w 0x145428883790022 0x18741f5819505da 0x17c42e985dd0c3e 0x1eba63bc51f0996))))))) (q (q (q (q (q (q (w 0x293461b47af88e6 0x1a1c2ed85df0c22 0x24cc28c46878c22 0x2f4c1fd857705f6) (w 0x3740c285d30bb6 0xfac1d783f6949b 0x293431f87ab06aa 0x133c06e84650be2)) (q (w 0x15dc42947ab8166 0x214e5ab8c0b05f6 0x2b9a526c46518ed 0x1140088197077e) (w 0x2f8458f837903d2 0x132c3008b571816 0x329c14981950a3e 0x31fc52686430c7e))) (q (q (w 0x1eac3c784cb0a3e 0x17c41fe80b307de 0xbec5fb47ab88ca 0x3745e983fb0aee) (w 0x295c32182a70526 0xfbc29184650be2 0x11943d58d211692 0xa4e2f883fd0166)) (q (w 0x1eae1f7841f0f5d 0xa4e24882930f19 0x1f41d0828518dd 0x15ac25f81110706) (w 0x1e1a3d7c4651582 0x4b456c47878296 0x4400a82d0949b 0x295e17982ed067a)))) (q (q (q (w 0x98a56cc1811155 0xa4e4c287890526 0x5ec201851f0f55 0x5ec20147ab893a) (w 0x2cc3d58ae78a46 0x2b62149c29307fa 0xa4c13147ab827a 0xfd2149c9850f12)) (q (w 0x23fa56cc2cb059a 0xfec42887b906d2 0x214c67c878e91ff 0x2b643cb80dd06e2) (w 0xff42488a310176 0x214e1498c4504c6 0x98c24e8ae70cdd 0x30ca149c29310a6))) (q (q (w 0xedc36783eb0722 0x214e1fb87b9075e 0x1ebc1bb837d0a1d 0x2e7452b82f309c6) (w 0xb645d2841f025e 0x177430e83eb10d6 0x11cc57286431732 0x9642f883ef053e)) (q (w 0xa4c1fe80b30c02 0x2b9e33a8bae8f5f 0x190c5a4c4910d0d 0x17c414f84730f56) (w 0x3da3d7c2930f5e 0x10745c24baf8246 0x44421c835b1686 0x4bc35c88eb0216))))) (q (q (q (q (w 0x33da475c29f08da 0x78437e4bf788fe 0x16ec2e0864d0ca2 0x151441f814b09b2) (w 0x11fc4c2879d0c4a 0x2d6422086788dfb 0x1d5c5fb87cf0dfa 0x1ebc47587c504b2)) (q (w 0x2ec059898507de 0x19e614983fd016a 0x2fd44138c810411 0x214a37ec29f0222) (w 0x3742488bd30afe 0x17c423982590eb6 0x1f143d287e90fda 0xff405d80b3130a))) (q (q (w 0xa4c33c865d0cbe 0x209e07883248f5f 0x107c43583af1805 0x197c059847f07de) (w 0x2fd635d82ea91d7 0xa140c98d17068e 0xe5c624830501d6 0x2d405d88d11186)) (q (w 0x1d5c601c47f1462 0x23ac3ce87cf04b2 0x19741fe89850f5e 0x24e2149c2930cf2) (w 0x19e603489b3083e 0x1daa02bc0df00ad 0x1bf45c047af8526 0x197c09786b90c86)))) (q (q (q (w 0x1dd237ec473053e 0x9643a786fd0cf2 0x2cc1f7877f08e6 0x2174395877107fa) (w 0x23ae3d78293130a 0x21441fb81e11049 0x2cc37e48ff91fe 0x217439587710dfb)) (q (w 0x1eac3434939930a 0x11fc14f84730c86 0x23ac32e89390eea 0xa4c3b8885d0f5e) (w 0x974149c3fd130a 0x106457a87b28d0f 0xff4059878d0cae 0xb6443747af8526))) (q (q (w 0x33742628bd90c7e 0x22ac68181a11446 0x106439e8b4f08e6 0x1ebc67886550a42) (w 0x1814059898507de 0xff414985fb0bd2 0x11cc42947af8d0e 0x2ec05987510f2e)) (q (w 0x21441b482cb1462 0x3742f4847f07f6 0x1ebc343829307fa 0x4f40c08cca8597) (w 0x148423f8403199a 0xa4c3d782cb0caa 0x261446e829304b6 0x240c14942cb8526)))))) (q (q (q (q (q (w 0xedc1fb42938596 0x154411a42cb8912 0x30d41c885a50b46 0x38c3dc42358d9e) (w 0x15143c340e38cee 0xff654d863f0fca 0x2de43a380b31351 0x2e0c12045518be2)) (q (w 0x1a8c50f46878e8e 0x1ebe17b8b3e8f0f 0x28ba428c5ef1551 0x146c67a48eb8296) (w 0x17041fa49398aba 0x2b4c53e83e29353 0x2df250fc5f10c7e 0x285a5a7c5f1053e))) (q (q (w 0x181c50f4b7d83ae 0x2a6a303c5d30bae 0x16241f08a570c3a 0x33c42ae8ab31556) (w 0x23ac3f343e18be2 0x23ae3ba875b0fca 0x17c42a885dd07f9 0x230616c88c087fb)) (q (w 0x287e2ee854507d6 0xff413f86430c8a 0xff62f88b790166 0x4bc45582b31a19) (w 0x2ace39484650be2 0x17742e18963152d 0x11942f88551111e 0x287c32145518296)))) (q (q (q (w 0x2cc2a8827f1582 0x154623285f116f2 0x3204531812f0589 0x2b0432185650c3e) (w 0x17c42a88741053e 0x2e9c467496388ca 0x14b43bc87b51766 0xf8a50fc7770e9e)) (q (w 0x15745724a978bba 0xfac05989409707 0xdf42da4ba78be2 0xfaa5ecc39f1916) (w 0x328a603c4f1180e 0xa3614689a314c6 0x2f2a41bc107106d 0x11bc5f44bcb9346))) (q (q (w 0x180428b445d88ba 0xfec3c882fb1156 0x1eba28bc0dd123a 0x1ebe23285f115a2) (w 0x17c439784910a2d 0x4bc633451788ca 0x30ce3fc8b790166 0x3d409180d503d5)) (q (w 0x1d2464086fd01f2 0x1a42ef8ac10ad6 0x1d9423285f10c86 0x17743d741eb853e) (w 0x2b043218563186b 0x30de23285f1053e 0x339415dc2bb0985 0xaec5d24c678c86))))) (q (q (q (q (w 0x17743d783e315de 0x11942f88c3718ce 0x1ebe2ee8b3e8577 0x1e3a61bc3af1035) (w 0x30d2633c4190576 0x11942f88ce515de 0x30d62e98d0095df 0x11942f88b0d15ed)) (q (w 0x138c3d74af78832 0x11942f88ac10c86 0x4419e82d489c7 0x2dfc38f85dd194e) (w 0x1ebe2328a57167e 0x17c432184e31869 0x2832271c41908ca 0x223c51782dd1876))) (q (q (w 0x2c36263814b171e 0x2c324eecbb513b9 0x2ecc2e283b70b06 0xa4c3af4b3f9036) (w 0x30d61498790976b 0x247411888d71769 0xca45b48b0c976b 0x2cfc1a482e50912)) (q (w 0x1f9c4758b8f133a 0xff422e829306be 0x2ed43d287e90eb6 0xff611885950c4a) (w 0xaac22eccd9169d 0x206c0b680d5104a 0x23ae23f895f12f2 0x1e3c47582930fe5)))) (q (q (q (w 0xff611883fd0fca 0x1c3c10c8293143d 0x18145cb876b1522 0x1dd2475c3fd08fe) (w 0x23ac1fe899d972e 0x257c4ec897887fb 0x8c449c8ae50f22 0x174c2ae888b0be2)) (q (w 0x184432882ab10b2 0x2b7a445c47f1536 0x298c16c85b50f6a 0xa7449c872b180e) (w 0x21642ae85f10532 0x2a6c30f85dd0bb6 0x1ed4152876a8f6b 0x184432685771116))) (q (q (w 0x11cc23f8a9b10b2 0xa7414c82888f6b 0x157454d88590bb6 0x1ed63da83fc8533) (w 0x1ed43c68b8307f9 0x1ed65fd857087fb 0x98a445c2a51969 0xa7c30282638462)) (q (w 0x16f440d48eb9116 0x20ec3b2495f928a 0x107c4ef89289077 0x110432185dd0c0a) (w 0x11fc2f883ef0952 0x20ee1fe88eb1076 0x23ae2f88a970c85 0x2e5241dc1271075)))))))))) (q (q (q (q (q (w 0xa7c3c649798be2 0x12444a249d99076 0x190c30882930fce 0xff441d87ed0be2) (w 0xff62398b9713b2 0x2e6c0f688c91039 0x7b606782c30222 0xa7c611875f0526)) (q (w 0x1d4432e876508e6 0xb0e24e83fd0be2 0x3863dc80e101c5 0x12ac5c4848b13c5) (w 0x2614071cbdb0952 0x18943df879308fe 0x12741fe865d0b2a 0x1740d347b9824e))) (q (q (w 0x17602e89228f7f 0x270241dc3091089 0x284426e48c9819e 0x2ae4172814d0d0a) (w 0x17c4464414d95b2 0x2f7441d42e588e6 0x1c8417282931006 0x20ee68781230252)) (q (w 0x52c5c78349145d 0xb94149877f1006 0x2f6c09181290e42 0x22e2172c7b90586) (w 0x28bc27d85c7143a 0x1dfc401814b098e 0x224c0f082530526 0xedc30c89bb17a2)))) (q (q (q (w 0x189441d82e5029a 0x5363dc8a310586 0xa7c23985f103d9 0x18944f18c4883db) (w 0x5345188ad9130a 0x186c33d86de85cb 0x193422a81fb03fe 0xe2c2bf84a70b46)) (q (w 0xb0c4c2862505ca 0x152a172c14d1462 0x1f04239829f1806 0x2b642f889850526) (w 0x5340f68bd11462 0x12741fe82c30f72 0xe541d584a68693 0xb0c0a6834905ca))) (q (q (w 0x12741fe86050cde 0x308c3f9414d8f72 0x1fe43c781ed0526 0x12741fe87b9029a) (w 0xa940c5414d88fe 0x62e23985f1019e 0x1d7c161c2530525 0xd262bb85b285cb)) (q (w 0xe2e32681e10775 0x13c427684cb0a5d 0x64416c85450286 0x804033898d0b4a) (w 0x27f40708234872b 0x11560c986ba8757 0xc0c1d78abd0641 0xb0c401454b9036))))) (q (w 0x11fc03484730a96 0x181420f85f10eca 0x12741fe865d07de 0x24bc35a82e48587) (w 0x2e587de 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(21,98967322140813),(29,1026920227353051177),(34,9076843046387410083975),(37,13825794191),(39,999917878961823879),(41,9076770979996205637767),(43,47831507533831),(46,29139809861637),(57,22542538678277),(68,67076719501344),(79,490947890089598984),(81,563017030878765101),(85,119859250946199),(87,5071206585475893846513996392792251),(97,68726255132717),(112,1787980734951604228),(113,307041169856085832347131854880),(127,986386184996552851),(135,76472970819332340091977876),(153,170161456337575601869779096912309474443270),(154,55531914567716),(155,1801471740275482642),(156,37782953708079925550268453),(166,76472970765281994583318615),(169,10773132750418941878276),(170,10773348923201055662084),(171,10773348927599370608644),(172,9335097462319832473769),(178,810742502202318980),(179,1121523314164293729),(180,279807395833728110513388732462),(181,1026919682631049348),(186,32038674249289998237229062),(187,1324114368627269638),(190,8560329705974398263431),(195,508966138433806377),(197,9335079439122210029728),(201,1751936540138848260),(202,1040433780048076967),(205,1026940575633997924),(207,68726725271643),(211,1842020080779714564),(214,68726724976693),(216,68723436593188),(217,102266259734690),(225,42540245369819033059736523455644205224),(226,46732801212424),(229,626473226745202411854532853780),(241,16913473660),(242,105015844151461),(245,5192923328738704830040131843194992),(246,636377653606240179800017117352),(260,42540427918928269018182463084981125265),(263,869296994543485073),(265,20771378196846996932004104412875571244),(269,262472607915924088123531010080),(273,563009333827764284),(282,980482667179540401472563265577),(305,136352328122421),(309,25389988159855548839403526),(311,68727060865116),(313,9298023808193998979227),(316,9076897086833086128283),(317,563017031214342189),(318,26391030841351),(322,5369266217),(324,604186074354943536044875022504),(326,5192923329041194462796328870584482),(329,139103724535895),(330,106115557081250),(332,5192923329948073403046525343899816),(333,67077793366063),(340,9003056068993060806820),(347,67077122302031),(349,77380587534781988810170561),(352,309519165997544756919495245870),(353,626462042299496781819765596247),(355,80273342496835),(357,6107619350),(359,224307217989731),(360,887298196832829572),(361,896305396087570564),(362,950348591616016516),(363,124804368744580),(370,76471679290504613502574632),(371,68726255427661),(373,11953940565911115702276),(378,116561924366468),(379,125358017388676),(380,125358554259588),(390,12027736550504854511622),(394,117661570228358),(395,126457663250566),(396,414377900465856583),(404,15053020595190753755202),(406,923326993851793540),(408,88255311515560969450618884),(409,932334193106534532),(411,2150158270771006118239077111218180),(412,986377388634980484),(413,55531041947701),(414,119860593524899),(420,8892393620597372223599),(437,4058707082415199346758),(438,463924644199129120),(439,9445872513898734166197),(440,7584014415),(453,110621214004751794283593791),(454,25389877416324768745963524),(458,5030641768988784073043443722821649),(469,2292174756914044825257424298778628),(472,47834460618805),(477,13503521126143398363182),(483,16106971203),(484,981902380739747986),(486,4501446957881608413234),(496,633901773859769369270167445601),(498,990910679573102740),(502,9261364524272049627284),(508,123616465476733269268643844),(510,77380587516760990008942679),(513,1044962118283829335),(516,999917878962077846),(519,6510272582),(532,441403896880578610),(533,14757823148216879308818),(534,4612109407376003186714),(554,1463706163987136516),(558,77380587467210400468353174),(571,14647174208971610841094),(578,53331683303456),(581,745559),(592,2150158270771006118243477641109550),(608,117661570228375),(612,222108194734179),(614,15436906723),(617,3726688205987186515988),(625,77380587629359780612186300),(630,1062977070777794724),(633,1071984270166614182),(645,136903559659572),(649,71939646596776409890603142),(651,633901773564549396598688653399),(665,68727060881502),(670,17614238568165740802326436309092384812),(671,262470492295739762522475274272),(672,2515298597341762042045660530327618),(673,14647106646730057334788),(676,2515281263158676100723159224303636),(677,604181238061297141949695451144),(679,283753167957860360),(680,633901773564549396592580796457),(683,13429734148748914294828),(684,13429788193594314162220),(685,13429788191944442740780),(691,6509740040),(694,73752924623204367514050724),(696,1080994217999302828),(697,1135039063399170220),(698,1135037413527748780),(701,279808000370424893023302664236),(702,463897153052680200),(707,9335097462319832735908),(712,131957436039342),(713,131407076245678),(716,436895898468458528),(746,1112516666678870180),(771,77380587629369676418220245),(779,563017031214809165),(785,138555311210682),(787,108312969494662),(793,68726725247036),(794,563000534513369133),(795,238713322789208069),(796,5213205740155634508889185093828756),(802,1153060608667254972),(804,8744567407048492089396),(824,62128917176352),(825,1126004373065261210),(826,1769950938648330244),(827,1787965337157812228),(828,5030592245342030360118317497983017),(829,1751958533056086060),(830,1823994134176776196),(831,1842008532686258180),(832,7748447747163028619411),(833,6510116881),(834,55528558764037),(835,544758907138594382882588139556),(837,3252517),(839,3350821),(841,3252519),(843,32039855025575894637199399),(844,1769972931565568044),(845,1787960941393371154),(846,1783483730447679532),(847,14352044320389790793794),(848,1819512527466643500),(849,1842030525603495980),(850,20771337619641134942900394858547036164),(852,91812442480648),(853,3350833),(854,14499618272979467206722),(855,14794766178158820032578),(856,88859811116179601865359365),(860,139104060448961),(862,3252549),(863,3318085),(865,3187015),(867,3252551),(869,14942340130748496445506),(870,14757800630218742456338),(871,14610298737421724516418),(872,218259904036963),(873,1121517267924459668),(874,52231030439956),(876,3318097),(877,1139544860438995108),(878,3318109),(882,80273342496875),(883,756685010740740136),(884,1026900988382969956),(885,954843394345042004),(886,105562915258500),(888,1134987379439861884),(892,1080944183911415920),(894,76473561115160292661411861),(895,963850593599782998),(898,1035908187637710950),(899,1008886589873487968),(900,810728206269186100),(901,9445872508950864920789),(905,486444288650321940),(911,1031445275444158597),(915,1071984270167023791),(918,1121518367436087446),(921,454900949786730532),(922,119860593524928),(924,1117010915222388856),(927,59380540940356),(931,454900949786730537),(938,2150098844208105591415721020260358),(945,77380144857966263972266129),(951,1117012568181407864),(958,121503618965591),(963,277332120402588641210264829996),(970,67627347927078),(975,1044962122311188646),(977,70126220694607953212260484),(979,77380144857964065217847501),(980,138553766846531),(981,77380587606848379947810983),(983,633901773121827541580049457358),(984,62129319952422),(985,633901773527669425848832401556),(986,633897844408075202315341512864),(990,1116972980930379896),(991,15089828501748629823497),(992,1080990366486618164),(998,4575269945379467411500),(1006,56631426015279),(1013,9335178535360133824705),(1019,2150158270771006118241827769647143),(1024,55531042136100),(1029,68726255476821),(1031,77380144799411771899838671),(1033,68725986992188),(1037,56631157776466),(1038,1139548160517644476),(1039,8389378110),(1040,119989023840511190087385094),(1041,563009333223923780),(1042,6308913214),(1043,43985028784149),(1044,46733271146546),(1045,563003286044123168),(1046,68727060881470),(1047,47831507435527),(1048,8117549265121833009292),(1049,51682885394454),(1050,52232909922372),(1051,633901773380059439514133176481),(1052,8389255239),(1054,8389361724),(1055,8744711522236567945300),(1056,141304224751712),(1057,141303955292256),(1058,60480052568134),(1059,2271904730338006202848682145497134),(1060,9335174030110970544343),(1061,9445854497302006997205),(1062,68725651497020),(1063,8389509214),(1064,9335137998565105508516),(1065,22290353341213277497888111356311297585986979151876),(1066,8389509182),(1067,10847144905045612494854),(1068,9445872508951536042172),(1069,139104663568468),(1070,139104663273524),(1071,262470492037476332793191841836),(1072,9003024538847128756372),(1073,55528894136325),(1074,1153060609606779061),(1075,42540427918928269018173448738900803729),(1076,62129319952446),(1077,1139529467276443796),(1078,8389492796),(1079,130298906689604),(1080,1153060607593439420),(1081,9445872508950931939516),(1082,1153060609002676412),(1083,1071984270166769830),(1084,77380587354569826074599492),(1085,6308978750),(1086,77380587593335931865440464),(1087,6308741171),(1088,1139534415481462938),(1089,77380587521269540660576461),(1090,46732801359908),(1091,46733808001044),(1092,1139548159779283125),(1093,16980090932),(1094,1126021967399051411),(1095,454896551270432809),(1096,74357940935341591244529842),(1098,45633759518740),(1099,32039670540121858879045636),(1100,2150190453584585897409895756611588),(1101,623995533130310267332200071364),(1102,9002970490152766119957),(1103,623994323909329235074650570885),(1104,4612194984565687156772),(1105,55531511914578),(1106,105565801324718),(1107,7674768860557446594696),(1108,6510215200),(1109,77380587606848379209236642),(1110,454917442998018089),(1111,59380406575172),(1112,486444291267928132),(1113,1139534415213011077),(1114,9076897086833690337467),(1115,6510313552),(1117,8389492828),(1118,76473634987712128990462130),(1119,454892702174330888),(1120,887268506998317097),(1121,62128917299232),(1122,125357211164741),(1123,62128917282848),(1125,50583239565348),(1126,16711860310),(1127,5369282601),(1128,62128917102633),(1129,8560320698775009263749),(1130,5838733320),(1131,6510272553),(1132,8389402686),(1133,5838807072),(1134,16711843924),(1135,10133700616),(1136,123709890871488),(1137,2751774756),(1138,604184865318429912086009036892),(1139,9187541525778134745284),(1140,16711975012),(1141,77380587498748243787415740),(1142,6509895700),(1143,53332018634793),(1144,1026919676791791668),(1145,16711483432),(1146,8412525992278424453161),(1147,55531042029576),(1148,563017029805252677),(1149,4698177577),(1150,9445818464106941120593),(1151,33853686508386851798302724),(1152,13429734148748914294845),(1153,16711581748),(1154,12818792558),(1155,563009333223923732),(1156,4612194984565687418948),(1157,9335097462319832473733),(1158,563003285440069692),(1159,55531042111558),(1160,2292162378722577750531410277908526),(1161,9224480056518695862439),(1162,55531042029609),(1163,382843355278901268),(1164,794704),(1165,11275468809),(1166,843863),(1167,2751725590),(1168,563017031214735452),(1169,29139205685253),(1170,68725651243059),(1171,563000534983155732),(1172,2751725588),(1173,604181237950603217833564741682),(1174,55528894308390),(1176,9224480056518695886995),(1177,127006479278120),(1178,76473745654672370307825840),(1179,999917878962200726),(1180,626471413245770012427306827944),(1181,46732801130504),(1182,62125158727697),(1183,3221561382),(1184,633901773564567414845756317716),(1185,495452589698629654),(1186,67077793439838),(1187,1121523316177813670),(1188,74357239914028594649227462),(1189,9076811514592278274246),(1190,118761685827731),(1191,7584096348),(1192,8302025731202809495692),(1193,563009333827960868),(1194,68726255394893),(1195,9445746397715535364256),(1196,1026926273861664788),(1197,131957435981998),(1198,33551491928950896100589612),(1199,62129319952471),(1200,9445746394416664010845),(1201,5192923329040899391455641716826153),(1202,67),(1203,62129655570480),(1204,77379554490089513994952849),(1205,67627549253702),(1206,77380144799408473029337248),(1207,9445746396066469306528),(1208,563017031214735420),(1209,138552827412575),(1210,76473561164703736517214302),(1211,62126970511368),(1212,633901773121805020831254225044),(1213,9445872513900345041089),(1214,9076811516241478590614),(1215,9335174030110769184956),(1216,1080990368634101844),(1217,5030646720749273548753976197185702),(1218,712789),(1219,13221101576),(1220,77380587521266241387331744),(1221,8892371100950437871782),(1223,60480052453414),(1224,62129319575569),(1225,9445818464105330507885),(1226,69823657410009289765077124),(1227,74357940935336641697374386),(1228,62129655119889),(1229,72846082459336082153635976),(1230,9445872499604612448308),(1231,8855464055267173736489),(1232,1139534415213011092),(1233,1139516821281816738),(1234,9076870068535266418886),(1235,9076838540037124833391),(1236,54432134520902),(1237,8389320766),(1238,4612194980714644938793),(1239,6973432271944817221673),(1240,55531042119757),(1241,62128917086216),(1242,1080994217999302821),(1243,382843355748802580),(1244,10805321820),(1245,6510305342),(1246,8187682863),(1247,68725651243067),(1249,563012082741321796),(1250,9261373529272213880982),(1251,68727060865084),(1252,53332421550112),(1253,14228562004),(1254,7382483003),(1255,1139543212245655733),(1256,50583642480660),(1257,5704515603),(1258,53332421550148),(1259,3910984495093021786156),(1261,2147549191),(1262,77380587593326032837787810),(1264,25389877416323669033009156),(1265,307041169708493863709275947074),(1266,62129320009766),(1267,3221561380),(1268,11073355817),(1269,1139529467276443829),(1270,62129320009815),(1271,68725181653069),(1272,6308634671),(1273,7674638256168252801157),(1274,9261310487124506099878),(1275,55531042111529),(1276,130299712094288),(1277,508960089911697440),(1278,770107),(1279,794683),(1280,1787975785739788320),(1281,1098981675319459988),(1282,66498890031626629103747220),(1283,4949472510447700955404735215829140),(1284,2271899778577775274351287710793772),(1285,794716),(1286,307042983687519092713074475052),(1287,13355319304),(1289,90712461066248),(1290,2271899778577775274351287710793789),(1291,33853833920188962826453008),(1292,486444287844851717),(1293,2271892347914856037619194541916176),(1295,42540326499455634129894140838993911860),(1296,548905),(1297,1085495069049110703),(1298,348491185207636623302928506920387826942102),(1299,1135025313731870844),(1300,6510329948),(1301,56631425687559),(1302,1080924390957080656),(1303,59380540940324),(1304,876638),(1305,1482859),(1306,307042983687532610109160570924),(1307,55531578957860),(1308,20605184100368234123130393486312914948),(1309,56631627014151),(1310,9003002018100078477460),(1311,981902380337037398),(1312,74961592143371466978656376),(1313,13221019656),(1314,88255274414892394825711620),(1315,42041784871399689607406599707416690850),(1316,74357719596934553157623974),(1317,55530034888709),(1318,9335137992517187502225),(1319,8265114240752985677974),(1320,7674638256168252850309),(1321,73752887684684622807072900),(1322,633901773564567400001813487778),(1323,1031444175731146949),(1324,14942340134597927993410),(1325,14610298741271156064322),(1326,139104395829441),(1327,52231030439944),(1328,563003286044188704),(1329,1085473625552068770),(1330,999917328870326343),(1331,9076798001593969074199),(1332,7859209291242790887558),(1333,68726725247067),(1334,9335151479123860553876),(1335,138555311235258),(1336,8117490733720645304465),(1337,15053002578593220976646),(1338,436893149622231072),(1339,53331616104480),(1340,15089670863666976956420),(1341,68726255534157),(1342,130307430326404),(1343,12027736550504988786756),(1344,56631426162767),(1345,864784046986764425),(1346,4612176961917619044372),(1347,6107619398),(1348,55531511914501),(1349,14966907031),(1350,138555311210687),(1351,53332622442513),(1352,6510329873),(1353,9187451443338951557268),(1354,563012083211083824),(1356,9335065929974743072916),(1357,9445872513900143747292),(1358,62129319985231),(1359,74357498236005661662543880),(1360,76473782561666368001245357),(1361,73753367372096930460377261),(1362,6493974569610265034833),(1363,9187550532977523703905),(1364,9003096605238333579428),(1365,1121526065091354820),(1366,9076770979996407218326),(1367,12818817111),(1368,1121523316177813639),(1369,633901773564549396598755754024),(1370,50583239802933),(1371,62128715882575),(1372,262471701406067351385574752260),(1373,10810269458237556883522),(1375,7583858705),(1376,9445872506202488479932),(1377,972895731307823239),(1378,486444290798026772),(1379,52232909922324),(1380,16040583293),(1381,51132458647620),(1382,12952707139),(1383,9224493560170953719986),(1384,9003002018649834406021),(1385,9187469459386929922181),(1386,7248584771),(1387,8302034753247350751377),(1388,6308945987),(1389,8302034753247350358097),(1390,66498963782546636447826053),(1392,8523368657784919343254),(1393,70126147096801536703266948),(1394,1153060608667197633),(1395,252559716803036370987714134020),(1396,9335065929974743187604),(1397,77379554490087314904318097),(1398,9076770979996205965462),(1399,633901773527669425848832401617),(1400,9482766001496598986958),(1401,609134207402535274839065378966),(1402,1153058409308528856),(1403,77380587629359780612186260),(1404,9002984002601856114836),(1405,9445854496203099398360),(1406,9445746397716005126337),(1407,9076798002144061571207),(1408,1121518367436087431),(1409,72846340682231216505757705),(1410,9187577559523157352663),(1411,9335137996365948010660),(1412,604184865318429938479590047876),(1413,52229017075720),(1415,1139543212782297220),(1416,2147663889),(1417,66498963782546636447826065),(1418,72846082666534655126773920),(1419,9003002018649833898131),(1420,1040457421158785193),(1421,4990022473165680938140083596443780),(1422,1013422626436186257),(1423,8560329705974331154566),(1424,1135039063399170237),(1425,9076798003793396162695),(1426,7674768869354546274440),(1427,8892253978219376681096),(1428,32040297616812779986280454),(1429,1062977070777794597),(1430,1117020816129425449),(1431,1107983376009314367),(1432,9076798003793396162710),(1433,712771),(1434,9335137994716412084412),(1435,968378385436033174),(1436,91816133935174),(1437,4501446951832146714645),(1438,126457663250599),(1440,9076843046387410583687),(1441,981901280825409620),(1442,15053034108739421585474),(1443,131957436039345),(1444,138004212793431),(1445,47834460635158),(1446,131406002446470),(1447,1153060609606721729),(1448,7342619381939397869702),(1449,123314344747336099095494722),(1450,255045269358210324930184134660),(1451,127008962560169),(1452,1139543212715376833),(1453,959366236768223379),(1454,9335133486711153532949),(1455,7859069662060277170216),(1456,563017029805056045),(1457,4612194981816908029993),(1458,5838635016),(1459,9335097462319832539309),(1461,59928753053766),(1462,2150158273189152981948456065581074),(1463,73753035317191154599231637),(1464,122603734704231),(1465,68726859505751),(1466,74357498236005668575559814),(1467,8560329707623531487365),(1468,77380587498685011130130452),(1469,131957302001805),(1470,33853833920188962692194320),(1471,139102718173331),(1472,9261364524271848161428),(1474,9445746396616225054880),(1475,2515281262251981731508037960171586),(1477,116561924366501),(1478,9335137996365679403184),(1479,463926291520200745),(1480,7181320242),(1481,6912958551),(1483,140754468642997),(1484,1153060608063275196),(1485,72544293960510362747142292),(1486,633901773527669423098173849748),(1487,454892702778163205),(1488,56627600588807),(1489,140754468692149),(1490,1153060606586691772),(1491,5192923329040936262425792141099061),(1492,121510263562405),(1493,16711942240),(1494,6912925715),(1495,10804707336),(1496,60480052543575),(1497,60480052568151),(1499,51682885648403),(1500,56630687973398),(1501,62129185644621),(1502,62129655373895),(1503,110016824881920224040419396),(1504,9187491977934352736390),(1505,1139534415213011140),(1506,98963227844629),(1507,9445818456959444689056),(1508,62127776063527),(1509,633901773675301922483341738146),(1510,16912310364),(1511,490917101146767368),(1512,7382720599),(1513,901207),(1514,262472003526792244406432153644),(1515,46733271195701),(1516,5192923329041194539364670300881056),(1517,53332622811168),(1519,262463237744553761983627837444),(1520,1080990919531282601),(1521,596758434119235748101247860910),(1522,1319590975911280644),(1523,62129789739056),(1524,1008926177124515936),(1525,307046308233595102631970586668),(1526,53332153065540),(1527,9445602264933595480209),(1528,122060287959187),(1529,454892702778335252),(1530,14315123807345938309124),(1531,7584096343),(1532,262472305979671137239970709570),(1534,67077793480783),(1535,32039855016569794759639046),(1536,8117526774614708363397),(1538,712786),(1539,332154806985943009991273135773549839351976),(1540,52231030341649),(1541,130857387729065),(1542,9445746397715736731808),(1543,454892702644117512),(1544,10133700628),(1545,77379554481080115716956305),(1546,1342316552),(1547,32989308690452),(1548,1008926177124515935),(1549,62128782958640),(1550,6308732987),(1551,83018832584712),(1552,1476534280),(1553,7584145495),(1554,8389509217),(1555,68727060881505),(1556,454917444138770437),(1557,46733808074805),(1558,3394583752918373408805),(1559,262474119626695511910847709250),(1560,1107983376008601623),(1561,42540427909027167736265381595792711721),(1562,1139516270921433175),(1563,116005389713495),(1564,10773132750418941878293),(1565,55531914371117),(1566,2150190453584401461496005454520324),(1567,8707908163813708046500),(1568,68726725238869),(1569,7674566190327676338309),(1570,141304224686176),(1571,119688268305299409180672066),(1573,67077793439841),(1574,2150158270771006118244577354039340),(1575,126457663250575),(1576,55531042127892),(1577,53331481591816),(1578,139103053545568),(1579,68726725247027),(1580,1139543212245614785),(1581,9003096605238333579460),(1582,5132024103121443089840328007811204),(1583,76471790025011701868167220),(1584,8302030241950336450612),(1585,52229554053140),(1586,8388993063),(1587,77380587629359230856372324),(1588,981897982156111924),(1589,73753367372096930460311721),(1590,9003096601389706879145),(1591,981897982156013608),(1592,67623992074276),(1593,563000534983155748),(1594,56631627382820),(1595,42041926823505998320409213427078471828),(1596,14315123785353289572356),(1597,1031433179205279846),(1598,12080980020),(1600,106115691282594),(1601,6641507992001781465140),(1602,1842018981268070406),(1603,67077793103919),(1604,51132458631176),(1605,76473450434700800018735264),(1606,141303419248764),(1607,67077793480751),(1608,876631),(1609,5050929130352703849243490825650342),(1610,4021867623168180912174),(1611,33551713361930227492012084),(1612,1139548161390158017),(1613,136349106503689),(1614,74357830281905344559308966),(1615,783720904035360915),(1616,77380144799410672119316625),(1618,9335178533710396661980),(1620,9445872502353861918882),(1621,121510263562372),(1622,122602459422802),(1623,73753035317191154599231620),(1624,123709890871443),(1625,97314363203601),(1627,5111771407403501709985383521550468),(1628,9335065932723052249140),(1629,1044962114592628775),(1630,3136216737647807332357),(1631,2535563671855448907461402672087084),(1632,9150566957442246238328),(1633,77380144799410672119685280),(1634,6509740052),(1635,9482766000939929952343),(1636,4575269946479180365861),(1639,9445746396615621009568),(1640,1080990919531421865),(1641,279806489176112752157872160774),(1642,1139534415615606976),(1643,9445872513900344991932),(1645,1103503969262198971),(1646,626473529050466816413817733282),(1647,9335183018066892357672),(1648,9445872502354197463202),(1649,42540427918933106160482620631105831080),(1651,8301971678658546483336),(1652,508967235126427693),(1653,122608030015634),(1654,238718270792957957),(1655,304565289076457720656460890156),(1657,116562259910788),(1659,7584096350),(1661,98967321214985),(1662,29139474219027),(1663,51682885648391),(1666,16712073328),(1667,77380144830941916288123055),(1668,70126147164368727669645445),(1669,139103053307988),(1670,5192923329948073348983536592634016),(1672,2292174759330531198236552450867206),(1673,1040433780048060578),(1674,8117526762517664243845),(1676,125358352932996),(1677,67405252188283597323616392),(1678,7859123705255805616180),(1679,74357461319989076585472166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc38f80cf15c5 0x1ad406782928d6b 0xa1433c82d907c6 0x19742f884a70882) (w 0x107c1fe82e5072e 0x11fc24e83ef0c0a 0x291a161c14d0586 0x132c1498b67054a)) (q (w 0x15742a587910a36 0x1cbc2f8879708fe 0x33c61a42e588e6 0xb9446886790606) (w 0xb0c3a8806908e6 0x127430283ef083e 0x19743b2414d829a 0xabc32942c38ea2))) (q (q (w 0x14d429b8a2c85cb 0x2ec05a867e8a97 0x1ad627b85c68cf3 0x122c2078309170d) (w 0x28c425584a917b6 0x1c7e4c2862515b2 0x1c7c3ff87ad01c5 0x11fc14989850c4a)) (q (w 0x38e093814d04aa 0x5361a8834d09d1 0x1daa38fc65d15c9 0x2e5a390c78f0aa2) (w 0xc0c47d47b98cb6 0x38c62283fc9077 0x196c55987509127 0x1cac5318a1e9173)))) (q (q (q (w 0x1c8632d87209193 0x190c30f89631191 0x18142f88721053e 0x224c45c865b08ca) (w 0x157432d8ae48e43 0x1a45218ba69193 0x1774464876b0606 0x119445c8721194a)) (q (w 0x224c3dc88930cb6 0x1e4446487209173 0x1e4412988931172 0x308c3f647219172) (w 0x224e39080e30fce 0x1dfa45cc91d0ebd 0x1bf45bc48c99866 0x1d0c3c887790fe6))) (q (q (w 0x224c23285f1123a 0x308c0f5492f9172 0x258e611879683d7 0x2ec1d541eb83d6) (w 0x1a406e848b01ea 0x200c3bc83710922 0x24bc0f587ad0ffe 0x7ae45c88930e42)) (q (w 0x7ac32f89630f21 0x2e5c0f5c8930e42 0x13bc12283ea8757 0x9442eb883b05b2) (w 0x13140b6864f0556 0x140c06a878f0b76 0x8944a189ed1762 0x1e443cb85790606))))) (q (q (q (q (w 0x7ac1d5865f0ea2 0x1814390852f0be2 0x1b020f5c89308ca 0x17c436d41a7834e) (w 0x38c12c878c8757 0x145a36dc1eb0baf 0x7aa28bc0e3188a 0x145c0f5472184b2)) (q (w 0x258a0f5c7210db6 0x292a0f5c1eb0e42 0xc2c1fd451780be 0xee45db40df81be) (w 0xc0c5d68b548617 0x7ac39087908db7 0x19740f6829283d7 0x38c3c681eb07fa))) (q (q (w 0x7b6158867281c7 0x7aa071c5d701c5 0x26d412342b18526 0x1ee407146738c8e) (w 0x12dc0c547218562 0x62e07182b1172e 0x191a0bbc1df02ed 0x1794152867306aa)) (q (w 0x17c45748a990bba 0x1c840c582b108ca 0x38e15880cf01c6 0x2c7a0c5c25f0e5d) (w 0xac20efc00f0282 0x91a071c0e304aa 0x12de323825f89ce 0xeac40e84e707c9)))) (q (q (q (w 0x18e42ee8473054a 0xfbc20f8601044a 0x7ac07184cb0c0a 0xac406782b107fa) (w 0xa944bc43ab8bae 0xeac15880e308ca 0x139e17984f087fb 0x27f4429800119a5)) (q (w 0x1a41b880dd0922 0x89415282470286 0x1d443c987850f2e 0x17c41fe865f0cb6) (w 0xeac158846509ea 0xff615880cf03d6 0x139a25bc2a5096d 0x7a40cb44e782c6))) (q (q (w 0x6cc02284f30baf 0x8a411382d1032a 0x31dc25b40458bb2 0xeac2f8846507de) (w 0xac40ad8b19008a 0xff428f8b7702b2 0x33c0f580e30996 0x147c1f781df0562)) (q (w 0x1160f580e307fa 0x38e32a865d0f31 0x257a0efc95f0f2d 0x38c4028815198e) (w 0x11fc0ef879083d7 0x38c0f588410cb2 0x7ae479876683bf 0x1fba113c8d7008a)))))) (q (q (q (q (q (w 0x89e02282271756 0x1fea114c25b0f21 0x27b440a42b18aa2 0x183a1d5c6570ff6) (w 0x1d421fec4190c0e 0x1143b384190576 0x11415844b78cb6 0x154463342b18cb6)) (q (w 0x89c25b82b10cb6 0x11461188148563 0xeac23285f107fa 0x89c02282b10a56) (w 0x106415d87908563 0x11415888050cae 0xaec3b542b1844e 0xac43c086570832))) (q (q (w 0x77c5cb8045044e 0x8c414941df808a 0x236a158c1df044f 0x33c1528a070246) (w 0x1143b385f108e6 0xac602282b10f02 0xac40ef82570525 0x43e091810e8563)) (q (w 0x152a1d5c12d097d 0x4d21fec809072e 0x5437244b78296 0x101a2a5c0110016) (w 0x1f2a2a8c3bd0826 0x176605980bf1342 0x1fd4303c55d0d71 0x1dec3b085d90e26)))) (q (q (q (w 0x1e4c29a825304b2 0x35407a46398fb6 0x12fc1c1859e8cb3 0x19ce29b853508da) (w 0x19ce339865f0f25 0x4c438e839b0b3d 0x18e440486730f26 0x24a231cc5370a6a)) (q (w 0x1f2c05f80691616 0x964209877b0ec2 0x1c7409884bb04a6 0x167c22083830736) (w 0x14dc29a8bcd109e 0x2692339c7931022 0x199c57e471d8b12 0x2f3422087930e43))) (q (q (w 0x19ce3398809073e 0x19ca3b3c5cf080d 0x284a31cc7db0c72 0x14243b084ef00d2) (w 0x5b428287ff02f6 0xbec2e785e504a2 0x14e429b84090816 0x2cc08846738c06)) (q (w 0x1ec3c980f3025e 0x35407386e50236 0x13c17886e480f7 0x17942f082510ce6) (w 0x2fc4301807b0816 0x94c5e2404f8556 0x35408d879301e6 0x5ec48a876080f7))))) (q (q (q (q (w 0x5b43fa85050ffe 0x17942a58251009e 0x10242058b3105f6 0x213c13f844100f6) (w 0x2154155862f179a 0x14e429b853b0a6a 0x28c2027c8110c06 0x9643b0891f0236)) (q (w 0x14dc42a407b8f26 0x1f2c4be80d500f6 0x13e4088603009e 0x2fc03dc11b0da9) (w 0x1414519877a8a0b 0x204429b8855109e 0x1f6c02784130f96 0x1ec518404f8c72))) (q (q (w 0x28cc3bd85d90c9e 0x13c3ed85370a76 0x13c23c8a30809f 0x1fa42438a30809f) (w 0x152e1d784108a77 0x14e629c853709f9 0x24a2027c04f0a75 0x22541eb453b817e)) (q (w 0xf8632a83e08bb3 0x26a231cc0bf01e5 0xeb2339ca8106c6 0x1b5619783350e16) (w 0x7123d6caff062d 0x1ee638b877300ca 0x144c511813d0365 0x16a42038aff062e)))) (q (q (q (w 0x19142e485650b5a 0x4040828b990c86 0x12f419a83c31102 0x41622c861d0972) (w 0x219408289850f71 0xea430e84bd0246 0x1442289c4590972 0x4b41d647b9849e)) (q (w 0x12e419783350a26 0xeb2289c459097a 0xcbc19a812d020a 0x41622c84b9097a) (w 0x1c543e180dd1621 0x1143c546d58daa 0x4b436a47f58f12 0x116425e81230972))) (q (q (w 0xc8a082c1050a26 0x19fa289c0f714ce 0x1b5619480d701b6 0xe241c980f71246) (w 0x1f2c20e80650a26 0x108c30281250f3a 0x11644328771020a 0xe2621d87150c3a)) (q (w 0x190c1c9c29f0f11 0xe2421f85cf0877 0x10ea1c4c61d08b2 0x187422c83890b92) (w 0x10ee041808a8713 0x7440698005004a 0x15c45ce81a1038e 0xe4c32186450bde))))))) (q (q (q (q (q (q (w 0xcd41c4812d149a 0x1164432888d065e 0x2d3c3fa41c78c3a 0x41430e81c70826) (w 0x23c45628776838f 0x4fc0a085e683a3 0xe4e09287108713 0x191221fc91b01f1)) (q (w 0xb123cec565053a 0x159653185651902 0x9415980050875 0x15c403b820f01a6) (w 0x15941d68b9b0f6a 0x1ae408086430bde 0xcbc19a888d053e 0x104c440861d06de))) (q (q (w 0x116432f84bf020a 0x293403e4025892a 0x17bc14f8b9d0222 0x4c004838901a6) (w 0xdbc19780250346 0xf0c301861d08b2 0x197c24a81050826 0x26143b94025825e)) (q (w 0x261442d41a38ee2 0x261437542b38fc2 0x1d6221dc045075b 0x1f5c12c80bf0e26) (w 0xdbc0d18545130a 0x116414f86430bde 0x9435c861d169e 0x2cc38945658cbe)))) (q (q (q (w 0x96408587570ae3 0x15940e387c70872 0x15140d185ef0566 0x1ae40978b4f0c86) (w 0xdbc0128c99053e 0x9632f861d08b2 0x52c51785450d71 0xa4c0d181c78f92)) (q (w 0x1141f7865f06de 0x240c02287808567 0x96c3e8436f8ee2 0x10e423682b28873) (w 0xa4c0ef87570f8e 0x25ea159c25904a6 0xace32f82b30bde 0xae452b8bd90a5d))) (q (q (w 0x18f46038ce304b6 0x172c12c8025053a 0x119432f82530bb6 0x32cc391429d8bba) (w 0x20546408209058a 0x138c59a856b100a 0x114232829d0c8a 0x197c12982930b96)) (q (w 0x1f3c4c88714853b 0xb140fb8a55041e 0x260432782ab053e 0xa4c14e86070f92) (w 0x187c308865f04a6 0x71c3e3420f8566 0xdbc14982590eae 0xa4c0ef820f04a6))))) (q (q (q (q (w 0x71e12c820f04a6 0x1cdc022825b0e95 0x77c09781c683bf 0x2e945c2833c838f) (w 0x2f0c232829f025e 0x197c39d87370826 0x197c20982ba83bf 0xa762f886fc841f)) (q (w 0x1dcc3ac87d716f2 0x83e32f8465041e 0x2d0c159c4971915 0x4bc0888b9b06b6) (w 0x2de4059829f0d72 0x64215dc7c70cbe 0x52c03488bf03ae 0x1dc423682ba86df))) (q (q (w 0x77c10787c30eae 0x83e01281c704a6 0xe0c1d083950e29 0x17bc64584bf0f9e) (w 0xaee24b87570c0a 0xaec5a185690d71 0x9432f846d025e 0x83c0e387c30872)) (q (w 0x15445f88b1a8577 0x104c45987af092e 0x338221cc603077a 0x49438b829f10ce) (w 0x138e2f7865f01f2 0x138c2b2c12301f1 0x9421c829d08ca 0x10e43ac80690cbe)))) (q (q (q (w 0x83c15d865f004a 0x9640e3802503be 0x77e170873e838f 0x83e05f82530ee5) (w 0x1d64494829d930a 0xaee0e3898504b2 0x1c5c06a806301e9 0x11b414f8209144a)) (q (w 0x1f5c2f7856b1902 0x1dcc3ac873b0e26 0x1ae42a282bb0246 0x9644c2829d04a6) (w 0x40a104c65f038e 0x260a053c10d014e 0x2de214ec2fb0aee 0x151445742bb88da))) (q (q (w 0x30ac13f864507b2 0x1d3c3ae82e10873 0x1c6c4cf899889c7 0x322c25f88c90742) (w 0x1fca303c65f092e 0x7dc5a3850f12ce 0x320425f82c507fe 0xd444c488c90a62)) (q (w 0x181c0cd88750ade 0x96c30180250e82 0x151414f8b99025e 0x11b412984e30d72) (w 0x197c0e382590412 0x66c5bc81d08337 0x94c0e3865f09c6 0x1ae42a2825908da)))))) (q (q (q (q (q (w 0xacc05f8c688337 0x2cc0888b9d06b6 0xa7c35c812f0336 0x9432f846d04a6) (w 0x42a0cdc209038e 0x32040698a250156 0x9419e80150016 0x4bc0e382530796)) (q (w 0x187c35c856b0ad2 0x17bc32f829f0c86 0x42c014807c838f 0xdcc20880ab021a) (w 0x71c24b84bf0742 0x15a42b585dd0c3e 0xa7c35c812f0c86 0x82430180250cbe))) (q (q (w 0x4f468940258bde 0x66a014c4cb0a32 0xabc6434025804a 0x96236802480fb) (w 0xc5a055c0631841 0x2baa086c3730022 0x1254082419b892e 0x71e2e48766820b)) (q (w 0x194a104c5d31389 0xffe24182b38afe 0x138e07380e505a1 0x15be07b801b01e5) (w 0x65a303c66f0c89 0x1bf60ae84ef004e 0xf8a38bc1310125 0x140238dca5708c6)))) (q (q (q (w 0x28ec07b80370072 0x17e40678860806f 0x8b407280b08a03 0x26143c54767878a) (w 0xe523dac7f50f5f 0x1bdc2ad43958736 0x1474277455b8d46 0x261402287c48fff)) (q (w 0x23c4142874e9007 0x170462848418ee2 0x50428a44b7896e 0x1140d14853827a) (w 0x198457d485b8ee6 0x219628e8c9290c3 0x2dd2428c55d10a1 0x219e0a0813d001e))) (q (q (w 0x2fe2440c3471595 0x1104319488d8696 0x4ec61f489387ca 0x135444948958282) (w 0xbfc18f489385b2 0x15a427848af9502 0x17bc2ae84f09173 0x24245fc1410276)) (q (w 0xd9c42f48c98106 0x208605c8820922b 0x1542491c3070ced 0xdcc18b492f862e) (w 0x50409d82a89287 0x22a61cb88a88553 0x28f24afc48719ed 0x3c605980f1130e))))) (q (q (q (q (w 0x12da4b1c29f1749 0x15344114979817e 0x1a4373482385b6 0x2fc536872a92f7) (w 0x260609d813f0166 0x2fc4c085f30e55 0x260e2228a6a9303 0x1bb2432c5fb10c9)) (q (w 0x261e00780090026 0x96c376498d84b6 0x2b0453e88ea9323 0x1ecc57784c3020e) (w 0xcac2c848eb88ca 0x125422b84bc933f 0xcd424a892e934b 0x151c1708222925f))) (q (q (w 0x2412986ec9353 0x14024dac00f0026 0x122467f450188ce 0x2d4228867d076e) (w 0x122636e80bb017e 0x21545e881dd0d2d 0x16742cb818f0642 0x2f84373828500d2)) (q (w 0x15343a281a90b2a 0x4ec2fa84f105b2 0x261437585450282 0x26343de843b0e9a) (w 0x50600780130012 0x22540a082590a5d 0x25c431787410a8a 0x1d3430989870b2a)))) (q (q (q (w 0x1ef421d89850dd6 0x3c0098009131a 0x180407482508283 0xfbc09e813f155e) (w 0x26343de843b0e9a 0x1d0c00780130012 0x2f540ee898e81d3 0x15e441685330c2e)) (q (w 0x504141828101d2 0x1c243a287310c26 0x1ef421d874d136a 0x3c0098009131a) (w 0x506667831481d3 0xc7a297c41311d5 0xbec16c812f15b6 0x125422b855107c6))) (q (q (w 0xef42fa83890c46 0x1ca20d7c1af0826 0x1a5e494838984b2 0xaac3738c63103d) (w 0x4f4301825104b2 0x24009800f027e 0x3d403483888e63 0x1bfc34b873101aa)) (q (w 0x1cf4012874d01d2 0x26d438480bf12be 0x1a5e00780130012 0x1cda3a0c07b0a65) (w 0x9430181af0d2e 0x3a437f895f0e7a 0x6be0048013001e 0x281405987130711)))))))) (q (q (q (q (q (q (q (w 0x1a5c3758413077a 0x248413f8441025e 0x6bc374854712e2 0x1cf4012874d0c26) (w 0x1bfc4da870912be 0x3c009800901d2 0x3c00980090dda 0x104423c88c281d3)) (q (w 0x6be07482d505a6 0x208a1c4c54d0c59 0x9543734697889e 0x2dc05e867c8e7b) (w 0x2ef4361830c8e8b 0x13c417585450d76 0xd1c68881430046 0x6bc2fa84a701d6))) (q (q (w 0x108423c87090796 0xfc206841104a6 0xb4437282d701aa 0x1cd41f782d505a6) (w 0x3a419683390666 0xe5c24e8069099e 0x180c46889b30ace 0x17d41f441af80d2)) (q (w 0x94c38445678826 0x2cc2b386eb017e 0x3d408b89288d87 0x6bc5f486c311d7) (w 0x147428f86e700d2 0xccc39a82d505a2 0x13d4074832d0672 0x143c0f78590835f)))) (q (q (q (w 0x105454946c38a2a 0xce412d873492e3 0x261e0748333065a 0x180c36181af0a62) (w 0xb5c07482d30666 0xce439a82590b2a 0x6be0748333065a 0xce419982530e69)) (q (w 0x1c124c6c0e9065a 0x1baa4c7c1af184e 0x2fa423c85510a0a 0xccc169898f109e) (w 0x180c074832d0672 0x1c144c687090af2 0x9439a498f835e 0x3a419683390666))) (q (q (w 0x30644dac98f0de2 0x3a419c832d0666 0xdb42b78a389383 0x49c07984a917b6) (w 0x16ec30c84fd0082 0x3544e087b1128a 0xb4c16386e50822 0x1c142bc860305aa)) (q (w 0x26d45f4898f035e 0x3a419c832d0666 0xccc19c89b50932 0x1a449d41af81d2) (w 0x14f60de853c86db 0x5ec05f897b01e9 0x1c14208851901aa 0x215441684790aee))))) (q (q (q (q (w 0xb5c01286f1103e 0xccc39a82d505a6 0x6bc074832d0672 0x1ec64c687090c06) (w 0x104406a81270c71 0x1c2430182d505a6 0xccc3d88be9131a 0x18e60748339065a)) (q (w 0x1604442853d0479 0x194c43f861b07ae 0x18e423c8651104a 0x1c2416386e5017e) (w 0x2fa44dd83ff131a 0xce419683330f62 0x1bc21ffc1af01d2 0x11e440f84991786))) (q (q (w 0x1bac19c833305a2 0x6be07481af07fe 0x6bc2a8895f17d1 0xce430183ff0dd6) (w 0x3a4196833305a6 0x151c62b8bf2835f 0xa0c0a78c7087ff 0x8e4111453d84f6)) (q (w 0x18e61708c5109ba 0x2fa420f877d07c5 0x261437582d505a2 0xcb419981af147e) (w 0x1df64c380e90672 0xccc39a82590dcd 0x1ec60748339065a 0x119c1f580b316c9)))) (q (q (q (w 0x261437582d505a2 0xcb419981af147e 0x1df403480e90672 0x67c06f477d8f62) (w 0x145c16e86db0af6 0x2d8c39f8bb3098e 0x37e2a381ad0606 0x1464287817b0a61)) (q (w 0x5ec49686e68a2f 0x67c1fa457b82da 0x7542c843f5876e 0x1a9c10146db8b2a) (w 0x14c40c286db0d32 0x16841cd857b0a2a 0x1c1428b85770b3e 0x151c29e81ad01be))) (q (q (w 0x17e42fa87090dd2 0xb5c2ca877d0b92 0x1bac16982c70dca 0x28fc21d86f1130a) (w 0xce41968333035e 0x37e4c387bd01d2 0x52101c49515fd 0x132c18785e7087a)) (q (w 0x3dc13580f88877 0x13bc28d8b2084d7 0xbcc0b184e71406 0xf0413c45178996) (w 0xea4609453d96b6 0x175428a457b8cce 0x19d22eac51b0996 0xde42d94675816a)))))) (q (q (q (q (q (w 0x1df6492888e8db7 0x1ec620c8af70f65 0x12b23d9c80107a9 0x1c72400c38f089a) (w 0x157c274471d861e 0xcc0178970904b 0x9dc59b4925877a 0x8b4498817b0366)) (q (w 0x25c62ff80e51446 0x1034217837714ad 0xdde2ff83bd132a 0x17fc287837d080d) (w 0xde41be840892f7 0x19dc02c89da930f 0x16401e80f6931b 0x11c422f800a931f))) (q (q (w 0x17fc1878948936b 0x27062318cc29293 0x4424e2c4cb0f3d 0xbaa139c10904e6) (w 0xe1c2a049d98682 0x277e24a8b308a83 0x27b61cf86610971 0x1ffe2f584cb0ffd)) (q (w 0x280e0dc81b70481 0x10bc1ba834f18d1 0x284622b8c68940f 0x284e1d283a118d1) (w 0x2876197846b15b9 0x31a250fc1f50105 0x18644a24a2588d6 0x28ce3088c4a945b)))) (q (q (q (w 0x31a251ccbbf18a1 0x14ba51dc39f0746 0x1c3a297c6571166 0x318425e4a43824a) (w 0x28ea523c96d178e 0x292e25e84c3092a 0x291c52584951449 0x61a512c12f12da)) (q (w 0x24743bc41878a8e 0xb04228862c948f 0x1b8c15782ad149b 0x1234371c6130d5e) (w 0x28c4b34a678926 0x123424982c110be 0x185c29982af055a 0x1dec3b6861310aa))) (q (q (w 0x28e3bf87c10ef2 0x28c535c0250f05 0x25b44e08a108147 0x2892508c4131496) (w 0x15f2512c6670826 0x70416289d703ee 0x18c4316827f04ce 0xf4c604457d8556)) (q (w 0xe0c1d482850e1e 0x11e42be8441097e 0x199c3bd8855109e 0x15f63a780690c26) (w 0x23ae3a7806911d5 0x3214525c3070641 0x46440f4a8187a6 0x24a407a88eb1527))))) (q (q (q (q (w 0x111c22783291502 0x1d3c034877b0eda 0x275c1328a6291d7 0x18b42a281c10b62) (w 0x16142c188eb0c62 0x1cac097857d0aee 0x1dc430986670ef6 0x291c3b980a3144a)) (q (w 0x29542dc457d8ef2 0xa6465c839f051a 0x15f43c186490bde 0x133c05185950cce) (w 0xab465f40a38e56 0x21140ea836717f2 0x164c2118855109e 0x16c41cf8a3b0aee))) (q (q (w 0x15142a985550b72 0x1db413f86310c5e 0x1e0c309849d0ef6 0x15140ef41d58ef2) (w 0xaac42a85770b62 0xa36333812f058a 0x28ec2588b23125d 0x258442742998826)) (q (w 0x16dc2a285770c5a 0x284430182990b72 0x75414687710826 0x1e0c30986670eee) (w 0x28c5238773004a 0x1d1432c41d58ef2 0x5cc0a382510d42 0x63c0c8816d02e2)))) (q (q (q (w 0x180c640822b00c6 0x1d3c3bd876d0e56 0x28443b882650ef2 0x844531870f057e) (w 0x199c0ea81f70432 0x1ddc52387730e56 0x61c53541478146 0x28c3bb81470efe)) (q (w 0x2b0a051c7790e9e 0xa5416241478626 0xa3630a8ab883ab 0xa6633185250c1d) (w 0x1e0215fc2fb11e9 0xe5c2cf44b184b6 0x179c21e86228afb 0x47c42745b184f2))) (q (q (w 0x268c52a465990aa 0x8bc05848eb8416 0x17d438d8c688163 0x102c21b85e6845f) (w 0x179a054c0a50152 0xfa42198377015a 0x17d41de80a907ce 0x1c72054c4cb0bfe)) (q (w 0x157c62d40ad8bfe 0x2b44641437794ae 0x115c4ef820307ce 0x17d41de8949045e) (w 0x1c05444378bfe 0x1c2422f8ad08e37 0xef4395871b028e 0x11c41f1471d8bea))))))) (q (q (q (q (q (q (w 0xef438e8c6914ae 0x11e467b471d8bea 0x1dd438e830f080e 0x1dfc2ff83bd086e) (w 0x49c454877e886f 0x10de21b84130eea 0x5f45bb89710e11 0x10dc2fa851b18d6)) (q (w 0x213a38ec72b0996 0x104c3ba8487153e 0x31a416c871b00d2 0x5942af864909de) (w 0x17d4267872b0512 0x2b42ca84cb0bfe 0x1c743a784370a36 0x27c442f4649800e))) (q (q (w 0x29dc629819113fa 0x104c3ba8127090e 0x50c211871b00d2 0x13a455482d914ae) (w 0x1db432481b50ac2 0x132c2fa872b0ef6 0x1d3c21b851b015a 0xbc1f546498e3a)) (q (w 0x158445d81650882 0x316c27787830a8a 0x13d42fa84cf18be 0x1c6e28d85950996) (w 0x22a618981831315 0xef438d82f30e12 0x10de21b871d0c92 0x2f7a324c72b09c5)))) (q (q (q (w 0x63c03981b713e2 0x1924204471b831a 0x1a416c832105f6 0xe061c08a1e8c93) (w 0x1c7602f80590ced 0xe0c45b48f58a26 0x10224b0c7750882 0x23543b948df91be)) (q (w 0x1c3c032812511be 0x12cc50383730742 0xd3c4b08c6112c2 0x10541de8406869f) (w 0x169c32143738bfa 0x197447544b38c8e 0x101c17d84fc8c87 0x22da203c3af0b82))) (q (q (w 0x8645f748d59362 0x2b628d80ac91bf 0xc7a1c5c38b0ca1 0x120c1c2864d06d2) (w 0xfc25280f691d7 0x193424f8a7e92c3 0x1ab436386fb0776 0x129a4b8c8eb0d9e)) (q (w 0x213a4d1c483070a 0x20f4133862d192e 0x27ca4f8c613103e 0x147c0be406d80da) (w 0x225c1ea417d8996 0xc4c57049f3817a 0x213c35a830c940f 0x845c383210c26))))) (q (q (q (q (w 0x26436681370cfe 0xca407c80f7190a 0x4de36786c70d5e 0x1a4357c2590e9d) (w 0x1dec3b681370d9b 0x3432508c9fd006a 0xaac095865d10ba 0x111422189bb0f06)) (q (w 0x121c093872b1422 0x1dfc1c2876b0882 0x49c5ed84a9072e 0x24642438a910e1e) (w 0x199c3b1444387de 0xbec19047638432 0xf942e482d9081a 0x347242ec3bd07ce))) (q (q (w 0x2941694a11819a 0xdce1b98b010e5a 0x1cb622084791451 0x1dd424b846318d1) (w 0x33ea217c42f0e5a 0x2cdc42e8b3d02f6 0x207c15584e3081a 0x125424b8c6905de)) (q (w 0x17241f284790e56 0xf9c2f887830ba2 0x1372396c3bd085e 0x155431781bd837a) (w 0x20ac044844510be 0x78409382ad0952 0x1cb43ba881f109e 0xb643c187770c26)))) (q (q (q (w 0xf9c1f285f10bea 0x1dec3b68479085e 0x1cfc4b8442f877a 0x111442f88c30aaa) (w 0xabc15680890952 0x1ddc309881f1056 0x17c42fa82d90f06 0x1dec3b683e707ca)) (q (w 0x49c24383bd07de 0x20ae23987828e5b 0x149c2d985771849 0x313242ec775042e) (w 0x20b42a6847b03b2 0x1dfc3e0853317ce 0x22ec2a281c110ba 0x1d3c387882b107a))) (q (q (w 0x1de432486831346 0x1dec3b6843705e6 0x1dd41a7844105b2 0x25410c876a83b3) (w 0x1c3c013802d1372 0x1dfc16c868305ee 0x20ac3bb86131242 0x1dd4220834f03b2)) (q (w 0x7663ba872d085e 0x7641f284411415 0xd3e23381d98eea 0x1941c18ad70e1d) (w 0xb6417d8321063e 0xd3c1f383e5038e 0x76621783bd03b2 0x1cac1f282ef09c5)))))) (q (q (q (q (q (w 0x2be421785c90816 0x76423883bd03b2 0xd3e1de8a4e83b3 0x2f0c1aa86b90ed5) (w 0x2c543e0440b869e 0x10be40f885508f2 0x1b8a21bc6671381 0x14cc4908a9d084a)) (q (w 0x4bc21784370efe 0xf2c3bd876d0ed6 0x131c24e8471067e 0x184c3bb8a070ef2) (w 0xd3c117840b0f06 0x284419783bd0656 0x284c453422f83b2 0x3cc09181250e1e))) (q (q (w 0x2cc50880430092 0x76411780d5065e 0xd3c6628774869f 0x764059822f01aa) (w 0x7642218a10845f 0x125424b8c68869f 0x28443018afe8817 0x8bc1a787750816)) (q (w 0x1daa0ecc3bd03b2 0x49c494822f8d5e 0xd3e0ec84130eea 0x394384812b00d9) (w 0x1c3c3a7876b042e 0x2a4448f83830efe 0x49c22189191186 0x296a036c0d5090e)))) (q (q (q (w 0x4a4588442f91ea 0x104c03687748a9b 0x1fc621406d83b2 0x246409087090706) (w 0x25c02a84870886 0xf2c3b689e10136 0x49c2b780f700b2 0x104c3ba854d0e1e)) (q (w 0x1daa03fc34f03b2 0x1534387807f0256 0x1fe0ec84130eea 0x36c1358a650641) (w 0x1b403f80ed01d6 0xef41e5876d069e 0x26ec40f8b8680db 0x1fe3bd876d0556))) (q (q (w 0x26e07b80db026d 0x26438d816d08b9 0x1a4494891f01b6 0x27f432e82590e9e) (w 0x1db43bd876b00fe 0x2f6c1c288c30efe 0xf2c48c8a0b024e 0x25c03a870880ff)) (q (w 0x4ac02a871d012a 0x1e0c22286cf0136 0xe0c50589fd00fe 0x24641c2876b0432) (w 0x1c3c3b6877b17b6 0x49c461877f1522 0x11e420083ef0886 0x764209877500da))))) (q (q (q (q (w 0x17d41798a3c80db 0x2b4c1b986d280ff 0x121204dc3bd082a 0x1c7436740eb870a) (w 0x4de0f985908243 0x566265851f02b1 0x766016835705e9 0x7463bb854703a1)) (q (w 0x9ae17085471589 0x19ca1a7c0bb0ce9 0x2a2c128437386c2 0x148c0bd84f310ee) (w 0x132c29844018c02 0x63c0b688770a32 0xa14190859b05f6 0x1932221c069030a))) (q (q (w 0x3d222ec84f17d6 0xfd45fc44859236 0x36c33b44f39176 0x93c340454d81ae) (w 0x7ce0f982508c93 0x19ce30081810e4e 0x342658b4d0f3d 0x90c6574675878a)) (q (w 0x1c2fb84cb015e 0x2be1e283c10bba 0x2bc12686750a21 0xc52057c4cb0c02) (w 0x9441bc83c181ca 0x9dc006879f0a22 0x132c11280af0bce 0x2dba33ac5f70c02)))) (q (q (q (w 0x19d432480c9048a 0x132c30080af04f2 0x31412340af8bee 0x6cc0af84eb039e) (w 0x17dc11284cb0302 0x4da324c0af0026 0x6cc12284eb0ac2 0x894052867304a2)) (q (w 0xde405780130bee 0x132c32485110f3e 0x73c12340a58c02 0x19d62fb815f09d6) (w 0x1f8a357cc250f19 0x1abe35787d31696 0x19d40d983c10ce5 0x1e7c2888379014a))) (q (q (w 0x3400980af0c92 0x29611284cb0c02 0x91c0d983c9132d 0xc545b78561066a) (w 0x17dc002816309d6 0x12cc65584e8815f 0x1644152855d19ba 0x144402883110ce6)) (q (w 0x89430081830f3e 0xc462658b670bee 0x1bac1e0c9850dfd 0xc4605283110967) (w 0xc440b18b6f14d9 0xc462fb82250996 0x4ec07488510e91 0x1e2a35cc3110c93))))))))) (q (q (q (q (q (q (q (q (w 0x1abe35c86af01ba 0x1e243c6839314c1 0x16a4047879b0922 0x19d43c585730b56) (w 0x2dbc1788027005a 0x1bb40b184ef09d6 0x145428781830702 0x132c30086af05f6)) (q (w 0x1ae405285f7044a 0x19243a645ab84a6 0x15cc14881b28c93 0x2dbc1788675048e) (w 0x58c05784ef09d6 0x1c9c09e818305a6 0x132c30085110a1e 0x2be05285f7044a))) (q (q (w 0x132c0af8b6f0ce9 0x12e233ac5f7044a 0x13a4357c5a70b52 0x10d4218832f05ea) (w 0x16ac13b85e70792 0x256c12b8251083a 0x18040c1879f00a2 0x2942fb82250996)) (q (w 0x29425980af0aee 0x12e2259c6750366 0x179c00584350862 0x9d42c485a70b52) (w 0x91c2d5841d0ae6 0x13ac5b7825705e2 0x6cc259816309de 0x17dc11284cb0c02)))) (q (q (q (w 0x19d418880af0aee 0x19cc260879e8623 0x132c18881810b1e 0x2d2a188c0af044a) (w 0x192417d88551862 0x4f439d873710a6 0x180405785770622 0x17dc55140af844a)) (q (w 0x295c41280108623 0x94413b85e7077e 0x894286831500a2 0x288c18881b30bee) (w 0x180405788670996 0x238c37343118b12 0x5b4218c14302c6 0x234c16844358306))) (q (q (w 0x2d5c21a44b389de 0xc4428a81830966 0x219c26585f7014a 0x12ca188c601015e) (w 0x143c0c182d302c6 0x2942fb84cb0a22 0x10d630080af10ce 0x58c260c0df0df1)) (q (w 0x256a2d4c5f70966 0x60c3cf80510ce6 0x29411284cb0b52 0x10d430080af10ce) (w 0x238a028c4350622 0x1b9c169898b02da 0x16a40a1815b02c6 0x132c02880a50966))))) (q (q (q (q (w 0x23ec39e40af8bee 0x214c27782fb05b2 0x29405780090276 0x2be2fb86010996) (w 0x56e30083131681 0x2c14885890ae5 0x189c178824709d6 0x17dc26582d10062)) (q (w 0xc4421884ee8623 0x60433a81b31122 0x2d5c287885302da 0x17dc11286010a2a) (w 0x1440ad80af014a 0x18f42b943118996 0x6cc2f38181193a 0x91c00588910786))) (q (q (w 0x13bc2758b6f05e2 0x180433a82d302c6 0x2bc05285f7044a 0xc4418784cb02b6) (w 0xaa458440a580a2 0x2bc05280090276 0x17dc265805102b6 0x296074874880a3)) (q (w 0x1d9a057c2530f2d 0x146c05740e9848a 0xf0c45e40af80a2 0x2c17888b88623) (w 0x1b3a218c5f702c6 0x1d4c38e8651106a 0xc8418f838711f6 0x1c4221ac09705b2)))) (q (q (q (w 0x233c1c1835d00f2 0x12ce1d28ce686bb 0xc8c1cd835d0e19 0x11d430384b31236) (w 0x90c0f281b303e2 0x9dc21a84f102be 0x15a403882ab0c22 0x94c59b85e7067e)) (q (w 0x6bc07283c5002a 0x132c30083110862 0x147c28e85f7044a 0x142417d851b014a) (w 0x13c187831300a2 0xc8a0f2c0af07de 0x147c388839b1236 0xd76028825305f6))) (q (q (w 0x1a042f380fd0c45 0x180407283c5018a 0x10d62fb82250996 0x2c743cd88130f19) (w 0x9fc147832f0206 0xb4c0b180cb048e 0x894129835d086a 0x14428d80a50bee)) (q (w 0x2bc0f2832f0626 0xd7659084f08207 0xc7c09683970eb5 0x424190891b00d2) (w 0xc42f3843d0866 0x13c41e182d903b2 0x132c30081630016 0xbec28f85f7044a)))))) (q (q (q (q (q (w 0x40c057830f00a2 0x10ec07484f08063 0xc40d782f5078a 0x17dc11284cb0c02) (w 0xc608180af0626 0x2c8412380c516a1 0x894081803109ca 0x14428d80a50bee)) (q (w 0xc64e581e50626 0x17dc12182a506b9 0x94c01887ae81d3 0x8c42b40319396) (w 0x1a4435d82eb0002 0x122c081c6ad0d3e 0x23ec4678391070e 0x1e4c3a8878b00d2))) (q (q (w 0x133c12980af0f0a 0x14417d851f09ea 0x2a0f2c0310796 0x1fc273843306b2) (w 0x11c41f542438bee 0x3945ad843b05da 0x29a42f3824305a6 0x794189830f077a)) (q (w 0x89426586010062 0x14428d80a50bee 0xfac23786228063 0x79621e83bd05da) (w 0x15ac12984730c0d 0xdf40148623054e 0x10f420981e5002a 0x2d6c29e894d0822)))) (q (q (q (w 0x14428e851b01ca 0x8941de85e70062 0x7962fb86010996 0x2c820d7c1af0df1) (w 0x139c123863b06b2 0x90e2fb807f02c6 0x146459b837d026d 0x180407381830822)) (q (w 0x90e0688242854f 0x90c0d780c903c9 0x18041de85e7054e 0x146c2fb82250996) (w 0x91a0d7c03100a2 0x7962fb815f0546 0x6cc014818103e5 0x146c05282250c02))) (q (q (w 0x188a0f9c03100a2 0x14f421e81f303ca 0x24c4064822516b6 0x90e26586010bee) (w 0xa9e2bb8bd30f15 0xc412782eb8a32 0x18040d7824304a6 0x9d412342438996)) (q (w 0x141c0c680290286 0x17dc112860102da 0x30021aec03100a2 0x1bb40d282f314de) (w 0x1a45a4818306ba 0x14428f878b0ea2 0x8942f38243035e 0xd762fb86010996))))) (q (q (q (q (w 0x10ce31183350b21 0x295c51f846f07d5 0x11401481b30b1e 0xd7430e861f03ca) (w 0xc4028851b014a 0x132c11285e7035e 0x14743cc85f70c02 0xa9c01441e580a2)) (q (w 0xa60d780310c02 0xe4c3c688e11625 0x1a407b8123024e 0x147c3c5875101ba) (w 0xefc12181af00a2 0x16420f2c32b03ca 0x57c2b642a78356 0x94c0f2435d8bee))) (q (q (w 0x23c1c980f283cb 0x914278835106b6 0x354021804904a6 0x146415381f3168e) (w 0x2cc068832d0306 0x2942fb860103ca 0x90c01880510a36 0x132c176835d0656)) (q (w 0xc426582ea8087 0x18040c18253035e 0x15ac14880288093 0x139c28b8253048e) (w 0x12426080d102c6 0x17dc11284cb0086 0xa612180510a36 0x1d9a021c0cb0981)))) (q (q (q (w 0x942024c3c50b62 0x7ca047c519026e 0x122065c28f0542 0x17dc11284cb0c02) (w 0x146456482508093 0x3a4013808a81a3 0x287428c81e903ea 0x1e3412788a500ea)) (q (w 0x1c440918127048e 0x3d405580f70166 0x39c260806902c6 0x132c30080d501ca) (w 0xc428d85f7044a 0x26143c5851f0ea2 0x94c02880290f12 0xd41328cd2804f))) (q (q (w 0x58c0af84c103e6 0x14428d84f50286 0x17dc1128049048e 0x1e244c2878b0f26) (w 0x1d4406580690052 0x2bc01380510a3e 0x1804068404984a6 0x314021408b844a)) (q (w 0x12404581830087 0x1e6c018851b0996 0x126013825300a2 0x94c028851d0f31) (w 0xa9402182468117 0x1d62021c4c102c6 0xd72057c757130a 0x7cc00a82a3174a))))))) (q (q (q (q (q (q (w 0x108430f84af092e 0xf144a685e70822 0x22c01387b50622 0x1474018802904a6) (w 0x8942fb804900a2 0x23a062c6010996 0xc4421884c10306 0x94c04580270f6a)) (q (w 0x124028851b0062 0x180426582250bee 0x15243c4408f818a 0x191a065c64f0c32) (w 0x32a068c641096a 0x34427282470166 0x141c12882a50556 0x13c31282250aee))) (q (q (w 0x177424e835f07de 0x25943008411075e 0x1ed404784970812 0xa41298049004e) (w 0x22c02880310bee 0x14640c180428197 0x146c01880cb0087 0x8942fb804900a2)) (q (w 0x32e06286010996 0x32c21089870085 0x22c01387b5011e 0x1474018802904a6) (w 0x17dc02480510a36 0x31430084cb044a 0x17d452b84e8804f 0xc617088b08053)))) (q (q (q (w 0x10e1d984470859 0x12622b846318dd 0x2142028c2671929 0x22e2ae8c5b1752) (w 0x311a047c3a90755 0x2ffc316832108ee 0x36c08e80430582 0x1dac36680f701ae)) (q (w 0x207c299857f0b02 0x1db43bd8613109e 0x943c189fd130a 0x208a062c64b0ed6) (w 0x1b1436386ad188e 0x1dec24689db061a 0x15e42bf89850eda 0xf4c49440cb903e))) (q (q (w 0x165c605862d0e9e 0x23dc19083230eee 0x1f042bb86130196 0x943b540cb8b2a) (w 0x314065878301a3 0x32141d983d8818b 0x32e36286c90d5a 0x2daa074c9f307b5)) (q (w 0x47644088bb068a 0x207c0afc1e1109d 0x6be45f80a482c7 0x80a0f2c51f16ed) (w 0x17ac14c41f38786 0x90e32b87b08407 0x24e2122c3bd0acd 0x19745e5428f8bde))))) (q (q (q (q (w 0xa6629a855a8523 0x142150c30f12f5 0x14dc3c340518a6a 0xa9e2e98cdc8547) (w 0x1eca175c4cb10c9 0x2d467e435185c2 0xd7632e8d0c86b7 0x2e1a070cad901c1)) (q (w 0x2fc21c43438686 0xe560c28394877f 0x25404681e70105 0xa5408081ec811b) (w 0x8b407f41018c42 0x79e22d872081ff 0x171a0f6c00b0981 0x155a1e1cb91185e))) (q (q (w 0x21b2204c8bb16c2 0x184c526442d8372 0x18c2218c69f0dbe 0x109431844358896) (w 0x198465044398c2a 0x10f61c785988877 0x36003800d00e1 0x2b02237c7af0f11)) (q (w 0x31c58b44778cb6 0x12ce2928b04895f 0x12d64c280450f91 0x12ea272c0250f21) (w 0xe22273c3a1092e 0xb7c3654507868e 0xfdc47f8701076e 0x213a164c2c90716)))) (q (q (q (w 0x6ca16fc36506c6 0x39c59b450998da 0x178c11585088a2f 0x1da402287568a13) (w 0x7740f085028a7b 0xc8c4ec832083bb 0x71e3d681c68a93 0x240a2adc0cb0619)) (q (w 0xb64456456784ae 0x115622a85488adb 0x2ffa2c7c3150d85 0xf6c1eb83b3076a) (w 0x31441a588968b33 0x142a2d4c2e107b6 0x10761e5841d12f2 0x142e223844f1435))) (q (q (w 0x28fa107c20f0f15 0x197c30e8b851312 0x24a4091878b1112 0xa94236820f083a) (w 0x1f543f189790ee6 0x25e43b984cf0076 0xc3429987de854b 0x12ec065866708f2)) (q (w 0xe0c1b0803f0986 0x1f6c3d089f711f6 0x4bc07a82a505c2 0xb841ed8441089e) (w 0xec3ea82a500d2 0x10744bc8773099e 0x321453940cb8f16 0x32e10780ca854b)))))) (q (q (q (q (q (w 0x83e07987bf01f1 0x21b220ec06d0ee5 0x58a2d5c5551876 0xc5c4a545dd88fe) (w 0x1b44fb87708bc7 0x216c0128775072e 0x1dac3c189030f02 0xc6c35488768c0f)) (q (w 0x7bc64f462185f6 0x1e7c03a80770e12 0x44408580350a1e 0x110438782a5098a) (w 0x135c1c380b304fe 0x26a40188abf11f6 0x14c4478884103a2 0x6143b6872b0246))) (q (q (w 0x17fc4c285470b2a 0x68c2678607057e 0x1dac25886050796 0x2ff436741a38ef2) (w 0x1db43bd86131402 0x151c17381a31882 0x15c1c641a38c0e 0x151c50c81a30eda)) (q (w 0x181c494806901ee 0x7460d18771083a 0xa3449041ef824e 0x63c34a8176851b) (w 0xfdc01f80ef0cfa 0xa345fc842707ea 0x2a542d2895506ca 0x151c3b6877b0d0a)))) (q (q (q (w 0x1dcc303830b03de 0x68c3b881d100da 0x271c60e89d681df 0x1dec07781fb03fe) (w 0x62419240ef8c0e 0x2fe451b89550a0e 0x1dec30988bb091e 0x181c2a3819f0eda)) (q (w 0x68c3b8806d0ee6 0x13ca0bbc0ef03de 0x61426785310c42 0x2a542bb86050b2a) (w 0x306c2a385a512aa 0x1dcc0f780ef02ee 0x1dec0d1877100da 0x1dac25887790eda))) (q (q (w 0x61c30340ef8c0e 0x494500417781de 0xb744aa8324830f 0x68e17783e48313) (w 0x12ca0e8ccad097d 0x173c0e341ef8bd6 0xa362bb8b72838f 0x155c62042a5954e)) (q (w 0x18c215fc6f70652 0x14630988bb00a2 0x20e416ec0dd07f5 0xd9624782930f06) (w 0xb240288c89108d 0x122c4d58bd302c6 0x1db43bd80dd0922 0x1d3c27a80690c26))))) (q (q (q (q (w 0xd9463e82930f06 0x9b404e869a8593 0xfcc36783c301ea 0x2f44327861707e2) (w 0xbec28c8577109e 0x184c27a876d0ef6 0x1ddc26582930f06 0x4745438102813b)) (q (w 0x2912081c06911f6 0x15dc221802317ca 0x16543b6830b109e 0x1a40c684f501de) (w 0x124448182930f06 0x40c182809d02da 0x31f43a7806901de 0x13d43b6877b06e2))) (q (q (w 0x261414987830c02 0x1744284409d8592 0x196408d80f681df 0x1e0c081c855109e) (w 0xc8416c8c5f04db 0x13d44e282fb00d2 0x1ddc28d85950e9e 0x280462380508593)) (q (w 0x213c249811b055e 0x1b43b8876d0ef6 0x10844a640518e9e 0xa3c0458627166a) (w 0x240c2f78c5f10a2 0x146c0ad859509ea 0x2152045c7770996 0x1434045878300a2)))) (q (q (q (w 0x1462bb806d0592 0x7ec0ff848708b9 0x26cc5f3859f05b6 0x1dc43bd8775072e) (w 0x9b2045c06900da 0x1a43b5808b004a 0x1dcc2bb80510efe 0x14663e874f013a)) (q (w 0x40e3a780690205 0x171c31882690d35 0x132405b83d307a2 0x46436586cf01ea) (w 0x13d43b6877b091a 0x3142bf86970c26 0x1a403687710206 0x2743b98c7d0e9e))) (q (q (w 0x3d41e989f084d3 0x9a440f877b022e 0x40c2218069018a 0x144300877f0e9e) (w 0x2743b9806d0ee2 0x27c2062c90318fa 0x3143ba844b090e 0x1dcc03687710ef6)) (q (w 0x1a3c5a940c5813a 0x121c0b684a7148a 0x15fc17d82e30a32 0x22c1cb88d11366) (w 0x3143c180250eea 0x1db43bd877f0ed6 0x1d3c03484cb0c02 0x1b43b8877700a2)))))))) (q (q (q (q (q (q (w 0x22e63e809d0ee6 0x1e0c34782df057d 0xb6c171885102ae 0x233c1908143036e) (w 0x5b417d818d031e 0x165428d85110a1e 0x132c02880690116 0x18043b6877b0eee)) (q (w 0x2743b9806d0ee2 0xe72028cc7d0e9e 0x3dc0c784a3010e 0xe2c186803f0082) (w 0x1a7c38086c70dae 0x23ec1b086cb0d9e 0xb8403489f71016 0x1dec043c2e70c26))) (q (q (w 0x1dc40bb84f50eda 0x228a045c77300da 0x1b1c5df830d12c2 0x275436586cf0dea) (w 0x1dd2062c9b106c2 0x1a447d80c501a2 0x22c3c188f11082 0x1d3c02884cf02ee)) (q (w 0x1dcc036877118fa 0x13d43b6877b013a 0x22e1d484ba80a3 0x321204ec5ef1541) (w 0x1c7407c80f701b6 0x3164e983290d9e 0x3464e4843d01d6 0x113425383450c59)))) (q (q (q (w 0x55e46b822e8207 0x3420bbc77b13e1 0x1db43bd80d1824e 0x55c3b9806d0ee2) (w 0x6de0288a4682af 0x14b4387855f0ec5 0x111c0628259024a 0x1db43bd833f02ee)) (q (w 0x6dc3b9806d0ee2 0x1e0c42785830aee 0x1dac0ab8775004a 0x5de02887791206) (w 0x12fc06283a91485 0x1dec220844f088e 0x102c4f880c58eda 0x1dec427858302ee))) (q (q (w 0x1e0c02887790cce 0x1dc43b58775004a 0x55c0db877300da 0x27bc16d828482ef) (w 0x1d3c29684cf1412 0x18c431681c104b2 0x11e4249848d018a 0x16543b6877b02ee)) (q (w 0x1e0c02886130cce 0x240c3b58775004a 0x6dc3b9806d0ee2 0x1dd43b5812f02ae) (w 0x964051406d82ae 0x1dac0ab877500a2 0x124c29f406d80da 0x1682051c48d0236))))) (q (q (q (q (w 0xabc160885f085a 0x185c2468493055a 0x1dec30987c1105a 0x943c187790eda) (w 0x144036877f0ed6 0x1de429981570eea 0x1dfc3b580250f06 0x55c3ba805100da)) (q (w 0x314417d854a80a3 0xa3c42c406d921e 0x55e0328c20818b 0xf620bbc46715ad) (w 0xdec62741b7912e 0x9a632d887c845f 0x9b62f88b81169d 0x1f0a15fc34711f1))) (q (q (w 0x104c4d240cb8196 0xc2e32d88828593 0x24c459b82a7026d 0x5f43d1822d01ca) (w 0x180439781590fea 0x17d4605851f0996 0x94209bc78903ca 0x5f43d1822d01ca)) (q (w 0x1e2a0acc51f0c02 0x193c15581590922 0x15dc39786130c9a 0x4dc3cd878903ca) (w 0x1cd209bcc0b06f2 0x1e620bec5f506ee 0x4de1e5825d026e 0x25120f2ca070981)))) (q (q (q (w 0x118c0d142a792d6 0xa5e14b805086cb 0xde63f189850fa5 0xdee06680c70981) (w 0xe3602289850f9d 0x30321e1c281137d 0x23041f243d1825e 0x1421e9c4410c56)) (q (w 0x394260425384a6 0xb6459543f181ce 0x4bc5e343f58a8a 0x102e10c871687f7) (w 0xcac333849b07f5 0x17d451e43fb865e 0x21b40df8240883b 0x12d43ec44218506))) (q (q (w 0x110e40187d4885b 0xcda22ec1450319 0xd6455543378176 0x132c684889f05e6) (w 0x17ec49884c10a3a 0xa2224dc4cb0bd6 0x93c4c344b18ae6 0x974147897e8967)) (q (w 0x224400544b5804e 0x6cc0b2855f0456 0x33cc0e1422b8512 0x8ac2b0816111ce) (w 0x17ec57a841b11ca 0x147451180270bd6 0x12d43cd86130e5e 0x2b3a0e1c25b0996)))))) (q (q (q (w 0x56c313822d078a 0x1e2a115c51d0996 0x188c115841b96e6 0xcc17a81a5065e) (w 0x169c47384eb0512 0x15dc24e85eb0386 0x132c28e8aa70b12 0x12d43cd844b004e)) (q (w 0x106a0e1c25b0f12 0x14745538577082a 0x106e26583e10f36 0x23340ad80a90c4d) (w 0x239c27582f316e6 0x1e6c20d8af50b4e 0x15dc0e183e102fa 0x9742f5872f0b12))) (w 0x96c28e84cb154e 0x5f6127840c8153 0x1e6c28e84cb0549 0xe1c0270526)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(6,11275493513),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(18,16980385985),(19,15504023733),(20,71335183677961896652873934),(21,98967322140813),(24,59380406648917),(27,463926293533294599),(29,1026920227353051177),(33,563001636575420442),(34,139102516093015),(36,8302030245798761267240),(37,13825794191),(39,876630),(40,1474612),(41,9076770979996205637767),(43,47831507533831),(46,29139809861637),(54,609133602644171254339820191764),(57,22542538678277),(61,6375858196),(62,8188207151),(63,8449599695888791535749),(67,2535578531065556538664540762030121),(68,67076719501344),(69,72846082666534655126405265),(70,62871743399174749788635270),(71,9445818456959444811921),(77,9187478468785342161058),(78,9335178527112722612397),(79,490947890089598984),(81,32040039484009432142569513),(82,1966243),(83,66498963705999737239019660),(84,1121528813870424161),(85,2751643665),(86,1085494519158989007),(87,117661972627496),(88,7748474768760792842387),(97,68726255132717),(98,633901773564576426994425036968),(101,963886875268530217),(104,58280626528322),(111,80273342496881),(112,218259367059460),(113,141304224686200),(116,32039928803546090068017158),(117,6510207008),(119,8892362066260640735394),(120,73752592532275835101782037),(127,120406590783635),(128,986394433817002146),(129,563017030140936269),(130,9445872500154771898583),(134,1035947775090065607),(135,76472970819332340091879457),(142,8389238854),(144,32039854985043497655091209),(153,170161456337575601869779096912309474443270),(154,55531914567716),(155,69823915650906728737087654),(156,37782953708079925550268453),(160,77379554481079015601078406),(163,1040450275608535175),(166,9003056068993060839629),(169,10773132750418941878276),(170,10773348923201055662084),(171,180241),(172,571997517085974353067828854916),(173,1044962122311327879),(175,68725785485359),(177,8389378095),(178,810742502202318980),(179,1121523314164293729),(180,279807395833728110513388732462),(181,1026919682631049348),(186,32038674249289998237229062),(187,8302034751048126169233),(190,9076770979996205891751),(195,1787975785739788305),(196,68726255362056),(197,12148088995),(201,1751936540138848260),(202,1040433780048076967),(205,77379554463065167384281233),(207,68726725271643),(209,8117540287063461625989),(211,1463717712080592900),(214,68726724976693),(215,139103590449315),(216,68723436593188),(217,102266259734690),(219,262468980880201815603684622340),(222,486444289657118765),(225,9187519006128246366295),(226,46732801212424),(227,74357977846845786507894990),(229,626473226745202411854532853780),(232,633893310308972252761967747154),(234,77378373754329416970027168),(236,14228693133),(238,56629546967087),(239,59380540940373),(241,16913473660),(242,594281042293027106007618306180),(243,8892344075504651468993),(245,11275272232),(246,8855419053362740609158),(247,1121528813736173783),(249,9076811514592278274183),(257,9187586566722210693313),(260,1130522268155822230),(263,15089828501748629897236),(265,20771378196846996932004104412875571244),(269,262472607915924088123531010080),(273,563009333827764284),(275,139103723774005),(276,16711991398),(277,75567051244920453209825445),(279,15436669071),(282,980482667179540401472563265577),(289,9335174029560744943764),(290,8449622213886928781460),(297,1581108),(303,604186376475573839181181763732),(305,136352328122421),(308,76473450493253093336817872),(309,563012082606972948),(310,77380587498746593379098772),(311,68727060865116),(313,623988277804270929959900577932),(316,9076897086833086128283),(317,563017031214342189),(318,26391030841351),(322,5369266217),(324,604186074354943536044875022504),(326,131400028921943),(327,76473450461726243993059496),(328,76473561187221734990135458),(329,139103724535895),(330,106115557081250),(331,12953559092),(332,37480722248663321169739820),(333,67077793366063),(334,5030646720749089049756153724919879),(336,70126220951342823417462991),(337,33854018585804027250196524),(339,62129319952454),(340,1099005867796832419),(344,1139536064345866327),(345,62128715849790),(347,67077122302031),(349,77380587521203009266982932),(351,68727664648261),(352,309519165997544756919495245870),(353,1157564203730337832),(355,80273342496835),(356,9445746396066402181280),(357,6107619350),(359,224307217989731),(360,887298196832829572),(361,896305396087570564),(362,950348591616016516),(363,124804368744580),(366,6308945990),(367,8389271631),(370,7382745135),(371,68726255427661),(373,9187559539626887987366),(378,116561924366468),(379,125358017388676),(380,125358554259588),(389,76473450434700799750308045),(390,12027736550504854511622),(392,76473634987712128990503090),(394,117661570228358),(395,126457663250566),(396,414377900465856583),(404,15053020595190753755202),(406,923326993851793540),(408,88255311515560969450618884),(409,932334193106534532),(411,262470492037476332792856092678),(412,986377388634980484),(413,55531041947701),(414,119860593524899),(417,307041169708493863709477290050),(420,8892393620597372223599),(423,1769950940997263366),(424,55531511914532),(429,3557064723),(430,626471413245720453040263413920),(434,8302007727800557142149),(437,4058707082415199346758),(438,46732801286166),(439,55528894357545),(440,7584014415),(441,56630687965263),(443,604187585475324561788092661965),(444,138552828133500),(445,131955690741894),(448,16040190086),(452,563017031214661709),(453,13503566162689428013134),(454,1139542655241158743),(457,12886081569),(458,74962403908204791326908433),(469,9445746397716005126289),(470,954843394345042007),(472,47834460618805),(477,13503521126143398363182),(479,77380587498685013277835317),(480,963850593599782997),(481,68725651234869),(483,16106971203),(484,981902380739747986),(486,4501446957881608413234),(488,9445746397715736731841),(489,4381527881580363850244113905917993),(498,990910679573102740),(502,9261364524272049627284),(504,131955824976004),(506,1044961014946766885),(508,123616465476733269268643844),(509,1085491219617390785),(510,16107004001),(511,37783101282031963524636692),(512,8892402627247877898409),(513,1044962118283829335),(515,74357129233564145680179283),(516,901258132033129809413424119861),(517,72846082603469412171366536),(519,6510272582),(526,8449599695888791928980),(528,68723033874452),(532,441403896880578610),(533,14757823148216879308818),(534,1139537163924217958),(535,2743293865888354394973438044133968340188397586),(536,170159960956082823346942273597896275738670),(537,9298289548613519884462),(538,563017030140862524),(539,72846082639509208333557920),(540,68725852823612),(541,75264524615085071063580817),(542,53332018831392),(543,92368640671764),(545,1139533865389334624),(554,247613397882129379983378923524),(558,238715522014035976),(567,14363033792),(571,9335137998564702724284),(578,92368640589844),(580,1002760449472315026431912878101),(581,745559),(589,5111786265404351385595626097647750),(592,2150158270771006118243477641109550),(599,1098999269854716051),(600,41875631369449486008200257408884637864),(601,1076479072627450023),(603,454910295165706260),(608,131951194325124),(614,15436906723),(617,3726688205987186515988),(625,968382232652865668),(626,139103657795686),(627,68010194893611054184792209),(630,1062977070777794724),(640,123709488275637),(642,52232507088949),(645,20771459326487225480858085001590751248),(649,74357129229057795259891720),(651,968378385436033159),(663,76473745650163272652611797),(665,68727060881502),(668,7181492294),(669,46732801286176),(670,6198664521646495924264),(672,307043285808320561773151920194),(673,14647106646730057334788),(676,11953940565910712549380),(678,218257487486980),(679,283753167957860360),(680,9076811516241478590662),(683,13429734148748914294828),(684,13429788193594314162220),(685,17614339962881087095145292428554551302),(690,10804690952),(691,2039860),(694,887264658506293289),(695,2147663877),(696,671095724884533289),(698,1135037413527748780),(701,8892344074404938391697),(702,62129789829217),(707,9335097462319832735908),(711,609139043437913678975182946438),(712,131957436039342),(713,131407076245678),(716,3911124121526621863942),(724,269902968825057839341090422788),(725,68726255534125),(728,76171403532808471092543643),(746,72846304058976641062584484),(747,72241877799447149084442760),(748,414377898989232148),(750,68725987008559),(753,609136020865056176677292982406),(779,563017031214809165),(785,138555311210682),(787,108312969494662),(793,68726725247036),(794,563000534513369133),(795,238713322789208069),(796,4612172462718186045493),(801,9335137994714264248482),(802,1153060608667254972),(812,8389509143),(824,62128917176352),(825,8560329707621182726294),(827,1787965337157812228),(828,1842008535035191302),(829,1751958533056086060),(830,1823994134176776196),(831,1842008532686258180),(833,6510116881),(835,544758907138594382882588139556),(837,3252517),(839,3350821),(841,3252519),(843,68727060734029),(844,1769972931565568044),(846,1783483730447679532),(847,14352044320389790793794),(848,1819512527466643500),(849,1842030525603495980),(850,20771337619641134942900394858547036164),(853,3350833),(854,14499618272979467206722),(855,72846599242925462586622168),(856,88859811116179601865359365),(858,4501505510174121058354),(862,3252549),(863,3318085),(865,74357793388417197140459718),(869,14942340130748496445506),(871,14610298737421724516418),(872,218259904036963),(873,1121517267924459668),(874,32039854985043497655132164),(876,3318097),(877,72846488539933675336818864),(878,3318109),(882,80273342496875),(883,756685010740740136),(884,1026900988382969956),(885,954843394345042004),(886,105562915258500),(888,1134987379439861884),(894,604184865318429918686031954053),(895,963850593599782998),(898,1035908187637710950),(899,1008886589873487968),(901,9445872508950864920789),(905,486444288650321940),(910,218257487446025),(911,1139543212715319489),(912,8892344075504718577857),(915,1071984270167023791),(920,64986883981667981049733140),(921,454900949786730532),(922,119860593524928),(924,1117010915222388856),(927,59380540940356),(928,563012082741010452),(930,1824004582758588422),(931,454900949786730537),(938,2150098844208105591415721020260358),(945,8892402629996791210129),(947,118207835963539),(951,1117012568181407864),(958,4612140932571314167849),(970,67627347927078),(974,9445872508950931841197),(975,1044962122311188646),(979,77380144857964065217847501),(980,138553766846531),(981,77380587606848379947810983),(988,9076870068535266394263),(990,1116972980930379896),(998,4575269945379467411500),(1006,56631426015279),(1013,9335178535360133824705),(1018,1139528366354800724),(1019,2150158270771006118241827769647143),(1023,1121523316177797284),(1024,68725986926624),(1025,1139533859148005463),(1029,68726255476821),(1031,77380144799411771899838671),(1037,56631157776466),(1038,1139548160517644476),(1039,8389378110),(1040,14647097636781151133702),(1043,43985028784149),(1044,46733271146546),(1046,68727060881470),(1047,47831507435527),(1048,8117549265121833009292),(1049,51682885394454),(1051,633901773380059439514133176481),(1052,8389255239),(1053,56630687858729),(1054,8389361724),(1055,8744711522236567945300),(1057,141303955292256),(1058,60480052568134),(1059,2271904730338006202848682145497134),(1060,9335174030110970544343),(1061,9445854497302006997205),(1062,68725651497020),(1063,8389509214),(1064,1139543212379906212),(1066,8389509182),(1067,10847144905045612494854),(1068,9445872508951536042172),(1071,262470492037476332793191841836),(1072,9187577559523090243800),(1073,55528894136325),(1076,62129319952446),(1077,1139529467276443796),(1078,8389492796),(1079,130298906689604),(1080,1153060607593439420),(1081,9445872508950931939516),(1082,1153060609002676412),(1083,1071984270166769830),(1084,77380587354569826074599492),(1085,6308978750),(1087,6308741171),(1090,46732801359908),(1091,46733808001044),(1093,16980090932),(1094,269902968640626434002379194434),(1095,454896551270432809),(1097,534854477731978009061391564837),(1098,1062977070777933987),(1099,32039670540121858879045636),(1100,2150190453584585897409895756611588),(1101,623995533130310267332200071364),(1102,9002970490152766119957),(1104,4612194984565687156772),(1105,55531511914578),(1108,1085494519158988935),(1109,77380587606848379209236642),(1111,56631426146372),(1112,486444291267928132),(1113,1139534415213011077),(1114,9076897086833690337467),(1115,6510313552),(1117,8389492828),(1121,62128917299232),(1122,125357211164741),(1123,62128917282848),(1124,515045322516465976012119834758),(1125,50583239565348),(1126,16711860310),(1127,5369282601),(1130,454916894853079117),(1131,6510272553),(1132,8389402686),(1133,5838807072),(1134,16711843924),(1135,9445818439365111021713),(1136,123709890871488),(1138,604184865318429912086009036892),(1140,16711975012),(1141,67076719501380),(1142,6509895700),(1143,53332018634793),(1145,16711483432),(1147,55531042029576),(1149,4698177577),(1150,9445818464106941120593),(1151,33853686508386851798302724),(1152,13429734148748914294845),(1154,12818792558),(1155,563009333223923732),(1156,4612194984565687418948),(1157,9335097462319832473733),(1158,563003285440069692),(1160,2292162378722577750531410277908526),(1161,9224480056518695862439),(1162,2150170653798176453410861072367660),(1163,382843355278901268),(1164,794704),(1165,11275468809),(1166,843863),(1167,2751725590),(1169,14647178704324095262724),(1170,1121514519010779269),(1171,563000534983155732),(1172,2751725588),(1173,604181237950603217833564741682),(1174,55528894308390),(1175,74357424422003927749927046),(1177,127006479278120),(1178,76473745654672370307825840),(1179,999917878962200726),(1181,46732801130504),(1182,62125158727697),(1183,3221561382),(1184,633901773564567414845756317716),(1185,126457864577158),(1186,67077793439838),(1187,1121523316177813670),(1188,8523409190731657134287),(1189,9076811514592278274246),(1190,118761685827731),(1191,7584096348),(1192,8302025731202809495692),(1193,563009333827960868),(1195,9445746397715535364256),(1196,1026926273861664788),(1197,131957435981998),(1198,33551491928950896100589612),(1199,925793),(1201,1153060606586691777),(1202,67),(1203,62129655570480),(1204,77379554490089513994952849),(1206,77380144799408473029337248),(1207,9445746396066469306528),(1209,138552827412575),(1210,76473561164703736517214302),(1211,62126970511368),(1212,55531041890345),(1214,9076811516241478590614),(1216,139099160354837),(1217,68726725288027),(1218,712789),(1219,1076479072627450006),(1221,8892371100950437871782),(1222,1787965338097434628),(1223,2617507847),(1224,136898996650116),(1225,9445818464105330507885),(1226,69823657410009289765077124),(1228,62129655119889),(1229,72846082459336082153635976),(1230,9445872499604612448308),(1231,131957436031150),(1232,1139534415213011092),(1233,6510313551),(1235,9076838540037124833391),(1237,8389320766),(1238,4612194980714644938793),(1239,6973432271944817221673),(1240,55531042119757),(1241,62128917086216),(1242,121510330744965),(1243,382843355748802580),(1245,6510305342),(1246,8187682863),(1248,77380144799408472895103136),(1249,563012082741321796),(1250,1044962122512515238),(1251,68727060865084),(1252,53332421550112),(1254,7382483003),(1255,1139543212245655733),(1256,50583642480660),(1258,53332421550148),(1259,3910984495093021786156),(1262,77380587593326032837787810),(1263,9076811514592278274198),(1264,25389877416323669033009156),(1265,307041169708493863709275947074),(1266,62129320009766),(1267,3221561380),(1268,11073355817),(1269,1139529467276443829),(1270,75264524615086170844102863),(1272,563008233846571060),(1274,9261310487124506099878),(1275,55531042111529),(1276,130299712094288),(1277,508960089911697440),(1278,770107),(1279,794683),(1280,1787975785739788320),(1281,29140346839060),(1282,66498890031626629103747220),(1283,8523368657784918950023),(1284,2271899778577775274351287710793772),(1285,794716),(1286,307042983687519092713074475052),(1287,13355319304),(1290,2271899778577775274351287710793789),(1291,33853833920188962826453008),(1293,2271892347914856037619194541916176),(1296,548905),(1297,1085495069049110703),(1299,1135025313731870844),(1301,56631425687559),(1302,62129319952475),(1303,59380540940324),(1304,876638),(1305,137996293431393),(1306,307042983687532610109160570924),(1307,55531578957860),(1308,901257829432690476438627319828),(1310,9003002018100078477460),(1311,981902380337037398),(1312,74961592143371466978656376),(1314,88255274414892394825711620),(1316,74357719596934553157623974),(1317,56629412298759),(1320,7674638256168252850309),(1321,73752887684684622807072900),(1323,1031444175731146949),(1324,14942340134597927993410),(1325,14610298741271156064322),(1326,139104395829441),(1327,52231030439944),(1329,1085473625552068770),(1331,2535581006945413721473508165828671),(1336,8117490733720645304465),(1338,436893149622231072),(1339,53331616104480),(1340,15089670863666976956420),(1341,68726255534157),(1342,130307430326404),(1343,12027736550504988786756),(1345,864784046986764425),(1346,4612176961917619044372),(1348,55531511914501),(1350,138555311210687),(1351,53332622442513),(1352,6510329873),(1353,68723637755927),(1357,9445872513900143747292),(1362,6493974569610265034833),(1363,9187550532977523703905),(1365,1121526065091354820),(1366,9076770979996407218326),(1368,1121523316177813639),(1370,50583239802933),(1371,62128715882575),(1372,262471701406067351385574752260),(1373,10810269458237556883522),(1375,7583858705),(1377,972895731307823239),(1379,52232909922324),(1382,12952707139),(1383,9224493560170953719986),(1384,9003002018649834406021),(1385,9187469459386929922181),(1386,7248584771),(1388,6308945987),(1394,1153060608667197633),(1395,252559716803036370987714134020),(1396,9335065929974743187604),(1398,9076770979996205965462),(1400,9482766001496598986958),(1401,609134207402535274839065378966),(1402,1153058409308528856),(1405,9445854496203099398360),(1407,9076798002144061571207),(1408,1121518367436087431),(1409,72846340682231216505757705),(1411,9335137996365948010660),(1415,1139543212782297220),(1426,7674768869354546274440),(1427,8892253978219376681096),(1428,32040297616812779986280454),(1430,1117020816129425449),(1431,1107983376009314367),(1433,712771),(1434,9335137994716412084412),(1435,968378385436033174),(1436,91816133935174),(1437,4501446951832146714645),(1442,15053034108739421585474),(1443,131957436039345),(1447,1153060609606721729),(1449,123314344747336099095494722),(1451,127008962560169),(1452,1139543212715376833),(1454,9335133486711153532949),(1455,7859069662060277170216),(1456,563017029805056045),(1457,4612194981816908029993),(1462,2150158273189152981948456065581074),(1464,122603734704231),(1465,68726859505751),(1468,77380587498685011130130452),(1469,131957302001805),(1470,33853833920188962692194320),(1471,139102718173331),(1477,116561924366501),(1478,9335137996365679403184),(1479,463926291520200745),(1481,6912958551),(1483,140754468642997),(1484,1153060608063275196),(1486,633901773527669423098173849748),(1487,454892702778163205),(1488,56627600588807),(1489,140754468692149),(1493,16711942240),(1494,6912925715),(1495,10804707336),(1500,56630687973398),(1501,62129185644621),(1503,110016824881920224040419396),(1504,9187491977934352736390),(1505,1139534415213011140),(1508,62127776063527),(1511,490917101146767368),(1513,901207),(1514,262472003526792244406432153644),(1515,46733271195701),(1517,53332622811168),(1519,262463237744553761983627837444),(1520,1080990919531282601),(1521,596758434119235748101247860910),(1524,1008926177124515936),(1526,53332153065540),(1528,122060287959187),(1529,454892702778335252),(1530,14315123807345938309124),(1531,7584096343),(1532,262472305979671137239970709570),(1534,67077793480783),(1535,32039855016569794759639046),(1538,712786),(1540,52231030341649),(1541,130857387729065),(1543,454892702644117512),(1544,10133700628),(1546,1342316552),(1547,32989308690452),(1550,6308732987),(1551,83018832584712),(1553,7584145495),(1556,454917444138770437),(1557,46733808074805),(1558,3394583752918373408805),(1563,116005389713495),(1564,10773132750418941878293),(1566,2150190453584401461496005454520324),(1568,68726725238869),(1571,119688268305299409180672066),(1576,55531042127892),(1577,53331481591816),(1578,139103053545568),(1580,1139543212245614785),(1581,9003096605238333579460),(1582,5132024103121443089840328007811204),(1586,8388993063),(1591,981897982156013608),(1593,563000534983155748),(1594,56631627382820),(1596,14315123785353289572356),(1597,1031433179205279846),(1600,106115691282594),(1602,1842018981268070406),(1603,67077793103919),(1604,51132458631176),(1606,141303419248764),(1607,67077793480751),(1608,876631),(1613,136349106503689),(1614,74357830281905344559308966),(1618,9335178533710396661980),(1620,9445872502353861918882),(1624,123709890871443),(1627,5111771407403501709985383521550468),(1629,1044962114592628775),(1630,3136216737647807332357),(1631,2535563671855448907461402672087084),(1632,9150566957442246238328),(1636,4575269946479180365861),(1640,1080990919531421865),(1641,279806489176112752157872160774),(1642,1139534415615606976),(1643,9445872513900344991932),(1645,1103503969262198971),(1647,9335183018066892357672),(1652,508967235126427693),(1653,122608030015634),(1654,238718270792957957),(1655,304565289076457720656460890156),(1659,7584096350),(1666,16712073328),(1667,77380144830941916288123055),(1669,139103053307988),(1674,8117526762517664243845),(1676,125358352932996),(1677,67405252188283597323616392),(1679,74357461319989076585472166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1474265899f154d 0xf542de88e4854b 0x32dc22582d902c2 0x5863c4879b1136) (w 0x5860b0890b18b9 0x584179c9f90511 0x132c5538577054a 0x9743cb8027072e)) (q (w 0xbca0b0c5eb0a3a 0x9741cb81610342 0x132c5538577004e 0x5862f5851d0f2e) (w 0x68414485450af9 0xa963cb85770996 0x16420b0c0a902c1 0xef412e82a1054a))) (q (q (w 0x70c3c58161082a 0x132c55380270bd6 0x163a054c0a90a3a 0x7340b2832b000a) (w 0x17ec55587ff1136 0x58628e84cb0bd6 0x1e32054c25b0151 0x159413941c3882e)) (q (w 0x1a40288789017e 0x226c1ac802f0056 0x7340b289250996 0x17ac28e8aab0ffe) (w 0xae12d8751004e 0x1e3432b84170209 0x59412d85690016 0x1ffc0138aab039a)))) (q (q (q (w 0x12ca015c02b061e 0x145428786c30386 0x96c26585fb0056 0x684258402b8a3a) (w 0xc3c005831112b6 0x17ec125824f128e 0x9c28e84cb0bd6 0xfc417887b907e2)) (q (w 0xac28e84cb0bf6 0xc444ef866c805f 0x9ce178800a8497 0xa240d28af10c45) (w 0x26541e283550bce 0x295c13984c105ea 0x29457a82490496 0x9c12d85eb02b6))) (q (q (w 0xc3c288802f0056 0x132c28e85fb0a1e 0x822052c25b0386 0xa2411581a112b6) (w 0x147426585eb09d6 0x6844ad4209804e 0x1e3432b84b10d86 0x2bd44c3820906aa)) (q (w 0xac01780a50386 0x147426585eb0bf6 0xae054825b004e 0x179c1e48007196d) (w 0x92419a802f8936 0xbac2c884331562 0x12c40d081a512b6 0x132c2f585fb0cae))))) (q (q (q (q (w 0x29657a80270a3a 0x70e3ea82930cd9 0x32da052c3550149 0x10cc558832b0936) (w 0x6840d2895b0b22 0x29427582890066 0x132c2f581c30cae 0x9c12d851d15ea)) (q (w 0x70e0138160814b 0x82614986570fa9 0x12c40d28623005d 0x92418a832b066a) (w 0x294288850f0306 0x17ec57a82090386 0x9c28e84cb0bd6 0xf243118912805f))) (q (q (w 0xbd42588007034a 0x2f040b0832b066a 0x143c01385eb0832 0x17ec28e85110306) (w 0x96c017878d0996 0xf241248ace814b 0x32dc0d280070866 0x60419583350962)) (q (w 0x17ac2fd85150d86 0x1064013851d0996 0xa241aa84b08387 0x5840e1895b0342) (w 0x9c28e84cb0bd6 0x12c41aa81608387 0x17ac4ad81a10512 0x179a0b0c51d0996)))) (q (q (q (w 0xec421987c507ba 0x226c25882d9034a 0x1b0c0c082490656 0x2940e181610a2a) (w 0x147426585eb0bf6 0xac0138051005e 0xac12d878b0152 0xbc149878a805f)) (q (w 0xae12d80270056 0xbe12d84190f19 0x96c3c6841708dd 0x21843c6402f805e) (w 0x17ac12d802b005e 0xf4a015c25d0152 0x52c4a987130166 0x11fc14d885e805f))) (q (q (w 0xe9426140a586e2 0x23a44bc88f28153 0x26b20b0c02b04ba 0x10644748547005e) (w 0x96c01581610f12 0xbe2b3825d11e6 0x1e220b0c6570575 0x1440128161017e)) (q (w 0xefa0b0c0250f1e 0x1d5c23681a585c2 0x14432b81610eba 0xbc0f1825d0056) (w 0x25e43c4416184ae 0x2de43eb41c38f1e 0x2cc028852f0eb2 0x90c23282b104ae)))))) (q (q (q (q (q (w 0xbc0f1865702c2 0x1a1a017c25d0056 0x11043be41618296 0xbc682416182c2) (w 0x7961f881e4805f 0xef42398b7f15a6 0x31c5294209882a 0x113431480a48457)) (q (w 0xa0414189531306 0xa4c3cd89ad0a8e 0x1e4c3c288cd0296 0x14412d8d050f1e) (w 0x9743a8802b04ae 0x11cc36940a584b6 0x9260e187508487 0x14412d825d0056))) (q (q (w 0x294104824b84ae 0x2b4c06381e48413 0x151c4a941e58da6 0x9ce3c7879b0296) (w 0x792144c9790ff9 0x10541de82730882 0x144682802b0386 0x96c10480a504ae)) (q (w 0x29612e825b0ea2 0x228201dc03b00a1 0x25e43f241e58a8e 0x9ce4bc87c48413) (w 0xbe01780a51755 0x2a052c25d0eb5 0x922149c46b08b6 0x95c12e805104b6)))) (q (q (q (w 0xbc29086611096 0xa6e5d5802b0bf6 0xa6c2fd816702f9 0x5f62f6824a82cf) (w 0x2b9a124c4150491 0x924466424b931e 0x96c57d825d0056 0xbc12b805102fa)) (q (w 0x92612e875082fb 0x5f446b82a184b6 0x26d4568417d8536 0x16241878876854b) (w 0xa9411586ec8577 0x51c20188cc8457 0x182c290822b0306 0x14401581c30c12))) (q (q (w 0xbc0be866304ae 0xa3446642a58536 0x14842f083bd154e 0x70c14d86550f36) (w 0x5f4331825700a2 0xaea015c02b005e 0xa9446b88cd02ce 0x5f4290860b0056)) (q (w 0x198c124829b005e 0xa8a015c02f02fa 0x59e0f0802f86d2 0x15d20bcc1791939) (w 0x151c484417d839e 0xef420a83e2839f 0x26d40d142498bda 0x9ec10941a38016))))) (q (q (q (q (w 0x6cc2eb85108427 0xf3c31c4195832a 0x73e2a381cf04d6 0x151c111889303c9) (w 0x88e170875683cb 0x97a0fac1f50121 0x7b212bc5e507be 0x32c3eb41ed8022)) (q (w 0x7b600a81ec8197 0x7b2054c12d0151 0x4b4054896f0336 0x1e3420b878a8337) (w 0x97e38e8a5a83db 0x2fd2135c57f0581 0x8cc1e6428d8d3e 0x17a432b860e8467))) (q (q (w 0xa8e2fe894a8537 0xf8a152c91b0649 0x943b442eb94ae 0xbce35b828685e3) (w 0xc463ae82d91385 0xc5609582191649 0xd5602f80bb01e9 0x44c16f804310bd)) (q (w 0x129c08181c1055e 0x22ec40f86310952 0x121c4fe844b0c26 0x1d94416875e8087) (w 0x170426988848227 0x1d6a1acc0bf0b86 0x1da4012836992be 0x285445d43b18a8e)))) (q (q (q (w 0x184c225811d086a 0xe2a1dfc48308f6 0xe1424f86ad0df6 0xf160668b5e8717) (w 0x1421e4c9850a79 0x140402840cf819e 0xf3e24b89ec879b 0x1c82185c3a30615)) (q (w 0xf4e24b839f08da 0x202c5448abb0661 0xf7622284a88663 0x119c1498cb101a5) (w 0xdde2fa83768527 0xf7e2c089bd0b45 0x259a1f0c65d0f39 0xe441924403837e))) (q (q (w 0x91c028441b857e 0x34e11880d2848f 0x142064c0c900a1 0x17e402844338be6) (w 0x127e2fb80508937 0x14212ac25500a1 0x8c40b24225844a 0x5ae118816a82cb)) (q (w 0x142253c9eb00a1 0x2e8c02844b1939e 0x12d65cb80508967 0x142147c231051d) (w 0x2774028418b8316 0x9e01380508977 0x3172062c2310189 0x95c02844c98462))))))) (q (q (q (q (q (q (w 0x146087805084af 0x2e7a087c2310525 0x1f22118c2e9110e 0x642149c7d10056) (w 0x323c10942e98402 0x184c2a38bfd1882 0xb7c41c832289a7 0x30465e824089e7)) (q (w 0x140608b8a928183 0xdb2283c117103d 0x1f0c05f89290a02 0x1d621bcc02506f2) (w 0x13b21bcc37904b2 0xc8c2e6816d053a 0xb640a185450b46 0x26641cd8395031e))) (q (q (w 0x804033897705d2 0xa760c285950c0a 0x184c6208bfd0425 0xde61bc825285d3) (w 0x21b21cac1450481 0xae613f82b91326 0x1c0c1dd84fb0a91 0x28fc351835f0d82)) (q (w 0x9940808149028a 0x82c4f3818f181e 0xae416281f714c6 0x213c15581e10aee) (w 0x1f6c3908479103e 0x119c01287e30796 0x4bc12c875900d2 0xde439d83fb0cce)))) (q (q (q (w 0xdbc42f41018fbe 0x18c45b082811412 0xafc2118bf91176 0x233c1428a3f1072) (w 0xfec0808383073e 0x127412c87590c26 0x1f7c1e587a10fb6 0x94c01287e306f2)) (q (w 0x99605d8cec8203 0x67c13389bd0941 0x21544368bfd0b42 0xae63098617109e) (w 0xa4e14989850fb1 0x104c1de85f505d5 0x22cc5878bc285d7 0x17440e543bb88ee))) (q (q (w 0x295a0e5c21d0bbe 0x104c5e18aed13be 0x1e41c943fb877a 0x12f41d4866a88ef) (w 0x1c44233812d02ee 0x2fc437688b302ae 0x35420983bd15fe 0x128601585ff12fa)) (q (w 0x1004006c00d1061 0x3d415585770166 0x323402a881f109e 0x4b403c80a9011a) (w 0x1cd41d181570e22 0xac131450988f2 0x1744597881e8a1b 0x17fc5e183e30f36))))) (q (q (q (q (w 0x125439a846308f2 0x14761de84131292 0x194388812d0119 0x34641ab832100aa) (w 0x4dc28e82d905de 0x281c17d850d02f6 0x1cd42ff80d5081a 0xef42098949092a)) (q (w 0x19ac5bf8a82826f 0x2a403c8509011a 0x1c441d28147025a 0x125439a846302ae) (w 0xac1de84131292 0x3404640a9826e 0x48c23b80b3028e 0xe9403480f701ea))) (q (q (w 0x55c05487110ea2 0x125439a8463026e 0xf341de84131292 0x323454d400d8942) (w 0xad442a82770f36 0x15dc07782510556 0x262c6058179080a 0x148c2ff872f0996)) (q (w 0x1002046c1851266 0x1ac1c0808303e2 0x11dc10b8b270122 0x1ae1d181230726) (w 0x135c1ed862b177d 0x1bcc46289590676 0x3cc1ac82310a9a 0x125439a833f0f0a)))) (q (q (q (w 0x343c480bf092e 0x1ac2ca808d0f1e 0x238424b84950e6a 0x1e3a035c255092e) (w 0x15dc12a84d31816 0x20e3c98785109e 0x135c1d98ab702d1 0x1e3c3c288c512b2)) (q (w 0x23605f878f06b2 0x147c0ac815d0b0d 0x954499808d0996 0x61439782ab055e) (w 0x1e5c041879b13fa 0x125439a833f00d6 0x343c48479092e 0x1e3c46289108107))) (q (q (w 0x16042bf87851816 0x194c2dd86190aee 0x1e5c4fe80830ca2 0x11e4006878900d6) (w 0x7dc5c6879a80d7 0x5b42bb818f109e 0x2b9a041c79f0a1e 0x13b41b6814301b6)) (q (w 0xb6417180270abe 0xbec47b83210f1e 0x56c37680970106 0x1a42ff84f50f0a) (w 0x11e424b84950e6a 0x1ac3a8800d0f12 0x151466a863e811b 0x21c26b879b191a)))))) (q (q (q (q (q (w 0x1314265878f118a 0x1e4c3c285db0b9a 0x2b9a048c59509ea 0xdb40a180db01ae) (w 0xb64013855f09da 0x6447b83210f1e 0x1e14041808d05f6 0x24403485ff09ea)) (q (w 0x1d4423c84950e6a 0x343c4849700d6 0x222c322408387de 0x323466a8563011b) (w 0x1e3c0e180870f36 0x1e142ca80830a36 0x1d4427a83ef0f26 0x1ac24b84950e6a))) (q (q (w 0x33ba041c00d0f12 0x19440a285810afe 0x36c08b8cd30ca6 0x9c05f836d01f2) (w 0x13d401580690a62 0x21ec5ff408793fa 0x3e406d80d7022e 0xe1c01380bf06da)) (q (w 0x23dc19088cf0f1e 0x24fa048c0690f26 0xe1c2ce855b0082 0x1e3c46289f709ae) (w 0xbec36184c50996 0x20c3cb80870122 0x1cd419f806b0ea2 0x1e1423c8495092e)))) (q (q (q (w 0x17fc27a83ef0f26 0x24fa035c00d0f12 0x156c26b80410b3a 0x1b0c4d88387098a) (w 0x231429889f711ee 0x13d43c987850f1e 0x1d4403487970056 0x20c13180268107)) (q (w 0x343c485ff07de 0x46404840838056 0x9c05f836d01f2 0x20c17d88f70f1e) (w 0x343c4875100d2 0x15460f40838f2e 0x5742e881950ce6 0x5640d081ab0dfa))) (q (q (w 0x302c6688be1168e 0x17fc265851f004e 0x1b84229408782f6 0x1e1406a893b0e3a) (w 0x9442cb89048123 0x15140e5809100da 0xed41d98bbb0882 0xf6c26b879b0b7a)) (q (w 0x2fc1ac81cf12b2 0x1b6462878f0bfe 0x20c0bd808704aa 0x1e24035849d0e5e) (w 0x142041c797001a 0x1a407a80f70166 0x14601382550ea2 0x19ac13784410755))))) (q (q (q (q (w 0x142043c7970f36 0x23ec4d8855b007e 0x1e1412a875113ee 0x1e3c27a83ef0f26) (w 0x343c48027118a 0x2afc38883a1010e 0x1ac013878f118a 0xac3cb800d0f12)) (q (w 0x98a028c08306be 0x10441d7895916ae 0x21e05f802b0bfe 0x1d444998c7b00d9) (w 0x14404380d506da 0x127427a8083061e 0x1e5c035800d0f12 0xed41c3812080a3))) (q (q (w 0xf64190831f088e 0x308c402406b87b6 0x5145e7406d902a 0x52c1a585568107) (w 0x21e0cc81b1035a 0x24610780570cf1 0x3cc24281230115 0xf941b284e28117)) (q (w 0x104c394808b0166 0x15ec3a840a981aa 0x252402481570e1a 0x3be06a8413077a) (w 0x39437380cd06c9 0x104c24b8c6f01ce 0x5dc0ab870c8243 0x4de20980d5073e)))) (q (q (q (w 0x4dc02480a918dd 0x17240e340a98242 0x125404580b307ce 0x3bc054833508ae) (w 0x22e20983bd01aa 0x22c054c413126d 0x3be09784368117 0x125463784130ea2)) (q (w 0x1b9a045c08b092e 0x486561894d019a 0xa9c3af83130789 0x1d94209812105f6) (w 0x35405441218116 0x2bfc2ff81128153 0x12f432f83c50ed2 0x2a407981230ea2))) (q (q (w 0xef4090847900f6 0x124059808b0826 0x9fc0988a0480f7 0x2afc0f2870d0ea2) (w 0x1da42fa82d90eba 0x1ec57483e707ca 0x1d9420983bd0092 0x17d418840498116)) (q (w 0x1da423383e707ca 0x1d7c045876515d2 0xef420980491292 0x1d943a0811280f7) (w 0x252404580b30ebe 0x1ec02483bd0826 0x48c05480f28227 0xb6455f870d09ce)))))))) (q (q (q (q (q (q (q (w 0x44c3b48bc308ca 0x12424b807b0166 0x126209808b0eca 0x94c141835517bd) (w 0xab41dc82dd060a 0x3746028491055e 0xf243a987611356 0x1ee3a880490eb2)) (q (w 0xb7417e8431108d 0x2f4c24882af055a 0x22e4d5848b123a 0xd2c3b087530792) (w 0x1ec43686130c62 0x1d641e5849d0792 0x1ee1b480498092 0xc0c03d848b108d))) (q (q (w 0x17745b987530ec2 0x20e423f86130206 0x103c024875b0792 0x19fa054c0490eb6) (w 0xabc46c41138072 0x1134090c3290d46 0x11143a986130112 0x2d44c641378ec2)) (q (w 0x1b3c09b84210176 0x1d4c318844d088a 0x1d6c30980890ec2 0x1d8409041378092) (w 0x1d6c30980890ea6 0xf72044c2830092 0x2004044412188f6 0x1243ad81370242)))) (q (q (q (w 0x29640af89ba8113 0x1bbc37a8a090cf6 0x4de31585571346 0x1243ad81270111) (w 0x1244ff875a8113 0x11c453840898112 0x1d44044825282b3 0xa7c0958d148113)) (q (w 0x1c343a8815d88e6 0x3341f582d90d06 0x1243ad85f1077a 0x1d64044876908e6) (w 0x11e4289415f8152 0x5fc28b41699522 0x9b432883c50556 0x29f42ef8611090e))) (q (q (w 0xa445ac8859169e 0xa7c03d87650586 0x1ca4239815f0ea2 0x2a43ac80490eb6) (w 0x7ac04487690be2 0x1ee2bc857c8093 0x1d6c03d85450fd5 0x1ee4a28611004a)) (q (w 0x1d42044c04102e9 0x14cc3b485ef00f6 0x9fc414888a80f7 0x2a632689750b7e) (w 0x329452e83d319bd 0x125c1cf872082bf 0x12120bac049015e 0x2ffc2e38c850142))))) (q (q (q (q (w 0xc1c27b88970652 0xc9419182e305b6 0xea4637891b0846 0x1d4c3b083830746) (w 0x10fa050c0490eae 0x1c341298125017e 0x1254637855f0ec6 0x160c0ba80a10e42)) (q (w 0x1da4309884f0aee 0x1ec3b280af02be 0x2be3a880490eae 0x4da0bbcc590ed1) (w 0x22ec08182670382 0x184c40f84350896 0x2bc3ad817702f3 0x1d8403d87650ea2))) (q (q (w 0x133c02487570ea6 0x217c65f884c80f7 0x274413540af97ae 0xba40578c1d0c56) (w 0x1a5c21085810afe 0x1d42057c0bf109e 0x9c0578769004a 0x1243ab87530ec2)) (q (w 0x184c17840af8ebe 0x1ec057876482ef 0x5fe068875a815f 0x1d5c3a98761015e) (w 0x7a425d40af8092 0x196c5c68269018a 0x17bc265851b029a 0x316c01982f502fe)))) (q (q (q (w 0x1d842f7855d10a2 0x1243ab87530e52 0x31603d875f015e 0x133c3a9876102f1) (w 0x16ba0a6c0490eae 0x213c2bb87510cce 0x1254637855f0746 0x1243ab89850eb2)) (q (w 0x15dc507850e82f3 0xe0c1d4891b109e 0x17fc2658667097e 0x26143ac80ad02f2) (w 0x1da42ca814d0eb6 0x1d5c057851b018a 0x4bc03d875f0092 0x1da40a6875b0ea2))) (q (q (w 0x1ee0578595018a 0x1ea057c4870eb5 0x160417440c5890e 0x31ba0a6c11d0572) (w 0x15ac2b481b3116a 0x5e62ff84cb0e52 0x1c9c0bc814d0ed1 0x1d4c3b08765004e)) (q (w 0xc3c17d80490eae 0x15142ff84cb0a1e 0x1c9c45a81b282f3 0x157c63785ff0996) (w 0xc3c39481790ac2 0x5e62ff84cb0a1e 0x50c01380bf122d 0x5e427484eb05b2)))))) (q (q (q (q (q (w 0x5e626580490eae 0x5fe05f8a851195 0x5340bf83f500d5 0x1d4c3b087650d2e) (w 0x1ae0248757017e 0x31bc1628cdb14c5 0x4bc14a87a7049a 0x1c9c03587510cce)) (q (w 0x1d6c03d84790e52 0xc3c17d8511018a 0x1da42ff84cb0a1e 0x1ae0bc849f0bde) (w 0x1d5c03d850510a9 0x53603585770092 0x5e62f78769093e 0x232a0cac28f1669))) (q (q (w 0x280c00c869f18f2 0x13241b183910a82 0x15142b4859f0b42 0x1da426787530ec2) (w 0x1243ab80bf158e 0xb640a189168033 0x6ae05f84e909d6 0x1d9402487570032)) (q (w 0x1ec0a68769032a 0x15dc062875b0996 0x66013817900d6 0x552035c50d004d) (w 0x1a3414081b10182 0x1f410986cb0582 0x184c13d848d0926 0x2bc01287690d2e)))) (q (q (q (w 0x1d9426787530ec2 0x9c02487570a36 0x6600c807b00d6 0x25a2035c6c514fd) (w 0xe6c38687510cbe 0x6ec2d180af8706 0xed449140c18af2 0xf54192831f0036)) (q (w 0x2d1416d839107b6 0x30434e86a30532 0x1d4c3b082c10ed2 0x6e024875708f2) (w 0xae42cf80af0ed1 0x11e43a987610036 0x121c246875b0af2 0x643af84cf00f6))) (q (q (w 0xc5a00dc07b0926 0x17f420b82a303e6 0x1d7c2bc89cc815f 0x2f243ca40c1855a) (w 0x1d420a6c57907be 0x1d7c2bc864f02ee 0x6c15784870eb6 0x6e03d80190182)) (q (w 0x193c3b486111949 0xe3c18f40c190aa 0x57c3a8417785b6 0x6c3b280c50eb6) (w 0x30405b8c08818b 0xd9c18380a117fe 0x246c2118323064a 0xe8c1d48c6f0e1a))))) (q (q (q (q (w 0x1d440ba87210706 0x1d9403d84790ec2 0x1d5c00c875f0036 0x3143b486130092) (w 0xe3c413843c8143 0x7042cc8a0905b6 0x10d41df88bb060e 0x184c23d84830896)) (q (w 0x304050875a8183 0x1d8400d80c50ed2 0x133c02487570ea6 0x6600c875f00f6) (w 0x6e24684930651 0x2864de81d70f29 0x1ec00c84910eb1 0xac19a80ae8033))) (q (q (w 0xecc16d8aba80f7 0xf5c1ed802302aa 0x1d8412980bf1196 0x18c40e084cf0ea6) (w 0x6422088bb0c26 0xd7c3a880490eae 0x11ac22d876918de 0x10a011c01908da)) (q (w 0x1243ab87530ec2 0x253a057c0230eb6 0x64011875b0882 0x31622088b68183) (w 0x57e00c80230eb6 0x1d4416186430b69 0x1ca42bb815f0706 0x1da406087650aba)))) (q (q (q (w 0xc6427e415f815e 0x121c32685bb0b7a 0x57c06280490eae 0x1d7c011875b0882) (w 0x31bc0608765015a 0x1da400c846108ea 0x1d5c05789850eb2 0x2dc420340198092)) (q (w 0x91a011c5790b7a 0x1ab403540af8166 0x2d4c089831e80d7 0x943ad83971366) (w 0x94c0e780b90ed2 0x17045fe8c51003e 0x135c01884dd0b76 0x1d5c11187530ec2))) (q (q (w 0x1d4400c875d0092 0x641d8875c8173 0x29e205cc7510172 0xf6c194801f0472) (w 0x154c2aa835113aa 0x112c45d883d1346 0x88c3a987610ed2 0x1243ab80190eba)) (q (w 0xc9401c81928183 0x54c4d881770d12 0x7e00f83b5141a 0x268c1a888a30382) (w 0x137201cc9d51162 0x2d4c506868f1872 0x21bc32340c58892 0x6f2089c6110b76))))))) (q (q (q (q (q (q (w 0x1bbc51c41538382 0x44c475869f018a 0x275431284410892 0x316219815304fe) (w 0x1894062803907b5 0x31661683508073 0x136c50685bb11d5 0x283426b415f89ba)) (q (w 0xf642de85c111d6 0x314224815f0472 0x275431281530072 0x16ec1c58a7e8073) (w 0x1ab40ef84d70d8a 0x1bca062c449141a 0x135c18085591042 0x23ac1c285bb063e))) (q (q (w 0x28320afc449018a 0x57c45889a311aa 0x1d844db8733029e 0x1d744ea83ef0ea6) (w 0x53e02487570032 0x268c1ed801f1145 0x23aa00fc9d51162 0x7c22080c50226)) (q (w 0x7e21989d50c4a 0x1ae475838b00d5 0x135c01885bb0892 0x7a062c9d503be) (w 0x16ec035401f837e 0x136c63a8351146e 0x53c44580c5003e 0x1d4c3b089d50072)))) (q (q (q (w 0x643ae822307de 0x189402487570172 0x93c208401f8182 0x196c046406b8a32) (w 0x20e416f831e811b 0x31631583da8183 0xd6405f833b09ae 0x1d5c52e876904a6)) (q (w 0x643ae80490446 0x44e3a880b90eca 0x79c04783830549 0x88c0ba8c6f092a) (w 0x199c00c875d0092 0x1d6c3a880b90eca 0xcc205cc113003e 0x154c26880bf06be))) (q (q (w 0xd441ed876918de 0x1104236845b0062 0x1d4c3b081130172 0x1d7402482230eae) (w 0x6600f875b0032 0x1d6402489850ead 0x11a443940198032 0x2417a81ae803f)) (q (w 0x12624a876e8063 0xb7c2c1848f06d5 0x44e12a80188173 0xbda0a7c2671399) (w 0x5740958a3d02b2 0x25e43e285f108e6 0x1c6413f8443099e 0x74a0acc14b127a))))) (q (q (q (q (w 0xc3c035415f8422 0x1ae30184970b12 0xcf200fc65b003d 0xc920bac495092e) (w 0x12e400b838300ca 0x110437686670af6 0x104c44a85450c5a 0xb4416c817505ea)) (q (w 0x1bb20bbc4c10c26 0xd342c985af0cce 0x6a40bb832b0abe 0x1aba0bbc4c105a2) (w 0x22ec2ff85110882 0x2c1c378813d02ee 0xb5c27585450982 0xbd420981750c4e))) (q (q (w 0x1bb20bbc2d10552 0x26dc1a9827f12a2 0x76417a80bf01a6 0x5dc2fa849f0dd6) (w 0x180c2a840d385b2 0xbb40ba88fb05f6 0x34c293801905b2 0x311a0bbc4c105a2)) (q (w 0x94378850b030e 0xd8418380e90dda 0xbd419f82850642 0x1c1403481770dd6) (w 0x34c293851b0032 0xb1c37280df0982 0x1302069c49d05b2 0xb44397841301de)))) (q (q (q (w 0x34e06982f905ee 0x114158825d0e95 0xf2c24e808a81d3 0x1c1441d80188117) (w 0xb1c372808a81df 0xbb407486f1067e 0x22e16880d30dfe 0x1304293851b01dd)) (q (w 0x27143a140e985b2 0x6447d82fb0606 0x3a4168813d05b2 0xbdc12c80d30dfe) (w 0x1cbc168408b8116 0x34c37f83ad0116 0x34e5c7803a8117 0xbdc397865d12c5))) (q (q (w 0x3a6168874d0982 0x23ec00c8b030641 0x145434182fb002e 0x189c16c82d70982) (w 0x22c38382d1027a 0xdbc0e08a1681df 0x1d1c4f384dd0362 0x6401d86830296)) (q (w 0x13042ff80ef0a46 0x1bfc16c86e501be 0x22c38380e90dd2 0x6a409588c881d3) (w 0x85c195835705a2 0x10e41ee41778982 0x34640bb86ec82f3 0xb64341801705ee)))))) (q (q (q (q (q (w 0x34c00c808b0e0e 0x1c1c16c80e90e0a 0x2ae2069c6e90116 0x374240848b0ade) (w 0xb1c37280e9824e 0x1c1c16c833f17da 0x34e06982f70116 0x24341ed827f015d)) (q (w 0x2fc1ed40af8896 0x4fc22580af02ef 0xd4c5ac86ec815f 0x13043a6855d0062) (w 0x127a018c2d101a6 0xc422580af02ee 0x1c1c31382d90dd6 0xc616880d30116))) (q (q (w 0x130428d860101dd 0x292c33f40af81a6 0x91c05a80bb0e3a 0x111413f83290d9e) (w 0xadc45d886d089a 0x4fc2a280b30c26 0xc405787050bea 0xb44045870701a6)) (q (w 0x1b9416382d90c4e 0x5de3018b2e81df 0x91c16882970e5d 0xb442fa813f0c4e) (w 0x102209fc03101a6 0x1bdc19484450c2a 0x4fc05a80bb0cfe 0xa1417f8307071e)))) (q (q (q (w 0x2254293801911f6 0x2cc057870501de 0xb1c37280df0982 0x22c383803105b2) (w 0x2be16880d3099e 0xd1429382850031 0x22ec2a28137112a 0x130449382830502)) (q (w 0x133c16386e501be 0xb6406982d10062 0x24a2077c08b0e0e 0xc9209bc285094a) (w 0x65c02a80f9094a 0x4dc00c8527042e 0x4f431384c101de 0x34c1688683002e))) (q (q (w 0x22e045870705b2 0xc404580cf027d 0x1c7c397408b815e 0x1304045874d0aba) (w 0xc606982d10062 0x1cba045c5a903bd 0x15142b840af84b2 0x342c25a8ae504da)) (q (w 0x197401881af0dd2 0x34e00c87370982 0x34a077c47304d9 0x2be39786f1015e) (w 0x34e4c084b70075 0x62c17080390675 0x2bc4c280d30032 0x1ba416386e501be))))) (q (q (q (q (w 0x943838031035e 0x104201cc6f10e5e 0x174c05981271822 0x1bfc5a780ef0932) (w 0xb541698031008a 0x197401c83390666 0x1bc401287070982 0x1bfc12c82b0815f)) (q (w 0x11cc14f88590492 0x1dbc260865d0062 0xcb41998339015e 0x2be37686f10072) (w 0x1bac37282c701a1 0x69437440d3815e 0xc405f846d1282 0x34c38384c10cb6))) (q (q (w 0x2be37880af0dd6 0xe2069c2610031 0x10b414940398026 0x4de06681a281df) (w 0xdda09fc3a90815 0xe9c18a418b8656 0x236236808c832b 0x211a0d1c49b04ad)) (q (w 0x14d450441a58a6e 0x2860ed80a08353 0xda05cc3090171 0x14a400c4037898e) (w 0x6ee1068018835f 0x620dec2150031 0x148c00c41bf8a4e 0x72e12c8018838f)))) (q (q (q (w 0x620e7c2170031 0x5ec00c41d3840e 0x660cb801882f7 0x14c20b2c18502c9) (w 0x6142954197830a 0x1c60c2807083af 0x1bb20c2c18504c5 0x2be05781d984a6)) (q (w 0x1a406a893b03b1 0x141c07c41db8dd6 0x94c034836d017e 0x76c20884790dda) (w 0x1bac05782d505a6 0x76e30184c1037e 0x914209810f07c5 0x20c436410f8bea))) (q (q (w 0x48436741e58506 0x3dc62980eb0a9a 0x2fa409381e780ba 0x1b9403481d9021e) (w 0xcb416a8031058e 0x2bc0df83330672 0x5920edc1db0982 0xbfc3fb41cd839a)) (q (w 0x634465844f088e 0x1bac46781b113ce 0x13b401483830286 0x6d4108856117c6) (w 0x130416386e50342 0x1a427a83330672 0xa605782d70062 0x111c49d895d0cb1))))))))) (q (q (q (q (q (q (q (q (w 0x1bac0d68283089e 0x17d42a288bb10da 0xa40b284ef09da 0x76405782c700d2) (w 0xa616b803103b6 0x6d627781cd09d1 0xdb2014c0290dd9 0x15dc42a884f023e)) (q (w 0x1bac01487050a1e 0x7640da85c90bea 0xb4c057803105ae 0x72c376402983b6) (w 0x35c38e40298052 0x6fc2fa84ee823f 0x31cc44e8240839b 0x11042df892a83b3))) (q (q (w 0x13c42a286330c5e 0x7662fa81d90286 0x24a41b680d50e61 0xa437680bf015e) (w 0x1ba0edc9790dd2 0x643338175011e 0x110422581bd0e0e 0x4f405f89070dda)) (q (w 0x4ec27685450abe 0x76c0df80310052 0x30aa037c0af0982 0x2fc0bf84d5018a) (w 0x22ec119886c818b 0x31426c84d70c26 0x1bc37480af06b2 0x6c401e86a480df)))) (q (q (q (w 0x52c496836f181e 0x226438240c580d2 0xa0411c851b031a 0x17d40ec81b50506) (w 0x247c05a80c50dd2 0x1b9416380691252 0xef416b80310982 0x2bc03786eb00ba)) (q (w 0x1b9416386d482eb 0xe1453a832282ff 0x314c11c817902fe 0x54405780f901ee) (w 0x5e407586ce83b3 0xb1c05a82390e3a 0x97a0bcc0af0dca 0x35e37282c701ae))) (q (q (w 0x35c254844502fd 0x3ac06bc0af01e6 0x5460ec815102f2 0x9042e1862b09b1) (w 0x17242174179847e 0x5e405980b5147a 0x12b4255844108f2 0xef401886e5058e)) (q (w 0x20040a8806f0dd6 0x5fc07b41d9815e 0x1b3c05d80b50e3a 0xb1c222817902ff) (w 0x2bc40081510dca 0x5fa0a8c1d9070a 0x35a0bcc6e5058e 0x11ec0bc80f910c6))))) (q (q (q (q (w 0x7641c281510952 0xa206bc0af1002 0x35c37481cd0276 0xb5c01884c102ea) (w 0x2df2014c06f0dd6 0x30e0c8818d0186 0x902014c1270051 0x2cc1c18065013e)) (q (w 0x15ec1f285b9002e 0x11042a281bd038e 0x199c41e886d02c2 0x43c37484c10dda) (w 0xc41de84131292 0x1bc37580290e0e 0x59c191409f815e 0xe0c427881f00ca))) (q (q (w 0x15ec2618479002e 0xa04233812f07a2 0x2bc06f809f0506 0x13d426086ed0cce) (w 0x1bac01487070826 0x3540ab409f80de 0x43400b85c9081a 0x15ec1f184370986)) (q (w 0x27c233812f12de 0x1c1c20986ed0cce 0x1bc37583bd0052 0x15d2014c0310982) (w 0x1dc2db85b5037e 0xea409f80950702 0x1a400b8195037a 0x3d4091812500aa)))) (q (q (q (w 0x1bb433380dd01e6 0x1bfc05786250982 0x29ec55c406f8052 0xfdc16e85c105fa) (w 0x55c00b808f08f2 0x1b9416380dd0916 0xa437f80af0982 0x130433380bb0dd2)) (q (w 0x744382401780de 0x13bc27885d50b5a 0xebc16a813b027a 0x50400b85f507d6) (w 0xc42608667025e 0x2cc01486ff05ae 0x5e23386ed00de 0xc6074812701d5))) (q (q (w 0xb1c309847f0206 0x5c38380af0dca 0xf0200bc0290dfe 0x5e00b86eb0052) (w 0xa600b85670f79 0x5e376801704a5 0x73c037c12d1335 0x7411f409580ea)) (q (w 0x6200ec0bb01ea 0x660e7817b038e 0x1e6a045c2ff0115 0x6fc2d9409f8396) (w 0x187414f8cd6815f 0x6ec0e981b281af 0x3a6071885881bf 0xf3a024c4970091)))))) (q (q (q (q (q (w 0x3f400b410d882e 0x43e0c081830366 0x38447f8ab70469 0x12446028a3113fa) (w 0xedc2e3413b8596 0x20cc00e80e0827b 0x9ec0b1869d01ba 0x12444fe8a310c26)) (q (w 0x89c02280ee827f 0x4ec0e540ef87de 0x15e400e80ef0f36 0x4fc06e8bd31066) (w 0x1ac200ec49115b2 0x1a4c070800100c2 0x185c0278a6680c3 0x184c2bc882d0a66))) (q (q (w 0x36006879081c3 0x88461e803d15cd 0x52c5f9886301ea 0x233a01ec92d00d2) (w 0x1364573859d0082 0x24b403485c3187a 0x7fc01e80bb016a 0x207a09dc14b13ce)) (q (w 0x2ff410982ab033e 0x184c2a3841b058a 0x9fc0ac87f10cd2 0x2cc095813b111e) (w 0x7dc0ff878d007a 0x1e94034836f13ce 0x24f438c86050fd2 0x2c201ec14b0fda)))) (q (q (q (w 0x8c2e340b181fa 0x39c5798b008047 0x195438583bd0bfa 0x2dfc066802881fb) (w 0xd0450d413b8486 0x5061408c16827f 0x24520a8cbad0e39 0x193c422884f0fba)) (q (w 0x56630984c712ba 0xe6004800f0071 0x2c0088015002d 0x4623484590017) (w 0x13a45838b8d1715 0x2a6c13a85db01be 0x1574312803910b2 0x203a00ac1bf0bde))) (q (q (w 0x943c44039892e 0x9fc16c8c2a81bf 0x58605f88591282 0xecc45781531469) (w 0x131c19d81df07b6 0x5843c788c512b2 0x1e142ca8625017e 0x59e019816482c3)) (q (w 0x7520bac2890fa5 0x7cc2f14179825e 0xb244e0800a82ff 0x2ae20c1c41312da) (w 0x206c2e283b704ca 0x6ce2138428833f 0xe020ddc4e5100d 0x12c28885150626))))) (q (q (q (q (w 0x6f60b9827c8097 0xe1c02d83010645 0x27ec338821a80b7 0x168c0cb8cba837f) (w 0xe6c14e893f119e 0x57a0cbc6050402 0x18b20afc56100ee 0x1b520e0c6310382)) (q (w 0x48448f80eb1002 0x1a40f341cd824e 0x3c00b41d1824e 0xc82004c0130012) (w 0x33403f400f8e3a 0x6640d481ac8027 0x36c06284548333 0x24a402e80f7016a))) (q (q (w 0x295c20e41d380d2 0xe1418e81b683ab 0x1642438a310956 0x2fc21e80f900be) (w 0x197414f88de836f 0x6dc0e5878883b3 0x76e60e8bd6836f 0x1f320dbc127036d)) (q (w 0x5dc43f41e7829e 0x5141434177843a 0x2574172885e83d3 0x8f40f4823e83d7) (w 0x288402780d083d3 0x8fa068c3ef036e 0x1f3a0f8c23d1992 0x53a0f9c0d112be)))) (q (q (q (w 0x7f417d87cd134e 0xc8c11d816d03f2 0x1f242e1818d0322 0x28bc26c80670732) (w 0x2e640ec814b0e2a 0xa7c6408545107e 0x18941f08b590cba 0x242ca87890f96)) (q (w 0x28843e581d080cf 0x19c3e980d1036e 0x34430181b703e6 0x2a3c39140678882) (w 0xc341a786c4829f 0x2be2ae80ae8323 0x1dba0d7c1af1091 0x6aa0c5c0ad0316))) (q (q (w 0x6ae265851b0aba 0x176c583816709d1 0x3f409d41679536 0x15740b340fd882a) (w 0x4ee32a85e90a4a 0xeec32d81070305 0xe400541079342 0x41632d830b020a)) (q (w 0x3f612d80fd0f11 0x3f41e5825b0385 0x3f64248525035e 0x2b0c17d88fb0541) (w 0x12bc4c8824905b2 0xef42208ad30bda 0x112c3cd416791ba 0x112c10441d98f1a))))))) (q (q (q (q (q (q (w 0x76410180d302ea 0x17f407e81670796 0xa8409d81c281a7 0x17a422088ab0342) (w 0x183449a40fd8012 0x35c005837506fa 0x17a4148820b14ba 0x3f422080e30012)) (q (w 0x4ee069841501c6 0x59e12d81d90f11 0x34e06984150276 0x26c071825b01f9) (w 0x59c004844101a6 0x2422080d30136 0x1e344af879681a7 0x2e72069c0d304b6))) (q (q (w 0x29e3228b7b014e 0x3f63098b710135 0x217a09dc2830729 0x5c449f41678926) (w 0x50409d816703f6 0xcda0b3c44f088e 0x2d3a0bac2ff060e 0x6863f788151466)) (q (w 0x201418781811a3d 0x32a42b4876f0342 0x17c406b860301d2 0x1e6414f8b9915ca) (w 0x2922074c0090882 0x163451788050f56 0x180c1488a5d0ede 0xa7c5cc85f101ae)))) (q (q (q (w 0x243fd8ae50a8a 0x1c8c09580a68303 0x52c0c08815127a 0x2d3c30f80e90ff6) (w 0x1e64220829f01ae 0x26ca053c0d30be2 0x23b40598a3d05b2 0x20542f8844100d2)) (q (w 0x34c05380e30fde 0x38e0e58798814f 0x38a053c0d3014e 0x121c3f740e981a6) (w 0x23bc3e8418181a6 0x34c05380e90fde 0x20540c08cf6814f 0x2942074c0d30fde))) (q (q (w 0x8bc4a1814f0256 0x8645524005800a 0x11c0a784ab0256 0x250c36d4047809a) (w 0x62c0ea84df09c2 0x3fc20e85b114c6 0x31c11687670162 0x1ce420880470052)) (q (w 0x180c1de85f50026 0xaf42da404d8012 0x14255858b0706 0x2414a86030822) (w 0x1406a891e800b 0x1d4418832f02fa 0x1c8c09582191a2a 0xef43cc84411522))))) (q (q (q (q (w 0x1f440668007024e 0x24a002c8190896 0x31c07f81951982 0x1c409582190706) (w 0x11c0a784ab0052 0x13400287390822 0x1f441de87990882 0x3a407184870896)) (q (w 0x20643f78603024e 0x3e2002c0d3014e 0x184c15b83290cf2 0x2012023c069024e) (w 0x203401a80471152 0xdd42d9404d8f76 0x75426f84e106fa 0x3fc20e85b114c6))) (q (q (w 0x31c11687670162 0x4c39c804d0052 0x206430183bd0bea 0x33ac084404d8012) (w 0x4ac68a80750516 0x1c8a003c0cd000e 0x2b9a003c0071522 0x11c07c80bb016a)) (q (w 0x49c3dd880d006a 0x346a01ac0690296 0x31c07f849906fe 0x86401a802900e2) (w 0x1ce454887230256 0x1343fd80070fde 0x11343cc8441000a 0x121c22587d1088a)))) (q (q (q (w 0x29c40c80e901c6 0xbaa002c0d30fde 0x2902003c495092e 0xa620983bd0026) (w 0x2fc01ac1670a65 0x203422080290fa2 0x1e6401288190f76 0x20140718815000a)) (q (w 0x311c2a6836c808f 0x1a4c42b404d8afe 0x13462380010292 0x194a000c0690afe) (w 0xdb44948119022e 0x2034000c001017e 0x13d440a80e30f76 0x1e6401288190fa2))) (q (q (w 0x11040238029000a 0x14cc0004047800a 0x63e887bb101a 0x11040238479000e) (w 0x9440c881501c6 0x2902023c0050f32 0xef42098a05019a 0x4bc22089790fa2)) (q (w 0x206440a89ad04fe 0x2812026c799004a 0xef4209814706f6 0x205409784410002) (w 0x20143cc80251032 0x9fc02684790a66 0x206402387fb135a 0x20540028799004a)))))) (q (q (q (q (q (w 0x494494400181c6 0x13604780478e46 0x60c3e880bf0882 0x40718667025e) (w 0x164a038c0050f32 0x1d8c10c807903ea 0x157c29d81250e46 0x1c424b80490746)) (q (w 0x60c3e889790ff6 0x40718667025e 0x132038c0050f32 0x4bc0c187d1017e) (w 0x864023404d8cce 0x1241d1855f0b72 0x1fec038851b009a 0x60c3e880bf12f2))) (q (q (w 0x433380e3025e 0x600284410f32 0x96c00040478542 0x1360e287888093) (w 0x132038c0090136 0xac0eb8071000e 0x18c20b85fd0536 0x210c0cd87110726)) (q (w 0x13620b849d03c6 0x2401580fd0f21 0x1e143c9803480c7 0x1e2405f802b0f22) (w 0x1e5c026844100c6 0x1400080470092 0x20dc0e140358882 0x7bc0d7801f0ac6)))) (q (q (q (w 0x1ec00583a30986 0x7e3308417021a 0x131c220856d0491 0x70c01587910f1e) (w 0xd40f780490542 0x2a000c0050002 0x282a002c47108be 0x11e3f780358002)) (q (w 0xa2024ca17031d 0x326c60a4029800e 0xffc3fd40638e46 0x206400084670052) (w 0x1c640a8047004a 0xa450289af0ff5 0x1c4059812f08ce 0xef440a80251032))) (q (q (w 0x1662014c0470826 0x46408b80db0566 0x2054406892906da 0xa43e88001017e) (w 0xa52014c79901c6 0x2464040718012 0x1e6004829080eb 0x138a047c00906b9)) (q (w 0x2404d40a78012 0x2c600481788137 0x60a004c009021d 0xa433380c7825e) (w 0x18a069c0470f32 0x34c3e880bf010a 0x1d40a1815e80c7 0x9fc2e288df110a))))) (q (q (q (q (w 0x1c8c05f85d907ae 0xa4333800100c6 0x25e43fd80470f32 0xa607180d30fa2) (w 0x104c23280070209 0x105c50580a4808f 0x1f3a031c0290002 0x21620a88ef129e)) (q (w 0x2860b880a1031d 0x21604284171755 0x18a052c1730a05 0x18e0148001010a) (w 0x26a042c2a10051 0x9bc3c7409b88ce 0x1c231800a81a7 0x2eac03d809b092e))) (q (q (w 0x210a003c029006a 0x26e3f687e504de 0x19940f180d30f2d 0x75c307809b0536) (w 0x18c2fe8001000e 0x17b40158085006a 0x315402640078052 0x2eac014825b0c4a)) (q (w 0x1360148035010a 0x2ad42e285c10045 0x1e443c486130bfa 0x78c682825b0056) (w 0xa40318001009a 0x96c0144001800e 0x8e13987e4800f 0x1b4a00fc465003d)))) (q (q (q (w 0x145a026c0b308ce 0x14c10e85e7151a 0x119c01c822b17e6 0xef42f6801f009a) (w 0x1984266878f0386 0x7b43c6807b03de 0xac1f78007006a 0x21400080290bfa)) (q (w 0x20545fb87e08003 0x124403040078002 0xd1c644401f8d3a 0x2fe42138c048053) (w 0x1a41b883cb0052 0x1eec40680010fc2 0x3741b64029902a 0x1f8400380290fa2))) (q (q (w 0x1f82003c0e30002 0x1b2014c0010922 0x43f08819044e 0x184c0038630806b) (w 0x58c42f4039806a 0x20343dd802906e2 0xa0400088150fc2 0xe2401c80350506)) (q (w 0xd43098815000e 0x1e00087e10916 0x1a407a823913cd 0xd62e583ec8053) (w 0xe63338d070161 0x43f088d701c5 0x448e87e0809b 0x236c0714053900a)))))))) (q (q (q (q (q (w 0x1d2030c0010fc2 0x146c01c85b90ac2 0xc1457340398cce 0x3d405a82dd00d2) (w 0xe43fd814b06aa 0x18409287230752 0x37400387bb0922 0x1343f780010fc2)) (q (w 0x13d407180690f32 0x2ac391403980a6 0x1c07180390432 0x1e6400087e101ba) (w 0xe607f8016800f 0x1a026c2a1000d 0xac114405384b6 0x1c00088cd1846))) (q (q (w 0xac68280068057 0x1c00088cc8057 0x186233843a8003 0x18e00088d70099) (w 0x236c09180610725 0x18c029878d0832 0x1c02680010056 0xac46e80068057)) (q (w 0x1522000c001130a 0x6e467440078082 0x17c423980f08057 0x14e0e5878a809b) (w 0x257c030c1cb0f2d 0xc1c02c832280c7 0x1b60e5878c80b3 0x1414070406380c6)))) (q (q (q (w 0x11ec24189e280f7 0x230c4638c53017e 0x2160348a211252 0x64204dc0d10f9d) (w 0x23ec53b803f807e 0x2cc5ae8a3d05b2 0x17c45108929123e 0x41c687df0136)) (q (w 0x257c0e88817024e 0x2c603183fd1442 0x2161fe81270109 0xff40428a2103a1) (w 0x117434e408580c6 0x27fc32682af09f6 0x19dc23e86191376 0xb6447d830702ea))) (q (q (w 0x314c05980b5147a 0x2884034805d1252 0x26c2f88473024e 0x41fe838d0fbe) (w 0x26c0e888168137 0x28841fe80b1010a 0xd8401f408580c6 0x28f416c88fb050a)) (q (w 0x2fc3e285f108e6 0x288449480f70166 0x4221880300d2 0x9942a68234807f) (w 0x21fc4fe857f0c32 0x45c08c86530ca2 0x8b467584108137 0x1d447d8b3705f6))))) (q (q (q (q (w 0x1dc16c82790012 0x2cc0888a3d0216 0x1f94265809b01ea 0xef40ae803d07e2) (w 0x1a451085f108e6 0x17fc0cb87190fd2 0x48c3f687e70886 0x1e3414f8001007e)) (q (w 0x2c604d836c8013 0x288400480d38f8a 0x1fc401f87ed0fd2 0x28b2004c08500c6) (w 0x104433c832908f2 0xbec18382ff0722 0x28f416c88fb050a 0x3543e28473077a))) (q (q (w 0x24a407b80b3017e 0x28843f4860300d2 0x28b2070c0010886 0xb6447d8175091a) (w 0x2cc0268a3d0722 0x1a4239809b01ea 0x1f942f780e10886 0x451087e9007a)) (q (w 0x2143f687f10012 0x17bc07080d300c6 0x1fc4004803d0fca 0x1fa43f680631442) (w 0x642004c001010a 0x19640e980db0afe 0x24a405f83ef009b 0x288403480f70fd2)))) (q (q (q (w 0xca411b813c81a7 0x15c0488ae7059e 0x31406987d506e2 0x17449480f7016a) (w 0x1a4309841b1442 0xa443640578fd2 0x11e442785970b36 0xb6447d82fb0822)) (q (w 0x2cc1de8a3d01e2 0x632014c06901ea 0x8e435f867d000e 0x28841e186310d42) (w 0x4c1f88028800f 0x3d405a80070882 0x17d404d807d06aa 0x9ec0348a210796))) (w 0x180402b87e90c26 0x1fb401e87e50fce 0x298002 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983093),(1,1805979735667294212),(2,14832804046),(3,93547249921238058656504339446257706592748180728774660),(4,131956428734517),(5,14631420108),(6,1013428127954108518),(7,1787967539537002514),(8,139103322218702),(9,1031445275377049733),(10,633901773564567417596147302440),(11,9798992004),(12,8892371065211611840552),(13,1837526928459399234),(14,66528037494837),(15,262474119146895498066564317225),(17,8412724220482761957417),(18,16980385985),(19,15504023604),(20,4868332967001622432378248482955305),(21,62129789444141),(23,33854018585800178959499308),(24,477434892654313538),(26,1130524467246309524),(27,56631627087879),(28,986370791699431556),(29,1026874047126208553),(31,76472822691390259286319136),(33,563008234047840322),(34,139102516093015),(35,9335137994716412043477),(36,2271892336428437271148201213296648),(37,74357498236005668642996367),(38,1393950400152352173412252258228013469066780693),(39,876630),(40,1080990919263183040),(41,14362001448),(43,554634920701136900916982915104),(44,6912868359),(45,62127708905479),(46,29139809861637),(48,16107044904),(49,16107962408),(51,968390474627522613),(53,72846304045480686862876879),(54,15033172008),(55,8892344050210917417096),(56,12953559214),(57,22542538678277),(58,12953575596),(60,9335151512112028197038),(61,2535581006038719356763635125313589),(62,8188207151),(63,8449599695888791535749),(65,490921499461754888),(66,131956428513333),(67,110016861775403971802210345),(68,32039153918680209994088487),(69,262474421894980842871523950596),(70,1139543212715417652),(71,76473561187221734990266528),(72,15089828501749435277344),(74,8892344033167883149352),(77,34156065411123615826714647),(78,9335178527112722612397),(79,16912449576),(80,56628003282952),(81,32040039484009432142569513),(82,495452588557541383),(83,118210721669252),(84,76473561164703731282591829),(85,2751643665),(86,1085494519158989007),(87,76473450493251442659688488),(88,34156065496699156377706529),(92,68726389661775),(96,8389255236),(97,2535578531065519451496867065626632),(98,2535563674272599457812123129888772),(99,9445818456958974992577),(100,117107988783156),(101,1026938377012428841),(103,14295408692),(104,968390474627457077),(107,1153060609204117697),(111,139103322144852),(117,6510207008),(119,1139477233024032821),(128,1013427576855461974),(129,563017030140936269),(131,1139543211977138389),(137,426024),(142,8389238854),(143,218257487486985),(144,68725987041312),(153,170161456337575601869779096912309474443270),(154,55531914567716),(155,981903480318443653),(156,37782953708079925550268453),(157,562979093499682836),(159,2271892347914856037619194072154128),(160,68723436593172),(163,1040450275608535175),(166,62129319837743),(168,1787985682753929225),(169,55529901105197),(170,10773348923201055662084),(171,180241),(172,2535563674878353806357027938058284),(173,1044962122311327879),(176,633901773564526867049706332213),(177,8389378095),(178,774709854475821097),(180,609131486839280785672988925960),(181,1026915284114505781),(186,262474421489111940856354873365),(187,968365189416861747),(189,15503515688),(191,74357424422003927817052366),(193,9445818456958974992544),(194,136352327180329),(195,1787975785739788305),(196,68726255362056),(201,1751936540138848260),(203,74357793383853116788908049),(204,2535578529251724983796537707946037),(205,77380107905922524700663953),(207,2150190462048136699010205729857577),(209,71637304380335269904613428),(210,277332120254960645426268094510),(211,1463717712080592900),(212,277331515718263861816842534956),(213,76473561187227784719278133),(214,68726724976693),(216,68723436593188),(217,53882311630898),(218,604184865318429929678664278057),(219,116554742538280),(221,126458937704550),(222,56628070391815),(223,34156065550752798139031584),(224,68727664771117),(227,132506789404712),(229,1581096),(230,4612163453318632644612),(231,132503030603816),(234,69219120722232883017269396),(237,51682751242293),(238,56629546967087),(239,59380540940373),(242,562979093499682824),(243,4575287984517189845036),(244,95509714803323903571992596),(245,2150190462048247379474647987208236),(248,37480611401553047779131412),(274,1466420),(291,9002857882567748780084),(293,2068969200050584712673784680742916),(297,1581108),(317,563017031214342189),(322,5369266217),(326,2150183033198864486649485104529412),(347,67077122302031),(348,4612194985665668923458),(349,8892375605649576943782),(351,68727664648261),(366,6308945990),(367,8389271631),(371,68726255427661),(377,1819522423272718380),(404,15053020595190753755202),(417,307041169708493863709477290050),(420,8892393620597372223599),(423,1769950940997263366),(426,3556950021),(428,55531981676597),(429,3557064723),(438,46732801286166),(441,56630687965263),(444,1013427578131193942),(445,131955690741894),(454,1139542655241158743),(457,12886081569),(481,68725651234869),(483,16106971203),(486,123709488275508),(496,1139543211641413805),(498,990910679573102740),(504,131955824976004),(508,123616465476733269268643844),(509,76473634920157584555679894),(513,508963385963290661),(525,563017031214538760),(526,8449599695888791928980),(528,68723033874452),(533,14757823148216879308818),(536,170159960956082823346942273597896275738670),(537,16980549684),(540,68725852823612),(567,14363033792),(580,1002760449472315026431912878101),(581,745559),(591,16443547700),(595,1139529467276443700),(600,1139543212245655604),(601,140754468692020),(602,140754468642868),(627,68010194893611054184792209),(633,8389255176),(640,8388878359),(665,68727060881502),(668,7181492294),(673,14647106646730057334788),(676,11953940565910712549380),(678,218257487486980),(679,283753167957860360),(691,2039860),(725,68726255534125),(779,563017031214809165),(794,563000534513369133),(795,238713322789208069),(812,8389509143),(827,1787965337157812228),(828,1842008535035191302),(830,1823994134176776196),(831,1842008532686258180),(837,3252517),(839,3350821),(841,3252519),(844,1769972931565568044),(846,1783483730447679532),(848,1819512527466643500),(849,1842030525603495980),(853,3350833),(856,88859811116179601865359365),(858,4501505510174121058354),(862,3252549),(863,3318085),(869,14942340130748496445506),(871,14610298737421724516418),(872,218259904036963),(876,3318097),(878,3318109),(910,218257487446025),(911,1139543212715319489),(927,59380540940356),(930,1824004582758588422),(931,454900949786730537),(938,2150098844208105591415721020260358),(980,138553766846531),(981,77380587606848379947810983),(998,4575269945379467411500),(1018,1139528366354800724),(1024,68725986926624),(1025,1139533859148005463),(1029,68726255476821),(1038,1139548160517644476),(1039,8389378110),(1043,43985028784149),(1046,68727060881470),(1047,47831507435527),(1048,8117549265121833009292),(1053,56630687858729),(1063,8389509214),(1064,1139543212379906212),(1066,8389509182),(1071,262470492037476332793191841836),(1076,62129319952446),(1077,1139529467276443796),(1078,8389492796),(1080,1153060607593439420),(1082,1153060609002676412),(1084,77380587354569826074599492),(1087,6308741171),(1093,16980090932),(1094,269902968640626434002379194434),(1095,454896551270432809),(1100,2150190453584585897409895756611588),(1113,1139534415213011077),(1117,8389492828),(1122,125357211164741),(1127,5369282601),(1149,4698177577),(1150,9445818464106941120593),(1151,33853686508386851798302724),(1152,13429734148748914294845),(1163,382843355278901268),(1164,794704),(1166,843863),(1167,2751725590),(1172,2751725588),(1174,55528894308390),(1175,74357424422003927749927046),(1177,127006479278120),(1181,46732801130504),(1195,9445746397715535364256),(1198,33551491928950896100589612),(1202,67),(1209,138552827412575),(1210,76473561164703736517214302),(1218,712789),(1221,8892371100950437871782),(1230,9445872499604612448308),(1232,1139534415213011092),(1245,6510305342),(1246,8187682863),(1251,68727060865084),(1252,53332421550112),(1254,7382483003),(1259,3910984495093021786156),(1264,25389877416323669033009156),(1265,307041169708493863709275947074),(1266,62129320009766),(1267,3221561380),(1268,11073355817),(1272,563008233846571060),(1274,9261310487124506099878),(1275,55531042111529),(1278,770107),(1279,794683),(1280,1787975785739788320),(1281,29140346839060),(1282,66498890031626629103747220),(1285,794716),(1293,2271892347914856037619194541916176),(1296,548905),(1297,1085495069049110703),(1299,1135025313731870844),(1301,56631425687559),(1303,59380540940324),(1310,9003002018100078477460),(1314,88255274414892394825711620),(1316,74357719596934553157623974),(1323,1031444175731146949),(1326,139104395829441),(1327,52231030439944),(1341,68726255534157),(1352,6510329873),(1366,9076770979996407218326),(1377,972895731307823239),(1382,12952707139),(1386,7248584771),(1427,8892253978219376681096),(1428,32040297616812779986280454),(1430,1117020816129425449),(1433,712771),(1436,91816133935174),(1437,4501446951832146714645),(1452,1139543212715376833),(1456,563017029805056045),(1457,4612194981816908029993),(1462,2150158273189152981948456065581074),(1481,6912958551),(1484,1153060608063275196),(1488,56627600588807),(1494,6912925715),(1495,10804707336),(1500,56630687973398),(1505,1139534415213011140),(1513,901207),(1514,262472003526792244406432153644),(1517,53332622811168),(1532,262472305979671137239970709570),(1534,67077793480783),(1538,712786),(1543,454892702644117512),(1550,6308732987),(1556,454917444138770437),(1557,46733808074805),(1563,116005389713495),(1578,139103053545568),(1581,9003096605238333579460),(1586,8388993063),(1594,56631627382820),(1603,67077793103919),(1606,141303419248764),(1607,67077793480751),(1608,876631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xf60fd854f190d 0x1f52058ca210161 0x2c43e28029003a 0x43f687e900ae) (w 0x2fe416f88ce8053 0x2d4003842502ea 0x288402e8929017e 0x14cc08d861300d2)) (q (w 0xf40148b63105a 0x24309827b0836 0x1a404287ed0fd2 0x72c006400980c6) (w 0x14602887908053 0x1e2a02bc0090396 0x2163f18063804a 0x32069c00900ae))) (q (q (w 0x26c49440e1804a 0x37c071c0bf06da 0x18c510800901c2 0x18e004804f01a6) (w 0x354070c2fb1559 0x2cc16c80f511f6 0x1a420989a11786 0xaf450240e98bfe)) (q (w 0x51c233819b06f6 0x1c940988413077a 0x201c3f185ff032e 0x38c3e940f18002) (w 0x34c510879b01e2 0x18e0318009009e 0x3e4079811f0d39 0xa402940d38282)))) (q (q (q (w 0x15c1bc878a81c7 0x23ea02bc00901c6 0xf9c16c85c901c2 0x119c070c3bd07ca) (w 0x2fc02640e38826 0x1a4510892901ee 0x63411b81b2809b 0x1b742a4804108a2)) (q (w 0x1a8435e86d10cee 0x2d40348a210d3a 0xab408a827081e3 0x184c140821f13fa) (w 0x9ec078800681fb 0x3c605a80690836 0x303c020859b119d 0x123442780f1125a))) (q (q (w 0x1a8c33b805b0652 0x3d405a80fd0d3a 0x106c058809b06aa 0x1274309803d04f6) (w 0xf60348a210012 0x1a7459486370a99 0xf4026405b81b6 0xf6027805700c6)) (q (w 0x27a026c0df0fa5 0x100c12040579342 0x22427f40639406 0x8f42e1821f09fa) (w 0x1b2c179408983ce 0xe442df8619047a 0x6740a6807d070e 0x18a03ec5790112))))) (q (q (q (q (w 0xae2bc807d0056 0x2cc05f80570099 0x241e380850056 0x1ec416402b807a) (w 0xac1e380578a66 0xae01e8009093a 0x212031c3070149 0x2fc06a804d01c6)) (q (w 0x1a449480f70166 0x2144d0804c80f7 0x5fc09b8a2680fb 0x180c23384e701c2) (w 0x2cc20989a10e4a 0x2141b680f5009a 0x1ec09181250136 0x240348a2109ea))) (q (q (w 0x15a03dc02b007a 0x1274015807b1442 0xae027803d0012 0xf634986b10ced) (w 0x76000801d0055 0xa3436785430641 0x3b40d385488057 0x1ee012879680af)) (q (w 0x245a030c01d00c1 0x3d2044c2e30292 0x1a4494809b8a02 0x2c601280a5902e) (w 0x17d413f87470ff1 0xf941f38a0505b2 0x104c1de8467025e 0x2c405980bf0f9e)))) (q (q (q (w 0x7400480610f2e 0xfcc08e86ce8163 0x1a742458163091e 0x4ec07a80d9007a) (w 0x205c034882f0282 0x1edc4048001071a 0x8dc0b7813281b3 0x123c4f3818f0472)) (q (w 0x2d40348163137a 0x122437a40df8c26 0x7c0d680870696 0x2d405d8069000e) (w 0x23fa00fc0df0c26 0x3140c481b117aa 0x37c0f2801f0296 0x36405a80bb00d2))) (q (q (w 0xe3440b8985093a 0x1843db88090002 0x7400480b10fbe 0x21e04d80f8803f) (w 0x257442f81dd10a9 0x2e45c9811d0842 0x56204dc1410606 0xac2e283c30c6a)) (q (w 0x2ec0a883f917f2 0x47404d86cf0652 0x2eb418180b91726 0x7403d80088057) (w 0xb4497883080f7 0xfc407380e50b92 0xef407083e507ce 0x4bc05984f50826)))))) (q (q (q (q (q (w 0x29405f87cf08ce 0xb401587de805b 0x1edc24e80a5017e 0x1ec3cb88171012) (w 0x2400e801f00c2 0x22cc05383fa8013 0x5a200ec6031786 0xef42ff81290732)) (q (w 0x7e032878d0f16 0x1e3c1ed835910f1 0x1e42016c04d118a 0x158c1a440618396) (w 0x108c30c800b0c9a 0x1c441c181cf0686 0x246407584871416 0xf2c3c6801f024e))) (q (q (w 0x72c0e3817b0576 0x72c3cd896500c2 0x6dc036401f8012 0xb200fc053003e) (w 0x231405f8c2b04fe 0x4400a802d809a 0x5ec15d81cb0cb6 0xa43cd8009038e)) (q (w 0x21400f81bb0396 0x6aa008c04f003e 0x3bc04f40158bde 0x1e42008c0010022) (w 0x7e2ae847316b2 0x2462014c0d10f91 0x1e4005858d11fa 0x17c432e80d714ba)))) (q (q (q (w 0x303c0fb879108e6 0xa400f87f3165a 0x4403480090c0a 0x1f9a00fc7d90002) (w 0x262a00fc01f0376 0x63447d816d05f6 0x214462d814305b2 0xa603485ef0aba)) (q (w 0x1eac005858b1491 0x297414f80791732 0x1e3c239865d01ae 0x92a029c5f10bfe) (w 0x24b40348a2100ba 0x1d202ec14b06b6 0x172030c08f07c2 0xa40298075824e))) (q (q (w 0x19c50540538012 0x1840c2405380a6 0x8c09185f108e6 0x18140148053007e) (w 0x7c00080110012 0x27417d89f48047 0x11cc47d816d0392 0x1f0c16c818d02ca)) (q (w 0x146c62d81430066 0x17bc2ae8851002a 0x1e2a00ac0690996 0x11cc02e812300c2) (w 0x5406587d70be2 0x7c00880090046 0xa4012802c802b 0x54042865b01d2))))) (q (q (q (q (w 0x560088009003e 0x282a00fc0d10fa5 0x108c1b0838f13c6 0xb6452b88fb050a) (w 0x17d40028013036a 0x2405684cb0a36 0xf2c40388111442 0x543f187f1003e)) (q (w 0x1d43fe40058022 0x5400887f1000a 0x3234063879a800b 0x7a2009c7e30012) (w 0x46435981db10fe 0x224510854d022e 0xdb403480bf01f2 0x5400280130fa6))) (q (q (w 0xd5447f40058022 0x165406e89730027 0x3bc00483ef1442 0x1600080050022) (w 0x111416f81e10349 0x2464081884f103e 0x4630984871416 0x21b200acb6d0271)) (q (w 0x4200fc2830aaa 0x72c3c240238b2a 0x14004806d0046 0x26f4632818e8047) (w 0x2884008402d8c26 0x1fc05380388023 0x11040ad81d5083a 0x1c05684cb0a36)))) (q (q (q (w 0x1f1405986130fca 0x6c409280c28067 0xcc01cc14b00ba 0x21c05f80bb016a) (w 0xb400887e70faa 0x8c03481e5009e 0x4600280090b2a 0x1654011c1010f15)) (q (w 0x132c0b540338012 0x6404980770096 0x73c096809500de 0x15403287110752) (w 0x71c49982bb0c06 0x24ec28080f88033 0x343c480bf0032 0x2401981cb0f22))) (q (q (w 0x60a00cc011000a 0x38c33380d5175e 0x63a006c069001a 0x2ac2a482050082) (w 0x16c36086a7007a 0x288435186990d3a 0xab4138403d80d2 0x3ec01e8281043e)) (q (w 0x146c51180710216 0x1c3e384410996 0xb40f286130b2a 0x1e2405a80bb0166) (w 0x1a404380bf0f92 0x343c4812f0072 0xcc04380b3017e 0x4400280090b2a))))))) (q (q (q (q (q (q (w 0x16027801900d2 0xb3406e84910025 0x22341e14007980a 0x1c002400d835a) (w 0xc2002c0090b2a 0x2ce40bb4007889a 0x7c406a831b0b86 0x31d2008c0f301f2)) (q (w 0x2bc3c784c71676 0x440598a3d05b2 0x109c32682af0aee 0x73c1a186191376) (w 0x1e6c3c287110be2 0x6dc1e581cb0f16 0x3ac54884410706 0x49c2438a0b1232))) (q (q (w 0x1b4002804f0012 0x127462a81608023 0x4c083804c8027 0xcc64681cb0f36) (w 0x4600280090022 0x121c090880103d5 0x4e30982b7024e 0xe3c40082bf104d)) (q (w 0x111400a81988033 0x87c0d881ad0786 0x1b3c146800e802b 0x7c5b0844502ea) (w 0x2d405d80bf056e 0x5400986130032 0x2d405f82b7009e 0x2152007c6130032)))) (q (q (q (w 0xe7200ac585055e 0x1640ab811d05be 0x1b6433e854d060e 0x6600a86a10d3a) (w 0x27f421c84930019 0x1e14009400d8502 0x4e21081410f26 0x29ec005842302b1)) (q (w 0x5c0aa8081098e 0x25c1ad8b270126 0x1c740e783a9012a 0x17c09183930d16) (w 0x21c069869d00aa 0x1084009878d002a 0x4e3c287930282 0x343c7801f0031))) (q (q (w 0xef423383e70bea 0x3c3c4878d0826 0x2cc05f80bb016a 0x1e2c3c987850026) (w 0x1400485950396 0xdc2a4400d8022 0x1afc33e871d060e 0xc1c2a4400f8d3a)) (q (w 0x1a82008c6bf0cfa 0x200c3f8400f801e 0x1448e800c8027 0x51450189e6801b) (w 0x1f3408c8c1c802b 0x170c51540199252 0x28400c8755047a 0x1a407a8015009e))))) (q (q (q (q (w 0x1403480871442 0x27fc0074015801a 0x288402780690142 0x7e44c80488033) (w 0x13e4326842b0b8d 0x1a9c102818f09f6 0x2fc183834f0006 0x13c00f861b043e)) (q (w 0x1a405d80b50142 0x8140de402d9442 0x1aec36081930d56 0x128c60e888f0a92) (w 0x7c10f802d119e 0x2ec05f80190252 0x13c03480a1016a 0x10ac35a40199442))) (q (q (w 0xc15689fd139a 0xe30d821f060e 0x36c4fe86790035 0xc46788fb0682) (w 0x2ec05f80f7001e 0x13c03480a1016a 0x24b400840039442 0x1a451088990d42)) (q (w 0x3e05a80bb017e 0x124c467813f11f5 0x4944fe802d091a 0x3c2ca80190006) (w 0x1a40508a21009e 0x193408d8a5e8007 0x16fc2a484fb0c9e 0x6e433c823b0d82)))) (q (q (q (w 0x279c5d0818d145e 0x2fc00181450106 0x540348a210176 0xe00680050012) (w 0x48c64689570099 0xca401580910026 0xe0c4c28b9308fe 0x20ec1a0819f08f2)) (q (w 0x14e446783731442 0x3400180010606 0x1c7a000c009000a 0x33400b40038aba) (w 0x1f9401287fc800b 0x3615689cc8013 0x1f52007c04d0f89 0x154c39f40118046))) (q (q (w 0x19bc25a4013857e 0x207200ac001093a 0x5200bc0011116 0x42b340158c0a) (w 0x6e00081128033 0xc0c07b802100ad 0x7e034883b1252 0x8e00082530f35)) (q (w 0xae000866f1339 0x1ca016c00104a5 0x222c4f0897509f6 0x107416c88fb0002) (w 0x1104059809901b6 0x121c5058929123e 0x28841e5849f024e 0xa42ae87910002)))))) (q (q (q (q (q (w 0xe011801b0006 0x8c001802d0029 0x11c129878c8007 0x5600080230006) (w 0xb4302801d0055 0xe00a80230006 0x8c1e582530fe9 0x2062001c0010006)) (q (w 0x5600080030ace 0x129a00ec0030f31 0x541de801d082a 0xf9200ac02d0002) (w 0x222c43580170346 0xd40008473019e 0x107c0008473019e 0xc40c801d004a))) (q (q (w 0xa12001c019002a 0x7040d48345057e 0x23ea00ac6131176 0x734039802109f6) (w 0x49c48f89290cb2 0x1e2c3c883cd0f1a 0x94c02780270006 0xe000801b1442)) (q (w 0xb642518c3707d1 0x7c181883b119e 0x133c12980cf0f22 0x288401383cb093e) (w 0xfbc24e841f0002 0x2ee200bc01b0006 0xb641f583af01ba 0x1e443c6883b08ce)))) (q (q (q (w 0x9c24f8253019e 0x6c00180170002 0x18c2001c0010ace 0x6fa00bc62d1202) (w 0x4123401d824e 0x8600080c8803f 0x127a011c0010865 0x411240258002)) (q (w 0xae000888a8053 0x12c2018c0010075 0x425940338002 0xde0008a44806b) (w 0xf3201cc00113ad 0x44f8403b8002 0x9e0008026807b 0x52000c0010119))) (q (q (w 0xda00ac327089e 0xde347867f02e6 0x1bdc1948447002d 0x2f405b8036802f) (w 0x7fc0fd86a0806f 0x14cc30b80a2807f 0x1062bc8613105a 0x1e5a023c02d0f15)) (q (w 0xb43c44049805a 0x160c054404b8006 0x2f6c2208a010d9e 0x282c09389c90aba) (w 0x1e343cb879b090e 0x1e4400d80250f0a 0x14e027802d004e 0xb43c280430f19))))) (q (q (q (q (w 0x1e32021c04f00a6 0xb400d8785003a 0x1e6200ec04f0086 0x740254043805a) (w 0x5c01b8086803b 0x133c03484f3002a 0xcc3cd86130036 0xb43c287910f2e)) (q (w 0x4644344015804e 0x1a449480f5022e 0x7c01f89e8802f 0x18c00b80b30e8a) (w 0x1e1401480250056 0x6c3c88579001a 0xb400a879b004e 0x1e140208790801b))) (q (q (w 0x34016801b004e 0x12c00e804f002a 0xfbc016846e801b 0x6a001c003001a) (w 0x84002400d8062 0xc006878c800b 0x1143cd400d805a 0x1e2400680158f32)) (q (w 0xf200bc00d130a 0x11fc3c28793000e 0xb400c8017001a 0x1e3a003c02d0f1a) (w 0x1e22006c003005a 0x5e01680070076 0x2c0ef806b0f21 0x21d44388b990a8a)))) (q (q (q (w 0xac62a8001006a 0x34646879b093a 0x600b802d000e 0x30436781871435) (w 0x2314005c80b13ee 0x1c24e87850036 0x3400082e7009e 0x72c00ec003002e)) (q (w 0x84170800a8043 0x4173801d159a 0x34003849d002e 0x1c24e8011009e) (w 0xb400a40018092 0x7aa005c985009a 0x4248848b13fa 0x131c00980b90b56))) (q (q (w 0x346488b330c26 0x58c01740118002 0x12445e982dd13fa 0x17042d540138002) (w 0x40088c050026 0x2c0034011801a 0x6400880010017 0x1274004878e8003)) (q (w 0x279400040098006 0x104c56180048023 0x21424e800f00fa 0x2cc015801e800b) (w 0x30a409a808b0286 0xa43cd8023000a 0x5cc17d84c7009e 0xb400380090022)))))))) (q (q (q (w 0x6c2bc84c709fa 0x1600380090002 0x1654002802d00a1 0x1600380850002) (w 0x42ca8051000d 0x2b5415c8579005a 0x4002800d0a8e 0x2a002c047009e)) (q (w 0x54a004c0050c0a 0x12742188039057e 0x323c5fe8007130a 0x1400485470c26) (w 0x124424589fd0002 0x344e386250f52 0xc00280090002 0x401687928003))) (w 0x190086 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h52 h58 h59 h63 h64 h78 h91 h92 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4149,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1201,Z2203,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z333,Z1507,(R u15 Z2389 15),Z3328⟩,⟨(R u78 Z654 78),(R u36 Z1772 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3824⟩,⟨(R u91 Z980 91),(R u101 Z2000 101),(R u63 Z2815 63),Z4047⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1245 57),(R (R Z2275 u76 76) u100 100),(R u121 Z3150 121)⟩,⟨(R u1 Z420 1),(R u78 Z1543 78),Z2439,Z3524⟩,⟨(R (R u15 Z746 15) u143 143),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2678,Z3914⟩,⟨(R u85 Z1060 85),Z2046,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4083⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,Z3206⟩,⟨Z479,(R u92 Z1650 92),Z2486,Z3641⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101),Z4002⟩,⟨(R u21 Z1085 21),(R u121 Z2100 121),(R u57 Z2926 57),Z4100⟩⟩,⟨⟨(R u36 Z157 36),(R u92 Z1438 92),(R u78 Z2365 78),Z3307⟩,⟨(R u15 Z525 15),(R u36 Z1726 36),Z2573,Z3745⟩,⟨Z928,(R u37 Z1959 37),Z2792,Z4028⟩,⟨(R u21 Z1144 21),Z2154,(R u121 Z2942 121),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1216,Z2218,(R u92 Z3091 92)⟩,⟨(R Z375 u136 136),Z1527,(R u63 Z2394 63),Z3488⟩,⟨(R u78 Z719 78),Z1782,Z2630,Z3868⟩,⟨Z1001,(R u36 Z2018 36),Z2838,(R Z4068 u32 32)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1271 121),(R u37 Z2284 37),Z3168⟩,⟨(R u65 Z440 65),Z1548,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3548⟩,⟨(R u12 Z795 12),(R u37 (R Z1888 u5 5) 37),Z2691,Z3982⟩,⟨(R u85 Z1065 85),Z2057,Z2888,Z4087⟩⟩,⟨⟨(R u65 Z125 65),(R u92 (R u91 Z1369 91) 92),Z2340,Z3210⟩,⟨Z495,(R u37 (R u1 Z1666 1) 37),Z2511,Z3651⟩,⟨Z897,(R u37 Z1911 37),Z2765,Z4010⟩,⟨(R u85 Z1107 85),Z2112,(R u121 Z2930 121),Z4117⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u21 Z1452 21),Z2369,(R Z3311 u127 127)⟩,⟨(R (R Z560 u76 76) u79 79),Z1732,Z2588,Z3769⟩,⟨Z932,(R u37 Z1970 37),Z2796,Z4032⟩,⟨(R u85 Z1159 85),Z2167,(R u121 Z2973 121),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1223,Z2222,Z3105⟩,⟨Z403,Z1533,(R u63 (R u15 Z2401 15) 63),Z3500⟩,⟨(R u78 Z723 78),Z1810,Z2642,(R Z3903 u32 32)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2023 36),(R Z2856 u127 127),(R Z4072 u32 32)⟩⟩,⟨⟨(R u65 Z70 65),Z1288,(R u101 Z2307 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z455,(R u91 Z1580 91),Z2470,Z3598⟩,⟨Z823,(R u101 Z1892 101),(R Z2699 u100 100),Z3991⟩,⟨(R u85 Z1073 85),(R u57 Z2067 57),Z2907,Z4092⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1393 91),(R Z2351 u14 14),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),Z2548,Z3666⟩,⟨Z903,(R u101 Z1934 101),Z2769,(R Z4019 u32 32)⟩,⟨(R u85 Z1112 85),Z2126,(R u121 Z2934 121),Z4121⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1470 u157 157),(R u78 Z2373 78),Z3317⟩,⟨(R u12 Z576 12),Z1757,Z2592,Z3811⟩,⟨Z943,(R Z1983 u167 167),Z2802,Z4039⟩,⟨(R u85 Z1169 85),Z2181,(R u121 Z2978 121),Z4139⟩⟩⟩,⟨⟨⟨⟨Z35,Z4165,Z35,Z35⟩,Z1228,Z2261,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z408 1),Z1539,(R (R Z2432 u79 79) u127 127),Z3517⟩,⟨(R u15 Z731 15),(R u36 Z1819 36),Z2646,Z3909⟩,⟨(R u21 Z1046 21),(R u36 Z2029 36),Z2863,(R Z4076 u32 32)⟩⟩,⟨⟨(R u1 Z92 1),Z1305,(R u101 Z2317 101),Z3187⟩,⟨Z469,(R u92 Z1643 92),Z2482,Z3613⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37),Z3997⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z2911,Z4096⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u92 (R u91 Z1425 91) 92),Z2358,Z3303⟩,⟨(R u12 Z516 12),Z1712,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3694⟩,⟨Z922,(R u101 Z1939 101),Z2777,Z4024⟩,⟨(R u21 Z1131 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2938 121),Z4126⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1490 85),Z2382,Z3322⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1762 u100 100),Z2610,Z3818⟩,⟨Z969,(R u101 Z1996 101),(R u63 Z2811 63),Z4043⟩,⟨Z1188,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2982 121),Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4150,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1203 u32 32),Z2205,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1518,(R u63 Z2390 63),Z3376⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1773 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3825⟩,⟨(R u91 Z982 91),Z2011,(R u63 Z2823 63),Z4048⟩⟩,⟨⟨(R u1 Z45 1),(R Z1256 u27 27),Z2276,(R Z3155 u127 127)⟩,⟨(R u1 Z421 1),Z1544,Z2444,Z3525⟩,⟨Z777,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2680,Z3915⟩,⟨(R u85 Z1061 85),Z2051,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1325 92),Z2330,Z3207⟩,⟨(R Z484 u14 14),(R u92 Z1651 92),Z2487,Z3642⟩,⟨Z883,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101),Z4004⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),(R u57 Z2927 57),Z4114⟩⟩,⟨⟨(R u12 Z158 12),(R u92 (R Z1446 u76 76) 92),Z2366,Z3308⟩,⟨(R u15 Z530 15),(R u36 Z1727 36),Z2579,Z3746⟩,⟨Z929,(R u37 Z1960 37),Z2793,Z4029⟩,⟨(R u85 Z1156 85),Z2164,(R u121 Z2943 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4155,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1217,Z2219,(R u92 Z3097 92)⟩,⟨Z400,(R u78 Z1529 78),(R u15 Z2395 15),Z3491⟩,⟨(R u78 Z720 78),Z1785,Z2636,Z3899⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2019,Z2839,(R Z4069 u32 32)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 (R u91 Z1274 91) 121),(R u37 Z2287 37),Z3178⟩,⟨(R u65 Z443 65),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3551⟩,⟨(R u78 Z817 78),(R u101 Z1889 101),(R Z2696 u100 100),Z3984⟩,⟨(R u85 Z1066 85),(R Z2059 u100 100),Z2889,Z4088⟩⟩,⟨⟨(R u65 Z126 65),(R u92 (R u91 Z1370 91) 92),Z2341,(R u63 Z3231 63)⟩,⟨(R u78 Z502 78),(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3661⟩,⟨Z898,(R u37 Z1913 37),Z2766,Z4012⟩,⟨(R u85 Z1108 85),Z2117,(R u121 Z2931 121),Z4118⟩⟩,⟨⟨Z173,(R u21 Z1456 21),(R u78 Z2370 78),(R Z3312 u127 127)⟩,⟨(R u12 Z566 12),Z1737,Z2589,Z3773⟩,⟨Z934,(R u37 Z1971 37),Z2797,(R Z4035 u32 32)⟩,⟨(R u85 Z1166 85),Z2168,(R u121 Z2974 121),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4159,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1225,Z2250,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z404,(R u78 Z1536 78),(R u63 (R u15 Z2402 15) 63),Z3501⟩,⟨(R u15 Z727 15),Z1811,Z2643,Z3905⟩,⟨(R u92 Z1017 92),(R u36 Z2024 36),(R Z2858 u127 127),(R Z4073 u32 32)⟩⟩,⟨⟨(R u65 Z71 65),Z1293,(R u101 Z2310 101),(R (R Z3182 u64 64) u190 190)⟩,⟨Z459,(R u91 Z1584 91),Z2472,Z3601⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z2700,Z3992⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),Z2908,Z4093⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R u91 Z1421 91) 92),(R Z2353 u14 14),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z509 u76 76),(R u101 (R u65 Z1698 65) 101),Z2551,Z3668⟩,⟨Z904,(R u101 Z1936 101),Z2770,Z4020⟩,⟨Z1128,Z2135,(R u121 Z2935 121),Z4122⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u85 Z1481 85),(R u78 Z2374 78),Z3318⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1758,Z2593,Z3813⟩,⟨Z946,(R u101 Z1985 101),Z2803,Z4040⟩,⟨(R u85 Z1170 85),Z2188,(R u121 Z2979 121),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1231,(R (R Z2271 u76 76) u100 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z411 1),(R u78 Z1540 78),(R (R Z2434 u79 79) u127 127),Z3519⟩,⟨(R u15 Z734 15),(R u36 Z1825 36),Z2674,Z3910⟩,⟨(R u21 Z1049 21),(R u36 Z2030 36),Z2869,(R Z4077 u32 32)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3192⟩,⟨(R u12 Z473 12),(R u92 Z1644 92),Z2483,Z3632⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),(R u37 (R u21 Z2720 21) 37),Z3998⟩,⟨(R u21 Z1080 21),Z2086,(R u57 Z2923 57),Z4097⟩⟩,⟨⟨(R u36 Z151 36),(R u92 (R u91 Z1427 91) 92),(R u78 Z2359 78),Z3304⟩,⟨(R u15 (R u12 Z517 12) 15),(R u36 Z1723 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3697⟩,⟨Z924,(R u101 Z1941 101),Z2778,Z4025⟩,⟨(R u21 Z1133 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2939 121),Z4127⟩⟩,⟨⟨(R u78 Z291 78),(R u85 Z1493 85),(R u63 Z2385 63),Z3323⟩,⟨Z618,Z1765,Z2613,Z3820⟩,⟨(R u91 Z971 91),(R u101 Z1997 101),Z2812,Z4044⟩,⟨Z1189,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3027 121),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4151,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1206 u32 32),Z2214,Z3052⟩,⟨Z353,(R (R Z1521 u14 14) u32 32),(R u15 Z2391 15),Z3412⟩,⟨(R u78 Z700 78),(R u36 Z1774 36),(R (R Z2620 u59 59) u179 179),Z3854⟩,⟨Z989,(R u36 Z2016 36),(R u63 Z2824 63),(R Z4065 u32 32)⟩⟩,⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1265 91) 121),(R u37 Z2278 37),Z3158⟩,⟨(R u65 Z434 65),(R u78 Z1545 78),Z2450,Z3545⟩,⟨(R u15 (R u12 Z782 12) 15),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2684,Z3916⟩,⟨(R u85 Z1062 85),Z2052,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4085⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1328 92),Z2332,Z3208⟩,⟨(R u78 Z491 78),Z1656,Z2488,Z3644⟩,⟨Z894,(R u37 Z1908 37),Z2753,Z4007⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),(R u57 Z2928 57),Z4115⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1447,Z2367,Z3309⟩,⟨(R u91 Z554 91),(R u36 Z1728 36),Z2580,Z3747⟩,⟨Z930,(R u37 Z1961 37),Z2794,Z4030⟩,⟨(R u85 Z1157 85),Z2165,(R u121 Z2944 121),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1221,Z2220,(R u92 Z3098 92)⟩,⟨Z401,Z1530,(R u63 (R u15 Z2398 15) 63),Z3495⟩,⟨(R u78 Z721 78),Z1791,Z2639,Z3900⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2020,Z2842,(R Z4070 u32 32)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 (R u91 Z1277 91) 121),(R Z2299 u173 173),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u63 (R u15 Z1569 15) 63),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3557⟩,⟨(R u78 Z818 78),(R u101 Z1890 101),(R Z2697 u100 100),(R Z3987 u32 32)⟩,⟨(R u85 Z1068 85),(R Z2060 u100 100),Z2897,Z4089⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u91 Z1372 91) 92),Z2343,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z503 78),(R u37 (R u1 Z1677 1) 37),Z2537,Z3663⟩,⟨Z899,(R u101 Z1932 101),Z2767,Z4014⟩,⟨(R u85 Z1109 85),Z2122,(R u121 Z2932 121),Z4119⟩⟩,⟨⟨Z179,(R u21 Z1458 21),(R u78 Z2371 78),(R Z3314 u127 127)⟩,⟨(R u12 Z567 12),Z1755,Z2590,Z3774⟩,⟨Z936,(R u37 Z1972 37),Z2798,Z4036⟩,⟨(R u85 Z1167 85),Z2169,(R u121 Z2975 121),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4162,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1226,Z2252,(R u57 Z3111 57)⟩,⟨Z405,Z1537,Z2409,Z3505⟩,⟨(R u15 Z728 15),(R Z1813 u100 100),Z2644,Z3907⟩,⟨Z1022,Z2025,Z2859,(R Z4074 u32 32)⟩⟩,⟨⟨Z88,Z1294,(R u101 Z2313 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z462 12),(R (R Z1603 u79 79) u127 127),Z2473,Z3602⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37),Z3995⟩,⟨Z1076,(R u57 Z2074 57),Z2909,Z4094⟩⟩,⟨⟨Z141,(R u92 (R u91 Z1422 91) 92),(R Z2354 u14 14),Z3301⟩,⟨Z512,(R u101 (R u65 Z1703 65) 101),Z2560,Z3670⟩,⟨Z906,(R u101 Z1937 101),Z2771,Z4021⟩,⟨Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2936 121),Z4124⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1482 85),(R u78 Z2375 78),Z3319⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1760 u100 100),Z2594,Z3816⟩,⟨(R Z957 u27 27),(R u101 Z1986 101),Z2804,Z4041⟩,⟨(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2980 121),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1235,(R (R Z2273 u76 76) u100 100),(R u121 Z3137 121)⟩,⟨(R u1 Z414 1),Z1541,Z2435,Z3521⟩,⟨(R u15 Z736 15),(R u36 Z1831 36),Z2675,Z3912⟩,⟨(R u21 Z1050 21),Z2035,Z2875,Z4081⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3193⟩,⟨(R u12 Z474 12),(R u92 Z1645 92),Z2484,Z3635⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨(R u21 Z1081 21),(R u121 Z2093 121),(R u57 Z2924 57),Z4098⟩⟩,⟨⟨(R u12 Z155 12),(R u92 (R u91 Z1429 91) 92),Z2361,Z3305⟩,⟨(R u15 (R u12 Z519 12) 15),(R u36 Z1724 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3703⟩,⟨Z925,Z1957,Z2790,Z4026⟩,⟨(R u21 Z1140 21),Z2145,(R u121 Z2940 121),Z4128⟩⟩,⟨⟨(R Z296 u69 69),Z1496,(R u15 Z2386 15),Z3325⟩,⟨(R u78 Z650 78),(R u36 Z1770 36),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3821⟩,⟨Z972,(R u101 Z1998 101),Z2813,Z4045⟩,⟨Z1194,Z2198,(R u121 Z3028 121),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1215,Z2217,(R u92 Z3088 92)⟩,⟨Z373,(R (R Z1524 u14 14) u32 32),(R u63 (R u15 Z2392 15) 63),Z3417⟩,⟨(R u78 Z709 78),(R u36 Z1775 36),Z2627,Z3866⟩,⟨Z990,(R u36 Z2017 36),Z2829,(R Z4066 u32 32)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R u37 Z2281 37),Z3166⟩,⟨(R u65 Z437 65),(R u78 Z1546 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩,⟨(R u15 (R u12 Z784 12) 15),(R u37 Z1875 37),Z2686,Z3981⟩,⟨(R u85 Z1064 85),Z2053,Z2887,Z4086⟩⟩,⟨⟨(R u65 Z118 65),Z1339,Z2335,Z3209⟩,⟨(R u78 Z492 78),Z1659,(R u57 Z2490 57),Z3645⟩,⟨Z896,(R u37 Z1910 37),Z2764,Z4008⟩,⟨(R u85 Z1106 85),(R u121 Z2109 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4116⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1449 21),(R u78 Z2368 78),Z3310⟩,⟨(R u91 Z558 91),Z1729,Z2586,Z3756⟩,⟨Z931,(R u37 Z1969 37),Z2795,Z4031⟩,⟨(R u85 Z1158 85),Z2166,(R u121 Z2945 121),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1222,Z2221,Z3099⟩,⟨Z402,(R u78 Z1532 78),(R u63 Z2399 63),Z3496⟩,⟨(R u78 Z722 78),Z1808,Z2641,Z3901⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2022 36),Z2851,(R Z4071 u32 32)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1280 121),(R u101 Z2304 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R u63 (R u15 Z1573 15) 63),Z2467,Z3559⟩,⟨(R u78 Z819 78),(R u101 Z1891 101),(R Z2698 u100 100),(R Z3988 u32 32)⟩,⟨(R u85 Z1069 85),Z2064,Z2906,Z4090⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R u91 Z1375 91) 92),Z2346,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z504 78),(R u37 (R u1 Z1678 1) 37),Z2541,Z3665⟩,⟨Z901,(R u101 Z1933 101),Z2768,Z4017⟩,⟨(R u85 Z1111 85),Z2124,(R u121 Z2933 121),Z4120⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u21 Z1462 21),Z2372,(R Z3315 u127 127)⟩,⟨(R u12 Z570 12),Z1756,Z2591,Z3810⟩,⟨Z942,(R u37 Z1974 37),Z2799,Z4037⟩,⟨(R u85 Z1168 85),Z2170,(R u121 Z2977 121),Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4163,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1227,Z2255,(R u57 Z3112 57)⟩,⟨Z406,(R u78 Z1538 78),Z2413,Z3506⟩,⟨(R u15 Z730 15),(R Z1814 u100 100),Z2645,Z3908⟩,⟨Z1038,(R u36 Z2028 36),Z2862,(R Z4075 u32 32)⟩⟩,⟨⟨(R u1 Z91 1),Z1296,(R u101 Z2316 101),Z3186⟩,⟨(R u12 Z463 12),(R u92 Z1637 92),Z2480,Z3603⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37),Z3996⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z2910,Z4095⟩⟩,⟨⟨(R u12 Z149 12),(R u92 (R u91 Z1424 91) 92),Z2356,Z3302⟩,⟨(R u15 (R u12 Z513 12) 15),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3689⟩,⟨Z908,(R u101 Z1938 101),Z2776,Z4023⟩,⟨(R u21 Z1130 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2937 121),Z4125⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1488 85),Z2376,Z3321⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1761 u100 100),Z2606,Z3817⟩,⟨(R Z962 u27 27),(R u101 Z1995 101),Z2806,Z4042⟩,⟨Z1182,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2981 121),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1242 57),(R (R Z2274 u76 76) u100 100),(R u121 Z3138 121)⟩,⟨(R u1 Z415 1),(R u78 Z1542 78),Z2437,Z3522⟩,⟨(R u15 Z743 15),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2677,Z3913⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2045,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4082⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3205⟩,⟨(R u12 Z475 12),(R u92 Z1649 92),Z2485,Z3639⟩,⟨(R u85 (R u65 Z873 65) 85),Z1905,(R u101 (R u85 Z2742 85) 101),Z4001⟩,⟨(R u21 Z1083 21),(R u121 Z2096 121),(R u57 Z2925 57),Z4099⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u92 Z1431 92),(R u78 Z2362 78),Z3306⟩,⟨(R u12 Z521 12),(R u36 Z1725 36),Z2570,Z3742⟩,⟨Z927,Z1958,Z2791,Z4027⟩,⟨(R u21 Z1142 21),Z2152,(R u121 Z2941 121),Z4129⟩⟩,⟨⟨Z300,Z1500,(R u63 Z2388 63),Z3327⟩,⟨(R u78 Z651 78),(R u36 Z1771 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3823⟩,⟨(R u91 Z979 91),(R u101 Z1999 101),(R u63 Z2814 63),Z4046⟩,⟨Z1195,Z2201,(R u121 Z3039 121),Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
