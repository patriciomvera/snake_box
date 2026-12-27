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
private def s2680311 : Store4 := (node (node (node (node (node (lf 57349) (lf 1794253) (lf 132507192058063) (lf 126459138850916)) (node (lf 7748434236364146507923) (lf 14295916691) (lf 16980598971) (lf 7748434236364146507923)) (node (lf 1368103) (lf 15101305051) (lf 3260747) (lf 1368103)) (node (lf 2039989) (lf 61029808136231) (lf 117659019165736) (lf 2039989))) (node (node (lf 4630585349) (lf 14832738501) (lf 1153054011731837136) (lf 16913358972)) (node (lf 117110136283269) (lf 9003002017000365523092) (lf 901214) (lf 117110136283269)) (node (lf 876603) (lf 6510338139) (lf 3309935) (lf 876603)) (node (lf 565315) (lf 128108608659625) (lf 12080472116) (lf 565315))) (node (node (lf 9597689991) (lf 14027448463) (lf 2023635) (lf 9597689991)) (node (lf 14698373275) (lf 9076770979996205891734) (lf 3350935) (lf 14698373275)) (node (lf 909359) (lf 6510313552) (lf 136349106503696) (lf 909359)) (node (lf 97926681115943859833552900) (lf 1941739) (lf 1597547) (lf 97926681115943859833552900))) (node (node (lf 13758505101) (lf 132506252353743) (lf 16712130775) (lf 13758505101)) (node (lf 1859747) (lf 16846135515) (lf 3326251) (lf 1859747)) (node (lf 1482931) (lf 1876069) (lf 15301640227) (lf 1482931)) (node (lf 127008023044231) (lf 139104396091565) (lf 138552693194836) (lf 127008023044231)))) (node (node (node (lf 1204357) (lf 1794243) (lf 1080995317913600174) (lf 136354743648356)) (node (lf 46732801122323) (lf 8043744303020015894674) (lf 8389501021) (lf 46732801122323)) (node (lf 10847144907794593103878) (lf 123709890928845) (lf 3162451) (lf 10847144907794593103878)) (node (lf 483355) (lf 60480052314150) (lf 11275165736) (lf 483355))) (node (node (lf 13221568645) (lf 15906480269) (lf 1007699) (lf 13221568645)) (node (lf 188423) (lf 51682885648454) (lf 141303956250849) (lf 188423)) (node (lf 1433763) (lf 794719) (lf 3219847) (lf 1433763)) (node (lf 1614019) (lf 136905372803301) (lf 14227767363) (lf 1614019))) (node (node (lf 2751537159) (lf 16040845519) (lf 9224480056518695862450) (lf 2751537159)) (node (lf 120956615032972) (lf 136903762043093) (lf 3178789) (lf 120956615032972)) (node (lf 12819226767) (lf 123709890961569) (lf 12080021539) (lf 12819226767)) (node (lf 125908377182341) (lf 1941613) (lf 16643981379) (lf 125908377182341))) (node (node (lf 1187857) (lf 123709085556881) (lf 2023639) (lf 1187857)) (node (lf 55528894275589) (lf 1810525) (lf 3227955) (lf 55528894275589)) (node (lf 1482805) (lf 55531914428452) (lf 1925155) (lf 1482805)) (node (lf 5436399625) (lf 130307497500845) (lf 14362173526) (lf 5436399625)))) (node (node (node (lf 1335431) (lf 6241787981) (lf 7584211025) (lf 131956831289446)) (node (lf 46732801122309) (lf 50583239802900) (lf 1153060609606975724) (lf 46732801122309)) (node (lf 15503581351) (lf 15101305037) (lf 3342685) (lf 15503581351)) (node (lf 1126004372998078618) (lf 9076870068535266394310) (lf 138549740404776) (lf 1126004372998078618))) (node (node (lf 13221666949) (lf 6376005711) (lf 679987) (lf 13221666949)) (node (lf 14429642887) (lf 122610110881991) (lf 3162371) (lf 14429642887)) (node (lf 1925307) (lf 123710025195735) (lf 98965710602256) (lf 1925307)) (node (lf 1613893) (lf 1080992019110461608) (lf 15033172035) (lf 1613893))) (node (node (lf 2751602697) (lf 6510223439) (lf 16712114357) (lf 2751602697)) (node (lf 1335331) (lf 136354476007638) (lf 3211559) (lf 1335331)) (node (lf 925743) (lf 8302034753247350751392) (lf 1335363) (lf 925743)) (node (lf 1630279) (lf 68726792429645) (lf 117661971955796) (lf 1630279))) (node (node (lf 936836693155233932) (lf 1080978823360118928) (lf 17249018073) (lf 936836693155233932)) (node (lf 125905692598437) (lf 53332555767885) (lf 3342661) (lf 125905692598437)) (node (lf 1098977826827436180) (lf 130307766132901) (lf 16107462768) (lf 1098977826827436180)) (node (lf 5369282568) (lf 1957999) (lf 138552827412566) (lf 5369282568)))) (node (node (node (lf 873787397950718084) (lf 7315628109) (lf 132507057856721) (lf 16108052592)) (node (lf 117110136283283) (lf 9003002018649834406084) (lf 1153060609204256988) (lf 117110136283283)) (node (lf 22542538801160) (lf 16980353237) (lf 3260781) (lf 22542538801160)) (node (lf 1024053) (lf 9076870068535266164902) (lf 117659824472116) (lf 1024053))) (node (node (lf 2617319431) (lf 7449731143) (lf 2007267) (lf 2617319431)) (node (lf 180232) (lf 122609976533143) (lf 3252619) (lf 180232)) (node (lf 15906218125) (lf 53332690051153) (lf 123154966773776) (lf 15906218125)) (node (lf 5704818693) (lf 893035) (lf 15435874371) (lf 5704818693))) (node (node (lf 92918464454789) (lf 7584096337) (lf 16443547861) (lf 92918464454789)) (node (lf 811043) (lf 6241869907) (lf 3195179) (lf 811043)) (node (lf 1369155862459121680) (lf 9445746396616225063072) (lf 14362001443) (lf 1369155862459121680)) (node (lf 98531217821735768159698950) (lf 139104396091621) (lf 14227955796) (lf 98531217821735768159698950))) (node (node (lf 1543675923) (lf 5704933395) (lf 8389615707) (lf 1543675923)) (node (lf 125906229436549) (lf 12839492374438441861196) (lf 3342663) (lf 125906229436549)) (node (lf 1564823) (lf 9003074085041039229092) (lf 98967321215016) (lf 1564823)) (node (lf 745551) (lf 7449927759) (lf 15772418144) (lf 745551))))) (node (node (node (node (lf 548871) (lf 1925325) (lf 132507192058031) (lf 15301697636)) (node (lf 1220629) (lf 14698602707) (lf 16846119099) (lf 1220629)) (node (lf 56628003282983) (lf 139103053766869) (lf 3293515) (lf 56628003282983)) (node (lf 2039977) (lf 60480052543558) (lf 123156577386536) (lf 2039977))) (node (node (lf 2483200005) (lf 15906480325) (lf 1153054011731804368) (lf 136355548954736)) (node (lf 1237015) (lf 9003002018649834291348) (lf 141304224751857) (lf 1237015)) (node (lf 1342130966965370914) (lf 6510338135) (lf 3342703) (lf 1342130966965370914)) (node (lf 581699) (lf 136905372803303) (lf 15772057652) (lf 581699))) (node (node (lf 13355901063) (lf 14966972615) (lf 2056419) (lf 13355901063)) (node (lf 119859250946194) (lf 9076798002144061472918) (lf 3178773) (lf 119859250946194)) (node (lf 7449468967) (lf 141302345490649) (lf 138548129792016) (lf 7449468967)) (node (lf 125908377247941) (lf 1958123) (lf 1925315) (lf 125908377247941))) (node (node (lf 113809185431687) (lf 123709085573265) (lf 2040055) (lf 113809185431687)) (node (lf 1351717) (lf 14698569883) (lf 3178801) (lf 1351717)) (node (lf 12148170899) (lf 55531981545509) (lf 15302156388) (lf 12148170899)) (node (lf 963883583311200390) (lf 132507057627309) (lf 123159664394326) (lf 963883583311200390)))) (node (node (node (lf 1335429) (lf 1053962173398220994) (lf 1974385) (lf 138553766936676)) (node (lf 3556941829) (lf 1744981) (lf 68727664902236) (lf 3556941829)) (node (lf 127005338443943) (lf 139103322218709) (lf 3178845) (lf 127005338443943)) (node (lf 16845889723) (lf 128108608413863) (lf 15771959336) (lf 16845889723))) (node (node (lf 11074117765) (lf 8707854109071898083468) (lf 1007667) (lf 11074117765)) (node (lf 712727) (lf 51682885648406) (lf 141304157634784) (lf 712727)) (node (lf 1532079) (lf 778331) (lf 9663963152) (lf 1532079)) (node (lf 1630403) (lf 132506789388457) (lf 14228676692) (lf 1630403))) (node (node (lf 73735) (lf 16040714383) (lf 16980582645) (lf 73735)) (node (lf 120957017686156) (lf 136904298930391) (lf 3227941) (lf 120957017686156)) (node (lf 16040583343) (lf 141302345441489) (lf 12080930868) (lf 16040583343)) (node (lf 954875284410613892) (lf 68727060930661) (lf 16644595832) (lf 954875284410613892))) (node (node (lf 720655664502898824) (lf 132505178579089) (lf 2039929) (lf 720655664502898824)) (node (lf 10773132748219717271556) (lf 53332555817045) (lf 3178813) (lf 10773132748219717271556)) (node (lf 3557072917) (lf 486444291670442020) (lf 1335403) (lf 3557072917)) (node (lf 5436383241) (lf 139104127393965) (lf 15772336214) (lf 5436383241)))) (node (node (node (lf 1597575) (lf 7315529805) (lf 62129789829200) (lf 136354877866086)) (node (lf 10182981059645083369476) (lf 46734747664404) (lf 1153060609606975708) (lf 10182981059645083369476)) (node (lf 15503515783) (lf 16980386013) (lf 3318163) (lf 15503515783)) (node (lf 483381) (lf 9076870068535266394278) (lf 12080144436) (lf 483381))) (node (node (lf 13221798021) (lf 7449747535) (lf 67076786634802) (lf 13221798021)) (node (lf 1543675913) (lf 135804250415303) (lf 3187075) (lf 1543675913)) (node (lf 1053944579064430754) (lf 123710025162959) (lf 13087408144) (lf 1053944579064430754)) (node (lf 5704884293) (lf 1117020816129425576) (lf 15033983072) (lf 5704884293))) (node (node (lf 139273) (lf 7583965263) (lf 16980549861) (lf 139273)) (node (lf 303139) (lf 136354476007636) (lf 3227943) (lf 303139)) (node (lf 335889) (lf 9445746397716005191840) (lf 1597603) (lf 335889)) (node (lf 6912860231) (lf 13429734148749317144652) (lf 123159530176596) (lf 6912860231))) (node (node (lf 936836693155233928) (lf 1728595) (lf 9445854497302812360920) (lf 936836693155233928)) (node (lf 125906229469349) (lf 68725987057749) (lf 3211591) (lf 125906229469349)) (node (lf 1466535) (lf 128108474179749) (lf 16644333688) (lf 1466535)) (node (lf 5369266184) (lf 7584211047) (lf 125359358771296) (lf 5369266184)))) (node (node (node (lf 1089541) (lf 14027432133) (lf 9445818464107210014928) (lf 16643981419)) (node (lf 12147925125) (lf 8117540287063797563540) (lf 8188182622) (lf 12147925125)) (node (lf 11342766245) (lf 16980353229) (lf 3342701) (lf 11342766245)) (node (lf 173731159162932) (lf 9076870067985174806694) (lf 123157382692916) (lf 173731159162932))) (node (node (lf 4764803079) (lf 7449862223) (lf 2007251) (lf 4764803079)) (node (lf 163848) (lf 9076798002144061571270) (lf 3260675) (lf 163848)) (node (lf 129753983254668) (lf 53332622934096) (lf 126453501706256) (lf 129753983254668)) (node (lf 6778560517) (lf 909419) (lf 15436636262) (lf 6778560517))) (node (node (lf 92368171745412) (lf 6510223377) (lf 16443547829) (lf 92368171745412)) (node (lf 1351843) (lf 8255152219) (lf 3244331) (lf 1351843)) (node (lf 1466419) (lf 1859683) (lf 14362632278) (lf 1466419)) (node (lf 127008023109831) (lf 132507057823949) (lf 15772319828) (lf 127008023109831))) (node (node (lf 10134659219) (lf 102157552558725185994768402) (lf 1007707) (lf 10134659219)) (node (lf 6641602578041397330052) (lf 12839492372788973043788) (lf 3162443) (lf 6641602578041397330052)) (node (lf 1368215) (lf 9003056068993060733092) (lf 11274838056) (lf 1368215)) (node (lf 12175328519692063703106) (lf 7449927727) (lf 131956428636256) (lf 12175328519692063703106))))) (node (node (node (node (lf 548883) (lf 1695939) (lf 132507191861423) (lf 15772450916)) (node (lf 3556941843) (lf 14430134419) (lf 1135045110511911098) (lf 3556941843)) (node (lf 56627600613383) (lf 14832853205) (lf 3342667) (lf 56627600613383)) (node (lf 16644473000) (lf 60480052543526) (lf 125355600674856) (lf 16644473000))) (node (node (lf 4630683653) (lf 13758931085) (lf 1153054011597586640) (lf 138554572243056)) (node (lf 188435) (lf 1761367) (lf 141304224751841) (lf 188435)) (node (lf 1433773) (lf 6510338127) (lf 3252619) (lf 1433773)) (node (lf 680003) (lf 132506789404841) (lf 131953475846196) (lf 680003))) (node (node (lf 13356032135) (lf 16040714439) (lf 2056403) (lf 13356032135)) (node (lf 14832328845) (lf 9076798001593970114710) (lf 3227925) (lf 14832328845)) (node (lf 11745419407) (lf 123709890961617) (lf 11274616867) (lf 11745419407)) (node (lf 117111747289221) (lf 1925347) (lf 16107044931) (lf 117111747289221))) (node (node (lf 113811198713999) (lf 132505178595473) (lf 16577781975) (lf 113811198713999)) (node (lf 55528894308389) (lf 16846119067) (lf 3244337) (lf 55528894308389)) (node (lf 1532083) (lf 59380406698052) (lf 15435874339) (lf 1532083)) (node (lf 1035941177349128326) (lf 139104127590605) (lf 125358687682646) (lf 1035941177349128326)))) (node (node (node (lf 1597573) (lf 1679437) (lf 62129856946257) (lf 15435915366)) (node (lf 5704425477) (lf 51132995510293) (lf 141304224768237) (lf 5704425477)) (node (lf 15503532199) (lf 15101305045) (lf 3277149) (lf 15503532199)) (node (lf 12550824091) (lf 127008828350631) (lf 131952670539816) (lf 12550824091))) (node (node (lf 13221601413) (lf 1695823) (lf 811091) (lf 13221601413)) (node (lf 5838659591) (lf 51682885550102) (lf 141304157569248) (lf 5838659591)) (node (lf 1925295) (lf 778327) (lf 10939924496) (lf 1925295)) (node (lf 1728707) (lf 136904835899561) (lf 14362001475) (lf 1728707))) (node (node (lf 2751537157) (lf 8781650092566125265038) (lf 16712114405) (lf 2751537157)) (node (lf 6308446222) (lf 136904298930389) (lf 3309861) (lf 6308446222)) (node (lf 16040452239) (lf 123709622460577) (lf 548899) (lf 16040452239)) (node (lf 1026932878448541828) (lf 62129722662989) (lf 16912449603) (lf 1026932878448541828))) (node (node (lf 7674566190327676371080) (lf 132506252353681) (lf 16712114409) (lf 7674566190327676371080)) (node (lf 10773348927598900822020) (lf 68725987057755) (lf 3350935) (lf 10773348927598900822020)) (node (lf 29140413874196) (lf 59380406452260) (lf 1925283) (lf 29140413874196)) (node (lf 5369282628) (lf 8855504637150434525356) (lf 131955757547606) (lf 5369282628)))) (node (node (node (lf 1335443) (lf 6241755205) (lf 141303419363565) (lf 138553901154406)) (node (lf 12147925139) (lf 50583239688212) (lf 1153060609606910172) (lf 12147925139)) (node (lf 1384489) (lf 139103053717709) (lf 3178861) (lf 1384489)) (node (lf 1024059) (lf 8781695141208057757862) (lf 13087703092) (lf 1024059))) (node (node (lf 1105927) (lf 5436465167) (lf 2023669) (lf 1105927)) (node (lf 180244) (lf 119311441649815) (lf 3195139) (lf 180244)) (node (lf 11611185293) (lf 123160269373646) (lf 116557896908816) (lf 11611185293)) (node (lf 6778626117) (lf 1117024664621449384) (lf 15301640259) (lf 6778626117))) (node (node (lf 335881) (lf 6510223437) (lf 16980549845) (lf 335881)) (node (lf 319523) (lf 1794139) (lf 3309863) (lf 319523)) (node (lf 925737) (lf 9445746397716005126304) (lf 14227767331) (lf 925737)) (node (lf 6912925767) (lf 13429788193594314408012) (lf 125358553464916) (lf 6912925767))) (node (node (lf 936836693155217544) (lf 5839167571) (lf 2056315) (lf 936836693155217544)) (node (lf 125905424130181) (lf 68725987057741) (lf 3227975) (lf 125905424130181)) (node (lf 1466519) (lf 130307497435301) (lf 16912449571) (lf 1466519)) (node (lf 647245) (lf 7584211023) (lf 126458870415456) (lf 647245)))) (node (node (node (lf 1409359877) (lf 14832771277) (lf 1153054011731837160) (lf 16644923512)) (node (lf 14295408773) (lf 9003002018649834406036) (lf 999534) (lf 14295408773)) (node (lf 15637749925) (lf 1826911) (lf 3211631) (lf 15637749925)) (node (lf 12819316910) (lf 132506789404901) (lf 125356405981236) (lf 12819316910))) (node (node (lf 2617434119) (lf 14027448519) (lf 2007219) (lf 2617434119)) (node (lf 12550627475) (lf 8191327264458147414166) (lf 3293443) (lf 12550627475)) (node (lf 1433647) (lf 6510329948) (lf 15771762704) (lf 1433647)) (node (lf 55531042086981) (lf 876643) (lf 876611) (lf 55531042086981))) (node (node (lf 9731940485) (lf 7583965201) (lf 16443416757) (lf 9731940485)) (node (lf 1368227) (lf 6376087635) (lf 3260715) (lf 1368227)) (node (lf 3557187603) (lf 6913040483) (lf 15033172003) (lf 3557187603)) (node (lf 118211393151111) (lf 132507057823917) (lf 131955623329876) (lf 118211393151111))) (node (node (lf 10403094675) (lf 14430150867) (lf 1007675) (lf 10403094675)) (node (lf 8412526040113757855906) (lf 123709890978005) (lf 3195211) (lf 8412526040113757855906)) (node (lf 1107989973884518550) (lf 9003074083391570215076) (lf 13087604776) (lf 1107989973884518550)) (node (lf 1695949) (lf 7449731119) (lf 136354475212896) (lf 1695949))))) (node (node (node (node (lf 9518817198302440767492) (lf 1794255) (lf 131407143362735) (lf 131956697071716)) (node (lf 5704425491) (lf 14698569875) (lf 2072701) (lf 5704425491)) (node (lf 10846892702916925472774) (lf 16980353243) (lf 3178833) (lf 10846892702916925472774)) (node (lf 1531963) (lf 56631426072614) (lf 126455112319016) (lf 1531963))) (node (node (lf 11074084997) (lf 15906611405) (lf 1007715) (lf 138555109113976)) (node (lf 5838659603) (lf 52232641372183) (lf 141304224686305) (lf 5838659603)) (node (lf 1532077) (lf 6510338127) (lf 3187075) (lf 1532077)) (node (lf 811075) (lf 136904835915945) (lf 138550545711156) (lf 811075))) (node (node (lf 1122313) (lf 13893165199) (lf 2056371) (lf 1122313)) (node (lf 990879889287708812) (lf 123709622509781) (lf 3277077) (lf 990879889287708812)) (node (lf 16040452263) (lf 141302345474265) (lf 11275624488) (lf 16040452263)) (node (lf 125907840311429) (lf 2056427) (lf 16107724912) (lf 125907840311429))) (node (node (lf 113261375774854) (lf 132506252353741) (lf 2023655) (lf 113261375774854)) (node (lf 55528088969221) (lf 9224371956933029675162) (lf 3162419) (lf 55528088969221)) (node (lf 1466515) (lf 59380406698020) (lf 15436374118) (lf 1466515)) (node (lf 1035945575395639430) (lf 139104127590573) (lf 126458199326806) (lf 1035945575395639430)))) (node (node (node (lf 1204359) (lf 5436448837) (lf 7584211053) (lf 15772467302)) (node (lf 5704687637) (lf 50583239802948) (lf 9445872513900345131228) (lf 5704687637)) (node (lf 127004935774343) (lf 139103322218701) (lf 3293533) (lf 127004935774343)) (node (lf 16845856923) (lf 131407143297191) (lf 136350717116456) (lf 16845856923))) (node (node (lf 11074183301) (lf 5436465223) (lf 811059) (lf 11074183301)) (node (lf 14429642899) (lf 119311441748167) (lf 141303889133792) (lf 14429642899)) (node (lf 1532067) (lf 778319) (lf 92368640737296) (lf 1532067)) (node (lf 1859779) (lf 136905372803241) (lf 14362894422) (lf 1859779))) (node (node (lf 73733) (lf 1712209) (lf 16712114389) (lf 73733)) (node (lf 15100813457) (lf 123159866687700) (lf 3326245) (lf 15100813457)) (node (lf 385065) (lf 9445746397716005191888) (lf 1597475) (lf 385065)) (node (lf 1026937276495052932) (lf 68727060930637) (lf 16913031292) (lf 1026937276495052932))) (node (node (lf 936828446616682632) (lf 1080987069898670284) (lf 17249018089) (lf 936828446616682632)) (node (lf 99517413531813) (lf 68725718605909) (lf 3293509) (lf 99517413531813)) (node (lf 12148056213) (lf 130307766132933) (lf 16107044899) (lf 12148056213)) (node (lf 4698177544) (lf 9298240007368015970476) (lf 136353804124246) (lf 4698177544)))) (node (node (node (lf 1597587) (lf 7315497029) (lf 132507192107217) (lf 16107044971)) (node (lf 14295408787) (lf 121510599237829) (lf 1139548161054703836) (lf 14295408787)) (node (lf 2751766537) (lf 14832804045) (lf 3195245) (lf 2751766537)) (node (lf 8389091381) (lf 9076843046387410583718) (lf 116560312827956) (lf 8389091381))) (node (node (lf 1543577607) (lf 6375989319) (lf 2056437) (lf 1543577607)) (node (lf 1476558856) (lf 122609976631495) (lf 3227907) (lf 1476558856)) (node (lf 15906218149) (lf 1843297) (lf 117657408552976) (lf 15906218149)) (node (lf 6778691653) (lf 1925227) (lf 15302418532) (lf 6778691653))) (node (node (lf 92918464454791) (lf 7583965261) (lf 16980549813) (lf 92918464454791)) (node (lf 417827) (lf 6376104027) (lf 3162411) (lf 417827)) (node (lf 925713) (lf 9445746397715736690848) (lf 14228414548) (lf 925713)) (node (lf 6912794631) (lf 13429788191944845590604) (lf 126458065109076) (lf 6912794631))) (node (node (lf 1204243) (lf 6107603027) (lf 1024123) (lf 1204243)) (node (lf 125906229502117) (lf 68725718556749) (lf 3293511) (lf 125906229502117)) (node (lf 1564839) (lf 9003074085041039229124) (lf 16912769148) (lf 1564839)) (node (lf 630851) (lf 7584210991) (lf 15033262176) (lf 630851)))) (node (node (node (lf 2483101701) (lf 15906513101) (lf 1085498367919587536) (lf 16912449643)) (node (lf 14295670933) (lf 9002984002601856041108) (lf 999518) (lf 14295670933)) (node (lf 1044928033423917192) (lf 6510338139) (lf 3285391) (lf 1044928033423917192)) (node (lf 1597507) (lf 136904835916005) (lf 126455917625396) (lf 1597507))) (node (node (lf 4764917767) (lf 16040730831) (lf 2056439) (lf 4764917767)) (node (lf 14698111123) (lf 9076798002144061571222) (lf 3326211) (lf 14698111123)) (node (lf 385063) (lf 6510329936) (lf 131951059927056) (lf 385063)) (node (lf 55531042021381) (lf 1007723) (lf 1925187) (lf 55531042021381))) (node (node (lf 11611021453) (lf 101553901350691461298487312) (lf 16712130791) (lf 11611021453)) (node (lf 1466531) (lf 14967087323) (lf 3309867) (lf 1466531)) (node (lf 11289668610479358230546) (lf 15504023779) (lf 15033720928) (lf 11289668610479358230546)) (node (lf 127007486173319) (lf 139104396091597) (lf 136353669906516) (lf 127007486173319))) (node (node (lf 14161240211) (lf 14698586323) (lf 16980599003) (lf 14161240211)) (node (lf 8412490009117514285188) (lf 139103322218715) (lf 3244363) (lf 8412490009117514285188)) (node (lf 1482921) (lf 1892455) (lf 116559507521576) (lf 1482921)) (node (lf 1679555) (lf 110620845065368920025317422) (lf 138553498501216) (lf 1679555))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125a314c1d50551 0x11dc24f462b8632 0x18be13a82aa8c5b 0x18c62458429051d) (w 0x1252319c429093d 0x127224ac499086e 0xc40e6449987e6 0x123c14c829d07b2)) (q (w 0x18d613f845508fe 0xa7401880970031 0x10ec14d46378532 0x111414e429b8546) (w 0xafc23281e48547 0x11041614639857a 0xf642ce42bd857a 0x1462161c5a50b4e))) (q (q (w 0x11ca220c50d0a3e 0x113c23945198896 0x18f621683688c77 0x126a31fc3d906ed) (w 0x10a424d464188ee 0x191623b849c8c87 0x3bc07986050265 0x112c2d340ef81b6)) (q (w 0xf6424a445188a2 0x137c28985028c8f 0x1382324c12303f6 0xa72270c1230982) (w 0x115c249464b84fa 0x193e191833e8c9b 0xa72328c3f30941 0x82a329c31908aa)))) (q (q (q (w 0x6232ac305062e 0x12522b9c5730b96 0x195e18d85cb87be 0x4341ccc4670731) (w 0x196e1e484948cb3 0x127a32ec47b093d 0x11fc173442b8856 0x1986183820a8cbf)) (q (w 0x48a218c4310525 0xc4c32644df89be 0xa1c05f82e68cc7 0x9f432a8636817f) (w 0x18de19182a8850f 0x3740d5828703c5 0x149425b4287808a 0x199600384db0cab))) (q (q (w 0x7ec003865509fd 0x199e0db828e8cab 0xcfa334c3e506f1 0xc6c330466b8652) (w 0x19b607283688cc3 0x12fa337c329093d 0x58c04044bf8982 0x19c621683648983)) (q (w 0x5942244673851e 0x18b233bc4830ceb 0x11dc2454679863a 0x19f623f84488cf7) (w 0x18da33fc2cf08e5 0x5b213ac27503a2 0x96419f463781c6 0x1a0e12c83408d03))))) (q (q (q (q (w 0x107411e83e30415 0x11ca1f1c1ab0846 0x1602342c44f0592 0x17b4086868782aa) (w 0x1a2e02a81f08d13 0x2e2346c4770cdd 0x1634347c0550156 0x78c11e84230d23)) (q (w 0x1a5605180b88d27 0x1a34bc0550231 0xdda25bc4b9096e 0x6dc14a44b9889a) (w 0x1a6e08081188d33 0x23c34ec0550175 0x16140aa86068d3f 0x1a8e0db81ee8d43))) (q (q (w 0xcf2352c05503dd 0x6dc2ce46a78652 0x1aae1e4841e8d53 0x48a356c24f083d) (w 0x23c34c46658cca 0x5540a9853e8d33 0x1ac60cc85788d5f 0x48a359c25903d9)) (q (w 0x13fc0fd44db89b6 0x1ad60db81ec89ff 0x193435bc44702e1 0x1aee02380ba8d73) (w 0xcc0e582210929 0x1bc35746bd8972 0x87624a841d043a 0x181c35fc1b70d49)))) (q (q (q (w 0x9c015821d07be 0x1af210ec15501fe 0x55c2c646bd87ca 0x9c037821d0a5e) (w 0x87c09980ff028a 0x3741f583df0452 0x19820a2c481078e 0x1af40a284950356)) (q (w 0x112423f83c70416 0xa2c0e881ab02e6 0x11cc157844b0236 0xe341c7838b08be) (w 0x5b20a2c44b03b6 0xcd431c421d8862 0x76c022833702f6 0x117c224847f0356))) (q (q (w 0x5cc238844b071a 0xba434143eb828a 0x1af430c86608d7b 0x6ac1f58445092e) (w 0x514251844b03b6 0xf940c080fc87d7 0x4dc22482830416 0x5cc1f583c1091a)) (q (w 0x37422f81ab0236 0x51422581db071a 0x46e013805a81fb 0x5b20a2c6bf0d41) (w 0x17c09d43eb811e 0x4ee12c866a80bf 0x198602a80530a5d 0x1632350c3e706f1)))))) (q (q (q (q (q (w 0x4cc33483e3028a 0xf1c23f84810416 0x6ac23881730892 0x18e422580dd03a2) (w 0xe2c022845f0356 0x4440ed838d071e 0x82c334814488e3 0x11cc25186190b1a)) (q (w 0x7440d58283055e 0xde40a246698896 0x5cc2c68449091a 0x51622584730946) (w 0x51415882b508e1 0xe2c22f81d10cd2 0x43409d81db071a 0x12c400340fd81fa))) (q (q (w 0x23c05d41458966 0x1540c085a70563 0x1a3407e810d0b22 0x3f413a85f081fb) (w 0x34c06b83ea88e3 0x6640c08598891b 0x11c607e847104ea 0x1a22258c1eb067d)) (q (w 0x3f423884a304ea 0x3f4238844b0cfe 0xe2c19b845f0516 0x78e0d581e281fb) (w 0x11415281ab0d25 0x1a0213ac38f0716 0x43413a84718646 0x12041f1813284eb)))) (q (q (q (w 0x55422485dd08fe 0x176c2bf82cf055e 0xe341c7838b066e 0x17b21f1c0dd02e6) (w 0x78c11e81550846 0x4341f182c90b02 0xe3c022811104ea 0xe2c22f847301fa)) (q (w 0x39408c42758896 0x12ce0aa857e87c7 0x9d425185dd021a 0x1a1c2f6466981fa) (w 0x76c13e86388cff 0x1140d5817b0cfe 0x1a043484639821a 0x128c164867f0d13))) (q (q (w 0x43413a86690652 0x11241e382868d27 0x18e433f8243056e 0xca4251838d0d12) (w 0x5cc08682750cd2 0x9d6225845f0d26 0x2e215bc1c906f5 0x22c05d438d80aa)) (q (w 0x9d434685e08c73 0x1140f140fd81fa 0x1141648286808b 0x1a3c2c84045889e) (w 0xa1e13a85f1021a 0x188414381db0089 0x11634680fd04ea 0x112207ec05507c5))))) (q (q (q (q (w 0xa7213ac28102ce 0x9f415f42878632 0x63c0c684488cd3 0xdec1118378831b) (w 0x19fe13e829e831f 0xd9a344c32d093d 0xab2346c16d085e 0x126a156c1d5065a)) (q (w 0xd7c1cb469387e6 0xaea35ec45f073e 0xcc415d46c18666 0xa1416046c38506) (w 0x15ca362c469015e 0x91420446c7815e 0xfe41fd86488d93 0x1b361af83928d97))) (q (q (w 0xe0a367c3f30705 0xc041a946d1884e 0x7441cd46d38662 0x1b5e16386688dab) (w 0x188236cc3d90921 0xfcc1c246db8922 0xa6014837a8dbb 0x1a317c32d0c5d)) (q (w 0x11941cb44bf897e 0xe1236fc35f073a 0x11dc34446e186ba 0x1b8e185829c8d13) (w 0x123a372c35f0721 0x4d407f46e786de 0x1212374c0db0056 0x6ac0f24485878e)))) (q (q (q (w 0xa260d6828883cb 0x7320e5c1a90395 0x6a40e741cd8352 0x79e0d581e6839f) (w 0xfb2204c3c30811 0xf041f743ed8782 0x3fe06d80fe87df 0x1a1207dc0db01f5)) (q (w 0xf0c364468588c2 0xf5e1dc83d68d93 0xf4a1eac3b907a9 0x35408343d38772) (w 0x42606a8108820f 0x9ea0afc0d702bd 0x6840e0427b834a 0x7660d181d88383))) (q (q (w 0xffa075c0d301d5 0x34c07643ff8776 0x1a8622986a081db 0xab215bc459056d) (w 0x82431a42ad8156 0x1b2e1dd86ca8c6b 0x1a25ec4bd000d 0x12ec00344b5896a)) (q (w 0x12ee26b8122800f 0x48a26bc4d90245 0x13a40af412389ba 0x57e273815e89b3) (w 0x7ea26ec4fb03f5 0x14040fd44e789fa 0x13ee28181fa89d3 0x9ea0fdc50503f5))))))) (q (q (q (q (q (q (w 0x149c25d427b8a12 0x57e293815e8977 0x9ea26ec52709b9 0x14a428b427b8a4e) (w 0x12d629484b489fb 0x139a26bc52909ad 0x149426244e78a52 0x132e29284ca898b)) (q (w 0x13d2269c52509a5 0x149426c44f58a4a 0x1e28f800689b3 0x13a2091c51f0245) (w 0x144c27744e98a3e 0x13de28984f689df 0x12f2280c5130a1d 0x144c27d44bd8a26))) (q (q (w 0x133e27684ce89f7 0x62276c5c30031 0x6b400c4205840a 0x6a60d48018835b) (w 0x62281c54f0031 0x67c00c45058b82 0x6ae0d58018833f 0x620d7c1af0031)) (q (w 0x82400c41ff83fe 0x14262be80188413 0x62287c5b70031 0x173c00c45138b56) (w 0x147e2e380188a2f 0x62292c5af0031 0x16cc00c45278b76 0x153e2ca80188a53)))) (q (q (q (w 0x82a00cc5330031 0x154c1054017802e 0x36006820a8a67 0x14ca009c0130415) (w 0x15b4276420b8ada 0x140e068850289db 0x67a282c56b0a09 0x3840d7419f8aa2)) (q (w 0x14262a38508835f 0x144a287c5630a1d 0x15dc28b45138aae 0x147e2b8851e8a2f) (w 0x149a292c55b0a49 0x157c29445278ace 0x14ce2a5854e8a53 0x18d200cc52d0031))) (q (q (w 0x394346452d8402 0x4c00b85728a9f 0xe5a2a9c61d001a 0x158e086855f88ce) (w 0x115414e84450925 0xfcc2cf456d8616 0x4341c9457d8b4a 0x9e413b86548b2b)) (q (w 0x40c08286648b57 0x16be02380748207 0xb022d9c31f0cb9 0xc8419e45b7888a) (w 0x12ec275819a8643 0x13ae13b82908337 0x16ee04380a50169 0xc822e0c2eb051d))))) (q (q (q (q (w 0x38c0b8432185d6 0x124a2e3c0830b87 0x1c26345cf8902 0x137428582fa800f) (w 0x127a285c2d7098f 0xafc23a861d863a 0x1540db81f28c6b 0x1a3623e866e8ccb)) (q (w 0x124375c0a90171 0x3641b385608ddb 0xf2c1b246ef81a6 0x1bce0b081708de3) (w 0x1bd6112802d0399 0x1b1a37bc3cb0cf5 0x50424e46c78162 0x1bee0a084a08df3))) (q (q (w 0x12405c803d0231 0x137428a83d48dfb 0x12ec27146ff8772 0x1c0e012836c8e03) (w 0x1a92283c4dd0a0d 0xd9a382c1a30342 0xffc24e4707877a 0xf440de86728e13)) (q (w 0x1e00380928e17 0x1b82386c03f070d 0x2ea370c141027e 0xd9a387c04d011a) (w 0x8ec1c1471186ba 0xf4386423b846e 0x139625b84e48e1b 0x1c0a389c35d06c9)))) (q (q (q (w 0x8641b6470381ce 0x21c17d4715842a 0x13fc27484b70a1a 0x1c6610c86fe8e2f) (w 0xef4273851d0e11 0x1c541b38711084e 0xf54270851a8a3b 0xeec24d47098772)) (q (w 0x109c24d4711877e 0x2ec04186f28e2b 0x1c6238dc0e3022e 0x109c24f471d8b66) (w 0x128238ec71d06ce 0x1c6c38ec71d0466 0x55422b8329067e 0xfc0f8471f8d4e))) (q (q (w 0x8540f947178e2e 0x39c05c80bb0e2e 0xc9438c851d022e 0x187c0a7833905ae) (w 0x11f424f43398aea 0xd9411987148e2f 0xa3438b87090c92 0x2ec22e85e10642)) (q (w 0x84438e81170e36 0x187c2ba8339067e 0x53c35381550e3e 0xd943468708851b) (w 0x15340d081a703ee 0xa360aa814f051a 0x1ae219cc21906c9 0xd7438646b988ae)))))) (q (q (q (q (q (w 0x1c5613e82a08e13 0x12dc26d81890199 0x8cc24d40cd8dda 0x1c1a0c4c325067e) (w 0x57c21947078772 0x9ec26e8121077a 0x2ec03c80930986 0x45e08b80e70172)) (q (w 0x62408b84890a39 0xbb417a82f302d2 0x1a08bc4770df2 0x8d419f412180f2) (w 0x12fc0fd8327019a 0x57e01981a8819b 0x7ca0c4c48906d9 0x1c1408b423584b6))) (q (q (w 0x45e0aa86a7051a 0x80423483350589 0x48400d81cd03fa 0x2e405d80a3007e) (w 0x6c402a81ef03a2 0x117413e809f0e2a 0x5a419b82f30baa 0xba408b85b50ac2)) (q (w 0x9442d986488037 0x7cc1948717041a 0xcc0d881cd00aa 0x180c04f81710e2a) (w 0x53c22b85b50ac2 0x2ea13dc16105d2 0xa3602486fd0b8e 0x158430180a50199)))) (q (q (q (w 0xa341c6870f0b6a 0xbac1788457029e 0x9ec2ea81610c16 0x6e08b801b0c16) (w 0x1a9a066c0230231 0x20c34e401b8036 0x9f404f82a0822f 0x57e06d815e84f7)) (q (w 0xa3610782130ce5 0x18c21c6c47d0939 0x1952261c20f0426 0x1c3c19086ed0b76) (w 0x148e29183fe8a3b 0x199412882550a39 0xda4213866e8a3b 0x7bc01f812101ce))) (q (q (w 0x14742e8829b0362 0x15405c80bb0106 0x15640b4833705a2 0x6c2f285e90b5a) (w 0x39e0a784de8037 0x147620181110725 0x6c2e3c2e90d4d 0x3400985248037)) (q (w 0xafa32ac5eb002e 0xa3a363c4690d8e 0x120424b46fd84ee 0x1c6e0dd81ee8e33) (w 0xcd234dc0e30d35 0x8840e6471d83fa 0x12da38fc29d053e 0x1bb637685bb0e1e))))) (q (q (q (q (w 0x13ea00dc1810035 0x13fa390c325063e 0x1702391c325063e 0xb2414e45c184ee) (w 0xbcc19e472584fa 0x1ca604c81aa8e4f 0x5c2395c3290941 0x2c415e472d8136)) (q (w 0x1cc614281ac8e5f 0x8d211fc23f0811 0x5fc2c2423580a6 0x1cd626780ea8e67) (w 0x73239bc09f02e1 0x38c08f47398446 0x7b402581d88e77 0x8ec19f473d83e6))) (q (q (w 0x1c0638081588477 0x1cfe119822f0705 0x7440f6423b8476 0x68c0d081ec8e83) (w 0xc9e193833e8e87 0xa523a2c3370955 0x78a3a3c1bf011a 0xae602182430572)) (q (w 0xa7a12dc25b067d 0xf64247429f889e 0x1d2e1e483648e93 0x125a3a6c3290ca1) (w 0x3dc1bc474f87ce 0x1141c9475187ba 0xd7c1bc47538722 0xe7c1af84b88eab)))) (q (q (q (w 0x1d6613e82c08eaf 0x1d4a3adc0950a11 0x1d7622f839f06be 0x1bc23afc3f50935) (w 0xb1c32546f186ba 0x18be055862e8c97 0x1d623b0c30b0929 0x26c3ad47638162)) (q (w 0xb5c16e82908eb7 0x1d961f8864485bb 0x6840d2808f0525 0x11341af84488ecf) (w 0x1dae23b84328ed3 0x1db614c80310539 0x68c0f7476f889e 0x6943b547718342))) (q (q (w 0x68c359476b834e 0xd942da46b38342 0x69c0d083c907b2 0x69c0d083648ee7) (w 0x1dde06783508eeb 0x1de6253826d06a9 0x1dee00b800d033d 0xa823bec4650581)) (q (w 0x1154315437586ea 0x1dfe22a86e28c57 0xb021abc26306ad 0xafa3c0c2bf0486) (w 0xcd23c1c4610592 0x90c19a4785894a 0x117c23943358582 0x117c1d184728f0f)))))))) (q (q (q (q (q (q (q (w 0x1e2e1cf87868f13 0x1e3615d8043057d 0x1e3e230827d0592 0x118416584a908e5) (w 0x1e4e1ec83788f23 0x1b3a3cac1cb06f5 0x732367c1a70346 0x2e23cbc3d907be)) (q (w 0x108c2e2479980a6 0xe0c127825907e2 0x69c0d081a303da 0x47608e81708f37) (w 0x1dea3a4c4530e91 0x197a3bdc5bf0026 0x114c36c465f8662 0x9ac03080748db3))) (q (q (w 0x1e76382857a84d7 0x1534380479f8756 0x80438e454d8b7a 0x1c0623482bf0b7b) (w 0xaa238ec283057d 0x16b40d281a3065a 0x18fe229863e8f43 0x5f23d1c4a70c8d)) (q (w 0x115414c47a588d2 0x11a433447a78616 0x4d609a80fa8cd3 0x4cc3bd848304e9) (w 0xddc07881c302be 0x11642df855106f2 0x4cc33b877a84eb 0x100c13a83dd07b6)))) (q (q (q (w 0x1b7c1c981db03c2 0x16fc2a8835f08b2 0x4341d2827d08d2 0x11c39d836884eb) (w 0x43413a85b50ee2 0x15ec0d381a1074a 0x121c25542758e0a 0x1dd41e4842107aa)) (q (w 0x7de2e2846b03ee 0x1e6c20f87730955 0x13f40fb85b50f3e 0x50c127810709a2) (w 0xe0c1c3874307e2 0x1c142e282750b72 0x68c16385b10d66 0x1e8423581a70006))) (q (q (w 0x164c0bf879c8007 0xe00185a90ece 0x144a0fbc6cf0b89 0x176c009800d002e) (w 0xafc0f0873084eb 0x78a241c465057a 0x13f61c9839508ca 0x19de10c82d703f5)) (q (w 0x18ea33ac4670ce9 0xcc07d463b859a 0x1cc625186468d9f 0xe0c1c38143020d) (w 0xe0e1af85628287 0x12fa38cc7190265 0x1302044c0890122 0x197a39dc2810132))))) (q (q (q (q (w 0xdf232fc2ff0506 0xe841c143e987d2 0x1d0e0cc85488707 0x1dce19686330555) (w 0x1a5a377c3c90ddd 0xda23bac0d301aa 0x364069877b836e 0x1dce05587728f37)) (q (w 0x1e760bf87750a89 0xaaa366c1110d99 0x5c28142ab8c86 0x1a82281c00d0026) (w 0x85c0f6464381ee 0x1e7e11181ca8d43 0x1b7606c80d50db9 0x8f61ca823d09f9))) (q (q (w 0xe4c1cac24503c5 0x1d0e3ce874289fb 0x1e863ce848d0a91 0x4e6114813907d9) (w 0x152406980d702d9 0x119c36642298f3a 0x113c3cd855487db 0xa1a366c44d0ac2)) (q (w 0x6640b685750106 0x1e742a480d301ae 0x1554164827d0d9a 0xa1e3b985590f42) (w 0x72a281c5690a05 0x12342aa46cd8066 0x1e6e3ce85490632 0x140c0ed84070721)))) (q (q (q (w 0x12541f383e50266 0x120423f86dd0aca 0x15a4068843f0886 0x191c2b787730ab2) (w 0x1e6c22984930f36 0xa840d8836a81a3 0x23c2aa827d08aa 0x36406982290106)) (q (w 0x1e742a487730ab2 0x3442b084950792 0x99c21240d18f36 0xe842b0436b87be) (w 0x6c43ba854506d2 0x155418c84550e2a 0x34c1148083011e 0x15243b9855901b2))) (q (q (w 0x15ba068c0d10f3a 0x34606885650dba 0x9f422a82c70dc5 0x125432386ee87bf) (w 0x34424685550632 0x1d0c2ba879d0a92 0xa6c22c86f481a3 0xe0a203c29d0196)) (q (w 0x11fc0e1850303b6 0x1e6c1ec84970e2a 0x109622c87730ab2 0xb1c06882870955) (w 0x12342aa87730ab2 0x107a255c79d0a92 0x11fc1f8850304ca 0x70c2b2862b070a)))))) (q (q (q (q (q (w 0x14ac1d5842507b2 0x6c41b482350ac2 0x12ac3cd84550e2a 0x5b404180d901aa) (w 0xb1c2ae80d301ae 0x1dd42a2848d0aaa 0x1dcc2ac879d0a92 0x12342aa82c7095e)) (q (w 0x152414387730ab2 0x15d2068c0d10f3a 0x155413e87430ca6 0x1dcc2ac80830f42) (w 0x1c92068c22901a2 0x9f43c140d3889e 0x35e22e827a81ab 0x1da206cc45f0ea5))) (q (q (w 0x11a43b1422988be 0x9ee1dc8676846b 0x1c2a143c3030a59 0x844146442585ee) (w 0x123617b84c2851b 0x12ae17582f103f5 0x191a261c35d0cd9 0x11141ba45038626)) (q (w 0xc6424984950d72 0xcc39c4375813e 0x1ae424a84450542 0x115418c809f0c9a) (w 0x4e609c80ca8a57 0x462074c0e902d9 0x1932024c1050092 0x1252082c47f060e)))) (q (q (q (w 0x884366452d8446 0x5642a684e48a8b 0xf8424a44e581a2 0x153601c81068a93) (w 0xd922aac0a10e51 0x125a2acc42d07aa 0x10a43af455d8626 0x159616387a68ac3)) (q (w 0xda41b382170c91 0x98c006456981a2 0x84419e456f84d2 0x128c28c4575867e) (w 0x344365451988c2 0x40e06881028cef 0x12d20a2c0d10289 0x3442d544b581a2))) (q (q (w 0x12fe06884be8b57 0x12f225bc0d1096d 0x34426f44bd81a2 0x138606884e089bf) (w 0x12ea26dc0d109b5 0x34426b44bb81a2 0x48e068812289af 0x39a324c0d10c91)) (q (w 0x3440cd40e781a2 0x1b2e06886ec8337 0x482003c0d1000d 0x344044412181a2) (w 0x34604b85088113 0x1b761fa83f90c21 0xe4a371c4bd09bd 0x1bb61af810d0742))))) (q (q (q (q (w 0x1bbe2f280e50b01 0xbc01580c30191 0x134c08340098012 0x4c29440c389b6) (w 0x3262fc8017001a 0xafa083c4bf03f5 0x1bd61428469015e 0x104a296c2210a59)) (q (w 0x1c2e1fa849b0462 0x119408781e1072d 0xffe0a083fe821f 0xe6a083c1b3020d) (w 0x1b341bc4725821a 0xf141e0820306ee 0x1ca623386ec8407 0xf141e184670b29))) (q (q (w 0x9f423484488b2b 0x18823a1c3c5078e 0x1b3c1bb47538c56 0x1f40d546cf86f2) (w 0x1afc2ed407d8062 0x115424746bf858e 0xde2247c3c1078e 0x4c4096860501de)) (q (w 0x6aa077c3c50782 0x9f42b2412d8136 0x7b42ed81b10263 0x9f43b645658d6a) (w 0x1c923afc30b08aa 0xf161e283c308ce 0xf041e381990ea5 0x1d8e0b582948ea7)))) (q (q (q (w 0x3be302845b01dd 0x168a3b4c02301d5 0x64c270477582fe 0x1e6e25b87228f07) (w 0x3ac3cec4cb09b5 0x11e4177848a8f43 0xf1c0cc86da88f3 0x55430c448b8782)) (q (w 0x162c1e083c3083a 0x1d4c2d146db8306 0x1ea60aa858a8ea7 0x128c30c87ab8306) (w 0x6642d146db8db6 0x1b6e36d86210302 0x19223d6c00901fd 0x122c2d147af879a))) (q (q (w 0x93c236864f0036 0xf0423783c30842 0x18641d7858b0752 0x54c29e446d8db6) (w 0x11b42fc848b84da 0x18641d784210b16 0x1b6c23783c10786 0x6dc149446d8f56)) (q (w 0x193e075836888df 0x1b6e23684870e89 0x1bf23a2c4cd01d5 0x1ec60db87ab85de) (w 0x7ba3bac1990ee9 0x40c01286450702 0x116c37980e30232 0x1e404181990b46))))))) (q (q (q (q (q (q (w 0xedc0ca80b90176 0xecc2c580550b7e 0x122c20f846d06fe 0xf0c30c85f90b16) (w 0x6ec00347b38782 0x1a2c0f98665007e 0x1ed603c80550b7e 0xa940ec84f701cd)) (q (w 0xa9c2f547b7876e 0xfc11787b7093e 0x19fe35f867e854f 0x19fc2f580ad000d) (w 0x6dc0dd85db08ba 0x1ed415386a50362 0x1e404181990b46 0x16fc0ca80b90176))) (q (q (w 0x183c1ce860508ee 0xf0c30c848b083e 0x97a003c0550782 0x1ecc003425f8a0e) (w 0x1b6c2fc87750b16 0xf0c2458420800f 0x8dc27f42a78782 0xd0419f82ed05ea)) (q (w 0x9425b82a70bf2 0x2e405d803f00f2 0xedc345805503e6 0xf0c210824f0b7e) (w 0x1dd42c542a78782 0x1e0038619054e 0x9540f982150681 0xcf41748496854f)))) (q (q (q (w 0xdfc1d984530652 0x17e423683c1078e 0x18640038621094e 0x12dc01e83e285db) (w 0x1bfc00d87030b46 0xc7c19283230e46 0x1e402a85bf076e 0x13ec07342f58c0a)) (q (w 0xcfc128849f08f6 0x183c1ce82f50e2e 0x2e42df83b705da 0x162c02a82a70176) (w 0x1c31084a70bf2 0x943cd42ed8c32 0x1a2c0f9833f007e 0xa9c176841f049e))) (q (q (w 0x15405c80bb00f2 0xedc1e184a70bf2 0x188430c85bf0782 0x162a153c58b000e) (w 0xf0c15384210916 0x176a176c6190782 0x1d2424786050cca 0xbb42fc834105d2)) (q (w 0x162c1538421049e 0x18641e083c3078e 0xda2153c0070c42 0x1e425b81bb0046) (w 0x16fc05c80bb0e12 0x21c14942ed86ba 0x16fc1db85ab036e 0xbd431585da85eb))))) (q (q (q (q (w 0xbb4027804b096e 0xf041db83c70e46 0xce41a042f58b7e 0x17aa191c255036a) (w 0x18a40ad84550e86 0xc8416c84330bb6 0x50a0adc33d05b6 0x1354176804b03d2)) (q (w 0xcfc0ad84fb09fe 0xd7411d832305ea 0x56e31085bf076e 0x114c07787530405) (w 0x1652077c6050756 0x3bc0ad860f074a 0x188425385f9022a 0x4c42f540ef8c32))) (q (q (w 0x6c40db81d50bb6 0x14f402981f303e2 0x17e20f4c24f04da 0x183c30281e902b6) (w 0x107421083a50756 0x1884153811501de 0xf041e18619000e 0xf1c22b855c800f)) (q (w 0x1ea400340ef8782 0x7a636584da82b7 0x168a101c05503e5 0x2b425f40ef81de) (w 0x65c32440a7814e 0x183c0e883c4832f 0x30c1c242a78552 0x1a4c1558427015a)))) (q (q (q (w 0x1c5c31982a707e6 0x56c08a8007076e 0xd92153c00702a2 0x19243768605036a) (w 0xfcc1fa840f0c1e 0x128438b842708f6 0x16fc1db83c3093e 0x1194003815102b6)) (q (w 0x1c25083f30c1e 0x12da0dac2a70bd6 0x23c07742a7803a 0x13a428682f881df) (w 0xaae10c84128553 0xaa216cc32d0369 0x95c27d42db842a 0x18140e885650462))) (q (q (w 0x157421d8453058a 0x5fc2d1819309be 0xf041db83c702a2 0xc740ad80070b7e) (w 0x28c23481b505ba 0x17ac31080ef016a 0x13b2003c5f905b2 0x1d7c23486f50f1a)) (q (w 0x1c2ed82c704fa 0x6d418e82d90bd6 0xd02003c5f90c42 0xca40da40ef85e2) (w 0x8dc0f64007800e 0x56e0bf815a836b 0x1a0dac2310369 0x1e0ad85a30332)))))) (q (q (q (q (q (w 0x18f20adc4270709 0xb5c37e42d9836e 0x6f419c828e85db 0x129c18986b8837b) (w 0xcb60fc82f885eb 0x42608c813f0211 0xe5a19cc4a70a05 0x104c30b4385887e)) (q (w 0xede07681188767 0x3321e0c113072d 0x134408440cd803a 0xf161fb84a08787) (w 0xf1e17b82ef09fd 0xcb2219c3130be5 0xac09a432d83ea 0x166c25385a48057))) (q (q (w 0xd7c1ce8376826b 0xb0c2d2845308db 0x4ca161c59d0b3e 0x1c0064133800e) (w 0x4e0038012801b 0x1c6200bc007002d 0x1c2b7448b800e 0x123e0068532800f)) (q (w 0x3400b80130a4d 0x5c009848e89ab 0x3400b8508891f 0x50e386814289d3) (w 0xda2276c19309bd 0xf1c147450386ba 0x13a600984e8878f 0x12fa083c1b9020d)))) (q (q (q (w 0x6f225fc087011a 0x1ca42be41bd86ba 0x9841aa450787e2 0x19dc250453d894e) (w 0x84610881ec8acb 0xe4a27ec4fd072d 0x100c1c9456f8d92 0x98c13485528b17)) (q (w 0x168e25387488b2b 0x72a2dfc3f30da1 0xfc41c942218442 0xc43cf45db893a) (w 0x19222f5c37b06f2 0x109c2b445f9879e 0xbfc187848e8ad3 0xbdc17786488c0b))) (q (q (w 0xd8e1b182928c1f 0xb6e14982db0521 0x41a30cc2570551 0x196c2a741078342) (w 0x120409b87ac8343 0x1ada2a7c6b9092a 0x11fc24946218dd2 0xfdc1fa85688c53)) (q (w 0x15a638b84a1093e 0xe5a31ec4530f25 0xf84099456f8ade 0xff61fe84a08cff) (w 0x10ec21b80c105cd 0x128c21f86d88d6f 0x11fc18384968d7f 0x120428e81328da3))))) (q (q (q (q (w 0x14b436646db8886 0x1b6422184b906f2 0xea41ec84a30896 0x1b661ce87548d9b) (w 0x1ca028c0510175 0xfc439546e9819e 0x54427646ed8eba 0x1c66030822a8e1b)) (q (w 0x64403f82e30511 0x1d7a03fc1650cea 0x11343c54165858e 0xa2622d83748323) (w 0x1472171c4a706d5 0x6942d5436b88ce 0xb0e24382c2834b 0x1eba1bac3b90bf1))) (q (q (w 0xa24295451d8772 0x1254240867e8513 0x1014211452b8926 0x17e602980ba8b57) (w 0xc4c32681050a9d 0x32c310855c8a9f 0x129c18984570272 0x128c3c441398a9e)) (q (w 0x115c2e781328a9f 0x110c21c84928b9f 0x5760ae816c8873 0x64c0b6c3c509bd) (w 0x19fe252863a8c43 0x1c8e04b82810ca5 0x144a3a1c02f0535 0x5400580110632)))) (q (q (q (w 0x1d5608881328ea7 0x14ca3afc4bd0e19 0x11d42ed4775812e 0x1de22edc43f0886) (w 0x5c0d44779819e 0x7240e1820b0026 0x1e4e02584bc8f17 0xf0a3cdc04b0171)) (q (w 0x2b43cd43c3896a 0x1294166856c815b 0x1e6e07283668adb 0x1e9a291c4e10a45) (w 0x114c36c479f839a 0xc0c13f82988db3 0x1afc23947a988aa 0xa5e14b84b88d7f))) (q (q (w 0x1e7a25cc4450531 0x111418584550eda 0x1e9e22287a68f3f 0x19fa3d6c0830175) (w 0x1b9c3d4467f887e 0x1e9a373c45508fe 0x11543b0849306de 0x1154249867f0616)) (q (w 0x173a1b7c2cd0616 0xa242cd45cf8a92 0x6160b481848cff 0x12e622a84b90925) (w 0xeca026c04d0c71 0xdda1d9c3b90776 0x86e137821f0436 0x13c2137c1d50d49))))))))) (q (q (q (q (q (q (q (q (w 0x13c38d40a7814e 0x4bc09585ce89e3 0x3e40e4837c8257 0x56425d84e28c73) (w 0x138e32e856882b3 0xeca2b4c79b0c05 0x1dea1d9c61704b2 0xb1c15d471b81ca)) (q (w 0xefc24e479b84fa 0x100437243bf8776 0x1e9e21d82ba8dcb 0x1ea62ff84a90c49) (w 0x9c210bc21707a5 0x1ebe1008207050e 0xac23d9c78d03c9 0x14dc2cc87b580a6))) (q (q (w 0xdac06e81328f6f 0xaec3c681e5047a 0x10d41f08419082e 0x30421c8493092a) (w 0xd3c10382830cbe 0x1eda060c2ff08fe 0x11fc32680c10c5e 0x8f617f834f04da)) (q (w 0x9c220bc17b0725 0x804103823d019e 0x8f617f8353069e 0x81c06780c104e1) (w 0xbfc1a783530402 0x174405587988183 0xd3c06787af0a6a 0x30411e82ff06a6)))) (q (q (q (w 0x165c31785988157 0x8f63b9855a8183 0x19c2138c1b70e25 0x106624a82930792) (w 0xd7c1cd80dd0ea9 0x195431782748ab7 0x82c0d481308c9b 0x1c13a8013002e)) (q (w 0xccc1ab400784d2 0x2ae19880aa86af 0x16da32fc4350f4d 0xad40f345b7887e) (w 0x2c405781a883cf 0x2e400e80b4856b 0x1d5625784948ce3 0x10fe21f84450c69))) (q (q (w 0xa4401b80210349 0x8605a80bb052a 0x2e401c803b070d 0x27c32540398e12) (w 0x2bc040409f88ba 0xaea040c28502ce 0x144a31ac1ab035a 0x192e17482f301ae)) (q (w 0xf5e270851b07ad 0x15e23d3c39f06f5 0x1ebe2cb86a90406 0x1c6e38d842d08dd) (w 0x1ede06e80e1072d 0x1e223dcc7730b31 0xf6436c47bb8952 0x37400884fc8db3))))) (q (q (q (q (w 0x85410844fd81c2 0x1cfc0e981ec8423 0x1cfe1f2837c83a7 0x36c22983d906f9) (w 0x75c25b47bd81c2 0x38406d818e8f7f 0x63e39b854a81c3 0x18c238dc08f0e35)) (q (w 0x152a1e7c1b3079e 0x37c041808f02e2 0x115c2a5463181b6 0x1422318c08f0c62) (w 0x6640c7473782aa 0x1cda0c7c0db01be 0x4400a800b02fe 0x27e186809e8e6f))) (q (q (w 0x19c405c80850f25 0x1c343d280a3016a 0x4a406e80df033a 0x14942b58551025e) (w 0x2c39b85330ee6 0x1c92094c011002a 0x1944250852707e2 0x142409481ab035e)) (q (w 0xbdc1e7412f82aa 0xf3e0bf8508833b 0x2d404781550a66 0xca406482c70a26) (w 0xc7416286350146 0x7fc10281ab0412 0x4bc2348129035a 0x11a4160412f88d2)))) (q (q (q (w 0x21c04684bc8aa3 0xe440a384088ad7 0xb2414f4147872e 0x4bc3b98654853f) (w 0x4a410481ff040a 0x19c6198878c8c6b 0x76c22482e5002d 0xa040c6472586be)) (q (w 0x21425a47378e76 0xb6616c828e896b 0x1d0a372c1db0dc9 0x90403547438066) (w 0xf6c1bb406b80ea 0xcc017829e8483 0x92415e402f84fa 0x12c375429f848a))) (q (q (w 0xf405c43db896e 0xc14006403d8096 0x76c36046eb862e 0xd7c2af46c188ca) (w 0x70610781c08f27 0x4c40b287390ec1 0x18661298618841f 0xd3a39cc3310e39)) (q (w 0x1e9a3e0c2610952 0x1afa3d3c44d06be 0x123a35fc3a90946 0x123a3e1c26904c6) (w 0xc1c24747c58622 0x1f262be872a8f8f 0x16923e5c4bf0bf1 0x5542bc47cd82aa)))))) (q (q (q (q (q (w 0x1f462d281830f9f 0x3641e4835b06c9 0x1f1a06cc3a30836 0x1004201852b0636) (w 0x93c0f9441b8a96 0x167435484a301b2 0x15e402a82c90b2e 0x128c20d854f0306)) (q (w 0x1dcc2cc87d108a2 0x128c20d875d0b4e 0x3662d384510fa2 0xb243e786cd0b49) (w 0x169c3b985990306 0x106c35f87c88837 0x106e06c85a708a2 0x2ea2acc55908dd))) (q (q (w 0x75c19081fb097e 0x1ebc352825104aa 0x16842c9828b0d52 0x34a35fc57900aa) (w 0x1afc2cb83190f5a 0x167c0c1857900aa 0x1dcc2cc841b01b2 0x99c24740d98b4e)) (q (w 0x172c247426784c2 0x99c189834f0666 0xb2c05584730762 0x114414580c108c2) (w 0xd841bf85a7094a 0x99e06c859b022a 0x165c3b9820f0b31 0x3642cd84a504ce)))) (q (q (q (w 0x83a133c3610b4e 0x60c2bc420f894a 0x302133c2670837 0x166c2d384a506de) (w 0xdbe133859d01b2 0xeb42bc83a90f99 0x1184165845108e6 0x1294133859d06de)) (q (w 0x99e2d380d90b36 0x1e1c2d283a70f9d 0x1dcc2cc82cb0a9e 0x166c25282670b3e) (w 0x3662d3845101b2 0xd4c1ac83310f85 0xc041ab87c484cf 0x106a133c0cf04ce))) (q (q (w 0x99e133853102a6 0x9c21a9c1d703dd 0x78411a436f8792 0xeb61d48472874f) (w 0x63422482e50909 0x114623286e48837 0x12da2e5c6fb0c91 0xaea25bc04f0096)) (q (w 0xaee23082c904fa 0x105624b84150925 0x6f613881bd0dfd 0x114235fc7170ac9) (w 0x8e40f64451873a 0x8e619282510936 0xcea24dc03f0171 0x43a19dc32504a2))))) (q (q (q (q (w 0xa3a087c35f0742 0x1df2372c08d034a 0x16cc2e5475d83c2 0x172e12883290e2e) (w 0xca42ba85930b42 0x16f40e6477d8cd6 0x16f604e8774839b 0x1e3c06a807b0355)) (q (w 0xc7419e40d58576 0xc2424742bb85d2 0xb7c15d859b0666 0x115433c85a68577) (w 0xaee13e82bb053a 0xa7422a862d0b4d 0x166a16fc32904fa 0xb7e2cd82df0b8e))) (q (q (w 0x1ddc29845c7861a 0x7bc0f68053049e 0xa6c32f81b103a2 0x9f416f85c7053a) (w 0x9f438042bb8576 0x88c21f855c85bf 0x157616f84550262 0x1f0c067867906a1)) (q (w 0xc5c04185f90a62 0x80416f855d0b4e 0x20c05a42df8576 0xb7e15d82df0146) (w 0x1f614c807d05cd 0xb9e1988333091d 0x2d405187410579 0x16f4234878c8a63)))) (q (q (q (w 0xb7c3be859b05ce 0x166a15dc27d0576 0xb7e15d82c70cd6 0x164c16f82550b95) (w 0xaec163859b0b42 0x19ac2ba85ca8577 0x72438a42df8652 0x35406941c988b2)) (q (w 0xb9e13e82c90ede 0x19a193c251064d 0x52c20440678292 0x1b8401c86e28abb) (w 0x8940e545bd86ba 0x22c25a402d805a 0x12d60bd84c0844b 0xfb40a5c14b02f9))) (q (q (w 0x157a2e3c4670222 0xa14007835f072a 0x116c1af807e872b 0x1fe1428281088a) (w 0x1fc0bb83950725 0x78a03fc35f08ce 0x5f41228177815e 0x62c007855f0726)) (q (w 0xd7c0b0807f0892 0x17aa140c45b08ce 0xa0425a809902de 0xd7c233807f031a) (w 0x2540b8407f88b6 0x584088813301ee 0x63603f801508b6 0x5bc1bc83dd0ab9))))))) (q (q (q (q (q (q (w 0x1ec2e3817d0266 0x1fc00a845b02c2 0x6341c9855f048a 0x5c203dc46706be) (w 0x171a140c45b01ee 0x1ec140813302ee 0x6342af8393048a 0x119c007801500fe)) (q (w 0x5c203dc16106be 0xdda03fc0f90bd6 0xf6436d84150442 0x10c0ef85c70812) (w 0x119c089855f0726 0xd7c321845b02c2 0x144c317852482ef 0xd7c03f807b02ee))) (q (q (w 0x15c20bbc45b02c2 0x5dc06d81290db2 0x1dcc32285f082ef 0x1fc0d5417782ee) (w 0xe4406e811300ff 0x5841af84670726 0x5da0c6c07b08b6 0x1d420bbc18d07e2)) (q (w 0x904009418d88b6 0x62c224827f0f16 0xe3c0f1804302fa 0x634099845b02c2) (w 0x5dc27e835f06d6 0x14220c6c40108ce 0x77e07180f90d2e 0x6a20f1c1130202)))) (q (q (q (w 0x78a110c37b056e 0xe5c08982210706 0xd7c22d807b031a 0x636233817709fa) (w 0x44c0d580f90441 0x116c1af83930722 0x119c0bb84fd00f6 0x90631a851e83c7)) (q (w 0x91622d822101f2 0x157c02185c70d91 0x5841af82450226 0x119c0bb84fd00f6) (w 0x5de0f1818d03c6 0x6ac36f81010d2d 0x38c07980f90a12 0x5dc03d8221048a))) (q (q (w 0xf3a079c45b06be 0xdec0e881b10d4a 0x3cc00580db0f6e 0x116c233835f00f6) (w 0x119c0f083c081e7 0xc40af8170831b 0xdea0f1c45b0352 0x1edc08081e303be)) (q (w 0x58423383970706 0x5dc0c6807b08b6 0x58403f41df86be 0x634079807b08b6) (w 0x1ee0bb81df06be 0x2c06d80e10f29 0x5dc0c680f300f6 0x15c203dc45b06be))))) (q (q (q (q (w 0x254040407f8252 0x7840d582850e4a 0x58403d839d00fe 0x1212079c45b08ce) (w 0x4a6100818b07ca 0xb4c18787190d5d 0x11fc00b8129087e 0x5bc0404129815e)) (q (w 0x121410080f282df 0x6c40f8824f0252 0x11240c580550d4a 0x6ac05782850f4a) (w 0x116c0b0835f08ce 0x7841c581d100fe 0xe7c1d0858d03b6 0x1cb2079c07b073a))) (q (q (w 0x4a607c845b02c2 0x1cfa0bbc2830cf9 0x3ca0efc00d038e 0x3e40ef40f38252) (w 0xbb427f412988b6 0x1a942bd84b7093e 0x6c40f781ed04a6 0x5542c741df80ee)) (q (w 0x88613486e883c7 0x7c412e81550a5d 0xc6c3aa82210cc2 0xdf407b81330292) (w 0x16c23a818b03be 0x1e94224820d07ca 0x4bc0578285002e 0xd7c23381770252)))) (q (q (q (w 0xe841cf845b02c2 0xe2c0e8839d00fe 0xefc0ed81e100f6 0x2f4242405b81e6) (w 0xa1404a84c10892 0x5841af8467015e 0x3e439640bd88b6 0x116c0b080bd0356)) (q (w 0x78403d839d00fe 0x160a02dc05b0402 0x1540f680cf04b2 0xb8406381ef0cc2) (w 0xb4018844905ca 0x341be82830362 0x5841af846701f2 0x1ec0e883a108b6))) (q (q (w 0xb602d80f303b6 0xa14392816f06f9 0x119c016812f0396 0x78422d816106be) (w 0x4b2016c05b01e6 0xb41b88171012a 0xe7403f845b02c2 0x3cc25981e100f6)) (q (w 0x12ca016c07b0742 0x1a1a018c07b0742 0xc401683a10c5e 0x18bc2f6403180f6) (w 0xe7401680310bba 0xe84348402d80f6 0xe742f6807b073a 0x1dcc343403180f6)))))) (q (q (q (q (q (w 0xc403d83a100b7 0xb84113800c8063 0x2f622d81c90c72 0x1c940e183170541) (w 0x2f40d580af0e76 0x76c13e85550892 0x119c016803103c2 0x1fc22d816106be)) (q (w 0x1212016c07b073a 0x9f40e182a1062a 0xc643aa40bd85ca 0x9242ad848507ce) (w 0xb9416380bd002e 0x1cec39b86c5058a 0x1ec1cf839d015e 0x58413e8449005a))) (q (q (w 0x2f622d846706be 0x5c2063c12f0a3d 0x1572079c45b01f2 0xb141cd87a50492) (w 0x4b623380b10226 0x2f2050c0a101e5 0x4b405080c70132 0xe740b0835f04fa)) (q (w 0x52a04cc02d00f6 0x119c099855b0222 0x1ec1ce807f02c2 0x1dcc2f740a1805a) (w 0x31e34885ec817b 0x31a079c7730b01 0x264018405b80b6 0x2660aa85ec8063)))) (q (q (q (w 0x31e22d80f707d1 0xe6a04dc09b0481 0xd7c233812d8eca 0x170c08c412f805a) (w 0x4bc02a81610202 0xe741d0858d08b6 0x189402a87ad00f6 0x1ec1ce83a10b1a)) (q (w 0xa1420d8080825f 0xe6c2ae817c8103 0x52e0aa812e8293 0x5841af84670101) (w 0x44c096408188b6 0x5c407c8241025b 0x116c0b0835f08ce 0x2042c8802d073a))) (q (q (w 0x1ec31783a10b02 0x4bc01884b30296 0x1d6a040c07b0742 0x119c0aa8591025a) (w 0xe84097802d06be 0x26a040c08100f6 0x78c3114095812a 0x1ec1cf83a1073a)) (q (w 0x3e404a81708137 0x58405880958482 0x4b603d839d08b6 0x1742097c62f0131) (w 0x1602097c12f0d1e 0x4bc0a5c57f0c5e 0xe841ce812d025f 0x4ba096c03100f6))))) (q (q (q (q (w 0xe841ce812d015e 0x31a096c03100f6 0xccc05080170a5a 0xb1416984810686) (w 0x5dc14286c50892 0xb4018812d025e 0x1ec1ce839f0742 0xd7c0b0845b0102)) (q (w 0x44c0a440a188ce 0x4bc0bb81290482 0xe840168031025a 0x116c040807b073a) (w 0x284233835f02c2 0x4a60aa85dc818f 0x52624e847b05b6 0x5be2488347092d))) (q (q (w 0xa4c20981eb0175 0x20c0a4857f0b1a 0x5bc1e4837102e2 0xefc243816107e2) (w 0x9cc2228337045a 0xaf40018467058a 0x4b409780c70666 0x116c1ce80310102)) (q (w 0x26c03d83a1005a 0xe6c08980948103 0xe740168081012b 0xd7c0b0845b00f6) (w 0x252040c0a108ce 0x31c04082d3053e 0xb4018812d025e 0x1ec1ce839f0742)))) (q (q (q (w 0x119c1af816108b6 0x6dc339402d8142 0xbf418484e88063 0x11b42a286d880f7) (w 0x11742a5408187b2 0x5c204ac18f0332 0x20c047854b08b6 0x11ba04dc0db01be)) (q (w 0x13340a2856b04f2 0x286025804f0992 0x1e82063c6e50529 0x11bc011815502a2) (w 0x109c214847d0ef6 0x37e15d85970b42 0x1ad4086835b0da9 0x103c208857906ca))) (q (q (w 0x15f41f881b702aa 0x165c20580df093a 0x37e3dc84690576 0x7d412983d70825) (w 0x95c155828e8227 0x141c08986490366 0x11ec0aa81510af2 0x1684214847d08ee)) (q (w 0xaec2cb840b0b26 0x84c35041138b3a 0x1fa096c2110cf6 0x112c2a7412f8f7a) (w 0x10e02181e68293 0x19c20b7c3130ef1 0xc0c373418f8506 0x1e131800683bf)))))))) (q (q (q (q (q (q (q (w 0x148a0f1c3b907ad 0x6dc16c41e78776 0x576042815c8403 0x138a108c08f0831) (w 0x3412042218e0e 0x3be12a80ee844f 0x1d82065c3130195 0x9a426a4245894e)) (q (w 0xd6436980068493 0x2ea12ec0cf0626 0x135400380610b5e 0x9f414e8083019e) (w 0x179c2eb84550626 0x93c29840078ee6 0x20c003833106a2 0x1154098829d0362))) (q (q (w 0x1dcc2f385d704fa 0x922003c313019e 0xf94115424984c6 0x199c14786010362) (w 0x18cc23d86dd0552 0x18342dc849f0942 0x8ae030820d090e 0x5441c681e30825)) (q (w 0x6d412986dd036e 0x32e04180ca84a7 0x94c16e82a90041 0x18342dc86110456) (w 0x8341898487066e 0x8606780610196 0x84065c4a70cad 0x2ec25b84da8043)))) (q (q (q (w 0x167a115c08f0326 0x5442c3822b02fe 0x18342dc85bb02aa 0x94e0b7822b8c22) (w 0x92401084d50666 0x94a010c62f0bce 0x18bc2f380210662 0x98c19983508043)) (q (w 0x33c18982c7000e 0x179a003c0210bae 0x1e00380218ee6 0x195c0abc1570c21) (w 0x55a124c0070a76 0x1354199834f04c2 0x14ec18980ab0492 0x55a124c021000e))) (q (q (w 0x14ec1248253894e 0x87c24a4249800e 0x87e124834b0626 0x87c26a853d02ad) (w 0x87e003853b0626 0x87c08287b50b3d 0xb1c2eb825306aa 0x1c29d82490042)) (q (w 0x4742d5421f8626 0x111c00480ff09aa 0x4ac2a486b90cae 0x173c22b8663020a) (w 0x17e4041808f0b3e 0x94c1a683130672 0x1c29d82c70bae 0x55c2b380210492))))) (q (q (q (q (w 0x8aa08ec0070a76 0xccc19884d50cae 0x175c129811d043e 0x14ec0108249058e) (w 0x8c43204007800e 0x7040f7411d8466 0x12dc1a9415783e2 0x9e40e984ff034a)) (q (w 0x1ecc32f41c184ee 0x8ae0c18590843f 0x8aa119c18101b1 0x8cc04782498d3a) (w 0x8ca129c2cd0bc2 0x8ce305822b0e36 0x19b2139c1550455 0xd74186829b0362))) (q (q (w 0x1eec0c086150b4e 0x182c129822b0c4a 0x20c11985e1089e 0xeb2119c24904e6) (w 0x113413986250f52 0x118c19b82530466 0x9dc13c81068467 0x35a124c2950522)) (q (w 0x8640d240d78632 0x94e0db829508de 0x9ce17782f704bd 0x14405c803f097d) (w 0x199411781fb04be 0x6dc35284250f62 0x17a42d6868700aa 0x1c6c2cc801b022a)))) (q (q (q (w 0x54c29b427f86c2 0x1a740418139019e 0x178c08a827f0be2 0xd8438d85990036) (w 0xade15d859684ff 0x79624781e50d85 0x99a15bc2f3056d 0xa6a133c4a90596)) (q (w 0x1a2406c41c5838a 0xaf41338598857b 0x87e21d821e84cf 0x99c166c7cf0b49) (w 0xadc06c42678306 0x166a06cc2670b36 0x36606c82670d4e 0x16620f4c14f03d1))) (q (q (w 0xcfa06cc0d9057a 0xf4c23c426784a2 0x127215bc51b03f6 0x44c24e42bd87e2) (w 0x37c2ce872907e2 0x37e3b985990b4a 0x7b412786ab06c9 0x19641ad81d10d52)) (q (w 0xaec2cb84670726 0x44e1b083a5021a 0x109c1b286050cb5 0x1274354859b026a) (w 0xd8432285a70e56 0x165c08983f10802 0x169a089c40b0576 0x62c322844908a6)))))) (q (q (q (q (q (w 0xa14057816702fa 0x3d407885330266 0x19142d340f18a96 0xfc407886d90317) (w 0xd7c394810f0b16 0x37c1d281130b3a 0x1dcc2cc8467021a 0x6c4161818a81bf)) (q (w 0x1e4c0e8805503de 0xe74205857906fe 0xb4c36240f18b3a 0x1b64040815f0f46) (w 0xdfc06c84530586 0xd7c1ce818d0816 0x3c41c7818b0b3a 0x16643e683f10576))) (q (q (w 0x20606f85790ee6 0xada06cc0df0599 0x3b42d384cf023a 0x38c0d981b90db2) (w 0x74408c868b03de 0xe741c983910202 0x20402a80d90816 0x164c2d0859d06be)) (q (w 0x166415d859708ce 0x20606f85790ee6 0x13fc27a849b03b1 0x1ec4352822f01b3) (w 0x10940db80550cca 0x165c1bf85930b42 0x362078c5990576 0x366146822f0b82)))) (q (q (q (w 0xaa423d82d7093d 0xc437e86fe821f 0x8bc14680d9021e 0x1aa43d780550d4a) (w 0x2041b0815501e2 0xaec2cb80df0af2 0x164c2d087730b32 0x47412f403186fe)) (q (w 0x366229874e8103 0x13c050842d0c9d 0x1c4a06fc0bb08de 0x16f43a381bf0912) (w 0xf24354871281e3 0xc4c3d184950b3a 0x43e19b840b026a 0x9841a5803503c9))) (q (q (w 0xa5420e841f0ad6 0x15e41e482170756 0x146c365867b041a 0x136c307859d0cee) (w 0x3c419584e109be 0x18b437c83f107f2 0x169c23b8645032a 0x164c2d085bb021e)) (q (w 0x11a420580310b3e 0x2e405484be81e3 0x7ec27f84b70176 0x164c35f410f8b76) (w 0xc42cf80ef0642 0x166c19480f10b36 0x30614580c101e2 0xc840778327021d))))) (q (q (q (q (w 0x5441c6819a81e3 0x15f42d285a10c8a 0x125a018c0310182 0xaec3dc40c1887a) (w 0xe22018c0310b2e 0x1dda087c13f0282 0x6941494113861a 0xbfc1878654823b)) (q (w 0x62e13f85d0826b 0x902001c0030b91 0x16fc34941a58eba 0x71618481c48373) (w 0x79604e80970481 0x93e05880af0481 0x131a13fc2bd0841 0x1dcc2f142b78aea))) (q (q (w 0xaf60a784ec8577 0x22c04282c3897a 0xb242f880ad0d3a 0x187c2e6869f0bc2) (w 0xb4e0cc8030859b 0xa7a16cc3ef0d9d 0xa1411442dd82f6 0xd7c0c6815f02ce)) (q (w 0x5ec1604229873e 0xb2c0cc85fe8583 0xb960cc823285c3 0xc41708191095a) (w 0xb2c05542e1805a 0x17e429c40ab894a 0x174c10d808f00de 0x4cc1f6814d0156)))) (q (q (q (w 0x3423f82830cea 0x113403f835f07ca 0x9c017802b0062 0xb43ab813701f6) (w 0xb840ed839f0f4e 0x14e40478050829b 0xb7416585830ba6 0x51c11f824b00de)) (q (w 0x5341cb83910222 0x4dc07d802f004e 0x117c3ab87a70056 0xe7c016803106be) (w 0x1b2409282d8804f 0x1af40ed800d02ee 0x113422f817502f6 0x93c016839f06be))) (q (q (w 0x117c12781c7082e 0xae013839f06be 0xbe0bb87390959 0x1212028c1c70019) (w 0x112436781270f0a 0x72c24182850446 0xbc3c580510482 0x63403f819102e6)) (q (w 0xac013802d089a 0x117c1c881db0726 0x17ea017c35f073e 0xb2c2c1805182aa) (w 0x16da017c02f00df 0x1b3c11481250d92 0xe7c1af844d06f2 0xc74250407f805a))))))) (q (q (q (q (q (q (w 0x1b22088c0c90e3a 0x129416c8147024a 0xa7c03f82230222 0xbc1f8806f0322) (w 0x113422f80270056 0x1bb4016839f06be 0xae11985fe804f 0xac017c02d05a5)) (q (w 0x9e013805a80df 0x52432382970d99 0xe7c1af84a307b2 0x60c376802700de) (w 0x16e390870c804f 0xcfc0db829505e2 0x9a41ac406f84b2 0x4460c0803080ff))) (q (q (w 0x6dc10841278332 0x16142bf83130293 0x9c01884a502aa 0x60409382330306) (w 0x179438d85d0829b 0x6842f2414b8296 0x20c018820f0b02 0x15b418587730302)) (q (w 0x49c11984a5029a 0x17720a6c183004e 0x1dcc2f6871b041e 0xc417280310c0e) (w 0x9c0a681810b1a 0x93c0d2414d8306 0xc64391876f02e7 0x17720bac2c904fa)))) (q (q (q (w 0x5de01886070e36 0xc640c8c1990c49 0x69613e82c90ede 0x6940b980970e3d) (w 0x69622782c904fa 0x6940e3c7730bd9 0x16340c0803102ee 0x5540bbc183004e)) (q (w 0x83e0cc8590834b 0x6960c181a501e5 0x15fa10dc31901a5 0x1a742bd858500de) (w 0xc40bb8183004e 0x12ca111c3bf0302 0xc40c18223011e 0x6940ba81770302))) (q (q (w 0x1dbc04b81728447 0x6642f0422981a6 0x66438d860a8467 0xba411442338466) (w 0x8cc164827d0d06 0x6040188177004e 0x88c1078223034a 0x5de0c181810062)) (q (w 0x17ca0d2c01b0061 0x1c6c2e942238e36 0x1dcc2f181750453 0x60401881990bfe) (w 0x5340bb85f30b06 0x1ea20a6c0270306 0x146420586850332 0x17cc38d85d30592))))) (q (q (q (q (w 0xaec0a683a3004e 0x5d40c1858282eb 0x1dcc0a541758222 0x18ec0c081830062) (w 0x117c0a683a30952 0xb920a5c175004e 0xc40a582cb0a32 0x5341d181750302)) (q (w 0x5d6174852a8297 0x52c22f80450581 0x164438d85e0808b 0x112c09381778c16) (w 0x6040188027089e 0x5d419e42338306 0x5d638d85470652 0xca419e82e90871))) (q (q (w 0x16120bac17506d6 0x60c0a581750d3e 0xe8c0c080310466 0x9d20bac027029a) (w 0xdaa11fc3070636 0x155c125c52b0872 0xe6408083e2849f 0x93c11f840103b6)) (q (w 0x5d42ea857f00aa 0x60c3c482c902ee 0xe8c0c080310466 0x92a0bac027029a) (w 0x53411983a30632 0x1644166803082ef 0x13f40c081770306 0xcdc16783a308be)))) (q (q (q (w 0x53411981750f12 0xf41e141758296 0xc40cc8174807b 0x1bac3b641758302) (w 0x10040ed839882ef 0x1c7c04b85168467 0x1141d3823302ee 0x178422782c904fa)) (q (w 0xe8c00d80310e36 0x128c2f880270c16 0x8ac0a5814d02ea 0x5340ba84a3024e) (w 0x1a7404583c28037 0x60401880e502ba 0x60c2c88055015a 0x9c1bf860b0b9a))) (q (q (w 0x6c0a681750946 0xa6200dc1110332 0x9e227827d0592 0xcfa022c1b70afd) (w 0x89a04bc3410a16 0x62c2f240ad8026 0x2b600b80ac824f 0x2b203fc0cf00fd)) (q (w 0x33c03f86d306ae 0x52e1fa837480ff 0x53618183150159 0x5d622584a508e5) (w 0xa720bbc60f0ded 0x11fc181845500fa 0x6063c5829880fb 0x6c4378418b80f6)))))) (q (q (q (q (q (w 0x1e2c01342278b0a 0xd8c1f5414d829a 0x8ae047842f085a 0x8fe2c4857b05bd) (w 0xc2068c09d01a1 0xccc3e0409f813e 0x164417986a68497 0x58c018424f8afe)) (q (w 0x5c60b8803082c7 0xc213ac4570061 0x116c018428388ba 0x5fe0bf8030852f) (w 0xc20b0c1610061 0x3e401840f781ee 0x3ee0b480fa81f3 0xc20b4c1690d61))) (q (q (w 0x198c018429f8de6 0xb3639980308583 0xc2167c75b0061 0x41401842d38982) (w 0xa261448030820b 0xc216cc2f50061 0x4ac01841398272 0xb762e780308257)) (q (w 0xc2170c64b0061 0xb401842818502 0xc606b8030805b 0x35e0df843101d1) (w 0x3a62ef801b0bad 0x11dc23c870b032d 0x9f422c8180832f 0x6542704181858e)))) (q (q (q (w 0x5943cb8130837f 0x1ce43c54245848a 0x9f416381310f02 0x61600d818485cb) (w 0x6260db81890401 0x12f2176c32f03cd 0x22c04282bd0092 0xbbe18582ba857b)) (q (w 0x7bc0f680530101 0x2d4041829b0362 0x1f40e88591025a 0xb540c783310d86) (w 0xcdc2bd85470b12 0x1b0403d84650816 0xad203ec27d058e 0x2d4041829b038a))) (q (q (w 0x20605182c70a8e 0x142405a80830389 0x1f427483a7015e 0x28c163827d0d82) (w 0x142404e81c480fb 0xccc27480b1015e 0x1e64297418f858e 0xb1c05182610226)) (q (w 0x1ec04084e885e7 0x87a040c18f05e6 0x2d4041829d086a 0x20410382fd0662) (w 0xb1c13e80a300fa 0x206163866880fb 0x18b42c8418f80fa 0xb1c13e877f040f))))) (q (q (w 0x81a10fc18f063a 0xbce0c7831d08aa 0x2d437d80a509c9 0x13c40f780530096) (w 0x154217ac7170816 0x16140d882f503a2 0x20c179818b0532 0xccc198807b043e)) (q (w 0x9f403e818f063a 0x274284407d858e 0x3420c5c2350d8a 0x7440dc858703c2) (w 0x1f42c682c70316 0x2d4051808081a3 0x20c068831d0103 0x1a3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16644776003),(3,139103657795686),(4,990911777272537221),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,2040039),(16,15436791910),(19,1121517267924459716),(20,73753035317191151377784965),(21,138555176222816),(22,15504023604),(23,15504023677),(24,1139528917520515124),(28,56631627628551),(30,252559716803049891682872000516),(33,126458401448087),(34,954855486757838888),(36,56627600588807),(38,3557105669),(40,131956428505129),(45,34156065550758296368463925),(47,129753983254673),(51,113262516625542),(53,932333093527847048),(55,279806489139394928587189952532),(61,8302030245798761267240),(62,8892344071655957790760),(63,77380107905922524700663953),(64,1013431976379195412),(68,15089819494550180372486),(74,14295523453),(75,307041169856040792502164881474),(76,131955757334569),(77,125905020821525),(79,123709488275508),(80,1319610221861552137),(83,1463717712080592900),(85,1139547610023682263),(86,131956026753228),(94,16644751480),(95,1126021967399051411),(96,1139548160517701811),(97,3910970977696264544262),(99,32039928803546090068017158),(100,1008926177124515936),(101,139104395993293),(102,22542538678277),(104,8302003224198446751784),(105,1121517267924459668),(106,75263823593770421912248452),(107,454910295165534213),(108,1139548160047939757),(111,30528513198042979320004628),(112,1099005867796832419),(115,222108462825513),(116,116556286443604),(117,1315079681179164676),(118,1315106070263537668),(119,6510256205),(120,58280626528322),(121,14362673192),(123,125905692565556),(124,125905155432500),(125,774711505958502453),(126,55528894308390),(127,1026915284316102788),(129,262474420603587144030517084164),(130,140754468692020),(131,32039855016569794759639046),(132,10847144905045612494854),(135,6912786479),(136,2039860),(137,8302034751048126169233),(139,1220649),(141,92370050818182),(142,262468980880201815603684622340),(144,25389877416324768745963524),(145,220459195383854),(147,1026938377012428841),(148,131955623100457),(149,9445872508950931791924),(150,8389238854),(151,139103590449315),(152,1139534415213011140),(153,102266259734690),(154,9335065932723589333078),(156,76472970819325192729428020),(157,925793),(161,10847149439983603220503),(162,1751936540138848260),(163,74357793388417197140459718),(164,9445872497398072909877),(165,309519166071417308204323258414),(166,626472924366142029321532514510),(171,11953940565910712549380),(172,4132548085960365375504),(173,67627347927078),(174,3557064723),(175,108312969494662),(176,1466420),(177,12013690932),(178,1139534415213011077),(180,92367365775400),(182,1819516378978959418),(183,1139543211977195665),(184,1098976176620339252),(185,72544072545535535401287812),(186,9335174032859749687512),(187,2535581006945598143874949781602350),(191,1384500),(192,69219305198682468769243342),(194,15503523893),(196,68726255427620),(198,1044962122311327879),(200,138554572144693),(203,2535581007550245521121901952802862),(205,558504631802953774),(206,68727060734029),(207,80273342496835),(208,77380587498685011130130452),(210,1026874047126208553),(212,887298196832829572),(213,896305396087570564),(214,950348591616016516),(215,124804368744580),(218,6375989316),(222,2515296120555173560501328352493634),(223,224858517356590),(224,2150190463256988754166538337533956),(226,8302007727800557142149),(227,16107880560),(228,8449599695888791535749),(229,116561924366468),(230,1026943875309674628),(231,125358554259588),(233,56631426146372),(236,12027736550504854511622),(239,77380587557302186171629781),(241,4575283477620034322478),(242,131955690741894),(243,4132570628149905670190),(244,477428294175113257),(251,16106971203),(253,15053020595190753755202),(255,923326993851793540),(256,55531511914532),(257,5369266217),(258,932334193106534532),(259,138549740159016),(260,986377388634980484),(261,119860593524899),(263,138549739823144),(264,77380587498685013277835317),(267,1639371844329701445),(269,1139547609352544404),(270,382843355278901268),(272,508962289538842660),(273,8412724156710349348905),(274,1769950940997263366),(275,68916040491872368980713512),(276,8265096163674661756969),(277,55531981676597),(281,8892375605649576943782),(282,972895731307823239),(284,67076719501380),(285,56631426293839),(286,1753251),(287,11275083816),(288,131951194325124),(290,1139543211977138389),(292,3911124121526621863942),(293,75264524615085071064031439),(295,1135023665604993064),(297,269902968825057839341090422788),(301,6510329873),(302,77380587521266242058068052),(303,2271892347914856037619194541916176),(307,6510329935),(309,1085480220876742792),(311,56630687858729),(312,59380540940373),(313,20771459326487225480858085001590751248),(314,16980549684),(317,15053034108739421585474),(319,1153054011597389946),(320,1031422182813761588),(321,16443416628),(323,9445872508950864920789),(324,140754468642868),(326,55531042119757),(331,16443547700),(333,990910679573102740),(335,134151425654836),(337,9261364524272049627284),(339,14647012043646870560774),(340,307041169819187842248950251586),(341,508967237274173517),(342,843863),(344,5704687624),(346,968382232652865668),(347,2515281263461055165612601662619714),(348,14966907031),(349,15034138720),(350,32040334546333572513693717),(352,1153060609606819892),(353,32038969428718724237541380),(358,125351036878888),(359,756686660007526440),(361,7748326147773932134452),(364,9335137992513294598196),(365,2515281263158676100723159224303636),(366,77380587593326032367927348),(367,7114334274),(368,4361203381411245748106015319760948),(369,1139543212446982349),(370,76473634920157584555679894),(371,9187478468785342161058),(374,4132570628151046520878),(375,1139532216122646624),(401,55531914666061),(406,1567320846489067599),(410,609134207402535274839065378966),(412,139104396026081),(413,6510313551),(437,1085495069049110703),(439,130299040931925),(442,309519165997544756919495245870),(450,9261310487124506099878),(454,901179),(467,1040450275608535175),(473,16107004001),(475,88255274414892394825711620),(479,107),(482,7584071727),(483,980486293956976729561779175490),(489,1639371844329701452),(490,1639378441600868428),(493,218257487446020),(495,1139534415213011092),(510,6308880431),(511,1648379043718676558),(515,8117540287063797268628),(522,9335178535360469524700),(525,76171403532808471092543643),(530,68726255427661),(533,770099),(537,1139536064882180192),(540,140754468757724),(544,2990429),(552,1085494519158989007),(566,9003096605238333579460),(567,55531042127892),(568,7584096343),(581,76473561164703735578198178),(582,68725181653069),(586,140754468831452),(588,8188207207),(597,123314344747336099095494722),(600,53332622745609),(603,218257487446025),(604,9445872497405791477956),(605,213862125617198),(606,1823994134176776196),(609,463926291520200745),(610,3252501),(611,307041169708493863709275947074),(613,3252517),(615,3350821),(617,3252519),(618,1035947774888738918),(619,216061148872750),(620,1787960941393371154),(621,217710416314414),(622,14352044320389790793794),(623,222108462825518),(624,224857241894958),(627,14499618272979467206722),(628,981897982156013608),(629,50583642480660),(630,222108462784558),(631,3318085),(632,6778568709),(635,3318087),(637,14942340130748496445506),(639,14610298737421724516418),(640,3318109),(641,56631627382820),(642,80273342496875),(644,756685010740740136),(647,1026900988382969956),(649,954843394345042004),(651,1134987379439861884),(652,9335174030110970544343),(654,279807395833728110513388732462),(658,963850593599782998),(659,1035908187637710950),(660,1008886589873487968),(661,77380587606848379209236642),(662,140754468577477),(676,1153060609002799277),(678,1324083581899038729),(681,1117012568181407864),(684,901257829432690476438627319828),(688,62128715882575),(689,1044962122311188649),(690,3800452667032264523834),(692,8412201745201760739369),(693,1824004582758588422),(695,74357793388417197140197542),(697,1116972980930379896),(698,6510329933),(709,74357830281905344559308966),(714,9150598490336890331256),(721,9335178533710396661980),(729,794715),(733,696339),(736,53332421550148),(739,8560329707621182726294),(749,138004280434854),(764,163857),(775,309517049787042102961597005870),(780,307043285808320561773151920194),(782,1826938),(784,1819516378978959413),(788,1153060609204125915),(789,139105000063189),(790,1024094),(791,712789),(792,139099160354837),(793,770131),(794,80273342496881),(795,90713266470932),(798,9335137996365948010660),(799,9335137996365948010692),(800,8389509214),(802,1024110),(803,1153060609002873052),(804,32039854985043497655418926),(806,981902380739707084),(807,88255311515560969450618884),(808,7584145502),(809,1139529467276443796),(811,140754468872397),(814,770139),(818,55531042111529),(819,55531511914578),(823,999521),(825,486444291267928132),(827,4095641104608263684154),(829,8389492828),(831,9445872499604612448308),(832,7584096350),(833,7584096348),(834,1153058409375523029),(838,794683),(839,712745),(842,1237000),(844,55531511914549),(845,91820294217736),(846,335892),(847,5704687657),(849,55531042029576),(850,4698177577),(851,794716),(854,1085498367919587409),(857,7584096323),(859,1103503969262198971),(861,1122324),(864,8523409190731657134287),(865,9076811514592278274246),(867,74961592143371466978656376),(869,218258762907689),(870,1139547611097506004),(872,139104597410011),(875,9076811516241478590614),(876,1139543212379906212),(879,8892371100950437871782),(880,6913040431),(887,8412679160296561352741),(890,122060287959187),(892,999471),(893,770095),(894,50583642480708),(895,37480832969667857997201474),(897,486444287844851717),(898,548905),(900,56631627014151),(901,67077793480783),(902,222108932980789),(903,5704589317),(904,876638),(905,59380540940356),(906,9003002018100078477460),(907,770107),(909,55531041890345),(912,14942340134597927993410),(913,139102718173331),(915,68725987065941),(917,901217),(919,999917878962077831),(920,1139547611097506012),(922,1842000837581512708),(926,12027736550504988786756),(929,990910679572848773),(930,1819482839444660228),(932,9445872513900143747292),(933,130298906689604),(934,7584145505),(937,139103053307988),(940,9076770979996407218326),(943,34156065411123614282989572),(945,414377899526103077),(947,5704802357),(948,1315079681179164693),(949,8389156914),(951,9187469459386929922181),(952,548872),(953,87),(957,55531914567716),(959,9335065929974743187604),(961,224857241853998),(965,1031444175731146949),(967,1121518367436087431),(968,9187577559523157352663),(972,180241),(973,9076811516241478590662),(974,161085567483950),(975,76473819383094722090934476),(977,1139543212245655772),(978,968378385436033174),(981,68725584339012),(986,5704687633),(991,14647178704324095262724),(997,1842018981268037638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2680311,get4 s2680311 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2680311 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa742c881990505 0x9f403d80d10efe 0x1164113407b858e 0x1644186829d0536) (w 0x161c03e858d0efe 0x9f4163807b0d82 0x1f4041808080fb 0x1ee079807b0666)) (q (w 0x1ec03ec23f0b05 0x8fc3d1858280f7 0x19442c682070103 0x1224275814a81a3) (w 0x6741fb81970e2e 0x2ea0a5c08f0c82 0x1584148418b896e 0x23c32e864905f2))) (q (q (w 0x63e38b816d0a02 0x7d40d982570e79 0x18bc0b684f7031e 0xb40a583c50e2e) (w 0x1ec2bf857b0b12 0x3442c683370b0e 0x5b607885828297 0x15fc2bd85890296)) (q (w 0xe74171414b80f6 0x11b401981cb02da 0x162422983d90db2 0x52c03d857f0af6) (w 0x16420a5c0d10b0e 0x161c0a5802f805e 0x52e19480d181a2 0xde40d880e30439)))) (q (q (q (w 0xb20b6c08f06ee 0x13cc39e4185830a 0x7413c87be831f 0xa5414781f303da) (w 0x78c13d81b304ae 0x16241ba84db09c2 0x7603d857f0af6 0x7420982570c91)) (q (w 0xcac1f9857b0b12 0x6142c3836101a2 0xe3200ec0d1065e 0x56a0cbc58707e6) (w 0x7209fc6f9027e 0x760c2819702a2 0x12742c884750b45 0xfec00e858d0c8a))) (q (q (w 0x160a0adc1850b0e 0x7b20a5c15b0296 0x16320adc1b304aa 0xa9a040c01d0102) (w 0x4b413c81f303ae 0xf4c14a828f091a 0x7c2096c67b042e 0x8dc11883890a9a)) (q (w 0xbdc16b860f0cee 0x136c28d84d1025a 0x16440ca81bf09ae 0x162400e814b0102) (w 0xd8403d857f0af6 0x760c2858701a2 0xbe00e8313005d 0x20628480f9053d))))) (q (q (q (q (w 0x20c16780350491 0x34603d857f0b12 0x4b626f83fb0c89 0x11a414280af0589) (w 0xd42b582488297 0x3e4096814b0a12 0xa5c2bd8589053e 0x65431785810666)) (q (w 0x5a4017858701a2 0xc4418084e9045a 0x1ec2bf83130b22 0x1e6201ac01d05d2) (w 0x14bc268835b0286 0x43c03684d70836 0x14240b182d3018a 0x91c14f80f90236))) (q (q (w 0xacc02182af03ba 0xd241a2803503a2 0x18bc2c082970b12 0xbc2c380d1032a) (w 0xc04274822d02d2 0x15fc18985910622 0xbe00e82e900f6 0x5a414b86f50101)) (q (w 0xd40ee872e806b 0x160419980d1005e 0xc04274822d0c5e 0xc4c2c881690622) (w 0x1ec2bf801d05d2 0x20c0b8401d80fa 0x66c0b5846e805f 0x15ec2c482210c66)))) (q (q (q (w 0x1ec2bf83c50e2e 0xd6243801d0b0a 0x15fc041808f0271 0x5da021c01d00f6) (w 0x11dc0ca81510e16 0x8c237406d8796 0xdb4216822b01d6 0xb5c01a407d86ca)) (q (w 0x1b42c880450dfa 0x1ec2bf801d0b0a 0x1472040c5890af6 0x1e7403e40c582a2) (w 0x1a8a062c0c502a2 0xd6c050839103a2 0x63a03ec36500fa 0x1f41e6840d09ce))) (q (q (w 0x12641f8858708ca 0x1624062847d071a 0x1ec2bf82a50af6 0x186203ec01d0b0a) (w 0x6d401a40c584b2 0xed4022808100fa 0x1b42c8840b08d6 0x1ec2bf801d0b0a)) (q (w 0x35a01ac5890af6 0x4442c7406d8122 0x5d4107407d806a 0x6c1d884610596) (w 0xd42c7801d0816 0x23c037403580fa 0x1ec2bf857b0b12 0xd42c1801d0b0a)))))) (q (q (q (q (q (w 0x1ec127403580fa 0x7cc01d814480df 0x3ac146815b0992 0x199c01182790dfe) (w 0x1704339833b0402 0x133c3b4836c80fb 0x20617884ab0dfe 0x11d4213874b092d)) (q (w 0x20428a85588123 0xbc4048823909ba 0x9d42e0848705d2 0x20403e82948103) (w 0x1d8c100407d890e 0x1bfc21382388103 0xd92048c36d06d2 0x10a421682390dfe))) (q (q (w 0xbc4048816b0526 0x1704243807d0102 0x1614022857b0b12 0x1ec2bf8035003a) (w 0x864040406f80de 0x161403d80450afe 0x224237407d803a 0xec39e842d09f2)) (q (w 0x7b40f9827106ca 0x15fc2bd807d051a 0x161403d8045054a 0xb1201dc1f5003a) (w 0x100c199839b02f6 0x41416e844509d2 0xc4c16081d10872 0xa342c881ed094e)))) (q (q (q (w 0x15fc2a38465084a 0x742c2807b008a 0x1bc2c180350b1a 0x38c16c407d841a) (w 0x8642c880d10402 0x1142bf871307a2 0x163400e858500f6 0x7d40378583006a)) (q (w 0xee01d807d0b0e 0x1f6046856b0e89 0x2063cc85f90e12 0x140c384807d01bd) (w 0x2dc00f81c080fb 0x132c1e340898526 0x10c07581c10b22 0x33c03e8089011a))) (q (q (w 0x15ec2c480810a5e 0x74c01d806f0b06 0x1142bf850306ba 0x10e00e858500f6) (w 0x23c03681c10525 0x15fc2bd85890086 0xd7401d807b008a 0x1a8a021c01d0b0a)) (q (w 0x193c000801f03b2 0x7ec27384cf09e6 0x1b6216877b04ee 0x1f60f9822f0d45) (w 0x7c040c0a101d5 0x10b43bd806d00fa 0xa942bf857b0b12 0x742c2807b008a))))) (q (q (q (q (w 0x20200fc0430076 0x7c23780230af6 0x1ec2bf801d0b0a 0x1f439a81fa8087) (w 0xb642c887ab0086 0x15ec2c480e30046 0x160c01a858d008a 0x11bc041803b00de)) (q (w 0x15fc00e8585003e 0x129c24a403b80f6 0x10c0c485908087 0xba401d836d0792) (w 0x1142bf801f051e 0x163400e858500f6 0x7e0378583006a 0xc4c108403b8332))) (q (q (w 0x7c01d8591094e 0x161403d80450afe 0x160c01a858d003a 0x154a00ec0f300de) (w 0x14b43cf401f8662 0x115418584b90926 0xee02682c2806b 0xea021c17f0039)) (q (w 0xc6439886ef0092 0x17a404780850ba2 0x45400d85e70b5a 0x7201dc1110d3a) (w 0x26401d80458306 0x7201dc183003a 0x100421183a5024e 0xce425382610516)))) (q (q (q (w 0x1b41b7802080db 0x6f2037c3390bca 0x9fc214847b0b5a 0x8b4243840b00de) (w 0x1b401084a704c2 0x4d42e883390bca 0x5ba036c2bb05de 0x124c23a849f063a)) (q (w 0xaec0a9853700da 0x7413a83d9034a 0xba4353806c80df 0xaea036c06f092a) (w 0x16b403684a705be 0x1e92036c773077e 0x20c051829f0d36 0x58402a869d0172))) (q (q (w 0x5fc0368275003a 0x1be1d5863e80db 0x1ee19883330415 0x1f60d480950395) (w 0x1f40708199052d 0x90431e85170352 0x1e6a03ec15f035e 0x1ec35281d108d2)) (q (w 0xeac00e81b10386 0x1ee12081a900fa 0x1eac13987cb03f5 0x9dc12f4081818e) (w 0x15dc31885f90526 0x7bc11781d70102 0x144c0e5820d0406 0x74293805500f6))))))) (q (q (q (q (q (q (w 0x90403e83ab073a 0x6c40cf85050c6a 0x6a203dc3370352 0x1f603d81cf012a) (w 0x1f42bb84a70069 0x90403d81cf058e 0x1dcc29240358352 0x12ea01ac03500f7)) (q (w 0x1bfc28a831f0e2e 0x18c434e407d87aa 0x67c28282de8103 0x1c5201ac0350a52) (w 0x11541458753022e 0x22603d801d006a 0x7404480810a25 0xf2413f40818a2e))) (q (q (w 0x10b400c836504da 0x6dc23785f90852 0x4c425385130c62 0xd4097850f0482) (w 0x22612982708033 0x1f41b281eb012d 0x1b8411d83230112 0x47c1d2852706ba)) (q (w 0x2ec01b8047009e 0x36c31a8241016a 0x141400c852901ba 0x4bc287819f0102) (w 0x1c5200cc517006a 0x18c42ab84550ea6 0x145c01a80190106 0xd40184019847a)))) (q (q (q (w 0xde3b985250a2e 0x38c34e82bd0a4d 0xf641be801d08da 0x6bc282824100de) (w 0xa82037c035033e 0x20622a80830632 0x13b438987210961 0x1b8411d832300fa)) (q (w 0xe942b1407d86ba 0x2ec00e807d09aa 0x18d4037850f0d3a 0x6ac0cf81af0a0a) (w 0x90422a81ff0412 0x1dcc29281310a52 0x6b410280370102 0xde01a85170032))) (q (q (w 0x144c282819f01e1 0x524287406f806e 0x90425383130c8e 0xdc289806f0a52) (w 0x5e4036406f8a2e 0x1b628b806f0482 0xb8200cc0150031 0x50409f4035806a)) (q (w 0xe61ae803880fb 0x72040c3af0039 0xe9400e40898742 0x16602c801c811b) (w 0x7202bc0570039 0x43400e40918216 0x25e07a801c812b 0x3fa00ec11f0039))))) (q (q (q (q (w 0x45407d40a1822a 0x31e08a83b0816f 0x11a40d5806d0589 0xdc10282090c9a) (w 0x187400c81ad03fe 0x1934234844908ea 0x7fc01b82050412 0x6b40d7827502c2)) (q (w 0x6628b806f0032 0x1a9a01bc31d0c5a 0x4dc05b4035806a 0x62036c37b06ee) (w 0x4442b9406f8332 0xbc34e40d180de 0x10ec0d680db0086 0x5842348037058a))) (q (q (w 0x26c287402f80de 0x7440d585130d46 0x28c01b802f0dae 0xbe23480bb0172) (w 0x65401bc6f902b1 0x6431a850508ee 0xbe017805500a6 0x1bc01780350a51)) (q (w 0x7200cc07b0032 0xb7a01ac095011a 0x1ee30f806f8b9a 0x5c204dc32f05b5) (w 0xccc00f40d78506 0x36e165824a803f 0x10603a804100e1 0x118405883350f1d)))) (q (q (q (w 0x2c6251828704fa 0x86c391809d01a1 0x234048858a81bb 0x4c00b802e8123) (w 0xbe18782ff001a 0x6206fc033016d 0x3600b8013001a 0x2b2009c0070c29)) (q (w 0x104039806100c6 0x9a413180ac802f 0xf9c02f4017802e 0x164120404181ee) (w 0x12f4276405780ae 0x2ec05480a5009e 0x2943af4059816a 0x2ec054804f016a))) (q (q (w 0x4400c405f816a 0x32005c0150016 0x2740e44011845a 0x9440f5811c802b) (w 0x176416f4063867e 0xca4388806280e7 0x3bc05d804f0096 0x16a40394063811e)) (q (w 0x1c1416f406380c6 0xb7a04ec3bf00e7 0x64c2b240a5877e 0x64c33b872a815b) (w 0x188c00d861101c3 0xbc4175813b0b8a 0x195c008864881d7 0x14ac09e81930c52)))))) (q (q (q (q (q (w 0xc941fe40118016 0x1924390826681df 0x172430d819309da 0x2b41ff84a081e3) (w 0x13ec290840b0652 0x3ac022861b0b92 0x3c407782eb05e2 0x2b617582f1008a)) (q (w 0x3ae19283f90941 0x1e0a060c4470181 0xbec192851107fa 0x3be2e4861b098e) (w 0x562078c25b0a81 0x12840c9806907f6 0x102c30d832901e2 0x3c60a081e680d3))) (q (q (w 0x1a419484a10326 0x121c2d980ef03ea 0x13ca034c0ad0816 0x188a056c1d9044a) (w 0x1a602280690276 0x1a4077c1990c4d 0x14040734069808a 0x3c439540e785f6)) (q (w 0x15d407381f902aa 0x186c0cc83290326 0xada073c0690516 0x3ae19480eb0b66) (w 0xa2c0cc85c90c36 0xf640b640e781ce 0x177a078c35f073a 0x39e03480e70d3e)))) (q (q (q (w 0x6c308815500d1 0xea40e640f381ce 0x9c164876f0d0a 0x2c251827d05ce) (w 0x16e4175801081eb 0x1834251844b05e2 0x3d4074801b05d2 0xcdc174861501e6)) (q (w 0x46073801b0332 0x20c069874d0bb9 0x1a7400880e705d2 0xbac07040e980d2) (w 0x3a43a685c505e2 0x176407540e18022 0xba404180d30b52 0x18f406f837681d3))) (q (q (w 0x130a06fc7490886 0x1784013c0270362 0x2c605880dc81e7 0x3a407984a30341) (w 0x664073801101c2 0x3aa06ec2e900d2 0x2c2074c5cd0c3e 0x1b342ea40b18592)) (q (w 0x38419b80e90162 0x3740cc80e70022 0xea41ec80de8023 0x4206ec4a30896) (w 0x1752008c0690d3e 0x14d2034c5f3048a 0xb2c06fc25d02a6 0x37403480270ba6))))) (q (q (q (q (w 0x128c225852b024a 0x1c2fa40278016 0x1a143c885d2800f 0x112c25180270102) (w 0x8d2013c01b000e 0x31c0ef814d0486 0x206164801b0d0a 0xc7425286510bf5)) (q (w 0xb9c06981e50102 0x4a4005801b000e 0x441748027008a 0xae0cc802a804f) (w 0x88a013c011004e 0x14ac092804501ba 0x206005844b0946 0x36c05586570019))) (q (q (w 0xaa2040c4a30102 0xcbc055c0c50556 0x16c42fb865105ae 0x2042fd848707e6) (w 0x9c00d800705d2 0x1ed429f40078022 0x1fe25282cb00fe 0x1fa069c31d0ca1)) (q (w 0x204003804502aa 0xac013801105d2 0x9140b940078022 0xb1c13e81650e46) (w 0x4400385fd0bbe 0x9f406986c6804f 0x184c3118165058e 0x177c122802701a7)))) (q (q (q (w 0x3bc00380110bfa 0x1aec1354027800e 0x15040b780cf003e 0x188a06dc08f0f6a) (w 0x9c06d80dd82aa 0x38600380110bfa 0x15bc0a382b90b8d 0xf94044835f0182)) (q (w 0x11bc30440c1812a 0x140417c82770182 0xccc00f820d0c42 0x442fe82e9063a) (w 0x188c243808f0c36 0x7200fc00708d2 0x63406880970052 0x254229808906be))) (q (q (w 0x5c02e80d0803b 0x5e02b80cf00d6 0x32014c0770315 0x165400b807500c2) (w 0x2aa02ec057019e 0xcb4014805d05aa 0x54409184db0a1a 0xfcc3da85410326)) (q (w 0x23c2e4861b0c26 0x9c06d8623090e 0x1c00885fd01c2 0x76c0a580168053) (w 0x15c03a40178aa6 0x19c038405780c2 0x3c057816702fa 0x5c0fe806100ae)))))))) (q (q (q (q (q (q (q (w 0x33c04a84650b2a 0x13cc196873c801f 0x54409184d70a1a 0x7430481b7018a) (w 0xa9416a847f017e 0xdfc24385c90c36 0xa43118193003e 0x442fe80db01c2)) (q (w 0x5e003802705d2 0x5c00787b50a81 0x36c0708029003e 0x1c01380110bfa) (w 0x602003c00701de 0x1b1a007c3310666 0x46163827d002a 0x5e18b83050019))) (q (q (w 0x17f400ec0070d4d 0x460078010803f 0x122a013c00b0265 0x2c29540298016) (w 0x17600582b480af 0x177a005c00b01a9 0x4600f83130022 0x16ec025804f0ebd)) (q (w 0x186c027c08f0176 0x4600886230b92 0x594391817301a5 0x18600f827d058e) (w 0x1c03086990bbd 0x4607780110c12 0x4412280db0bbd 0x13a008c0ef003e)))) (q (q (q (w 0xb242e985f70b62 0xb2c00e85fb0596 0x114008401f8022 0xc2c007800a809f) (w 0x9f4028877f02ca 0x4400e801f0056 0x5d4015400b809e 0x118400580c700a2)) (q (w 0x6c027801d003e 0xc4c03f400b8022 0x2c02881550bba 0xac008801d009e) (w 0x17ca005c011003a 0x1a9c015401b8452 0x7e1d482c90a32 0x1a7c2f0404f8d9a))) (q (q (w 0x7c022804f0332 0x2c0588010803f 0x44015800b048a 0x10cc040404f803a) (w 0x1c6c06f40518baa 0x7c00d82cb00a2 0x13c01584a3008a 0x1c008800b003a)) (q (w 0x2e21b82a2800f 0xd7c04a80890725 0x6e00380bc8023 0xec2f8401d808a) (w 0x1e00d80070332 0x1e003868f0039 0x1cf200dc27d0ca5 0x16c19284f7042a))))) (q (q (q (q (w 0x1a0c23886810e1a 0xb7a00ec6b304b2 0x761d9801d0b8a 0x741d981f705bd) (w 0x2141ed84da803b 0x17c0c981510116 0x17ec2d885f7003f 0xfc056401d803a)) (q (w 0x6c43528203045e 0x174c22a83190e2a 0x1a7405c8083011e 0xaec3b980550e0a) (w 0xa6c0e2805c8057 0x3405a83090106 0x1e6c3ac83330146 0x79201dc2c70d86))) (q (q (w 0x16a401fc3df074e 0x16e400187670b9a 0x1c00e846b003e 0x1142d6801e808b) (w 0x1d9c2d44045877e 0x1160cc8044809f 0x7e02281f7003d 0x3e36b830d001d)) (q (w 0x7e3b983bf003d 0x11605980a702ad 0x2542b7813d00b1 0x185c232835f0112) (w 0xb1c01f40518b8a 0xbe422083d4807f 0x9dc14a83650432 0x177423781b70456)))) (q (q (q (w 0xcdc0288607007e 0x7c00e86250c22 0x23c1ef85dc807f 0x189401f80518106) (w 0xfe0cc801f003a 0xfc34e80510321 0x7c0e3801f003a 0x16603e8058807f)) (q (w 0xfc00e85ed00a2 0x64400f85c50c2e 0x26a00ec773003e 0xb9200fc42908f6) (w 0x11a4098816500ba 0x14603185f4807f 0xb7a02dc0630ba5 0x18da02ec5f50b72))) (q (q (w 0x2ec02380350856 0x5ac35d803480bf 0x17cc1ad836701c6 0x18ac00883930792) (w 0xb7c18c85db082a 0x174046809508d2 0x1c8c00c401188aa 0x11c01a83190e86)) (q (w 0x440018771074e 0x4602e800708d6 0x4400cc06f0bfd 0x7c01b4011803a) (w 0x23c2fc819300be 0x14402d8063003f 0x742058011009e 0x178c2d682de8023)))))) (q (q (q (q (q (w 0x91400e40118022 0xc741368112806b 0xb1c2fc805f0a86 0x150c02981ee806f) (w 0x101c14d80cf0362 0xec0e880370106 0xb1c13e8035061a 0xde00e801308d2)) (q (w 0xdac19886b7004d 0x125421c800d07c2 0xbc2ed80cb0926 0x23404a8233094e) (w 0x7c2f0400d803a 0x102c01b804f001a 0x440098337003a 0x15c21c8090801b))) (q (q (w 0xc4c0a485d108aa 0x17c419c84a70bca 0x44009800d08ce 0x3c2006c3bf003a) (w 0x1dcc006401188a6 0x343068072801b 0x7c00985f4803f 0x4040e886de8027)) (q (w 0x38c0d881190d4a 0x114c1ec86d908da 0xef42b4401f80aa 0x13401e402f8772) (w 0x57407e80550e0a 0xbc039403781ca 0x34015801d003e 0x7441c2402b8026)))) (q (q (q (w 0xc64352810101b2 0x17440d88119016e 0xe7423680e30066 0x114c1ec86d90022) (w 0x1792008c05506be 0xac008802f806e 0x46009800d003a 0xcdc02a82b100d1)) (q (w 0xba00fc01f006e 0x4c008801f0672 0x1a9a008c00d003a 0xb541178255098e) (w 0x6c43c586a50406 0x116400b801500da 0x74228835f073a 0xa2c30a861f0e0a))) (q (q (w 0x442f885ff00c6 0xdc3054013801a 0x440068013002b 0x15434a800e8027) (w 0xac42f0400f8be2 0x17c42328055001e 0x4430a8013002a 0x360cc8773001a)) (q (w 0xafc061831d0e2d 0x16a4234838704fa 0x69c00187670b5a 0x12c03e80a50346) (w 0x11ac05a80bb0146 0x162007c007077e 0x16a2008c00d077e 0x1d9c2d685cd006a))))) (q (q (q (q (w 0x3400780110b62 0x75c01c8156801f 0x136c27784bd096e 0x16b400d85cc8023) (w 0xcdc02d80a50006 0x23c041800708d6 0x12f40eb81568007 0x4426f400789de)) (q (w 0x23c1df819300fa 0x3400780850116 0x173412285a88023 0xc00885b10b5a) (w 0x66400e800f011e 0x1a74001c00d055a 0x137c07e8006801f 0x23c02a87050206))) (q (q (w 0xefc0c980850116 0xc006800f00fa 0x1e19c85ec8007 0xc19b84af0511) (w 0x3e0018110801b 0x1ec2ff809f0be1 0xc02140118006 0x2e401280448027)) (q (w 0x154137869d03aa 0xa9401680210026 0x173414583610022 0x12bc33f40118006) (w 0x27400940158006 0xdcc3568202802f 0x35c0d8878b080a 0xc6401886d10052)))) (q (q (q (w 0xc14083d9052e 0xc0b0869d0106 0x5200dc0110026 0x4400b846b007e) (w 0x2c31540158036 0x4c34e80830632 0x54168801107b2 0x4c04c833708d6)) (q (w 0x1a005c773002a 0x5400585e302aa 0x1e00887730026 0xf6431584750cdd) (w 0x2e008800d0022 0x189c00583390bf9 0x1c00980dd000e 0xe043224007801e))) (q (q (w 0x8c06686a50212 0x134c0498001004a 0x2e426d8079098a 0xefc34e814f032a) (w 0xa2c000c00300aa 0xa5a003c013000e 0xc076400b8006 0x3e00184d8801b)) (q (w 0x482008c0030335 0xc0d240158006 0x6e00182cc802f 0xeda00ec0030209) (w 0xc16c401f8006 0x8e001812a8043 0xb2012c003013d 0xc02040298006))))))) (q (q (q (q (w 0x19140ca82ec8007 0x6540f4402b8c5a 0xefc16f85d2805b 0x177419c80070b52) (w 0x4a003c0070bc2 0x4003802f82aa 0x1a3400840078026 0x7440d986a48063)) (q (w 0x3241328065049a 0x13fa019c013041a 0x9c01985f507f2 0xc7419586d10006) (w 0x61c1c6871707e2 0x14e436581e907b2 0x6401885b10bf6 0x53c1df800b02a6))) (q (q (w 0xe00980070052 0xcac1c081070d49 0xe3438b801f07f2 0x2a425e81e9099a) (w 0x2e438783bf06c2 0x4c34e808700aa 0x173430a800b800e 0x2a00cc3390052)) (q (w 0x6401486110b8a 0x1a72001c02f0006 0xaa005c0130ad6 0x3426f800b0092) (w 0x1c3c1df84db0996 0x1c0a7819506c2 0x3c3b540078026 0x53c26d8007000a)))) (q (q (q (w 0x5541df8013032a 0x4a001c0030026 0x1bfa002c003002e 0x8dc10182130656) (w 0x13c40dd87030e2e 0x2a400080150022 0x2e40a7869d077e 0x16c4009800180aa)) (q (w 0xbc00180050be6 0x1c9c37d8030800b 0x1e00283bf0652 0x16c4005c71703d1) (w 0x13fc1468664801b 0x3e365832f0656 0x16c42f983bf001a 0xc00280070026))) (q (q (w 0x2405040058ee6 0xc00d40078042 0x8c00e80068013 0x1a7404184330a92) (w 0x1419b84a70012 0x1e00186070c16 0x22002c0250009 0x16d400285d5005a)) (q (w 0xc00385e50c06 0x3c00540038ee6 0xc1df87050002 0x2f0026) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u16 := (R u32 (R u15 (R u12 Z783 12) 15) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u96 := (R u32 Z1606 32)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u30 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u22 := (R u30 (R u24 (R u21 Z1078 21) 24) 30)
  have u88 := (R u24 Z1182 24)
  have u94 := (R u30 Z1500 30)
  have good : Claims4 f s2680311 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z1891 101),Z2838,Z4141⟩,⟨Z455,(R u121 Z2100 121),(R u121 Z3138 121),Z455⟩,⟨Z936,(R u78 Z2359 78),Z3666,Z936⟩,⟨(R u92 (R u91 Z1424 91) 92),Z2613,Z4024,(R u92 (R u91 Z1424 91) 92)⟩⟩,⟨⟨(R u1 Z39 1),(R u101 Z1936 101),(R Z2909 u88 88),Z4159⟩,⟨Z505,Z2168,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),Z505⟩,⟨(R u21 Z1057 21),(R u15 Z2386 15),Z3824,(R u21 Z1057 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2677,Z4044,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z115 65),(R u101 Z1988 101),(R u121 Z2937 121),(R u65 Z115 65)⟩,⟨(R u78 Z654 78),Z2220,Z3328,(R u78 Z654 78)⟩,⟨(R u24 (R u21 Z1133 21) 24),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3915,(R u24 (R u21 Z1133 21) 24)⟩,⟨Z1737,(R u101 (R u85 Z2736 85) 101),Z4093,Z1737⟩⟩,⟨⟨(R u78 Z288 78),Z2045,(R u121 Z3028 121),(R u78 Z288 78)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2310 101),Z3525,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2541,Z4001,(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1811,Z2794,Z4122,Z1811⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u101 Z1898 101),(R Z2856 u127 127),Z4145⟩,⟨Z469,Z2112,(R u30 Z3178 30),Z469⟩,⟨(R Z962 u27 27),Z2366,Z3697,(R Z962 u27 27)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4028,(R u30 (R u21 Z1455 21) 30)⟩⟩,⟨⟨(R u65 Z65 65),(R u101 Z1941 101),(R u57 Z2924 57),(R u65 Z65 65)⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3307,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u85 Z1065 85),(R u63 (R u15 Z2392 15) 63),Z3868,(R u85 Z1065 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2684,Z4081,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u12 Z149 12),(R u101 Z1998 101),(R u121 Z2945 121),(R u12 Z149 12)⟩,⟨(R (R u78 Z722 78) u94 94),Z2252,Z3488,(R (R u78 Z722 78) u94 94)⟩,⟨(R u85 Z1169 85),Z2474,Z3983,(R u85 Z1169 85)⟩,⟨Z1758,Z2753,Z4097,Z1758⟩⟩,⟨⟨Z353,Z2052,(R u121 (R u91 Z3041 91) 121),Z353⟩,⟨Z903,Z2329,Z3557,Z903⟩,⟨Z1288,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4006,Z1288⟩,⟨(R u36 Z1825 36),Z2798,Z4127,(R u36 Z1825 36)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 Z1907 37),(R u24 Z2869 24),Z4150⟩,⟨Z479,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3206 u94 94),Z479⟩,⟨(R u91 Z980 91),(R u78 Z2370 78),Z3749,(R u91 Z980 91)⟩,⟨(R Z1496 u94 94),Z2641,Z4032,(R Z1496 u94 94)⟩⟩,⟨⟨(R u65 Z70 65),(R u37 Z1960 37),(R u57 Z2928 57),(R u65 Z70 65)⟩,⟨(R u91 Z558 91),Z2201,Z3317,(R u91 Z558 91)⟩,⟨(R u85 Z1073 85),Z2409,Z3901,(R u85 Z1073 85)⟩,⟨Z1712,(R Z2696 u100 100),Z4085,Z1712⟩⟩,⟨⟨(R u12 Z158 12),(R u36 Z2016 36),(R u121 Z2976 121),(R u12 Z158 12)⟩,⟨Z830,(R (R Z2274 u76 76) u100 100),Z3500,Z830⟩,⟨(R u32 (R u24 Z1191 24) 32),Z2483,Z3991,(R u32 (R u24 Z1191 24) 32)⟩,⟨Z1765,Z2770,Z4114,Z1765⟩⟩,⟨⟨(R Z403 u88 88),(R Z2060 u100 100),(R u92 Z3097 92),(R Z403 u88 88)⟩,⟨Z922,Z2340,Z3641,Z922⟩,⟨(R Z1339 u94 94),Z2580,Z4010,(R Z1339 u94 94)⟩,⟨(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2806,Z4131,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 Z1913 37),Z2897,Z4155⟩,⟨Z495,Z2164,(R Z3210 u94 94),Z495⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u78 Z2374 78),Z3814,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z2645,Z4040,(R u32 (R u30 Z1513 30) 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u37 Z1970 37),(R u121 Z2932 121),(R u1 Z91 1)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z2214,Z3322,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1112 85),Z2437,Z3909,(R u85 Z1112 85)⟩,⟨(R u36 Z1727 36),(R u37 (R u21 Z2710 21) 37),Z4089,(R u36 Z1727 36)⟩⟩,⟨⟨Z179,(R u36 Z2028 36),(R u121 Z2980 121),Z179⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z2281 37),Z3519,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z2487,Z3997,(R u24 (R Z1205 u22 22) 24)⟩,⟨Z1791,Z2790,Z4118,Z1791⟩⟩,⟨⟨(R u1 Z408 1),(R u57 Z2074 57),(R u57 Z3111 57),(R u1 Z408 1)⟩,⟨Z929,(R Z2353 u14 14),Z3651,Z929⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2589,Z4017,(R u92 (R u91 Z1373 91) 92)⟩,⟨(R u37 Z1879 37),(R u63 Z2823 63),Z4136,(R u37 Z1879 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u101 Z1892 101),Z2839,Z4142⟩,⟨Z459,(R u121 Z2102 121),(R u121 Z3150 121),Z459⟩,⟨Z943,Z2361,Z3668,Z943⟩,⟨(R u92 (R u91 Z1429 91) 92),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4025,(R u92 (R u91 Z1429 91) 92)⟩⟩,⟨⟨(R u1 Z43 1),(R u101 Z1937 101),(R Z2910 u88 88),Z4162⟩,⟨Z512,Z2169,Z3301,Z512⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u22 22),(R u63 Z2388 63),Z3825,(R (R u21 (R Z1059 u5 5) 21) u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2678,Z4045,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1995 101),(R u121 Z2939 121),(R u65 Z129 65)⟩,⟨(R (R Z670 u69 69) u79 79),Z2221,Z3412,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1142 21),Z2467,Z3916,(R u21 Z1142 21)⟩,⟨Z1755,(R u101 (R u85 Z2742 85) 101),Z4094,Z1755⟩⟩,⟨⟨Z333,Z2046,(R u121 (R u91 Z3029 91) 121),Z333⟩,⟨Z883,(R u101 Z2320 101),Z3545,Z883⟩,⟨(R u121 Z1271 121),Z2551,Z4002,(R u121 Z1271 121)⟩,⟨(R Z1813 u100 100),Z2795,Z4124,(R Z1813 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 (R Z1904 u69 69) 101),Z2859,Z4146⟩,⟨(R u12 Z473 12),Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u12 Z473 12)⟩,⟨Z969,Z2367,Z3742,Z969⟩,⟨(R u85 Z1488 85),Z2630,Z4029,(R u85 Z1488 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1957,(R u57 Z2925 57),(R u65 Z67 65)⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3313 u96 96) u127 127),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u85 Z1066 85),(R u63 (R u15 Z2398 15) 63),Z3898,(R u85 Z1066 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2686,Z4082,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u101 Z2000 101),(R u121 Z2973 121),(R u36 (R u12 Z150 12) 36)⟩,⟨(R (R u78 Z723 78) u94 94),Z2255,Z3491,(R (R u78 Z723 78) u94 94)⟩,⟨(R u85 Z1170 85),Z2478,Z3984,(R u85 Z1170 85)⟩,⟨(R Z1760 u100 100),Z2764,Z4098,(R Z1760 u100 100)⟩⟩,⟨⟨(R Z400 u88 88),Z2053,Z3052,(R Z400 u88 88)⟩,⟨(R Z904 u22 22),Z2330,Z3598,(R Z904 u22 22)⟩,⟨(R u30 Z1305 30),(R (R Z2566 u58 58) u178 178),Z4007,(R u30 Z1305 30)⟩,⟨(R u36 Z1831 36),Z2799,Z4128,(R u36 Z1831 36)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 Z1908 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4151⟩,⟨(R Z484 u14 14),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3207 u94 94),(R Z484 u14 14)⟩,⟨(R u91 Z982 91),(R u78 Z2371 78),Z3756,(R u91 Z982 91)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z2642,Z4036,(R u32 (R u30 Z1501 30) 32)⟩⟩,⟨⟨(R u65 Z71 65),(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z71 65)⟩,⟨(R u12 Z567 12),Z2204,Z3318,(R u12 Z567 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2413,Z3905,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u36 Z1723 36),(R Z2697 u100 100),Z4086,(R u36 Z1723 36)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u36 Z2017 36),(R u121 Z2977 121),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2275 u76 76) u100 100),Z3501,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z2484,Z3992,(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u36 Z1771 36),(R Z2776 u22 22),Z4115,(R u36 Z1771 36)⟩⟩,⟨⟨(R Z404 u88 88),Z2064,Z3099,(R Z404 u88 88)⟩,⟨Z924,Z2341,Z3644,Z924⟩,⟨(R u92 (R u91 Z1369 91) 92),Z2583,Z4012,(R u92 (R u91 Z1369 91) 92)⟩,⟨(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u63 Z2811 63),Z4133,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1932 101),Z2906,Z4156⟩,⟨(R u78 Z502 78),Z2165,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u78 Z502 78)⟩,⟨(R u92 Z1017 92),(R u78 Z2375 78),Z3817,(R u92 Z1017 92)⟩,⟨(R u30 (R (R Z1525 u14 14) u22 22) 30),Z2646,Z4041,(R u30 (R (R Z1525 u14 14) u22 22) 30)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1972 37),(R u121 Z2933 121),(R u1 Z92 1)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z2217,Z3323,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3911,(R (R Z1128 u88 88) u94 94)⟩,⟨(R u36 Z1728 36),(R u37 (R u21 Z2716 21) 37),Z4090,(R u36 Z1728 36)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u36 Z2029 36),(R u121 Z2981 121),(R (R Z191 u76 76) u100 100)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z2284 37),Z3521,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1235,Z2488,Z3998,Z1235⟩,⟨Z1808,Z2791,Z4119,Z1808⟩⟩,⟨⟨(R u65 Z434 65),Z2086,(R u63 (R u57 Z3117 57) 63),(R u65 Z434 65)⟩,⟨Z930,(R Z2354 u14 14),Z3661,Z930⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2591,Z4020,(R u92 (R u91 Z1375 91) 92)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63),Z4137,(R u37 (R Z1888 u5 5) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u101 Z1894 101),Z2842,Z4143⟩,⟨(R u12 Z462 12),(R u121 Z2106 121),(R Z3155 u127 127),(R u12 Z462 12)⟩,⟨Z946,(R u78 Z2362 78),Z3670,Z946⟩,⟨(R (R u92 (R Z1446 u76 76) 92) u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4026,(R (R u92 (R Z1446 u76 76) 92) u96 96)⟩⟩,⟨⟨(R u1 Z44 1),(R u101 Z1938 101),(R Z2911 u88 88),Z4163⟩,⟨(R u15 (R u12 Z513 12) 15),Z2170,Z3302,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u85 Z1060 85),(R u63 Z2390 63),Z3854,(R u85 Z1060 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2680,Z4046,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1996 101),(R u121 Z2940 121),(R u65 Z130 65)⟩,⟨(R u78 Z706 78),Z2222,Z3415,(R u78 Z706 78)⟩,⟨(R u85 Z1167 85),Z2472,Z3981,(R u85 Z1167 85)⟩,⟨Z1756,(R u101 (R u85 Z2745 85) 101),Z4095,Z1756⟩⟩,⟨⟨Z336,Z2047,(R u121 Z3039 121),Z336⟩,⟨Z898,(R u101 Z2322 101),Z3547,Z898⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4003,(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z1814 u100 100),Z2796,Z4125,(R Z1814 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1905,Z2862,Z4148⟩,⟨(R u12 Z474 12),Z2135,Z3186,(R u12 Z474 12)⟩,⟨(R u91 Z971 91),(R u78 Z2368 78),Z3746,(R u91 Z971 91)⟩,⟨(R u85 Z1490 85),Z2636,Z4030,(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1958,(R u57 Z2926 57),(R u65 Z68 65)⟩,⟨(R u12 Z521 12),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3314 u96 96) u127 127),(R u12 Z521 12)⟩,⟨(R u85 Z1068 85),(R u63 (R u15 Z2401 15) 63),Z3899,(R u85 Z1068 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2688,Z4083,(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u12 Z155 12),Z2009,(R u121 Z2974 121),(R u12 Z155 12)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u143 143),Z2261,Z3495,(R (R (R (R u15 Z748 15) u16 16) u31 31) u143 143)⟩,⟨(R u85 Z1171 85),Z2479,Z3989,(R u85 Z1171 85)⟩,⟨(R Z1761 u100 100),Z2765,Z4099,(R Z1761 u100 100)⟩⟩,⟨⟨Z401,Z2057,(R u92 Z3093 92),Z401⟩,⟨(R Z908 u22 22),Z2332,Z3613,(R Z908 u22 22)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4008,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2802,Z4129,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1910 37),Z2887,Z4152⟩,⟨(R u78 Z491 78),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3208 u94 94),(R u78 Z491 78)⟩,⟨Z989,Z2372,Z3810,Z989⟩,⟨(R u32 (R u30 Z1504 30) 32),Z2643,Z4037,(R u32 (R u30 Z1504 30) 32)⟩⟩,⟨⟨Z88,(R u37 Z1962 37),(R u121 Z2930 121),Z88⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z2205,Z3319,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1108 85),(R (R Z2432 u79 79) u127 127),Z3907,(R u85 Z1108 85)⟩,⟨(R u36 Z1724 36),(R Z2699 u100 100),Z4087,(R u36 Z1724 36)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u36 Z2022 36),(R u121 Z2978 121),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2276,Z3505,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z2485,Z3995,(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u36 Z1773 36),(R Z2777 u22 22),Z4116,(R u36 Z1773 36)⟩⟩,⟨⟨(R Z405 u88 88),(R u57 Z2067 57),Z3105,(R Z405 u88 88)⟩,⟨Z925,Z2343,Z3645,Z925⟩,⟨(R u92 (R u91 Z1370 91) 92),Z2586,Z4013,(R u92 (R u91 Z1370 91) 92)⟩,⟨(R u37 Z1873 37),(R u63 Z2814 63),Z4134,(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1933 101),(R Z2907 u88 88),Z4157⟩,⟨(R u78 Z503 78),Z2166,(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),(R u78 Z503 78)⟩,⟨(R u92 Z1030 92),Z2382,Z3820,(R u92 Z1030 92)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z2674,Z4042,(R (R (R Z1603 u79 79) u96 96) u127 127)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1985 101),(R u121 Z2934 121),(R u1 Z102 1)⟩,⟨(R u78 Z650 78),Z2218,Z3325,(R u78 Z650 78)⟩,⟨Z1129,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3913,Z1129⟩,⟨Z1729,(R u37 (R u21 Z2719 21) 37),Z4091,Z1729⟩⟩,⟨⟨(R u78 Z284 78),(R u36 Z2030 36),(R u121 Z2982 121),(R u78 Z284 78)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z2287 37),Z3522,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u57 Z1245 57),(R u57 Z2490 57),Z3999,(R u57 Z1245 57)⟩,⟨Z1809,Z2792,Z4120,Z1809⟩⟩,⟨⟨(R u65 Z437 65),(R u121 Z2093 121),(R u63 (R u57 Z3118 57) 63),(R u65 Z437 65)⟩,⟨Z931,Z2356,Z3663,Z931⟩,⟨(R u91 Z1393 91),Z2592,Z4021,(R u91 Z1393 91)⟩,⟨(R u101 Z1889 101),(R u63 Z2826 63),Z4138,(R u101 Z1889 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1895 101),Z2851,Z4144⟩,⟨(R u12 Z463 12),(R u121 Z2109 121),Z3158,(R u12 Z463 12)⟩,⟨(R Z957 u27 27),(R u78 Z2365 78),Z3689,(R Z957 u27 27)⟩,⟨Z1447,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4027,Z1447⟩⟩,⟨⟨(R u65 Z64 65),(R u101 Z1939 101),(R u57 Z2923 57),Z4165⟩,⟨(R u12 Z516 12),Z2188,Z3304,(R u12 Z516 12)⟩,⟨(R u85 Z1062 85),(R u15 Z2391 15),Z3866,(R u85 Z1062 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2682,Z4048,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z141,(R u101 Z1997 101),(R u121 Z2941 121),Z141⟩,⟨(R u78 Z719 78),Z2250,Z3417,(R u78 Z719 78)⟩,⟨(R u85 Z1168 85),Z2473,Z3982,(R u85 Z1168 85)⟩,⟨Z1757,(R u101 (R u85 Z2746 85) 101),Z4096,Z1757⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z2051,(R u121 (R u91 Z3040 91) 121),(R (R Z352 u69 69) u79 79)⟩,⟨Z899,Z2325,Z3553,Z899⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4004,(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z1815 u100 100),Z2797,Z4126,(R Z1815 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 Z1906 37),(R u24 Z2863 24),Z4149⟩,⟨(R u12 Z475 12),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3205,(R u12 Z475 12)⟩,⟨Z972,Z2369,Z3747,Z972⟩,⟨(R u85 Z1493 85),Z2639,Z4031,(R u85 Z1493 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u37 Z1959 37),(R u57 Z2927 57),(R u65 Z69 65)⟩,⟨(R u91 Z554 91),Z2198,(R (R Z3315 u96 96) u127 127),(R u91 Z554 91)⟩,⟨(R u85 Z1069 85),(R u63 (R u15 Z2402 15) 63),Z3900,(R u85 Z1069 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2691,Z4084,(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z2011,(R u121 Z2975 121),(R u36 (R u12 Z156 12) 36)⟩,⟨(R u78 Z818 78),(R (R Z2271 u76 76) u100 100),Z3496,(R u78 Z818 78)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z2482,Z3990,(R u32 (R u24 Z1187 24) 32)⟩,⟨(R Z1762 u100 100),Z2767,Z4100,(R Z1762 u100 100)⟩⟩,⟨⟨(R Z402 u88 88),(R Z2058 u100 100),(R u92 Z3096 92),(R Z402 u88 88)⟩,⟨Z920,Z2335,Z3639,Z920⟩,⟨(R u92 Z1328 92),Z2579,Z4009,(R u92 Z1328 92)⟩,⟨(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2803,Z4130,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1911 37),Z2888,Z4154⟩,⟨(R u78 Z492 78),Z2154,(R Z3209 u94 94),(R u78 Z492 78)⟩,⟨(R u24 Z1001 24),(R u78 Z2373 78),Z3811,(R u24 Z1001 24)⟩,⟨(R u30 Z1507 30),Z2644,Z4039,(R u30 Z1507 30)⟩⟩,⟨⟨(R u1 Z90 1),(R u37 Z1969 37),(R u121 Z2931 121),(R u1 Z90 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2207,Z3321,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1109 85),Z2435,Z3908,(R u85 Z1109 85)⟩,⟨(R u36 Z1726 36),Z2700,Z4088,(R u36 Z1726 36)⟩⟩,⟨⟨Z173,(R u36 Z2023 36),(R u121 Z2979 121),Z173⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z2278 37),Z3517,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z2486,Z3996,(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u36 Z1775 36),(R Z2778 u22 22),Z4117,(R u36 Z1775 36)⟩⟩,⟨⟨Z406,(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63),Z406⟩,⟨Z927,Z2346,Z3649,Z927⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2588,Z4014,(R u92 (R u91 Z1372 91) 92)⟩,⟨(R u37 Z1874 37),(R u63 Z2815 63),Z4135,(R u37 Z1874 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1934 101),(R Z2908 u88 88),Z4158⟩,⟨(R u78 Z504 78),Z2167,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),(R u78 Z504 78)⟩,⟨(R Z1038 u88 88),(R u63 Z2385 63),Z3823,(R Z1038 u88 88)⟩,⟨Z1659,Z2675,Z4043,Z1659⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1987 101),(R u121 Z2935 121),(R u1 Z103 1)⟩,⟨(R u78 Z651 78),Z2219,Z3327,(R u78 Z651 78)⟩,⟨(R u24 (R u21 Z1130 21) 24),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3914,(R u24 (R u21 Z1130 21) 24)⟩,⟨Z1732,(R u37 (R u21 Z2720 21) 37),Z4092,Z1732⟩⟩,⟨⟨(R u78 Z287 78),Z2035,(R u121 Z3027 121),(R u78 Z287 78)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z2304 101),Z3524,(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1256 u27 27),(R u121 Z2516 121),Z4000,(R Z1256 u27 27)⟩,⟨Z1810,Z2793,Z4121,Z1810⟩⟩,⟨⟨(R u65 Z450 65),(R u121 Z2096 121),(R u121 Z3137 121),(R u65 Z450 65)⟩,⟨Z932,Z2358,Z3665,Z932⟩,⟨(R u92 (R u91 Z1422 91) 92),Z2594,Z4023,(R u92 (R u91 Z1422 91) 92)⟩,⟨(R u101 Z1890 101),Z2829,Z4139,(R u101 Z1890 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
