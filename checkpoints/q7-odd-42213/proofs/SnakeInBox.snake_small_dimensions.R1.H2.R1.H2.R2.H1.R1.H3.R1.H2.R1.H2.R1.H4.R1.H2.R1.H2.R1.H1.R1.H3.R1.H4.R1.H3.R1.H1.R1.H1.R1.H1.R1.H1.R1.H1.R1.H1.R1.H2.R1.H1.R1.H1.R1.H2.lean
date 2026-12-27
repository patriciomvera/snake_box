import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2751765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 125908377182341) (lf 1603340847750348836)) (node (node (lf 84122371432583) (lf 98966515908636) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 5436448781) (lf 130857723101360)) (node (node (lf 99516071190675) (lf 11274838056) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571348) (lf 8043744303020015894674) (lf 3547567)) (node (node (lf 7969822186296669536392) (lf 123158724870216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021045) (lf 16980336853) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 113812943986823) (lf 127008828350631)) (node (node (lf 42333143965709) (lf 1335326) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 6375989319) (lf 137454121795762)) (node (node (lf 17044108140563) (lf 109963242962996) (lf 17044108140563) (lf 17044108140563)) (lf 105015642841255) (lf 1540282755446358086) (lf 3277079)) (node (node (lf 10551960982613777399830) (lf 139652204838996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8523341871) (lf 53332690034775) (lf 3342661))) (node (node (node (lf 1543577607) (lf 116557896908816) (lf 1543577607) (lf 1543577607)) (lf 792726454291169416) (lf 12101424440460528091144) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 17046683678) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702697) (lf 53331750412361) (lf 9372081034554964132026)) (node (node (lf 84022336846697872777953286) (lf 123157516910646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614280857) (lf 136903762043093) (lf 3490079)) (node (node (lf 1466531) (lf 126459138850916) (lf 1466531) (lf 1466531)) (lf 175926021685296) (lf 123710025162959) (lf 3391821))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 745551) (lf 13503584176538449985582)) (node (node (lf 29139004465171) (lf 15033172003) (lf 29139004465171) (lf 29139004465171)) (lf 12550856883) (lf 14027399313) (lf 140203706269886)) (node (node (lf 1261021641035644936) (lf 15301640259) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685107355) (lf 136904298930329) (lf 3260715)) (node (node (lf 125906229469349) (lf 17047576702) (lf 125906229469349) (lf 125906229469349)) (lf 55531042054213) (lf 123710025179345) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 1630279) (lf 129757741858980)) (node (node (lf 110512261111943) (lf 109961632350236) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 12249124497688531337228) (lf 1007699)) (node (node (lf 117110136283283) (lf 117659019165736) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 186922681647124) (lf 3178765)) (node (node (lf 32437673631771) (lf 15772221512) (lf 32437673631771) (lf 32437673631771)) (lf 139100905971869) (lf 16980386005) (lf 3391803))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 1333088032240467976) (lf 127008023109831) (lf 127008761233574)) (node (node (lf 112711552868493) (lf 548894) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 7449731087) (lf 16711876792)) (node (node (lf 30238650343447) (lf 125356405981236) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552530070) (lf 12617996332616565440534) (lf 3424537)) (node (node (lf 123705863938201) (lf 14362173526) (lf 123705863938201) (lf 123705863938201)) (lf 34638307647519) (lf 69825498701911) (lf 3342663))) (node (node (node (lf 2617434119) (lf 15771762704) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 114912455614661) (lf 15906676909)) (node (node (lf 1812111379) (lf 12080930868) (lf 1812111379) (lf 1812111379)) (lf 11879653521) (lf 53331750363153) (lf 2089087)) (node (node (lf 118207768879251) (lf 15772074038) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424628641944) (lf 123709622509721) (lf 3211559)) (node (node (lf 55528357437477) (lf 16913301604) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 140202699579599) (lf 3424597))) (node (node (node (lf 40134925950983) (lf 123155503644696) (lf 40134925950983) (lf 40134925950983)) (lf 4094042157) (lf 1679555) (lf 17114718415)) (node (node (lf 29139004497941) (lf 15435874339) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 5839167571) (lf 3195139)) (node (node (lf 153933305774088) (lf 876611) (lf 153933305774088) (lf 153933305774088)) (lf 12550824091) (lf 1794139) (lf 3178801)) (node (lf 6641602578041397330052) (lf 46734412128261) (lf 1013431976446263456) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 47833655336967) (lf 1892455)) (node (node (lf 110511187370117) (lf 125354795368476) (lf 110511187370117) (lf 110511187370117)) (lf 4228243495) (lf 1679557) (lf 679987)) (node (node (lf 117108257235077) (lf 11275165736) (lf 117108257235077) (lf 117108257235077)) (lf 1396149973036711958) (lf 14564368595) (lf 3244303)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 16980385949) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 7896134315035445444742) (lf 893035)) (node (node (lf 9961593105863934074886) (lf 14362001438) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1450033) (lf 14966972615) (lf 8523833403)) (node (node (lf 47832447000599) (lf 16644472884) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974313) (lf 119311441649815) (lf 3244315)) (node (node (lf 123156108116120) (lf 139652339056726) (lf 123156108116120) (lf 123156108116120)) (lf 140200551866551) (lf 69825498701855) (lf 3457353))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 119311039013061) (lf 139104127590605)) (node (node (lf 14161191059) (lf 1335363) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 15101206735) (lf 1720444884831944766)) (node (node (lf 118209782145171) (lf 13422362691) (lf 118209782145171) (lf 118209782145171)) (lf 4094124083) (lf 123709622493385) (lf 3408169)) (node (node (lf 55528894341157) (lf 16644882534) (lf 55528894341157) (lf 55528894341157)) (lf 811075) (lf 193520556818512) (lf 3359063))) (node (node (node (lf 40134925950981) (lf 15771828248) (lf 40134925950981) (lf 40134925950981)) (lf 7315234853) (lf 1794255) (lf 140203773452463)) (node (node (lf 46732801155093) (lf 2031651) (lf 46732801155093) (lf 46732801155093)) (lf 11363464594523139899412) (lf 5839151123) (lf 3293443)) (node (node (lf 101715631349911) (lf 2031683) (lf 101715631349911) (lf 101715631349911)) (lf 4094124085) (lf 2056411) (lf 3375413)) (node (lf 56628003282983) (lf 97926681115943859833552900) (lf 15504023779) (lf 3375461)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 98531217785703672605851654) (lf 13208364209366475784230)) (node (node (lf 110512261243017) (lf 16644276252) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 5436465223) (lf 2056371)) (node (node (lf 117110136283269) (lf 139649252048936) (lf 117110136283269) (lf 117110136283269)) (lf 105015777091763) (lf 14295802005) (lf 3522835)) (node (node (lf 12684894365) (lf 14227955796) (lf 12684894365) (lf 12684894365)) (lf 4228309039) (lf 16980222109) (lf 3506497))) (node (node (node (lf 11074183301) (lf 98965710602256) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 40136939708425) (lf 1941739)) (node (node (lf 26939175854089) (lf 876574) (lf 26939175854089) (lf 26939175854089)) (lf 3288703017) (lf 14966972559) (lf 16980598971)) (node (node (lf 30238650327047) (lf 13087719478) (lf 30238650327047) (lf 30238650327047)) (lf 136901614297257) (lf 999917878962077846) (lf 3440925)) (node (node (lf 417827) (lf 15772418144) (lf 417827) (lf 417827)) (lf 139650796044462) (lf 52232641437727) (lf 3195211))) (node (node (node (lf 11208417415) (lf 92369177608216) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 972888033719779464) (lf 1957999)) (node (node (lf 1220629) (lf 14227767331) (lf 1220629) (lf 1220629)) (lf 92484965266054652776169490) (lf 14027432137) (lf 140203773386943)) (node (node (lf 963870385950048390) (lf 14362001475) (lf 963870385950048390) (lf 963870385950048390)) (lf 8254906427) (lf 119311307448473) (lf 3522857)) (node (node (lf 88255274414894044026257412) (lf 2031851) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1859779) (lf 193520556818512) (lf 3490135))) (node (node (node (lf 40134926082057) (lf 10469228572) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 1053962173398220994) (lf 16040730801)) (node (node (lf 46732801122309) (lf 17046683683) (lf 46732801122309) (lf 46732801122309)) (lf 103916265447589) (lf 14295916691) (lf 3449251)) (node (node (lf 119309428007049) (lf 17046683715) (lf 119309428007049) (lf 119309428007049)) (lf 4094009373) (lf 14698569883) (lf 3506485)) (node (lf 56628540203047) (lf 117111478853765) (lf 1603340847750594628) (lf 3539301))))) (node (node (node (node (node (lf 155655) (lf 3506535) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 7822338331541218279556) (lf 125909316706469)) (node (node (lf 110510650499207) (lf 100066027552796) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 7315497029) (lf 15973613744)) (node (node (lf 117108257235091) (lf 13087604776) (lf 117108257235091) (lf 117108257235091)) (lf 828761849185206420) (lf 1744981) (lf 3383707)) (node (node (lf 7969822190145161576584) (lf 125357748158536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021021) (lf 14698586269) (lf 3473719))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 9887797121270329483268) (lf 11274616862) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 7449731143) (lf 2040024)) (node (node (lf 30238247673875) (lf 116560312827956) (lf 30238247673875) (lf 30238247673875)) (lf 105015642841239) (lf 1540282755446358038) (lf 3326231)) (node (node (lf 10551960982613777399822) (lf 123159664394326) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8523341855) (lf 69825498701915) (lf 3211591))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (lf 828755251310133384) (lf 1477220814650114056) (lf 1639370194860736556)) (node (node (lf 7674638256168252850312) (lf 11274616867) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702673) (lf 53331750395977) (lf 16980598973)) (node (node (lf 84023517438318590189256710) (lf 125356540198966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614182553) (lf 119311441764505) (lf 3522847)) (node (node (lf 1859747) (lf 15301697636) (lf 1859747) (lf 1859747)) (lf 21475344444) (lf 140202833862871) (lf 3342673))) (node (node (node (lf 22541129293831) (lf 109961363914776) (lf 22541129293831) (lf 22541129293831)) (lf 1053944579064430754) (lf 876623) (lf 17114718439)) (node (node (lf 46731190509587) (lf 15033720928) (lf 46731190509587) (lf 46731190509587)) (lf 12282388627) (lf 15101206673) (lf 1148555359906676926)) (node (node (lf 153933305790484) (lf 15302418532) (lf 153933305790484) (lf 153933305790484)) (lf 16845873339) (lf 136903761928345) (lf 3309867)) (node (node (lf 125905424130181) (lf 2064632) (lf 125905424130181) (lf 125905424130181)) (lf 46734143692805) (lf 15101272273) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 47834058006599) (lf 125909249589412)) (node (node (lf 84122371432581) (lf 116558702215196) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 14027432133) (lf 1007667)) (node (node (lf 86321931657349) (lf 123156577386536) (lf 86321931657349) (lf 86321931657349)) (lf 30239992635415) (lf 1531270608053633044) (lf 3244301)) (node (node (lf 50029859676187) (lf 16644636744) (lf 50029859676187) (lf 50029859676187)) (lf 139100905906333) (lf 15101239453) (lf 3244349))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (lf 1333091880732508168) (lf 118211393151111) (lf 130857387475110)) (node (node (lf 918828892453707908) (lf 1597470) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 14027448519) (lf 16711876792)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 828762948696850582) (lf 119311441748167) (lf 3473689)) (node (node (lf 123705863938193) (lf 15772336214) (lf 123705863938193) (lf 123705863938193)) (lf 69823216672815) (lf 53332690001951) (lf 3375433))) (node (node (node (lf 4764917767) (lf 16644177936) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 119310502125765) (lf 16980484301)) (node (node (lf 5570224147) (lf 12214255651) (lf 5570224147) (lf 5570224147)) (lf 797232803100295312) (lf 12396576851988690042896) (lf 69826438225983)) (node (node (lf 100615582834823) (lf 16644489270) (lf 100615582834823) (lf 100615582834823)) (lf 1116994424494424216) (lf 136903762043081) (lf 3227943)) (node (node (lf 29139809902597) (lf 139653278580836) (lf 29139809902597) (lf 29139809902597)) (lf 565315) (lf 1008928926708973774) (lf 3473749))) (node (node (node (lf 22541129293829) (lf 125354526933016) (lf 22541129293829) (lf 22541129293829)) (lf 3288702989) (lf 1794253) (lf 17114718383)) (node (node (lf 46731190542357) (lf 15436374118) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136125476) (lf 6107603027) (lf 3227907)) (node (node (lf 88520954929301) (lf 1925187) (lf 88520954929301) (lf 88520954929301)) (lf 16845856923) (lf 12765696389844703002650) (lf 3211569)) (node (lf 8412490009117514285188) (lf 55531042021381) (lf 1859683) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 56629748359175) (lf 61029808136231)) (node (node (lf 110512261111941) (lf 126454307012636) (lf 110512261111941) (lf 110512261111941)) (lf 3154436111) (lf 15906480325) (lf 1666398938913718322)) (node (node (lf 117110136316053) (lf 15771959336) (lf 117110136316053) (lf 117110136316053)) (lf 1396146124410372118) (lf 14564368581) (lf 3293455)) (node (node (lf 33537051025429) (lf 123159530176596) (lf 33537051025429) (lf 33537051025429)) (lf 4228341815) (lf 16980287693) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (lf 101716705222823) (lf 8486430125394151096454) (lf 909419)) (node (node (lf 113809185431687) (lf 15033171998) (lf 113809185431687) (lf 113809185431687)) (lf 3288719401) (lf 16040714439) (lf 8255135803)) (node (node (lf 30238650327059) (lf 16912908340) (lf 30238650327059) (lf 30238650327059)) (lf 101717107974297) (lf 999917878962176198) (lf 3277083)) (node (node (lf 123156108116112) (lf 125359358771296) (lf 123156108116112) (lf 123156108116112)) (lf 140200551833775) (lf 69825364451415) (lf 3490121))) (node (node (node (lf 13355786375) (lf 10200793112) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 972891882211819716) (lf 139104127590573)) (node (node (lf 14161207443) (lf 1597603) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 123709085573265) (lf 14093884496544365527102)) (node (node (lf 118209782145159) (lf 13423370312) (lf 118209782145159) (lf 118209782145159)) (lf 4094124059) (lf 136904298930389) (lf 3424553)) (node (node (lf 55528894275589) (lf 16913317990) (lf 55528894275589) (lf 55528894275589)) (lf 1614019) (lf 193520556818512) (lf 3408215))) (node (node (node (lf 22541666230281) (lf 16644243480) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 1925327) (lf 131407143362735)) (node (node (lf 29139004465157) (lf 2031779) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 6107586579) (lf 3326211)) (node (node (lf 119307817394327) (lf 2031811) (lf 119307817394327) (lf 119307817394327)) (lf 4094124061) (lf 1794203) (lf 3391797)) (node (lf 30239321546759) (lf 117111747322053) (lf 8634112179769926238370) (lf 3391845)))) (node (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 98531217821735768159698950) (lf 1612345298024710182)) (node (node (lf 6198790635083801870468) (lf 16912711708) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468943) (lf 6376005711) (lf 1859795)) (node (node (lf 6641530511650192507012) (lf 100067638165556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107957927) (lf 972894631594852500) (lf 3178773)) (node (node (lf 34636696870935) (lf 15772319828) (lf 34636696870935) (lf 34636696870935)) (lf 4228309023) (lf 1008926177527169180) (lf 3522881))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (lf 101716168319113) (lf 44535120453641) (lf 1958123)) (node (node (lf 10035389090457605750792) (lf 1925150) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 26941055115281) (lf 16040714383) (lf 17114816731)) (node (node (lf 47830836371463) (lf 109963377180726) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297241) (lf 999917328870719638) (lf 3490077)) (node (node (lf 811043) (lf 16644833376) (lf 811043) (lf 811043)) (lf 139650796011694) (lf 69825364418591) (lf 3244363))) (node (node (node (lf 13355901063) (lf 98966247473176) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 972891882211819656) (lf 69826438291535)) (node (node (lf 15944596496403) (lf 14228414548) (lf 15944596496403) (lf 15944596496403)) (lf 12282405043) (lf 15101206733) (lf 140204511707358)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665754) (lf 136903762026649) (lf 3162411)) (node (node (lf 99517413531813) (lf 2064491) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 23623114832) (lf 3539287))) (node (node (node (lf 79790579942186610048679940) (lf 10469269532) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 1679437) (lf 15973843152)) (node (node (lf 83417800140907063963435012) (lf 17046986878) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101716973625493) (lf 14698602707) (lf 3457285)) (node (node (lf 6789122479188201341064) (lf 17047249022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661785629) (lf 15101288661) (lf 3522869)) (node (lf 56628540137479) (lf 125907571875973) (lf 1603340847750594596) (lf 3359079))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 8412634141899923931268) (lf 130307497435301)) (node (node (lf 92919001325703) (lf 10469531676) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 5167947789) (lf 15839396016)) (node (node (lf 99516339626131) (lf 109962437656616) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 186922681647172) (lf 3178761)) (node (node (lf 7969822190145161560200) (lf 126457259802696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996946589) (lf 16980336797) (lf 3506487))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (lf 10920688686960707141640) (lf 118210990497927) (lf 130857387704518)) (node (node (lf 9887797121271134814221) (lf 12080021534) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12819226791) (lf 5302181903) (lf 2039992)) (node (node (lf 47830433718291) (lf 117659824472116) (lf 47830433718291) (lf 47830433718291)) (lf 105015642742935) (lf 1540278906820018198) (lf 3375385)) (node (node (lf 10551960982613777367054) (lf 125358687682646) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 69823216705591) (lf 53332690034719) (lf 3227975))) (node (node (node (lf 2617368583) (lf 123154966773776) (lf 2617368583) (lf 2617368583)) (lf 828759099802173576) (lf 1477224663142154248) (lf 16980484325)) (node (node (lf 7674638256168252833928) (lf 11275624488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 44535388905489) (lf 16980484285)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 833265998702641304) (lf 123709622509769) (lf 3178789)) (node (node (lf 1351717) (lf 15772450916) (lf 1351717) (lf 1351717)) (lf 21475344432) (lf 140202833862863) (lf 3375445))) (node (node (node (lf 22541666164743) (lf 116558433779736) (lf 22541666164743) (lf 22541666164743)) (lf 1417261) (lf 12175328519692063703106) (lf 16040911055)) (node (node (lf 46732801122323) (lf 15301640227) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 8265082710607389065360) (lf 3162371)) (node (node (lf 1261021641035644936) (lf 15435874371) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819325083) (lf 9150593986187843240136) (lf 3326251)) (node (node (lf 125906229502117) (lf 17047683198) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715013) (lf 15101272225) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 56630151028807) (lf 1062975421309026468)) (node (node (lf 110510650499205) (lf 117658213859356) (lf 110510650499205) (lf 110510650499205)) (lf 3288719375) (lf 1712333) (lf 811091)) (node (node (lf 99516339658901) (lf 125355600674856) (lf 99516339658901) (lf 99516339658901)) (lf 34638307581975) (lf 1531270608053633044) (lf 3326221)) (node (node (lf 10404369013426366930962) (lf 16913072200) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 851282596235411612) (lf 16980385997) (lf 3277117))) (node (node (node (lf 78582687194285503361908741) (lf 3383707) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1333091880732491784) (lf 127007486173319) (lf 1071983720075411622)) (node (node (lf 1171471) (lf 13422362654) (lf 1171471) (lf 1171471)) (lf 16040583343) (lf 14966989007) (lf 2056315)) (node (node (lf 30238247673863) (lf 12080472116) (lf 30238247673863) (lf 30238247673863)) (lf 855785096552431766) (lf 122610110881991) (lf 3490073)) (node (node (lf 123705863905425) (lf 16644751446) (lf 123705863905425) (lf 123705863905425)) (lf 69823216672799) (lf 69825498701903) (lf 3408201))) (node (node (node (lf 4765048839) (lf 16912613392) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 119311039013063) (lf 16980484269)) (node (node (lf 82814444134824463330082835) (lf 12215148598) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 123709085573321) (lf 1720444884832075870)) (node (node (lf 118207768879239) (lf 16912924726) (lf 118207768879239) (lf 118207768879239)) (lf 1531963) (lf 119311441666201) (lf 3309863)) (node (node (lf 55528894308389) (lf 15435915366) (lf 55528894308389) (lf 55528894308389)) (lf 581699) (lf 1144037465621479630) (lf 3490133))) (node (node (node (lf 22541666164741) (lf 126454038577176) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 1925325) (lf 16040714415)) (node (node (lf 29138736029701) (lf 1335403) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136125460) (lf 5704933395) (lf 3252619)) (node (node (lf 119307280507029) (lf 1597547) (lf 119307280507029) (lf 119307280507029)) (lf 9224227824150620029082) (lf 1827035) (lf 3244337)) (node (lf 1368103) (lf 97926090784102505085681668) (lf 6913040483) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 8486322024707362447522) (lf 56630687948871) (lf 1612349146651181126)) (node (node (lf 92919001391241) (lf 10469859356) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 1941709) (lf 2056419)) (node (node (lf 99516339626117) (lf 16644374568) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036613654) (lf 14564368533) (lf 3408145)) (node (node (lf 1279055281468424212) (lf 125358553464916) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 4228341791) (lf 14295867549) (lf 3440961))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (lf 101716168335497) (lf 8486466157489704943750) (lf 876643)) (node (node (lf 95667176464518) (lf 15301640222) (lf 95667176464518) (lf 95667176464518)) (lf 26941189333009) (lf 13893165199) (lf 17114833147)) (node (node (lf 47830836371475) (lf 139650057355316) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297269) (lf 999917878962176150) (lf 3375389)) (node (node (lf 303139) (lf 126458870415456) (lf 303139) (lf 303139)) (lf 105015844192430) (lf 52232909938719) (lf 3539273))) (node (node (node (lf 11208351879) (lf 10200834072) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 7969930299079227113608) (lf 130307497500845)) (node (node (lf 14161240211) (lf 13422362659) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 14027448465) (lf 1720444884026638398)) (node (node (lf 819738705199775878) (lf 14227767363) (lf 819738705199775878) (lf 819738705199775878)) (lf 8254890043) (lf 123709622493337) (lf 3457321)) (node (node (lf 88253503491431971867082756) (lf 139653412798566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1630403) (lf 23623114846) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 16912678936) (lf 40133852274697) (lf 40133852274697)) (lf 7315234829) (lf 1794243) (lf 140203773255855)) (node (node (lf 46731190509573) (lf 2064419) (lf 46731190509573) (lf 46731190509573)) (lf 103916265447603) (lf 14430150867) (lf 3350935)) (node (node (lf 101715631349909) (lf 2064451) (lf 101715631349909) (lf 101715631349909)) (lf 4094074925) (lf 14967070931) (lf 3424565)) (node (lf 56628540153895) (lf 125907840344261) (lf 1876069) (lf 3457381)))) (node (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (lf 26940786663461) (lf 118211393167559) (lf 1612349146650951718)) (node (node (lf 15944059559941) (lf 139648446742556) (lf 15944059559941) (lf 15944059559941)) (lf 91277957943850287122137102) (lf 7449747535) (lf 1859763)) (node (node (lf 7822122132367603810436) (lf 12080144436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015777091751) (lf 1761367) (lf 3277077)) (node (node (lf 52228882915351) (lf 16644735060) (lf 52228882915351) (lf 52228882915351)) (lf 8523341879) (lf 1135030266031079580) (lf 3547567))) (node (node (node (lf 13221798021) (lf 9664225296) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 44535120437257) (lf 1925347)) (node (node (lf 6493974569610265067656) (lf 2031646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288670225) (lf 8781650092566125265038) (lf 17114816699)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (lf 101716973658265) (lf 123709622509781) (lf 3522845)) (node (node (lf 1351843) (lf 16913268832) (lf 1351843) (lf 1351843)) (lf 4228358193) (lf 123710025195735) (lf 3293515))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 972891882211803272) (lf 69826438291503)) (node (node (lf 29138736029715) (lf 14362001443) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 14027432081) (lf 140204511707326)) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (lf 12819341499) (lf 136904298930377) (lf 3195179)) (node (node (lf 125905692598437) (lf 2064619) (lf 125905692598437) (lf 125905692598437)) (lf 46734412161093) (lf 15101321433) (lf 3359067))) (node (node (node (lf 79791760533807327459983364) (lf 10940022812) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 5436448837) (lf 15973843120)) (node (node (lf 83418980840616371454885892) (lf 98967321215016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103915996881045) (lf 14430134419) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 116561655005256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11658617006051033448476) (lf 16980386011) (lf 3359031)) (node (lf 88858040197222780681601030) (lf 125908377247941) (lf 1603336999258325028) (lf 3408231))))) (node (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 8412670172895966150788) (lf 129757741859012)) (node (node (lf 110511187370119) (lf 13087506460) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 7315496973) (lf 1007715)) (node (node (lf 117108525670547) (lf 116559507521576) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163456660) (lf 1531270608053633044) (lf 3211529)) (node (node (lf 17044376608787) (lf 13422649416) (lf 17044376608787) (lf 17044376608787)) (lf 139100905971885) (lf 15101239501) (lf 3522871))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 1333091880732508196) (lf 127007083520135) (lf 130857387704486)) (node (node (lf 95118293082253) (lf 12214255646) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 7449862223) (lf 16711876792)) (node (node (lf 17044108140551) (lf 123157382692916) (lf 17044108140551) (lf 17044108140551)) (lf 855785096552530086) (lf 1540282755446259734) (lf 3408153)) (node (node (lf 88521223381137) (lf 126458199326806) (lf 88521223381137) (lf 88521223381137)) (lf 69823216705567) (lf 53332690001999) (lf 3293511))) (node (node (node (lf 4764852231) (lf 125353990062096) (lf 4764852231) (lf 4764852231)) (lf 828759099802157192) (lf 1477224663142137864) (lf 15906676941)) (node (node (lf 1543675923) (lf 12080021539) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 53331750395921) (lf 139105000063164)) (node (node (lf 100615582834835) (lf 12214689846) (lf 100615582834835) (lf 100615582834835)) (lf 1116994424628740264) (lf 136904298930391) (lf 3309861)) (node (node (lf 29140078370853) (lf 16644866148) (lf 29140078370853) (lf 29140078370853)) (lf 21475328048) (lf 140202699612375) (lf 3391829))) (node (node (node (lf 40133852209159) (lf 117657945423896) (lf 40133852209159) (lf 40133852209159)) (lf 3288703013) (lf 1695949) (lf 16040911023)) (node (node (lf 15944596496389) (lf 15302156388) (lf 15944596496389) (lf 15944596496389)) (lf 33538661720085) (lf 1728595) (lf 3187075)) (node (node (lf 153933305790472) (lf 15436636262) (lf 153933305790472) (lf 153933305790472)) (lf 16845889723) (lf 8265118743802991411352) (lf 3457327)) (node (node (lf 125906229436549) (lf 17047715966) (lf 125906229436549) (lf 125906229436549)) (lf 55531042086981) (lf 15101206689) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 56630687899719) (lf 129757741613220)) (node (node (lf 92919001325701) (lf 123155772080156) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 15906513101) (lf 811059)) (node (node (lf 99516071190661) (lf 126455112319016) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036711974) (lf 186922681532436) (lf 3211535)) (node (node (lf 119859250954395) (lf 139651399532616) (lf 119859250954395) (lf 119859250954395)) (lf 1135011022429847708) (lf 15101173917) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 101716168335525) (lf 127008023044231) (lf 1925227)) (node (node (lf 25840603766799) (lf 14227767326) (lf 25840603766799) (lf 25840603766799)) (lf 16040452239) (lf 16040730831) (lf 8523833435)) (node (node (lf 47830433718279) (lf 15772057652) (lf 47830433718279) (lf 47830433718279)) (lf 855784546461073558) (lf 122610110881943) (lf 3522841)) (node (node (lf 88521156264080) (lf 16913186902) (lf 88521156264080) (lf 88521156264080)) (lf 69823216607263) (lf 53332689936415) (lf 3424585))) (node (node (node (lf 10134560903) (lf 139647641436176) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 119310502125705) (lf 15906480301)) (node (node (lf 10134659219) (lf 548899) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 14027448521) (lf 1720444884832075838)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (lf 4228358203) (lf 136903762043033) (lf 3375401)) (node (node (lf 55528088969221) (lf 15772467302) (lf 55528088969221) (lf 55528088969221)) (lf 680003) (lf 1843297) (lf 3539285))) (node (node (node (lf 40133852209157) (lf 10201423896) (lf 40133852209157) (lf 40133852209157)) (lf 4094009381) (lf 1695939) (lf 140203773452495)) (node (node (lf 46730922074117) (lf 1925283) (lf 46730922074117) (lf 46730922074117)) (lf 1387137825643986964) (lf 6107619411) (lf 3260675)) (node (node (lf 88520954929289) (lf 1925315) (lf 88520954929289) (lf 88520954929289)) (lf 1548349) (lf 1794259) (lf 3277107)) (node (lf 30239724216359) (lf 97926681079912863791333380) (lf 106993846205060452603936802) (lf 3342691)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 56630687883271) (lf 1612349146651181094)) (node (node (lf 110511187435657) (lf 15771861020) (lf 110511187435657) (lf 110511187435657)) (lf 4228243471) (lf 1695823) (lf 2056403)) (node (node (lf 117110136348821) (lf 16912810024) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 119311307415701) (lf 3457297)) (node (node (lf 1279055281468375052) (lf 126458065109076) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 8523341883) (lf 16980287645) (lf 3473729))) (node (node (node (lf 13221601413) (lf 83572547584016) (lf 13221601413) (lf 13221601413)) (lf 101716705222821) (lf 1646665) (lf 1007723)) (node (node (lf 113261375774854) (lf 15435874334) (lf 113261375774854) (lf 113261375774854)) (lf 3288719377) (lf 16040845519) (lf 16980599003)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 101717107875993) (lf 972895731106496662) (lf 3391773)) (node (node (lf 319523) (lf 15033262176) (lf 319523) (lf 319523)) (lf 139650796044470) (lf 69825364418639) (lf 3162443))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 936859236700815496) (lf 9298226494919463764140)) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 123709085556937) (lf 14093884496544365527102)) (node (node (lf 963853893275631750) (lf 14228676692) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228341811) (lf 136903762026697) (lf 3506473)) (node (node (lf 88255274378863047984037892) (lf 2031723) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1728707) (lf 193520556818512) (lf 3473751))) (node (node (node (lf 40134926016521) (lf 139648178307096) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 1925339) (lf 9372022478413690945710)) (node (node (lf 46732801187861) (lf 2064547) (lf 46732801187861) (lf 46732801187861)) (lf 101716973740197) (lf 14698586323) (lf 3416479)) (node (node (lf 119309428072601) (lf 2064579) (lf 119309428072601) (lf 119309428072601)) (lf 4094074909) (lf 14967070875) (lf 3473717)) (node (lf 56627600613383) (lf 125908377215173) (lf 55531981545509) (lf 3506533)))) (node (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 127007486189767) (lf 13208364209366475784230)) (node (node (lf 24740957921293) (lf 286750) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 5436465167) (lf 1728691)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 52232641372183) (lf 3211543)) (node (node (lf 52231030431759) (lf 16913170516) (lf 52231030431759) (lf 52231030431759)) (lf 4228243487) (lf 1826911) (lf 3178821))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (lf 828759099802173604) (lf 1477224663142154308) (lf 2056427)) (node (node (lf 7674566190327676371080) (lf 2064414) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215841098488869093392) (lf 1712209) (lf 16846119099)) (node (node (lf 47832446984199) (lf 117659958689846) (lf 47832446984199) (lf 47832446984199)) (lf 136901614280873) (lf 119311441764553) (lf 3359007)) (node (node (lf 1368227) (lf 139653010145376) (lf 1368227) (lf 1368227)) (lf 175926021685296) (lf 140202833862875) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 10201096216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 647245) (lf 13503516619794991923246)) (node (node (lf 46730922074131) (lf 14362632278) (lf 46730922074131) (lf 46730922074131)) (lf 12148170899) (lf 15101206729) (lf 140204511576254)) (node (node (lf 1261021641035644936) (lf 15033983072) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685107379) (lf 123709622395033) (lf 3244331)) (node (node (lf 99517145063557) (lf 17046683755) (lf 99517145063557) (lf 99517145063557)) (lf 55530505183301) (lf 15101321377) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 92369446043676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611185293) (lf 7315529805) (lf 130857723101360)) (node (node (lf 86321931657363) (lf 100066832859176) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571364) (lf 14698569875) (lf 3514795)) (node (node (lf 7969822190145161576596) (lf 117661166649416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399665309) (lf 15101288605) (lf 3408183)) (node (lf 88859811084653856798556166) (lf 125907840311429) (lf 13134568224772871192612) (lf 3424615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14824f4c40f0a41 0x22624f5c4150b4e 0x208c3f249ed8b2e 0x27c62ea89ef8e52) (w 0xc1a4f9c2db0651 0x148a4fac11503be 0x1a2436849f789d2 0x27ee41487f293f3)) (q (w 0x1c9438187d10a4d 0x16ac4ffc16713fb 0x280e2d585269403 0xb3c502c0f105d9) (w 0x282641687d0940f 0x1a3c1894a0b8f56 0x1bfc40087850c36 0x149c3eb87d90dfa))) (q (q (w 0x1df2506c40f03ea 0x28463928a0f905a 0x284e16781630622 0x1b40024a1581e2) (w 0x7bc1874a1780ca 0x1d7c0eb824f0756 0x1bac37386ed0e8a 0x189a0ebc0050dca)) (q (w 0x4c40b14a198d3a 0x2ac05980c09437 0x1a5c36d40ab88f2 0x287650487248167) (w 0x1d40b38a1f8a46 0x1b4434583109443 0x1bfc41887851447 0x28963ea87d90df2)))) (q (q (q (w 0xc42513c6910a45 0x1422514c13d059e 0x20b44154a2b89d2 0x13a409e8524945b) (w 0x16ec5128522945f 0x14e2518c4e9027a 0x146a519c5c1083a 0xbb251ac11907f2)) (q (w 0x28de348837701d2 0x862501c12b1405 0x24a251cc2a5063a 0x265251dc9330c8a) (w 0x248a51ec99f0c8a 0x28fe49889210aae 0x29062ad856312f9 0x29044c585591339))) (q (q (w 0x218c2ab88649483 0x2602521ca4110e6 0x262a522c5630ac2 0x291e52289bb0abe) (w 0x21cc431855d10d1 0x20a439b4a49948e 0x292e41687c48e6f 0x293e2838a4d8fa2)) (q (w 0x1ce2528c4e90a42 0xba40cb87751046 0x294e414879285d3 0x119438788270f71) (w 0x295e41687e094ab 0x296e2ec8a599056 0x206e381881b0d25 0x297619e83411229))))) (q (q (q (q (w 0x1dd252fc6a31375 0x109402f47759046 0x200440c87d680bf 0x298e507877094c3) (w 0x1f1a532c68d0bf9 0x29a63f18a679052 0x141e27485d30a0e 0x1f42535c6450c0d)) (q (w 0x1fac3f44a5794ae 0x1dca537c79914db 0x29c61df8a5394a6 0x14da539c7e30bad) (w 0x208c3e44a758846 0x65c28687398e72 0x1f2634486cc8a1b 0x29de2878a690ba5))) (q (q (w 0x297447e83431261 0x29e635a86c694bb 0x76c0f089c504c5 0x109429c4a7b837a) (w 0x29fe1ce86d094fb 0x116a540c82d0f21 0x1c7c0a04a8389be 0x2a1650787908283)) (q (w 0xbca543c3c5061e 0x1dd61df87950eea 0x24c238fc71f0285 0xc3a544c9210ac6) (w 0xc3a149c2970526 0xb3c17742978efa 0x24c4089899c9517 0x2a3e34c86c6951b)))) (q (q (q (w 0x1cea548ca850789 0x1f7c3de473b8dfe 0x2a4e12784650ec6 0xc0254ac66b04c5) (w 0x2a660848a9785be 0x6254dc1090031 0x19ac33e4a9d884a 0x1bd43b24a9f8c8a)) (q (w 0x27e42904765849e 0x2a8e104832c9543 0xf12552c68f0bf9 0x165423c4aa78722) (w 0x29bc1e24aa98b06 0x116a556c5d91557 0x1c8a557c4590916 0x9dc13147238dea))) (q (q (w 0x2ace41487729563 0x25ce47989730031 0x2ad619b83431295 0x1f3455bc7eb0ef1) (w 0x142c55dc2ef1573 0x26b255fc2cf157b 0x25fa560c54d0ac6 0x2b0e560898b0a9e)) (q (w 0x2b163fa88190f95 0x176a563c5fd0a16 0xe241804ac994d2 0x2b361d882629597) (w 0xf1a567ca811055 0x2b242874ad194a6 0x2b563f587cc95a7 0x2a7256bc33f0d49)))))) (q (q (q (q (q (w 0x6a44594a9d87aa 0x29f62de8a7c95b3 0x1fc456dc82d0ff5 0x2b7e35786d095bb) (w 0xcaa570c6450cf5 0x2b7430d4ae38d3e 0x2b962c2847895bb 0x93a573c6910a15)) (q (w 0x124c33d47638ec6 0x15b4248847895d3 0x1934162868495d7 0x2bbe4fc852295db) (w 0x22ae45088ab0031 0x62565c2db1595 0x25ec4a7814b028e 0x2bce54283c295e3))) (q (q (w 0x2bd6381877d0625 0xc1254dc1191535 0x12341c7845d0062 0x11e400c83f30b26) (w 0x2bde34f84f709f2 0x11e416f85710d41 0x146c1fc83f30032 0x19fa1f9ca9b15ee)) (q (w 0x25c0be4af78cae 0x2bae575851a95f3 0x2bee43283411245 0x2bf642d833510b9) (w 0x2bf419d83411235 0x2bfe1ce830e95fb 0xc3a580c7910785 0x1d42581c39d15e6)))) (q (q (q (w 0x612582c7731052 0x208c3ca4b078216 0xfdc3054b098ea6 0x2c3635f86a09617) (w 0xfca587c4d908b9 0x84c128825b1552 0x2c462ab86a287e7 0x6fc19f833507e5)) (q (w 0xbb21f9c5570d52 0x1adc43a4b138d22 0x2c5e2d58852962b 0x2a8258cc5a90ba9) (w 0x1be437f88310fb2 0x16a418787810f0a 0x208c3ea46f9873a 0x29fc29088310fab))) (q (q (w 0x16a437c868b0d22 0x2a861d183c48df3 0xe8c4294b1b90a6 0x1f44415852113f2) (w 0xac458d87910e06 0x1eba58dc5a90d06 0x2c763f287af9046 0x2c862ec8b1f888a)) (q (w 0xa9410982330d05 0x2c6c43b86e1063a 0x1ad436d4b1b837e 0x20c441187809647) (w 0x2c96368830f0f03 0x20da593c13d10a5 0x20843754b2980ee 0x2cb6002875f1657))))) (q (q (q (q (w 0x1d4a597c38704c5 0xe0459747539046 0x1459587ba965f 0xd9c3604b2b88ca) (w 0x2cc617186a10652 0x12ac2588b1b0d49 0x150443383d50862 0x1743118b110d46)) (q (w 0xb3c1754b1b8812 0x2cd616d83029667 0x1eb259bc5a90a41 0x2a1a59cc7c71052) (w 0x1c0c14b4a87873a 0x2cee2d88852852f 0xf8443586510c0d 0xe741e24b3d87b6))) (q (q (w 0x2d06347830e967f 0x98a5a1c2cf061d 0x2b925a2c3830716 0xa9c05b4ae58b32) (w 0x2d260e685fc968f 0x17645a5ca590da1 0x1bca5a6c3a30b62 0xb7c06b46f38dea)) (q (w 0x1c2441287b68deb 0x364569470988ca 0x141434685f8969f 0x1fce37b87c70fe6) (w 0xb843504b518f5a 0x2d563f587d896a7 0x1f842ea4b578f0a 0x2a5e0828a9696b3)))) (q (q (q (w 0x98a5adc1cd044d 0x4545654b5d85c2 0x1f443818b5896bf 0x2d0a5b1c52116c3) (w 0x182c4354b65873a 0x2da6346850a96cf 0x14225b5c6b70d41 0x21c45724b6d81ee)) (q (w 0x1a8c2b3841f10ea 0x214428e85cf07aa 0x1f4438187c516da 0x13a420485a90a42) (w 0x2bf25b7cb1b10ca 0x10245b786a50df2 0x2cec5924b6f83da 0x1adc35082cd16e3))) (q (q (w 0x2dc61ce8b7096e7 0x1c0c4158b3b0da1 0x2dc434885050f8a 0x21c45b98479167a) (w 0xf845b34b3b873a 0x1c0c3e2850507b6 0xc3c350877d05ee 0x2cec344868b0d5a)) (q (w 0x2bf443a83d5073a 0x219431081ed10b6 0x108c43184291636 0x2dbc43386a30a56) (w 0x2b944284b3b8d4a 0x2cf6438837710ea 0xf5416781ed1606 0x2cec5b788670852))))))) (q (q (q (q (q (q (w 0x2c5423c4b6790ee 0x21c4341867d091e 0x98c35c8874962b 0x176c25f867b04f6) (w 0xf1c3cc86ff0fd2 0x21c43118b150562 0x10a459d820f167a 0xc6c35083d5037e)) (q (w 0x219c351852b0d4a 0x2d9c42e862116de 0x113434147e990ee 0x2d0a59dc431162b) (w 0x14843ec86ff0f0a 0x29bc1e14b3d8722 0x216a5b7c5d516cf 0x84c2748b3d067e))) (q (q (w 0x167c152886710ba 0x1b6c36e852d063a 0x102435a86a30d4a 0x21d402e81ed037e) (w 0x188c58d88650fd2 0x2c6e34885048fd3 0x1a8a59eca690ba9 0x13a42904b718a5a)) (q (w 0x294e52983c296e7 0x193c23c4b7585da 0xf54341867d0956 0x1a0c13d867a8c9f) (w 0x2de65b08a0296ef 0x1b6a5bdcb710dc1 0x15043514b7d96e2 0x29e05380c096ff)))) (q (q (q (w 0x195a5c0cb570a4d 0x84a5c1c67b16ee 0x98a5c2c29f0466 0x2d5c1894b878d7a) (w 0x4c416785271713 0x1a0a5c6c5a91717 0x2e462188b8f8956 0xa7c5c9c3d5162a)) (q (w 0x2e5602e81bf0426 0x1eca500c12b1401 0x2e663ab8b978fd6 0x5a4397c7010e5d) (w 0x2e761f085049737 0x125cfc0eb1101 0x11025d0c6ed0dd6 0x5a2220c50f1672))) (q (q (w 0x2e9637b8ba38e4e 0x13a42848a4d166d 0x2ea6272867a974f 0x5a25d5c6910a11) (w 0x12fc33d4bad93e2 0x2ec603c8168975f 0x2cda5d9c4bf0d05 0x59a5dac5a916c2)) (q (w 0x122c2014bb780e6 0x13ec5864bb9807a 0x191c1318479161b 0x110a5ddc6390c92) (w 0xf844944bbd80f2 0x1d9440b4bbf9242 0x250c1f0893a9783 0x2f1625f867e9787))))) (q (q (q (q (w 0x2f1e43f80791111 0x6fc1078b5d0651 0x24141f0890c9793 0x2eea5e5cbc30416) (w 0x6fc1078bc90642 0x2cc2190c6390c92 0x64201846b08da 0xc843038609007a)) (q (w 0x2cc616d82fe8643 0x1e1a3acc7010eb1 0xb7c00c4bc98e02 0x98a4fac30113ea) (w 0x3c45454bcd840e 0x1dee380877a9517 0x2f3e1f583e31305 0x5a2596cb2d049d))) (q (q (w 0xcd459a4bd181d6 0x2f5658e85da97a7 0x11923afc75f049d 0xdfc13147bb8f76) (w 0xcfc4fa837f870a 0x176c58e843e93eb 0x2b4a5ecc3e117af 0x272449983e101e2)) (q (w 0x2df635a8b7c97b7 0x2f6a5eec98f131a 0x2b5c1198b7d1766 0x2dec18e82a50426) (w 0x2f6e02e81bf0d4a 0x98c10986b916a5 0x1a0c5bb829f0466 0x2f6425f8bdf837e)))) (q (q (q (w 0x272c35186a50a56 0x2f745ed89e713c2 0xed25ecc05d0812 0x188c5ec4bdb84aa) (w 0x18225ecc4230c42 0x8bc23c82630caa 0x1b6c10986bb0d7a 0x2dec29682a5063a)) (q (w 0x6fc1ea86a30d4a 0x188c4ee89e700ba 0x18225eec4290c42 0x20a43934be18c8a) (w 0x2ee430347738ee6 0x27845f08bdf0c8a 0x1a8c3528b7d0a56 0x1741ea8bd917ba))) (q (q (w 0x108c28186210c46 0x2f664fd87ac9773 0x1d425eec0eb1111 0xe41804be393f6) (w 0x2f9e2d888a297cb 0xbba5f4c27d0601 0xeb450a4beb81e2 0x2ecc2ed4bed8252)) (q (w 0x1e443f083c50562 0xb3c57f877d0e06 0x19145e54bb3873a 0x2f7c33e84bf15a6) (w 0x1a8c352852b0466 0x7b40788bb31292 0x2ee4105821b00ba 0x188c31087e90846)))))) (q (q (q (q (q (w 0x19145df8ad29767 0x220433e84bf01d6 0x2b94295823317be 0x2ecc49786a30d4a) (w 0x1884311805d07aa 0x2b5c3f484290846 0x2f2e40c87b09767 0x3c45cf4bef8e56)) (q (w 0x2ce659c850a973f 0x20ac57f868b14fd 0x17643f087030efa 0x1bdc3e3850e97e3) (w 0x2fd619a8b3097e7 0x176a5fbc7950789 0x27ca5fcc16913de 0x194c3044bfb866a))) (q (q (w 0x2ffe094831497fb 0x1e1c2ed87010fd9 0x1a84380c2cd15fe 0x192c3c3c4790d6e) (w 0x84c49d829f0cfa 0x2f7c25f81ed037e 0x11e2600c9890d4a 0xc6c35086b7091a)) (q (w 0x1a942958bdf1802 0x1741ea89890d46 0x10a421186210c46 0x1742468bde9803) (w 0x18fc601c6b708f2 0x1a941ea831b0d42 0x301621486210c46 0x3014603c52b0d45)))) (q (q (q (w 0x220c0758440980b 0x23fa220c7011786 0x2b9422080790e02 0x191423c86b70d42) (w 0x2f7c33e84bf0c96 0x188c0f6840907aa 0xa7c12e84290846 0x1a9402e81bf0426)) (q (w 0x2ee45d98c01180a 0x1b42220c6210fd2 0x28440b347018d16 0x1102600c3151767) (w 0x299c3934441980e 0x1df45ff88be980b 0x1b9c3728004980f 0x1b9e03c82288dcb))) (q (q (w 0x12fc5f885b1117d 0x1e441e282b10d06 0x1c0c6034c09873a 0x7b44a6839d1812) (w 0x2ef2603cbb90c46 0x2eec3034c098812 0x30241ed83e11392 0x5a439586fd0f62)) (q (w 0xcd418d893301e2 0x2eee03c81bf07aa 0x24ca190c1bf0641 0x36407881c517a6) (w 0x1cac3ab81690452 0x1ec43d986fd0dfe 0xc844e483e1177a 0x2eec35485310a56))))) (q (q (q (q (w 0x82c107891700f2 0x7b420483d5180e 0x10a4281862100ba 0x108c4c68bb90d92) (w 0x1bf61d68bfe8643 0xc863f484410641 0x110637b87c70a11 0x22fa37bc72502cd)) (q (w 0x1bfc3c283150736 0x253409885250fb2 0x1bfe27481ed0812 0x1bfc3d8c3350d49) (w 0x1bfe19089af0fd2 0x2a2c2928a090ee1 0x1d523d9c4e90262 0x2eee3958bb99032))) (q (q (w 0x2cdc2cf86e113cd 0x301e31184090a42 0x1c940b1812b117d 0xc7460387d10e06) (w 0x13a420487b3129a 0x287429247b381e2 0x301e27481311436 0x1c0c3e88a03117d)) (q (w 0x182c1ed850b0f8a 0x82c48b81cd1392 0x18842048c07129a 0x1ecc0e280f109d2) (w 0xc844d786ff1266 0x149237fc6a50fd2 0x4c416787b39712 0x302e08f85269813)))) (q (q (q (w 0x22925bccb791149 0x1dec5f54c0d8b56 0x47c1c88bfa981f 0x2e1e31f8b869823) (w 0x304e2848c0502c5 0x30560da81b917d5 0x27d60df89f50425 0x1460bc12d02cd)) (q (w 0x1bae37686eb142e 0x1e54376c8230e51 0x285e1d188a48e53 0x1b7260cc39b0629) (w 0x4a44584c1b8d6a 0x2cf45b64c1d8262 0x2e160df8b84967b 0x192c5ef856f08f1))) (q (q (w 0x1741ea867b0c72 0x113435286210c46 0x1bfc3518567083e 0xc862e785030642) (w 0x229a37fc59f0ba9 0x155c2184c1f8256 0x308e1ea89911843 0x19f432584bf0f0d)) (q (w 0x14ac4d0893d0d06 0xf545c78c2316fe 0x1884311805d03da 0x2e523c3c6a30642) (w 0x83c60d87870a3a 0x974152829f040e 0x2f023c3c6a30c46 0x1b4414c865f072e)))))))) (q (q (q (q (q (q (q (w 0x2e4c3514b8f8d9a 0x188c02e8b958a3a 0x5a43b982ee9783 0x309e0378168984b) (w 0xf1a288c51117bd 0x1442381c7030f22 0x10c423985118956 0x14742e783d50ace)) (q (w 0x2a043e84c2980ba 0x2cdc615c3c71503 0x2f7c44584e706ee 0x28fc4cd89a115ca) (w 0x10dc20f8557089a 0x188420483d51852 0x306c19a86a30642 0x6fc3c38213063a))) (q (q (w 0xac431186a500ba 0x8cc5ca4bc19782 0x1a94311805d1782 0x108c2ab8990972b) (w 0x2c0c1bb888a9783 0x248c1678ae51342 0x2dfc5be899b127a 0xcfc1198b930852)) (q (w 0x1740f683d50416 0x1a9435183210c46 0x14ac60186a095cb 0xf544cd85670852) (w 0xc6c31086230b9e 0xc6e02e81bf0426 0x150461189ab0a21 0x2e545e08ae50636)))) (q (q (q (w 0x1884311805d0f0e 0xc6e35286a30642 0x2cdc2938c1113f1 0x14462d487d11056) (w 0x1741ea841f07e5 0x155c35443f38c42 0x11cc4fa859c8f0f 0x155c218846708e2)) (q (w 0x81c19f86a90a82 0x6fc02e8a9b0416 0x1a4418949f587aa 0x27d448b4ae58a4a) (w 0x1b025bec5cf0636 0x11c418d86230dc2 0x1741ea84310962 0x2e56200860a8d83))) (q (q (w 0x13e45e0c01915ee 0xbd417c86c10d42 0xc6c0df86210c46 0xa7c152825b04a2) (w 0xf5421884ab08ce 0xbd602e825d07e6 0x2bda360c2df1781 0x2f0600c8af783ce)) (q (w 0x2b925efc6910a49 0x1a92572c77d0fa2 0x2aa41c742f585ea 0xc6c1ea82f50852) (w 0xbd612e825b04a2 0x15c435082df02a9 0x146c29a849108f2 0x10a42a084f515d6))))) (q (q (q (q (w 0x6fc02e8a9b0c42 0x2aa612e820f07aa 0x2bae02e86231725 0xc0418382df1781) (w 0x1b0617b86c09727 0x13e428d86050cfd 0xc1457b801903d6 0x188c5c98aeb0d82)) (q (w 0x27d40df8a9b0c42 0xa7c12885cf0636 0x10c4255846705ea 0x9741f983d51552) (w 0x1ca40b342f580ba 0xfce4bf8079078e 0xf1c03c8b090449 0x1c0c2884605931e))) (q (q (w 0x19fc15883f30c0a 0x47c00c81e70cae 0x1b8c3508bfb09f2 0x12c4131836306ba) (w 0x10c423384730956 0x9f42a0855706de 0x2f4c3548301038a 0xbd4109833505b6)) (q (w 0xf5454d89f516fa 0x7b40df85cf0812 0x1fa4310862300ba 0xc6c190899f0636) (w 0xfce09488ae85eb 0xc86190831b133d 0x8a2288c0ed02d1 0x2e344a64605839a)))) (q (q (q (w 0x2adc1764621935e 0x22fa360c1630e5a 0x295c2ec47038b56 0x2fbc0b349f58a4e) (w 0x2aa609588ac9537 0x1e455bca01117d 0x2bde03c887e95d7 0x2df645680791145)) (q (w 0x24625c6c0790c09 0x1a825c9c9090b52 0x18125e0c4f905c6 0x2fbe03c8bbd1732) (w 0x226c03a80a71099 0x1dc411a8a3702ce 0x20b413182130e4a 0x1b8457286bd054a))) (q (q (w 0x279c0988c090db6 0x7b4310894d170a 0x245a053c9af037e 0x2634053833915d6) (w 0x107c3528933135e 0x12c425584b50852 0x188c02e840908e6 0x29e17a831b0fd2)) (q (w 0xf543518b7f1841 0xbd65cd87ec846b 0x8d218dc5d501b2 0x29e02e8321014e) (w 0x1802190ca6f0bb5 0x1aa2310c7eb0fee 0x2b9619d87e98a9e 0x29c575c33b0d49)))))) (q (q (q (q (q (w 0x300e2ad86a89737 0xcec608c5630d51 0x308e416874e9843 0x153c351477d8efa) (w 0x1a92616c0a71853 0x30c60538c2f8686 0x30c4109829f0d05 0x12ac5cd8623037e)) (q (w 0x1741ea8c2d0862 0x30b61d68a309737 0x2e6c618c5630d45 0x4f445f40a7814e) (w 0x13a45648b6c9737 0x30ce1cd8b429593 0x149a529ca5305d5 0x1b425b0c5ab16c2))) (q (q (w 0x158c2184c358746 0x30e61a18c02986f 0xda61b583690d41 0x14921b5c2bd078d) (w 0x1aa218bc31716ae 0xd043544c3b8676 0x30fe13e838e987b 0x1a8a620c0d30a01)) (q (w 0x30dc3514c438ab6 0xf545bd86e10962 0x31162b086a2986f 0xd0c1094c47937e) (w 0x30dc15286a50676 0x30de02e81bf188e 0x1b842588b3b0d45 0x6fc10982a516f6)))) (q (q (q (w 0x2cee02e8b8507aa 0x2e1a604c4e91811 0x193e31f86bb0c9e 0x298c1764c47837e) (w 0xf1454283149893 0x31362ae86a29897 0x311c36d84b10862 0x188c5c28b3b040e)) (q (w 0x249a627c05d07aa 0x21a44a089a31716 0x311c36d859f189e 0x1745c2840903da) (w 0x29c59d820715ae 0x28440b14c478c46 0x264c09480f1062a 0x170c4598941124e))) (q (q (w 0x313c32786da989f 0xe445bf81bf03da 0x151c351464f96f6 0x193c628c869189f) (w 0x2cec56b8207188e 0x29c311805d170a 0x10c42268b768c9f 0x1b845c384b10d46)) (q (w 0x83c18e8b7b0dba 0x1741ea81bf0c9e 0x2682327c6a50c46 0x151c2a989b11812) (w 0x2e4259dc4090d46 0x84c351829f0a8e 0x6fc59d893515ae 0x26fc4a78c4d07aa))))) (q (q (q (q (w 0x193c0f6805d10ee 0x2cee31180a7186e 0x1f1a5bdc3e117dd 0x19144f34b91974a) (w 0x1cac0b44ba58cf6 0x272a3aac7551032 0x263c2558b7b174a 0x154c2ae84311342)) (q (w 0x1ec449a86a30a8e 0x26fc59d820b1232 0x7b461b864f10ee 0x188c02e83d50812) (w 0x124c304464f814e 0x158461e4b3b8c16 0x8ac5cc844296f7 0x301a5ccc07907c2))) (q (q (w 0x1d641134ba581d6 0x302627a851a97df 0x30d261bc82d0fe1 0x1a3c2fd4c358b76) (w 0x123c33e4c4785de 0x15043544c538d06 0x4a45d98bfe98ab 0x159a62bc39d1767)) (q (w 0x8aa62cc429083e 0x1a1c36b4c5b80f2 0x31043504c5d8c2a 0x18fc23b863d12de) (w 0x54008815688ef 0x103c2dd852692df 0x149434686149883 0x3186075888298bf)))) (q (q (q (w 0x1a9a631c0cf0239 0x1a743064c658a8e 0x1a6413b82fe98cf 0x2a4a13dc27b0d8e) (w 0x20aa634c1890316 0x30140b04c37986e 0x31b6411883098d7 0xee2637c5530d4d)) (q (w 0x18a2638c25104aa 0x1c0ab4c738be2 0x2f945fa41578012 0x16f42994be585b6) (w 0x13f429b4c7589f6 0x5444b94c7782a2 0x27dc526850898f3 0x1e4039883e98f7))) (q (q (w 0x5863978160907f 0xbfa63ec55d0d51 0x31fe12a82dd03d6 0xcaa640c8290ff9) (w 0x110a641c05b00ba 0x19745494c8597b2 0x1a3430d4c878cb6 0x322e50584429913)) (q (w 0x1492646c5f10c4d 0x13a42078a2b149a 0x6140188302991f 0x200c30d4c91821e) (w 0xc5c3ec868f0fd6 0x62c2b547d98a4a 0x32563f587f69927 0x1b1a64bcac50bf1))))))) (q (q (q (q (q (q (w 0x20b439a4c998c82 0x62c64981950fba 0x31b43ff473589de 0x20ae525882a98db) (w 0x1f1a400c8191001 0x2efc28547c79902 0x17a2525c43709d2 0x1fea640c4d10b82)) (q (w 0x24458347fb9846 0x308e204862c960f 0xcaa310c6210f99 0x1fd23e6c1ed023e) (w 0xd7461f47f59032 0xc9a61fc3030602 0x19143634c93841e 0x2ac61508ab09937))) (q (q (w 0x1b7264ec1130a35 0x323c4c54c9f8d2a 0x328e34e82fe9943 0x3272652c69d0605) (w 0x1bcc0024ca789ea 0x65c04f8c688de7 0x103c3ec409f832a 0x26c44c784e91953)) (q (w 0xee2655c94f1342 0xecc5664cad86ba 0x32be0f38302959b 0x1f4441687c50a09) (w 0x1f4627483e10a46 0x1b74658c2a9064d 0xcaa659c6b50766 0x32d616d89f3054a)))) (q (q (q (w 0x98a65bcacf0da9 0x185a65cc6b9196a 0x32d46564cbb8bda 0x2fa41814cbd93e6) (w 0x2ce659c844297d3 0x27ca3cdc79d0f35 0x17b430d4cbf959a 0x32f41804cc1881e)) (q (w 0x32cc5974cc385b6 0xfdc0f54cc585b6 0x1cb2663c3030a36 0x1c08e4c95992a) (w 0x1641934cc9801e 0x1ffe41187fe9997 0x208e32383f50c0d 0x31ea666c5f10c49))) (q (q (w 0x19643164c7b89d2 0x3346019851a999f 0x14123a1c79d0e85 0x109c54146218c42) (w 0x1b7c3358b8699a7 0x1a543064cd58dc2 0x26341f089c899af 0xb6c16f815899b3)) (q (w 0xd413f81ea82b3 0x15602a8b4684ff 0x85213fc1bd04fd 0x18ec33b4215837e) (w 0x10d61ea84348cef 0x17ca219c3d50865 0xf5421845f387b2 0x14061eb85008863))))) (q (q (q (q (w 0x100a203c3d3080d 0xf4c202440387a6 0x28ce2a28a32880b 0x862109c1bf0425) (w 0x6fc10b4219837e 0x195e31c8656842f 0x7a20f5c1bd03d5 0x6fc51c41e9837a)) (q (w 0x2d1e2a18ca69473 0x190a558c1bd1561 0x6dc0fe46438c62 0x8060db820083fb) (w 0xb620ffc1b703fd 0xf2c1f842d98372 0xfbe1e583ee87e3 0x106220dc3cd0835))) (q (q (w 0x6d40ea4419879a 0x1986319866083ab 0x197a1f6c3cb07d9 0x18d42f7465f8c66) (w 0x7660da81d88bdf 0x2f92578c8fb15e1 0xce43544be5866a 0x336e2a586a8994f)) (q (w 0x3062620c12b1881 0xe1c13d4cdd827a 0x31fe12f8c7e84f7 0x321a39ac5b50e69) (w 0x4c0554c878c66 0x75e0da81d68157 0x12378c6f10009 0x1bbc00246e98dd2)))) (q (q (q (w 0xb637d802c800b 0x93a066c7190199 0x1d7412746ef8eb6 0x93e3b0824e8df7) (w 0xb6214ec7670539 0x1e241ad42d98ede 0x1c663db846486b7 0x11923adc7b908c9)) (q (w 0x1efc232475d8f7a 0x12263e0848888cb 0x17ba2b5c7dd0ad5 0x207434945ef8fde) (w 0x1a4e40f86928ec3 0x15aa39fc82d0e7d 0x20a41ad456b905a 0x1226414848886b7))) (q (q (w 0x1c5a3b0c8290ec1 0x206401647179032 0xa7640c829c805b 0x1d02396c7eb0e59) (w 0x1e7439e47418fd6 0x3363ce80cc8e7b 0x1c62377c8250ddd 0x209c3744719904a)) (q (w 0x1bee41386fa8dd3 0x1d2a3adc8270eb5 0x20843d2474b9042 0x1640980048ecf) (w 0x1c4a127c813049d 0x1f7c3d347138fbe 0x1bc63ef86f08edf 0x1c323aec7df0eb9)))))) (q (q (q (q (q (w 0x11bc00c470d8f1e 0xf5e1eb801888df 0x621e9c3d30031 0xf2400c478992da) (w 0xf561ea80188793 0x621ecc3d90031 0x11d400c446988d2 0x1e3e481801888eb)) (q (w 0x623cec9630031 0x255c00c47a592a6 0x1ede4bb80188f4f 0x623dcc97b0031) (w 0x24e400c47bd92b6 0x1f064b380188f7f 0x623eec8610031 0x247c00c47df92be))) (q (q (w 0x6644380188fd7 0x11e200bc01708f1 0x3423c47ef91a6 0x4e0098478801b) (w 0x17ca23cc8ef0fdd 0x23b43c445f38386 0xf2646883c88f13 0x17ba1ecc1c307b1)) (q (w 0x23143c745ef8376 0x1e76473879c8f1f 0x1e9a3d2c8d70f49 0x23dc3db47a791b6) (w 0x1ee647d87b88f6f 0x1efa3dec8df0f79 0x23ac3e047bf919a 0x1f7642b87dc8f83)))) (q (q (q (w 0x1faa3efc8e30fbd 0x21f400c47eb9192 0x2ae00380aa8033 0x18023f7c1cd188d) (w 0x2a941754813839a 0x21c6694819839a 0xb4c1688b2c903b 0x20861fb845c903f)) (q (w 0xc40f5482589be 0x2062413c30317d2 0x25ca40ccab313f6 0x27640068013002e) (w 0x137c1fd845c9053 0x52c0a38972905b 0xe6c09e831090c3 0x23461058628910f))) (q (q (w 0x20d4469cbc90621 0x2fa41c7830091db 0xc0a35ec6990d7a 0xca2477c1e105be) (w 0x103c4954903959a 0x198c33e491f9242 0x1b7c15683b49273 0x2e824a9c6b51646)) (q (w 0x148c29384f10822 0x272c1f0898e92af 0xe8c1cd894e92b7 0x258e167888692bf) (w 0x259e16d81df0605 0x25b6456839b1275 0x90c19383b11561 0x82c3318a19048a))))) (q (q (q (q (w 0xb3c6248a2892ef 0x1fd42fd497b8736 0x2b441754aa58eee 0x311e3588a7e9563) (w 0x2f2624c36f078d 0xbfa155c2a10556 0x31fc16e8cdf8072 0xfb63cf83ec98ff)) (q (w 0x338627684eb1655 0x2b4a671c0eb0a1d 0x30142874ce581d6 0x3ac674c16919cf) (w 0x2f565ea844699d7 0x1a3418381c50bf9 0x27ec287850501b2 0x2b9c1764ced94ce))) (q (q (w 0x2cb2677cab314ce 0x1b7a678c1f103ee 0x7b41134cf38d6a 0x31fc1804cf5838a) (w 0x48c5d04cf785ba 0x2b7e2d18ade99f3 0x5a267dc6970a6d 0x7d465d4cfd81ce)) (q (w 0x16962d285d499ff 0xc3c0e782d51659 0x6d41134d018452 0x143904d03836e) (w 0x4b43794145828a 0x5a40b380ef01be 0x48c06f81629a0b 0x1b403286f29a0f)))) (q (q (q (w 0x342e6838d051a13 0x2b7c686ca590ba9 0x48c1884d0f8b46 0x7bc3b286f305aa) (w 0x8ac0e781c903e6 0xb5c1884d11845a 0x344268ac1231a27 0x1752684cd151a12)) (q (w 0x17dc3b04d118b46 0x59c116822b0616 0x37c09081628617 0x28b44fc85089a2f) (w 0x17543f187e114ce 0x346e2e388289a33 0x347660d8cf3096e 0x142468fc6910621))) (q (q (w 0x1c9c3928a67141e 0xc12690c12902c6 0x22f2691c0d9038a 0xe8c45e4d258736) (w 0x34a62d888bc9a4f 0x93e1be824f0f19 0x186a38ec0050e39 0x34ae2f6878d83ea)) (q (w 0x3422696c42108a9 0x288a684cbc90eb2 0x14cc29b859f023e 0x34c624888289a5f) (w 0x34ce53c84951a39 0x29e424a85811051 0x34de69383c49a6b 0x17643f6879b1541))))))))) (q (q (q (q (q (q (q (q (w 0x36c3784d398b62 0x34f63cd83c69a77 0x111a69fc68b061d 0x1ee26a0c07907c2) (w 0x350e4f0800d0026 0xb21d3c3a70da1 0x73c03680ef07d6 0x1940938166805b)) (q (w 0x33e60968cf89a8b 0xc426a3c07902cd 0x28b45114d498252 0x1fb43f08bc91a97) (w 0x31e60a98c789a9b 0x353e145828f0d9d 0x35461e783cb0a09 0xc1c18282db0691))) (q (q (w 0x59c02482289aa7 0x35563ac872f00ca 0x355e38c88070c85 0x3566318826d08fe) (w 0x355a6adc4eb1739 0x35761368d578c62 0xa2c1448d3f1a9d 0x1da637787689abf)) (q (w 0x2c8a6b0c26d0c85 0x25144a78d638cc6 0xf341e58bbc9acb 0x35a631a85fa9acf) (w 0x6fc31d82a9165d 0xa2c14483149ad7 0x6dc0da82289adb 0x3f638e80fc9adf)))) (q (q (q (w 0x253238ec1c51aa5 0x12c30d4d659aca 0xa3c1448cba9ae3 0x1b407781689ae7) (w 0x143c1f38ce09aeb 0x18526bbcd510a12 0x1bca253c4a1094e 0x73c0b48167018e)) (q (w 0x1246b842238446 0x35e601485fc9ae3 0x35823b6cba10ed9 0x198c3414d7b88fe) (w 0x35fe2f685f89afb 0x1ba26c0c18d0345 0x360e6a281670242 0x3400980170f7d))) (q (q (w 0x35843b2880c9b0b 0x18cc3664d878c62 0x1ac43684d898c6e 0xa340d24d8b872e) (w 0x108c3124d8d8516 0x36462f68d709b1f 0xe541e183530345 0xd4e6a28ba10ebe)) (q (w 0x5126c9c36f0785 0x12743664d9586a6 0x35a26cbc5ad0bb2 0x127c2ec4d698c62) (w 0x366e01e83d29b33 0x111a6c0c28d1b01 0x4a445a4d9d8992 0x355469181689b3f))))) (q (q (q (q (w 0x305a691c72f00ca 0x9c1144c1780ca 0x37c0658508804f 0x5c009879c8197) (w 0x198c3714da1801a 0x13d429f8a749b47 0x369e39681629b4b 0x8b26d4cbb90455)) (q (w 0x18aa5ddc1691776 0x1a1c6cb4dab8cc6 0x8b406c871c9b5b 0x6f46cd471d82d2) (w 0x1cbc3ac871c9b37 0x197a38ec21b02b6 0xe7c1e24daf9022 0x18c431a85f89b63))) (q (q (w 0x36ce35886ce8c63 0x2c8a6dac1290625 0x193453c4db78cd2 0x98a6ddc3871b73) (w 0x5c1ea4dbd99ee 0x351468b8b2a9b7f 0x197a595cd750b4a 0x19043424dc1902e)) (q (w 0x37164f781669b87 0x1d8a6e3c66b165d 0x189a6e4c2b30572 0x1ef26e5c667041e) (w 0x26ac00b800d0026 0x176458e84469b9b 0x1e4451686d0963b 0xf14584822a9b9f)))) (q (q (q (w 0x374e0f783991ba3 0x14d26eacd2913c9 0x2fa46634dd798f2 0x331e51a82df0212) (w 0x376621281530a6d 0x146c2bb841d1a61 0x54408480d718ee 0xb6c6eb8dd912e6)) (q (w 0x1b7a63bc4f5146a 0x34c635a8dbb159a 0x1c726ebc79b0785 0x176a38ec79b1892) (w 0x34c46ea4b1f963e 0x278c4ec88f30b3e 0x371c6994c499296 0x23cc6dd8acd1836))) (q (q (w 0xf0a698c9e313b2 0x12940584d339b9e 0x12c3748d950e1e 0x1e6c5ea8b1f07ca) (w 0x59c0b480c70e86 0x1e42ea87ed0e5e 0x362e6c58a929b2b 0x83c2fb861b13a1)) (q (w 0x348c0258b2f0886 0xcbc0a281ed1aaa 0x23c447983910746 0x252c16d897113b2) (w 0x59c0b480c7023e 0x15aa2fbc0790e5e 0x17dc4fc83c30326 0x28b456d879b01ce)))))) (q (q (q (q (q (w 0x1abc03c872f02d2 0x17de27585048ad7 0x22642cb8d5b1339 0x13042618d8b0ad6) (w 0xaf415982b91b2a 0x1c745338a2d0f5e 0x1fb43f187e10fca 0x312469889e50baa)) (q (w 0x25c44eb88f11296 0x1e44e389e3135a 0x2cbc6de456b9316 0x192c24686809893) (w 0x171c2e482a11052 0x31243358b230dba 0x276447986b51b76 0x1e541e14c4993c6))) (q (q (w 0x34543754d238dda 0xf7c5e4872f0f76 0x176c5ea87ed07ca 0x39c37846eb80f2) (w 0x29fc358824f1b92 0x305c0b482b30572 0x1c7451683c31a2a 0x1f843cd8bc90e5e)) (q (w 0xe7469485d50fda 0xc241a48c4913ca 0x56c4c580790ad6 0x275c478821b05ca) (w 0x31222b5c9ad12e2 0x5a238ecd310692 0x14fc63b4c498e52 0x93c35886d298ef)))) (q (q (q (w 0x345c1a983c30952 0x1d0c397879b0746 0xacc3f08a2d0fda 0x23c417288bd0572) (w 0x34dc254c97113ae 0x31dc4ce87ed0f36 0x28b436a46d380da 0x32de65b83c49a63)) (q (w 0x58c1d184ed0289 0x1fb43978d190a12 0x35562ea87e314ce 0x356e2cc85851051) (w 0xae405883531179 0x2e8438889d70566 0x1b4c69b88f112e2 0x1d0c6aa80df01d6))) (q (q (w 0x17543f6879b0e5e 0x23c4036806500e6 0x1c744f28d2912e2 0x31dc4ce815b0436) (w 0x1b4e4d6856b1296 0x1fb4254872f1ae9 0x35d468b83528953 0x20d43cd872f0e86)) (q (w 0x127c45e83a30daa 0xae425485d9093a 0x25c44eb88f10566 0x7b40e48224893f) (w 0xe8408f832f049e 0xf1c0b38391072e 0x1e6c3978759078a 0x5a4075849f0953))))) (q (q (q (q (w 0xb942ea87ed0e5e 0x267416d89d711e2 0x1c3c058449f98ee 0x22f46a28d8306a6) (w 0x12a415e82b30572 0x5a46ba80cb01d6 0x1cbc3a18a6702ce 0x17543f687e30f36)) (q (w 0x31dc4ce86d3093e 0xb944a582db1a52 0x271c4b889d711e2 0x86c4d6871d13ca) (w 0x34ba1a9c56b02b6 0x1fb43f08bc9145a 0x28d44b984250baa 0x86c27a853f198e))) (q (q (w 0x93a24fc39d11e6 0x29fc15982b90d62 0x1e6c51683c50786 0x34643f687e101d6) (w 0x34a424f899d0baa 0xd4c184839d0692 0x275c47882e50ad6 0x86c4d6871d13ca)) (q (w 0x1d040d2435382b6 0x12a65078d4a893f 0x8aa2b5c3c50f22 0x2f8c11446d38ff6) (w 0x1c3e2f681f50bfa 0x33fc3b38c170835 0x1b2c3dd872f15b6 0x1bac1ef87ed0fc2)))) (q (q (q (w 0x1e458f8bd50bb6 0x8a2365c5a30b5a 0x205432f46eb83ea 0x1a2c05886d70e26) (w 0xc4402281f503de 0x283c51681a50dfa 0x4a40b387250e7e 0x128c30d4045875a)) (q (w 0x1c460fa85ed19fe 0xb5416b83a91659 0xea60948db5062a 0x724113826d0bf5) (w 0x2f243ac89fb0752 0x116a1d4c8050ffa 0x1364414471d8846 0x12442024b1f899e))) (q (q (w 0x2408484058a36 0x34be35c86c698ef 0x14cc02d8c7702a9 0x34de27a85410a6a) (w 0x17b40fa83a919fd 0x2c8c32c8663130a 0xea64a8898711aa 0x1bf26a5c0170f49)) (q (w 0x1e6c5e483c50442 0x35563f685d48dfb 0x263c2d886fd8dfa 0x2df44b6898d0752) (w 0x24ec032806d0436 0x126c2ea43a980f2 0x28465088d149b2b 0x1eec2328ba11a16))))))) (q (q (q (q (q (q (w 0x1e41d489829a17 0x340098d4a8753 0x34840758bc70b32 0x2f1e4c485c70b92) (w 0x26345e386fd131d 0x2df44b68b7f12fa 0x167c03c893b0436 0xea61a987b10752)) (q (w 0x5a25bec7b11275 0x31fc1dc4bc7992a 0x2fec65a8cc3197a 0x2cc45f281ea8773) (w 0x199c3154be5866a 0x325632087f298ff 0x98c597864d0d8d 0x14cc02d8154997b))) (q (q (w 0x33cc4a64d4b8a6a 0xf5a6dac39112be 0x1a840068013002e 0xb7433485850b32) (w 0x254c35a8b230be6 0x1b246b2894d0c22 0x33ac44188cd1292 0x110a6b2c3530f62)) (q (w 0x1e8c3f2841b0f5e 0x35146ba8d831656 0x196415886829657 0x1e5436a83c51b07) (w 0x2cac39286ed145a 0x130c26084bf0c22 0x2e82595c5b1163a 0x35166a28d171aea)))) (q (q (q (w 0x130c68787bb13e2 0x16c46decb1d0982 0x2f0c6da8d65129e 0x56c4538d37127a) (w 0x1ec44a389371196 0x35961a983a916fa 0x366a18dc31b0a35 0x55429b4db58026)) (q (w 0x17242cc8d849b8f 0x36f26c2c9490b8e 0x25346c2894f12be 0x251c49b88cb0b3e) (w 0x2f0c4538ceb1106 0x35943d88b7f127a 0x2df61d4835316fa 0x34de0ad83091a6d))) (q (q (w 0x198c36d86950c4d 0x26842d88a229acb 0x7b40fa89971aca 0x1c945078a2d062a) (w 0x288e1cd812902ce 0x29c36d86950c49 0x20126c2cd650cc6 0x288c4574dbd9792)) (q (w 0x16b42d1875c9447 0x305c11182289b9f 0x88e39787591a12 0x1eea6e9c2b31ba5) (w 0xc2a6eac5ad0b46 0xb5439787591b92 0x2c9441a882f0d22 0x13043dd86af15be))))) (q (q (q (q (w 0x33e43788dd517e2 0x4b409183e507be 0x1b3a185c39d1802 0x2054111865f106a) (w 0x168c2d68dcf08ca 0x1b2e26186ca9bb3 0x1ed4221870f0835 0x1d9c67c8223039e)) (q (w 0x168c3658dd508ca 0xe74600812d0b5a 0x72468042238616 0x2f243ac89fb0bfa) (w 0x2c9441a882f0d1e 0x9a45494d018da2 0x1ac43578b03150e 0x13042618d010d16))) (q (q (w 0x4b4185822317e2 0x374c1ce8c010246 0x2e8450881668447 0x29b42ea430b99f2) (w 0x128c2608b209423 0x343456f86d50f76 0xf941ef830b1baa 0x36cc6e44bf1873a)) (q (w 0x1ed43d58d09145a 0x1d9c32f841b177a 0x373c6ea8465102a 0x1b2c2d185ad073a) (w 0x7cc5f881f51ba6 0x34445494d098446 0x98c419834d14da 0x193432c86670daa)))) (q (q (q (w 0x9a415886850d06 0x288a1a6c3c3078a 0x2df41d483531a6e 0xe44679898c9447) (w 0x300409488ac9a1b 0x36144c281f51a1a 0x1ac416a8b249a1b 0x1ac41278b029a6f)) (q (w 0x37762d888ac9bb7 0x1cfc3f28d990349 0x4a40b387250dda 0x377e0758d189b33) (w 0x11437682bd17ed 0x1160948d9902ce 0x263c1ce8ddd115a 0x33e40b34d0d9a1a))) (q (q (w 0x20143af872f1b33 0x1c3c65d81cf0392 0x33cc37089d30cb2 0xe441f088c11b0a) (w 0xe641cd8393073a 0x130c2fb875c9bc3 0x8ac6a08dc90982 0x1cac5338bb91796)) (q (w 0x276a6f1c3e10e4e 0xe741c889df19e6 0x1c3c6c288e89bcb 0x18626f3c1b511f2) (w 0x1b8456d89650cb2 0x359c4bc87ab1b0a 0x379c6f083cd07a2 0xf841c8839d1bca)))))) (q (q (q (q (q (w 0x17e46bd8d408c33 0x1dfc3c189fb1796 0x20243af82d5061e 0x17b438781cf0616) (w 0x3786600812d07c2 0x37844608d85116d 0x4a46e98dd10572 0xa5c3a74de79802)) (q (w 0x1d7c11582d5052f 0x73c18581c91bc2 0x300409683e10e1e 0x8ac58483be9bc3) (w 0x378412682b306fa 0x73c0e4830b0f16 0x300409683e10e1e 0x34043658dd8849b))) (q (q (w 0x3004096812307c2 0xdf43458dda86fb 0x374c6e8824d0572 0xf8467582e51bce) (w 0x299c6a8437d8c32 0x106a365cd670f5a 0x341422187a91976 0x1fdc3978adb172e)) (q (w 0x18cc31887f90fe2 0x4b41f0837d08c6 0xdf636586191802 0x6ec6b78be30bf9) (w 0x7241164463836a 0x1e8c3b786fb1b92 0x350422184c10836 0x59c3958bb91796)))) (q (q (q (w 0xf842318393061a 0x18660f981ef03ea 0x1dbe4f080171a85 0x106c3e58bcb1779) (w 0x1ba467087a30a0a 0x130426180df01de 0x7cc0fa8bd519d2 0x1e2e1f0846306fa)) (q (w 0x27ec1e2821d0bf9 0x359c3da87ad0f36 0xdf430c878b07a2 0x277a10ec3e108c6) (w 0x1fc46b28a2d0d9e 0x18cc3188de5139a 0x7b40fa821d0c6e 0x34341f0846306fa))) (q (q (w 0x272c67989c8843b 0x30021bec391073a 0x1f821bec37d1b3e 0x1764251878b9a62) (w 0x342c6ea84c11642 0x343c5e783dd0616 0xc2c59588b48617 0x260c4b088e51386)) (q (w 0x27046c289cb073a 0x8741be81f503e6 0x2df41d48a2306a6 0x13d42a0831a843b) (w 0xc6e5bf88ae8617 0x4a418d437d8736 0xc6e1a9837d1802 0x26844cb8b711b55))))) (q (q (q (q (w 0x20d436a47a396fe 0x59c397865f1447 0x14dc3b3811f1022 0x1752584c4090836) (w 0x2c245de8bcb0fce 0x22b41ed8b1d0982 0xd4c27a85410616 0x196436a430b8b3e)) (q (w 0x14b43c8862b145a 0x130426186a3069a 0x2fc44cf8b1d097e 0x266c4cc8955132e) (w 0x114185897d11b6 0x7b40f781f30f46 0xc6c0fa837d036e 0x11445a859f06a6))) (q (q (w 0xdf40f6859f0f46 0xea41a9831b03ea 0x18c2185c21d16fa 0x37243d6831b93f6) (w 0x1ea420d8b99177a 0x341c6ba8d050de2 0xdf61f08463182e 0xdf4393831b1bc5)) (q (w 0x2ef218dc3e108c6 0x203420d8d6116a2 0x1caa1bec3e10f52 0x341437980a5005a) (w 0x48c096837d0e1a 0x92c1c98c011ba2 0xf842318ceb0636 0x378c6cc875e805b)))) (q (q (q (w 0x932052c3e108c6 0x72445c80a50726 0x130c016870f039e 0x374c23184c90982) (w 0xf843658ceb163a 0xb62cf82e5115a 0xb4052c39b1765 0x93653785d4805b)) (q (w 0x34141be831b878a 0xf8458e84c30982 0x18640f981f5036e 0x22b445c88a913e2) (w 0x27c40b3437d8b3e 0xdf430cc12908c7 0x22d2016c59f005a 0xc2c2cf802d0c32))) (q (q (w 0xb61d48b7d043a 0x17b40fa86d30c35 0x1e14396815e843b 0xdf664a8a788617) (w 0x17621d4c4c70bb5 0x36fa30cc16913de 0xc42365c41d084a 0x112369c791141e)) (q (w 0x1161d685b10dfa 0x116237ec4f51469 0x12a2386caaf080e 0x84a254c725073a) (w 0x1e8e31486250552 0x1762537c6ed17ed 0x167c08f8aaf9a9a 0x17ca584c5330a6e)))))))) (q (q (q (q (q (q (q (w 0xcc22945f38c7a 0x101c2294b2b88b6 0x15ae1ce856a96a3 0x146a5b8c1f51895) (w 0x29a42844b7d8212 0xc025d9c5d51733 0x3ac2204bcf99be 0x125624a8a7897ef)) (q (w 0x1a8a64ac36f1931 0xd4c0168c998a96 0x10940a98538805b 0x340627e83d699bf) (w 0x29662ea8a590d99 0x130c2b48a550161 0x11142e584c90982 0x18ac0d284090962))) (q (q (w 0x269c6c286630b3e 0x7bc0f9873f1796 0x1c9439581ed03ea 0x4a41cd81671802) (w 0x26a44ac85cf1162 0x19a45c14a5580f2 0x1ec452a893e9a0b 0x2956016835312fe)) (q (w 0x2f9619a8cc517c9 0x341e08b837f0601 0x1304261824d0699 0x269c5f88b1d097e) (w 0x342411181f503e6 0x256446e88df1356 0x1e46e989af1352 0x1ec449f839d134a)))) (q (q (q (w 0x29544d8897f06a6 0xb44d74223805a 0xd4c3d8893e869b 0xa045fa4353805a) (w 0x1ad46628be50d8e 0xe8c65b4a55866a 0x15bc3504be58b62 0x32f46e685f305ba)) (q (w 0x192c33586690cc6 0x210c27086850d06 0x237c4d582b1057a 0x167c18d4bf18d6a) (w 0xc6e60d8b230722 0x1254350856f1b99 0x32f459785f305ba 0xc6c33586690cc6))) (q (q (w 0x237c4d586b517e2 0x26c402288b08637 0xd4c111834d0636 0x1d46ce402d805a) (w 0x10fc25085d8808b 0xadc6d842238982 0xd366a889548637 0xd4e094839b0621)) (q (w 0x129c2ec44a18d22 0x1fdc56a8504894f 0x32de6ca85da97e3 0x3426094839b0349) (w 0x9023b4c769057d 0x7e41874a399472 0x7ec1894d0b8732 0x1d7c3788cf91a1b))))) (q (q (q (q (w 0x126430a4d318ec6 0x129e253849d893a 0xc0a6a0c80f0cc1 0x16bc2ec4d43838a) (w 0x354610183268b5f 0x18926b2c5c70a65 0x4a460c4d6f8cc6 0xfac077850e9833)) (q (w 0x365632c86169aeb 0x1894327c64f0c4d 0x12cc2194d998d92 0x367e06985009b3b) (w 0xf0a263c4c70bad 0x13342f44db1873a 0x2b605680c29b7f 0xede1db825b0775))) (q (q (w 0x10c21ddc5610d4d 0x191c3424dd38956 0x376e2078b209bb3 0x148a667cccf0da9) (w 0x295c2914de18d12 0x53c29a4a578baa 0xaa431182169bc7 0x1c240514de580ba)) (q (w 0x379e04383d68e13 0x10ca6f4c5ab14ad 0xfba6f5c5350962 0x7aa1f7c6e50f3e) (w 0x32244f44ded97d2 0x19240f286089913 0x37c650489f69bdf 0x189a310c3e10c41)))) (q (q (q (w 0x2e726f9c625014e 0x18226fac9e9149a 0x28242914df78be2 0x37ee2f886069bf3) (w 0x14da658c2ad1961 0x152c4824dfd89ea 0xb6c6658bfa9bff 0x1f843448df897f7)) (q (w 0x338a5a6c5d9169a 0x103c2934ccb87c2 0x380602c82169bf3 0x37ca5a5cb4b0ba9) (w 0x4bc3794e038be2 0x1eec2328957024a 0x381e53086149c0b 0x298430d4e098a4e))) (q (q (w 0x17b41f08ac69c17 0x282456d8c5e9c1b 0x383e26f868498bf 0x142a636cc6d0d9d) (w 0x54c6fe4e11992e 0x38561f0850e9c27 0x295a70bc5ed0bf5 0x137c2f44e1989de)) (q (w 0x6dc0dc830e9c37 0x387e09885249c3b 0x1de2710c5f10d41 0x1e46754da79b4e) (w 0x339e67381629c47 0xb7c6cd4e2581d6 0x58a713c3070602 0x1e44804e2981d2)))))) (q (q (q (q (q (w 0x38b619f8e2b82ce 0x2892717c39b0789 0x387a718c5a9073a 0xbb2719c3cf079a) (w 0x282459b4e359572 0x38e609e8de89c6f 0x189271dc1291151 0x198c36d4e3d883e)) (q (w 0x390607b82ec9c7f 0x390e1e883cb1691 0x602722c28103d1 0xf343c64e478132) (w 0xfdc28d4e4987a2 0x2d465958b509c97 0x383c26f85450c96 0x39361a988a89c1f))) (q (q (w 0x2892727c8d30fb5 0xf340988b370b52 0x79c0164e51879e 0x217c18289011ca2) (w 0x2f3c1a08115067e 0x1aa2728c39d0712 0x2fbc3fc4e538686 0x134e26985e897df)) (q (w 0x14da72ac77b0ff1 0x301a72bc5350962 0x35342ea4e5981e2 0xe6c72ec1291cb7) (w 0x206c3b882ec9cbf 0x35261678d489cc3 0x398e3c98a6719c5 0x24741c48ba51109)))) (q (q (q (w 0x38cc3ed877b140e 0x146a5d2c36f079a 0x17f44b04e658922 0x1ddc3fa85fc9ccf) (w 0x39ae36983c29cd3 0x1b3a736c2bd0789 0xeb46a44e6f873a 0x25440988e2c9a93)) (q (w 0x38b62a3855d12b2 0x22a2738c77b05dd 0x16c29a4e739832 0x10ac29c4e758a66) (w 0x7140f08e668857 0x39de1cd8af29ccf 0xe6c0d087410f09 0x100a73cc12906a6))) (q (q (w 0x2b5c48e4e7b8b32 0x39fe201860a9cfb 0x2c82740c0590a6d 0x19540f44e8380f2) (w 0x3a1632c862a8cab 0x3a1e2218a0b1c3d 0x1a942b08e2d10bd 0x38b671987db0e5e)) (q (w 0x3a26167839d0621 0xf2c1e780f10a15 0xf3c5f88b489d17 0x380a746c3d10796) (w 0x240474689610cc6 0x25544ae86a50686 0x1822746c55b0ac2 0x2bfa747c6c705f2))))) (q (q (q (q (w 0x3a4e4028e919792 0x394a74ac1f50df1 0x1a5c73a4e978ac6 0x135c1fa84549d33) (w 0xb7c27e80d69d37 0x4a74ec1490202 0x34ba53eca3314fa 0xa843404d2f8c8a)) (q (w 0x10ae0a6842a9d3f 0x2444164ea18b82 0x109474d8a7c905b 0x392a53ec087029a) (w 0x17c43054e9b89f2 0x38d671a850a9d47 0x25c2752c37716e9 0x4c47444ea78d46))) (q (q (w 0x3aae27d8e749d53 0x299c7458e2d1239 0xf341e78e1f0fa6 0x217c49b854712b2) (w 0x3a9c2a989550ac2 0xd0c3f44e2d92e2 0x217c72c89549d4f 0x1a8c1a1891d0aae)) (q (w 0x24dc1e686a515ae 0x288e5e48a229cb3 0x1b52756c4fd14e9 0x2644134a5b94b6) (w 0x3ac672489369d5f 0x326c32085ff12c1 0xf441e586b514f2 0x71434e83048bff)))) (q (q (q (w 0x25e433185ff1b32 0x240475889651c62 0x27ec400891d1cb2 0x1f4c3eb80d901e2) (w 0x4c47198c07174a 0x158c2ab885f12aa 0x24dc1e689750d46 0x32644ac8e2d12ba)) (q (w 0x25e474689648bff 0x282456d8b371c92 0x153c4ac83cf079a 0x24dc3518e2d12ba) (w 0x2e943e2834c974b 0x156c3528341123a 0x30bc480434d8d46 0x145c181434d869a))) (q (q (w 0x24741678e4c974b 0x38cc3ed8bc915ae 0x38ac49b834d10be 0x38cc09887db0e5e) (w 0x25441a6885f126e 0x31ac7454e2b8bfe 0x2f2c6b34c6b81e2 0x25d26b3ce8b0f96)) (q (w 0x39442014e338712 0x326c34a86990c0e 0x38cc4ba86450b32 0x22146b3891d005a) (w 0x25645bf895519d6 0x257449b83cb1c56 0xd3442f80791c5a 0x326a6b3c5ff12a2))))))) (q (q (q (q (q (q (w 0x25d4719c6b50712 0x33ac4428e2b005a 0x1e4716895d0796 0x17fc4a8834d10be) (w 0x247471d8c6a9c5b 0x25546b389791c5a 0x1e4715895916fe 0xd3442f85ff12a2)) (q (w 0x3a2c73e4c6b926e 0x38ac5bf89589acf 0x1cbc07881689c57 0x38ac4aa8d670f9e) (w 0x31ac480834d10be 0x38b663589011cfa 0xf2c19f8e67048d 0x359c3e587f507a2))) (q (q (w 0x1d441e82c900c2 0x9040f68e729c77 0x38ec48e8a8b038a 0x18403a883d0592) (w 0x1f3c5e4877b1c5a 0x240471589551ace 0x25441a6885f18d6 0x1a0a1a6c9370bfe)) (q (w 0x12bc33e45ff899e 0x233c3b4483d8d0a 0xd344b8476992d2 0x133c1fb8452869b) (w 0x19b433e48cf883a 0x21c2568454926f 0x17524b4c14d0a72 0x47c1894c6b8b56)))) (q (q (q (w 0x38ae1bb8b009acf 0x181a716c4fb0a69 0x39143034e3b8d36 0x392634d8e458c16) (w 0xf0a726c4df08b9 0x40c74d4e5186ee 0x396604381828207 0x399e1a68aeb12e1)) (q (w 0xcaa739c2bd0459 0x44c1814e7d8416 0x3a6e23585cc9d1b 0xf02758c33b1805) (w 0x4041814eb38562 0x2640c14eb583c2 0x3abc0c04eb78abe 0x3ae62e28db69d5f))) (q (q (w 0xc0275dc74b0401 0x78459a4ebd8662 0xe241824ebf8662 0x145e28b860a9d83) (w 0x114c5958493080d 0x119c2688d049d87 0x3b1651383129a0b 0x4c00680170f4d)) (q (w 0x43c3d34ec79336 0x10bc6804ec98202 0x912680c5390a6a 0x101a765c2070582) (w 0x110a766c03b0a32 0x3b3e660840f043e 0x3b461d283ab1525 0x7a2769c5530d45))))) (q (q (q (q (w 0x181c13e8ed5807a 0x186c14a81fc9daf 0x3e437941fd8c2a 0x5c3ee4ed981ca) (w 0x3b6e438800d0026 0xc4276ecacd1835 0x28245078131144e 0x207e40f82ec9dbf)) (q (w 0x14e26b2c4fb1ac9 0x2bba770c14f0a92 0x227a771c39d0b52 0x227a772ca0f1832) (w 0x1be2773c9f70b56 0x2d544fb46f9881e 0x28a409e8ee98f0a 0x330453085269dd7))) (q (q (w 0x4ac44f4eed881e 0x348e69181629ddf 0x3bc603c840f1401 0x186a779c5b10ba9) (w 0x3bd60dd81b7081e 0x1b9a77bc14f0a6d 0x23c2373c1b5036e 0x14fc37e4ef98f62)) (q (w 0x3bee1f085fc8dfb 0x3bf6198810f12cd 0x28d277fca2d13f1 0x83c6464f018ab2) (w 0x3c0e2d88d18991b 0x3c1627181ad0185 0x5a23e4c7c90a45 0x1df457f4f0780e6)))) (q (q (q (w 0x3c261a088f08efb 0x23c2785c69f0605 0x23c2784cf090d4e 0x2362784cf090ac2) (w 0x1644769887b17a2 0x6dc11487570e5a 0x1a9419f88c3036a 0x2f464788f0910aa)) (q (w 0x2f4403c8c4d11a9 0x2154352833f1186 0xc4a5e8c8f11e12 0x7945fe4f098262) (w 0x1e4052889e9e1b 0x6dc46e854b11aa 0x230c352834110aa 0x1a8c77c88cb15ae))) (q (q (w 0x155c77388d8913f 0x2d540b3807911aa 0x4c418987850e5a 0xd0442a86a3113e) (w 0x232c0dc81b70d4a 0x230c5e888e11df2 0x86c1a4489f95ae 0x13d429f8e4a91c3)) (q (w 0x3b9e3318c1a97a3 0x176244fc89f11e1 0x17c46c74ef9897e 0x3c461a087e89e1f) (w 0x100a44fc89f11e9 0xd046014f138926 0x6e40db8f089e2b 0x3c5e26485da9e13)))))) (q (q (q (q (q (w 0x14ea63fc20718fd 0x13e46634f19823e 0x3c6e2598430998f 0x2140bd4f1d8c4e) (w 0x19a42ff4f1f8296 0x3c863318d988bff 0x6d45458a631e11 0x1a92791c89f118e)) (q (w 0x157c7264f258672 0x5ec04c85649e4f 0xef4175456582fe 0x1d643bd8e1d1a06) (w 0x6e477a88051792 0x340e44f88c7036a 0x2d941c88ee711f1 0x227c46381b71c3a))) (q (q (w 0x2e7464d88e49c3b 0x2acc53382eb06de 0x6d40dc8e1d0efe 0x2d920dac89f118e) (w 0x1ad43b088f90efe 0x6ec0dc81b70d5a 0x23a20dcc89f118e 0x13a40dc8d03036a)) (q (w 0x30c446a41b591ea 0x3c8c42a88f1036a 0x215447883431186 0x6d647886a51e46) (w 0x1cb40788eef02c5 0x227c4638c150ef2 0x232c352833b10aa 0xeea0dac8f1036a)))) (q (q (q (w 0x103c5c541b98676 0x165c43d41bb8b52 0x1e14396816301d2 0x227c4638f090262) (w 0x21ee47a81b511b2 0x1e43968eef02cd 0x23943ab86e691cb 0x23962898dfa8dcf)) (q (w 0x232c19c86e71185 0x21542ab88d510f6 0x23643528c430d46 0x1dec40241b5836a) (w 0x21ee04c817c8dcf 0x1d82474c3a30785 0x6d447848f58d5e 0x12643448b36836b))) (q (q (w 0x2ae428448f99b2e 0x232c77287709717 0x1a9442a8339182a 0x227c46381b71d4e) (w 0x2ec20dbc1b511ba 0x152c42a88d501e2 0x231c0da88dd0a9e 0x1de439686a3113e)) (q (w 0x21520dbc1b71186 0x23740db8c151852 0x6de44f88c7036a 0x23740db8b7f11b1) (w 0x52475641b5836a 0x1a142578676836f 0xf420148558cfa 0x192c26d8684913f))))) (q (q (q (q (w 0x231e2a68a749187 0x17a60d684e30bd1 0x217a0dac1b511e1 0xf442f7485f9cce) (w 0x17be2488ecc87a3 0x217a465c33517f5 0x44c76448d59d16 0x40e2ac810291b3)) (q (w 0x20920dbc54d036d 0xcc44b348258aa2 0x20762af881c91bb 0x233a416c55f1059) (w 0xcf475a48cf8a7e 0x259e19b8f1e91e3 0x331a35ec6b50d79 0x153453e4a75802a))) (q (q (w 0x2fee2398d0494fb 0xee25a6c5a91699 0xb7c47843b9866a 0x305627c8c7691e3) (w 0x1c3622c803b0e19 0x13040348ce10a09 0x3e421f84430986 0x17b45a44c77836a)) (q (w 0x6d40738d3a998f 0x341600b8db49a07 0x20fe41f8b2910c5 0xd3c0638d711659) (w 0x89c17782eb0516 0x1d643bd8b430626 0x6d40fa82cf1792 0x89c13482ea9653)))) (q (q (q (w 0xb3c3ac877b1652 0xa5c1134b2983ea 0x33fc0fa8d730532 0x35c406386f0852f) (w 0xbbc2fe83130052 0x1d3c55989fb141e 0xc241a682cf0ea2 0x6d40fa81cd0bda)) (q (w 0x2ca400f82ee965b 0xc241a682cf0ef6 0x17ec2418d609653 0x89c59487f90bfa) (w 0x1bbc4038b2d0452 0xa5c2f681f50ec6 0x33fc31981cd059e 0x13cc3494297836a))) (q (q (w 0x120c6ab44f38d66 0x1b9427583ec965b 0x2cb435984f30d26 0x10e4241826d052e) (w 0x2ca43fc85fd0bf6 0x18cc3888309069a 0x8a4021822719fe 0x6d42f681f50c36)) (q (w 0xfb60e982ee852f 0x10e60fb80650451 0x1a121f7c1b507dd 0xbca279c64d058e) (w 0xdbc28486939572 0x19946f946b38d8e 0x2cb6228867a9653 0x330269dc5f30d41)))))))))) (q (q (q (w 0x3b3c2fe47c78f8e 0x2b6c5e587f51ac3 0x13a45ce87c50f96 0xcd43534d738bda) (w 0x283c5048ec49b6b 0x59450e8e1e9c3b 0x399e0988079081e 0x1824745c491113d)) (q (w 0x13c409285249d5b 0x39a41774eb5881e 0x58c50e89f69cd3 0xafc3b4876c943b) (w 0xd441874769836a 0x2d0430b476d869e 0x3b16147828b1683 0x17b430ac40f0c29))) (q (q (w 0x3b3609881649d93 0x16346d0c9c51b41 0x1492767ceb90afa 0x36f41894ee5881e) (w 0x13ec29d4eef9982 0x4dc16b83129deb 0x1b9438d80fa9e13 0x99c0ec40fb836a)) (w 0x524080817e83b3 0xe37 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,10920657160112907026437),(22,8412530502476195242009),(34,12101501001654058819601),(42,13825794191),(47,64987179143083960426365063),(79,3166850110876437549465608523531967169692860433),(82,247718872306884616),(83,1121523314164293729),(85,38884340957047103400135936313234882695),(86,7674638256168252801039),(89,140203706269907),(101,1531270604228059155),(102,130869245464505973024653331),(125,163423802254450952530827460612),(126,1703885830509216145507382959587332),(129,1031441426146336915),(160,118476722705714804257079302),(162,1744450650320982405170890815881220),(171,117657945956485),(172,963869838073323654),(176,1950072384023330824),(218,35),(219,1040449724912705683),(220,136904298651801),(221,2576121064631516120094526006411289),(234,10773132750418941878276),(235,28318010464902690997973752619012672195767316824068),(236,10773348927599706152964),(244,810742502202318980),(245,1026915284316102788),(254,886453927976544622506294968326),(255,10847144907794660253702),(256,10847144912193109417990),(265,819750800968704134),(266,1035927981531660455),(267,1035923583082487942),(268,1035927981531652230),(270,31133566412661804285370376),(273,12987985061900918005828),(282,1121513419029667974),(294,21542740062),(295,262461726587306266396180365340),(317,1139511872942645421),(319,125355601207437),(329,1396146124410445839),(331,59488956659663841706005026728650768388),(334,128452426897000134244352014),(341,7047444454062500708488),(364,14757656497436332810258),(372,18135842874291025357209612),(378,194065480187912),(389,1400633229484130312),(395,215426352397781691466688806934),(397,175925014814737),(400,21542740048),(422,1491011),(425,1396146124410314777),(429,126035017979635242799349786),(436,124258908332187),(437,175925887311889),(446,126039925673816749930881092),(447,8633927506343123763357),(467,14093884496543291498527),(468,193520556679185),(475,17047216310),(476,76775977050998992453042326),(477,136904298659993),(484,80273342496835),(488,224307217989731),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(502,11363649242107861958661),(503,247610980104290664207699984388),(504,11953940565911115702276),(505,954809304182104087),(513,954875284611965060),(514,68916741670855888258367620),(515,1026937276964839556),(524,12027736546106405347334),(525,12027736550504854511622),(533,8191327264457945718919),(536,963883583378350214),(537,1035941177416278150),(538,1035945575865442438),(540,10920936384940078211079),(544,229253879316500),(561,436900842579345416),(562,15053020595190753755202),(564,923326993851793540),(567,932334193106534532),(570,986377388634980484),(571,1058463574404776087),(572,119860593524899),(580,15385070990219155111948),(586,140204712763580),(590,1612345298024800335),(591,15827729787694709129230),(592,1396161517908647961),(595,13209454080476299665487),(596,1265581320588156950),(611,1585320401457225745),(617,8302034751047723122833),(633,139102180974737),(640,981902380739747986),(643,29319919505400517077008404),(646,25692699239116720285319180),(648,1261037034399662085),(651,8449626718586067517589),(690,41210611658986026705938331489403060372),(693,572008833413939222),(722,193520556793887),(727,1585320400517718047),(756,1013431976445812881),(759,15302434965),(761,15436906723),(763,186923084324932),(767,140201625723056),(770,10920927384338228887560),(778,13208364209366475923529),(780,3579091732646768836616),(784,3984951630218375274532),(792,195720251220036),(801,200118431744044),(807,9187550532427432124542),(810,71637304344289428509073540),(811,1135037413527748780),(815,1648378493358686254),(816,1648386740299874350),(827,1144045712428351662),(841,1535760461839237140),(857,626473226449374387265144651796),(862,9408969982265559056532),(864,2213848007114865426452),(869,579421832775745762476176982148),(873,1445689568937787414),(882,14351864145614343290884),(883,2941237),(884,14499438098204019703812),(885,10920936392636995239944),(886,3449113),(887,14352044302795457003554),(888,14942159955973048942596),(889,15089733908562725355524),(890,7748447747163028619411),(891,226501073223688),(892,38387195238940657974698022),(893,14499618255385133416482),(894,968391031363379333),(895,23624147041),(896,1720444882952634419),(897,138544975437911),(900,2150158270771006118234128973406212),(902,68916741666347340694462600),(903,31133566403654604560826376),(904,13208332683068297371689),(905,3318031),(907,3481873),(908,14352044320389790793794),(909,65289927187903518518485139),(910,8523368657784785150088),(911,118477903297335521668382726),(913,3350807),(916,2629913),(918,3514649),(919,3547417),(922,36875595197513759977611284),(923,3416349),(924,2793757),(925,3514653),(926,3547421),(927,3383583),(928,3514655),(929,3547423),(933,3252519),(937,3449129),(938,163279154610184),(940,3547433),(941,14499618272979467206722),(942,14942340130748496445506),(943,14610298719827390726178),(944,1878068121400131634),(945,14905446625006743552034),(946,15089914065743839068194),(947,3252551),(948,1176501089039917271056484411686916),(950,1396149423549374502),(951,1144034165945630846),(953,2531609),(954,2287666510257906286612),(957,3547445),(958,1337638912008798246),(960,3137847),(963,136903493492920),(964,80273342496875),(965,1589840494832894014),(966,13208332681418425950249),(967,756685010740740136),(973,3547457),(974,1026900988382969956),(977,8523413684433464918150),(978,900800198816596040),(979,954843394345042004),(983,3449161),(984,16711606453),(985,26297162157928486757777430),(987,138548264091780),(988,1143994578694602878),(989,14610298737421724516418),(990,963850593599782998),(991,819735405523927094),(992,1035908187637710950),(995,12581143384562709635110),(996,115465033918161135642271766),(998,828762948695810071),(1000,3726665689088762912790),(1002,3449175),(1004,255041945254946268964603609110),(1006,684627416702812184),(1007,1008886589873487968),(1012,136903627571353),(1013,810728206269186100),(1015,107605761626495690282967060),(1017,1878060425020088388),(1018,3481957),(1021,2941225),(1023,3449191),(1024,3481959),(1033,13134568224770857803817),(1036,15385039458423552778281),(1037,1860053722890649650),(1038,1040455222470844551),(1039,419245489656327939787882393938688118669316),(1040,8449581680390435315848),(1041,125909249663177),(1042,1031448024021803144),(1043,68915560935102388437680265),(1044,136354073264332),(1045,3137877),(1046,1031448023216103557),(1054,15839387824),(1055,900803498021822473),(1066,1144044063160664238),(1071,548888),(1072,1116993323170717828),(1085,65289410611503914898604180),(1091,1396163716932059167),(1103,954875284611965093),(1109,80273342496798),(1121,139103322087600),(1123,8523364151435908554902),(1125,1121500773102297223),(1127,1031442526463713481),(1128,1040455772025577641),(1129,1950092727203282966),(1130,186922681524277),(1132,815235655193903188),(1134,824258248953725061),(1136,1116994424628510761),(1138,1062976521022152917),(1140,175930383761439),(1142,1724912745834758166),(1143,8449437547607555735699),(1144,1031423831812808851),(1146,15385156568508619440178),(1148,945892588104301574292467490895),(1153,631420148985217471730276384918),(1167,8486403092793753395252),(1179,129756265054383),(1180,140203572125872),(1193,1148557008100081846),(1195,8052963392049551181626759792738308),(1197,9371972920119111884869),(1199,139650191056927),(1201,1396163716932083743),(1203,6752269527285920596103),(1204,534855084371945943980223701127),(1206,109963377180735),(1207,117658684162199),(1209,136349240836228),(1211,77077655117091787232321672),(1213,3210003715043230998548),(1268,12618036868861838114889),(1269,12618036870511105556559),(1270,139104865656860),(1271,2892057),(1272,18858385502),(1273,855785096552554646),(1274,3579091736498750930966),(1275,1540282755446382614),(1276,1720444882952806462),(1277,3416421),(1278,1265563178176659478),(1279,3468379737509561810952),(1280,3579060201952221798408),(1281,12618009843414641926169),(1282,11363577188362316300313),(1283,11363577188362450542617),(1284,3383639),(1285,2810185),(1286,31133308234815862091358230),(1287,3383607),(1288,28790497374),(1289,2287643992258225815572),(1290,3136225745947647483926),(1291,98964569841716),(1292,130857387319462),(1293,1261055728110739476),(1294,3468379745755899019284),(1295,1265563178176757782),(1296,28412966863747914364272657),(1297,1400689310483333182),(1298,12655038443398636167190),(1299,1540282755446104086),(1300,11437373172956055117855),(1301,186922815889428),(1302,3383679),(1303,12617964806318856790047),(1304,4685864854623212724255),(1305,1013428127551529110),(1306,7969952822025367494789),(1307,1387154318519672857),(1308,569510151105249558723380183174),(1309,130304208306228),(1310,130306355789908),(1311,977380080823631924),(1312,119307279958088),(1313,119302649348120),(1314,1121515614495309896),(1315,119307280056392),(1316,119303454654488),(1317,841868142126996347231526092820),(1318,2810197),(1319,1544781406935744532),(1320,3468379745758919294996),(1321,279256165802983460),(1322,5172640921855320734684142732902562),(1323,436900846740586518),(1324,572024230268117086),(1325,4685968444013859700798),(1326,101715093651496),(1327,15034155104),(1328,2941271),(1329,2548021),(1330,1603336998251692068),(1331,3416405),(1332,2892117),(1333,139103590695108),(1334,3514721),(1335,18858098736),(1336,169878707732528),(1337,228704928907344),(1338,65289853477490068022427795),(1339,3579091735399239286804),(1340,140204713017532),(1341,6863004042621361627236),(1342,70730610069669692843434119),(1343,1720444884831944759),(1344,2810177),(1345,1013428676904665224),(1346,2629943),(1347,571987392601653286),(1348,977380085454143540),(1349,11363577185613537116185),(1350,1116976830227316788),(1351,139104060145843),(1352,20871364656),(1353,2150158270771006118241827568320546),(1354,9408915966558156980386),(1355,846777897163399315),(1356,959370087072440467),(1357,180871340670984),(1358,7933005284632488460420),(1359,1148557008569761967),(1360,175930383663135),(1361,7010591510957722353799),(1362,1391671665264181284),(1363,21476401200),(1364,900767759061950487),(1365,23689936944),(1366,436900846270660656),(1367,38386973864497125549072406),(1368,270245118056202276),(1369,3416373),(1370,101716168220726),(1371,9297595910146922586120),(1372,2793781),(1373,1535756613347213332),(1374,25692699239112873404039188),(1375,25692699239113973116993556),(1376,119310501748822),(1377,119307279974472),(1378,2924885),(1379,30528992889958886600376340),(1380,3579060210201847570461),(1381,9334881264245931221140),(1382,9408893424920318804130),(1383,3137857),(1384,20737130544),(1385,436895898468384788),(1386,3514709),(1387,16711590057),(1388,725165861937872926),(1389,3383655),(1390,1607841698397339686),(1391,1720444883154198590),(1392,139104194699472),(1393,950360688727212182),(1394,136903627563161),(1395,1531270607113969684),(1396,130855844028613),(1397,16711606425),(1398,139102180974761),(1399,115465033918152339079282710),(1400,9371635123209427206198),(1401,20871364668),(1402,1860016886029533206),(1403,6198808610442332807177),(1404,65289410570967669760229521),(1405,9187433413538822389784),(1406,1121498015665127448),(1407,1396185707164614694),(1408,27649359932),(1409,571990141716283430),(1410,2531625),(1411,65289410679057909577621637),(1412,4381532852081564537522517914927159),(1413,1031448573777617060),(1414,1017933926738911410),(1415,972890232944361608),(1416,16711852233),(1417,1387154318989631508),(1418,1071976021816303792),(1419,684600476050317336),(1420,193522570109015),(1421,186922681532467),(1422,3579091732649990455304),(1423,136354073288905),(1424,3579091732649990471688),(1425,140204713033950),(1426,38387896201690914952200230),(1427,684594975807307799),(1428,1121523315976560737),(1429,972891882211819653),(1430,1071986468250525893),(1431,9335106447525834768546),(1432,846777897297813668),(1433,1387141674270367780),(1434,828762948898160788),(1435,12618144956902162448454),(1436,25692699261640218597556232),(1437,125909249663140),(1438,3579091735399373381661),(1439,175930383720496),(1440,108210298332287599078989862),(1441,1396149973036736550),(1442,9335106447525364908189),(1443,968391031027835033),(1444,13134536697924198768681),(1445,572024229395677246),(1446,4685909891720205819926),(1447,671089676497059908),(1448,68916741666351189388239046),(1449,1126024165750956215),(1450,3514711),(1451,2810167),(1452,27649646686),(1453,10920927384338698674214),(1454,8633900483645847994530),(1455,9334881264245931221125),(1456,436896997308620822),(1457,436900846740586566),(1458,1396185707164639270),(1459,23689936956),(1460,1531278304836354068),(1461,1139534965237235890),(1462,1531270608053510173),(1463,53332622688316),(1464,3800308532600855928854),(1465,1540282755446382662),(1466,279256165802983444),(1467,15973613741),(1468,54405240974394810941472793),(1469,136904298635417),(1470,7969952822025031950483),(1471,16711868629),(1472,1400671166997774358),(1473,9298230998519091167436),(1474,833265998501306502),(1475,1148555905367113890),(1476,1544764912113598486),(1477,169880251416596),(1478,89464237222577360865640473),(1479,7748194942241065255946334895439906),(1480,187468410421256),(1481,9371909852130196578344),(1482,1031448573777313925),(1483,3514697),(1484,194069507227668),(1485,138544304021527),(1486,1531279404348096585),(1487,810733700538114069),(1488,14647012050793696116740),(1489,228700096462856),(1490,65592084914379326806704292),(1491,4685909891720541683732),(1492,71939794139192806723879056),(1493,186922681393172),(1494,436900842579329032),(1495,15973843025),(1496,1261048030589820948),(1497,436900846606368788),(1498,572010484829143110),(1499,1261030437330010129),(1500,3481897),(1501,1771072098453726330888),(1502,12101392913613734617113),(1503,8412616116498780954676),(1504,1126024165952250003),(1505,8412616117598292582454),(1506,130857722839121),(1507,196264503443464),(1508,3547447),(1509,3481929),(1510,70730683680981960566825122),(1511,846777897163571333),(1512,1031442526463664276),(1513,1121496924677243028),(1514,436893149219553288),(1515,436893149219569732),(1516,2924873),(1517,105015575691437),(1518,7379400237759766667285),(1519,1540278906014556182),(1520,139103590695076),(1521,2924841),(1522,572017632325533727),(1523,756674562896945192),(1524,828761849185280148),(1525,11363577184513824161817),(1526,4685855830930679390233),(1527,1607811458002108452),(1528,196268530483268),(1529,229253879201812),(1530,1121499673590669476),(1531,1878047779360841753),(1532,436893145997934600),(1533,1148556458747240655),(1534,1139536614974136484),(1535,11437260579115939127321),(1536,2287643984011888607240),(1537,136903493353625),(1538,2793753),(1539,3210116313280386637844),(1540,972895731307806868),(1541,1540314091997552710),(1542,810701265616691252),(1543,15975263202941212065817),(1544,136902688047257),(1545,382851049981132820),(1546,8412688192242479177875),(1547,1261038134985170951),(1548,1396146123605008409),(1549,140204713033918),(1550,117651435364375),(1551,819702964561322007),(1552,136902688039065),(1553,1071983720075149383),(1554,1955580071587468181512),(1555,1261048029516038149),(1556,16711868569),(1557,23018831920),(1558,572004987136565279),(1559,16711491737),(1560,16711753881),(1561,1396146124611698719),(1562,1720444884831887391),(1563,3137893),(1564,136903493230745),(1565,136903694672025),(1566,136903694655641),(1567,76169374120719644240347284),(1568,103367843513964111937658905),(1569,16711852185),(1570,16711950489),(1571,1720444882952609847),(1572,176473294143496),(1573,279253416688271382),(1574,16711950537),(1575,16711950551),(1576,1121514514916573208),(1577,15973589168),(1578,136903627808952),(1579,4685720713594532995080),(1580,69823731201487537983512728),(1581,10920801280799883444249),(1582,945894393560854486646461612094),(1583,15237506057473788264470),(1584,6715317451105014849557),(1585,7822122132367738052740),(1586,136904298913976),(1587,1062975419295621284),(1588,17613853160286055090968586459025743899),(1589,193520556761119),(1590,1616862093402554430),(1591,136904298897592),(1592,17047216301),(1593,127008962560166),(1594,1013430327178879174),(1595,3791573151829844753678697739414803464728158229),(1596,1117010917370028164),(1597,423386199433068564),(1598,136904298799288),(1599,127006881996969),(1600,1013428677844263072),(1601,896317493198864519),(1602,1607825203843858440),(1603,2576140873485644109582156943425570),(1604,886468435086361993005006110758),(1605,1544774809060671496),(1606,1071983720276615343),(1607,3800421139085892173844),(1608,65288783476258500376731781),(1609,8523251547150365376687),(1610,139104999022653),(1611,1535786853340037188),(1612,16711868617),(1613,139105000005820),(1614,7969952822025031950489),(1615,140203706310846),(1616,74960779977655088731832340),(1617,1022420481855627428),(1618,1022418282630906004),(1619,136903694672041),(1620,255041945254959779763485720598),(1621,42207329826773290085330919903975489558),(1622,139650796069038),(1623,8449437547608159715461),(1624,1076461478293684399),(1625,9408978989464948195503),(1626,828762948898250902),(1627,23623114831),(1628,5132071146352543551689834926194838),(1629,1612349146651205670),(1630,76473782516606729610182818),(1631,631420148985217473379543826582),(1632,13208332683068834390054),(1633,9371774752393350267028),(1634,631425893227562073486848860322),(1635,13134545706772720951337),(1636,954848893111279751),(1637,12544240880419002884121),(1638,130857387729094),(1639,945856013818933400168695578686),(1640,7969952822021810364549),(1641,8523409190730717003911),(1642,1148539963522252962),(1643,1130533264211607716),(1644,1135032463845400645),(1645,136903627710648),(1646,1396163716931960863),(1647,8191327264457543311495),(1648,2150145892881844370974053398265860),(1649,1531270607113789465),(1650,3579051200253008257049),(1651,382843353399738388),(1652,382843353399721992),(1653,382843353668198408),(1654,126037453499358650271703108),(1655,15384967400829514850324),(1656,17614360195764927671581866039235985412),(1657,140204712902846),(1658,1333157309995941929),(1659,8412562077158187901096),(1660,119988322814686348131360772),(1661,1130522268155822230),(1662,1261023840260128773),(1663,13208364209366676987945),(1664,69823657410009289765077124),(1665,14942159953224739758086),(1666,8634058124478226407589),(1667,579420320474669516182225436829),(1668,10551960978765486694414),(1669,1396172513025081391),(1670,11437445226701466550279),(1671,69825498669118),(1672,193522570109019),(1673,1396149973036482579),(1674,1396149973036507155),(1675,1261054626988498963),(1676,4685909895568832315412),(1677,9408956492909435797708),(1678,9408979024651467980990),(1679,1396161518378606614),(1680,3136225745946171088916),(1681,279256163923705876),(1682,16643514423),(1683,16644038719),(1684,136347965464671),(1685,13208332683067693391913),(1686,65289669037080275546341511),(1687,139103590383803),(1688,28317776302989068642130713059196548773031746617348),(1689,572024229194088508),(1690,9408979024651333779644),(1691,4685896367176019271718),(1692,572010484359102495),(1693,1126026365982359730),(1694,29058629680),(1695,1396183508611162150),(1696,1765480330611507246),(1697,828761849185075237),(1698,983009019136208714960434618393),(1699,1261048030589820950),(1700,11437553313092724842521),(1701,67103352950441142543122578),(1702,13023973324872827199510),(1703,1720444884831576111),(1704,7010591510958326538409),(1705,74960337607122626161082516),(1706,28991823966),(1707,4021795574921199894572),(1708,4021795576570601553969),(1709,139104865599645),(1710,4021795574921199894577),(1711,14094708658021262041135),(1712,59490174161313684644864531690544463913),(1713,140204712976606),(1714,1148538315999994054),(1715,1396198901304148006),(1716,195720251220004),(1717,1139542110049312935),(1718,1396146124343336982),(1719,140203236540614),(1720,1612345298024325127),(1721,31133566489239492303028265),(1722,1531279404347629573),(1723,6896281739058409687821725311483908),(1724,13134536697922051022853),(1725,200118431785009),(1726,140203236393136),(1727,1603340847884836932),(1728,389329884951174371177439045442866040242194),(1729,13959553073),(1730,1148554809681100897),(1731,32946032750833568372326434),(1732,210015244607582),(1733,519972560299795235629690440237427221430306),(1734,10551960975468025602070),(1735,1071983720075550921),(1736,1612345298225651719),(1737,21476384830),(1738,1612420065151172646),(1739,14094897809210108289103),(1740,1148554810150936802),(1741,108312969494662),(1742,1076486768202145926),(1743,981902380739747991),(1744,1026940575633997924),(1745,1148555359436914878),(1746,1040449725718405270),(1747,169876224393236),(1748,1914056232663302152),(1749,140203236311206),(1750,14094897809208564785231),(1751,1783486482179801134),(1752,175930383761463),(1753,1720444884026376251),(1754,136903694672053),(1755,140204712902863),(1756,140204712624301),(1757,140204712566957),(1758,2941239),(1759,8302034751047723458720),(1760,1837529677708247086),(1761,13960085613),(1762,194065480204296),(1763,534855084482612888824553029766),(1764,14905446625006944854050),(1765,127008761110703),(1766,981902380337037398),(1767,122408425186410819356295234),(1768,279249567927812104),(1769,963885232645791878),(1770,119688342092277903713206338),(1771,29058646076),(1772,125908041703600),(1773,31133418946813199999639560),(1774,900789750972801096),(1775,38386973864499874327928857),(1776,1540298698834763798),(1777,8191327264458147291289),(1778,131404995559591),(1779,63778253305456582278062212),(1780,436896998113927190),(1781,569517707998579934010404946054),(1782,564556275180358766082617671812),(1783,125909249466541),(1784,1860038328989687830),(1785,1121527164602957921),(1786,31133566520765790011670601),(1787,129757876101284),(1788,12618036868861838041110),(1789,129757876101316),(1790,972895731307823254),(1791,9187455948035270967336),(1792,1035923583082487959),(1793,1121527164602982497),(1794,3813571724292565617873350145786860462323998724),(1795,1544795152240623686),(1796,33249260510085932839911446),(1797,1544791303614152742),(1798,31133566480230643780583444),(1799,626466576952123676612821041328),(1800,32644723813297375276466196),(1801,7969961830873688367239),(1802,1531279404348022804),(1803,1603340847884836900),(1804,436900847009062934),(1805,1013431976446206112),(1806,15237433991081509568534),(1807,12617964804669589348377),(1808,1126026915805282482),(1809,3136275292689568866329),(1810,382843353668198422),(1811,7268863942938726662278),(1812,1261037034668236822),(1813,226503556505629),(1814,999919528296767638),(1815,175925551824927),(1816,12655038445049581330454),(1817,1148557008569802909),(1818,25692699239116721896177684),(1819,15237582615368918777926),(1820,436896998114123807),(1821,129757741736132),(1822,1071983720075485385),(1823,140204511650014),(1824,11363577188362316300317),(1825,1603336997177827369),(1826,8449626707038980866180),(1827,65289410679062857111486612),(1828,8449559153044570308740),(1829,8449581680390569533588),(1830,1013428676904648840),(1831,1544768760739938326),(1832,175926021627933),(1833,136903694557337),(1834,2924853),(1835,972895731106570390),(1836,65289410679057909309161607),(1837,4685909895567288754198),(1838,38386973864487229474463769),(1839,4685909895566818795545),(1840,36875853429412795251048468),(1841,1445702214193750041),(1842,972894631594926228),(1843,255041945254959775914255392788),(1844,30528992813381748808515604),(1845,279256165937201174),(1846,175926021529617),(1847,1720444884832075831),(1848,1950087779065298964),(1849,1333088032106094600),(1850,999917878962176135),(1851,170978085101599),(1852,3468235611326772363289),(1853,9335007374382420172932),(1854,8523224525002509721750),(1855,69219342056134121580953732),(1856,7969961829224420794503),(1857,29319919473868721944338457),(1858,127006881923183),(1859,215426352508498191853126098952),(1860,1396185707164639254),(1861,116561655931045),(1862,7859141737249454194841),(1863,76473782525637571384910005),(1864,1950128461331185702),(1865,1616862088905768998),(1866,38387195238940657773371433),(1867,136902687924377),(1868,1130525566757953671),(1869,1144037465621381325),(1870,968373436022988947),(1871,1071986467646464175),(1872,8302007728900203028615),(1873,127008962543780),(1874,279252317310787604),(1875,136903627448473),(1876,11437553330685045284889),(1877,999919528296767623),(1878,8707894651364618862789),(1879,4624924240484863793642370216673428),(1880,136903493345433),(1881,175933739221052),(1882,12618036865012607426579),(1883,68009493773195773224362134),(1884,140204712927439),(1885,14647174191377277050886),(1886,6936800029964349284500),(1887,1031424932129874068),(1888,9334867750697129189524),(1889,71637267500358471861739718),(1890,108210298300736012535848998),(1891,981901280825409620),(1892,13208364209366677250121),(1893,1040432680737775752),(1894,10330568524683177787400),(1895,1148557008503054436),(1896,21103644591356310488466181658901839906),(1897,16711950549),(1898,887308094182588581),(1899,71335072983966311997833381),(1900,123615801299355078483943430),(1901,981897982155882520),(1902,77078356124919273377595554),(1903,15237433991081979469849),(1904,8302034750497363517593),(1905,115465033918153988346667030),(1906,12618036865013211799574),(1907,140204712976574),(1908,1400671166997897238),(1909,28412966877252667945951263),(1910,31133566520765789206003734),(1911,255046176679795867854066466838),(1912,31133418915280303409061913),(1913,193522570108959),(1914,999919528229519510),(1915,7969961829224420925593),(1916,193528073035870),(1917,13134536697925339783204),(1918,824258248953766021),(1919,1860056471401291838),(1920,7859258841835083341957),(1921,4685909890619486232596),(1922,8301827550826086908040),(1923,1261030437329993745),(1924,1396163716931960851),(1925,950360688592978068),(1926,1139536614974202029),(1927,1071983720276877513),(1928,136903627546777),(1929,1067469673342738564),(1930,136903493329049),(1931,193520556646417),(1932,999917328870719511),(1933,1076477972109123718),(1934,69823804974946436332699782),(1936,140204444541154),(1938,16711606441),(1939,1013420430231543944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751765,get4 s2751765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37b60898ded1d19 0x3c7e2d885ab1361 0x3c7c45885a91181 0x16ec1d68aee9e3f) (w 0x9c43214f23827a 0x3ca634685fd0bf2 0x4c409b813f01f5 0x3cb64fd87ee9e57)) (q (w 0xf0275ec2db1d79 0x1b4e1ce82cf0da6 0xc4418780490285 0x4244778c148287) (w 0x3cbe2118c7491df 0x3cc61d6813d0629 0x3cce35785b30d99 0x281279ac7a90831))) (q (q (w 0x4ac0b34a0585a2 0x2e3e0da8b8e9e6f 0x27a634c1b518d1 0x6d4643409f836a) (w 0x33c60da8cf0990f 0x12372c1b50dc9 0x6d43744005836a 0x33860da8ce08dd3)) (q (w 0x2e82379c1b50de5 0x6d43784ba1836a 0x1d8e0da87628de3 0x1d7a3b2c1b50ec9) (w 0x6d4377475f836a 0x1bee0da86fa8ddf 0x35da4abc1b512ad 0x6d40a24d77836a)))) (q (q (q (w 0x362e0da8d8a828b 0x3722549c1b51525 0x6d41274dc9836a 0x35160da8d44849f) (w 0x361a07ec1b501f9 0x6d467c4d87836a 0x34c60da8d3099f3 0x3b42702c1b51c09)) (q (w 0x6d440f4ed1836a 0x6d60da8ed8903f 0x26b276cc56d0b95 0x219a79cc8730a86) (w 0x3ce679c85410ab6 0x3cee4c8854f10c9 0x3cf6378874d03fd 0x3cfe1d185b116dd))) (q (q (w 0x104432f8ba11021 0x20464f48b370946 0x2dd279dcf391e75 0x7344844f4181e2) (w 0x375c41a4f43934a 0xa0413b867e9baf 0x3d1e37287049e8b 0x1cc46c04f4980fe)) (q (w 0x36063788ba10ec6 0x3d2e4a78b231299 0x1b527a6c5a91a31 0x4c450e4f4f8b52) (w 0x1f7a7a9c0eb1ea3 0x26e400b800d0026 0x192c26c867a9eab 0x3d6637984649eaf))))) (q (q (q (q (w 0xf9c063804b0932 0x14844fb85d10052 0x1f5453685090a0a 0x20bc418883314ce) (w 0x3b6a3eac5a909d2 0x37227adc5990b0a 0xf0c1e38f5d8726 0x3d8634786169ebf)) (q (w 0x3d8e27e81510a69 0x166a7b2c6450d09 0xbba7b3c6c70d6e 0x3a44454f69839a) (w 0x6fc5e64f6b81e2 0x17e27b6c62b179b 0xccc65a4c85990a 0x50637481409edf))) (q (q (w 0xe327b8c12b1439 0x2cc27b9c25104b6 0x153457c4f758662 0x169c2d087ba95f3) (w 0x3de6147865e9eef 0xcb4481820316b9 0x43c1998cae96bb 0x1b8e56686e29ef7)) (q (w 0x39de1cd8e770621 0x3d627bec3771c81 0x7b46114f7f87ba 0xb3c09883109f03) (w 0x3e163478b489f07 0x11b4303889f0c11 0x10c244fc63d0c72 0x7341164f8780a6)))) (q (q (q (w 0x189c02e86249f13 0x10627c5c63d0c76 0xcaa20cc7bb0ece 0x4f43ec4767829e) (w 0x60c06781849f1b 0x3e460fa8b429f1f 0x227a5ffc1f517fd 0x1a3c30a4f9398aa)) (q (w 0xc9c70083289f2b 0x2fbe5f785fa9c03 0x38a27cbca6113d1 0x4c42934f998e5a) (w 0x3cd63798f349f37 0x302e19784091815 0x225e4ee8597112d 0x18227cec03b0805))) (q (q (w 0x3b543034f9f838a 0x18e412b8fa18c12 0x42c0bd4fa38c7a 0x3e9e09b85229f4b) (w 0x19ea7d4c11f11a5 0x37cc4dc8fab89c6 0x3eb631e86390c76 0x15aa0c1c14f0305)) (q (w 0x149a2b5c5a90262 0x22ea7d7c5a91c62 0x3fc1ea4fb19542 0x3fe0d3817d0216) (w 0x95c1658fad13b1 0xccc6f6410b84ba 0x29ec3044ded85b6 0x18e4130825d138a)))))) (q (q (q (q (q (w 0x37cc4ec4a7b8c7a 0x3eb631e863b1372 0x10c268fcd1f1c3d 0x8cc35485470aba) (w 0x27643138f8b0c4a 0x42c31e84730c76 0x2b8c29a410b9f5a 0x2126164884895c7)) (q (w 0x17ea44bc377112d 0xed27c5c26f04e6 0x97431d8c1b1e4a 0x9864ec89dd04c2) (w 0x11de16d84770655 0x10fa4eecf2513b1 0x24bc53d83e1175e 0x1f5c5e48bcb1f06))) (q (q (w 0x25241ce8e1f0fb6 0x2624274840f13ba 0x15744cd88711356 0x18ec2a985610a8e) (w 0x9844f089d90c72 0x21224eec10b139e 0x26241f08045808a 0x26ac3ca854b0f5e)) (q (w 0xe74158856b078a 0x158c1648ba89093 0x18e4239846d0c76 0x27142a5889e88db) (w 0x21c42b588491356 0x266c4dc82b108da 0x1e543d7804488e7 0x3e4c4e283e11f62)))) (q (q (q (w 0x266c15889890ace 0x278423989490672 0x26e40ad89d904c2 0xdd43b2404593ba) (w 0xe4468c484986e2 0x3c450e811f065a 0x26ac23b85a9125e 0x266c4dc80450a96)) (q (w 0x277423989490672 0x1164ec826113c2 0x2764022846d10e1 0x225c615404593ba) (w 0xb6c08f892f0a4e 0x11b61588327065a 0x282451689f913d1 0xe441e2879108e7))) (q (q (w 0x15ac4a4833908da 0x21c44c485a9081e 0x15042ad85571356 0xac44ee89b9008a) (w 0x27844ec810b139e 0xfb4698404584c2 0x7e45078ab308db 0x1e4c1b883750246)) (q (w 0x3d0450a8a870f22 0xac44b5862f078a 0x3c4167810b139e 0xcfc304892f138a) (w 0x18f431c86a9046e 0x1b4c09488ba88ef 0x2524158892f112e 0x15ac19f86aa8ad7))))) (q (q (q (q (w 0x25241ce84771336 0x9844f08045194e 0x4341c7426193b2 0x21c21c7c2ff0606) (w 0x276402282611ca6 0x98604b845a808b 0x11de16882d319e1 0x35c406e8ba11ba9)) (q (w 0x5a428885d907be 0x1cb453685fd02ce 0x1d3c3ab89fb15b6 0x17b40e6822d0ea2) (w 0x24bc7d18079138a 0x18bc19d833510e2 0x42c4e782b112d6 0x1e46e8456b9226))) (q (q (w 0x153c37c89aa8c5f 0x7d41ce862f10e2 0x26e44c4856b1292 0x19ec25f84e309c2) (w 0x273c15886390c76 0x95c16589130216 0x1a8c352856b84ba 0x1d7a317c9d9008a)) (q (w 0x1534130463d8cba 0x1b4e1f08cc684c3 0xcba37cc6e90e3d 0x2a9a38fc391023e) (w 0x18ec7d548718562 0x103c64448978c72 0x1f67a3807c913f 0xe442cf84bf1559)))) (q (q (q (w 0x26e436e86db0cf6 0xb2c31789e1112e 0x18ec31f8257008a 0x116158863904ba) (w 0x27fa12bc13d1419 0x1e4116462f8256 0x22ee02e8e80912f 0x227e5048adb113d)) (q (w 0x10ca489c765102d 0x1a944ec492f80ba 0x27824a4c0450466 0x1a8c18e856b0dba) (w 0x85431d863f0d4a 0x42c022825d1292 0x1fec65d404593b2 0x2bcc7c1410b96b6))) (q (q (w 0x18ec022867c84bb 0x44c18040458c72 0x289c47686d48ad7 0x16a4098839d1c62) (w 0x7f4378874c8c73 0x289c3098b248c77 0x18e42d48e311f5e 0x10fa31fc131073a)) (q (w 0xf1a4a4c5f917b2 0x1ca479b496b849a 0x31241e34989878a 0x23b651388ec9337) (w 0xbaa30ac7ff0c29 0x15c21949ab839a 0x26e61f0850a80af 0x3e6a4e2c0dd1a61))))))) (q (q (q (q (q (q (w 0x48c0b149cf8b52 0x277616a830e93b3 0x27862d6865b0d99 0x287607883e119dd) (w 0x103c27785b30a41 0x2a1e678861a94f7 0xf1a553c6f11b91 0xae41164aad9b92)) (q (w 0xfac2fe4af38392 0x130c2ed4b25839e 0x2ebe1cb8db29753 0x1bc20a2c0cb0289) (w 0x111a5ecc16900da 0x7cc5d04c2b80f2 0x4bc3794c898ebe 0xf7c21f4ca7824a))) (q (q (w 0x7fc37d87489977 0xe841cb87629d03 0x3d1e6888d569e83 0x3e927c9c6870c2d) (w 0x289c4434f9b811e 0x2e827d1c5ab027a 0x4440c04fa5827e 0x50c00287209f5b)) (q (w 0x29961f08a648e43 0x299c7be869116d9 0x3e45d04fb18ef6 0x3ed60e487629f67) (w 0x329c37984170a49 0x224c2c889d29f6f 0xf9c2824fb9936a 0x35e08280d69f77)))) (q (q (q (w 0x3ef6097806502cd 0x8a411682890401 0x3f0602682289f7f 0x76611481d90455) (w 0xbca1e0c2910781 0x3f160e68fc386ee 0x1faa7e3c0f11149 0x4ac4524fc9802e)) (q (w 0x3f227e6c0f11f97 0xbca7e4c00d0026 0x3d027e7c37503a2 0x137c2294fd195e6) (w 0x3f566e483be9fa7 0x2b2a7ebc0870f6d 0xcaa7ecc10d0666 0x102c7ac4fdb8666))) (q (q (w 0x3aec3af4fdd87c6 0x3f7e1aa881a9d77 0x18a265cc0451971 0x7c0134fe18422) (w 0x21d4199894c804f 0xad615a875e9fc7 0x3f960e3837505e5 0x11921d3c6b1074d)) (q (w 0x1b442518fe78d5e 0x9cc3214fe98daa 0x3fae0e687ef05e6 0x73416781c703ad) (w 0x1ac41a786d09fdb 0x3fc63318ccc9fdf 0xad27f9c6450c19 0x164444842b58576))))) (q (q (q (q (w 0x164444442bb9366 0x19143074ff59302 0xa2403e82289fef 0x217c5d0875f056a) (w 0x1f642f8cf1044e 0x206a0c9c193077d 0x3faa15ac30f06b2 0x10447ee4359901a)) (q (w 0xd7454a481b87ba 0x6f413e8cd51646 0x11435a8c9b1fee 0x3f060218fc0952b) (w 0x149402480410451 0x3d041e14fc19f82 0x185a7eec1c705ce 0xdec1794feb99e2))) (q (q (w 0x198c36e437b838e 0x3fee33186269ff3 0x1a42214ffd8be2 0x7d430e4fff8822) (w 0x40060a587b68c3b 0x15f42c68eb91f91 0x3f260228927126a 0x344a801c6950c0d)) (q (w 0x3ff44954d13826e 0x274a802c929126a 0x401e0f681f51ffa 0x24a44958a3b1bf5) (w 0x98e0228262a013 0x2d12055c0450155 0x1141bf4b45808a 0x2e0e0228b8286ff)))) (q (q (q (w 0x2cba566c0451599 0x1146624b2f808a 0x32fe0228cbe998b 0x25da481c0451205) (w 0x1140064977808a 0x4e0228012801b 0x32f200bc045002d 0x1146834cbd808a)) (q (w 0x29560228a549a0f 0x29f2365c0450d95 0x11476e4a7d808a 0x34160228d049dbb) (w 0x3db2371c0450dc5 0x1145e64f6d808a 0x1160228b5c979b 0xc3a15ac2d50569))) (q (q (w 0x186c330868f0532 0x3f7a5aec1f50c3a 0x31c0a04fdf85aa 0xac4113500b90be) (w 0x403e00687eaa01b 0x1b8a808c3990ec5 0x5c3df46e39962 0x5c3db4cb1801a)) (q (w 0x3ed63788fb4a027 0x3400b80130f81 0x405e34a86daa02b 0x2e72066c1870199) (w 0x2934772501994ce 0x407604c8e4ca037 0x403a726c5ef1c99 0x1822807c0170026)))))) (q (q (q (q (q (w 0x6f4181501f8c92 0x5c3c750218382 0x331475e478f801a 0x409616e8952a047) (w 0x2172811d0230602 0x40a648d902781e2 0x7f27e3cfc710a5 0x4c80941fd9ae2)) (q (w 0x157c43d5013801a 0xdc41ba876290f7 0x21a40788926a057 0x157c04c8a82a05b) (w 0x19bc2c68eda9507 0x19ac597502f9646 0x40ce2088524a063 0x4c00680171155))) (q (q (w 0x40762af901ca06b 0x393281bc5ed0bf9 0x40941814e4d8abe 0x1ad4371503983c2) (w 0x214407b885a8dc7 0x3c4435503b973e 0x4fc819503d9252 0x2b6656c8878a067)) (q (w 0x40845f486e3165d 0x3a8a371c2db1d7a 0x2b346a8503f83c2 0xe1675e838506fe) (w 0x25be0df896f0655 0x6026a8c2091fb5 0x22927edc0990abe 0x30344935041827a)))) (q (q (q (w 0x41160958162a087 0x98a551c14b1545 0x3f1a823c2c1058a 0x4ac7144fc785ca) (w 0x41261cf8a929c53 0x3f6a825c1e11ee9 0x8f2726c0991c9a 0x12dc2e54eb39d66)) (q (w 0x112826ccf31836 0xa8c5974045959a 0x13647ab86c70d0a 0x4c3f5504f8c96) (w 0x5c00980188fd7 0x318442e5051801a 0x6fc19588cc98c3 0xf6c80e50538382))) (q (q (w 0x4006800894ca0ab 0xbaa066c2d30199 0xf1a82bc37503a2 0x4c3c7505984ce) (w 0x32c60098cb08f1f 0x234282dc2db1cf9 0x7fa82ece7d0d3a 0x3c2468982918522)) (q (w 0x41868238244a0bf 0x7fa831c6b904c5 0xf8c7bf5065852a 0x37c07786f29eff) (w 0x2cbc150823ca0cf 0x41ae1068242a0d3 0x3fa232fc2990cbd 0xf4447a506d8de6))))) (q (q (q (q (w 0x41be5338fba91eb 0x39f422782e120c1 0x1482227c20b20ba 0x39f44754c8b9916) (w 0x103c64550618382 0x400e32290029917 0x21ea838c28104c5 0x419436a487b8352)) (q (w 0x1bcc47a50659686 0x23d61f183e11efe 0x6f44648bd311e5 0x3c7678e8628a0e7) (w 0x21ca83ac6a51179 0x41d283bc89901d6 0xe144f250758b76 0x41e6352838585b6))) (q (q (w 0x24c2530ca611dc9 0x41cc83c907b9e4a 0x8f413c8acca0fb 0x1b8c4f1507f864e) (w 0x420635280d913ca 0x21da841c5ab1179 0x2bc4842c89d01d6 0x2bc606c83091986)) (q (w 0x24c2840c59f2101 0x4204821903b0776 0x410e06c907520fa 0x41d606c8acb13c5) (w 0x60277ecefd10c1 0x322c030817b0bca 0x27447ed898b07c2 0x271c2748efd20b6)))) (q (q (q (w 0xe8c7f4507d9d7e 0x41bc516900b0de6 0x1f8c3f08b630096 0x41f44dd8b1914ae) (w 0x41dc07580f501c6 0x25c44e390751132 0x3afc821830909d2 0x3ac43c504381b2)) (q (w 0x3ac434507590a6 0x3c94821507d911e 0x42065368b18a087 0x112821d04320f5) (w 0x218465f508797d2 0x23744f290772113 0x237606c82db17d2 0x17cc35080d307ad))) (q (q (w 0x2b3446583270416 0x77c57886bd197e 0x41e446e8bd317d2 0x237606c82db1d7e) (w 0x2374578c6a51261 0x237606c90732086 0x3832821c5bb1179 0xb6c7ed898b1a86)) (q (w 0x416c4e88ebf138e 0x2c626a1c4e91dfa 0x3f6e2748b999732 0x22f483cc5bb1ee1) (w 0x350c846c8732117 0x41a26a1cfdb1376 0x41544c542fd85fa 0x7142f68e0d158e)))))))) (q (q (q (q (q (q (q (w 0xbf48258f75138e 0x214551820913c6 0x40482d897313a2 0x23cc2748efd021e) (w 0x143217ecfdb1376 0x4232551c3e70142 0xbf646e8d4305fa 0x2b341bf81db05fd)) (q (w 0x25cc10483270766 0xb6c1c28105022a 0x41617e89e511e6 0x23cc16d8efd210d) (w 0x21846a88972822b 0xb6c08a810f0202 0x1b8c2ba8d9e822b 0x140c2f989e30d42))) (q (q (w 0xe1675f82db0a3a 0xecc371cb2f13c5 0xb6c1c2820b064e 0x23cc16d908711e6) (w 0x4721c2c6bd1d7a 0x147428180cf02ae 0xbfc47986e2823b 0x4740228cb503b6)) (q (w 0x27940828115070a 0x41616d88f305fa 0x18a208ac1472001 0x3c94082411d8bd6) (w 0x3e1c1224105a0f6 0x98c162844f05fb 0x234435482ad0966 0xb8434e832d1432)))) (q (q (q (w 0x7745fe43858656 0xce41988930889f 0x189a082c1050dc7 0x301450d48d18cce) (w 0x387a46ec4e90a16 0x37a445e4bfd9c16 0x354671c88bc9a87 0x1a026cfcdd30d05)) (q (w 0x1b141608dd38cda 0x41dc6094e0b965e 0x3eec7f44e0d90e6 0x3d43f186f314ce) (w 0x343c2d487d5176a 0x13a41ce8fdb1632 0x16a471889f69d7b 0x262c82a8cec9d7f))) (q (q (w 0x33b64fb87d10fa6 0x17bc4e8901d1941 0x27948118d6301b2 0x382c676859f0b76) (w 0x15f42c6882909a2 0x3832650c5f511e6 0x4f42748ca10b22 0x13a480d8b9c9943)) (q (w 0x278c65089ba99db 0x4f46f4894b117a 0x4144a584e9117a 0x358e5338a2a9943) (w 0x4f445e4e0b8efe 0x7846528be09dfb 0x410c63d4f75938e 0x3dd64f18f7501b2))))) (q (q (q (q (w 0x16fc800c58d1051 0x116a80dd0390b8a 0x262c52384cd0842 0x15f42c68c8f1052) (w 0x25cc042906b13a2 0x279480d80d9021e 0x173c4f181e11eea 0x3832478c9c711e2)) (q (w 0x278c2c888f109d2 0x3dd62748d4291e3 0x100a478c8f11376 0x3bf4478501b8922) (w 0x23c6082894b1942 0x1eda650c13f1d79 0x23c275ec08f010a 0x2fc42fe48f18d4a))) (q (q (w 0x295c0718ca097e3 0x1f3c34788d29943 0x5860b087da91a7 0x182c304803b1e25) (w 0x16a42748ca09e27 0xb740ed82629943 0x408e1bf8301060e 0x34f63ed82b11a79)) (q (w 0x5a81cc1311d7d 0x141282dc57f0b1e 0x23c45784c97992e 0x2bc681c891a91e3) (w 0x41a61ce8a311179 0x16444f1506b9296 0x4c42748e0d20f7 0x297419f89bb10e6)))) (q (q (q (w 0xcfc082894b0436 0x29348194e0d91e2 0x17f2526c4e9173a 0x3832469c50511a6) (w 0x21cc09884e91a86 0xcfc4a5821b14ba 0x27426a1c10511e2 0x29bc0b34e0d8c56)) (q (w 0x7fc12481d494df 0x1d1c3a6831511a6 0x1f2c3788bc90fea 0x33b45ce8a4d0f9e) (w 0x24820eac4e907c2 0x28c44524249989a 0x3bc0ea82488e8f 0x216c098821b01be))) (q (q (w 0xd342748c131262 0x86c52e885b0262 0x249c47881051236 0x22920eacd431252) (w 0x246c0ea88d38736 0x11120eacd43020a 0x1d1c48d4a319796 0x247a3a3cd43020a)) (q (w 0x387c0f6840918e6 0x1f145e48a09062a 0x4012526c1310f9e 0x1c940f68a091dca) (w 0x20e403a81671802 0x17d409884e3200b 0x4c40d59004a10f 0x1840568838a00b)))))) (q (q (q (q (q (w 0x3cdc5108d090562 0x1e443928743078a 0x27dc76f88a50fb6 0x4c4274859f0bc2) (w 0x19647038ee4815b 0x17c436d892b123e 0x178621b86950bd6 0x1a0c334905b0fd5)) (q (w 0x163c305823703c6 0x14141ed90870afe 0x24d42748437149a 0x40ec80280ad0bc2) (w 0x297442d813109d2 0x24d435185f50436 0x1d1c52685091262 0x297442d84e9086e))) (q (q (w 0x41448d821b11e2 0x9240ea8d43124e 0x234c6a18931124e 0x2b66a181051236) (w 0x2b42748de91149 0x23c452e885b0262 0x350c082891b0436 0x20044198c5c815b)) (q (w 0x196c29087d716aa 0x2e72082c4150b6e 0x38fc4e841d595aa 0x19bc59142498b3e) (w 0x191c1fa860e8aff 0x1d1e2e288288bc3 0x9244fb47eb8b7e 0x2e743e28a0919da)))) (q (q (q (w 0x15b42cd424989d2 0x23c61f08c9691a7 0x28861318bcd11a1 0x2f244008f950621) (w 0x293677287db0fae 0x29325e6cb9f1825 0x33cc59183910cb2 0x12cc82382fc949b)) (q (w 0x39f482e82e11432 0x74c55f42fd8416 0x3426033816499db 0x116422e84ab0869) (w 0x350e51382ec886b 0x226230ac6151061 0x21ee06c80f710f6 0x7b41058cc113a1))) (q (q (w 0x3e5664183d49c0f 0x37d2802c0f71fb5 0x2ae47be4df589d2 0x293c4f4505b96da) (w 0x22fa527c4e907c2 0xa7c10c505d9ee2 0x3dc62d58f708433 0x421e2d5839b1dd5)) (q (w 0x2f24685508d917e 0x4236846894ca11f 0x25ca848c1e30479 0x25ec45e509385c6) (w 0x312662483c292f7 0x278a84ac3430775 0x17ac79050979e4a 0x426e5598f7ca133))))) (q (q (q (q (w 0x283c79289631299 0x22fc09581630e4a 0x2b484a887501e2 0x2d5c443509d93c6) (w 0x4c460f4a2f945e 0x42861cd8a14a13f 0x1a8a851cc2f10b9 0x425c84650a58ace)) (q (w 0x4236056909d137a 0x425e4358e971305 0x427620b84151eb1 0x3e6e7cd90931cf9) (w 0x2792742c4091d09 0x421c45e5069a0d2 0x75c0108442a127 0xdd41b88bc91796))) (q (q (w 0x142c71a87cf0f96 0x1dfa0ebc2cf157e 0x13a46f44abfa136 0x16ac7748886a137) (w 0x2a465488310a14f 0x429a854c8871179 0x424c4a550a7827a 0x42b6220877ea157)) (q (w 0xb3c27490af8622 0x33b61f58ceca163 0x41943e286131c6d 0x13a43ea85050daa) (w 0x1d241ce821b16ca 0x3e475f813f0dd2 0x141271bc0ad01ca 0x42d63bf90b394ce)))) (q (q (q (w 0x20ac2fb50b789d2 0xe7485b8e3715be 0x41945ab8b369057 0x11943ea81051fd2) (w 0x416056821b09d2 0x279271bce4f13ed 0x164444c4e4fa086 0x4234056906581ee)) (q (w 0x25dc4f250b79376 0x22f443085bb011e 0x282477289d105fa 0x262c1f0850b0f8a) (w 0xcdc47984e90a3a 0x27941928cd485fb 0x2bb401e85bb0486 0x137c80e8861117a))) (q (q (w 0x23cc17e80991c9a 0xbf619b859f0bea 0xbc6563868f05e1 0x26ec43982fd2119) (w 0xe7485742fda16e 0x33ca4bbc2cf09d2 0x39dc45e4e4d8722 0xb3c2c8889906ee)) (q (w 0x423405682fd1296 0x15f480042fd9376 0x42be2578828a003 0x3aca85ccefd1295) (w 0x22641bb82f1038a 0xcb403083910b22 0x2b6c5e58e070886 0x1f143e5879b0ef6))))))) (q (q (q (q (q (q (w 0x262c1f0850b0f9e 0x147c08f84e91d6e 0xbc2759c33720ca 0xfac0e9850b1572) (w 0x4ec09a84650de6 0xddc55185b50b72 0x6b444c884b117a 0x2ae64b884e90352)) (q (w 0x42e44398eb31375 0x26ec17e90651572 0xbf6439908d015a 0x2ae60fd84170f65) (w 0x274217ed08305f9 0x322e0308f9b1916 0xf6c1f0901d1315 0x27dc3e98a670a16))) (q (q (w 0xbf44dd90b709d2 0x322c0bd4eb390e6 0x13a485c833712ce 0x22640d480d905fa) (w 0x21ec4c583e101ee 0x21cc4dd8eb3023e 0x1a74667417b815a 0xcb44e883911cfa)) (q (w 0x14847038409081e 0x1f145048adb145a 0x279427483e10a16 0x14840e9906c90f7) (w 0x1dec5048a2d05e2 0x13a428587cf0f8a 0x41544f28971015a 0x226442583771546)))) (q (q (q (w 0x6b41d1813b026a 0x262c75b88bd0352 0x2b4274833710f6 0x21cc85c89e5023e) (w 0x5ec75989bb05fa 0x163475c882882f7 0x5ec84682f18afa 0x2cf444c417b9376)) (q (w 0x2a8e7ba817a92cf 0x6343c8873f0345 0x1cc4057831b031b 0x343c3788ba10ec6) (w 0xe8c09d837506e2 0x69c42588bd1e7e 0x2794802889912e2 0x412057c0f901ca))) (q (q (w 0xe7441583e71a1e 0x3e4378874d036a 0x4fc082c0ad01ca 0x3640578565156a) (w 0x173c4b8851d0a06 0x68e05689e5023e 0x22f418dc3a31a31 0x40420d1c9e50346)) (q (w 0x19a433e47318726 0xb142cc85851052 0x11407b88990c9a 0x22f409e894b156a) (w 0x47c479908d015a 0x161444c473f8346 0x2bb425f8b1f1592 0x24e44e88a4f1316))))) (q (q (q (q (w 0x2ad4022864d058a 0x23cc84680ad1296 0x1cfc0d1811f1dfa 0x21cc17e817b1546) (w 0x194c83f8a7882f7 0x33cc5668323064a 0x23c0f185bb13ca 0x252c55a8861117a)) (q (w 0x42c20d1c59f11e6 0x68c0f1c8bd0736 0x19bc4e841a3938e 0x15f42c68c8f1052) (w 0x3adc4c58e4f1646 0x427217ecab50b3e 0x65c292809d0142 0x1cf40668a0913a2))) (q (q (w 0x20a43e787c50cde 0x2c8c2be858d0a12 0xddc2dd85b513ca 0x6b444c884b117a) (w 0x2b427482fd0352 0x167c846887312e2 0x2b485b81a303c6 0x26ec846817b10e6)) (q (w 0x65439c8508819b 0x226445e8377033a 0x33427490650b22 0x3364dd908d015a) (w 0x2744290840f1315 0x12cc3328a091506 0x1344284867b0f8a 0x163444c882901ee)))) (q (q (q (w 0x13a432285910afa 0x22620cec9bb10e6 0x6720d1c59120b6 0x5ec4e380ad019a) (w 0x67684180cda11a 0x47c06c80af0ac9 0x22f41d18a571e9a 0x13a428e85030d92)) (q (w 0x67406685cf015a 0x4242057c873156a 0x80c43082a3011e 0xe2c5a280451dba) (w 0x2b34826404591e6 0x29e432981a98b0a 0x27944b388f3008a 0x14744a58ab5015e))) (q (q (w 0x21cc84680ad09d2 0x3342e7817b138e 0x411c49b4045833a 0x20f2057c383168a) (w 0x19140578d2f208e 0x2b48498044815f 0x4ac6094045819a 0x3c427480cd917a)) (q (w 0x3d42022c0ad008a 0x4c44bb417b81e2 0x78e83c88b2833b 0xbf63ed8bc91d11) (w 0xc8e4a0909510b9 0xc8c27490b51d11 0x22ca2b2c0f11e4a 0xd0c56c817f0ac2)))))) (q (q (q (q (q (w 0x16d642980f701b2 0x16a42dd8565023e 0x159602280ad01e2 0x3dfc819813f05f9) (w 0x217c07284e90aca 0x3c9419185b30b6e 0x11405680f10b52 0x2924729885285fb)) (q (w 0x2b4078804505fa 0x16d217ec5bb0b52 0xe7471b811f027a 0x1147928323059e) (w 0x159617e80ad01e2 0x42942dacc2f0089 0x11428e8503086e 0x22b239cc5650b9e))) (q (q (w 0x24ec167873fa14e 0x11474b8f251057 0x20f639c8565015a 0x41484b80af1eb5) (w 0x3c9442e8ebf027e 0x1ce441e885710a2 0x217c07b8045211a 0x159417e80ad01e2)) (q (w 0x10fc262807a815f 0x1eb438284650886 0x33b422086e50de6 0x147c42f8f7f03ae) (w 0x16cc4bb813f026e 0x2b410d84e90b6e 0x1147928323015e 0x41679288a680f7)))) (q (q (q (w 0x1ec0ce85bb008a 0xf4203dc0af015a 0x3bac42941d78de6 0x3c9419180ad073a) (w 0xbf603d85b5008a 0xbf483c817b0209 0x2bc02280ad00f6 0xbf652486a280f7)) (q (w 0x229a03dc07b008a 0x1ec0ce8f2520f2 0x1ee02280af015a 0x67635283432149) (w 0x3c9449d8e9710b9 0x2bc5cc807a8647 0x11843ea407b89d2 0x163465840af9fd2))) (q (q (w 0x253c4a08eb90afa 0x4234022807b1e4a 0x118679290a287a3 0x173c230815b2149) (w 0x1474281843707a2 0xc8c02243d1808a 0x313449d432387a2 0x412230cf251282)) (q (w 0xc8c07884611ee2 0x41602280ad07a2 0xc8e4df909510ed 0x40ba1e8c5912075) (w 0x1a8c43485dd0afa 0xc8e1918c2f10da 0x11862cf86591645 0x1f4c3fe8b731d92))))) (q (q (q (q (w 0x103c27483e12166 0x28bc6178852898b 0xb3c19182fd081e 0x173c21b819c8647) (w 0x423403d81050646 0x140c28e8045015a 0x214c74b88ac833b 0x423419190a7033a)) (q (w 0x414167807b008a 0x4284460419d815a 0x42b47c143238262 0x167c1918cf30722) (w 0x4140ce80f102f6 0x423405684e900f6 0x41656d829680f7 0x148a0bdc1cb1fd9))) (q (q (w 0x4fc55c419d9712 0x7341f08abc8647 0x2f247ef817a8acb 0x2b7a0bdc7cf0f8a) (w 0x141447a8f7f105e 0x1c1655d85088b6b 0x1ce63bc8ad516d9 0xbbc0e581d702f5)) (q (w 0xb3c3e7877b05da 0x98c3398eda82f7 0x1fc43ac810483af 0x17b40e685fb0ff2) (w 0x283c15a4105859e 0x1b7425b8cf2856b 0x20046b046738d6a 0x1f4c3eb89fb1796)))) (q (q (q (w 0x24a45df8b370bda 0x10dc27488fd124e 0x2efc6b947d5881e 0x32aa41ec4371252) (w 0x3e5c30e48f5827a 0x1b7467986590b3e 0x1e8a30ec40f0d6a 0x13a45d949679e36)) (q (w 0x2b1a527c0f112ef 0x15962b28a838d1e 0x1592551c16113ed 0x3b922b2c1cd07c2) (w 0x15f43c7416182c2 0x4ac2dd8aa2956b 0x2aee1e58f7e9573 0x2b262dd83ad1c6d))) (q (q (w 0x1f2c3bd87f50fdd 0x15b48074ad98f9e 0x2cf61f08e1095db 0x115a5c4c6650c55) (w 0x2e660038051080e 0x2b3239cc73905e5 0x157449d4c8b8c9a 0x158c4824cab9282)) (q (w 0x19943414ccf90b2 0x2c7c332867a99db 0x2e2c1f64d619052 0x15b44144b8b81f2) (w 0x2b2609e8ac89ae7 0x381e09f81f30339 0x2b22708c21112e5 0x2a0c5c54e4f859e))))))))) (q (q (q (q (q (q (q (q (w 0x2ba729c0f907d6 0x3e40da8f3508be 0x39f60438972815f 0x3a5e1fd81e70c15) (w 0x2ee44008b25052d 0x17b43bf878313f6 0x1a12759c2cf039a 0x3ade3228f67091a)) (q (w 0x2a7e4868a9f1231 0x27e0cb80a1013d 0x1aca050c4df1ec9 0x4c3d24f1b839a) (w 0xbca7a6c017001a 0x107c5c44f758ee6 0x33b62678cec9713 0x1a927bfc64b0d09))) (q (q (w 0x3e6e6188f97868a 0x1a1429084091d85 0x1dd422082b10fa6 0x16ec1d180f706ee) (w 0x164426f88bd1132 0x1a8c49889bb039a 0x3b0e27485031492 0x40327efc6651eb5)) (q (w 0x2e24676875903da 0x17ac2fd8f5b0ff2 0x30c43208fdf1be6 0x3d6c34a8b289fbf) (w 0x40144288fdf0d8e 0x2ca6618885b039a 0x7b415885eb17dd 0x2e2420f8ced0c4a)))) (q (q (q (w 0x19042c288290cca 0x16146b04fdf8b32 0x401444c85991fbe 0x3b0c5948931039a) (w 0x198c3268edc9653 0x215c43b8d6194f2 0x166a761cc311f36 0x15b47ab8fdf0e8e)) (q (w 0x1ad471f866314f2 0x3b0c49889e5039a 0x295a3a3c5031652 0x2ca62748bb31f9a) (w 0x2ca252cc65914b1 0x40b40f14b298b52 0x56c6268b2903c7 0x24c4078908a9d87))) (q (q (w 0x19943b74ec39d86 0x3b744604f578cc6 0x16147ab8df30386 0x3f7e3318edc9f9b) (w 0xddc7e6887d113a 0x1f3c095877b05e6 0x73407885091826 0x3f7c49a4fcd89d2)) (q (w 0x192c7e68fed9192 0x3c1c4274fcd8c9a 0x98c26c872f09e6 0x14243338f570f9e) (w 0x1adc35c80f11be6 0x1b1c47d89350d2a 0x3f362748fcd14f2 0x3f344df88e31ac1))))) (q (q (q (q (w 0x3327e6cc4d1f36 0x3b0c7e6893101e2 0x38fa066c4e90e8e 0x1a4a2eec6b50bba) (w 0x1a4e7fa850906ee 0x56c07885670b9e 0x2484274851d0a06 0x7bc7f787628e8f)) (q (w 0x20cc5b282eb20ae 0x1f6c5aa8bc90ef6 0x1bc438280af166e 0x381c1ce81cd1716) (w 0x4dc27482cf0b52 0xcec41540af9d7e 0x7343a388631492 0x262c49086a50d46))) (q (q (w 0x35844e540cd819a 0x3e6c43589b31652 0x271c4738c31189a 0x3f7c4604747819a) (w 0x1de439690451142 0x3fb40e680f105e6 0x24d435b8f1a9653 0x19f426c86631eae)) (q (w 0xe2c13c8b9f0d0a 0xdbc2748b290c9a 0x1de456a8a2a9653 0x7345c5c0f105e6) (w 0x3b0e83c88a49ac3 0xf1c31582b11629 0x2d143cc8667041e 0x3b0c1b78b9f2102)))) (q (q (q (w 0x3b0e1b78d611192 0x78a78dc2c30d05 0x31346188b291d86 0x11346d541e38d46) (w 0x3b9c76e8b77063a 0x34f43414b298cc6 0x18ac204844d166e 0x21445a28667041e)) (q (w 0x216c5948877200a 0x3e6c0f18a4910ae 0x13a461886a50d46 0x411445e41e386de) (w 0x3c417987790e5a 0x9e433e444d839a 0x3bac4a54d3d8c9a 0xe4445e8d3d1dba))) (q (q (w 0x38fc3318ee70b3e 0x22f2761c8f30d6a 0x3f361b78eeb9e7e 0x212c05b80971e09) (w 0x1dd415882bd19da 0x22647b983a301ee 0x26ec2c8881d117a 0x3bac439893106de)) (q (w 0x7342268ec313ca 0x78e1b781e31262 0x272c226d0791169 0x3e6c81e886b1652) (w 0x239c61886a50d46 0x78e3a381e3138e 0xd14167873f148d 0x198c69e8edd1276)))))) (q (q (q (q (q (w 0x22b239fc92111ae 0x218c0788747a0f2 0x1dd649086a50676 0x24ec1a280af148d) (w 0x33439f898f0eea 0x24844c186a50d46 0x78c4c5898712a2 0xa6c0c640af8c22)) (q (w 0x1d8c3998be51542 0x4ec37880051b92 0x426c1ba83711a1e 0x40142d483a31e7e) (w 0x22f4066c0e501f2 0x6360488e7c8277 0x19f20f1c6651c79 0x1c041774733853e))) (q (q (w 0x132c2d085d28e7f 0x27ac65387c308ca 0xfac1f38f0702c6 0x2b1c39387d30fc6) (w 0x3c40e685ed0882 0x25e443b89cb13aa 0x14023bac4e913be 0xc6456686a1002a)) (q (w 0x193435a8585209a 0xc643504b2994f2 0x166c2b6856f19e6 0x1dd435a8b29092a) (w 0x147428186a50676 0x41218cc5cf0be6 0x30c43ba4e3d9ca6 0x73471e4775931e)))) (q (q (q (w 0x158c4c189851276 0x1a8c53c83450c82 0x13a418c87750d4a 0x263c2ae89be8633) (w 0x38f62ae89b48eeb 0x1fd482287ef1169 0x1f3c3e5872f0ef6 0x1dd453c86410a12)) (q (w 0x13a43518a4901e2 0x291652283449cfb 0xc6605783191cf9 0x2b342cd856d19e5) (w 0x157432683451652 0x1a8c53c84951512 0x232449089350d4a 0x17cc28e85030632))) (q (q (w 0x3c45d94319815e 0x1424066900a9653 0x282456a8fc113ee 0x1fe43f887f70eb2) (w 0x13a42d48b2910be 0x19ec3568a58819b 0x3342fd86410d8e 0x17b40e684cf1ca6)) (q (w 0x21ac43788511eb6 0x16a42748b2910da 0x113443540cda00a 0x3342b3444da07a) (w 0xc2428e85030b9e 0x336352833b0d46 0x1dec3fa8fb706b1 0x1c143e787cb05a6))))) (q (q (q (q (w 0x2b1c1f383eb0a12 0x3c427481cd0bda 0x257422087d306b3 0x3c427489b3136a) (w 0x260c0e686928bf7 0x292407885fb0aba 0x2bc27486a3019a 0x3acc7c840cd8632)) (q (w 0x260c4c2893b073a 0x1a9452286a28bf7 0x29165318f908d27 0x2966167839d1efa) (w 0x2bc0668f9b0bf5 0x3f447f440cd8632 0x5743788759145a 0x1f8406f812f194e))) (q (q (w 0x2ed41f583e70fda 0x325c2ea8bb314ae 0x16a427486c70c82 0x3fa41ab82d88bf7) (w 0x41bc3b08a2d000a 0x37c077812f194e 0x295c5da87e30fc2 0x17b427485d51766)) (q (w 0x162fd86ad0b52 0x1a8c57e855d124e 0x247449683090d4a 0x2a2435142d98bda) (w 0x24a416c8af110b6 0x24ac16c86931242 0xc6406689211252 0xe2c0d440cd815e)))) (q (q (q (w 0x3c481d887710ae 0x13a428e86c50d66 0xb663358edc8353 0x6a435a8b8b10ed) (w 0xc662e7836f039a 0x22d21abc4cb0ba5 0xc64435903d1ee2 0xb6218cc6a50676)) (q (w 0x261216ccb450716 0x1fd470b44cb9c7a 0xbcc35987770c82 0x3b3c4d945fb839a) (w 0x1ad407884cb0bf6 0xc6435187751492 0x3341b780af09d2 0x17ee336867a8633))) (q (q (w 0x28245dc8fc10281 0x1dc43bb83eb05a6 0xbcc63d8ac71cc2 0x73479f85a909d2) (w 0x1cca3bacd6110be 0xcec42942a98552 0xdbc6b08f3f0d4a 0xcec527886a8e67)) (q (w 0x1cce2d487330d4a 0x1dc41e58a0906b1 0x7342f682f3158e 0xd66078836f09d2) (w 0xd644c1855d1365 0x1ccc3518a490996 0xc6606680af0632 0x22b21accf9b1309))))))) (q (q (q (q (q (q (w 0x24ec1678eb3110e 0x260a265c6a30ac6 0xd647cb84cb1862 0x2f3218cc0af0632) (w 0x232427482d91f96 0x1bc420b861a86b3 0xe5c15c8dc919e2 0x1e6440183c3078e)) (q (w 0x25dc06f80ef2102 0x249c1ac89350b52 0x1a943518afd0aba 0x2474496836f0612) (w 0xd121acc5ed1242 0x132e35286a31512 0xf0c399cacf0e01 0x132a4bbc39d1606))) (q (q (w 0xc64494892b06b2 0x1b7a066c0af019a 0x3b7456686691ae6 0x23cc53c864d0c96) (w 0xd6606683198d6a 0xb6444c80f70e71 0x23cc274835906de 0x33449889c7039a)) (q (w 0x132e220872686b3 0xd66066835913c9 0xdc403e82d30e09 0x73456383eb06ea) (w 0x1a2c382407d8bda 0x1ff46b8807d0eea 0x13a42208c7b0ea2 0x16a452785ed039a)))) (q (q (q (w 0xc244b889d70276 0x4274357873480fb 0xddc63d8521026a 0x164445e88990b76) (w 0x2b1c3e983eb07ce 0x25c44eb84e90882 0x41944dd85ed039a 0x27441ac807d1376)) (q (w 0x33449889c7015e 0xb3c75990a880fb 0x271c4e8807d1296 0x1f605780cd1262) (w 0x1144057c2770d09 0x37ec066cfa10c12 0x411445b43598be2 0x140c2b3835910da))) (q (q (w 0xcec35186450a3a 0x14243e7872f0d4a 0x4114524473589d2 0x1cd42e78c4d115a) (w 0x14243e7872f0d46 0xd64431473589d2 0xcec39a80f110da 0x1cd632286a50d46)) (q (w 0x37ec35183591d59 0x13cc7d043598be2 0x1b1c427869509c2 0x19ea39cc64514f2) (w 0x183c30b84510cb2 0xbb40e2821f0d1e 0x1ce41b786c30352 0x1cbc3228f0702d2))))) (q (q (q (q (w 0x1f1456d87cf0ef6 0x173c2b384e90a12 0xcec351851d0a06 0x2b3467941a98d4a) (w 0x166c342856d04f2 0x71430785e108a2 0x1ad453c82d90d66 0x13a40d4885710ee)) (q (w 0x140c2e785670c8a 0x1a9419d86a30a3a 0x142453387e31632 0x313445641a989d2) (w 0x33430346179166 0x29248228616819b 0x14243e7872f0352 0x1f439a86a309d2))) (q (q (w 0x326c3368b448353 0x33426786950cf6 0x40ec43188571eb6 0x191419d81a901e2) (w 0x6a603e86a30d4a 0x1a4c1a285631055 0x6a635186a50352 0x185e4938f711149)) (q (w 0x16a452b871f16dd 0x2d1416c82a9126a 0x326c1b78617173e 0x33449386950d3a) (w 0x24841a2885b189a 0x1a8c0d48a891192 0x1f432284e90d4a 0xb4c240909c8353)))) (q (q (q (w 0x143452885070ad2 0x17841ed859b1c6a 0x7140e589d10c1e 0x1acc1b78ec31132) (w 0x140c35a8a7905b2 0x25c44eb864509d2 0x120684185cf11e6 0x2c7c7d080af0c11)) (q (w 0x191436385850d2a 0x401444c8fcd015f 0x1206498848113ca 0x141e7d082770c11) (w 0x38041a58a470bd1 0x12dc1c682cb06ba 0x326c33b859104f2 0x141c34a869d0be2))) (q (q (w 0x137c33d82a305e2 0x262c32289bb0142 0xd2e77589e485e3 0x2bc1b7856985b2) (w 0xbc424080f71132 0x6a44c5893111e6 0x17ec41442f180fa 0x2d142cc8585163e)) (q (w 0x2be4798645015e 0x226407b837712f5 0x1f4178894b015e 0x1f60d489311316) (w 0x19643e28a2d0d99 0x6a60f68e84815f 0x333c0788f711145 0x429c45142f18d46)))))) (q (q (q (q (q (w 0x23f2240c8ff059e 0x2414626890b05e2 0x159a03ec07d122a 0xbc635286a30676) (w 0x1fdc3d68ad518ed 0x256c3699019081e 0x13a44e589d513be 0x185e078885f086e)) (q (w 0xbc2310c1cd0c41 0x1f421b851d0a06 0x421c45a46938b9e 0x13a42b2871f9286) (w 0x1ce632086208e6b 0x1adc2cc8f571be5 0x29e4363889d0d2a 0x3dc274871f0e72))) (q (q (w 0x13a431047758e6a 0x20ae320871f0c43 0x1dd44158a790c2d 0x1a3c17546178e6a) (w 0x2e743e7877b17e2 0x1cd627481cd07c2 0x185e30b836f0e3e 0x1ab45ce80af1be5)) (q (w 0x2be39c86c70d2a 0x25143e28a2d14fd 0x1b1c3568df5173a 0x13a405786210c82) (w 0x5ec51540af8b52 0x7bc408417b89d2 0x28245168aff0daa 0x16d43e787c51792)))) (q (q (q (w 0x368424b817b01f2 0xe744e186110b0a 0x13a42d482cf1c0e 0x4dc80288910b32) (w 0x103c74a417b9d7e 0x16d40bd89c08b6b 0x185c1a680af1286 0x3cfc39a88b4815f)) (q (w 0x2be30b80af06de 0x27a464b90991255 0xdf432087d3181a 0x18aa0bdc4e914f2) (w 0x102457f865903da 0x28b459b87010daa 0x1f3c3e28bc91412 0x2e741bec39d0b52))) (q (q (w 0x5ec49a87d51256 0x2efc49485cf09d2 0x10244a4417b886e 0x19f46d584bf0c82) (w 0x98c15082a50d06 0x3b9c2f58d3d06ba 0x24aa30bcf210cc6 0xdf42824621907a)) (q (w 0x5ec3108617126a 0x23244948bbf1236 0x10dc2748693015e 0x6e41e840af80fa) (w 0x159476789ca82f7 0x147428182f102f6 0xbc21bec43709d2 0x10dc28e850302f6))))) (q (q (q (q (w 0x98a0bdc4e90aca 0x6e422643d19b96 0x5ee1be817b1366 0x22721bec73914f1) (w 0x22ca226c9bf0b22 0xdf422689411c9e 0xdf6274856501ee 0xdf4226cc451f2d)) (q (w 0x185c4da437d82f6 0xf8447189bf098a 0x2bc0bd837d089a 0x17ac46844c580fa) (w 0x1ddc4da87f51692 0x2d14175829703da 0x250444782cf16ca 0x1d443bf81cd11c6))) (q (q (w 0x11341b788190ffa 0x3dc07c837d098a 0x5ec274856507c2 0x22d21bec07d015e) (w 0x26cc76789cb1c9e 0x1f40bd837d1286 0x2e44525417b815e 0xdf42c88b9e86fb)) (q (w 0x216c03c81b910b6 0x2ae4452437d8372 0x11341be8926898b 0x1f4057817b124e) (w 0x1a547568606815f 0x22da0bdc6451936 0x5021bec945210e 0xb4c16785ab1ffe)))) (q (q (q (w 0x183c17689e907b6 0x72c3bd8a091796 0x1f3c3e287cb038a 0x13a428486b3191e) (w 0x32c4256867a8c2f 0x16642c289530cd6 0x253c4418b450706 0xbaa1c1c645119a)) (q (w 0x17ac0e2861b0dce 0x2d72310c6070c1e 0x2f245048adb13d6 0xf6c28287cf0f8a) (w 0xc8c0da88170c42 0x13a41c182cf03ea 0x3dc1a6836f0c8a 0x3cfc2da88a68707))) (q (q (w 0xdf420786170706 0xbc42b3834d02b6 0x1a8c322851d0b9e 0x10dc0bd86c306de) (w 0x12ec05f437d8a06 0x100c01b8033001a 0x9e416581c50c1e 0x3dcc33d86850d66)) (q (w 0x16442f185e52076 0xbc419d858d0afa 0x1a8c32284e90a3a 0x140c0bd86c30d4a) (w 0xb3c51788b2806f 0x15844da8941081e 0xd641be8037068a 0x10dc35286a30c8a)))))))) (q (q (q (q (q (q (q (w 0x40ec26240bf8a06 0x173c2c880791f92 0xc24178833b15fa 0x1a9421b851d0a06) (w 0xe4482087d886fb 0x249c2da89350c3a 0x246c1a281f50ac2 0x2fc495891f06fa)) (q (w 0x191435283590d46 0x10dc2748503015e 0x173c17840af80fa 0x2fe21b851d0a06) (w 0x1f3c39790451145 0x13a41f080f10a16 0x2fc48581b910b2 0x228a1bec481017f))) (q (q (w 0x242a1c1c40f145e 0x23f405f837d089a 0x243c1678382817f 0x191401b835911fe) (w 0x2bc47e80bf121a 0xde03e84370a06 0x10fa057c4e903a9 0x2d6c26181ed1846)) (q (w 0x1bc44068dc90c86 0x2f2c3328fc1036a 0x1f143e588291412 0x3e42cc8b9d0b0a) (w 0x159407b889901ca 0x27442f5875709d2 0xdc482b86010da6 0x1fdc5a4868f05d6)))) (q (q (q (w 0x25c4057877907c2 0x26ea057c1cd13ae 0x3dc44c80af0b22 0x3ada057c4e90aca) (w 0x141c13e803d1cf6 0x17c47d086070c12 0x4ec5d340bf8c8a 0x25c44eb8a7913ca)) (q (w 0x26ec05789c70c8a 0x226209dc9d1081e 0x1f4c5338b6d0ad2 0x23cc274908313d2) (w 0x4ec1b789d11376 0x10dc05789c7017e 0xdc49889150a06 0x26ec49890ab00fa))) (q (q (w 0x3e7c17940bf806e 0xddc28487cf0ef6 0x1a542c8889901ee 0x271c32284e91936) (w 0x164405f413b815e 0x27442078a8686fb 0x71c0e58adb1bee 0xb4435987c5038a)) (q (w 0x1b0c284868f05a6 0x25c44eb84e90346 0x4ec05789c70c8a 0xdf4498889901ee) (w 0x1f401b8915017e 0x263c6188876806f 0x2be2cf8a1080fb 0x2fe76e86711689))))) (q (q (q (q (w 0x2fa09dc31d0c55 0x16ac45140bf8716 0x362461b8d688347 0xe0e378902a86fb) (w 0x2bb21c5cf3f1159 0xdbc6798673092a 0x11361e283c70722 0x1862240cb570a45)) (q (w 0xd741c644c580f2 0x159603c899a8a0f 0x1c922b4c2cf1ef9 0x1ccc5ba45e39dbe) (w 0x3542bc85008bcb 0x3561708b5306da 0x3cba2bcca7105d9 0x171c77a46178a8a))) (q (q (w 0x1a4e16d8f7a8c43 0x361a359c3cf19c1 0x217c07d426d84da 0xfbe1e583ee81f7) (w 0x3cd20a0c85f0281 0x7044b746c3879a 0x1c7e81090228dcf 0x206a20cc3cd0831)) (q (w 0xb6c8124733879a 0x1ce61e6909c8e6b 0x383a3bac1292141 0x7e476247d58142) (w 0xe001905e9037 0x2e3a14bc1cd052d 0xe2454b482b9b12 0x213e03c8bba907b)))) (q (q (q (w 0x304a4a4c7b1006d 0x13a403e896f8262 0x25ee1a08c1080fb 0x2e1203ec07d129d) (w 0x17fc5c4899b9732 0x159c2e584cf083e 0x125435a86a31c7e 0xe242c8858513d7)) (q (w 0x28ae1a0851d0a06 0x1ad471f856d13d5 0xa8458a8daa93d7 0x70c4f58b2f054a) (w 0x198c7908ee70ace 0x140c4f5c3410d46 0x167c7a94a2f8a3a 0x222449d88631c7e))) (q (q (w 0xd045158a2f189a 0x1f603e86b50d4a 0x106436183e911b9 0x1e8c0f6803f1e12) (w 0x1c942048a0f18e6 0x286c60385a70b42 0x25ec4df88771ea2 0x253c4c789df189a)) (q (w 0x3c8403e85f10c22 0x3b3201fc07d0be2 0x3e8c460407d80f2 0x21dc1a083bb137e) (w 0x2f243978a0900fa 0x256c28587cf0f8a 0x253c01f843709d2 0x18946b5817a87d3)))))) (q (q (q (q (q (w 0x282470f840918e6 0x17c421b807d0e4a 0x23761a086a48833 0x253c1f4841910ee) (w 0xfa601f84e90a06 0x106628e85032149 0x10642eec5dd0d45 0x3c82515c8dd086e)) (q (w 0x28ac1f44a2f8be2 0x3b7c42c43e9807e 0x38fc1a083910b3e 0x1f1435a86a51dce) (w 0x2ad2515c4e91372 0x19c42b38b2f092a 0x1a946cc83410cde 0x28ac48685f10d46))) (q (q (w 0xfa447f8919118a 0x140c4a4803f086e 0x1b9a01fc0370a3a 0xc24839905302da) (w 0x2b343298a7882db 0x38040b68a55198a 0xcd417286a71966 0x25ec43b416d85b6)) (q (w 0x1b9e274896e87d3 0x23d21f4c98f07d2 0x23044a7851d12be 0x253c0fa83e9086e) (w 0xfa628189d51232 0x304a47acf71114d 0xb9457e84e9183e 0x214a515c6e712df)))) (q (q (q (w 0x1f145e48a091f46 0x292e27485090f9e 0xbf64b78a2b05fa 0x25be42e88f51955) (w 0x25bc3738a4b1491 0xdc4a482fd0d4e 0x2f2466e88ac85fb 0x13a428481f50f9e)) (q (w 0x158c667893b130a 0xbf40ad83410d4e 0xbf601b803f1292 0x13a403c8c1f02c1) (w 0x25be57e86a482c3 0x586172894502c2 0x237443646e78dce 0x13a43e389b89457))) (q (q (w 0x4f446e88528f8f 0x13a430e83910fb2 0x187651581f5081e 0x1872515c39b1f19) (w 0x5861f481610dce 0x21621f4ce391145 0x23fc2078c0711ba 0x252417e8161121e)) (q (w 0x1b0a01fc037007e 0x23d442e41618932 0x24ec626897b1282 0x18763228e8e85fb) (w 0x107c5c4899b19d9 0x16142cc8f55099e 0x3412373c6a5189a 0x37ec6fb86b707ea))))) (q (q (q (q (w 0x1a94322861d03c6 0x313445948f58be2 0xbf40988ebf20f2 0x19ec15182629337) (w 0x266c3a34a4b8d0a 0x21a45938ebe8e8f 0xbf43a38c4d12f6 0x1d1e01b803f1292)) (q (w 0x1a542678f0d1495 0x1b1c6978edb1337 0x215c1c485990b0a 0x22b2525c64512f6) (w 0xfc4a482fd185a 0x228a17ec747006e 0x2e444dc4747985a 0x37da527c0791286))) (q (q (w 0x2946322817b05f2 0x10dc28186a5149e 0x10dc5e18b38949f 0x2a1e1ed8ce894c7) (w 0x19140bd82f90c1e 0x25142078a630d4a 0x13a428187b1149e 0x26e2527c079086e)) (q (w 0x31cc4e64a6394ce 0x142c20487331386 0xc546898e1f03da 0x299c5078a091372) (w 0x2a8c39387250b66 0xe74098807d1cce 0x1cce2748079149e 0x293e39982e512dd)))) (q (q (q (w 0x237421b851d2149 0x7bc7da4a898a06 0x1ac457f8b25158e 0x20fa54bc68b0d0e) (w 0x2cf411586411f56 0x189431585eb03da 0x2dcc36b84090cb2 0x28243e78759086e)) (q (w 0x13a44dc87c5145a 0x1a3c10f8afe907f 0x119423f8b3d0c02 0x2ce421f80710de6) (w 0x2f2c3e78bc907c2 0x2a8e4dc87cb0fea 0x1a543208b2f0d8d 0x18ac3148b3d0cce))) (q (q (w 0xc5418881ed0d1e 0x16dc55184090a3e 0x1f3c5e48d130b66 0x1f145049033073a) (w 0x20da551c4e91372 0xac415e868309c6 0x2a8c36b883f0cb2 0x1fd46899033152e)) (q (w 0x1f2c5e48a09145a 0xf844dc87cf0f8a 0x215c1ce885f09d2 0x21aa36bcb7b10de) (w 0x1a945bd86d714a2 0x1f1a36bc4370a06 0x2dec436886b03ea 0x1ccc5278a890dae))))))) (q (q (q (q (w 0x186c5f987fc8f8f 0x7d420785eb07b6 0xbe443686090c1e 0x1a94322817b0682) (w 0x10dc28186d70f8e 0x1b5e5448a4f0e66 0x23fa399cc2d10a5 0x1b5c3a386d70f62)) (q (w 0xfe01b803f05fa 0x22ca17ec94700f5 0x24b405646d78eea 0x1d1e3ba88ac815b) (w 0xbf23e3c66d0d05 0x21bc03d42fd9e4a 0x24b43ba88b8907f 0xfa17ec2fd00f6))) (q (q (w 0x30bc4374a4f80f6 0xbf601f82fd149e 0xbf2527c07502d1 0xa5a01fc03f15ae) (w 0x279217ecadb1772 0x294601f88732116 0xfc4eb8045006d 0x1f1408f8df09513)) (q (w 0x21ee27489b910f6 0x26ec01f8fdb13c9 0x21c22d4a97807e 0x14844b984091547) (w 0x3abc5048101021e 0x31ec284811f0f8a 0x157c26f8a8909d2 0xccc45e85bb007e)))) (q (q (q (w 0xb6c4f285f514a2 0x2a5c544803f1296 0x98c34a8f0c8abf 0xa8c5978d2f1936) (w 0x271c05086450cf6 0xfc47984df0abe 0x24522afca971512 0x410c43d4a979762)) (q (w 0x2a2401f89e50662 0x21ee54b88728663 0xcac5e781011c21 0x27447b78b2f1986) (w 0x23cc29189e9023e 0x21ec821833305b6 0x1f143978a090662 0x2a2427489b90f9e))) (w 0x157c4c5894b13ca 0x331807e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,1551026177259733774072624504421379917678085348937926254617),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,1333088032240345093),(22,8412530502476195242009),(27,1139509673046237269),(31,1139547600761561108),(34,1116985623434682453),(42,13825794191),(43,1035941177416278159),(47,64987179143083960426365063),(61,92915846799445),(62,84628017435285879810891796),(79,47189743978921096183509524786616369169),(80,1139536614907257008),(82,247718872306884616),(83,1121523314164293729),(85,4422080338314117699579800034803847),(86,810740847498403892),(87,28791529569),(89,140203706269907),(95,77078356093369336974295197),(101,1531270604228059155),(102,71335072983981706570006696),(106,619038331847659695132846284983),(107,63475284052849770200481939),(125,15717068780756244143063044),(126,207993875794555023565875363844),(127,4381493223491685054086858595696774),(129,1031441426146336915),(130,32644797613767974375989252),(133,33249260523574189116170278),(138,9297983256004196859958),(142,127006881923171),(157,8781690619464139612343),(160,16321605477540953080250372),(161,6288235297788053268561628361850898),(162,56493934318554594588990029334650601476),(171,117657945956485),(172,963869838073323654),(176,30830597097011191943839748),(182,631425893781149059775532015784),(189,1139536614034833596),(193,65289927187904618030112904),(198,1117003218775326857),(201,11806195456741235449877),(206,28412966863738020437475350),(209,756658070088245288),(212,127001042673703),(218,15089819494550180372486),(219,1040449724912705683),(220,136904298651801),(221,2576121064631516120094526006411289),(234,1932099771184070729),(235,4848067889464883355353859535077400),(236,732948758531360015135107252228),(241,127008761307337),(244,810742502202318980),(245,1026915284316102788),(254,886453927976544622506294968343),(255,10847144907794660253702),(256,10847144912193109417990),(265,819750800968704134),(266,1035927981531660455),(267,1035923583082487942),(268,1035927981732978822),(270,31133566412661804285370376),(273,12987985061900918005828),(282,1121513419029667974),(292,631424987049309826478735171606),(294,21542740062),(295,32038784983802034472189980),(299,31133308234815862091358239),(302,3210012724991399206937),(304,7933036810931807658129),(305,102266259734690),(310,490934144717955118),(317,1139511872942645421),(319,125355601207437),(328,10847144917140509089798),(329,1396146124410445839),(331,7261835529744121302002566739337220),(334,128452426897000134244352014),(340,15839125671),(341,7047444454062500708488),(346,15237452002731508555814),(349,1139536056761974812),(364,9408978992213727133853),(372,18135842874291025357209612),(376,9187487472685860585655),(378,194065480187912),(382,8621046651157975999391358970568708),(389,1400633229484130312),(395,215426352397781691466688806934),(396,1148557009844928695),(397,4685909895568832061460),(400,21542740048),(401,3800421137435417001991),(408,76776124052941646451884052),(421,139654620520508),(422,1491011),(425,1396146124410314777),(427,871611341004847073930338959376),(428,75264340174670879266341032),(429,126035017979635242799349786),(436,124258908332187),(437,175925887311889),(445,11363433064927097757716),(446,572015983326904356),(447,851279847053607069),(449,262463237855265752722788368388),(450,5050891984291736356703306610131094),(453,900789750972612668),(455,623978001639660807331530440857),(467,1720444882952609823),(468,193520556679185),(475,17047216310),(476,76775977050998992453042326),(477,136904298659993),(480,1441184869329002535),(484,80273342496835),(488,8523413677836462293154),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(500,6198542905764523466792),(502,11363649242107861958661),(503,30225949719762040749342724),(504,11953940565911115702276),(505,954809304182104087),(513,954875284611965060),(514,68916741670855888258367620),(515,1026937276964839556),(524,9187487464985251733589),(525,12027736550504854511622),(533,8191327264457945718919),(536,963883583378350214),(537,1035941177416278150),(538,69521204585161854402232454),(540,10920936384940078211079),(544,229253879316500),(550,11807064764179393445936),(551,1139536614974136489),(560,140204711993439),(561,436900842579345416),(562,15053020595190753755202),(564,923326993851793540),(566,1900524953319499691610939065681275752275786290126536212498),(567,932334193106534532),(569,124826276812127629019258942),(570,986377388634980484),(571,2150190453584401461496005454520324),(572,119860593524899),(576,1400671166997872662),(580,15385070990219155111948),(586,140204712763580),(590,1612345298024800335),(591,15827729787694709129230),(592,1396161517908647961),(595,13209454080476299665487),(596,1265581320588156950),(610,29319919473868719998050324),(611,1585320401457225745),(613,154487088627732),(617,8302034751047723122833),(633,139102180974737),(640,981902380739747986),(643,860291444757594268),(646,25692699239116720285319180),(648,1261037034399662085),(651,8449626718586067517589),(690,2693494877130267500564),(692,1387155418165714973),(693,7859159753297432559769),(700,2287666510258040602644),(703,1148557008704356559),(722,193520556793887),(727,1585320400517718047),(730,38387195238940657974698025),(750,1148557009912389857),(752,125907840344228),(753,10367493555622657843225),(754,97020982920441167356534804),(756,1013431976445812881),(759,15302434965),(761,15436906723),(763,186923084324932),(765,129756332417199),(767,140201625723056),(770,10920927384338228887560),(778,14130701413051953504329),(779,1040455223679312073),(780,3579091732646768836616),(782,9335178527113125241013),(784,1148538315932745878),(791,3468379737509964488712),(792,195720251220036),(796,4685968444013389733913),(797,59485042142221567771490256506192969732),(798,119688342114800850189107244),(799,38387896242242555199545369),(801,200118431744044),(807,9187550532427432124542),(810,71637304344289428509073540),(811,1135037413527748780),(815,1648378493358686271),(816,1648386740299874350),(825,140204712779966),(827,1144045712428351662),(841,1031424932129742981),(857,32039670540121858879045636),(862,9408969982265559056532),(864,2213848007114865426452),(865,30830486416546749686530052),(869,65894390187793823386845316),(873,107598198429891477224464425),(875,8264573737319042293785),(881,101717107875892),(882,1751936540138848260),(883,5132066193687315489551634870280288),(884,1769950938648330244),(885,10920936392636995239944),(886,3449113),(887,1751958533056086060),(888,1823994134176776196),(889,1842008532686258180),(890,7748447747163028619411),(891,226501073223688),(892,212945635140021792123253735428),(893,1769972931565568044),(894,968391031363379333),(895,23624147041),(896,1720444882952634419),(897,138544975437911),(898,3136315816840482029588),(900,2150158270771006118234128973406212),(902,68916741666347340694462600),(903,31133566403654604560826376),(904,13208332683068297371689),(905,3318031),(907,3481873),(908,14352044320389790793794),(909,65289927187903518518485139),(910,8523368657784785150088),(911,6789217066326523355284),(912,421964425521710937570674693505602948218884),(913,3350807),(916,2629913),(918,3514649),(919,3547417),(920,1819512527802261548),(921,5608382203394840256536),(922,1148557008100040883),(923,3416349),(924,262474421489161483201370275844),(925,3514653),(926,3547421),(927,945879281988037223644999745556),(928,3514655),(929,3547423),(931,7379080475038257160217),(933,3252519),(937,3449129),(938,163279154610184),(940,3547433),(941,14499618272979467206722),(942,14942340130748496445506),(943,1783483730447679532),(944,1878068121400131634),(945,1819512527466643500),(946,1842030525603495980),(947,7932928714643804045465),(948,1176501089039917271056484411686916),(950,1396149423549374502),(951,1144034165945630846),(953,2531609),(954,382836208453279769),(957,3547445),(958,1337638912008798246),(960,3137847),(963,136903493492920),(964,80273342496875),(965,1589840494832894014),(966,13208332681418425950249),(967,981897982156013608),(973,3547457),(974,1026900988382969956),(977,8523413684433464918150),(978,900800198816596040),(979,954843394345042004),(983,3449161),(984,16711606453),(985,26297162157928486757777430),(987,138548264091780),(988,1143994578694602878),(989,14610298737421724516418),(990,963850593599782998),(991,819735405523927094),(992,1035908187637710950),(995,114363102265519),(996,115465033918161135642271766),(998,828762948695810071),(1000,3726665689088762912790),(1002,76472860093848946206097584),(1004,255041945254946268964603609110),(1006,684627416702812184),(1007,1008886589873487968),(1012,136903627571353),(1013,1148554259522642124),(1015,107605761626495690282967060),(1017,1878060425020088388),(1018,3481957),(1021,2941225),(1023,3449191),(1024,3481959),(1032,3813600310836138461948333715317828014259191812),(1033,13134568224770857803817),(1036,15385039458423552778281),(1037,13209264929289064030255),(1038,1040455222470844551),(1039,51177427936563469212387987540404125700),(1040,8449581680390435315848),(1041,125909249663177),(1042,1031448024021803144),(1043,68915560935102388437680265),(1044,136354073264332),(1045,115457101795687044351639596),(1046,1031448023216103557),(1054,1139511872942481555),(1055,761191905748492312),(1060,1842030525804879918),(1063,2693440830086112813076),(1066,1144044063160664238),(1071,548888),(1072,1116993323170717828),(1080,21476401329),(1091,1396163716932059167),(1099,10920801280799883427865),(1103,15237474527328594370598),(1109,80273342496798),(1117,972895731106242695),(1121,139103322087600),(1123,8523364151435908554902),(1125,1121500773102297223),(1127,1031442526463713481),(1128,127008761045158),(1129,1008928926306238620),(1130,186922681524277),(1132,815235655193903188),(1134,16711590041),(1136,1116994424628510761),(1138,1062976521022152917),(1140,175930383761439),(1142,115767265224433358701256726),(1143,65289853472986468395065491),(1144,3984951637365402255433),(1146,9335174024613210955957),(1148,945892588104301574292467490895),(1153,77075810226508334890238102),(1161,1652879341253935148),(1167,8486403092793753395252),(1175,1035941177416278183),(1179,129756265054383),(1180,140203572125872),(1188,9335173998220837314645),(1193,1148557008100081846),(1195,983027757818548728225922727940),(1197,9371972920119111884869),(1199,139650191056927),(1201,1396163716932083743),(1203,591805162583386717836973244550),(1204,534855084371945943980223701127),(1205,53332622671920),(1206,109963377180735),(1207,136892821962776),(1209,136349240836228),(1211,572008833749540902),(1213,136902688022681),(1220,3210012718392718598152),(1229,5132071146958666776561170486042786),(1237,11363649245956354228265),(1244,12544240880419607224340),(1250,28317776302989068642130713966038496449290116964356),(1255,103367843486942513972305945),(1260,1261038133911388179),(1262,1396149973305188390),(1264,14093884496543895789647),(1268,12618036868861838114889),(1269,347130056145615919221575286994319651029173),(1270,139104865656860),(1271,2892057),(1272,18858385502),(1273,855785096552554646),(1274,3579091736498750930966),(1275,1540282755446382614),(1276,1720444882952806462),(1277,3416421),(1278,1265563178176659478),(1279,3468379737509561810952),(1280,3579060201952221798408),(1281,12618009843414641926169),(1282,11363577188362718978073),(1283,11363577188362450542617),(1284,3383639),(1285,2810185),(1286,31133308234815862091358230),(1287,3383607),(1288,28790497374),(1289,2287643992258225815572),(1290,3136225745947647483926),(1291,98964569841716),(1292,130857387319462),(1293,1261055728110739476),(1294,126034243319974085320417305),(1295,1265563178176757782),(1296,8523413677835724071074),(1297,1400689310483333182),(1298,12655038443398636167190),(1299,1540282755446104086),(1300,11437373172956055117855),(1301,31133049957879182753316895),(1302,3383679),(1303,140204444541157),(1304,1914073826997092360),(1305,1013428127551529110),(1306,7969952822025367494789),(1307,1387154318519672857),(1308,569510151105249558723380183174),(1309,130304208306228),(1310,130306355789908),(1311,977380080823631924),(1312,119307279958088),(1313,119302649348120),(1314,11400551742402673942569),(1315,119307280056392),(1316,119303454654488),(1317,76473745600608830391296024),(1318,5172640913690237770275003855986710),(1319,1261048029516038161),(1320,9372085483718899834900),(1321,279256165802983460),(1322,631425893781140035533712720034),(1323,436900846740586518),(1324,38387195184879868917915677),(1325,4685968444013859700798),(1326,101715093651496),(1327,15034155104),(1328,13245226163519336554518),(1329,15385039467770878173204),(1330,13134536690778379984932),(1331,3416405),(1332,2892117),(1333,139103590695108),(1334,3514721),(1335,279249566853939208),(1336,169878707732528),(1337,228704928907344),(1338,65289853477490068022427795),(1339,3579091735399239286804),(1340,140204713017532),(1341,12618144960200965808201),(1342,8449622213886123122823),(1343,1720444884831944759),(1344,2810177),(1345,30528513261094473547677716),(1346,2629943),(1347,887255857514053640),(1348,1139509667610402836),(1349,11363577185613537116185),(1350,1116976830227316788),(1351,139104060145843),(1352,279253416822571030),(1353,262470492037476332793191841836),(1354,1148557008570138820),(1356,959370087072440467),(1357,180871340670984),(1358,7933005284632488460420),(1359,76471052132761543285440552),(1360,175930383663135),(1361,7969930299079226761351),(1362,1391671665264181284),(1363,262463237744567271133242507268),(1364,900767759061950487),(1365,23689936944),(1366,14906410421716219543593),(1367,38386973864497125549072406),(1368,270245118056202276),(1369,3416373),(1371,9297595910146922586120),(1373,262470492295739760873408970758),(1374,25692699239112873404039188),(1375,1400666216913584157),(1376,119310501748822),(1377,119307279974472),(1378,2924885),(1379,30528992889958886600376340),(1380,4685864854622742921247),(1381,9334881264245931221140),(1382,1148522920622260386),(1384,20737130544),(1385,436895898468384788),(1386,3514709),(1387,16711590057),(1388,12581165902558564524052),(1389,3383655),(1390,1607841698397339686),(1391,1720444883154198590),(1392,139104194699472),(1393,67103352950426848959185046),(1394,136903627563161),(1395,1531270607113969684),(1396,130855844028613),(1397,16711606425),(1399,115465033918152339079282710),(1401,1333121018059104264),(1402,1860016886029533206),(1403,6198808610442332807177),(1404,64987179116064012466552977),(1405,9187433413538822389784),(1406,1121498015665127448),(1407,1396185707164614694),(1408,27649359932),(1409,571990141716283430),(1410,2531625),(1411,65289410679057909577621637),(1412,4381532852081564537522517914927159),(1413,1031448573777617060),(1414,1017933926738911410),(1415,972890232944361608),(1416,16711852233),(1417,1387154318989631508),(1419,684600476050317336),(1420,193522570109015),(1421,186922681532467),(1422,3579091732649990455304),(1423,136354073288905),(1424,3579091732649990471688),(1425,140204713033950),(1426,13134536697925339521029),(1427,684594975807307799),(1429,972891882211819653),(1430,1071986468250525893),(1431,1139514621721690274),(1432,846777897297813668),(1433,1387141674270367780),(1434,828762948898160788),(1435,12618144956902162448454),(1437,125909249663140),(1439,175930383720496),(1440,108210298332287599078989862),(1441,1396149973036736550),(1442,1139514621251829917),(1443,968391031027835033),(1444,13134536697924198768681),(1445,572024229395677246),(1446,4685909891720205819926),(1447,671089676497059908),(1448,68916741666351189388239046),(1450,3514711),(1452,27649646686),(1453,10920927384338698674214),(1455,9334881264245931221125),(1456,436896997308620822),(1457,436900846740586566),(1458,1396185707164639270),(1459,23689936956),(1460,1531278304836354068),(1461,1139534965237235890),(1462,1531270608053510173),(1463,53332622688316),(1464,3800308532600855928854),(1465,1540282755446382662),(1466,279256165802983444),(1467,15973613741),(1468,54405240974394810941472793),(1469,136904298635417),(1470,7969952822025031950483),(1471,16711868629),(1472,1400671166997774358),(1473,1135037963283595468),(1474,833265998501306502),(1475,1148555905367113890),(1476,127007486189734),(1478,89464237222577360865640473),(1480,187468410421256),(1481,9371909852130196578344),(1482,1031448573777313925),(1483,3514697),(1485,138544304021527),(1486,1531279404348096585),(1487,810733700538114069),(1488,1787965337157812228),(1489,228700096462856),(1490,65592084914379326806704292),(1492,193520556679241),(1493,186922681393172),(1494,436900842579329032),(1495,210015244632123),(1496,1261048030589820948),(1497,436900846606368788),(1498,572010484829143110),(1499,1261030437330010129),(1500,3481897),(1501,1771072098453726330888),(1502,12101392913613734617113),(1503,8412616116498780954676),(1504,1126024165952250003),(1505,8412616117598292582454),(1506,130857722839121),(1507,196264503443464),(1508,3547447),(1509,3481929),(1511,846777897163571333),(1512,1031442526463664276),(1513,1121496924677243028),(1514,436893149219553288),(1515,436893149219569732),(1516,1002816059063685925770140729350),(1517,105015575691437),(1518,7379400237759766667285),(1519,1540278906014556182),(1520,139103590695076),(1521,2924841),(1522,572017632325533727),(1523,756674562896945192),(1524,828761849185280148),(1525,11363577184513824161817),(1526,4685855830930679390233),(1527,32644723813277031559643172),(1529,229253879201812),(1530,1121499673590669476),(1531,1878047779360841753),(1532,436893145997934600),(1533,1148556458747240655),(1534,255045269985471697525504524313),(1535,93695551328666361425813529),(1536,2287643984011888607240),(1537,136903493353625),(1538,2793753),(1540,972895731307806868),(1541,846811137941312940441556729943),(1543,15975263202941212065817),(1544,136902688047257),(1546,8412688192242479177875),(1547,1261038134985170951),(1548,1396146123605008409),(1549,140204713033918),(1550,117651435364375),(1551,819702964561322007),(1552,136902688039065),(1554,1955580071587468181512),(1555,1261048029516038149),(1556,16711868569),(1557,12101424440460393652249),(1558,572004987136565279),(1559,16711491737),(1560,16711753881),(1561,1396146124611698719),(1562,1720444884831887391),(1564,136903493230745),(1565,136903694672025),(1566,136903694655641),(1567,76169374120719644240347284),(1568,103367843513964111937658905),(1569,16711852185),(1570,16711950489),(1571,1720444882952609847),(1572,279256163923689480),(1573,279253416688271382),(1574,16711950537),(1575,16711950551),(1576,1121514514916573208),(1577,15973589168),(1578,136903627808952),(1579,4685720713594532995080),(1580,69823731201487537983512728),(1581,10920801280799883444249),(1582,945894393560854486646461612094),(1583,15237506057473788264470),(1584,6715317487940734992405),(1585,7822122132367738052740),(1586,136904298913976),(1587,1062975419295621284),(1588,2150128559605231334346751075393563),(1589,193520556761119),(1590,1616862093402554430),(1591,136904298897592),(1592,17047216301),(1593,127008962560166),(1594,1013430327178879174),(1596,1117010917370028164),(1597,423386199433068564),(1598,136904298799288),(1599,127006881996969),(1600,1013428677844263072),(1601,896317493198864519),(1602,32644723813290777401393160),(1603,314470321470415540720478142508),(1604,17613609726801645310645872814238875652),(1605,9408979018602543243426),(1606,1071983720276615343),(1608,65288783476258500376731781),(1609,8523251547150365376687),(1610,139104999022653),(1611,3984951637365402255428),(1612,16711868617),(1613,139105000005820),(1614,7969952822025031950489),(1615,140203706310846),(1616,21103644618596734156301656859059920917),(1617,1022420481855627428),(1618,1022418282630906004),(1619,15089828501747556081668),(1620,255041945254959779763485720598),(1621,9187455929888497270838),(1622,139650796069038),(1623,8449437547608159715461),(1624,981897982156128310),(1625,9408978989464948195503),(1626,828762948898250902),(1627,23623114831),(1628,626473526762809314453939830934),(1629,12101519019901463371846),(1630,9335178503470605254818),(1631,77075810226509984157679766),(1632,13208332683068834390054),(1633,9371774752393350267028),(1634,77078355904215403845820578),(1635,13134545706772720951337),(1636,954848893111279751),(1637,12544240880419002884121),(1638,130857387729094),(1640,7969952822021810364549),(1641,8523409190730717003911),(1642,1148539963522252962),(1643,1130533264211607716),(1644,1135032463845400645),(1645,136903627710648),(1646,1396163716931960863),(1647,8191327264457543311495),(1649,1531270607113789465),(1650,3579051200253008257049),(1651,382843353399738388),(1652,382843353399721992),(1653,382843353668198408),(1654,127007486189744),(1655,15384967400829514850324),(1656,2150190453584585897409895756611588),(1657,140204712902846),(1658,1333157309995941929),(1659,8412562077158187901096),(1660,14647012062339038109700),(1661,1130522268155822230),(1662,1261023840260128773),(1663,13208364209366676987945),(1664,69823657410009289765077124),(1665,14942159953224739758086),(1667,64382089111547529435299997),(1668,10330505457795518857223),(1669,1396172513025081391),(1670,11437445226701466550279),(1671,69825498669118),(1672,193522570109019),(1673,1396163717401862163),(1674,1396149973036507155),(1675,1261054626988498963),(1676,4685909895568832315412),(1677,9408956492909435797708),(1678,9408979024651467980990),(1679,846844681832268996679970267158),(1680,3136225745946171088916),(1681,279256163923705876),(1682,16643514423),(1683,16644038719),(1684,136347965464671),(1685,13208332683067693391913),(1686,65289669037080275546341511),(1687,139103590383803),(1688,3456759802610970293228846808983953707041439748),(1689,572024229194088508),(1690,9408979024651333779644),(1691,4685896367176019271718),(1692,572010484359102495),(1693,1126026365982359730),(1694,139104194371757),(1695,1396183508611162150),(1696,1765480330611507246),(1697,846844077627690166491336065044),(1698,119996218156275477900419097),(1699,1261048030589820950),(1700,11437553313092724842521),(1701,67103352950441142543122578),(1702,13023973324872827199510),(1703,1720444884831576111),(1704,1116946039740973111),(1705,74960337607122626161082516),(1706,28991823966),(1707,4021795574921199894572),(1708,4021795576570601553969),(1709,139104865599645),(1710,4021795574921199894577),(1711,14094708658021262041135),(1713,229254013558804),(1714,1148538315999994054),(1715,1396198901304148006),(1717,1139542110049312935),(1718,1396146124343336982),(1719,140203236540614),(1720,1612345298024325127),(1722,1531279404347629573),(1723,841831266974903526344485814276),(1724,13134536697922051022853),(1725,200118431785009),(1726,140203236393136),(1727,1603340847884836932),(1728,214020291254243630300654520572190951052600703864324100),(1729,13959553073),(1730,1148554809681100897),(1732,210015244607582),(1733,63473212927221098099327446318045315116),(1734,10551960975468025602070),(1735,1071983720075550921),(1736,1612345298225651719),(1737,21476384830),(1738,1612420065151172646),(1739,14094897809210108289103),(1740,1148554810150936802),(1741,108312969494662),(1742,1076486768202145926),(1743,8781614059370522738822),(1744,1026940575633997924),(1745,1148555359436914878),(1746,1040449725718405270),(1747,169876224393236),(1748,1914056232663302152),(1749,140203236311206),(1750,14094897809208564785231),(1751,1783486482179801134),(1752,175930383761463),(1753,1720444884026376251),(1754,136903694672053),(1755,140204712902863),(1756,140204712624301),(1757,140204712566957),(1758,2941239),(1759,8302034751047723458720),(1760,1837529677708247086),(1761,13960085613),(1762,194065480204296),(1763,534855084482612888824553029766),(1764,1819512527466668073),(1765,127008761110703),(1766,981902380337037398),(1767,122408425186410819356295234),(1768,279249567927812104),(1769,1062963875161702575),(1770,119688342092277903713206338),(1771,25703202876),(1772,125908041703600),(1773,31133418946813199999639560),(1774,900789750972801096),(1775,38386973864499874327928857),(1776,1540298698834763798),(1777,8191327264458147291289),(1778,131404995559591),(1779,63778253305456582278062212),(1780,436896998113927190),(1781,569517707998579934010404946054),(1782,68916630855267512113897604),(1783,125909249466541),(1785,1121527164602957921),(1787,129757876101284),(1788,12618036868861838041110),(1789,129757876101316),(1790,972895731307823254),(1791,9187455948035270967336),(1793,1121527164602982497),(1794,465523892125557326400555437718122614956036),(1795,28412966863738020437499911),(1796,33249260510085932839911446),(1797,170979897286676),(1798,1117023562760503398),(1801,7969961830873688367239),(1802,1531279404348022804),(1803,1603340847884836900),(1804,436900847009062934),(1805,1013431976446206112),(1806,15237433991081509568534),(1808,1126026915805282482),(1809,3136275292689568866329),(1810,382843353668198422),(1811,7268863942938726662278),(1812,10330568523584068886553),(1813,226503556505629),(1814,999919528296767638),(1815,175925551824927),(1816,12655038445049581330454),(1817,1148557008569802909),(1819,28412966877252667945926678),(1821,129757741736132),(1823,140204511650014),(1824,11363577188362316300317),(1825,1603336997177827369),(1826,8449626707038980866180),(1827,65289410679062857111486612),(1828,8449559153044570308740),(1829,8449581680390569533588),(1830,140204712902719),(1832,175926021627933),(1834,2924853),(1835,972895731106570390),(1836,65289410679057909309161607),(1837,4685909895567288754198),(1838,38386973864487229474463769),(1839,4685909895566818795545),(1841,1445702214193750041),(1842,972894631594926228),(1844,30528992813381748808515604),(1845,279256165937201174),(1846,175926021529617),(1847,1720444884832075831),(1848,1950087779065298964),(1849,1333088032106094600),(1850,999917878962176135),(1851,270246217567690774),(1852,3468235611326772363289),(1855,69219342056134121580953732),(1856,262474118076930293647676858374),(1857,29319919473868721944338457),(1858,127004733988935),(1859,215426352508498191853126098952),(1860,1396185707164639254),(1861,116561655931045),(1862,7859141737249454194841),(1864,1950128461331185702),(1865,1616862088905768998),(1866,38387195238940657773371433),(1867,1031448572972146821),(1868,1130525566757953671),(1869,1144037465621381325),(1870,968373436022988947),(1871,1071986467646464175),(1872,8302007728900203028615),(1873,127008962543780),(1874,279252317310787604),(1875,136903627448473),(1876,11437553330685045284889),(1877,999919528296767623),(1879,4624924240484863793642370216673428),(1880,136903493345433),(1881,93997782959226897801060393),(1882,12618036865012607426579),(1884,140204712927439),(1885,262474118076966323544475885574),(1886,1135000025098764425),(1887,4685909891720541560854),(1888,9334867750697129189524),(1891,981901280825409620),(1892,13208364209366677250121),(1893,1040432680737775752),(1896,2576128490155799620174094440783916),(1897,16711950549),(1898,887308094182588581),(1899,71335072983966311997833381),(1900,123160269340878),(1901,981897982155882520),(1902,9408979019151762096290),(1903,15237433991081979469849),(1904,8302034750497363517593),(1905,115465033918153988346667030),(1906,12618036865013211799574),(1907,140204712976574),(1908,1400671166997897238),(1909,136347965464636),(1910,31133566520765789206003734),(1911,255046176679795867854066466838),(1912,31133418915280303409061913),(1913,193522570108959),(1915,7969961829224420925593),(1916,193528073035870),(1917,13134536697925339783204),(1918,136345280765975),(1919,1860056471401291838),(1920,7859258841835083341957),(1921,4685909890619486232596),(1923,1261030437329993745),(1924,1396163716931960851),(1925,950360688592978068),(1926,1139536614974202029),(1927,1071983720276877513),(1928,136903627546777),(1929,8449626715836416032917),(1930,136903493329049),(1931,193520556646417),(1932,999917328870719511),(1933,130855843782801),(1934,8523413693230765883526),(1935,139652338819167),(1936,140204444541154),(1937,14094852773211485429791),(1938,16711606441),(1939,1013420430231543944),(1940,13430833022658805334084),(1941,215421516141055859897210675204),(1942,126041880375618785197236244),(1944,11437553330685045162015),(1945,1720444884026613847),(1947,1261055726500126728),(1948,119311306506264),(1949,1121515609998917656),(1950,252559716987521837668862312452),(1951,69825498415135),(1952,1819524075560099884),(1953,8412679160296561352741),(1954,130855843766437),(1955,871548175073507578123871862828),(1956,178283314408939000453610389508),(1957,1071978769319706678),(1958,981897982156275784),(1959,14093884489946423287870),(1962,1008926177124515936),(1963,1076487319165960318),(1964,262470492037476332790507159556),(1965,1139523965959733272),(1966,14905446627756126642217),(1967,14906410421716219519017),(1968,1612349146650796070),(1969,999917878961954963),(1970,139103590547632),(1971,76473265962750964663812252),(1972,11363649242107862130708),(1973,954848886466486293),(1974,8781690619463803961513),(1975,824258249356419222),(1977,103915929854108),(1978,1265544484197007380),(1979,119687567288493311217205314),(1980,1648378493358686257),(1982,1387155418031472669),(1983,139102181236912),(1984,1071983720074371111),(1985,11437373172956055117849),(1986,13134536681430517702697),(1987,963883583378350217),(1988,10920927384338698674184),(1989,1603336999258267693),(1991,7969822190145161552008),(1992,11437445230550093045801),(1993,1612356293946564646),(1994,60150848751903525773131908),(1995,1121496374854353048),(1996,1932073379146440726),(1998,954875284611965077),(2001,12618969115633971027999),(2002,119989097627488584571437060),(2003,12617996332616565317651),(2004,1950141655940522034),(2006,65289853400911829846261893),(2007,4685909891719534927894),(2008,1950287892530503709),(2009,119989023840511190087385094),(2011,8296352310013454361379438493581316),(2012,126450683084828),(2013,1531279404348096589),(2014,1261055727171215367),(2015,732949363068065805943653335046),(2016,103374078441400680801665031),(2017,1387137824704405524),(2018,11363649242107258052628),(2019,684593876161511445),(2023,1387164214124453908),(2025,1013428676904665284),(2026,122113314174700370147098665),(2027,9298064320797154025604),(2028,1139511323186667673),(2030,1000352270494106837875006152725),(2032,1040455772025577607),(2033,1135008823070081048),(2034,1387137825308483604),(2035,123315119627687931564097602),(2037,487302628465916385529092530473523625476100),(2039,1720444882952626235),(2040,140203236565190),(2041,1139536614974324900),(2043,139103590449316),(2044,140204511649982),(2045,140203236540582),(2046,140203236565158),(2047,12101455965657785245703),(2048,139104865755342),(2049,139105067114692),(2051,9408974510595741392935),(2052,882804489857040436),(2053,16321605477540953281576964),(2055,981897982156111924),(2057,138553096519884),(2058,1035947774888738918),(2059,140203706310878),(2060,1878056575655624777),(2061,116561655931012),(2063,125909249400996),(2064,101167217795220),(2067,6715299436706505596949),(2068,6715425574331791884309),(2069,1819512527668027438),(2070,8264952076524132671509),(2072,9408979019701920637090),(2074,119860593524766),(2075,1603338098971279396),(2076,4685909891720541560857),(2077,810733705034899477),(2079,1040457421158785193),(2082,1261055726500126740),(2084,2150158270771006118244577152696351),(2085,1031427681043259561),(2086,9408979011457529856190),(2087,9335178513917307953314),(2088,981897982155915292),(2091,1387164214124494893),(2092,175925887344677),(2094,9297582399349047107604),(2096,6789226070776596316262),(2097,1139548706112372898),(2099,15089819494548301324294),(2100,1144050650633117751),(2101,1116992771669549141),(2103,1878056575655624781),(2104,1067455377946484898),(2106,702645110458007573),(2107,1116978479696093205),(2109,16644841629),(2110,8264843990133075779605),(2112,235853767778391),(2113,136345952182359),(2114,9371648634557662142485),(2116,5172628522808001532572920202862724),(2119,1950115267191652399),(2122,136904298537113),(2127,100061396803607),(2130,9187487472685860585624),(2131,3579060210200169824287),(2134,170979763044372),(2135,1117024113858846924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x326c17f81e51971 0x3dbc597455f85b6 0xccc34988610abe 0x23cc19889c714a2) (w 0xcc601f894b1512 0xcc6198803f20d1 0x135e26b84cd0019 0x37dc30381e72035)) (q (w 0x186a43dc6450be2 0x40c476e4a519b7a 0x2a5e6dd88f30632 0x2a5c4a58efd18f5) (w 0x2ad601f8a890662 0x7d445e90ad19b9 0x2ad42cf8e3f13a2 0x2a5c4a586b509d2))) (q (q (w 0xcc601f8a890662 0x275c19880451229 0x33dc838403f807e 0x32cc66282ff14f2) (w 0xb3485343318666 0x2bd43924a89917a 0x1cfe559873e956b 0x10241df8a810a51)) (q (w 0xf44258455057a 0x3244181836f035a 0x2454048810f179e 0x84a294c33305b6) (w 0x2a065c48ced053e 0x17a406184b92001 0xaf44258097035a 0x1cfa061c4df0562)))) (q (q (q (w 0x1cfe3c88793145a 0x36fa55cc81d1501 0x26ec4c590010b8a 0xcc616d8330959f) (w 0x71417f81750609 0x27440fa85ed17de 0x1cd432090010afe 0x212c15e85df14f2)) (q (w 0x17941e14175835a 0x1c540800c8bcb 0x2bc67958ebe95db 0x3bc1a6876f1962) (w 0x14422b476f81d6 0x31645c48a8115eb 0x2a062678aed080e 0x250c4a285ed0009))) (q (q (w 0x3cac4a7894711fe 0x1607580ef069a 0x13a44a785a914ad 0xc143208a8e962b) (w 0xf6c203803d192e 0x37246d44a8f8a06 0x30040b383930e56 0x1bc4547845700c2)) (q (w 0x17b45fe8409082e 0x277c4ea89cb03ea 0x1458a8ebf1232 0x16143b784cf1502) (w 0x13a428183890b32 0x3bc1a682e501b2 0x2bc444e400581be 0x3ac077834d1106))))) (q (q (q (q (w 0x2c56336826295e3 0x2ca634a867b1e1a 0x326c3228d2f1335 0x16642c280050ede) (w 0x161728af10712 0x7c540870f10d9 0x3ec76d83eb039e 0x140c0c885990b0a)) (q (w 0x1dbe435885905ca 0x21ac3b78ca110a1 0x4fc063886f069a 0x11ec7b3476f9d7e) (w 0x1bcc687836f08ca 0x3a5407a8977082a 0x292c436885103ea 0x4fc3b788f50c8a))) (q (q (w 0x16a475f839d018e 0x21bc57e885910ee 0xd341728503000a 0x1ce42d98522800b) (w 0x1dfc3c2906f16aa 0x26d40fa87d9062a 0x13a428189b30dce 0x2ca2063c39d136e)) (q (w 0x31c3228c9b1a5e 0x16642c28f55099e 0x3bc06f81310712 0x32ac83e890b137e) (w 0x1621b800510d2 0x23ec42b90391199 0x16352800511c6 0x4c45fe868f0f65)))) (q (q (q (w 0xdc4a48004818f 0x1cc5374005807e 0x106400286a2882b 0x1446e8036800b) (w 0xae47f7824e800b 0x349c1e283c30566 0x3ac84087991066 0x275c01f887301e2)) (q (w 0x3f52373c5a9122a 0x50437883a3074e 0x295c3cd8a2d0096 0xdbc3f687e1176a) (w 0xc0407a80e31632 0xccc7ec82db1132 0xfc06c84e90612 0x56c2d4897113ae))) (q (q (w 0x2794373803720d6 0x1600289151376 0x12c40b3806108ad 0x133c3ed8b230e5e) (w 0x32c42918a8f0cd2 0x161409585ab0bda 0x229c4a2904f0712 0x27ac4668c611286)) (q (w 0x106435287b115fa 0x36427485030a3a 0x40d2373c2e50d6a 0x2c9a39ccb230cd2) (w 0x16ac39c476f8262 0x2428047d98b3e 0xb3418286a103d6 0x41341c887d91c6e)))))) (q (q (q (q (q (w 0x14741c485850b32 0x23366dd86b50a06 0x1c443e18fbb06ad 0x2edc448889320ce) (w 0xc241a680eb182e 0x215c075887c86af 0xd5c0fa886c8e23 0x299c40087e119ba)) (q (w 0x1f5c5048bc90e5e 0x16ac51387db0fa6 0x1dbc4669075214e 0x10dc35289eb0be6) (w 0x36427485030a3a 0xd5e20c86e70612 0x2cb220cc3b50ce5 0x32f430785670cd6))) (q (q (w 0xe0417c86a30e22 0x191464d86a51c66 0xd5c373c6b50a06 0x1401b803f0a3a) (w 0x23fa1abc03711ba 0xdc27487b107d2 0x2a245e7435786ae 0x2a5c0f5894b0692)) (q (w 0x41dc1c48d531b76 0x1401f80d9006e 0xfc83b8e3306ae 0xd261ab8005006e) (w 0x2fa465f811f1bd1 0x13a419982db117a 0x23cc01b803f01b2 0xfa46a8894a87d3)))) (q (q (q (w 0xd241ab800509d2 0x3b9c1528ffc8693 0xa842b686e086af 0x1914827867d0b36) (w 0x326c597866b1c66 0x2fa484443e98d6a 0x23cc19982db0d26 0x2ffc4f589b48f87)) (q (w 0x1f6c1668bc90602 0x2c8c2cf89f71c6e 0x413445986690722 0xe242c285991eaa) (w 0x1474434907d0262 0x23744a080d90a06 0x23364718a551216 0xfa47ac13d0fa1))) (q (q (w 0xdc1a489bb119a 0xd0437348cd800a 0x19bc6cc46e78d4a 0x147437349498be2) (w 0x26ec01f8037119a 0x218a002c0050692 0x3ac43f434997ba 0x120479846e790b2)) (q (w 0x3182240c5bb027a 0x32a2466c5910f62 0x30b483a499b83ea 0xfc4668591210a) (w 0xdc46e8037000a 0x33fc2308522919b 0x1e0c3c2880116aa 0x118466e907488c3))))) (q (q (q (q (w 0x4c4448889303ea 0x41d2230c4e901d6 0x21b40fa840f1456 0x31341a485dd08c2) (w 0x1c443738a5518c2 0x11862c884e916f6 0x15f435080170a01 0x2cbc131849505ba)) (q (w 0x25246cc8f0d0ce2 0x21b2280c6b50be2 0x266c2808fb901d6 0xd2483a839b027a) (w 0x147438886e718c2 0x16442e784e90a06 0x1ec45bd8461189a 0x1401f8037119a))) (q (q (w 0x11861ae83b48693 0x922280c5910009 0x1ad44e388bd027a 0x23cc01b83311296) (w 0xd2401f850120ee 0x7d42dc86c28493 0x3374291852503e6 0xefc3c88a0f1412)) (q (w 0x22f40ba839b06de 0x291c77e80c3159e 0x173c27482491316 0x3d44e38915000a) (w 0xcc44a5889901c6 0x140483b88f3006e 0x330a0bac349007e 0x47c09e894b0666)))) (q (q (q (w 0x291c45e85bb0fa2 0x271c00285cf01b2 0xfc2809077006e 0x9261a4817513ca) (w 0x3abc0f5811f0a51 0xccc16d830317d2 0x14a61bc83be8663 0x1f6c5d0879b0ebe)) (q (w 0xb5429181f303de 0x252c564813d0902 0x22f42dd83a30662 0x13a44c584df0186) (w 0x25c44eb800501b2 0x3d483b8037122a 0xfc280889901c6 0x9241a4817513ca))) (q (q (w 0xb6c413818081c7 0x47c09e894b0666 0x38c45e85bb0fa2 0xdc4e380d90492) (w 0x279401f850120ee 0x682071c34902ea 0x283c3a087910326 0x2ae480040f58f0a)) (q (w 0x3d479881f513a2 0x16ec4c589150186 0x30e1d6813d0612 0x1401f859120ed) (w 0xa8437041758692 0x171426886690d02 0x23cc53c9001165e 0x2cbc2af41938c8a))))))) (q (q (q (q (q (q (w 0x19ec43083330546 0x28441684df1296 0x173c4c58a470186 0x164444c864511e6) (w 0x1a02061c19313ca 0xefc158900109a2 0xccc16d830106de 0x7d424042498c8a)) (q (w 0x317432c82491296 0x2d543cd88011066 0x103c4f487db0fae 0x30c21b887b13a2) (w 0x64c4f285bb0746 0xfc06c84e90a06 0x5d40718915000a 0x1601b8349117a))) (q (q (w 0xf1401bcedf0f21 0x19745118d0a8187 0x20fc00240e3873a 0x5d407880ac82eb) (w 0x146178005007e 0x1201fc00515ae 0x1601f89d7008a 0x2b343268d3d0d8d)) (q (w 0xfe35a8ee70cc6 0x116224848b0805 0x137c597866b0cf5 0x191435a83e91936) (w 0x5d634e8328815b 0x64e2f88ed71bed 0x1b52124c0f102c5 0x1a7432c832f0722)))) (q (q (q (w 0x102408f86290c56 0x28245168b370a46 0x3e41c143318b52 0x70c7fd88fa8693) (w 0x3e1c7b643e9837e 0x96e12d86671d96 0x4c00b800d07b1 0x120658889a08893)) (q (w 0x165c457450193ca 0x14291812b0abf 0x2c4444545b98b52 0x2c444c946c39132) (w 0x73473848279376 0x28443bc483f8fda 0x734466c2ef10f7 0x24c448a89c71337))) (q (q (w 0x26544cd890693d7 0x266e3518a3f0aae 0x3baa508c0050abd 0x16244ce4a2386ee) (w 0x18a2523cc4d1457 0x23cc3d38b89046a 0x2c00881bf0386 0x290c3514235802a)) (q (w 0x4ac50f4a4b90e6 0x21ec1794a6fa08a 0x265448381cd10f7 0x1a8c51f855706ee) (w 0x1b0c45e85a9086e 0x10dc5258a6f1422 0x8d401f85010b52 0x266c4f546c3800a))))) (q (q (q (q (w 0x10dc2d486c30d22 0x1411a803f0a02 0x1b0c52388268d87 0xdc413646c3800a) (w 0x1fb417987ef1752 0x1cbc1598ab313f6 0x7340b48bbb0e4e 0x272c49a882780f2)) (q (w 0x21ea4cdc98f1232 0x16a42cb888906ee 0x233243dc00512fa 0x73443d48cd8d22) (w 0x21ee49089051306 0x2bda4f5c2f11339 0x1cbc3bd8169146e 0x2cdc21d85d89423))) (q (q (w 0x1dc43bc8a0914da 0xddc2f28f411f9e 0x2444486887f0de2 0x4bc03c806f1202) (w 0x16a40b18169024a 0x362a523c5a913e2 0x2bcc1158d110566 0xcc45dc87ed03da)) (q (w 0x1c94395872f145a 0x13140b484c10986 0x24b4494891d00f2 0x16a42cb8a4711fa) (w 0x5a403c88fc948f 0x165c6aa872f1422 0x147443d89eb148e 0xfc4cd85a90b9e)))) (q (q (q (w 0x3b4c4d0487b800a 0x27ae4df899b93ca 0x25f4508ced31301 0x370c3f74a479316) (w 0x210455989fb09c6 0x5a415882bd0e4e 0x264c0e680791776 0x1fbe4ca8923120e)) (q (w 0x18147e082d11d75 0x2acc5048bb905de 0x1c9439582b30572 0x7340b48bbb0e4e) (w 0x242c4d989b700f2 0x249a525c6110b12 0x1fbc52589311da6 0x7346124a4b800a))) (q (q (w 0x249c544c0791503 0x1a442c4890b1366 0x1452387ef1496 0x238a3f7c6c310f6) (w 0x235c3d38ed3104e 0x23cc46288e71192 0x1fbc00a800b0022 0x18123f7c6c3000a)) (q (w 0x2cdc0f685d90876 0x28241988bb914da 0xbcc3b887770ef2 0x21942cb885106ee) (w 0x23342d481cd000a 0x21a443b85a9039a 0x215c4328ed3007e 0x216c42c886b10c6)))))) (q (q (q (q (q (w 0x1436187ef10e6 0x1b0c7cb894a8d87 0x1fbe50f81628d87 0xbba39fc73f0789) (w 0xb4c092887b9b4e 0x40ac5688fe4919b 0x1cfc37883a11e82 0x1b403285a9119a)) (q (w 0x13c409287ee8e7f 0x27f64fe81628fdf 0x3f3c17981d3103d 0x17967a085e4943f) (w 0x264a525cab31e59 0x2ae64ce8a8f989a 0x17c435186450199 0x19144728566819b))) (q (q (w 0x1fb458c4ac98d46 0x1e40b4872f159f 0x2bc61598a9295a3 0x14742e780cd1591) (w 0x2ae65888ab895ef 0x19145648ed306b1 0x147457b8ab906b3 0x29aa564c6c3000a)) (q (w 0x144ce85f107ee 0xfc56889e495ef 0x252c57b898b11e6 0x2bde2c489ba95a3) (w 0x2b24002899d15a2 0x164c3c74ac98d86 0x2c441ac4ad18b02 0x2b2448a89071633)))) (q (q (q (w 0x2b2636180050a3a 0x2b244398b1910c9 0x1b0e002851d0d86 0x1e9a4f7c9ef02c5) (w 0x2c008887d0b2e 0xdc46e4487d802a 0x214258cc6f11593 0x37241e24b278b2e)) (q (w 0x15f42c68ec69653 0xce48308384965b 0x4ac45e820b0c22 0x420a1c2c51d023e) (w 0x1cbc3f685d51e4a 0xe16361838502c6 0x2ce62c085931051 0x26ea59ec2a104c5))) (q (q (w 0xe1636183851e4a 0x19bc2c085931961 0x2b3c37f894f1e96 0x307c0b1872f0fda) (w 0xe144a08005127a 0x2b3e0028a2a870b 0x28c43954b539e4a 0x29bc77f87249463)) (q (w 0x2d5e1d185bb208a 0x2d4c4a58ed31279 0xe163618005070a 0x2d4e2c0859320a1) (w 0x28646054b5d8b2e 0x1b341c886590c56 0x16a4198868913f2 0x222a198ca2d1412))))) (q (q (q (q (w 0x287a50cc5890b22 0xde43b14a1fa056 0x82c1984b8b86e6 0x21747928872971f) (w 0x1f221c2c6c3070a 0x6a64e78e1d0352 0x3a22361ca1b0709 0x4c43618725141e)) (q (w 0x3b4c45749cf870a 0x148228b99917a 0x283c4438b98974f 0xb3c0028ba70e4a) (w 0xe4477389e49733 0x169c5d48a92974f 0x41641794bcd8b42 0x2f344ab4bdd86ea))) (q (q (w 0x1d7c3a581ff0002 0x60988309069a 0x2f740008ee713bd 0xb3c09883130c22) (w 0x3e0c1cc83930722 0x1fb416788871166 0x2acc5078a090f32 0x1c9c392872d0e5e)) (q (w 0x273c5cc821b1436 0x14044c741ff870a 0x14060988e89000a 0x140437fc6ff19e5) (w 0x221c1c88b991166 0x1cbc50787ed1f06 0xe1416786c30e4a 0x28b40d441ff83fe)))) (q (q (q (w 0x6a62d481311412 0x2280c39b04b9 0xc5469182d504d2 0x1cbc3f68a090622) (w 0x58c3928a0f1ada 0xe4477340018262 0x1a8c2268a3f0002 0x1cb40d48799126a)) (q (w 0x3b4c49381630e4a 0x7fc4988923125a 0xe1409886110436 0x3a245d34001800a) (w 0x58c3928a0f1f06 0xc241a286a50262 0x26020ffc001070a 0xc247cb444d9572))) (q (q (w 0xe1400081ff1262 0x7fe23d8a928003 0x2c9a361c88710a5 0x283c36149cf86ee) (w 0xb3c4e782ed0ee2 0xe14002886510b6 0x5c1e940018002 0x10041fe84790026)) (q (w 0xff62cb8882870b 0x267400080e913d9 0xf3c29046c3800a 0x128c6d74ab9879a) (w 0x128e29387c912ae 0x255e033841113fd 0x3ccc56f83a11021 0x16a42608e0509de)))))))) (q (q (q (q (q (q (q (w 0x2e6609789569023 0x27e25d3c6c31261 0x128c3e485230532 0x128e0988ee28533) (w 0x1f264418b8f111d 0x1f245c7c5a916b1 0x3a47698597111e 0x24f23e4cba70002)) (q (w 0x2e9c00287c91e4a 0x2f362cb888e8f93 0x2e9c5f8c6a30aa6 0x17625fec00101d2) (w 0x36245368ba91022 0x3f747df4c078b52 0x362460387990eae 0x1ba43a486f10b52))) (q (q (w 0x2cda605c0ed01ba 0x302a1e6c3cd079e 0x222403c8299025e 0x28b41e6859710fe) (w 0x3b407486111412 0x1a8c2ab8b8f0b52 0x1f240008ba717fa 0x1450c8992879f)) (q (w 0x157c1d189f88f93 0x145048a2d0b72 0x1f242d48b590b52 0x3a400283cf1116) (w 0x1e0457743cf8002 0x16a41ce8e891c62 0x282451682988abf 0x2e9c2af8bf08533)))) (q (q (q (w 0xf3c098800101d2 0x20d479188ae8b73 0x3a243c28bc916aa 0x16e41e780050262) (w 0x16e62cb8922879f 0x1bda3c0c005079e 0xe5c6e446f78532 0x1d5c62d87c98786)) (q (w 0xcc460381ed0f32 0xf1a5feca09145a 0x2ff43c887c98f92 0x3d046e48aaa97fb) (w 0x2ff41bc83730baa 0x1e437b812f1a06 0x24b448d8f2511fa 0x28fc30885a9123a))) (q (q (w 0x220407380db0d46 0x248c76989270f02 0xf3c0008ba7000a 0x1e040d48b588f03) (w 0x248c76989270b52 0xf3e1e78ba7000a 0x22723c0c2cf06a5 0x407483cf0b2e)) (q (w 0x2aae1f4803e947f 0x1e1481587411b19 0xe4451480c304ba 0x16ac4ab86f11dce) (w 0x223c43c88831112 0x2ff684f834d112a 0x302e233846b0b95 0x2c44555859717f9))))) (q (q (q (q (w 0x3a41e78ed3147e 0x1b0c00080dd01da 0x17762ee8992947f 0x29e42c28c8b2099) (w 0x14742ee85cf017e 0x4074888b11b6 0x1436183cf1342 0x221c45740bf947e)) (q (w 0x5822eec2cf000a 0x280c2ec80430876 0x1cb45aa8a6d02ce 0x264c2d585dd0f0a) (w 0x4ac05f893d0b22 0x1451f888b115e 0x37407680e90c22 0x164c80740bf8002))) (q (q (w 0x1f8463541618b02 0x246c361cedf0bbb 0x16ac773803f0722 0x2e9c7698927114a) (w 0x2fc49188c9126a 0x148a1e7c005079e 0x13c47d34a3f89de 0x2e9e34882ea9557)) (q (w 0x1bc25fec3cf10e5 0x3a1459b4c0d85a6 0x2bfc4fc86d503da 0x16a45078a09145a) (w 0x1d646aa49f9873a 0x7b40a080690452 0x217c30883310532 0x3cfc5ac83090b52)))) (q (q (q (w 0x214407980e106ee 0xd6443581cd0b2e 0x216c28e8f2510b2 0x476988690b52) (w 0x1a8c2ab8a4310ee 0x2ff400283cf10ca 0xe744fc8e2a8003 0x21742cb8851059e)) (q (w 0x3b4c434885b0002 0x21dc002886517fa 0xddc5b74001879e 0x3b9c2cb839110a2) (w 0x2ff47698869162e 0x216c00288650002 0x1d946e04001879e 0xd6658282f28663))) (q (q (w 0x26aa1e7ca711355 0x17fc59c4a71859e 0x2c161bb89ec8bff 0x19141fb8e3b1c95) (w 0x2ff60f58304962f 0x28da609c1f51c39 0x38a453787271566 0x12b43404a6f81d2)) (q (w 0x9e459c86691646 0xc644798acd0c9a 0x20a425686828633 0x1e441df85810562) (w 0x198c5828a29141e 0x38fc45e8ee70722 0x174a60fc5930d6a 0x1b025e2c6c5178a)))))) (q (q (q (q (q (w 0xb3c09886c181d2 0x2acc5048d429847 0x30960b187270e4a 0x304a0c9c6450325) (w 0xac45ad4c13827a 0x3e0c7cc8784985b 0x95c4a54c37827a 0x31762618cba84af)) (q (w 0xc6463bc5812099 0x173c28e891504ae 0x95e4e888bd0b56 0xb3c09e8b81110d) (w 0x2ede0988bb69703 0x11c05887131b91 0x6942938189094a 0x1d045aa82bd0342))) (q (q (w 0x33743c88785077e 0xe6c09e81f51826 0x283c5048fa28163 0x3b9c1508bc4894b) (w 0xa1c33580b113a2 0x23cc4eb836f165e 0x1f842cb88990b56 0x2a5c4a58915094a)) (q (w 0xde44894287917a 0x62414d80b10cc2 0x1d0467f81a1034a 0x33743c187851002) (w 0x2c61cd813d03ea 0xb7431682a50769 0x2e146d541a58d3a 0x262c264884b0182)))) (q (q (q (w 0x7ac0038aed0062 0x12fc182830104fe 0x2a3450d887284ff 0x12c40d2827f01b2) (w 0x27447738e3f0972 0x19a44e385d30162 0x34d464d8471092e 0x129439287e1050e)) (q (w 0x16ac4eb8005122a 0x1b242cb8899117a 0x252c6dd85930d6a 0x262a058c931152e) (w 0x1a820d2c84b00ea 0x70c23c827f89ee 0x16ac61242878382 0x3b6c45580e90256))) (q (q (w 0x2d4c00b800d0026 0x310c7cb82d90b02 0xdbc35a8593050e 0x3dcc2308c768537) (w 0x147414d8f250b2e 0x30dc3df429b8b9e 0x3b6c1c88acd0e72 0x172c00b800d0026)) (q (w 0x165c2c08b53209a 0xa1c14d8a790c9a 0x164c35a85cf0a3a 0x9e4340429b9886) (w 0x165c1c643b58c9a 0x12b4339835d076a 0x118614d86691646 0xed22e5c3771105))))) (q (q (q (q (w 0x32473c4713895a 0x308c42c40c985ae 0x308c429473990fe 0x308c436491390f2) (w 0x308c4314aed9126 0x4f45768a0d1112 0x2f6a39cc7391226 0x9c7b4491384a2)) (q (w 0x385c3fc87590ef6 0x7d416781cd020a 0x2bb60748c24820b 0x28244d58691166d) (w 0x2cde3fc87f10ef6 0xca40f6811f1dd9 0x3bc449d4b53864e 0x28c40b44b85914e))) (q (q (w 0x41464a89aa9463 0x3bc44c74105859e 0x18125e2c8c110ee 0x5a23fdccc10ff6) (w 0xddc0748bdb9eea 0xb3c0988eee9827 0x308e4a78877131e 0x260c4e581bb10d5)) (q (w 0x144c30341bb9286 0x415c1c989c4984b 0x1cbc3bd8f8302c6 0x27fc3ed806f1792) (w 0x103c09882cf0a4e 0x2a6e54d8444938b 0x1b0616783770d81 0x1a8c472c64511c9)))) (q (q (q (w 0xc4c3468a50986f 0x1a4452647b38f66 0x7d450687b30b3e 0x29746014a4d881e) (w 0x1c5fe4a5190b2 0xa9459782130a2a 0x12c42c08eda97fb 0x30dc34e8bfd1b56)) (q (w 0x361479086a31dce 0xc2409e8a0d10da 0xb945288dbb0b26 0x16ac588886310ae) (w 0x2172528cf1510a6 0x21dc78a8a510f62 0x9fc3c74a519e2a 0x19841888497059a))) (q (q (w 0x2f2460d88150722 0x1f6c32c82951a06 0x149c70489fd1dda 0xd3409886b512ae) (w 0x18442f9840f0612 0x2a7a13fc90d0bda 0x2b4459786730542 0x68c13f85f51936)) (q (w 0x1ad452688c510fe 0x294409885970b26 0x6840c48dc88347 0x58c3a08d0301ea) (w 0x3004392878500ca 0x16ac1cd84a51832 0x261c44481f5115a 0x165c58881a3120a))))))) (q (q (q (q (q (q (w 0xc24528834d0262 0x36ac2588ad081eb 0x1a8c773869d17fa 0x36ec4878d851e42) (w 0x3b9c45b41a18612 0x361427b8d3a8347 0xc442cf87d9059a 0x12940d183911dbe)) (q (w 0x1e40b38725141e 0x4c42c986b50342 0xbe4289860e8343 0x1ad43228c9b0d46) (w 0x70c79088ea8347 0x12c42c08f4c84ff 0x198c34e8bfd0c56 0x361479086a31dce))) (q (q (w 0x36ec2c981a1130a 0x68613f83091622 0x6820d1c1a30d49 0x3d60d18a5101ea) (w 0x18440b68b8511fd 0x2ff46d5416d8a3a 0x229c500869d0812 0x1e479086a31dce)) (q (w 0x295447f89451276 0x68c07a816d04fe 0x3d65288dbb1622 0x31e06386910f65) (w 0xbca0b6cdbd19fd 0x1c4c59141a39caa 0x38fa13fc6691dba 0x1e479b42a18b7e)))) (q (q (q (w 0x12c60fa8cc0859b 0x2742330c4d51089 0x17f2389ca0f17fe 0x33023a0c1cf07ca) (w 0x282456d85270f9a 0x164c7aa47cd881e 0x4c406348458b02 0x31a4abc1f5018f)) (q (w 0x3d62063c1f5081e 0x1c9479b4a0189de 0x7d44da4a4d9dbe 0x2e160e68c12953f) (w 0x41125fec47907ad 0x15fa2f1c39b0bc6 0x16ec526457f8b8a 0x102468f4c7b873a))) (q (q (w 0x1c943158a0f1412 0x4c4600816703da 0x18be2dd862e991f 0x3c6a64aceb91659) (w 0x29140824c978cd6 0x165c76e85ca948b 0x19361b78a790c9a 0x3d7a650d02b05d5)) (q (w 0xacc1e24ca99716 0x32a665483991957 0x169c2d08ba90eba 0x32ce4ef889d0baa) (w 0x8b265dc0771ce5 0x1c430084471ab2 0xf7c7ff86f1039e 0x23b457746018eba))))) (q (q (q (q (w 0x23b61d6813d144a 0x129a551c5591545 0x12942ee4cbf8bda 0x340c3f78bd88bbb) (w 0x32ae1d08caa97b3 0x1172667c2c304c5 0x33f2670c559012e 0x1b42884ced80da)) (q (w 0x282447c85d899ef 0xae41e348f9945a 0x197c3664cfd86f2 0x1a340fe85268cbf) (w 0x11920fec9e9081e 0xebc36a46cd8986 0x1d2c4f087ba875f 0x27a40fe868909de))) (q (q (w 0x28b46c48adb1412 0x1a3c6bc900a83fb 0x12c82b8fcf03a2 0x1abc29185211056) (w 0x342c50f404b89de 0x156472345218de2 0x341609b8fa493c3 0x347e3198ec91399)) (q (w 0x33043ad82951a81 0x1bca14acd1f1d92 0x149a3adc0ed01ba 0x2ea47bb85d90876) (w 0x17541d48f769983 0x1ba43838cc100fe 0x1fe00f80db1742 0x3f21d4c3f708ad)))) (q (q (q (w 0x7c021807f09e2 0x59c0b185230a4e 0x3be4341407f9572 0x1c94319807e88af) (w 0x6a431c8d4d144a 0x1fe09885a9073a 0x148e0de81c31615 0x27a231cc40f1779)) (q (w 0x282461a85bb0d12 0x13c40a04707945a 0x13c638388b28283 0x114a512cd031715) (w 0x355a029c45d00a6 0x11fe6bf843f08fe 0x1d7c3788d051a19 0x1fba55cc3930e62))) (q (q (w 0x13640064c3581ba 0x3ad431d4cc1899e 0x340c613463b881e 0x1d363a4874d0dd2) (w 0x309e6818c270de1 0x27943bd86b50209 0x24c425885b5100a 0x262c4e3891513a2)) (q (w 0xe745224d1f9376 0x260c4828921131e 0x2c1459b4a45930a 0xe841364b05881e) (w 0xddc5b7896b072e 0x385c1ef85971132 0x95c4f28b050bfa 0x27440e685ed2106)))))) (q (q (q (q (q (w 0x1c40a043a1922a 0x8b44f485271b22 0x2b6c3838473077a 0x1fc459b87591412) (w 0x16a420781cd0ff2 0x149e2078bb48283 0x262c4e383a11261 0x32a21d0cc431376)) (q (w 0x13bc6ae47078de2 0x149e293849712d6 0x216c49080c711f9 0x3b7c4e74b059256) (w 0x1f642ea87390fc2 0x11c433983910b2e 0x260239cc5930536 0x26d44858869018e))) (q (q (w 0x1ce61d08d1f0e72 0x2e4c48c80e31389 0x243c488890d10b2 0xb3c184834d0a3a) (w 0x16d461181ba8fb3 0x157a0ddc30903ea 0x6ec4ea886d0262 0x31c43441bb8fb2)) (q (w 0x6ee0dd89b51216 0x263c52286ad0c7d 0x6ec4c2898110c6 0xe8458283a10e72) (w 0x31dc6458a788377 0x18ea230c51d08c2 0x1bc3f08a0915b6 0x103c59085d900ce)))) (q (q (q (w 0xddc43e864c8c77 0xe44591859f16de 0x95c14d86730cd2 0x2f3212bc1bb000a) (w 0x242c4348079170a 0x95e1d082571366 0x18ec26181fd16b1 0x21645c989190bda)) (q (w 0x1474487890d1202 0x3b6c1bb852683fb 0x165c2c0859310a2 0x50470b85fd07be) (w 0x21dc2f681cd0b52 0x28020a0c85f10d6 0xdf42cb8bb5110a 0x2c8426084c3178a))) (q (q (w 0x3745c281cd081e 0x1fec0fb882701da 0x22d428e8f1f00f2 0x224a0a0c1411de2) (w 0x1e460981f78b2e 0x5044e0886d039a 0x18bc459414183fa 0xa6e207807903fb)) (q (w 0x26d448589bf10d2 0x6ec1d082570282 0x95e2cb88888283 0x3a412b437d970a) (w 0x1bc481585e48a4f 0x1cfc46682b30572 0x261c1be806d0a4e 0x16a443181cd12a2))))) (q (q (q (q (w 0x27fa1bec981131e 0x105e0978065082e 0x11844c785a906fa 0x260443188d71316) (w 0x24144c281bb1276 0x5060a083a11306 0x329c23284ef16c5 0x344464341bb81ce)) (q (w 0x1fb4764839715e6 0x1cbc56d84731772 0x6ec0b487250e56 0x23f477888a486fb) (w 0x24ac42d89271242 0x24520a0c3a10282 0x16240a043a19da6 0x149e769898a88c3))) (q (q (w 0x179648a8f1510b1 0x2c02058c2e50161 0xdbc5a987cd0722 0x37b419982db179e) (w 0x27942d48e951296 0x26ec4e388730162 0x18ee23085e5081e 0x193616d87cd16b1)) (q (w 0x16a474a8afd10ba 0x3c54434886b14a2 0x103c17285e50c76 0x1d04408463b88c2) (w 0x1c944fd8a09145a 0x4940dd81690e4e 0x2c8426084c313fe 0x252c54b908313ca)))) (q (q (q (w 0x22642f6807912ae 0x25c44eb89c7122a 0x11842cb840f1376 0x3d448c47398c76) (w 0x1f360988fae8e7f 0x1f3447f83350c99 0x242c486873f0b52 0x3d45e2464d881e)) (q (w 0xdf444147d982b6 0x27fc4ab834d128e 0x16a459084c30982 0x47c1dc8079081e) (w 0x1f6436485a913fe 0x1e42308597081e 0x29540fe89be86fb 0x1e41be88e31282))) (q (q (w 0x18ec326840f12ae 0x330a0fec4610e72 0x27fc08f837d8a2a 0x36d452a89cb0b52) (w 0x26cc4738943066a 0x193403c895703fa 0x103c230863b0e72 0x38c45168ee283fb)) (q (w 0x6840b389d50e4a 0x274478a886d0262 0x330c08f86f68343 0x362a1dcc0d901ce) (w 0x32ac688863b8982 0x2ee43cc87ed15e6 0x1cb439784c3145a 0x5a430c87250e56))))))))) (q (q (q (q (q (q (q (q (w 0x29544ea85a90772 0x25940d08945066a 0x26d44e088eb139a 0x21b403c85971126) (w 0x118448789d11e2a 0x1b2407a41a183fa 0x18fc7188de081eb 0x2a4a0fec5a90262)) (q (w 0x16a423143b9872e 0x2e2c1cb8aac88c7 0x28b46558bd915de 0x1f843cd872f1412) (w 0x118c03285d50fda 0xcd46da837d023e 0x263c2d481fd1276 0x24144a8898701ea))) (q (q (w 0x3c5443185971112 0x261423089811316 0x252a0d0c5890342 0xdf67738319183e) (w 0x11862d488ed1179 0x28b41ef804b1b15 0x1dec4fd88191412 0xae43f687e30fc2)) (q (w 0x25ac2ea84970566 0x25c41bb8f3f1672 0x18444f685a913ae 0x4498846102b6) (w 0xdf44f2898b138e 0x12e48a89310342 0x4dc6548adf0c01 0x1d644fd8a2d0f5e)))) (q (q (q (w 0x1f843f28d4d0f36 0x175424b87ed0fc6 0x275c4b8839d1672 0xdf62d485971132) (w 0x47c1d182991601 0xc0466188bd06de 0x44c6f683330036 0x6e16d89e512e2)) (q (w 0x4ac5ab80e70ded 0x6c4398079117a 0x27942d4837d1296 0x271c4b886110162) (w 0x12c2cb8899122a 0x6e4dd898b0342 0x32ac41586af1b15 0x102c025c79b145a))) (q (q (w 0x2c843f687e107be 0x2c62d485d9163a 0x12e3f6804b0fc1 0xa666558b8b0785) (w 0x176468882b30c75 0x29b41168af31752 0x1e543cc8a2d0ea6 0x3d0414c422d8f22)) (q (w 0x130c0258d110eba 0x33f42d480b10982 0x2aac6828e308097 0xf0c37883730ebe) (w 0x16a46558cfd0532 0x28b40e78c068163 0x1e443cc822d1412 0x12e02580790b52))))) (q (q (q (q (w 0x8b626482ab1095 0xb9457e839d1cb5 0x1e423142998b52 0x12c44142998532) (w 0x4940988943128e 0x27e2025c34d00f2 0x17543f08a2d0e02 0xa640258afd073a)) (q (w 0x1ec417286a50c22 0x23fa025c5a90002 0x1fe17285e500fe 0x59c0218ced0161) (w 0x4c43e687910e4a 0x218c49d839d0352 0x1fc02589871112 0x1ec41a68597000a))) (q (q (w 0x12e0d08c430002 0xe7464786651089 0x242c434894100f2 0x1ec4002804b089a) (w 0x6c0d08c430002 0x1e41c88c8e8097 0x21a44a086631dce 0x14226890b13d6)) (q (w 0x32ca03fc0010f62 0x1cb439787990fda 0x253c03c813102ce 0x3d4528873f131e) (w 0x1ec41a6804b00fe 0x6c62180010b2e 0xe7447f401b8342 0x3cfc451404b9232)))) (q (q (q (w 0x1fa058c37700ff 0x3b4c00d407f86de 0x6e00d8acf01eb 0x231a0d0c5bb11d9) (w 0x1a445634299829e 0xaae0e683e11cd2 0x32ba1bec0911f59 0x2b146bf444d8232)) (q (w 0x251c57289d688c7 0x17961f086308b77 0xf4a300c6651999 0x1ec44eb46199656) (w 0x18ee1d186d48c63 0xdbc31fcb130a11 0x1c9c0bd8ab314ce 0x1e415581691386))) (q (q (w 0x261c31a8f251222 0x2dfc496899901e2 0x3264326c9d713b6 0x16ec437863113ae) (w 0x229a2ddc9471352 0x7bc64446319e7e 0x28a37bc30f0d5f 0x53c19740a3890e)) (q (w 0x1cfe2d588ae8e73 0x84a3e6c39b1311 0x1f66313862500ba 0x252c1678abf1d11) (w 0x1fee02e832e8fcb 0x204649180051249 0x35fa40cc41d0a65 0x2a947b4482787c2)))))) (q (q (q (q (q (w 0x17042a288189057 0x299c5d58f689033 0x221639388459566 0x337c7b18b2b07ad) (w 0x1514266841d1032 0x17046df44cd8b82 0x1b2c7e948c78a8a 0x4c00b800d07a6)) (q (w 0x1446d48e38a8a 0x1476348ed91be 0x1a6c31649579b9a 0x170426949898a66) (w 0x271603c8dc489a7 0x14e429b85750b99 0x5a4011850e8aeb 0x299c3f6872f01de))) (q (q (w 0x10a431245cd8fc6 0x7c0b149eb8cde 0x1046bb401f82ce 0x27e66ba816302d2) (w 0x1767f8805d1ff9 0x142402080230d65 0x28060b181690a1e 0x24f2522c69f0a65)) (q (w 0x3cfa528c93f000a 0x32544cf4a5586ee 0x3fe434a8f20954b 0x2afe000899e955b) (w 0x2a9428e843705e1 0x18be31788ae85e3 0x2a9657587b1157d 0x2a944cb840f0c5d)))) (q (q (q (w 0x2684575886500f2 0x3c9448342f185e2 0x28dc77242f185e2 0x1c9c3928ab31412) (w 0x19fa317c0e902c6 0xb448446578cae 0x279a55fc925154b 0x30ac47e4ac59b0a)) (q (w 0x2b1e4918bbf1242 0x2bbe155868d1371 0x2c160df81c30c51 0x172458ec5c7201d) (w 0x114c45d8618966f 0x186621181b70a9a 0x22ee6378c6511d9 0x6f40e08253071d))) (q (q (w 0x1446c438f84be 0x7041a08303071e 0x30a446f81bd0022 0x304461c8140871f) (w 0x5400288bb0f4e 0x17d447b80110016 0x1447b41418c22 0x2c4407a88f69177)) (q (w 0x5041a188bb0f4e 0xe3c2fa8c2911be 0x3d600a800b0022 0x10c445d823511d5) (w 0x23ac31486270cca 0x237c0e181bf01ea 0x3d600888f31852 0x6f4304864511ed))))) (q (q (q (q (w 0x215c07a88e70386 0x5063228df681eb 0x70c0df80111e39 0xa1e35d8286846b) (w 0x10fa1c7c3a31141 0x127624e8857881a 0x3fca450c6b51935 0x1c8245dc1c3037a)) (q (w 0x236616780e501f2 0x2cea475c0e51f65 0xa1a0e1c1c3037a 0x36ca143c47108d6) (w 0x3c457748ed874a 0x1c4476088c895df 0x6f40e080d901e2 0xbf43bb471182b6))) (q (q (w 0x146a17ec2cf0ee2 0x30144dc4b3b8a82 0x203ec4e900fa 0x170473a4b579872) (w 0x2eae2de8e749727 0x23c6344868711e1 0x1ef25dac1110a35 0x1ba20a5c1470296)) (q (w 0x3e0c07e4bc581ba 0x2f66184834d1a26 0x253a602c355049d 0x144f34c07818e) (w 0x27ec5328504983f 0x3c544d04a6594ce 0x2b5c4f24c23926a 0x12943924c77926a)))) (q (q (q (w 0x1a9419a8167129e 0x26c403c88c10256 0x154c2a0898f137e 0x322648c88770aae) (w 0x305c00f870701f9 0x178c3c887250192 0x25e44ef85ab1dbe 0x10a4300401f8252)) (q (w 0x7d41c289d50193 0x1e43508c010ae2 0x2f4428d898f0c06 0x7c4d8802d09ea) (w 0x21dc4d0812912be 0xbec17b89191846 0x7e49a8335129e 0x15c64ea80c7131d))) (q (q (w 0x94413b828110a9 0x322400f88c084ef 0x7e4d089351846 0x31dc00f8c890d51) (w 0x26844f289351846 0x7d42f68bee803f 0x180e76989be8bc7 0x7e4d089e5003e)) (q (w 0x279a383cb11131d 0x714609889d0b2e 0x2c444c7891900f2 0x392242ac9e510ee) (w 0x191c3034bd187ee 0x2f465e88e4a97df 0xc86264832106d5 0xdae0fa840f0f65))))))) (q (q (q (q (q (q (w 0x1ece4f28c4310a9 0x21563d98c3913c9 0x304e2d384c113e9 0x19c0fd8ab502cd) (w 0x2004147861e956b 0xc5c3c18a910d1a 0x4c40fc8d0b0732 0xf401c8b3a862f)) (q (w 0x3b41c1461f89ea 0x2ad443d831701ba 0xe0e09882cf081e 0x263a43dc5ed1cd1) (w 0x257c12e8b110706 0x44ea8f25129e 0x25e44ef8b7f1362 0x279443b82e5038a))) (q (q (w 0x279c46088550f66 0x14e200fc9a1003e 0x1baa12ec4b3096e 0x13e45be438380f2) (w 0x1ece6818ca88dd7 0x21ea1f8c47d07e1 0x16f47164855839a 0x25e62118fd290f7)) (q (w 0x1f8a548c3f91769 0xfba59dc7ed1f62 0x32c0328079090a 0x33b40b481970a1e) (w 0x1cb439d8ad502c6 0x193c66643ef81d6 0x3a45ba44858be2 0xb3c5ba464f859e)))) (q (q (q (w 0x373c3b14b7d873a 0x52429b4bb59956 0x119c238859c9847 0x1b2c20e800c98ef) (w 0x12b4246900e8d97 0x27142ec456d8ada 0x2de15780b68bb3 0x28ca157cc6d19fd)) (q (w 0x18b2463c8c702e2 0x310c000462da02e 0x36dc2cf8b78938b 0x216c000891f02c2) (w 0x154c2ab855b124e 0x1a8c4998b7f124a 0x33cc3398b1c923f 0x23243288653159a))) (q (q (w 0x2bf45cf884e8ca7 0x183c49082b1038a 0x16643528c990d0a 0x171c2b6900f0922) (w 0x3c9447e8cf30ce6 0x183a329c91b0ca6 0xf6c711484f8922 0x2484352860f15fa)) (q (w 0x246c79288fd1246 0xd1258ec8111932 0x2de635186a50a9e 0x1c51c4b9f8436) (w 0x1244675840300c2 0x183c42d85f107b6 0x23f475386a5089e 0x248c2838279173e))))) (q (q (q (q (w 0x2c7418481911932 0x24cc48f881114f2 0x171c427900e889f 0x20442278cf30ce6) (w 0x2c8a227c933123e 0x161480785c90cea 0x113c4408599168a 0x247c40888c914f2)) (q (w 0x17d451d444f9266 0x213e15682628ceb 0x28e66798b2306ba 0x1a945bc82370d09) (w 0x248c28386530612 0x28e459b85990ada 0x232453c844f04fa 0x19d4499891f1022))) (q (q (w 0x15b66278926889f 0x161459b8db7201d 0x348445246538b32 0xe4448d86532076) (w 0x2044753885b1246 0x28e67928933123e 0x299c18786911739 0x33fc40287fd1792)) (q (w 0x204451c8b78963b 0x1fa25cfc91f1266 0xc24711885b15fa 0x24845df8881173e) (w 0x20444918c990ca6 0x23f42278933123e 0x161480746539472 0x23f4792891a9473)))) (q (q (q (w 0x33a471280790252 0x2294227892907c2 0x216c81d891f1246 0x12545a288811246) (w 0x24844648cf3166e 0x247c40886531932 0xe6c58e4b379266 0x56c52e8afd03ea)) (q (w 0x2484773892b166e 0x248c22789291932 0x194c4528c1b0cb2 0x1a94499891f1022) (w 0x24cc3298c1b0cd6 0x7d469f82ae889f 0xabe67f88051792 0x24cc2818c991021))) (q (q (w 0x2c4449046539242 0x216a329c6531246 0x247e10d8a5d03fa 0x175426181bb05e9) (w 0x125c03c8e8313fe 0x165c0b0885b1102 0x247420786a30ab6 0x113c49a85a9125a)) (q (w 0x24cc28e881111fa 0x271449541618ca6 0x24cc28e881102c2 0x246c48f892a82c3) (w 0x1a940b0833916ae 0x24d4499851d1022 0x285c49a4161889e 0x16c472e41bb889e)))))) (q (q (q (q (q (w 0x246c753885b114a 0x6ec0b089251e4a 0x3dfa0ddc44f126a 0x118c66542f589ba) (w 0x19043228a3b177e 0x19da231c4371266 0xf6c80448a59ee6 0x1e45c88ce31996)) (q (w 0x246e0dd88fd0ca6 0x6ec47e80791721 0x12bc452491f8ca6 0x2eec158867d0d0a) (w 0x2efc0bd860f038a 0x118c48f8ce307b6 0x113c499891b0c22 0x23f43298079086e))) (q (q (w 0x56c81d85030376 0x1c08d44639102 0x118c5bf89228237 0x2492231c161124a) (w 0x118c42d81611852 0x17e45f1822a88c7 0x19042f582b103da 0x19ec6f986830c56)) (q (w 0x19942cc8a38895f 0x12bc25f8bd49103 0x1e6c6c986c6895f 0xcbc3da86410722) (w 0x14c40538bbd190a 0x24a45df84af0812 0x15044918b79086e 0x216c0dd88fd00f2)))) (q (q (q (w 0x1a7434a86a30a9e 0x118c4408df30bd6 0x24cc3298161124a 0x24cc23188811c06) (w 0x2f243ff8b40814f 0xb0c49b900e895f 0xc842cc88390b0a 0x15040bd836f168a)) (q (w 0x6ec47e84371192 0x194c0b0892508c6 0xc8635186751266 0x32fc33acba91aad) (w 0x1f9c57985f7104e 0x1d6453389fb15b6 0x1ed43d687ab1796 0x27ec79489b88f6b))) (q (q (w 0x419c0b4872714ce 0x1ffe3ae84651016 0x1ffc6888a690bed 0x2ef426084c30826) (w 0x1e43ffc7b5158e 0x153c491885b177e 0x10dc496891d0a82 0x113c49a8161124a)) (q (w 0x6ec47e80a71256 0x20e619089290ca6 0x24742818bbf0ffd 0x1e44948437125a) (w 0x113c49a85b911fa 0x24ac32984630376 0x16e64998321014e 0x2a4c2fc82b50fe1))))) (q (q (q (q (w 0x130c6ac84130d66 0x99c2238443039e 0x17b46e887b50e1e 0x3e2c602426783ea) (w 0x2c0c3bf89fb0ec2 0xad62f682d715fe 0x139c15a80fb15a5 0x24b4204843b1612)) (q (w 0x3e2c23f40fb873a 0x1e6c4fd8b970786 0x186c40287fd1006 0x99c038806901f6) (w 0x17b4496891d1a1e 0xabc32d865d03ea 0x165c4918bbf073a 0x64421b85b915fa))) (q (q (w 0x23f4227893508c6 0xc8449486530376 0x20e435380a71256 0x29e4998161124a) (w 0x3b4c40840fb8ada 0x29c493893301f6 0x73c0778bba814f 0x1a0c142884e81f7)) (q (w 0x110a0b0c35d0d0a 0x327c6f941bb8826 0xad616a86ae84cf 0x1b3c41a84af1061) (w 0x113e26c8dd88643 0x176a231c6471bf5 0x3aac219447f93de 0x12ec05b44af9aca)))) (q (q (q (w 0x1bc0338ba0816f 0x13d42a185328977 0x16e62a68de28adb 0x1767f8805d0861) (w 0x3432323c6491bf5 0x16c431d46539ae2 0x1d8636585388c77 0x379a3dacd9b08b1)) (q (w 0x119c74d47ff8122 0x20e62e48b229023 0xf74282484f8cd2 0x197e32f86d090b7) (w 0x10fc22380430835 0x1b4626085d08087 0x10bc29b48818b5a 0xb8c0a8832a914b))) (q (q (w 0x22421083a89193 0x4460888cd08753 0x175208dc00f0235 0x13042d748fd9baa) (w 0x246e1ce8e6c8b5f 0x1dec07b8b1316d9 0x24763f18a670fda 0x247e48b834310e9)) (q (w 0x1ed2491c0ed1789 0x1ed62a681b70846 0x2cf247cc5a911f1 0x2232493c35d04f2) (w 0xa52494c86701d2 0x12ac32b42958c22 0xb0463f825b08ce 0x31546f9869d1a0e)))))))) (q (q (q (q (q (q (w 0x2e8212dc33f0f0e 0x39a2090c121024e 0x142c34886578d1a 0x24b62138fe09257) (w 0xb6c180831f0de9 0x3234156832e926b 0x208c21842ad841e 0x18a42598937802e)) (q (w 0x13fc27e800f0be2 0xd7418e8300938b 0x78c00b431d85b6 0x1824249840306bb) (w 0x3544f982f90c16 0x13e434b80090be2 0x2627f80d309fa 0x2418e89c50c4d))) (q (q (w 0x24da004c5f101a2 0x189c19784b302a2 0xd9c35f800f0c52 0x17c416d80090d42) (w 0x1824249835c81a3 0x27cc17d8f130c16 0x34449a8109019e 0xda41b186bf06ce)) (q (w 0xb6c2f880090d42 0x83c6f782628013 0x34600480150be2 0xcac13182fb203d) (w 0x5416d80cf055a 0x33e2f880d10012 0x79430482850609 0x34c468826281a7)))) (q (q (q (w 0x5400480d1019e 0x32ba004c2db0be2 0x33e0f38e971e26 0x24b4322901b0c0d) (w 0x143de40d18be2 0x35600480d10f4e 0x3c4c1568b2f0609 0x3540f38e9702ae)) (q (w 0x35619982db0be2 0x181a156c1bd0281 0x33c068864507a6 0xb6c2f882ad01aa) (w 0x23da068c9e30012 0x24b41e940d5855a 0x34c305803b1e26 0x2416d85f103ca))) (q (q (w 0x34619a80d081a7 0x17c410886291906 0x1ec44b942ad85b6 0xab600482ad063b) (w 0x17c415680d1019d 0x1ec447940cf85b6 0xab6291823481a3 0x13dc1c28bef0025)) (q (w 0x16c19783670d42 0x98c16d86230862 0xab42f88dcb1bde 0x25ca1aec665019e) (w 0xf4a1b1c21103ce 0xd8a1b3c60b172a 0x18a410883670f62 0xab42f8800906ba))))) (q (q (q (q (w 0x79c1b3435d819e 0x189c312821107aa 0x33c15680090be2 0x24b474b831c819f) (w 0x242f880cf06ba 0x8460f3831c819f 0x3442f8800906ce 0xab62178fe081a3)) (q (w 0xf4c1ff86650019 0xc74108860a863b 0x83c0698263161a 0xb6c3148625160a) (w 0x33c15680d10012 0x2c341e8420f8be2 0x79c30583ff001a 0x2416d80d307aa))) (q (q (w 0x10a42f882ad01a2 0x39fa004c0cf041e 0x2400581bd0386 0xab4068820f0846) (w 0x2daa004c5f1019e 0xe1c18240cf89f6 0x240c66140d183ca 0x219a069c2db17d2)) (q (w 0x24220f2c865000a 0x181a107c907000a 0x144d64211870a 0x160c08d42ad933a) (w 0x3a8a18ec4f70a36 0x17c41c282110caa 0xd8e2ac837c86bb 0x2e821b3c3f70c8d)))) (q (q (q (w 0x5021becced1f7a 0xf463228dfb1d16 0xa4618882910625 0x10be2bd85871051) (w 0x28a27fc5891659 0x53c0a540a384ea 0x146e27d8baa8297 0x25e2311c4fd1845)) (q (w 0x249c0b046298a8a 0xcc6319833082c3 0x238a14bc2cf052d 0x6fc30c464788f2) (w 0x18662058c12837f 0x34a32ac3e114c9 0xaf420a40d3a042 0x1a8606e88cc882b))) (q (q (w 0x2ad2361c5ab0d85 0x1b407d48cd825a 0x236642f88d881f7 0x24ca471c4df1af9) (w 0xc4a496c87501e2 0x118a49ac2cf1c16 0xa7c3ec493787ea 0xa823ecc67f0c4e)) (q (w 0x2b3466a42a18d76 0x25340d088be92f3 0x27be5748b82938b 0x1a545c3829f0c4d) (w 0x12f626884bc8c4f 0x205c23285b30cbd 0xfd4323465f9fce 0x18a631480c90c2e)))))) (q (q (q (q (q (w 0xf541eb8ef70f7d 0x269400289948c8f 0x59c0969066902f 0x119425d8a1782d2) (w 0x276251cc5ad1baa 0x1bc03386f320ce 0xd3c18849d9942e 0x10b4300434f86a2)) (q (w 0xd462f88bef0026 0x1f62216cb7b1241 0x18940f381e1008a 0x1166fd8df70be2) (w 0xfc622283f10885 0x6ea222cc3d014d 0x12743dd86b30976 0x1ea0ddc4eb09da))) (q (q (w 0x24864cf87d993b6 0x245a50bc775117d 0x248663789af1242 0x39bc29b8fa91069) (w 0xe74348868909ce 0x248663289209477 0x253450b8ed3133d 0x247c19f83391266)) (q (w 0x2932490c9171242 0x22fc526c39b00f2 0x24842cf8c4510ea 0x1e463d88be94cb) (w 0x1d444fd8efa94d3 0xb543578af30392 0x2ad618883150d1e 0x1a8c2b08a6910e9)))) (q (q (q (w 0x40643bf4a699242 0x258c45f4ac789d2 0x15865638561088a 0x1b841328671170d) (w 0x1bc41c887310dbe 0x37c4e98ab50822 0x1e403e8e8701de 0x158443a8131018e)) (q (w 0x25d44ed83e1158e 0x279c532892111ee 0x17203ec4e914d2 0x248406389d31292) (w 0x29a44f384370a3a 0x21d202ec07d1392 0x2d4202ec05d188a 0x26ba03ec4530922))) (q (q (w 0x31344c6805d189e 0xa5a02eced3133e 0x1dfc5598f6901da 0x37e3c188011772) (w 0x2534077c7b1014d 0x1c9a02ec05d0823 0x263403c81691ac6 0x3c42a389af1242)) (q (w 0x267c02e8c4510ea 0x1a3c607405d8aa6 0x73457782ab0f9e 0x174351456181e2) (w 0x2a0c55e405d989a 0x1cbc3f688f89243 0x1744f148f98e4a 0x16ac7748c1892c7))))) (q (q (w 0x24d2532c8bf0262 0x2a2a49ac13103ea 0x1cbc3bd8165043e 0x3c44fb819d0fb6) (w 0x59616784e90262 0x1c0cec4310f45 0xb3c38244318806 0x30c44c6470589d2)) (q (w 0x2a0e4f1836b14d3 0x3e4455acd0b1571 0x72c27484410efe 0x21d45418137038e) (w 0xb3c4ed8975126a 0x883 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139537711398584407),(1,93702598165064096694992915),(2,16979255381),(4,127008962437301),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,9335079439123485098071),(15,139649050722388),(19,1333088032240345093),(22,8412530502476195242009),(27,11843233081519421972505),(31,1148557008704037026),(33,812187196989031197201966637124),(34,71939794170730649035915445),(37,1144014372185038888),(41,972891882211803271),(42,13825794191),(43,1035941177416278159),(46,16913473761),(47,64987179143083960426365063),(61,92915846799445),(62,8412688191693260398790),(63,851272697073377320),(79,47189743978921096183509524786616369169),(80,1139536614907257008),(81,1207024624592855044),(82,247718872306884616),(83,16711581748),(85,4422080338314117699579800034803847),(86,77078356084374783311388834),(87,28791529569),(88,6198678019248956440605),(89,140203706269907),(91,16040190086),(95,76473081297118850762317849),(97,3468379733113528778777),(99,3800421132487614603289),(100,127008962699471),(101,1531270604228059155),(102,76473745609631424151191720),(103,1139534965237276850),(104,9335083925129450070164),(105,828762948898046100),(106,15504023715),(107,63475284052849770200481939),(111,770029838001851637697752670233),(113,4685936917164583174191),(119,16711606324),(122,1335320),(125,3726625135248686653445),(126,207993875794555023565875363844),(127,4381493223491685054086858595696774),(129,1031441426146336915),(130,762647537981720837778584281129),(133,33249260523574189116170278),(136,7969952822022145908869),(138,9297983256004196859958),(141,810733705035423879),(142,127006881923171),(144,14647012049144898576388),(157,8781690619464139612343),(160,139103724937380),(161,6288235297788053268561628361850898),(162,56493934318554594588990029334650601476),(165,824242854582845526),(171,117657945956485),(172,963869838073323654),(176,114362028630178),(178,28412966877248819520938009),(182,11474370266437979136041),(186,1022421581367271574),(189,1139536614034833596),(193,65289927187904618030112904),(198,1117003218775326857),(201,9335092958717722132648),(206,571996610354788228586070671494),(208,69824827285535),(209,1607818055877165076),(210,1117002668414541833),(212,124830113842983000930181145),(218,15089819494550180372486),(219,1040449724912705683),(220,136904298651801),(221,32704756601788351189812915342715224059542629457924),(223,69823399128566814393819289),(225,15369609379),(234,1932099771184070729),(235,4848067889464883355353859535077400),(236,732948758531360015135107252228),(241,127008761307337),(242,1139528367697231896),(244,810742502202318980),(245,1026915284316102788),(251,1139537163856953372),(254,4685936918815998140441),(255,507587455961990950708201242668),(256,10847144912193109417990),(263,1139528367697362984),(264,8707894651365021622478),(265,819750800968704134),(266,1035927981531660455),(267,1035923583082487942),(268,1035927981732978822),(270,31133566412661804285370376),(273,12987985061900918005828),(278,5030510527697029477226264367079497),(282,127007955943587),(292,1261054628464893974),(294,21542740062),(295,32038784983802034472189980),(299,1139527817135456284),(301,2810232855801530446327840670742838545204093025),(302,1076479072627450006),(304,7933036810931807658129),(305,102266259734690),(307,9408961004756473987169),(310,490934144717955118),(315,139653413183653),(317,1139511872942645421),(319,9408979002109734609058),(323,140202431127715),(328,767611684168060962188527058950),(329,1396146124410445839),(330,59485508650031222213458178638443257922),(331,886454532439467932373360123908),(332,8523364151435908800665),(333,554635524795084800213154865177),(334,128452426897000134244352014),(336,140203236532443),(340,15839125671),(341,30528992889953937791459348),(342,139104865665236),(343,38387453520386983515840553),(346,2150098842696874520912291057254404),(349,1139536056761974812),(358,10330568534579856269337),(364,9408978992213727133853),(372,18135842874291025357209612),(376,9187433412439512350793),(378,139101979672721),(382,93393320049403090404974596),(389,1400633229484130312),(395,31133049903827740552192025),(396,9408979024651333656759),(397,4685909895568832061460),(398,66196658576715274691739783),(400,38387896273771049448300582),(401,3800421137435417001991),(408,4095636594410358423596),(420,2150145887743282344719585862893574),(421,139654620520508),(422,1491011),(423,1396149423549374486),(424,1040457422635303047),(425,1396146124410314777),(427,1148557008704413871),(428,1337602078234935316),(429,126035017979635242799349786),(430,4685803660875844981924644397580420),(433,7859218300090709098629),(435,1040457422299799725),(436,124258908332187),(437,31133049917338539434254358),(445,11363433064927097757716),(446,983009019209995691254937231378),(447,851279847053607069),(449,89464311009554755215458329),(450,1031444175731146949),(453,900789750972612668),(455,10939785279),(464,123709353689128),(467,1720444882952609823),(468,69218862422775455957721223),(471,14093884489946221633567),(474,1139541561568633005),(475,17047216310),(476,2576128490155799620174094440710188),(477,136904298659993),(480,1441184869329002535),(484,80273342496835),(486,1540300898059345987),(487,30527664611779644701933609),(488,1139537714687410376),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(500,15503483006),(502,11363649242107861958661),(503,129660983885322677324587033),(504,812186592452325402544458235908),(505,954809304182104087),(510,1139527815927349276),(513,954875284611965060),(514,68916741670855888258367620),(515,1026937276964839556),(520,138555175649332),(522,279245718563242001),(523,3800452665380647936007),(524,9408979002109533274286),(525,12027736550504854511622),(533,8191327264457945718919),(534,9187491968584946090036),(535,136354543083726),(536,38386042732762288591172976604173746344),(537,1035941177416278150),(538,69521204585161854402232454),(540,10920936384940078211079),(544,5111422262065586506009171032580116),(546,136903694426164),(548,124809201172684),(550,8449568153646822473861),(551,125907840344240),(555,1585397922530074718),(560,1116962533086519351),(561,127008962617540),(562,15053020595190753755202),(564,923326993851793540),(566,1900524953319499691610939065681275752275786290126536212498),(567,932334193106534532),(569,124826276812127629019258942),(570,986377388634980484),(571,2150190453584401461496005454520324),(572,119860593524899),(575,436893145997950996),(576,1144051208039678036),(578,1121527164602982526),(580,15385070990219155111948),(586,140204712763580),(590,108210962383546307593183300),(591,15827729787694709129230),(592,1396161517908647961),(593,115465033918153988346667033),(594,1860039978256883743),(595,13209454080476299665487),(596,1265581320588156950),(599,631418941461512557183219908808),(600,108202661339699891323461673),(605,14647043593583743614985),(606,8781663611061588770958),(610,29319919473868719998050324),(611,1585320401457225745),(613,154487088627732),(614,8302003220902126739618),(617,8302007728900203085969),(619,1013429776953188485),(632,124829855588569268135583817),(633,139102180974737),(639,139103322095700),(640,3210003715043230998553),(643,860291444757594268),(646,25692699239116720285319180),(648,1261037034399662085),(651,8449626718586067517589),(653,1013430327178879111),(656,28320028682343657189770624113516424199377566875652),(657,125908377215139),(659,123709353951304),(660,1441185968840613917),(687,4685909891718528278550),(688,3726625148993387438105),(690,2693494877130267500564),(692,1387155418165714973),(693,7859159753297432559769),(694,999917329072046233),(696,628943060570866151695617171481),(698,76775054659769705311027350),(700,2287666510258040602644),(703,1148557008704381135),(722,193520556793887),(727,1585320400450560031),(730,38387195238940657974698025),(732,8191322758109136871577),(733,7181353014),(741,819740898182479925),(742,194069506760709),(748,29319919473868719998050326),(750,53332152868895),(752,125907840344228),(753,32644797613767974040444964),(754,1603340297994674249),(756,1013431976445812881),(759,15302434965),(761,15436906723),(763,186923084324932),(765,129756332417199),(767,9408979024651333738672),(768,127008962633926),(769,1144051208844984416),(770,10920927384338228887560),(778,14130701413051953504329),(779,1040455223679312073),(780,436896997912944662),(782,9335178527113125241013),(783,1121514519010779269),(784,1148538315932745878),(785,972895730300821651),(787,77078282337941328869294242),(788,1040457423105220809),(790,9408911461311678300326),(791,31133049917337438513209366),(792,819724957679845430),(796,99135717629532080812924953),(797,1720444884026662943),(798,119688342114800850189107244),(799,12545173125540996358164),(801,200118431744044),(803,534855082711522775972787028022),(806,7933000772237975707673),(807,2287666511357753401369),(809,108210298300759652438523911),(810,1878056575655551012),(811,30528439411059537521967124),(815,8276168942867201505423600160178242),(816,1008921229388414992),(825,140204712779966),(826,871542734464565929325963526188),(827,1144045712428351662),(841,1031424932129742981),(848,391842307055493139),(855,2150098843603716459575852614696964),(857,32039670540121858879045636),(862,9408969982265559056532),(864,247727118509875222),(865,3579060197555785949209),(869,8043748802220925706402),(870,1010191112170163810792387452994),(872,1585320401457242185),(873,107598198429891477224464425),(875,8264573737319042293785),(881,101717107875892),(882,1751936540138848260),(883,6198808653876867432469),(884,1769950938648330244),(885,972894630655205523),(886,3449113),(887,1751958533056086060),(888,1823994134176776196),(889,1842008532686258180),(890,7748447747163028619411),(891,421967748591700400767235875257951832915972),(892,212945635140021792123253735428),(893,1769972931565568044),(894,968391031363379333),(895,1585407273547055201),(896,1720444882952634419),(897,138544975437911),(898,3210116305033915301908),(899,1144051208844984392),(900,2150158270771006118234128973406212),(902,68916741666347340694462600),(903,31133566403654604560826376),(904,1139500321626857493),(905,1022613434336321741398120587289),(907,3481873),(908,14352044320389790793794),(909,65289927187903518518485139),(910,8523368657784785150088),(911,6789217066326523355284),(912,421964425521710937570674693505602948218884),(913,3350807),(916,2629913),(918,3514649),(919,3547417),(920,1819512527802261548),(921,5608382203394840256536),(922,1148557008100040883),(923,3416349),(924,7932955736241568268441),(925,3514653),(926,3547421),(927,954816453692547156),(928,13134536697924534214661),(929,3547423),(931,7379080475038257160217),(933,3252519),(934,730469250679269274514310184966),(937,3449129),(938,163279154610184),(940,3547433),(941,15089733919008555704326),(942,14942340130748496445506),(943,1783483730447679532),(944,549711271869839665271319838870),(945,1819512527466643500),(946,1842030525603495980),(947,7932928714643804045465),(948,1176501089039917271056484411686916),(950,1396149423549374502),(951,83568722632727),(953,2531609),(954,382836208453279769),(957,3547445),(958,1337638912008798246),(960,1396146124611641369),(963,136903493492920),(964,80273342496875),(965,1589840494832894014),(966,13208332681418425950249),(967,981897982156013608),(973,3547457),(974,1026900988382969956),(977,8523413684433464918150),(978,900800198816596040),(979,954843394345042004),(983,3449161),(984,16711606453),(985,6490633536406168386434417777876998),(986,69823399088010775026008198),(987,138548264091780),(988,1143994578694602878),(989,14610298737421724516418),(990,963850593599782998),(991,819735405523927094),(992,1035908187637710950),(993,77078171616918101954863252),(995,114363102265519),(996,14906410433264178659369),(998,3209981193195327004680),(1000,3726665689088762912790),(1002,76472860093848946206097584),(1004,138549807210581),(1006,684627416702812184),(1007,1008886589873487968),(1010,74960116002953724585811990),(1012,136903627571353),(1013,1148554259522642124),(1015,423386195406520339),(1017,1878060425020088388),(1018,3481957),(1021,7342659925882862485639),(1023,7785431311701242953865),(1024,3481959),(1032,139653010940109),(1033,13134568224770857803817),(1035,1139536064413335652),(1036,1013428127752904905),(1037,13209264929289064030255),(1038,1040455222470844551),(1039,51177427936563469212387987540404125700),(1040,8449581680390435315848),(1041,125909249663177),(1042,1031448024021803144),(1043,13134568225872584286281),(1044,136354073264332),(1045,267425577478387965482737369108),(1046,1031448023216103557),(1052,1148557009174061263),(1054,1139511872942481555),(1055,13023856208741721776148),(1058,15385039467768931754004),(1060,1842030525804879918),(1063,140204712845519),(1066,31133566403653505653219348),(1067,12101528027100852330564),(1069,1531270608053706825),(1071,548888),(1072,1116993323170717828),(1080,21476401329),(1085,1013430327178879126),(1086,139099160346652),(1088,1585336894332985417),(1090,10367525079719933714452),(1091,1396163716932059167),(1099,10920801280799883427865),(1103,15237474527328594370598),(1104,140204712960188),(1106,8523368657784918950023),(1109,80273342496798),(1117,139103590449315),(1121,139103322087600),(1123,8302003220902126755993),(1124,968375087236694163),(1125,1121500773102297223),(1126,3800358072196891090951),(1127,1031442526463713481),(1128,127008761045158),(1129,1008928926306238620),(1130,186922681524277),(1132,51509329334359951176778211917119528966),(1134,16711590041),(1136,1116994424628510761),(1137,1148544913673625776),(1138,1139537714687451349),(1140,175930383761439),(1141,14647097636781151133702),(1142,1720444884026351671),(1143,65289853472986468395065491),(1144,554002134573162569),(1146,30528845325015145781846047),(1148,1265581320789745743),(1150,119696643221691613122756674),(1153,77075810226508334890238102),(1161,12819284141),(1165,1441221703438245905),(1166,1589817401732931613),(1167,1135044007710490648),(1168,30528513261094473681895444),(1169,14499438108649850052614),(1171,105016045478050),(1172,7895909108658213396501),(1173,102762421292389724458352660),(1174,1135006072345108501),(1175,1035941177416278183),(1179,127008962617545),(1180,140203572125872),(1188,1148554809681158351),(1193,1148557008100081846),(1195,9335034403677772824780),(1197,9371972920119111884869),(1199,139650191056927),(1201,2064609),(1203,591805162583386717836973244550),(1204,534855084371945943980223701127),(1205,53332622671920),(1206,109963377180735),(1207,136892821962776),(1209,136349240836228),(1211,572008833749540902),(1212,1148539963052490914),(1213,136902688022681),(1220,71939609662750368669941926),(1229,139653077254228),(1237,11363649245956354228265),(1244,12544240880419607224340),(1250,138550679953495),(1255,9335011851584640819224),(1260,123622995615123215393153049),(1262,1396149973305188390),(1264,64382716314351885230456980),(1268,12618036868861838114889),(1269,1148544913740849359),(1270,139104865656860),(1271,1135037963283595461),(1272,18858385502),(1273,855785096552554646),(1274,3579091736498750930966),(1275,1540282755446382614),(1276,841883855432596264896902144020),(1277,3416421),(1278,3468379737509561810964),(1279,3468379737509561810952),(1280,841883855432524203454439301140),(1281,12618009843414641926169),(1282,11363577188362718978073),(1283,11363577188362450542617),(1284,3383639),(1285,2810185),(1286,31133308234815862091358230),(1287,3383607),(1288,1121513418626170952),(1289,2287643992258225815572),(1290,3136225745947647483926),(1291,1134953839032967193),(1292,139103321096220),(1293,1261055728110739476),(1294,126034243319974085320417305),(1295,8194856082979735404881305390972934),(1296,8523413677835724071074),(1297,1116962533086240797),(1298,262463237855234218180017823750),(1299,1540282755446104086),(1300,11437373172956055117855),(1301,139104865755220),(1302,3383679),(1303,140204444541157),(1304,2951807853050911162376),(1305,1013428127551529110),(1306,7969952822025367494789),(1307,1387154318519672857),(1308,25577694894906750154112539950533017660214971932690),(1309,65289927250924223131705399),(1310,130306355789908),(1311,1540282755714834454),(1312,119307279958088),(1313,119302649348120),(1314,999917878962077875),(1315,109957605916744),(1316,119303454654488),(1317,15385071001762416369684),(1318,28412966823205623187103769),(1319,1261048029516038161),(1320,1139528367697477686),(1321,279256165802983460),(1322,572010482547023901),(1323,436900846740586518),(1324,38387195184879868917915677),(1325,4685968444013859700798),(1326,101715093651496),(1327,15034155104),(1328,13245226163519336554518),(1329,15385039467770878173204),(1330,76165905695931838176215065),(1331,3416405),(1332,138555176460360),(1333,139103590695108),(1334,3514721),(1335,3468379728164115685401),(1336,11363649245956488470569),(1337,228704928907344),(1338,65289853477490068022427795),(1339,3579091735399239286804),(1340,140204713017532),(1341,12618144960200965808201),(1342,8449622213886123122823),(1343,1720444884831944759),(1344,30527332525343722908581896),(1346,2629943),(1347,887255857514053640),(1348,30528070408622419048865812),(1349,11363577185613537116185),(1350,1116976830227316788),(1351,1121512868937465940),(1352,7969952822025367265413),(1353,262470492037476332793191841836),(1354,1148557008570138820),(1355,1148557009844887733),(1356,959370087072440467),(1357,2951807853050911178760),(1358,7933005284632488460420),(1359,8486511133003174191143),(1360,175930383663135),(1361,7859249834636969451655),(1362,68916667739741308687400985),(1363,262463237744567271133242507268),(1364,900767759061950487),(1365,1540282755446136851),(1366,140204444541118),(1367,38386973864497125549072406),(1368,270245118056202276),(1369,3416373),(1370,421967749342211455522458759613479662010372),(1371,9297595910146922586120),(1373,262470492295739760873408970758),(1374,25692699239112873404039188),(1375,68916667681155480130322457),(1376,119310501748822),(1377,119307279974472),(1378,9298280536465321476193),(1380,14905446626656480796713),(1381,9334881264245931221140),(1382,1148522920622260386),(1383,139104865755223),(1384,1139527817538895912),(1385,436895898468384788),(1386,3514709),(1387,16711590057),(1388,12581165902558564524052),(1389,3383655),(1390,1607841698397339686),(1391,1720444883154198590),(1392,139104194699472),(1393,67103352950426848959185046),(1394,136903627563161),(1395,1531270607113969684),(1397,16711606425),(1398,28412966764657727714304022),(1400,2150158270771006118241827769647145),(1401,1333121018059104264),(1402,7674750867053080797319),(1403,139104865656928),(1404,64987179116064012466552977),(1405,9187433413538822389784),(1406,1121498015665127448),(1407,1396185707164614694),(1408,27649359932),(1409,571990141716283430),(1411,65289410679057909577621637),(1413,1031448573777617060),(1414,1017933926738911410),(1415,972890232944361608),(1416,16711852233),(1418,1076474122878681250),(1419,9335083944373252595860),(1420,2150098844510337059828526384988164),(1421,186922681532467),(1423,136354073288905),(1424,3579091732649990471688),(1425,140204713033950),(1426,13134536697925339521029),(1427,1139527813913870360),(1428,14906410421716353761321),(1429,972891882211819653),(1431,1139514621721690274),(1432,846777897297813668),(1433,1387141674270367780),(1434,828762948898160788),(1436,139104865657038),(1437,194069506990109),(1439,175930383720496),(1441,1396149973036736550),(1442,1139514621251829917),(1443,968391031027835033),(1444,13134536697924198768681),(1445,572024229395677246),(1446,4685909891720205819926),(1447,671089676497059908),(1448,68916741666351189388239046),(1449,3854113441943198152676959230550089),(1450,3514711),(1452,27649646686),(1453,10920927384338698674214),(1454,139102516789276),(1455,9334881264245931221125),(1456,436896997308620822),(1457,436900846740586566),(1458,1396185707164639270),(1459,23689936956),(1460,1531278304836354068),(1462,1531270608053510173),(1463,53332622688316),(1464,3800308532600855928854),(1465,1540282755446382662),(1466,279256165802983444),(1467,15973613741),(1470,571990141716307988),(1471,16711868629),(1472,3468379737511575330847),(1473,1135037963283595468),(1474,3726481016211514793992),(1476,127007486189734),(1477,1819512527667970077),(1478,89464237222577360865640473),(1479,226507918942295),(1481,8302007728900404797575),(1483,3514697),(1484,423386198627786759),(1485,138544304021527),(1486,1531279404348096585),(1488,1787965337157812228),(1489,228700096462856),(1490,65592084914379326806704292),(1491,1387154318989631524),(1492,193520556679241),(1494,436900842579329032),(1495,210015244632123),(1496,1261048030589820948),(1497,436900846606368788),(1498,53171695959888906963146080612499423273),(1499,10330568524684251570193),(1500,3481897),(1501,1771072098453726330888),(1504,1126024165952250003),(1505,8412616117598292582454),(1507,196264503443464),(1508,3547447),(1509,3481929),(1510,1139533865322020892),(1511,846777897163571333),(1512,567041827846181653771925487748),(1513,1121496924677243028),(1515,436893149219569732),(1516,51509349614293674749765282574907785220),(1517,2213847999418284015624),(1518,1441321209106374676),(1519,1540278906014556182),(1520,139103590695076),(1522,572017632325533727),(1523,756674562896945192),(1524,828761849185280148),(1525,11363577184513824161817),(1526,4685855830930679390233),(1528,1139547609217368092),(1529,229253879201812),(1530,1121499673590669476),(1531,1878047779360841753),(1532,436893145997934600),(1533,1148556458747240655),(1534,65894242622850078675615876),(1535,93695551328666361425813529),(1536,2287643984011888607240),(1537,136903493353625),(1539,628928550730809070446285496345),(1540,972895731307806868),(1541,123160269340877),(1542,14942159966420623998980),(1544,136902688047257),(1546,8412688192242479177875),(1547,1261038134985170951),(1548,1396146123605008409),(1549,140204713033918),(1550,117651435364375),(1551,139646433157205),(1552,136902688039065),(1554,1062975421309198549),(1555,1002816059322052934992117514246),(1556,16711868569),(1557,12101424440460393652249),(1558,10921269684298993442854),(1559,16711491737),(1560,16711753881),(1561,1396146124611698719),(1562,423386197285609491),(1563,1139547610426417365),(1564,136903493230745),(1565,136903694672025),(1566,136903694655641),(1567,76169374120719644240347284),(1568,103367843513964111937658905),(1569,16711852185),(1570,16711950489),(1571,1720444882952609847),(1572,279256163923689480),(1573,279253416688271382),(1574,16711950537),(1575,16711950551),(1576,1121514514916573208),(1577,15973589168),(1578,136903627808952),(1579,4685720713594532995080),(1580,69823731201487537983512728),(1581,10920801280799883444249),(1582,12101519029247312207942),(1583,15237506057473788264470),(1584,6715317487940734992405),(1585,7822122132367738052740),(1586,136904298913976),(1587,1062975419295621284),(1588,2150128559605231334346751075393563),(1589,193520556761119),(1591,136904298897592),(1592,17047216301),(1593,127008962560166),(1594,1013430327178879174),(1595,138553499181212),(1596,1117010917370028164),(1598,136904298799288),(1600,1013428677844263072),(1601,896317493198864519),(1603,314470321470415540720478142508),(1607,71939609054679745840750600),(1608,65288783476258500376731781),(1609,8523251547150365376687),(1611,140201692618897),(1612,16711868617),(1613,139105000005820),(1614,7969952822025031950489),(1616,122112871452837652644347940),(1617,1022420481855627428),(1618,1022418282630906004),(1620,14906410421715883859997),(1621,175930383654953),(1622,139650796069038),(1624,981897982156128310),(1626,828762948898250902),(1627,23623114831),(1628,626473526762809314453939830934),(1629,1333105624627838993),(1630,9335178503470605254818),(1632,119860794826885),(1633,9371774752393350267028),(1634,77078355904215403845820578),(1635,13134545706772720951337),(1636,954848893111279751),(1637,12544240880419002884121),(1639,837766849014022289),(1641,8523409190730717003911),(1642,1148539963522252962),(1643,1130533264211607716),(1644,1135032463845400645),(1645,136903627710648),(1646,1396163716931960863),(1648,7859249834636835233937),(1649,1531270607113789465),(1650,3579051200253008257049),(1651,382843353399738388),(1652,382843353399721992),(1653,382843353668198408),(1655,15384967400829514850324),(1656,2150190453584585897409895756611588),(1657,140204712902846),(1658,1333157309995941929),(1659,1261037035473543173),(1660,14647012062339038109700),(1661,1130522268155822230),(1662,175924880678941),(1664,69823657410009289765077124),(1666,14647106643980540108804),(1667,64382089111547529435299997),(1668,10330505457795518857223),(1669,1396172513025081391),(1671,69825498669118),(1672,193522570109019),(1674,1396149973036507155),(1675,1261054626988498963),(1676,4685909895568832315412),(1677,9408956492909435797708),(1678,9408979024651467980990),(1680,3136225745946171088916),(1682,16643514423),(1683,16644038719),(1684,136347965464671),(1685,13208332683067693391913),(1686,65289669037080275546341511),(1687,139103590383803),(1688,3456759802610970293228846808983953707041439748),(1689,572024229194088508),(1691,4685896367176019271718),(1692,572010484359102495),(1693,1126026365982359730),(1698,119996218156275477900419097),(1699,1261048030589820950),(1700,11437553313092724842521),(1701,67103352950441142543122578),(1702,13023973324872827199510),(1703,1720444884831576111),(1706,28991823966),(1707,4021795574921199894572),(1709,139104865599645),(1711,14094708658021262041135),(1714,1148538315999994054),(1715,1396198901304148006),(1717,1139542110049312935),(1719,140203236540614),(1722,1531279404347629573),(1725,200118431785009),(1726,140203236393136),(1727,1603340847884836932),(1728,214020291254243630300654520572190951052600703864324100),(1729,13959553073),(1730,1148554809681100897),(1732,210015244607582),(1735,1071983720075550921),(1737,21476384830),(1738,1612420065151172646),(1739,14094897809210108289103),(1741,108312969494662),(1742,1076486768202145926),(1743,8781614059370522738822),(1744,1026940575633997924),(1745,1148555359436914878),(1746,1040449725718405270),(1749,140203236311206),(1750,14094897809208564785231),(1752,175930383761463),(1754,136903694672053),(1756,140204712624301),(1758,2941239),(1762,194065480204296),(1763,534855084482612888824553029766),(1764,1819512527466668073),(1765,127008761110703),(1766,981902380337037398),(1767,122408425186410819356295234),(1769,1062963875161702575),(1770,119688342092277903713206338),(1771,25703202876),(1773,31133418946813199999639560),(1774,900789750972801096),(1775,38386973864499874327928857),(1777,8191327264458147291289),(1778,131404995559591),(1781,569517707998579934010404946054),(1783,125909249466541),(1785,1121527164602957921),(1787,129757876101284),(1788,12618036868861838041110),(1789,129757876101316),(1790,972895731307823254),(1791,9187455948035270967336),(1793,1121527164602982497),(1795,28412966863738020437499911),(1798,1117023562760503398),(1801,7969961830873688367239),(1802,1531279404348022804),(1803,1603340847884836900),(1804,436900847009062934),(1805,1013431976446206112),(1808,1126026915805282482),(1810,382843353668198422),(1811,7268863942938726662278),(1814,999919528296767638),(1815,175925551824927),(1823,140204511650014),(1824,11363577188362316300317),(1825,1603336997177827369),(1826,8449626707038980866180),(1828,8449559153044570308740),(1829,8449581680390569533588),(1830,140204712902719),(1832,175926021627933),(1835,972895731106570390),(1836,65289410679057909309161607),(1839,4685909895566818795545),(1841,1445702214193750041),(1842,972894631594926228),(1844,30528992813381748808515604),(1845,279256165937201174),(1846,175926021529617),(1847,1720444884832075831),(1851,270246217567690774),(1856,262474118076930293647676858374),(1860,1396185707164639254),(1862,7859141737249454194841),(1864,1950128461331185702),(1865,1616862088905768998),(1867,1031448572972146821),(1868,1130525566757953671),(1870,968373436022988947),(1871,1071986467646464175),(1872,8302007728900203028615),(1873,127008962543780),(1874,279252317310787604),(1875,136903627448473),(1876,11437553330685045284889),(1880,136903493345433),(1881,93997782959226897801060393),(1882,12618036865012607426579),(1884,140204712927439),(1886,1135000025098764425),(1891,981901280825409620),(1896,2576128490155799620174094440783916),(1897,16711950549),(1898,887308094182588581),(1900,123160269340878),(1901,981897982155882520),(1902,9408979019151762096290),(1903,15237433991081979469849),(1904,8302034750497363517593),(1907,140204712976574),(1910,31133566520765789206003734),(1912,31133418915280303409061913),(1913,193522570108959),(1917,13134536697925339783204),(1920,7859258841835083341957),(1921,4685909890619486232596),(1923,1261030437329993745),(1924,1396163716931960851),(1925,950360688592978068),(1926,1139536614974202029),(1927,1071983720276877513),(1928,136903627546777),(1931,193520556646417),(1932,999917328870719511),(1935,139652338819167),(1936,140204444541154),(1938,16711606441),(1939,1013420430231543944),(1947,1261055726500126728),(1948,119311306506264),(1949,1121515609998917656),(1950,252559716987521837668862312452),(1951,69825498415135),(1952,1819524075560099884),(1953,8412679160296561352741),(1954,130855843766437),(1955,871548175073507578123871862828),(1956,178283314408939000453610389508),(1958,981897982156275784),(1959,14093884489946423287870),(1962,1008926177124515936),(1963,1076487319165960318),(1965,1139523965959733272),(1966,14905446627756126642217),(1968,1612349146650796070),(1970,139103590547632),(1972,11363649242107862130708),(1973,954848886466486293),(1975,824258249356419222),(1977,103915929854108),(1979,119687567288493311217205314),(1980,1648378493358686257),(1982,1387155418031472669),(1984,1071983720074371111),(1986,13134536681430517702697),(1988,10920927384338698674184),(1989,1603336999258267693),(1991,7969822190145161552008),(1992,11437445230550093045801),(1993,1612356293946564646),(1994,60150848751903525773131908),(1995,1121496374854353048),(1998,954875284611965077),(2011,8296352310013454361379438493581316),(2012,126450683084828),(2017,1387137824704405524),(2018,11363649242107258052628),(2019,684593876161511445),(2027,9298064320797154025604),(2033,1135008823070081048),(2034,1387137825308483604),(2037,487302628465916385529092530473523625476100),(2039,1720444882952626235),(2043,139103590449316),(2048,139104865755342),(2049,139105067114692),(2051,9408974510595741392935),(2057,138553096519884),(2058,1035947774888738918),(2060,1878056575655624777),(2067,6715299436706505596949),(2068,6715425574331791884309),(2069,1819512527668027438),(2070,8264952076524132671509),(2075,1603338098971279396),(2076,4685909891720541560857),(2077,810733705034899477),(2079,1040457421158785193),(2082,1261055726500126740),(2084,2150158270771006118244577152696351),(2085,1031427681043259561),(2091,1387164214124494893),(2094,9297582399349047107604),(2097,1139548706112372898),(2099,15089819494548301324294),(2103,1878056575655624781),(2107,1116978479696093205),(2109,16644841629),(2110,8264843990133075779605),(2114,9371648634557662142485),(2119,1950115267191652399),(2122,136904298537113),(2127,100061396803607),(2130,9187487472685860585624),(2135,1117024113858846924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c4ed87311f21 0x71e4ba81cb0de2 0x17ac30d840f14d1 0x200428283db0c16) (w 0x71c3bf878314ce 0x2724220892d01ca 0x7d44f181c5039a 0x24cc1678323122e)) (q (w 0x3e458c41c789d2 0x2ee417582ef044e 0x276c3bf87831566 0xc8c48b81f512ea) (w 0x71c2748933059e 0x276c1ba87308883 0x2ee47ae8226926b 0x1bc449a8b330eee))) (q (q (w 0x24d64ba89db01f2 0x7d42208f910e0a 0x24cc1678323122e 0x1c12191c1c709d2) (w 0x24cc0e3832301ca 0x10246d589e6838f 0x2aac29281ed0b52 0x1dc45078a091e12)) (q (w 0x13a409b80e505de 0xc8e1678963137a 0x26f42cf85a91589 0x3d3a220c9e312c6) (w 0x36ac31589e70cb2 0x28245168b730812 0x14962208963137a 0xc3429287711941)))) (q (q (q (w 0xc360f682cf13b6 0x27dc3ed877b1941 0x1c1407c86f1061a 0x25d44ed81f303de) (w 0x274c1918441059e 0x2b2411341ef9266 0x1e0c5598bb905d6 0x24d4378830f0efe)) (q (w 0xb3c4ba89db01f2 0x381c19181ef0e0a 0x274c22082cf09d2 0x7be48b8933038e) (w 0x19942498c310861 0x380c2f88df71d46 0x7bc0e281cd1392 0x274c220816510ea))) (q (q (w 0x140c28e8933038e 0x245c4f18963137a 0x278c46e81658612 0x17c46058b82838f) (w 0x279c7908d850cc6 0x1a8c2b3903909c2 0x1f6c3978bb7109a 0x71c43a813113ee)) (q (w 0x26f4281851d0882 0x278c4e9891712c6 0x258c53289bc838f 0x7be0e3891703ea) (w 0x3f5a0f9c1c90bc5 0x30444c640918122 0x71c48b8b9b141a 0x278c0f788750682))))) (q (q (q (q (w 0x258c4de870302ca 0x71e4f1841102cb 0x85a0f7c66304cd 0x4172186cde515ea) (w 0x71c1728875125a 0x278c0b2894d1842 0x71e4b189bd0e06 0x278c0b28aeb1299)) (q (w 0x258c281851d214a 0x1f640b2c1c713c6 0x44434f8c90838f 0x45608a894c8647) (w 0xc8c08a85dd117d 0x156c4de817f030a 0x278c0e3899f00ba 0x22c04087b6822b))) (q (q (w 0x22e21182608103 0x3882130c409156d 0x404c17086bf09ee 0x23dc6e581e304c6) (w 0xd9e49b83670be2 0x10460a681490f6d 0x26ba218c34113c5 0x6141918411022a)) (q (w 0x26f208ac11302fe 0x10c408a432392c6 0x278453a8090822b 0x24621881130302) (w 0x21341b78a990101 0x26ba040ce6d0786 0x2043c884a518aa 0x22fc191839b13c6)))) (q (q (q (w 0x44c2188181122e 0x23bc75e81808103 0x34a19ec113067a 0xcf4040894d1fc6) (w 0x206089815b0122 0x2040b88c0313c5 0xc47854081822a 0x278a048c1130222)) (q (w 0x3e52040c0810ab6 0x44616d810f0202 0x2aea08ac6791b1d 0x143c28484eb09da) (w 0x5342a68e58867b 0x10c616d832a8823 0x71c4d78f1113c5 0x22da040c081133e))) (q (q (w 0xf8467444418252 0xd4c45844e980f2 0xb42c889a286a7 0x3c40758925111a) (w 0x14964d784e90bea 0x119476887230285 0x50e34884eb09da 0xc42275c0791759)) (q (w 0x178e5078a0917be 0x2e0a33cc2c7199d 0x16c45a547038966 0x25c07f47058746) (w 0xc458540ff884a 0x1e32212c69b1c92 0xdac347869114c2 0x1f664ec84648e47)))))) (q (q (q (q (q (w 0x102e260840b1641 0x3b7c15887e108ad 0x7bc2cf83910186 0x2f5a22bcd850cc6) (w 0x3612426c4c1081a 0x29c49848ef8b3e 0x23de2e08ee0814f 0x5a40b3812720cd)) (q (w 0x345c23287bb0976 0x24962d28ba90b5e 0x34220a1c1431739 0x12d402b492d825a) (w 0x12d623c86ca80af 0x1a021b6c6bf06d9 0x19a426886e1124e 0x15f42c68dcd0b8a))) (q (q (w 0x1ad446f86451936 0xb3c1bb85789263 0x16346e6457981ee 0x14944c849338afa) (w 0x24de0918d30926b 0x258e28d8b930025 0xd6a4f0c5f11bdd 0xb5635882d5074a)) (q (w 0xd6e6518517060d 0x346a1d2c65916ed 0x53445245178b92 0x1af635e80a6914b) (w 0x3a3215ac2d70569 0x267a4fbc2db0666 0x3e42506c9af038e 0x121206fc2cf01be)))) (q (q (q (w 0x2dfc4844a618cc6 0x1a245a54a65920e 0xa72534c5a914ae 0xa4c32e81f91036) (w 0x357c14e481b8756 0xeac149865d03f2 0xa4e2e38e2c83f3 0x27e214ec42108a5)) (q (w 0x389c60443ab996e 0x29d62118b2a8843 0x21d2541ccbd014d 0x3bcc4574ab78102) (w 0x2b1661b83d09573 0x2b1e2ab854b14a1 0x2b164a686a3158a 0x2b2661b80cd07a1))) (q (q (w 0x2ed454984c10989 0xdc45024ae99956 0x2ea46888ae9140b 0x2acc3cc87ed1fca) (w 0x5a4393872d0e5e 0x1d92574c07901e2 0x197c7f28baf1956 0x130c5598a2d0f32)) (q (w 0x1c9c392872d11f2 0x16a403c8169098a 0x32ac81587c891f3 0x2bbe378824d0f93) (w 0x2e6447c80ed01ba 0x267c2a089af0b52 0x23e64ed897515d2 0x26341b3854b1419))))) (q (q (q (q (w 0x245c19d887511f2 0x184479286a50d46 0x37cc32c8009014e 0xd9e2f88f2113ce) (w 0x30ec758854f1419 0x2c16575886495eb 0x2b2257acaf510e9 0x2b1400483671e4a)) (q (w 0x3c940c9817a86cf 0xffc00641938012 0x2b2602e89bc87ff 0x64a584c0051345) (w 0x191435180cd184a 0x38820c9c0090be2 0x2b222b7c6bf0ade 0x3c941b38ac50326))) (q (q (w 0xbc44be4193958a 0xd9e172834485e3 0x1afe44580051119 0x7944c8856112fd) (w 0x1de2562c20f134a 0x4ec13341d583aa 0x22242b088908277 0x2c4e2b089c884cf)) (q (w 0x158458cc02d014d 0x2cb66a3898c963b 0xb441b88397079d 0x2cde79f88b09667) (w 0xaae155868d1241 0x297a539c65514e5 0x158452fc9810a96 0x2cf45728868967b)))) (q (q (q (w 0x2b945bf899295cb 0x2b964a081931366 0x264c0b2c00502c9 0x2c4457289a30436) (w 0x86c0b24b3d9302 0x264c00d8ac882cb 0x64c57289a302ca 0x59610d8b3d086e)) (q (w 0x25040b28f251215 0x26420b2c94101de 0x158443b42f185e2 0x2b9648c89cb131e) (w 0x17405380011589 0x2d062b088ac967b 0x3b4c0dc81931679 0x1a9419c81650f62))) (q (q (w 0x228a0dcc165189a 0x313c0dc4b3d9682 0x294402e41b982ca 0x59476981b9189e) (w 0x153c58e885c82cb 0x96a0dcc943127e 0xcfc000425b8cce 0x1474528801b0ab6)) (q (w 0x1a8c56386a50326 0x257c7814b1d929a 0x36125a0c94f114e 0xcfc8148b410b8e) (w 0x2b1c49d81b911fe 0x153c352819302ca 0x2c7449f8541127a 0x314a5abc94d0d46))))))) (q (q (q (q (q (q (w 0x18ac6588b6b8466 0x361433185c90a5a 0x24f40dc88ff0d4a 0x24ec58e893f0a82) (w 0x5944a686a3158e 0x18aa5abcb570326 0x47c6734b6b96d6 0x40a45ab8b4096e7)) (q (w 0x64c0dc88ff067e 0x24fc2a0893d0a9e 0x1a8c563893b163a 0x6e60b2894d0d4a) (w 0x15844cf4ac79e4a 0x2c764e4891715ea 0x3c418dc5b10635 0x231401f8ae5167a))) (q (q (w 0x2ba45724b3d8ac2 0x2584473890d007e 0x239e28e85bb167a 0x1a2459ec70510a5) (w 0x2d243fb8ad5173a 0x2d061f080a70bd6 0xaae1f081cd0555 0x19941558f5b2075)) (q (w 0xfc5728b411be6 0x239c07a885910d6 0x1a9419d8ac702ca 0x64c0dc87b1014e) (w 0x16142cc8ec691cf 0x14ec05787569683 0x1a6c0f6831f0c0a 0x19942148df30c56)))) (q (q (q (w 0x1e45c2888b1682 0x239c5828995120e 0x1a8c2a08165163a 0x1ec405386a5158e) (w 0x20fa057c1930372 0x37745d985d50d22 0x260c482886301e2 0x25f446b803f15ca)) (q (w 0xcec56386a30a82 0x6e43d880a70d4a 0xe2a18fc1650326 0xc7c4c6438b86de) (w 0x44bf40af815e 0xdbc59b431f931a 0x239e2cb888c907f 0x26944338079170a))) (q (q (w 0x29c0c980011212 0x1a9419d8ac70f62 0x2ea432f4b058372 0x3b45168a6d0de6) (w 0x225c5dd874f0eae 0x102c5cc81cd0d42 0x131232fc0790b52 0x1a0c40784bf1246)) (q (w 0x196432f82b11ef2 0x16a447c8b990816 0x276c4ba80a70c22 0x1e40c989c9135e) (w 0x2c1457a8ac7122e 0x173c2b387b1063e 0x1a9405786a30676 0x4ea262c1650372))))) (q (q (q (q (w 0x13144f3866304c2 0x245c57a89af00f2 0x2bc2b3831f160a 0x2b1c3d881650b9e) (w 0x6e4352833b0d46 0x5a434884ca815f 0x3da209dc0f11502 0x1e643bc87c9181a)) (q (w 0x131653683aa84c3 0x194130872d15aa 0xfc4d8813b00da 0x26944ac899101e2) (w 0x79410788df0b76 0x2c442a58a0d0002 0x29c0b28193015e 0xcec3518ac70f62))) (q (q (w 0x18aa01fc1b90d4a 0x71a057c6650852 0x307c4d8413b800a 0x118c7ab848482cb) (w 0xf420c9c3db12b6 0x30a457241b98a06 0x59410d89e70372 0xfc3ba88c08373)) (q (w 0x24640b28ea710ee 0x37ec4ad41b98372 0x313c0b2426187b6 0x29c788816488c7) (w 0x5ec4f344cb8372 0x140c47d866706fe 0x132c43b802d090a 0x6e405381650a3a)))) (q (q (q (w 0x29a32fc463137e 0x24640dc86a195ae 0x2c34131465f8cbe 0x1a9417b86670326) (w 0xf6c1308ea30502 0x2b5c48c807919d6 0x59447d85f1090a 0x22744c781b9014e)) (q (w 0x64e26588770cbe 0x64c0168ad71231 0x118c4df84cb10ee 0x59428e81b9014e) (w 0x279a0b2c1651932 0x42418241938002 0x59424041b985be 0x30e456b819284c3))) (q (q (w 0x28fa0c9c9b11232 0x144c35142f78b42 0x12060b289a108c7 0x121610d801b13cd) (w 0x5944d08b7f0325 0x26845bf89b1090a 0x7c2408ea304c2 0x7841ad416582ca)) (q (w 0x1a8c0008f388327 0xcfc432821b123e 0x2362000c6a50686 0x2d9417780498092) (w 0xe745e4877b1d12 0x144584261859e 0x140c0f2887486b7 0xc3a240cc2f0002)))))) (q (q (q (q (q (w 0x12616783110092 0xbac17781390691 0x2f243bd82611d12 0x9861678309069a) (w 0x174453b82e716cd 0x20da173c3e114e6 0x1e1426a8a6d1e2e 0x7b41198b650d06)) (q (w 0x29c01f80af0cca 0x326443186a515ae 0x8ce2408c4f10d2 0x3d6c428903b1d49) (w 0x4167839d0466 0x21d401f8ad7014e 0x171c5b58eda8003 0x198c6c2884f0a5a))) (q (q (w 0x1a94351800102ca 0x120443a8c4f10d2 0x264a000c4811d4e 0x1ccc0b242339612) (w 0x17c46278f2110ce 0x21a47698865007e 0x151c39988668693 0x23d4429448190d2)) (q (w 0x198c34a86db0b3e 0x120443381651e42 0xfc35185471492 0x21ac4348ed310ca) (w 0xad418a43498692 0xc46184834d0622 0x1206002801b115d 0x268c4c980051591)))) (q (q (q (w 0xd24351854f0ab6 0x29a1a4c349188a 0x23bc0b244218842 0x132e0f78164890b) (w 0xfc2e8c391073a 0x6c4ca465f8692 0x27244d280051862 0x1bce0008c29145e)) (q (w 0x125416e856f1db5 0xd147868b2f04c6 0x380c4a486a50ce2 0x1bcc43588750be2) (w 0xd24000803f0612 0x17c430e456f81ea 0x21d43528309068a 0x75a338c03f0002))) (q (q (w 0x3d433886b70d72 0xd1478683491c06 0x401f83090d4a 0x37ea0ebc5f110ea) (w 0x75c328c6510922 0x205a0ebc86b10ea 0x19c6351854f0ab6 0xd243328e031392)) (q (w 0x19c40eb46f383ae 0x30a40eb46719392 0x26440d088ae8e67 0x15be01f856f02ca) (w 0x15bc2ad8c3d06b9 0x1ccc0ce80070026 0x75c000803f0612 0xd7633885f10de6))))) (q (q (q (q (w 0x1bcc506865112ad 0x1ccc1ae85030ce2 0x15be61881d686bb 0x19146fd435d86ba) (w 0x1a8c2ad8a0d0806 0xc242b7819d000e 0x11c40eb803f0002 0x19c42f8835d08d6)) (q (w 0x241a0cec1d71852 0x26420ebc90507c2 0x2d6a1aec97f0556 0x12435787831772) (w 0x2ccc1e78d3906ea 0xb3c1ce8309069a 0x2e72235c0f901ca 0x1f3c3fc8efb0d1a))) (q (q (w 0x73423582b304c2 0x1fe4409446b81ca 0xacc34282610c82 0x2d6a2b7c1cd0562) (w 0xf3c1ba86af0efa 0x11ac25f856f1666 0xb3c1ae80e501f2 0xf843528341014e)) (q (w 0xd344bf8f3b1352 0x2834107819d0612 0x4351854f0ab6 0xf3e1a4803f073a) (w 0xfc1e781a10901 0x156c506819d0bea 0xf3e00086a30a9e 0x1202235cafb0d49)))) (q (q (q (w 0x17d401f83490bba 0x156c5068001033a 0x1bda240c6a30a9e 0x1dec538905706e2) (w 0x17ac77d87f91792 0xc241a6865f1e42 0x6740e6803f059e 0x5941ae80e501f2)) (q (w 0x283410789a9079e 0x67479d80010ab6 0x1a8c2a7848112fe 0xf3e46e80a686bb) (w 0x23c459e435d86ba 0xd240f2884f02ca 0x21d4431819d10ca 0xdcc549448186ba))) (q (q (w 0xf0c67e8ba91956 0xd344408f5b10a2 0x2164431886f0612 0x12041ae88750002) (w 0x20bc56f87e30f26 0x15be1a4865f007e 0x67443283e10fe5 0x3b6a328c35d10c6)) (q (w 0x59424a8d850b8e 0x7941a484810ade 0x1e4c6c9835d10ea 0x1392240c65f0ca2) (w 0x19f405782c3091a 0x173c33382a90cf6 0x29b411181428553 0x11ec5e48a670f5e)))))))) (q (q (q (q (q (q (q (w 0x20d441788311066 0x199413286cf1db6 0x1c146f982630cb2 0x1a5435686b70d72) (w 0x2cbc53c86c702ca 0x197c24086410552 0x3d4184834d014e 0xd240f2886f007e)) (q (w 0x14431819d07c2 0x50e1ae887510ca 0x50c154c2e51f2d 0x41ae803f0612) (w 0xd2679c86a28287 0x6742fa81430036 0x61ae88750002 0x326450641439622))) (q (q (w 0x7920cec1430002 0x1a8c1aec5630a96 0x60008143033a 0x245a0a1c4d71655) (w 0x345fe419d805a 0x135e1ce8a688903 0x22ca0d4c1a9171d 0xe141a845638342)) (q (w 0x2a944d1456f8cca 0x135e09884d68ca3 0x243232fc0eb09d1 0x2692338c9b3005a) (w 0xffc75146af926a 0x130452d43ff83ce 0xd344ec8a3908ca 0x2ed235bcd0f0612)))) (q (q (q (w 0x23b436a83c50572 0x1c943968a2d0f32 0x1ae61ce8309069a 0x1ae46a381230d6d) (w 0x22bc45c86b7873a 0xf4456446b99146 0x268c11981c68de7 0x1bcc2ae8993038f)) (q (w 0x315c45942338d46 0x8cc2a586f28def 0x1bdc0b242338d46 0x3d54057884f03da) (w 0x197c44785990b0a 0x1a9419f890b00f2 0x152c4c08993014e 0x1a8c2a382331366))) (q (q (w 0x3002379c001007e 0x1bcc56446f79e32 0x24220e3c1c70de7 0x144bf852515ae) (w 0x157405380011592 0x4ec4d245258d46 0x1bcc11981c70a4a 0xe745568164838f)) (q (w 0x13fa119c03f0722 0x8cc5648c8f0cca 0x25f403c803f1322 0x435189930aba) (w 0x149456b89068a4b 0x71e05386f3038e 0x2e92292c66f1071 0x40fc0f08a2106be))))) (q (q (q (q (w 0x64e2f889e10326 0x1a9419f88e50035 0x268c2ab80a71592 0x1a8c0e385530a82) (w 0x1c946a38916838f 0xd7e01f80010262 0x28b40f784a302c9 0xfc2cb835f1412)) (q (w 0x40ad851d0ace 0x10dc0e385cf0d46 0x9440c9825a86bf 0x45c19f871f046a) (w 0x56c28e85670b2e 0x10dc0e385cf0002 0x64e1af80a70d46 0x13dc16e836906d9))) (q (q (w 0x199c2b7837f04c6 0x17c44f08e0312ce 0xc242a088df154a 0x1a8c0538001007e) (w 0x2f9435c4235838e 0x122c23d86850562 0xfc1a880130926 0xb7458686590192)) (q (w 0x56c0c982350ace 0x10dc2e786a30002 0x199c05389e104c6 0x96e2f881c71c06) (w 0x14c41ea836901ad 0xffc12d87a30a56 0xc2413182dd161a 0x29c4f085f1007e)))) (q (q (q (w 0x64c11a85670192 0x173c351800102b6 0x71c7018667086e 0x70c2018ea281af) (w 0x8d406b800b037a 0x29c0ce84370326 0x35e0c98001038e 0x14140cec69115fd)) (q (w 0x1c9c3928a67141e 0x357c3b6824e837b 0x28b459f83c304d6 0x1f843cd8bc90912) (w 0x2ea426187ed0fc6 0x19040de89d908ca 0x18940f686950d8e 0x125c62c8665015e))) (q (q (w 0x1e3c4888d0f03ae 0xb41ce890d14ca 0xf441c485990b0a 0xd3411a856701ae) (w 0x173c35180a702b6 0x64c0c88437038e 0x132c01f83090002 0x18b206bc6a1038e)) (q (w 0x178c76f84090b3e 0x351c600872503da 0x2aaa0c9c0790262 0x2f6407e878516aa) (w 0x1c94037850302c6 0x3b7c6478b990ace 0xc241a6851d0262 0x312a07ec43702b6)))))) (q (q (q (q (q (w 0x7b462981290562 0x17246d5878f1146 0x3f4328852d0b8e 0x6442e786a3014e) (w 0x435080d70722 0x198c3648a61007e 0x3f60e38d850b3e 0x198c07e81930059)) (q (w 0x71c05386c914c2 0xfc00080d70722 0x64e009848081fb 0x3f401f8309076d) (w 0x16a40b240d781ae 0xfc6478edf0cc6 0x174407ec1c70002 0x71c6a3872500f2))) (q (q (w 0x6f601f80010262 0xc25d823301f9 0xc241a68611141e 0xe3a5803f0002) (w 0x286c0b380db0975 0xd343dd80030e4a 0xfc00081310612 0xe06b887f1222)) (q (w 0x289a07ec5a11c31 0x19c3a6829111de 0x282450d816701b6 0x1f840b28bc90e5e) (w 0xc5d484d70fda 0x6f443f861901fa 0xc241a686110262 0x71c00080d7007e)))) (q (q (q (w 0x2a9461b89ae8007 0x40ad85670006 0x71c2e786a3014e 0xf7435b4003886e) (w 0x226c4ed899f19d6 0x29840b241bd80f2 0x406b803f037a 0xf440e38e030cb2)) (q (w 0xb43518541086e 0x29c00080030a3a 0xf4448b41bd838e 0x175468884848387) (w 0x1bc67c87e30f76 0x389453384c30982 0x75c6658ce519d6 0xc241a681c30ce2))) (q (q (w 0x10dc2e780a7007e 0x21fc488851d0002 0x6f448381c701ae 0xe35180030a82) (w 0x1f8c25d85e511f9 0x299c09184c30fea 0x339c6748ad30f96 0xf84184834d1c2a)) (q (w 0xe350800281af 0x30a0dec5571319 0x3614341859f0562 0x71c000803f0cc6) (w 0x70c0d481648387 0x8cc20a884109c2 0x25f42a589910262 0x40e3803f120e))))) (q (q (q (q (w 0x6a635180030d42 0x25fc4c68c370035 0x1a840d485570a82 0x37fa0d4c6a30006) (w 0x29c0008aa5005a 0xb600181c70d46 0x278430e866720c5 0xb42f88e0301aa)) (q (w 0x29c00286a5067e 0x2632016c1a9038e 0xb406aca0d0a96 0x6a435180030a06) (w 0x155c2a0897e8007 0x26a42a58986805b 0x25f42a589908353 0x167c726402d805a))) (q (q (w 0x71e3c585d48387 0x3d3206ac1bd01a9 0x213c29685c716d6 0x6f633186a50a96) (w 0xe440de8d211161 0x1a940f78d85068a 0xb4078803f0612 0x40ad82e5017e)) (q (w 0x268a0dec1650006 0xb9405f831f0aba 0x7be000815b0006 0x6f40f7854714bd) (w 0x2fc3a3802c837b 0xc000815b05ca 0x31ca119c54b007e 0x5046fd822f0896)))) (q (q (q (w 0xb9435280cd0c8a 0x352445840cd8006 0x2a2c3b88a0f045f 0x33418f4235838a) (w 0xb94000815b0466 0xadc3af40cd8006 0x48c0968cf91e92 0x58c59f837102d2)) (q (w 0x2fac7b483ed04de 0x2acc3968791140e 0xd343bf8785141e 0x3c401f82cf0612) (w 0xc17280bf134a 0x131212dc00102b6 0x1e543cc8a670dda 0x3cf41448b3f0f26))) (q (q (w 0x3a2457f8d15025a 0x18447b483ed073a 0x3c41678309069a 0xb9405f89a5007e) (w 0x9be000815b0006 0xdd46af82211d01 0xf0c1b88b3f02d2 0x4b4167839d15fe)) (q (w 0x28b401f80f10c22 0x1e4c3bc872d0ee2 0x33412d826f1566 0xb40de823303de) (w 0xc17280bf0352 0x96c744800102b6 0xb40de8233019a 0xb9405f803f0352))))))) (q (q (q (q (q (q (w 0x336000815b0006 0x38520d4c3770c9d 0x268c2a9899101e2 0xb9405f89a5019a) (w 0x299c000815b0006 0x223460e86c0837b 0xc17280bf007e 0x7be2cb800102b6)) (q (w 0x6f43938c1d02c5 0x26442b380f10b9e 0x33421b803f03de 0x56c00182e5017e) (w 0x8d401f41bd8002 0xc17280bf1322 0x8ba0f7c00102b6 0xf6c28787cf1792))) (q (q (w 0x15fc0b281ef1d46 0x26442b380f11266 0xc17280bf007e 0x33421b800102b6) (w 0x6f60de8c37037a 0x1504066843707a1 0x2ae44c941ef837a 0x2d943c28a6d0a8e)) (q (w 0xc01f81bd0a82 0x6a45a0888a8443 0x1504000803f073a 0x8840f680af0006) (w 0x3c406b4221837a 0x6f42a380cd0dae 0x4001803f0442 0x35c5f688b481af)))) (q (q (q (w 0x88400081ef007e 0x1dcc1f640d78006 0x1dfa110c06f0a22 0x2e8414884ed14c6) (w 0xc241a6874b19f2 0x8ce32b8abc845f 0x19c185423583a6 0xd3467c822f1d12)) (q (w 0x158407882cf0612 0x1de456a8e14845f 0xfc00180f1140e 0x3c8212dc0cd0002) (w 0x149443c85850892 0x4a40de80d702ca 0xdbc1bb849519ce 0x35c0b2803f04b6))) (q (q (w 0xf84001800101e2 0xb2449c425b819a 0x5a44238079121a 0x281c3bc872d149e) (w 0x9be078836f0d8a 0x224467983910351 0x12546d085850b8e 0xfc001825b04de)) (q (w 0x14940f780cd0002 0x3360de80d702ca 0x2d0444583f30d81 0x1494000803f0353) (w 0x150406680d702ca 0x882066c003037a 0x33435140d781da 0x6f61b88b74819b))))) (q (q (q (q (w 0x5a4287843d0bb5 0x450b803e83df 0x2dfc00180cd133e 0x88406689ae8443) (w 0x88422b803e8443 0x96e06680011592 0x2b2412d855f02c9 0x88409880cd0006)) (q (w 0x25f2000c03f0002 0x1ec4bf40038276 0x29a01fc98712fa 0x154c01f407b867e) (w 0xfe62686a30a8e 0x2062066c0f117e5 0x2dc05e416589ea 0x8865e780a6816f))) (q (q (w 0x29a12dc41d12d1 0x16343c74117822e 0xe146fd426f909e 0x3a7c36e42918c8a) (w 0xed428342b78cd6 0x29a185c6b50dba 0x3c44053410d821a 0x11c42e384ae863f)) (q (w 0xb7e16f80a6867f 0x216a1a2c4731601 0x4f41b5435194ce 0xda60a68da486bf) (w 0x29a0edc1db014d 0xbfc05343418682 0xc0e18180a685ff 0x29a1b5c9f3014d)))) (q (q (q (w 0xcd405343018602 0x44e08980a6866b 0x29a182c305014d 0x4040534307860e) (w 0x42608480a68203 0x29a087c10f014d 0xbec05341198232 0x77e0ef80a685f7)) (q (w 0x29a199c333014d 0xb941c642db85b6 0xb7616e80a686db 0x29a1bfc381014d) (w 0x79c05341e183c2 0xd1e172834683cf 0x29a0f4c2e503d1 0xe2405342f985f2))) (q (q (w 0xe1e1c380a68703 0x29a1c4cacb014d 0x2fd4053438d9662 0xede5af80a6876b) (w 0x29a1f9cbd3014d 0x2d1c05343ff993a 0x9ee13d80a6882b 0x29a21ecbe9014d)) (q (w 0x2cbc053444b987e 0x120666180a688af 0x29a242ccc5014d 0x32440534489996a) (w 0x124e65180a68917 0x29a257cca5014d 0x3054053415982b2 0x132e51a80a6898b)))))) (q (q (q (q (q (w 0x29a26bcd6b014d 0x232c05344ed9a0e 0x149674e80a68a23 0x3922295c6f5014d) (w 0x1bf4053452d85ca 0x152e78080a68a63 0x29a2b7cb35014d 0xb9476a457f8e36)) (q (w 0x18767b780a68ba3 0x3dca316c693014d 0x32e4053464f85ca 0x195e172902c8ca3) (w 0x40ea337c735014d 0x412c053467185ca 0x1ade54b80a68d27 0x29a35cc83d014d))) (q (q (w 0x25ec05346f38f86 0x1bf674b80a68deb 0x29a05fc2e5017d 0xb9428340ad815a) (w 0x1c6e6da80a68a0f 0x193238fc2e51c89 0x15ac053464d85ca 0x1bae37580a68ad7)) (q (w 0x29a399ca99014d 0x34405340d381a6 0xc76172831c81a3 0x29a08dc2e50235) (w 0x24053444d889a 0x11602280a68013 0x29a218c431014d 0xb9421240818102)))) (q (q (q (w 0x44608880a6884b 0x29a048c091014d 0x2adc053473593ee 0x6e60dc80a68e8f) (w 0x29a3a5c2e517a1 0xb9418540a793c2 0xfac57383ec85cb 0x267400089968617)) (q (w 0x1db61678e408e9b 0x26423b9d0031935 0xd6c457477d8b2e 0x1d3400289a686b7) (w 0x63e2b9818e8f17 0xdaa3d1cbb11315 0x36c3f7436b8666 0x25c44f8837c8f5f))) (q (q (w 0x12d429b47b18f5e 0x20644b1815510f6 0x59421741558a8a 0x16343654165989e) (w 0x31144ce44b58afa 0xc3c347878c8f87 0x171c36d47ef95b6 0x16ac77647f38d76)) (q (w 0x1fd43a0480f827a 0x55217ec77705fa 0xc0a0aac69f05be 0x5c6522853902e2) (w 0x18fe5598a670c7d 0xb3c189819b1685 0xc4e64090008337 0xf1411185a515e1))))) (q (q (q (q (w 0x88e3c987ad0fc6 0x21c2a6814d02f9 0x3a241a7824e878b 0xe743cd8bc90786) (w 0xb3c1bb8e6a869f 0xddc47389ae9033 0x10dc01686a29063 0x20e60f0860e9067)) (q (w 0x3e4a41eccc108b9 0xe74190868b1d26 0x210662289ac8643 0x40da423cc2f1359) (w 0x2b0c351487b8fea 0x2bac4d64891935a 0x306c493867c9137 0x17540e18b74913b))) (q (q (w 0x2d144468b3b01ee 0x1a8c79d889d0cd6 0x237c64d864506de 0xbf408241c38d6a) (w 0x22440e189a50bda 0x269c0ad89b10d6a 0x21044d189ad0002 0x24fc16788471212)) (q (w 0xa414b41059136 0xa61678f69198e 0x310c560883f02f5 0x200401489a50d46) (w 0x1e0c55989fb1772 0x7d40828b650efe 0x44d3889b127e 0x242442089a3135a)))) (q (q (q (w 0xee2014c9af108e 0x4161e18cab19fa 0xa64d68029079d 0xc020e1c11f1895) (w 0x1564410429785be 0xbf608185230ffe 0x116424784ab0325 0x1a6c2ac83f70c0e)) (q (w 0x40c29187ff09ee 0x21c1ea42fd85fa 0x1c7a1dcc45d08a6 0xf541ec84590132) (w 0xfdc1ff81030a46 0xf3e2ac82fd1522 0x278c22ec5590d45 0x12341e780130b02))) (q (q (w 0xbf454883b9099e 0x148c1fb81030ab2 0x112432282108207 0x2c444f142118b3a) (w 0x137c26782110b02 0xbf61fb8453091a 0x164c1dcc5810421 0x109472543cf919e)) (q (w 0xbe1fb8093005e 0x278a212c23903d1 0x5941e7844996fe 0x3d14212867e879f) (w 0x2c7c01c84b3086a 0x2c5c3228b39017e 0xbf41fb89e30b02 0xf3c4d6810310e6))))))))) (q (q (q (q (q (q (q (q (w 0xe47fb89e28073 0x167201ccb1107ee 0x1a6c0448823104a 0xc747258b170e96) (w 0xfdc01c80070236 0x133c1d440398206 0x13e40c9852d07ae 0xa7205fc3f70a46)) (q (w 0x25ca08dc013099e 0x138404d823b0f0e 0xf6422c84531616 0x2fc725810707aa) (w 0x160c08d81030a46 0x26e1fb80390b2a 0x160c04d802f1079 0x11ba017c3f70072))) (q (q (w 0x1a6c0c9811b0dfa 0x45c2ca8e4b0b06 0xfdc01786eb0a46 0x114c26f82108073) (w 0x148c1ea846908de 0xe41fb802f0dd6 0x46c26c80528073 0x1bf434d84ca80a7)) (q (w 0xfdc02980388137 0x278a017c02f0136 0xbe351802f0b02 0x1fea01cc5970771) (w 0x12dc01c405380b6 0x19142c98a950cf6 0x16e017855107ee 0x26e0f681f51c19)))) (q (q (q (w 0xf0a05fc5fb08ad 0x32ac3af83971fde 0x1e6c5168cfd0f62 0x16a42ea87ed0fc2) (w 0x226402d89e5020f 0x245459c8597099e 0xfdc4f186451072 0x275c28184371486)) (q (w 0x155c4d685511376 0x3f0a08bc02f0a7e 0x17543f6877b01d2 0x226402d89e50b52) (w 0x2ce42cb81c5099e 0x10dc52183f71fee 0x26b42a889bb0a06 0x45c017853f0aae))) (q (q (w 0xbe017855713c6 0x16e10f847705dd 0x245208bc5b1074d 0x19a4568411b96fe) (w 0x3ba0c9c9171646 0x21640fe88ff0162 0x2424000890f0ab6 0x46c0c98919122a)) (q (w 0x245435183a11216 0x64e588801a8163 0x245c058859710fd 0x12b425b867a8163) (w 0x64c058864515a2 0x245c48a811b1212 0x46e0788a4e8163 0x10ca024c0f10091))))) (q (q (q (q (w 0x8ee2a38c750a36 0xa761ee84c3087d 0xbf66a782891f25 0x241c627813b1211) (w 0x11c411d431d8162 0x1e4c728423b8002 0x23fc38d83770c7e 0x2c448380eb1a42)) (q (w 0xe9e1bb8b7c8743 0x30ec18f88ff01ee 0x2c448383a110b2 0x24521d0c8a30746) (w 0x19ac44e431d863a 0x231464d864508ae 0xf0a1d4c9170d6a 0x17543c9859f1c9a))) (q (q (w 0x3dc1bb8b3b0c7e 0x1e3a1dcc0b1120e 0xf3e2c28599109e 0x242c1d483b910fe) (w 0x4ec4848917063a 0x5ea1d4c0b1120e 0x2c418e890b00fe 0x1fe1d48919122e)) (q (w 0x280218ece631b61 0x83a1d4c50f08fa 0x1fc48b80b11932 0x326448a407f922a) (w 0xc2e07c830a841f 0x6ea1dcc3cf122d 0x35d45ce81bb9752 0x2404488831f10b2)))) (q (q (q (w 0x17b4058890703ae 0x243448a8001121e 0x2b6c107890500fe 0x1fdc5368ad50fe2) (w 0xb3c6858260879f 0x21643f4833b11fe 0x244449580f101ca 0x2b543fc8bc90a3a)) (q (w 0x243c2f685fd0fee 0x241c03f890d0002 0x75c2fe83cf0162 0x1fc48685ed0162) (w 0x2454000890f041e 0x1192130c3b91232 0x1cbc53689d91752 0xc121e7c7f90fee))) (q (q (w 0x355c34c84c3169e 0x209c32082710d8e 0x23fc0258d0f079e 0x1e3c1da8859092e) (w 0x16641c0831f0b0a 0x241c0eb89011222 0x1fc48689170162 0x4487820f120a)) (q (w 0x7141dc8919122a 0x129c6888674879f 0x240406687e30ffa 0x24342f680b1120e) (w 0x375c62343f780fe 0x373c07188490dde 0x190c403880d1016 0x2f9c17340e3859e)))))) (q (q (q (q (q (w 0x23fc02580e30986 0xfdc42c87e90676 0x2c448389011222 0x4487807f121a) (w 0x184c51d42e79232 0xfde14e885b0812 0x11943ae81b5143d 0x342c5b2865307ee)) (q (w 0x1fa419d88ff059e 0x241c48089110a9e 0x448785ed0162 0x142a1fbc07f121a) (w 0xfdc42c80f10376 0x2b54536849d0bee 0x1fdc5e4877b15b6 0xb9c41387f90fe2))) (q (q (w 0x9841e781d303a2 0x241c0eb89011222 0x1fc48685ed0162 0x4487820f120a) (w 0x6ee1dc8919122a 0x23fc0258ba901c5 0x33442c87e90676 0x209c81b8271079e)) (q (w 0x1eb45e589fb0fce 0x2454000890f0376 0x240448883b91232 0x83c0eb8905120e) (w 0x12e03f890d0162 0x24540258c4f1215 0x2c409d89068097 0x12e0258909019b)))) (q (q (q (w 0x245c13783a11231 0x8ec2a3804b10fe 0xc7a071c0cd1212 0x2c448386e701ee) (w 0x334484804b10fe 0x355c2d288a28097 0x1f8c4138efb04e2 0x1f2c53384c30fea)) (q (w 0x21340258e1515a6 0x24140eb80e31216 0x17b405889071202 0x1fc4868001121e) (w 0x245406689091932 0x262c6fc89ac8097 0x2c6063897c80ff 0x33641480012029))) (q (q (w 0x1d343e180c703c9 0x20a2071c00512fa 0x19c443241bb8b7a 0x17944e141d39ed6) (w 0x1a8415641d7930e 0x68445e420f8b12 0x1fdc56a8cca84c3 0x9c676989ac84df)) (q (w 0x2862173c7751161 0x14098833b8c5e 0xe8417389908743 0x43c5909503ca) (w 0x83e1078589055a 0x1e2a138c01b04e1 0x7943578001018e 0x12c21b8271055a))))) (q (q (q (q (w 0x6c0714271841e 0x12c21b82711082 0x21ec3e540e3841e 0x1f22138ce1507c2) (w 0x12a1d0ccf70de2 0x4b437243b98d26 0x1dec2b443cf8246 0x268400289b087ef)) (q (w 0x10d62a484d2884b 0x1afc3488bf70f25 0xdbc1c08b030786 0x1c141ad4453873a) (w 0x1b1a1adcc9b0d5a 0x116632286090d2a 0x123e4c88abf08a6 0xaa610d83090551))) (q (q (w 0x116449984d1017d 0x25fa24ec8df0c8a 0x1274255c0e3189a 0x2c5224ec0290552) (w 0x2fc13b8ae11a5e 0x24cc154849d09a2 0x237c36484ab0c8a 0x12aa24ec0010052)) (q (w 0x127624e89b11262 0x1274025820f007d 0x127631f8ba2841f 0x25fc0bd807906de) (w 0x26442ae80f1158a 0x219c0778ed30d46 0x24fc792804b0052 0x165c357420f841e)))) (q (q (q (w 0x12ae2fa802910ce 0x219c0788b111321 0x1a12259c97f0052 0x1dec320805b185a) (w 0x27e43e78ad90eb2 0x13842c28dcd092e 0x26a40b48f071086 0x44d3859912b2)) (q (w 0x1a8c01684b312fe 0xdd41bb888d0956 0xb4442802910ce 0x223435184ab0966) (w 0x9dc2e844ab86ee 0x445084590ee6 0xc2c41889908967 0x33dc3938ab314ce))) (q (q (w 0xdbc25989a50956 0xc2e014821b10ce 0x1b6076806d17b5 0x2b5453683ab0059) (w 0x2f6c3bc80790e5a 0x83c4d189a905e6 0xc2c01486a310ce 0x86c25989a51e86)) (q (w 0x3c43be89288757 0xa443383ab0957 0x1d6421c83a08757 0x219a21cc79b0e5e) (w 0xe82255c0290956 0x2b545ed80650196 0x1cb40b18ab30f26 0xc32032c2f30ef2))))))) (q (q (q (q (q (q (w 0xb84671832f07b6 0xd9c5a28263111a 0x26c43528c971836 0x47c0b084f300ca) (w 0x25fc016816309c2 0x1e43968ad51086 0xbcc5ed877900e6 0x446f89591352)) (q (w 0xa410d86a310ce 0x32e25583ab0616 0x1ff410f8d950cf5 0x159c31f8ce908a2) (w 0xf6c28985eb1322 0x3d0c322860f0c12 0xc2c25580cb038a 0x83c00089a70d46))) (q (q (w 0x32e01488670436 0x159c24780ad1361 0x237c30786a30a26 0xa44338b190c8a) (w 0x7d410d820f1346 0x269c06580ef127e 0x1d541c1421f8002 0x114c1ad430b80f2)) (q (w 0xbc41980ad1362 0xa44338b1911be 0x24fc0fa820f1346 0x44d380cb01de) (w 0x5ec17c86a4861b 0x165c3d9888c85f3 0x1cb43cb8c1705f2 0xe0c18587571772)))) (q (q (q (w 0x87c0e2830d12fe 0x32c58c80ef127e 0x44d389591352 0x83c4d1802910ce) (w 0x1bc67c88fc8197 0x29b40b481631752 0x1a84025420f8e5a 0x1dc45078352843f)) (q (w 0x32c0258f25127e 0x24a4176802910ce 0x3c9449f82cf1062 0x32c02585970052) (w 0xc2e065804b0d42 0x1dec51681f908d9 0x1f3c3e287cb1792 0xb9c49f41f9859e))) (q (q (w 0x2644065804b1e4a 0x1a8401488670616 0xc72065c0cb0096 0x11c42cd42e787b6) (w 0x134221430b88ce 0x26b2186c069009b 0x330422a431d8196 0x91e123804a86a7)) (q (w 0xc0a0f0c1e10095 0x1e321adc10105be 0x15fc4b943ab9b7a 0xa5a208c54d0822) (w 0x53c30e42978202 0x5240a6897288a3 0x11b628b8b2288a7 0x12a247c73f1325))))) (q (q (q (q (w 0xd647c44085810a 0x90c0254359839a 0x1b744388c528487 0xe5c15c87648957) (w 0x32ac42483c3078e 0x4f424f87848967 0x269a24fc5ab1452 0xcd463744cb8002)) (q (w 0x136607788bc89a7 0x1d7a279c4df15c1 0x161465844f79a8a 0x165c5a044f98b32) (w 0x144e64c89728a17 0x101a28bcb1111e5 0xf4c47984630922 0xf645f087b687a7))) (q (q (w 0x21f21e9c3d31b36 0x2c642818079170a 0x3d428e85890fbe 0x118e1e988bb0f3a) (w 0x12c231851311ad 0x1ef428b801a88c7 0x118e23183d31176 0x1f7c32f85910031)) (q (w 0x1e743d285611632 0x144c07a83d31176 0x118c3d3813b0f7a 0x385200cc7b70096) (w 0x28541b8812303f2 0x74407a838f16fa 0x7e61f082cf0466 0x11e424a859906d9)))) (q (q (q (w 0x1c440fc88fb109e 0x33c35087bf0f4e 0x479287c116fe 0x1e2428987a511e6) (w 0x70412983c907b2 0xf4c45d879d04be 0x70600c80f50f6e 0x164c143841908f1)) (q (w 0xfa0fcc25f04b2 0x1ee40fe87df01c6 0x3c943e087bf03f2 0x1447988db0002) (w 0x3d400c81c10f7a 0x663db83d31176 0x11d42378c431051 0x6a01fc01908d2))) (q (q (w 0x154c2ab86a10422 0x11bc23a88290b2e 0x1a8c3db801908d2 0x11bc23a84691052) (w 0x1c7c0c9401b8032 0x4c43608b5c81eb 0x6c07a8f250f7e 0x11bc1e983d91052)) (q (w 0x1edc00c846908ea 0x25ca00dc03f0fba 0x6e00d87bd16fe 0x6c4ab85131e99) (w 0x64237846908ea 0x3acc6b3403f8f6e 0x14dc0fa879d059e 0x153c025871f0c8e)))))) (q (q (q (q (q (w 0xf541e983d91d4e 0x20a406687a707ae 0x1edc23a801b12ae 0x33600c846f08d2) (w 0x3d61f080f119cd 0x3c943df87751155 0x11d441485610096 0xfc00c846f08d2)) (q (w 0x3343ee801b0f4e 0xf4c1ec8a6b0f3a 0x2c643ef403f8f6e 0x1f743d3813b18ca) (w 0x255c350804b063e 0x11bc23484750036 0x3363db803f0032 0x2c643ef85471b8d))) (q (q (w 0x1a8402580cd066a 0xf5c1ea831f0fba 0x11a43db847512ae 0x1e9c09d801908de) (w 0x6200dc03f0036 0x155c1ae4015802a 0xfe2a6825a8033 0x442056c02f0159)) (q (w 0x5943ea40cd8666 0x3fe2a680fe8223 0xe20c9c5a70815 0xa3c17e40398b12) (w 0x7e607789528383 0x12a05fc6c5017d 0x12a108c6ab0686 0x76c0254233858a)))) (q (q (q (w 0x94e19c804a83b7 0x12a12cc2c90095 0x8e4025425b8582 0x25604a804a8473) (w 0x12a04cc0990095 0x224025408f811e 0x77e0ef804a8113 0x12a12fc3370095)) (q (w 0x80c02542878dc6 0x816102804a8407 0x12a103c2070095 0x82c025420d841a) (w 0x7760ee804a8417 0x12a049c0930095 0x8c40254237846e 0x826104804a8463))) (q (q (w 0x12a03dc07b0095 0x8f4025423f847e 0x916122804a847b 0x852025c2410095) (w 0x86c10942158436 0x85e10d82168427 0x7a20f5c21b03d5 0x86c16541e98436)) (q (w 0xa3e10d83668483 0x25ca10dc21b068d 0xf4c1ec8a6b0036 0x784305401b8f6e) (w 0xb160348aa68583 0xb2616d83330ad5 0x198c1f483d50c49 0x1a92165c7b907b2))))) (q (q (q (q (w 0x2c4450642fd84a6 0x2e044a6431f8a3a 0x1a94596807b04a6 0x103c50187db0e5e) (w 0x16ac095831f131a 0xc7e00089d31592 0x1d9a025c20b0095 0x1a44286433784be)) (q (w 0x84011801d05d2 0x275c00089cc803b 0x8e2d88e5e8043 0x1424348868d1055) (w 0x98a174c1cd15b2 0x195219cc23304b6 0x16bc8244343839a 0x22f43f183e10446))) (q (q (w 0xb145ad422393ae 0xdd411142c58c0a 0x190c409422386e2 0x88c2fb87cb0fea) (w 0x23ac404837507c2 0x130c02142238556 0x6d43d4822308be 0xb1467887ad07c2)) (q (w 0x3941b883750ea2 0xc3415580f913ae 0xf844eb8371058a 0x1d4415580f901ca) (w 0x13411442238f5a 0x1363d6875100d2 0xb4435981d505d5 0x110c6e484c30932)))) (q (q (q (w 0x7341f08f89088e 0xaac07280f90de2 0x106c22f864280d3 0x1ddc3fa86d31026) (w 0xf8412582d105d6 0x4745a441d5839a 0x4761f087770fea 0x47453883c10401)) (q (w 0x1d243c9840d13a2 0x1bc46e484090dd2 0x1ea40ea82c503da 0x1344758809036a) (w 0x1d4411183e1039a 0x275c15580e501f2 0x2e7208ec15b10be 0x1fd43e58777174e))) (q (q (w 0x10ec08e8043198e 0x1a415581b50f52 0x88c1f081cd009a 0x217c4eb87510f5a) (w 0x3e14175404382b6 0x1f3c3e5877b0fea 0xa7426086b30a0a 0x88c0268043087e)) (q (w 0x275c0ad885f0f5a 0xaac07c81cd07c2 0x2b0c3b040438686 0x119c28e88f31316) (w 0x26422d404d88e2 0x4762e081ba80d3 0x5c009800d0035 0x4e5548862801b)))))))) (q (q (q (q (q (q (q (w 0x18aa00bcc690329 0x6ca0dac427041a 0x5fe0c0817f012a 0x37f2060c4dd0181) (w 0x1ec35441bb9bd6 0x914170833883ab 0x2c3a100c25f066e 0x100420a420d87ea)) (q (w 0x7340d186d28447 0x43c0ef83068497 0x3e54709801a853b 0x46430f83f2858b) (w 0xc3612986a885d7 0x12020ddc4f50375 0xa9410b43378666 0xb8c0a888c90652))) (q (q (w 0x91c10c8242854b 0xb8e09d89928433 0xb84196820304c5 0x91a196c903159a) (w 0x310c17143438466 0xdbc0e28458868f 0xb3c17682ef137a 0xd760f0856e85df)) (q (w 0x27721a3c3471375 0xd9e15c8dc90e62 0xe3e1938927047d 0xada186c5570619) (w 0x192c24a8457091a 0x4400a43c18d6a 0x10cc310400b8016 0x171c27d85b9029e)))) (q (q (q (w 0x5633181b48023 0x14413181db048d 0x76c11f4051840a 0xf2610388d0836b) (w 0xf4e2c6857d0019 0x10ac4c482a70169 0x10a425e85490bd2 0x7ec19e40b58b82)) (q (w 0x78405f8458854f 0x8cc34243d58016 0x78430743d78c92 0x20b453e801a87b3) (w 0x35f45bb862687d3 0x2c4c43a43f58cc6 0x14411f4401933e 0x102e268800c80a3))) (q (q (w 0x386a20ccc810019 0x16fc006441b8aa2 0x106e2c3841b0b8a 0x109e042808f0035) (w 0x34a21dc1db0719 0x10c20a3c1470202 0x54e143820902a6 0xe1e14383870875)) (q (w 0x11921a3c3471345 0x3674299443b9092 0x1b7c37086971d32 0x111e1e0800c887f) (w 0x60a22fcbdd126d 0x3ae41e9418384be 0x16142cc800c88c7 0x213c7ad4469909e))))) (q (q (q (q (w 0x76c1a1446f90ea 0x11c612d82468687 0x8f619289270479 0x21a2192c5c70019) (w 0x97c5714475868e 0x3223cc549029e 0x1a541fa89eb09b6 0x125615085c31c7e)) (q (w 0x213c1e087f30019 0xbfe16e82fe8933 0x22604480930595 0x24e12d82070489) (w 0x6d2122ceb9088d 0xc9c1d88acd0672 0x6d616d82870416 0x2c32165c39b116d))) (q (q (w 0x1d140ec43b185ba 0x9e01383cf02ba 0x16945d485af0eb9 0x76653388d482bb) (w 0xc921b5c14f06d5 0xc96679884f0782 0xf3e1ca815d0ec5 0x228424c866b08ad)) (q (w 0x22e270808a888f 0xb3c685845f02c5 0x12f62c0800c88bf 0x14ea26ec593109e) (w 0x125202cc92f00b2 0x44c73244958016 0x109a27dc4f50a86 0x109e10582011192)))) (q (q (q (w 0x18dc3198e6f0b75 0x130c25984648a0b 0xebc54944b38b46 0xb440de43af990e) (w 0x1bb45368924837b 0xf3a168c7950f32 0xe7c07882d117ba 0x1cbc3f687271566)) (q (w 0xf3e0a78852873f 0x14363cd877b17b9 0x3cfc1e18a850091 0xfac11a4513873a) (w 0xf6c0e28ff6846b 0x287467782f3138e 0x109a28bcab301e2 0x196c52d44278016))) (q (q (w 0x129a28dc5ad0982 0x1fb440288351b5a 0x144e2898b7c894f 0x1e62291c7811179) (w 0x19fa107cdb1041e 0x288c4f2452d8c8a 0x14fe0948e768a77 0x68e0e681a3198d)) (q (w 0xe863cd872f0741 0x2be2021c51d0085 0x295445b454f834e 0xa7e14f82148aa7) (w 0x7c43bd84a71525 0x3ec5dd810b00b6 0x1b5207dcc87039a 0xef46e78a4b105e)))))) (q (q (q (q (q (w 0x3ec1598dc904da 0x1941ba8371190e 0xa3c3524065839a 0x5741cf8b2881f7) (w 0x1cbc3f6872d0f32 0x22fc3938ab3140a 0x215434889208217 0x1b5c4a0415d839a)) (q (w 0xa92136c6a504a6 0x2502007c001001e 0x11a44f142a585fa 0xef66388506873f) (w 0x1f922abc2b10af1 0x24f22b3c11f029e 0x3cec3a6899501be 0x331c03c8bc681bf))) (q (q (w 0x12ec67c81668adf 0x14d42bb88288af3 0x1bc67545779cae 0x160c006457f87c6) (w 0x130c6ea45838b2a 0x2ec0cf85d28b37 0x173453381448177 0x213c59c41458fc6)) (q (w 0x137626e89e2833f 0x130c21d459d93ca 0x2cfc2ed88810512 0x1fb45b28adf0786) (w 0x1cbc5078a2d0f32 0xa261ce87250e5a 0x1e646ea8a6d1751 0x39ac1e18b6f19f2)))) (q (q (q (w 0x8c45e443b873a 0x16962cb89e28b47 0x207a2ceca230b39 0x10400e877b0a1a) (w 0x9240b487cf0516 0x126c1d483c3078e 0x17542ed87930e4e 0x16744ce891d0c7e)) (q (w 0x3a41bb897113ae 0xac23e86b28083 0x2a2c284850f0bb6 0x1cbc5598a670fda) (w 0x22f2124c0f10e4e 0x278c23489e50636 0x26ec0cf853a8517 0x169418dc9e31132))) (q (q (w 0xf1e6e28ef28753 0xf1c3f681270741 0x1044dd449b9de6 0xa2c44c404190e6) (w 0xea44ce80f10082 0x1c22020c9bb10e6 0x6540cb81cb0316 0x2acc1bd873717b6)) (q (w 0xa2e07481690e4e 0x2d12131c00b04c5 0x2c566437b8016 0x115e00584568753) (w 0x12122cec00b19a9 0x2c54144858016 0x13b600584ec8b5f 0x34022dcc00b0d95))))) (q (q (q (q (w 0x2c76e45bd8016 0x171600586508b7f 0x2b216cc00b05b1 0x2c13f40ad8016) (w 0x133600584cc84ff 0x25e20b0c00b02c1 0x2c7ca45c78016 0x174600586788b9b)) (q (w 0x33207fc00b01fd 0x2c25a40cd8016 0x1796005889c896b 0x2a7205fc00b017d) (w 0x2c1e045eb8016 0xb1600582c48783 0x8f2100c00b0401 0x2c19c423d8016))) (q (q (w 0x14600580508673 0xe3a1fac00b07e9 0x2c196438f8016 0x12660058498865b) (w 0x6d2122c00b0489 0x2c19241b58016 0x2e0058446864b 0x17b464380251fd5)) (q (w 0x28ac0204025998e 0x1a1412c884a888f 0x400439384d10236 0x19142c4899d0a2e) (w 0x278c4c588730082 0x35fa28bc89906ee 0x12c38589d10146 0x252c16981c50976)))) (q (q (q (w 0x3df4179819704b2 0x69403780750ad2 0x1dec39e87f500c2 0xf843e787cb19d2) (w 0x3a44c589711996 0x278a025c37710e6 0x145c4e3804b088e 0x41ec020404b9132)) (q (w 0x1644020404b8096 0x1e8c31f872680c3 0x162402042d3933a 0x3a41bb82d313c6) (w 0x184439804b1132 0x16e4088404b93c6 0x1f2088c57d1186 0x9640d7407d896a))) (q (q (w 0x12c2a283130222 0x278c03089e30082 0x19dc266894a80c3 0x2b844e882a314b2) (w 0x5944ce80a10c52 0x279426f889900c2 0xb4e020804b08c6 0x4002223c52310e5)) (q (w 0x283c223894b099a 0xb4c4e38fc50ee2 0x12c0b2899d01e2 0x226403088730082) (w 0x278c020859113c6 0x12e2e4804c8083 0x130456a82a7061d 0x18fc2e987790efe))))))) (q (w 0x3dc167891d0eda 0x186c20686b280c3 0xf8c1ee868d0ca6 0x1de456a850f16da) (w 0x18fc3b6877f0ffa 0x169c0f7059e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,116561655029832),(2,16979255381),(4,127008962437172),(5,1148557008570081332),(6,14631420108),(7,9187446923794593243177),(8,631418941350814072842747060358),(9,900803494196871191),(10,1148544912062472232),(11,386578382675346380550001040475708394283028),(12,1139547609486663704),(13,9798992004),(14,25691887514806439620190213),(15,139649050722388),(16,876646),(17,572010482681241625),(18,2194800016948243749528542301667804039878089432747946950669),(19,49183464248426962298819205536252354581),(20,14362550358),(22,1121515609998917704),(23,15369674953),(27,11843233081519421972505),(28,1139536614101991628),(31,7933032307332046069895),(32,136353871495221),(33,5030569942167646258115478202785833),(34,71939794170730649035915316),(36,767548819398283230912360726549),(37,77078171553880899432136776),(38,74961592138863465479716936),(40,56221839806623085169639464),(41,896320791733747847),(42,13825794191),(43,126457260597391),(44,569519521387309359252769136775),(45,419245490406791950403391823703690264518660),(46,16913473761),(47,64987179143083960426365063),(48,144296839352550129274299323383332735459357),(50,11601851326022682678758267716320964406857571704852),(52,7969930299079226761256),(54,2213848002167801323525),(61,136901613223976),(62,626466576952128181862454132937),(63,103372308125991632708026390),(64,16912687156),(66,84121834545192),(68,8523301065852458090536),(69,1040449724912705681),(71,84121834528808),(72,65289853400911828973822004),(73,1040432680737505320),(74,84122371432488),(76,110511187370024),(77,9150657026126594252839),(79,47189743978921096183509524786616369169),(80,1139536614907257008),(81,1207024624592855044),(82,247718872306884616),(83,127008962355252),(85,4422080338314117699579800034803847),(86,1148557008569966644),(87,127008023109798),(88,524947026748403106550892535833),(89,140203706269907),(90,8781690634309157380249),(91,72239811696543703319511174),(93,7140081649186162124558695475060744),(95,1139525068827107380),(96,7563957783479456989320),(97,3468379733113528778777),(99,3800421132487614603289),(100,127008962699471),(101,139104932773974),(102,896316941429547060),(103,1139534965237276850),(104,9335083923479846879284),(105,828762946817654836),(106,138555176984648),(107,3726571094802541256709),(111,41376846295525195958284467958878478377),(113,9335079445721493610551),(119,16711606324),(122,3726625148993387307030),(125,1121496372974362665),(126,53332421566486),(127,64987179291706597158600849),(128,84122639949876),(129,125908377215129),(130,53171695959886790715772456505453125661),(131,614056646791468021448049926169),(132,117107988783156),(133,46694244781637898172594622326634782745),(134,86321931657268),(135,84122639835188),(136,1139534415212912816),(137,117108257234996),(138,8523413693781125963953),(139,1720444883153936415),(140,117107988668468),(141,10330559527381406785553),(142,1117016417613045964),(144,14647012049144898576388),(157,712789),(160,139103724937380),(161,8302016736648811298949),(162,7159903541467905625300136206983174),(163,828762947018973236),(165,824242854582845526),(169,968374534258720808),(170,557138004968402315688916746292),(171,117657945956485),(172,963868736682508340),(174,31133566480222945857052692),(176,13960208573),(178,123709488275657),(182,11474370266437979136041),(184,4503229787094710572013413173723188),(186,1022421581367271574),(189,1139536614034833596),(191,554662426383214017919933644840),(193,65289927183388373549121576),(198,1117003218775326857),(199,12483526811),(201,436896997912944648),(205,11437229052819035906075),(206,1396185709043703846),(207,1148557009845149909),(208,69824827285535),(209,31133566403657354145243156),(210,1117002668414541833),(212,76472380437900254568161305),(218,1148544910853832744),(219,1040449724912705683),(220,959370085729984564),(221,69521204589672051367919750),(222,34088820318228),(223,69823399128566814393819289),(224,14094924830806597050415),(225,680077632284786726),(227,572017632325910590),(233,954848893110493205),(234,136903693598760),(235,1603406825092112469),(236,229253879193653),(237,95118829191208),(238,125905692565544),(239,90718635196456),(240,125905154768936),(241,127008761307337),(242,1139528367697231896),(243,125905155432500),(244,774709854475821097),(245,1026915284114505769),(247,871612556682188534184180654100),(249,32644797613767974040477737),(251,1139537163856953372),(252,9408979025201693409332),(254,4685936918815998140441),(255,507587455961990950708201242668),(256,7932924201696649871400),(257,100617059360808),(258,96218475716648),(259,127005338427432),(260,100616522227752),(261,127005875298344),(262,1031443075682607240),(263,2576128492271235292019663055298580),(264,136903694426152),(265,819750800901324841),(266,1035927981531652137),(267,1035923583015108649),(268,69520023849405603923410984),(269,1116994424627699753),(270,31133566412661804285370376),(271,16710533160),(272,846777896961876020),(273,8449577176787116400692),(278,5030510527697029477226264367079497),(279,65965515409416410482433397676956655620),(280,91820295004200),(281,11879686184),(282,3726625137998069661701),(283,101716705189928),(284,97317853143080),(285,1121520016971981000),(286,472950223541218124266982146088),(287,828759099600830504),(288,797232803100098601),(289,828753601908244520),(290,1148557008301670452),(291,828759099466383400),(292,5699619571234035313205755397742598),(293,255046176606008894308208680980),(294,21542740062),(295,32038784983802034472189980),(297,136901614297128),(299,1139527817135456284),(300,11879456808),(301,11879702568),(302,1076479072627450006),(303,101717107744808),(304,136347965382711),(305,12483674284),(307,564561109960881122918252380185),(310,75263896844747985033429017),(311,13171430178925127639065),(312,3800484189480675475476),(315,139653413183653),(317,1139511872674177076),(319,1148557007093473463),(323,101717106917416),(324,695760689384303111896488665141),(325,1182045676249607106861359938290197864435023880),(327,833265996822650921),(328,9335092958719668560078),(329,1148538315999994006),(330,59485508650031222213458178638443257922),(331,846777895284269108),(332,8523364151435908800665),(333,554635524795084800213154865177),(334,6936804518167793008680),(335,1035927981732978729),(336,140203236532443),(338,1121519458960457768),(339,6896281739662872597650482724659220),(340,1121479873790386217),(341,3726625148993387438100),(342,139104865665236),(343,38387453520386983515840553),(346,262463237633895815541051154436),(347,1148555359772344495),(349,1139536056761974812),(352,1031448572635545640),(354,534855084593230303423527796868),(356,959370087005102132),(357,126450682814519),(358,10330568534579856269337),(360,794789545334485120562950823961),(361,2150190459327537014966887182024733),(362,15385156547615750807578),(364,1148557005885464733),(365,12282388532),(366,12550823988),(367,12013690932),(369,123159530176599),(370,77078356124904980128956469),(371,59544282471854166446940185),(372,3984951630216428855316),(373,9187446939737511731252),(375,93095737727971302207561748),(376,9187442435589269807188),(378,139101979672721),(379,1540284404982276118),(380,76473745600614878980382772),(381,101715899752500),(382,16711606312),(383,846779546632224820),(384,846777896961998900),(385,828760198978109492),(386,846774597487591476),(387,846777896022474804),(389,123159531085980),(390,1121513418693992488),(392,767554863178799545422083964932),(393,9335169517714176401568),(395,31133049903827740552192025),(396,9408979024651333656759),(397,9150593985088264044597),(398,16980295766),(399,1135044001133748249),(400,572017632728244262),(401,2064480),(402,1148557007630352436),(406,9408668240540165390376),(408,4095636594410358423596),(409,101717107744820),(410,136901614297140),(411,9371770232298968088628),(412,12483698728),(413,5132006733874601005270390322438166),(414,102762605759835960454053894),(415,9408875425917187055816),(416,136901614051380),(417,828757448319205416),(418,38387195225429859092643900),(419,123159664861280),(420,136903492550680),(421,139654620520508),(422,1491011),(423,1072094461326869549436589277206),(424,1878047779361235017),(425,65894427067769522454855813),(427,1148557008704413871),(428,30527590793275403088855048),(429,828752501658509364),(430,8449437548705657290792),(431,31133049917338539434254367),(433,7859218300090709098629),(435,122112945239815046927032358),(436,8523364153085175996551),(437,968378385771470900),(438,851282595698409525),(445,139100905914525),(446,983009019209995691254937231378),(447,139100906020916),(448,139100905775156),(449,89464311009554755215458329),(450,1031444175731146949),(451,1139511322648936488),(452,9334881264244320534580),(453,900823837846544456),(454,846777897297674292),(455,57128534202866953104949288),(463,140204377301149),(464,8782597827190121208877708891799558),(466,13960061039),(467,571987392802824212),(468,140200551833772),(469,11474338738489728098345),(471,4259615213976105121872004117032728697103548447),(472,1017933926738911284),(474,1121499673590530100),(475,9334881264244320411700),(476,1031427681042202664),(477,136904298659993),(478,1144019321397411893),(480,140204712763444),(482,7933005263191407755399),(483,4685909860930189180936),(484,127008761045032),(486,1540300898059345987),(487,968374535332282392),(488,1139537714687410376),(489,16980385998),(490,9335083939974802210856),(491,125908041441320),(492,1062975419294580776),(500,8449622213886123122834),(502,11363649242107861958661),(503,129660983885322677324587033),(504,812186592452325402544458235908),(505,1121496923536261172),(506,140204578758864),(507,1950105371587026973),(510,1139527815927349276),(511,7969952822025031721012),(512,76170739305865938347663401),(513,954875284611965060),(514,68916741670855888258367620),(515,1026937276964839556),(517,123709689569484),(520,614083246664772770601980952628),(522,968391031027605556),(523,3800452665380647936007),(524,8302016736649750872224),(525,1148541614333436064),(528,534855084593248318369779728436),(530,1144053407936053374),(531,8523364137141049434152),(533,8191327264457945718919),(534,9187491968584946090036),(535,136354543083726),(536,828762947891413044),(537,1035941177416278150),(538,8302003220899375030417),(540,71947041400352655986627024470765936658),(541,21103644608685959512225079750683729924),(542,828760199582089268),(543,77077507502624395243356350),(544,1035883993079422999),(546,136903694426164),(548,16913195221),(549,76169374120717993496444980),(550,8449568153646620778548),(551,125907840344240),(552,968374536943902772),(553,1117010915356762244),(555,139100905914420),(556,139103590383780),(558,136903493492889),(559,29233489781398231787299747317673017448288114343940),(560,1116962533086519351),(561,17114833121),(562,15053020595190753755202),(564,140204712845469),(565,1121512861085368344),(566,9408979024653011574988),(567,1148536113016799256),(568,828758549710569512),(569,124826276812127629019258942),(570,123159664394264),(571,2150190453584401461496005454520324),(572,68010268676066154458062888),(575,436893145997950996),(576,9371774752391269875764),(578,9408978992213794414644),(580,828762948495392820),(581,65288783462737805420044340),(583,1008922871139590228),(585,1022420481855488052),(586,140203236532439),(588,1148557009174061108),(589,21103644608683843412339826644442300424),(590,3136216737647002025992),(591,29319661138376999972364302),(592,1396161517908647961),(593,115465033918153988346667033),(594,1860039978256883743),(595,1945624864925425743),(596,1265581320588156950),(597,1441292085270266061),(599,1022418281489924148),(600,108202661339699891323461673),(601,435582533303409925842277213869775713116201),(602,1139534415212912839),(606,139102516789452),(610,8412688192242478899252),(611,1585320401457225745),(613,136903559790678),(614,1013428127551529143),(617,1121520016569065524),(619,1139542110049198132),(620,12281348126),(622,140204377301205),(628,3726625148992582000660),(629,3579091728799551922196),(630,7859141735599918260276),(632,124829855588569268135583817),(633,1139541562978214089),(635,46525129998359798723265975957856706585),(636,1139523967637495862),(637,968391031631585332),(639,139103322095700),(640,3210003715043230998553),(642,210015244607574),(643,860291444220592181),(645,139102046625876),(646,238047824551956),(648,1121500773101920308),(649,38386973828471077174960181),(653,4685936918815461417022),(656,28320028682343657189770624113516424199377566875652),(658,968358592548855860),(659,123709353951304),(660,1441185968840613917),(661,7748326147773932134452),(662,1139541562978074800),(664,968391031362986036),(669,1144050651303944221),(671,270246217567690777),(677,7859258841833204129844),(679,64987179102553213584441489),(681,8486074287140672806941),(683,6530530242150059647005),(687,4685909891718528278550),(688,3726625148993387438105),(689,1008876141962518583),(690,2693494877130267500564),(691,614083244893736702591654862877),(692,1387155418165714973),(693,7859159753297231028276),(694,999917329072046233),(695,255046176163264514691946455060),(696,628943060570866151695617171481),(698,76775054659769705311027350),(699,74961370777936233655132310),(700,983009018693486864887382687748),(703,382846102447267845),(705,14295875741),(717,980486898419940587218921922626),(718,140202632265900),(721,1116962533086257177),(722,16644743325),(727,1139548157161881652),(730,38387195238940657974698025),(732,981902929958609095),(733,7181353014),(734,8523395679932774531204),(735,1148557009173799084),(738,76473819184913245789143092),(739,140202632208556),(741,819740898182479925),(742,7342632904285098229892),(744,12483698833),(748,29319919473868719998050326),(750,53332152868895),(752,125907840344228),(753,15237402456538739040278),(754,1148557009174233277),(756,1013431976445812881),(757,968384434159108228),(759,15302434965),(761,15436906723),(767,9408979024651333738672),(768,127008962633926),(769,1144051208844984416),(778,14130701413051953504329),(779,1040455223679312073),(780,436896997912944662),(782,824254949345116212),(784,1148538315932745878),(785,972895730300821651),(790,1031424930250530868),(791,31133049917337438513209366),(792,819724957679845430),(796,99135717629532080812924953),(797,1720444884026662943),(798,119688342114800850189107244),(799,1878047777884643348),(801,200118431744044),(806,7933000772233076318233),(807,103915594154037),(811,8264825944947502260245),(816,1008921229388414992),(823,1148557008100024372),(824,702645110458195989),(825,140204712779966),(827,1144045712428351662),(859,1148557009844887604),(860,1139511871331786804),(862,9408969982263881269300),(865,3579060197555785949209),(870,1010191112170163810792387452994),(872,1585320401457242185),(873,107598198429891477224464425),(886,3449113),(887,1751958533056086060),(888,1823994134176776196),(889,77078171616918100075774004),(890,136902687793204),(891,4503227309703474267309133080502280),(892,212945635140021792123253735428),(893,1769972931565568044),(894,1031448572971753524),(895,1585407273547055201),(896,1720444882952634419),(897,9298185948227756982471),(898,69827176439839),(899,1144051208844984392),(902,68916741666347340694462600),(903,31133566403654604560826376),(905,1022613434336321741398120587289),(907,3481873),(908,14352044320389790793794),(910,8523368657784785150088),(912,421964425521710937570674693505602948218884),(913,31133049917346786107006998),(916,2629913),(918,3514649),(919,3547417),(921,959370087072161844),(922,959367336950964276),(924,7932955736241568268441),(925,3514653),(926,3547421),(928,13134536697924534214661),(929,3547423),(931,16911859736),(934,14227914836),(937,3449129),(940,3547433),(941,15089733919008555704326),(942,14942340130748496445506),(943,1783483730447679532),(946,1842030525603495980),(948,1176501089039917271056484411686916),(951,83568722632727),(953,139103590449340),(954,382836208453279769),(957,3547445),(963,136903493492920),(965,1139537163924963430),(966,13208332681418425950249),(973,3547457),(977,10331293683938851233812),(983,423386195674996755),(984,982999348172499781774869766169),(986,69823399088010775026008198),(989,14610298737421724516418),(993,123709286457428),(995,114363102265519),(996,14906410433264178602025),(998,3209981193195327004680),(1000,3726665689088762912790),(1004,46525130010744942251767835077227503641),(1013,1148554259522642124),(1015,1022632168001088806074351689766),(1018,3481957),(1024,3481959),(1031,255046177048793809618980880415),(1032,139653010940109),(1035,1139536064413335652),(1036,279253417023741974),(1037,1052357243690982082456530075695),(1038,1040455222470844551),(1043,13134568225872584286281),(1044,136354073264332),(1058,15385039467768931754004),(1062,463924093235306564),(1063,140204712845519),(1067,12101528027100852330564),(1071,548888),(1072,1116993323170717828),(1088,1585336894332985417),(1091,1396163716932059167),(1099,10920801280799883427865),(1103,15237474527328594370598),(1104,140204712960188),(1106,8523368657784918974599),(1123,8302003220902126755993),(1124,968375087236694163),(1126,3800358072196891090951),(1129,1008928926306238620),(1136,1116994424628510761),(1137,1148544913673625776),(1140,175930383761439),(1142,1720444884026351671),(1147,8302003220901925413017),(1161,12819284141),(1165,1441221703438245905),(1166,1589817401732931613),(1174,10330505474288394600455),(1197,9371972920119111884869),(1199,139650191056927),(1205,53332622671920),(1206,109963377180735),(1207,136892821962776),(1209,136349240836228),(1211,572008833749540902),(1229,139653077254228),(1237,11363649245956354228265),(1244,12544240880419607224340),(1250,138550679953495),(1255,9335011851584640819224),(1260,123622995615123215393153049),(1268,12618036868861838114889),(1270,139104865656860),(1271,1135037963283595461),(1274,3579091736498750930966),(1276,841883855432596264896902144020),(1277,3416421),(1278,3468379737509561810964),(1279,3468379737509561810952),(1282,1387155418434150425),(1283,11363577188362450542617),(1284,3383639),(1285,2810185),(1286,16913187028),(1287,3383607),(1288,1121513418626170952),(1289,2287643992258225815572),(1291,1134953839032967193),(1292,139103321096220),(1298,262463237855234218180017823750),(1302,3383679),(1304,2951807853050911162376),(1305,1013428127551529110),(1307,1387154318519672857),(1310,130306355789908),(1312,119307279958088),(1313,119302649348120),(1314,999917878962077875),(1315,109957605916744),(1318,28412966823205623187103769),(1320,1139528367697477686),(1321,279256165802983460),(1322,572010482547023901),(1323,436900846740586518),(1326,101715093651496),(1331,3416405),(1332,572010484828979222),(1334,3514721),(1335,3468379728164115685401),(1338,8523368657784785150085),(1341,12618144960200965808201),(1343,1720444884831944759),(1347,887255857514053640),(1348,30528070408622419048865812),(1350,1116976830227316788),(1351,1121512868937465940),(1353,262470492037476332793191841836),(1357,2951807853050911178760),(1359,8486511133003174191143),(1360,175930383663135),(1361,7859249834636969451655),(1363,262463237744567271133242507268),(1367,38386973864497125549072406),(1368,270245118056202276),(1369,3416373),(1370,421967749342211455522458759613479662010372),(1373,262470492295739760873408970758),(1380,16913473632),(1383,139104865755223),(1385,436895898468384788),(1386,3514709),(1389,3383655),(1390,1607841698397339686),(1391,1720444883154198590),(1396,2576128492271678045405927876927513),(1397,16711606425),(1398,28412966764657727714304022),(1399,21103644608692306372746523657730310148),(1401,1333121018059104264),(1402,138555176706072),(1403,139104865656928),(1405,9187433413538822389784),(1406,1121498015665127448),(1407,1396185707164614694),(1409,571990141716283430),(1411,65289410679057909577621637),(1416,16711852233),(1420,8412152194057900466201),(1421,186922681532467),(1423,136354073288905),(1424,3579091732649990471688),(1425,140204713033950),(1426,13134536697925339521029),(1427,1139527813913870360),(1429,972891882211819653),(1436,139104865657038),(1437,194069506990109),(1439,175930383720496),(1445,572024229395677246),(1446,4685909891720205819926),(1448,68916741666351189388239046),(1449,3854113441943198152676959230550089),(1450,3514711),(1452,27649646686),(1453,10920927384338698674214),(1456,436896997308620822),(1457,436900846740586566),(1458,1396185707164639270),(1460,1531278304836354068),(1463,53332622688316),(1464,3800308532600855928854),(1465,680090277540732948),(1471,16711868629),(1472,3468379737511575330847),(1473,1135037963283595468),(1476,127007486189734),(1477,1819512527667970077),(1478,89464237222577360865640473),(1483,3514697),(1484,423386198627786759),(1488,1787965337157812228),(1492,193520556679241),(1500,3481897),(1501,1771072098453726330888),(1504,1126024165952250003),(1505,8412616117598292582454),(1508,3547447),(1509,3481929),(1510,1139533865322020892),(1517,2213847999418284015624),(1520,139103590695076),(1522,572017632325533727),(1528,1139547609217368092),(1532,436893145997934600),(1533,1148556458747240655),(1535,93695551328666361425813529),(1536,2287643984011888607240),(1539,628928550730809070446285496345),(1544,136902688047257),(1548,1396146123605008409),(1555,1002816059322052934992117514246),(1556,16711868569),(1557,12101424440460393652249),(1561,1396146124611698719),(1562,423386197285609491),(1568,103367843513964111937658905),(1569,16711852185),(1572,279256163923689480),(1573,279253416688271382),(1574,16711950537),(1575,16711950551),(1576,1121514514916573208),(1577,15973589168),(1579,4685720713594532995080),(1581,10920801280799883444249),(1582,12101519029247312207942),(1583,15237506057473788264470),(1584,6715317487940734992405),(1585,7822122132367738052740),(1586,136904298913976),(1587,1062975419295621284),(1589,193520556761119),(1591,136904298897592),(1592,17047216301),(1595,138553499181212),(1596,1117010917370028164),(1598,136904298799288),(1601,896317493198864519),(1609,8523251547150365376687),(1612,16711868617),(1613,139105000005820),(1620,14906410421715883859997),(1621,175930383654953),(1622,139650796069038),(1629,1333105624627838993),(1636,954848893111279751),(1641,8523409190730717003911),(1643,1130533264211607716),(1644,1135032463845400645),(1645,136903627710648),(1646,1396163716931960863),(1648,7859249834636835233937),(1651,382843353399738388),(1652,382843353399721992),(1656,2150190453584585897409895756611588),(1657,140204712902846),(1658,1333157309995941929),(1659,1261037035473543173),(1660,14647012062339038109700),(1661,1130522268155822230),(1662,175924880678941),(1666,14647106643980540108804),(1669,1396172513025081391),(1671,69825498669118),(1672,193522570109019),(1674,1396149973036507155),(1676,4685909895568832315412),(1678,9408979024651467980990),(1682,16643514423),(1683,16644038719),(1684,136347965464671),(1685,13208332683067693391913),(1686,65289669037080275546341511),(1687,139103590383803),(1688,3456759802610970293228846808983953707041439748),(1689,572024229194088508),(1691,4685896367176019271718),(1693,1126026365982359730),(1698,119996218156275477900419097),(1699,1261048030589820950),(1701,67103352950441142543122578),(1702,13023973324872827199510),(1706,28991823966),(1707,4021795574921199894572),(1709,139104865599645),(1714,1148538315999994054),(1719,140203236540614),(1725,200118431785009),(1727,1603340847884836932),(1728,214020291254243630300654520572190951052600703864324100),(1729,13959553073),(1732,210015244607582),(1735,1071983720075550921),(1739,14094897809210108289103),(1743,8781614059370522738822),(1745,1148555359436914878),(1749,140203236311206),(1752,175930383761463),(1756,140204712624301),(1764,1819512527466668073),(1767,122408425186410819356295234),(1769,1062963875161702575),(1773,31133418946813199999639560),(1775,38386973864499874327928857),(1777,8191327264458147291289),(1802,1531279404348022804),(1803,1603340847884836900),(1810,382843353668198422),(1815,175925551824927),(1823,140204511650014),(1825,1603336997177827369),(1835,972895731106570390),(1844,30528992813381748808515604),(1846,175926021529617),(1847,1720444884832075831),(1864,1950128461331185702),(1872,8302007728900203028615),(1876,11437553330685045284889),(1880,136903493345433),(1882,12618036865012607426579),(1897,16711950549),(1900,123160269340878),(1904,8302034750497363517593),(1907,140204712976574),(1912,31133418915280303409061913),(1913,193522570108959),(1921,4685909890619486232596),(1927,1071983720276877513),(1935,139652338819167),(1939,1013420430231543944),(1947,1261055726500126728),(1948,119311306506264),(1949,1121515609998917656),(1951,69825498415135),(1952,1819524075560099884),(1955,871548175073507578123871862828),(1965,1139523965959733272),(1968,1612349146650796070),(1970,139103590547632),(1979,119687567288493311217205314),(1980,1648378493358686257),(1982,1387155418031472669),(1984,1071983720074371111),(1989,1603336999258267693),(1991,7969822190145161552008),(1998,954875284611965077),(2011,8296352310013454361379438493581316),(2012,126450683084828),(2018,11363649242107258052628),(2019,684593876161511445),(2034,1387137825308483604),(2043,139103590449316),(2048,139104865755342),(2051,9408974510595741392935),(2060,1878056575655624777),(2067,6715299436706505596949),(2069,1819512527668027438),(2082,1261055726500126740),(2103,1878056575655624781),(2107,1116978479696093205),(2109,16644841629),(2110,8264843990133075779605),(2114,9371648634557662142485),(2119,1950115267191652399),(2127,100061396803607),(2130,9187487472685860585624),(2135,1117024113858846924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751765 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c821eec2ab138d 0xe9c16780e101e6 0x2c0c3c881fb141e 0x279452a839d1b62) (w 0x56c4b8851d033e 0x226416783770082 0x167c03040e193c6 0x141c45e8cf30736)) (q (w 0x2284322860f03ba 0x1e4c6d889e513ae 0x143c1ed83770c7e 0x1de456a8e15138e) (w 0x267407b898b0ad2 0xb4a030c89901c2 0x26744f1806103ea 0xddc4c589d701c2))) (q (q (w 0x16244f140619132 0x212c04f88bc81e7 0x400424b85c10bd2 0x22641bb897113ae) (w 0x342c4f180410a92 0x1dc43bc8a0f0e76 0x3cc4ce80f70ad2 0x1844dd82cf1132)) (q (w 0x2a4060406193a2 0x60c19681b30466 0x35fa04fc14f04be 0x1fd43f184c31e8e) (w 0x1f2c5338ad3109a 0x9c470a83e103a2 0x123404a84e48153 0x8cc1eb81dd048e)))) (q (q (q (w 0x3062608856812b 0x35fc0c584871aae 0x2f2c3fa8195032e 0xf843e787cb0e7a) (w 0x22f404a89c71c2a 0x26ec4c58971109e 0x53c12f832d04ca 0x3dc4e8837713c6)) (q (w 0x26ec18d853b133a 0x10444c80611296 0x1c0f4860e812b 0xb842488739042e) (w 0x1041d482631a3a 0x188441441838c8a 0x2f40628057091a 0x1dc05d83be80af))) (q (q (w 0x15a05dc2bd0992 0x10ca02bc17702f2 0x378c29b86d900a6 0x1834172869d0d36) (w 0xcfc0068491091a 0x2284322884f029e 0x320c2018c6680a7 0x20a40088621000e)) (q (w 0x16410b4011829e 0x1a6c0ba832b0db2 0x123430682e50d3a 0x14c02b80110922) (w 0xa0c13e80bb1096 0x22f4327818304f2 0x14ec42786451142 0x104030894b029e))))) (q (q (q (q (w 0x274412589c7123a 0x25431f87150f26 0x3dc1bb89bb1316 0x278c44c831b133a) (w 0x17b456e88268023 0x326c36389c70c82 0x10240f68329077a 0x3b8423c86970d3e)) (q (w 0x267480085c11cae 0x27444c584630b12 0x97c0088549029e 0x278c02080611296) (w 0xe442ab8c5280a7 0x198c773899d08da 0x441bb834b033e 0x15e4f188991376))) (q (q (w 0x252c02cc25f084d 0x15e008804100ae 0x26ec04ac53b1131 0xf4407b83dc817b) (w 0x226405e819f133a 0x278c02b80111316 0x400202bc0f30023 0x2bfc0f689e3015e)) (q (w 0x26742b48771141e 0x252c4f282cf00ae 0x1040298059092a 0x902029c0111132) (w 0x1a5c36382790c9e 0x134472b85e90d02 0x1634800811d04ba 0x53c00885490c8a)))) (q (q (q (w 0x3dc12589c70082 0x2674029889906ee 0x262c030894b00ae 0x2d2029c9e313a2) (w 0x4480080578cca 0x464f180530082 0x62c0c481870049 0x385c0ca819704ea)) (q (w 0xf9c56d87f50e76 0x68c3b887770ef2 0x960e680f705e6 0x1dac5d0809d057d) (w 0xefc13586fb0ebe 0xe6c0c4818703f6 0xb3c68583770336 0x1e4c0ca819700a7))) (q (q (w 0x1de45598a0f0e76 0x267407b85690ee2 0xddc4eb897101c2 0x27c41440619132) (w 0x804025829300aa 0x22f4030894b029e 0x442a684370132 0x26ec04a89d10082)) (q (w 0x283c61988bc80ab 0x3844ce85690ee2 0x902030c89903ea 0x2284227809704fa) (w 0x2d6a04ec20d0bc2 0x201c67886ef0566 0x9d43218189030e 0x1cec70b8195032e)))))) (q (q (q (q (q (w 0x1de41f58bb90fea 0x7347e281a30eee 0x192c15b809d138e 0xddc4eb89710d6a) (w 0x26744f180f708f6 0x22f458f882909ba 0x252c0a7804b0526 0x274404a805500c2)) (q (w 0x442a684371132 0x78a025c9bb0082 0x53c14c85750d36 0x6fa02ac4230a9a) (w 0x36ac6b2869b163e 0x108c05e80619ade 0x104008854d0096 0x159c51990008097))) (q (q (w 0x5944ce88990082 0x27944f180110096 0x4423189e28023 0x12415340118096) (w 0x1261ce8b650a36 0x1f8c32e83511525 0xdd41b8851b0d12 0x1c1468785d5038e)) (q (w 0x12e2d88f3f0746 0x4204ac99d117a 0x25c404a809d8b4a 0x27444f2898b13ae) (w 0x2541cf8010812b 0x107403440959376 0x2e8204fc54d099e 0x278a057c1390266)))) (q (q (q (w 0x10404f80111ab6 0x116c58385ea816b 0x25c27081a71f1e 0x283c3c8891b1096) (w 0xb3c0fa821b15fe 0x1042a680110612 0x133c20e845a817b 0xeba062c0410a9a)) (q (w 0x28b45368adf098e 0x2f943c887990cb6 0xe8c2d882bd1cda 0x3fc062857481c3) (w 0xdc4070884b012e 0x53c45e8f3f06ea 0x25c44f280bd1296 0x15344dd801113ae))) (q (q (w 0x274404a80b50082 0x3a8204ac011073e 0x41ec00840b58a92 0x4483d8094817b) (w 0x3162d88aae812b 0x1e6c3a18d811c5d 0x1fb407c80e50272 0x34646a6837506e2)) (q (w 0x16c479f8d0f0baa 0xe6c4eb897113ca 0x198c2cc846c81c3 0x267407088bc81cb) (w 0x252c0088191013a 0x16604a804100b2 0x4402c80e513c5 0x10202cc0951376))))) (q (q (q (q (w 0x26ec4c580590086 0x271c1e889e28087 0x25404e899d0086 0x133c5a84043817a) (w 0x29d202cc4670c02 0x47c22980c5097e 0x278c2cb80590aea 0x279402a894b075a)) (q (w 0x22f4211854d0022 0x26ec0208043012a 0x108c2a680608023 0x20740a1897280ab) (w 0x108c02a80110c2e 0x254021854d036e 0x12c42940118082 0x5a403381448083))) (q (q (w 0x2f243978a670092 0x11fc2ed87ed0fc6 0x343c23240438096 0x1261ce828913b2) (w 0x1dec68a8a051a61 0x8aa02ac2cf1792 0x12ca02cc1f10382 0x195c70a40618e52)) (q (w 0xfdc3e740679326 0x276184828e812b 0x2f607883770939 0x312070c5531125) (w 0x2bac49e40c5875a 0x1f8c688806481cb 0xba40ae88450906 0x961bb802480cb)))) (q (q (q (w 0x3de4e08561132d 0x1cac23b8bb91719 0x5a454483e504d2 0x7342b78bdb1776) (w 0x15844c940f980f2 0x15844a140ff9366 0x3e44ca4133927a 0xdbc0bd413992aa)) (q (w 0x27544cb851313a6 0x1bc62441438002 0x26644d0839d0876 0x7ba037c309069a) (w 0x1de439387e315aa 0xb3c0378a070c7e 0x266421d89a080df 0xb3c03780f101da))) (q (q (w 0x1b32037c309069a 0x10c687851b13b2 0x276c078839d0512 0xc241a6899f13ce) (w 0x50c037836f02f6 0x417e89448287 0xdbc318894e828b 0x50c352817b04a6)) (q (w 0x22fa0aec51d16fe 0x25d44cf89e70096 0x5140ae851d0b76 0x5765bf851d0286) (w 0x94c1b785131275 0x25f44c686a502f6 0x2dfc28e815d131e 0x1a2432d8e6e82bb))))))) (q (q (q (q (q (q (w 0x2b544968509067a 0x1dc43bc8a2d0e5a 0x313c4da89b705de 0x264c32b82a50002) (w 0x2dfc0ae89bf1302 0x104432415d989e 0x21dc434804196fe 0x217c437886d10c6)) (q (w 0x313c000815d02eb 0x13ac030816882bb 0x1e45fc84c100f2 0x5de07888ae80c3) (w 0x18439381d912a9 0x1e479f817702d2 0x12720bbc17b06de 0xdbc0bb89a101e2))) (q (q (w 0x16ec0ae807902f6 0x5de28e8b7f0286 0x279c4ba8ae9133d 0x14740a185bb02ee) (w 0x5ea0a1cb7f02ba 0x50c4c7898d0716 0x198433d414396fe 0x34393866d0236)) (q (w 0xdec2cc85850c7e 0x223c0bd864506de 0x264c4c08079017a 0x195c08dcac9189e) (w 0x313c5bf81431326 0x4627817502ba 0x8bc2cd8d188287 0xf8406b80f115a6)))) (q (q (q (w 0xe7416789c1132e 0x8e01188ae82bb 0x3c402184c30091 0x14740ae851b0046) (w 0x3c40544023873a 0x10e4e689991386 0x24f40a290270151 0x402180231286)) (q (w 0x8e3528253069a 0x2f243bd83ed08bd 0x9244fc87cf0f36 0x6f468c812d0b5a) (w 0x3c4167839d1426 0x26144c1897d1276 0x2dfc0008023130e 0x1a94129834d0286))) (q (q (w 0x1f3c847875e8047 0x35c70a8ce719f2 0x3c44ad837506e2 0x26844e5806f059e) (w 0x27544ef898f129e 0x1a94129834d0046 0x8e0a18b7f0002 0x2b6c40d81d100a9)) (q (w 0x1f2c11a8e691792 0xb3c1ce87cf0f8a 0x19c2f683e10cae 0x25744db89931282) (w 0x26cc4df8981136a 0x1a8c352854704a6 0x8c5bf81430002 0x21bc42f80408047))))) (q (q (q (q (w 0x3144431800110da 0x42011c02310ee 0x3c406f404196fe 0x4cc021839d00c2) (w 0x428e834d0d46 0x126c45740438022 0x1e403080f101ba 0x25542b089608093)) (q (w 0x50c021864d0092 0x10e00880410046 0x260c4be80f100c9 0x10c4a88987130a) (w 0x4401181430002 0x15844e540438082 0x10c024c98f1342 0x4401181430082))) (q (q (w 0x265405e82ba8087 0x1cec00b88ae80ab 0xacc15c8779092e 0xd647e284ff07be) (w 0x28641bb80e90346 0x3dc02a856112aa 0x3fc632809d0b76 0x50c000851d00f2)) (q (w 0x9445640178046 0x261c4a8859104ce 0x25f44c18001130a 0x8c0a180171302) (w 0x10c02080491592 0x5e00880230286 0x217c138804b1f8d 0x218c432886d10de)))) (q (q (q (w 0x74c7e28850804b 0x163c0d584188087 0x21a42a3823b0086 0x1dec65d8837004a) (w 0x219436987f90eb2 0x21dc43581cd0082 0x8c00b886d10c6 0x5e00880010286)) (q (w 0x183a011c9130a0d 0x12342488f65046e 0xdec0118cf311a6 0x5ec32285e50cd6) (w 0x1a941298b7f0b9e 0x253450b899e8047 0x2dfc35282530046 0xf842208ce68047))) (q (q (w 0x27044a2899701e2 0x6a449e4025930a 0x2f243bd85208083 0x3d4021c7cf0246) (w 0x22e44668e1501ae 0xb3c3ba88ad116a 0x28c0cb404981e2 0x48439e870b0097)) (q (w 0x38943e78075104e 0x385405e857f04de 0x13e44418bc30b96 0x1244a1893b114e) (w 0xd34012804101e2 0x4352884f04a6 0x35c0218ce680ab 0x27244ed8cd91c2a)))))) (q (q (q (q (q (w 0x267c16788cd01e2 0xbf44c6834d129a 0x4011805513a6 0x130c145402396fe) (w 0x2ec1ed8c2b0182 0x2f2c3cc87ed0c1e 0x1cb439781c50e2e 0x1e40b48bdb0e56)) (q (w 0x265c4aa88af1116 0x16c7b0404392fa 0xfbc3bc8fe51efa 0x1e44a889851112) (w 0x1c9c3fe8cf702d2 0x74c32c80430c7e 0x1914234836f0bca 0x17d45bf800102f6))) (q (q (w 0x1a9414783090b76 0x42a021c51d0046 0x267c078816912ea 0x16ec021898d00f2) (w 0x1474352828f0612 0x102021c02316fe 0x4cc49d4041909e 0xd3401280410092)) (q (w 0x10c0118b7f0002 0x265a012c011002e 0x12a020c97d0272 0x35143bc870b0e76) (w 0x260c45682e91f8a 0x1cc03c872712a2 0xddc05e801d0c7e 0x16ec0e9804104ce)))) (q (q (q (w 0x1474012830908d2 0x10c0118b7f0002 0x263200ec011002e 0x8c021801d0802) (w 0x76008801716fe 0x8e627826d1325 0x313c4c986570236 0x2dfc011402596fe)) (q (w 0x313c07f89808047 0x2dfc00e80250046 0x14c429401d8022 0x1de439d8197032a) (w 0x18fc17687930efe 0x3d6c1b781d310a2 0x21bc42f884f02f6 0x2dfc432800110da))) (q (q (w 0x1a94129885d059e 0x25470a402390ea 0x3d6c42e81d310a2 0x2194352884f04a6) (w 0x218c011886b10ea 0x33d4307402396fe 0xbd4248832f0562 0xdb429788d305c2)) (q (w 0x11a432285c70752 0x1c01980b6804b 0xa0c17a860f0806 0x20dc012827904fa) (w 0x1e4c38a87510176 0x21440d8863f1676 0x11a41b785e503a6 0x173c432817b0c8a))))) (q (q (q (q (w 0x214c351886316fe 0x21d401186a5051e 0xaac2378670804b 0x218c011802510d6) (w 0x746288b7f10ca 0x4464c8011002e 0x6b421a83d2802f 0x8e62789be803b)) (q (w 0x460088c29002d 0x42ba00bc37715d9 0x160433e8685091a 0x282451b89e8804b) (w 0xce39387251566 0x1f842868f4108e5 0xcc61385d50fda 0x49409780e90b52))) (q (q (w 0x1d6c27540338c5e 0x1f6a020c4c308ca 0x4940208a7b0742 0x16a45cc89ff1642) (w 0x10e03c8193081e 0x2a9a024c5890559 0x165c156404b872e 0x156008805393c6)) (q (w 0x16e0e684391aa9 0x27d440084c30529 0x186420780fd0fae 0x26b44b8898b00fe) (w 0x1962d4834480c3 0x19e03b84c91bb5 0x15629d80551131 0x2dba037c6731671)))) (q (q (q (w 0x26744f1806f0722 0xddc45e85ab0276 0x15600889ad00aa 0x4402a80531131) (w 0x15609d899c80a7 0x1ba039c5dd1179 0xfe4670406f8632 0x3cc4dd407589c2)) (q (w 0x444d6805500a6 0x4ec079899c80a7 0x72c036407f935a 0x25ac097804a80db) (w 0xa4433409596de 0x28e2808878813b 0xbda054c0cb135d 0x4ac45b40b79412))) (q (q (w 0x2f6167835e8177 0x2a2060c0e510c9 0x284a065c0530022 0x310445940d78262) (w 0x20d42518001136a 0x3aa43c28b551792 0x260206fc0530196 0x128c4c980df1622)) (q (w 0x1e145e48b55106a 0x37e06580531d52 0x1e2c165881903ed 0x14c000801113a6) (w 0x27f2072c0cb0262 0x103c00889bf1e3e 0x3c6065813101ca 0x276c35d81ff0019)))))))) (q (q (q (q (q (q (q (w 0x33cc36f866904ca 0x16842d386e10b3a 0xe441c983990b3e 0x4c41a680d713fa) (w 0x2f3456440f38196 0x18bc20780f101e6 0x14c065813101ca 0x225481580a281e3)) (q (w 0x233437885970196 0x18bc20782cf062e 0x2e02051c0cb0262 0x28c56488bf0b56) (w 0xd3407880ed01ba 0x14c06f80e5081e 0x4421b90a50196 0x95a051c05302b6))) (q (q (w 0x2c4406a896d1032 0x32c09880530d46 0xe443f686fe81ab 0x4c40b180d70e5e) (w 0x2e40b340d78196 0x2e04023828d0ed2 0x30c392837506e2 0xe6c252853f093e)) (q (w 0x3b406e88af091e 0x267c4c989a101ae 0x4c416780a301aa 0xff2023c0cb01be) (w 0x44a2834d0066 0x32c4a08053128e 0xcc588893a8067 0x19a425e403380a6)))) (q (q (q (w 0xff2051c5931646 0x28c2cf909f002e 0x24f44a68033129e 0x1e2a019c0cb008e) (w 0x40088ed30676 0x11e065813100a6 0x2b2205cced300a5 0xcc2e78053008e)) (q (w 0x30e626897c808f 0x11c01980530172 0x11c05c893c808f 0xce02982fd0066) (w 0xcc023c13b0195 0xcc0ad80fa8067 0x2dc02040b980a6 0x18646a385d90e4a))) (q (q (w 0x27342d480bb1732 0x4065803312ca 0x3b4c4da404180a6 0x14c0008041016f) (w 0x10458889848083 0x18e2020c0530002 0x2ee1e583cd1416 0x18cc31a86151b11)) (q (w 0x10e2d480bb0086 0x18e43e4847d0eb9 0x1cac3968bcb0f32 0x103c03c8a9b02ce) (w 0x312205dc5b70b66 0xddc2b2806d0096 0x14a025c07901d2 0x4bc025c04b17e2))))) (q (q (q (q (w 0x10402180bb024a 0x12a05dc0cb0066 0x2ec5cc89ff024a 0x1040218079081e) (w 0x14c56480cb0066 0x32c01980410086 0x14c769895c8097 0x12c76989b68177)) (q (w 0x14c01980430176 0x252020c0410196 0xddc00b87af00da 0x2c4412b404b8b52) (w 0xcc025804100a6 0xc7c45f404b8196 0x12e06580530096 0x1f4c4b089fb1c85))) (q (q (w 0x2564a883cd005e 0x2540258b11130d 0x14c02080cb0066 0x14c5888a468097) (w 0x10602580410a06 0x260a025c02f1421 0x274a025c04b1622 0x400880430f16)) (q (w 0x10401980cb00a6 0x26640368aee8087 0x265c20b8c3512aa 0x10402980010276) (w 0x25606580330b52 0x11641fd827703d1 0x1b2404a836f0ee6 0x4021899f12fa)))) (q (q (q (w 0x32c019813b0082 0x16c40b404380a6 0x25544cf8c350086 0x16a409d89971332) (w 0xcc02980010022 0xbc2021c0410196 0x14c21b80b90022 0x16e065813b0082)) (q (w 0x14c04aca8f12f9 0x4ec02d80430082 0x13bc7db40418196 0xfc43cf87a10e32) (w 0x13045048bcb1d6a 0x28c4392872b0986 0x3a407c806d02d2 0x274a021c40f00f2))) (q (q (w 0x5c449805b8b2e 0x32c45b812b0b56 0x44cb80530002 0xddc021406d80a6) (w 0xcc0368ef11172 0x165c45f40438196 0x1b4778804310f2 0x4485280cb0066)) (q (w 0x173c21b815b00a6 0x32c0368ef11152 0x2dc4cb40438066 0x1b602180530002) (w 0x22ca05bc6031341 0x167c4ff812b1da6 0xcc03c8ac90146 0x2dc065806d081e)))))) (q (q (q (q (q (w 0x2ee02980410086 0x12fc62f83a50b8d 0x27fc54d87250b3e 0x2ec457812b059a) (w 0x10402980b9016e 0x103c019804300f2 0x32c09d80cb00da 0xcc38389a08067)) (q (w 0x2632020c0530082 0x16ac00b88890b2e 0x56c58888ad0026 0x4e02980cb0066) (w 0x36e428586690b7d 0x123c537888b05b2 0x173c06580b9115e 0x4c50680130082))) (q (q (w 0x2c4450840138022 0x25400980530066 0x4ec01980530026 0x156c10840138196) (w 0x5c17e885c802f 0x3ac40d089448067 0x443689d5116e 0xcc3b7855e8083)) (q (w 0x44009809d002e 0x2e044a7404380a6 0x10c43b88c11d62 0x3c7c0298041081e) (w 0x1060088013013a 0x268445781a10181 0x4c04e80530082 0x1d0467840418022)))) (q (q (q (w 0x265c2da80c08087 0x16c070406d8002 0x2c9a02dc0530002 0x4c429887514aa) (w 0x229c52a83fc812b 0x271205bc05315d6 0x4c04e805315ea 0x16d404a80b70022)) (q (w 0x104029806d00b6 0x1060088013013a 0x26840098c4310ed 0x265a020c04100a6) (w 0x16e000886d002e 0x28c2cf8b8110a5 0x21d40088013013a 0x27402d840f0066))) (q (q (w 0x10400b80130022 0x2e04457401780a6 0x103c00b80c1091e 0x4c04e805300b6) (w 0x21b200bc5cf0022 0x44cb80131886 0xaa4029403380a6 0x228413f803880b7)) (q (w 0x16c42e88750b26 0x103c5b040398026 0x227c3fa804280b7 0x1dc43bb83950572) (w 0x217c4d58a531562 0x7340088013013a 0x1a445b140438bda 0x214c02d81350086))))) (q (q (q (q (w 0x103c05189cf0b3e 0x21ac4378011013a 0x4c43a80130072 0x14c00b80331886) (w 0x2f445740398082 0x5c01980390182 0x44009809d00a6 0x218c017886a802f)) (q (w 0x290c35180528067 0x218a00bc013002e 0x3b4c23a40399622 0x5c02980110026) (w 0x10e3e188648083 0x4c00b84750082 0xc9a008c0470022 0x136c20540138406))) (q (q (w 0x373c368875c802f 0xa42020cba91a22 0x164c25e40478192 0x25665584f680a7) (w 0x6ba001c00312fd 0x3420d82590b2a 0xbc15088e317f6 0x13341518676816f)) (q (w 0x3ddc28f8c5c8173 0xfc78784068177 0x16f42ba8811096e 0x1534003814d06d2) (w 0x2e2c082403f8846 0x188c00d40bd8082 0xcda065c8a50852 0x114c72b40d5829e)))) (q (q (q (w 0x13d411180531852 0x35e00880810a86 0x140c52084451315 0x1e6c65540dd8022) (w 0xde41b987ed0662 0x2dbc0e385d5092e 0x349c03240df80a6 0xdbc008800913a2)) (q (w 0x310c130894b0592 0x196008810301ba 0x279437980731295 0x4403281131886) (w 0x16241a340658052 0x4404080d700ca 0x98c00883b080cb 0x3241e482c1070a))) (q (q (w 0x1ce00885f1014e 0x20600885190609 0xd7422681090035 0x4416d828702a6) (w 0x11e2c080468193 0x3ce406bc01103a9 0x38628e806510e6 0x1eea072cb7f1315)) (q (w 0x29b456f8ba90af2 0x36c0738a2d0dda 0x83c3c887950f32 0x20444c836f0786) (w 0x274434e851b0b2e 0x191403983d917c2 0xd340f089d7073a 0x4401780e50192))))))) (q (q (q (q (q (q (w 0x2062a080d680e7 0x252c005807313c9 0x38400880c90102 0x11240408af70892) (w 0x1941a4887280e7 0x165c22440818a3a 0x19740938a248193 0x71c5b783c709d6)) (q (w 0x275c45e85b10746 0x204039807912e2 0x2c4f2802f1316 0x32444c804713a2) (w 0x2f2023c0110892 0x129c02c8d111752 0x28b45dc87990fda 0x1cac396872f15b6))) (q (q (w 0x11c57b40598e4a 0x25ca023cb7f0892 0xdfc084825b00a2 0xee41ae844d08ae) (w 0x7f44a582db050e 0x2742039c01103c2 0x440f080730282 0x26b4032887315ee)) (q (w 0xce2039c9e3008e 0x1914450802506fe 0x1cc4f289e30022 0x3d043588d32804b) (w 0x5a4613875f144a 0x1e6c3978cfd1956 0x1ec43d785d50fda 0x25c44eb85a91732)))) (q (q (q (w 0xd5c4e8407380f2 0x22844a58457018e 0x226403989e500de 0x44017898b0b2e) (w 0x11c4d6806510e6 0x278c57b802513c6 0x1be008821e804b 0x3bc445f4073804a)) (q (w 0x2a4039802f131a 0x2b2400089d3008e 0x206012806510ea 0x1a9423a85b515f9) (w 0x21b42fa80331da6 0x2a4008806f0002 0xce023802500ca 0x28c2f284b700a5))) (q (q (w 0x21dc051c6451142 0xce04080650066 0x26144c081fd1275 0x441bf8d2e80cb) (w 0x12fc2e88684817b 0x31c0338ddb1076 0x12a46a340c980f2 0x3244a2813101c3)) (q (w 0x31c4a040c98b52 0x19405e80c9136a 0x4322802f01de 0xcc03980111da6) (w 0x20401280470152 0x3bc60389d480e7 0xbc03780a3131e 0xcc03980110002))))) (q (q (q (q (w 0x11c01280a90102 0x178c7c08314804b 0xce50787ee805f 0x4416f81090605) (w 0x4408980d4808f 0x206207872280e7 0x1c4114802b0885 0x21ca015c7ab0e9e)) (q (w 0x2b4a038c01114ba 0x4042968865097e 0x14411f801b09ae 0xdfc06c803b04b6) (w 0x124c25783db08ae 0x943228be107b2 0x862028c01103c2 0x1d1a051c01b011e))) (q (q (w 0x146008807100a2 0x81422b82ff04c5 0x214123824304f6 0x81c22b40c98022) (w 0x28c047829d0486 0x441ad80c90036 0x1bf401f801a811f 0x32600885f1036e)) (q (w 0x32a206ac0110e8d 0x941e840e58082 0x14dc29285ea81cf 0x1a6c1fd84530aee) (w 0x15345f085e11fee 0x34a438040e98022 0x1e445078a2d15fe 0xe742a7884b1236)))) (q (q (q (w 0x4407481e708a6 0x13f42b9852a81db 0x83422d85eb0b72 0x442a6809709c2) (w 0x1ac2d886f881e3 0x89416b870100c6 0x283c516875315fe 0xaf43c887951896)) (q (w 0x114c078884b1236 0x3a40e281e705f6 0x173c06489d103ea 0x18e00889e5073a) (w 0x3bcc3458e910fd9 0x7d445e806b8e0a 0x27440fa806a81e3 0x279403180e7117a))) (q (q (w 0x1441a680d51296 0x18c005874680c7 0x43407640638022 0x3244e881f513ca) (w 0x1ae00885cf0016 0xdbc22d82970bd5 0x6cc4bb809709c2 0x442a685cf0b62)) (q (w 0x10440fa806b117a 0x279406481e713a2 0x173c3a3800b01d2 0x3c44f2406b8022) (w 0x274204bc0110016 0x1ac06a809707a2 0x14401280631296 0x115a028c873135a)))))) (q (q (q (q (q (w 0x28c249808508e2 0x7841ad814117c2 0x9402a40638022 0x365c7bc405180a2) (w 0xd9c1aa88ed03ea 0x141459f83c31b92 0x1f6202ac815073a 0x168c4f2406b9a22)) (q (w 0x15204bc0110016 0x1cb45078a2d0f32 0x2ea40358dcf0e4a 0x26b202ac5d51102) (w 0x267409d89e3012e 0x146028894b004a 0x4ec4f1800b1359 0x27940088025133a))) (q (q (w 0x4437a886480d7 0x1d1c00c86a2812f 0x9423540198022 0x299c58d40c98022) (w 0x7d4073c7931606 0x21b443b8db107b6 0x30a417c836f0c1e 0x940bd800b0c8a)) (q (w 0x1bc3a380110002 0x32409d809d0032 0x1444b7801100a2 0x290c35440198022) (w 0x2a40fe84248193 0x1d344cf8c99015a 0x2a2056c011004a 0x2b6056813b1932)))) (q (q (q (w 0x2b44a68c9914a1 0x2b600c8051004a 0x2684219839d0ded 0x264420181f9000e) (w 0x1a6c185849111a6 0x183c0fa80c700f2 0xbe41c0807b17c2 0x267c0bd86a5017a)) (q (w 0x17d43a68a3d12fa 0x4401280010b9e 0x263c173888881d3 0x2c1b783810c1e) (w 0x26340bd864505f2 0x4409d80a9004a 0x1fb43ac802681db 0x4b455d805519d2))) (q (q (w 0x7d428d8c010246 0x1e409d89d313b6 0x9e008839d1a1e 0x1e6444a8a6d00a9) (w 0xdbc62483c301d6 0xe74013817b0702 0x4ec01280010bea 0x9e00880ed00f2)) (q (w 0xe043079085150d 0x279c0bd864505f2 0x156008815b004a 0x2c80380a5117d) (w 0x3b403c802700aa 0x1bc074813b0152 0x1e454340278022 0xe0403d860f18c2))))) (q (q (q (q (w 0x5ec352864505f2 0x9c49e893b129a 0x56c1a68025015a 0x6600880510032) (w 0xeea013c13b0151 0x44012886515f6 0x640128993133a 0x4452e806280a3)) (q (w 0xf4c26883d480ab 0x4400c805510d2 0x18e008830280ab 0xc12054c0110601) (w 0x4418340ad8022 0x3b6008810081d3 0x43a078c0110211 0x4408c40f38022))) (q (q (w 0x3de00882de81eb 0xb7207cc01105b5 0x441bf40fb8022 0x3fe008838081fb) (w 0xe22080c0111519 0x441c641038022 0x4260088afa820b 0x2bf2085c0110769)) (q (w 0x441db410f8022 0x46e00883f28233 0xffa077c01101dd 0x4420a41218022) (w 0x496008827a8247 0x112a093c0110879 0x4422b412b8022 0x4ce0088484825f)))) (q (q (q (w 0x122a09ac0110911 0x4425741398022 0x50e00881588283 0x16ba0a2c0110d79) (w 0x4426241598022 0x5a6008824e82bb 0x13b20bac0111631 0x4428841778022)) (q (w 0x60e008822082f3 0x14c20c3c0110a49 0x442a5418b8022 0x656008861c8327) (w 0x17120cbc0110c59 0x44240419b8022 0x68e008866e8343 0x1ae20d3c0110d6d))) (q (q (w 0x442b541a98022 0x6b600887328357 0x342069c01101a5 0x4400440d18022) (w 0x6c6008842c8013 0x10c2022c0110089 0x4406641bd8022 0x2460088090819b)) (q (w 0x10820dfc0110e69 0x440dc41c18022 0x29e00880a68373 0xcd20e5c0110665) (w 0x441a041cd8022 0x436008810c83a3 0x552089c0110225 0x440b841558022))))))))) (q (q (q (q (q (q (q (q (w 0x2fe00880be82e3 0x1ea0e9c01105f1 0x440f0407b8022 0x7660088a5c83ab) (w 0xa5a0eec01109b1 0x440ef41e18022 0x79e00884d283bf 0x76a0f4c011050d)) (q (w 0x4422241db8022 0x7be008845083db 0xee20f8c0110781 0x4416441f78022) (w 0x7ee008829c83f3 0xe1a0a3c011028d 0x441a141ff8022 0x81600883d48403))) (q (q (w 0xbaa0a9c01102a5 0x4412242078022 0x83e0088324841b 0x1262005c0110015) (w 0x4427d42118022 0x6d600881b48433 0x352008c01106d5 0x344131405580aa)) (q (w 0x2f415180f701da 0x26ec05084f307d2 0x102467d40d19852 0x1a3c1b7878d1936) (w 0xc5418783bf023e 0x2ee45078adb0f2e 0xaf403b822b0e9e 0x15244c5801d1096)))) (q (q (q (w 0x7d41ce80d11376 0x14409d80291852 0x15602a80d50032 0x21a40f28c4f10e5) (w 0x35400c802500aa 0x3460e88c6480ab 0x30a4005c00b13c9 0x21da07bc13b0052)) (q (w 0x6407b886908c6 0x15602a805101aa 0x26ea019c1f50065 0x15400c89b50002) (w 0x114333826281ef 0x2744022c025014e 0x191418e80bd189e 0x15402880d50276))) (q (q (w 0x2bc188405181ee 0x183c83e8a8680ab 0x5ec0e9807901fe 0x191464c806f1302) (w 0x26f4012899302b6 0x14400c89bb0032 0x2be05288b2814f 0x9a07bc98100f2)) (q (w 0x944c989bb014e 0x134410240a78032 0x5ee012899f09fe 0x11641e984d1017d) (w 0x29c62789e303aa 0x494151826283a7 0x49605e84f30142 0xcc096840d0679))))) (q (q (q (q (w 0x1c9c3928c0114ce 0x4944c587a300f2 0x275c4f1859120ee 0x238401281f5133a) (w 0xce1ce815b189e 0x278c32280bd0089 0x1ac627803313a2 0x14405381d3189e)) (q (w 0x1d3406380c28067 0xc74156800502f6 0x2642002c025141a 0xcc00240458162) (w 0x35a002c0a700a2 0x313c4a540338a8e 0x6600280191282 0x9400c8a511299))) (q (q (w 0x3ec1314005800a 0x218c0d8898a8033 0x1ae0c482d480a3 0x29e50680270559) (w 0xe3a058c4cb1359 0x3e44f1812f0406 0x140fb81e903aa 0x562061c00501de)) (q (w 0x15240f785cd19f6 0x65c0e5814b028e 0x2f4002851d01f2 0x14077899c817b) (w 0x3c0c45e40d7804a 0x44069839101b2 0x35c0cb81cb10c2 0x71a092c9bb000a)))) (q (q (q (w 0x1914158867f0cb2 0x161458f85b10746 0x16c41268aa0825b 0x4b46ef8898828f) (w 0x35c1d185b1028e 0x49443989bb117a 0x52e3588704825b 0x52c04a805902d1)) (q (w 0x51c65583c30572 0x1e44b883a305a2 0x30c09688bd1316 0x2744184851d0b76) (w 0x21cc4dd80050012 0x25606b89e3024a 0x254005c00b13c5 0x13cc05c80a0812b))) (q (q (w 0x326a004c0050012 0x23a4367836f0d5a 0x138c34086590746 0x191415882bd1096) (w 0x1cb43cc8725145a 0x21cc2c890770f46 0x1b2400480d7017a 0x3e7466b40a18186)) (q (w 0x7142c68c9b015a 0x2841df889706de 0x191407c80250746 0x1e643958bb91316) (w 0x164483b87a30e5a 0x2406b80bd10e6 0x22f406180050d92 0x26005809513c6)))))) (q (q (q (q (q (w 0x24002c0ef0009 0x941568a0c8013 0xe440bc40098012 0x1600280088017) (w 0x2aa004c36f0151 0x6cc10a829f04a2 0x961e2808700be 0x9541b081eb0371)) (q (w 0x17e0028187031e 0x53421584b90049 0x62c267805f0036 0x2fa012c2190226) (w 0x1c0dd405f89aa 0x16040298025080a 0x1e002811309ea 0x21e25f80c51295))) (q (q (w 0x2561588b711295 0x3ec04a87c702b1 0x21c05f80ad0d32 0x47c45e86c912be) (w 0x94202803d000e 0x48c0ec858100a6 0x1430884f50226 0x19b426a867a810f)) (q (w 0x61409786c50366 0x101404881fb012b 0x14c08984f5013e 0x24404a409f800a) (w 0x940a684050382 0x1604029809f000e 0x1e00284f50226 0x21a012c59701a9)))) (q (q (q (w 0x37c44c40878a86 0x167c0ec86c912be 0x22f402984290ada 0x9406a808713a2) (w 0x17440d9402590e6 0x1b140c284ad0d02 0x704048856d01fa 0x229406586650852)) (q (w 0x3542cb8053000e 0x21cc27a81130a86 0x26744dd809d004a 0x1c2d1894a800f) (w 0x3d400d40079376 0x77c031402581e2 0x3c4069408781ea 0x54c0438c790036))) (q (q (w 0x1cc439817503d2 0x1b2400380f9133a 0x34a003c9ad000a 0x21c00d80f102a2) (w 0x1ce07c81e902a6 0x5fa003c0071375 0x17ac386409183b2 0x2640c080ed01e6)) (q (w 0x1c7204ac0050a9a 0x28c1238141022a 0x52422980f303be 0x76404c8095029a) (w 0x27ec7c540958a9a 0x25dc57f81690efe 0x2b204fc1f50cba 0x363c0c687b50d3a))))) (q (q (q (q (w 0x27c4e881b7007e 0x29fc38086590d0e 0x275c364863b022e 0x22f42d8839d138e) (w 0x1408681911376 0xd3c08f854e807f 0x246c65582b91096 0xfc41a879b1542)) (q (w 0x22f44eb80d501fe 0x252c439810d0322 0xfe2818873012a 0x175c5508d7b0bf1) (w 0x29b43c883e7101a 0x283c3ae876513f6 0x2e2c1bc877f0f0a 0x197432d897715fe))) (q (q (w 0x5f204fc5b103ea 0x26c38682bd0386 0x108c42581b3031a 0x27c4e8808b036e) (w 0x29fc38086590d0e 0xd3456f863b022e 0x252c1ce89c713ae 0x16c428180950a9a)) (q (w 0x1444c89bb117a 0x27442f68b248137 0x212c3af808b00aa 0x246c6558cfd06e6) (w 0x1e6c5e489fb0786 0x226404d8835105e 0x275c1a688bd007e 0x2544a5839d138e)))) (q (q (q (w 0xfe002850310e6 0x5a415c827303e5 0x7d432e89771a6e 0x1562d8839d055e) (w 0x1c143f186892031 0x144e3808b9de6 0x41bc3ae4095917a 0x17545c586890fc6)) (q (w 0xe7468789771696 0x41bc5e4819c8137 0x1046e787ed0fc6 0x32a45c580e68083) (w 0x146c32e809b0082 0xf841ce82af03ea 0xfc04a898a8083 0x26ea01fc9bb000e))) (q (q (w 0xfe01f894b0b46 0x3a41b281db04c5 0x7ec00d80ed030e 0x41463881ea812b) (w 0x7bc069812f01e6 0x35400281cb0022 0x6a408c801a8137 0x54c6568094813f)) (q (w 0x21cc0f780110396 0x53c364809a8023 0x4636488730022 0x54c0f4809f13c5) (w 0x349c6948dde812b 0x440ba80951132 0x14003803f1376 0x77c0744007935a))))))) (q (q (q (q (q (q (w 0x460d6801b01ea 0xfe1f58b691649 0x9204ac06f000d 0x35204dc32b0412) (w 0x27e04a800502ea 0x2c4400340a18b2e 0x5d461488628147 0x25400380a30157)) (q (w 0x81c16240a3800a 0x39205cc54101f2 0x1e145078a6d0f22 0x14c72b811f062a) (w 0x21b4428839d03ea 0x5d41a6810f10de 0x150427a8001039a 0x27c35380051852))) (q (q (w 0x1c2a080950142 0xeac18a409f8146 0x14d4299811f0812 0x326400340a183ea) (w 0x2f60a781a08147 0x1c04a80a30155 0x15442940a3800a 0x644002886f10d6)) (q (w 0x2540ba800110da 0x214202ac005000e 0x21bc43680550082 0xd3442e810910d6) (w 0x40e681d102ea 0x28c04f8095000e 0x30a400340ab800a 0x3640e282708187)))) (q (q (q (w 0x35407f8103020a 0x21ac436805510ba 0x1c000817510ca 0x28c05580c3012a) (w 0x85a02ac005013e 0x6f40d081351992 0x10442e808b079e 0x21ac437886d10a2)) (q (w 0x1b240ba885f10ca 0x2ac02a8c29000a 0x1c04a80010146 0x165c5644041813e) (w 0x3da02ac0070082 0x2504045c1f51932 0x1c00089b5039a 0x25402080c310d2))) (q (q (w 0x404589b4813f 0x1040618869000e 0x364674408b812a 0x1e41f089bd0206) (w 0x22c4a08cdb1302 0x264c0618869013e 0x25400389b300aa 0x13a202ac0050082)) (q (w 0x336c4c9898120fa 0x25040e6800f0172 0x15406188690116 0x1c02089b3012a) (w 0x7d462b4007800a 0x268c0ba8866801f 0x1404a80070052 0xa600289c6800f))))) (q (q (q (q (w 0x32020c461000d 0x3ec0d540558e06 0x24c100812f04c6 0x80400c81768117) (w 0x4bc00840198126 0x460f482030412 0xcac1c8811f14d1 0x3e40f48011064e)) (q (w 0x14744f1894b055a 0x4603780070082 0x84c056825103d5 0x1a745958aa3017e) (w 0x2e2420f81e3099e 0x1a020c00500a6 0x47c52b409384c2 0x64c1b1809589ce))) (q (q (w 0x48404a8180813f 0x212c02f8052812b 0x14e4c581f900ce 0x47c0b9822d1699) (w 0x27440ca8c93117a 0x27c4c5809500a6 0x7ac01e80350062 0x7e40df8127025e)) (q (w 0x24c4a580f90396 0x16a406a88730202 0x14003813b0022 0xae41bc896a8063) (w 0xdcc31e40358b52 0xd42d48b6f038e 0x27b44eb810680a7 0x44018800713c6)))) (q (q (q (w 0xc6003813b133a 0x7aa02fc199160d 0x310c4314067824e 0x10dc22e80388127) (w 0xe442398b588073 0x43c42e80f916a6 0x310c435886d0b6a 0x1c2d480390126)) (q (w 0x1401880010022 0x4c407080648073 0x19600385a90612 0x263404acef103b9) (w 0x27e00089d3129a 0x309c1be8f4100a5 0x2e643d7803500b2 0x251c4a2888300f2))) (q (q (w 0xd62d4834d1276 0x684093815703d5 0x56c28e86c90236 0x14e00281cd01f2) (w 0xd402985150d45 0x19404f80010b2e 0x4400380391622 0x24f201ac0310002)) (q (w 0x1d3404b80ef03fa 0x24f201cc51d004e 0xc178806d018e 0x1474013874d0072) (w 0xd40188011000e 0xc634f84048023 0xd60088563000d 0xe600884f1000d)))))) (q (q (q (q (q (w 0x14e07c809b0341 0x22cc06c800911d1 0x1c94029811f02c6 0xc344c080390f22) (w 0x1c28e84750d92 0x3e40088001136a 0xa6c4c04009839a 0x25040e680090f0e)) (q (w 0x26ec00089b5006a 0x44003851d08ea 0x1e008800705c6 0x16242a284df00f9) (w 0x17041e94009800a 0x269462789c68023 0xf4a01ac005000e 0x72c05e80cd11ee))) (q (q (w 0x12a01cc0070d92 0x1ec4a1886b018e 0x31bc4e081cd03a2 0x147401488170002) (w 0x1c2e789c9006a 0x2d400d4035800a 0x16340fd81e1001a 0x1062025c57d03b2)) (q (w 0x13446e940538afa 0x16609783d30d8a 0x12e025812f04b6 0x5bc1a9803d00c5) (w 0x231c522845302d6 0x15f41e984b5009a 0x30a42a48313086e 0x30a42a483130bbe)))) (q (q (q (w 0x5c40b58538809b 0x1c3c10e81c50812 0xf4c029805713a2 0x4461485490b1a) (w 0x1344c583e100ee 0x744ce884b057a 0x252c00385891852 0x35402580d10072)) (q (w 0x162008c035000e 0x1a00ec12f0586 0x2740088873189e 0x13d40ae8d4a8023) (w 0x82c69d4039800a 0x13f40a888c90336 0x54c0ff81830036 0x12e00280f903d2))) (q (q (w 0x1362e785910645 0x299c50784a11371 0x41dc0b187270e4a 0x4a42c4899d009a) (w 0xcc004898b02b6 0xcc45e85cf0646 0x60c6318538809b 0x4740aa85b90152)) (q (w 0x15142be81650b1a 0x173c1918c4f0b22 0x4bc161811080a7 0xc4c2c881af00a6) (w 0xc24627854511c2 0x14e00385cf0646 0x1bc4512806b1b91 0x73c159841301b6))))) (q (q (q (q (w 0xe0c62d8d2b02be 0x1e145dc88010e5a 0x7d403c877f0f06 0x26644be888b17fe) (w 0xe74184834d0e9a 0x3c7dc40578252 0x2264444800100f2 0x14a2007c0070b9e)) (q (w 0xfc0eb83110572 0x299c4fd8a0f0f32 0x58c39387250e5a 0x162402b800f01d6) (w 0x1342c8812900a6 0x56c2e78323073a 0x22f2007c005000e 0x41dc274403f989e))) (q (q (w 0xfa026c15b1316 0x1c0088035001e 0x41dc1f08b72801f 0x4bc07f899d026a) (w 0x252c02581e900e6 0xd401980091316 0x1c2e7832302b6 0xce51983d28013)) (q (w 0x115401e803b0159 0x15f426f858d0b72 0x31e4046801d0a8a 0xc4c2c881af0066) (w 0x173c1918c4f0a8a 0x76627894b01f2 0x313c01a804d1339 0x173c19185910b12)))) (q (q (q (w 0x1c0ad801d0012 0xc8c18e8011001e 0xad2004c0070b9e 0x1fc003400f95e6) (w 0x18a008c0090a3a 0x4200ec00500ce 0x3b4c008403380de 0x4ec0844035800e)) (q (w 0x1c008800918fa 0x140718a508077 0xec028805d007b 0x2428e8007006a) (w 0x360c625403b8022 0x7d41908131073a 0x147402e878b14a2 0xec01980010012))) (q (q (w 0x4400384df006a 0x17401e80028067 0x147400380350066 0xbc2001c0110012) (w 0x7346378c7d0276 0xc008851d000e 0x15403440038012 0x154426f857b0b0e)) (q (w 0x1ec0384007800a 0x2740cf89e48013 0x9642ff40118006 0x2642ac81850366) (w 0x165c4dd85ab00c2 0x279445e8049027a 0x21cc4a581d90202 0x35401480110a3a)))))))) (q (q (q (q (q (w 0xc2014c0030a06 0x140ec81ab03f6 0x340d180ce8063 0x83c42781f10db2) (w 0x18442f980338422 0xc002803593ca 0x354014899d014e 0x26b401a89e28053)) (q (w 0x1b0a01ac0050006 0x1244dd403b8736 0xf628e88bd0076 0xa201fc03b1179) (w 0x278c01a894b007a 0x6c0a28bc08053 0x3e41d980128037 0x9400d401383d2))) (q (q (w 0x76c11e81048037 0xcac193804f0752 0x21c0bb801b0412 0x6e00981e901f2) (w 0x26b44f1812f0095 0xc01489e50026 0x279400d899d0276 0xc30885f30052)) (q (w 0x2e242c14013800a 0x6404480470462 0x8444f140198006 0x4c4e8801b8cc6) (w 0xa600189ad13ca 0x3b640a1812b1b45 0x2440a2808b18ee 0x6404c8559002a)))) (q (q (q (w 0x21cc089800913ca 0x367c6d540158006 0x23c04282310472 0x544f186630116) (w 0x147400989d113ca 0x21cc00480290b9e 0x29c3a640158006 0xa428e8013002a)) (q (w 0x564a58029007e 0x1c36e81610061 0x44c5678663002e 0x44c0a2857b0aaa) (w 0x279400488730b16 0x26ec014801313a2 0x1f32003c003002a 0x2dc1588259034a))) (q (q (w 0x5c10688bd0d06 0x27444a586630542 0x26ec01489e50026 0xc003815b002a) (w 0x2604c8f26800f 0x167c00487d11315 0x22f41fa813d1c7e 0x198c150801713de)) (q (w 0x252c4f289d1138e 0x4c3a680151376 0xa428e8007055a 0x26001800510e6) (w 0x1b6c255859f006d 0x5c6928b8307ea 0x27944e886630542 0x147415680151376))))) (q (q (q (q (w 0x4c003894b0012 0x1e00180050052 0x1c4f281b513a1 0x1e03780030026) (w 0x15442f38d2d085d 0x4e62189e48013 0x5600188771342 0x31aa00bc51d0021)) (q (w 0x22f466e878514da 0x5c4dd81f5135a 0x10200bc00701aa 0x290c06e89d10226) (w 0x1c06a801710e6 0x665888092802f 0x5e00c80171295 0x21944be81091821))) (q (q (w 0x5e00b8019933a 0x6ca014c55900bd 0x262c09c802900ea 0x72c0fc801d1486) (w 0x6400b80f90226 0x32200ec873000e 0x5e00b801d039a 0x4e001801310ed)) (q (w 0x161c006858917f5 0x4c00b800d8af6 0x279200bc019000a 0x5d200cc0030e0e) (w 0xfa00ec007000a 0x252c00b801d1622 0x2c444dd401d9622 0x69c4f1401d803a)))) (q (q (w 0x7600e80191622 0x1c0ba803b1159 0x260400b893b000a 0x744c580ef003a) (w 0xa60b289ac803b 0x1fac21786690db5 0xc65888587028a 0x20c3928cd30e25)) (q (w 0xc406c8025208a 0x252c45e81af0736 0x106c470858b0052 0x6400b815b1622) (w 0xa6003801d0aa2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,2040039),(1,127),(2,229),(3,40),(4,614086269422120245929358459015),(5,136901479686207),(6,140203035205845),(7,49183586029543711615547810781667065860),(8,1139547059461472280),(9,17047396376),(10,17046339608),(11,5637734424),(12,17047396424),(13,140204377432279),(14,123159597187144),(15,139649050722388),(16,876646),(17,1144051208979202144),(18,14295408774),(19,16711860309),(20,959377233763008584),(21,15200445917995127324677),(22,1121515609998917704),(23,8377402761072106501554490648748054),(25,140204712935639),(28,67103352950442793018769560),(29,436896996301987865),(31,1116946039740751897),(33,123709285892120),(34,529902417261743879431704092697),(45,3800466176181677580310),(64,3800421132487614603286),(74,55312156713545466420469785),(78,14362001432),(80,4503229787095153019116964209418281),(82,247718872306884616),(86,103366039732372),(87,8264573720825226797064),(88,14362132566),(89,140203706269907),(93,65803438684177150741179631945483042839),(96,1121512861085384728),(99,3800421132487614603289),(106,2064408),(119,2039991),(124,1499315),(133,136901815623844),(141,136901479923860),(153,1148557005885472951),(157,712789),(182,11474370266437979136041),(186,1026874047126118425),(211,140204713115831),(223,117110270623897),(229,12416639129),(230,16711622839),(243,136904298897591),(246,16711876761),(252,117110606323865),(376,9187442435589269807188),(401,2064480),(422,1491011),(435,122112945239815046927032358),(525,1148541614333436064),(535,136354543083726),(543,77077507502624395243356350),(600,108202661339699891323461673),(659,123709353951304),(696,628943060570866151695617171481),(739,140202632208556),(750,53332152868895),(759,15302434965),(761,15436906723),(888,1823994134176776196),(928,13134536697924534214661),(934,14227914836),(940,3547433),(1013,1148554259522642124),(1031,255046177048793809618980880415),(1091,1396163716932059167),(1229,139653077254228),(1268,12618036868861838114889),(1277,3416421),(1287,3383607),(1318,28412966823205623187103769),(1359,8486511133003174191143),(1370,421967749342211455522458759613479662010372),(1380,16913473632),(1389,3383655),(1450,3514711),(1483,3514697),(1500,3481897),(1508,3547447),(1548,1396146123605008409),(1556,16711868569),(1569,16711852185),(1572,279256163923689480),(1575,16711950551),(1586,136904298913976),(1612,16711868617),(1666,14647106643980540108804),(1823,140204511650014),(1897,16711950549),(1947,1261055726500126728),(1949,1121515609998917656),(2127,100061396803607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2751765 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x1a0414082850159 0x171c21782c70cd2 0x79c07c85870fd6 0x142f7403189be) (w 0xc401280830012 0x56c20d858b035e 0x6401481e7002e 0x149c00e4009803a)) (q (w 0xec45740098012 0x1574016893d1326 0x26744be86a301de 0x2792004c0170012) (w 0x4c0ba85710002 0xc4a789bf086e 0x3122009c005000e 0xdbc06c80250016))) (q (q (w 0x1e44f2810b0236 0x1c00181bf10ee 0xc004801f0026 0x177400880d48017) (w 0x310c4dd894b117a 0x27401980d48023 0x17cc43681f5101e 0x217442988730002)) (q (w 0x1c008886b10d2 0x460058009000a 0x72c0fc813301a9 0x4c07788728027) (w 0x252a008c00b0022 0x140038175007e 0xec06388b68027 0x5e002800702ea)))) (q (q (q (w 0x26ec0578001153d 0x16c4a240199282 0x427c0008017114e 0x1400481750026) (w 0x2403c8019000e 0x274a009c0070022 0x1c0028175012a 0x69a00bc9e30002)) (q (w 0x2b244dd401981de 0x440098019002e 0xc3a005c00b0012 0x89c34881c9156a) (w 0x1bc405d836713d2 0x2e5c5aa802b1a0a 0x200c56d8bc90eb2 0x103c09b813f100a))) (q (q (w 0x7b479d80810962 0x25544cc899d10ca 0x1c3a681f5132a 0x31c0ba4011800a) (w 0x1d340088005000e 0xbc428e81748023 0x264c008893d0182 0x2421b800b133a)) (q (w 0x32005c007000a 0x2c00a8043000a 0x1a541c8802e801b 0x463318e3f0dc2) (w 0x4e001899b0015 0x5629e85c30071 0x1c0fa80790149 0x5449f80b11162))))) (q (q (q (q (w 0x4200ac43702b6 0x2934392859f141e 0x1e44e888bd02ce 0x4600380c70262) (w 0x221c3478741001d 0x1cac4fd8a0f1772 0x29479b87270e4a 0x4400088b71382)) (q (w 0x1c063802100f2 0x3b4c4a5400f800a 0x3e1a68015001e 0x2cc60c865902d9) (w 0x10fc1c880a1115e 0x17b40fa85470b86 0x265449e80450002 0x10dc007899d0e9a))) (q (q (w 0x2c009800d0012 0xc8a006c005000e 0x3e00585cf0b12 0x267417881cd18c9) (w 0x2421b800d001e 0xc4f240098016 0x17cc01989e28017 0x2c00d80050016)) (q (w 0x2e004813b135a 0x14740ba8c2910ed 0x8c00280070006 0x218a001c00b0006) (w 0x14003898102ea 0x25040fa80ae801b 0x3540ba8079136a 0x3264614800d0002)))) (q (w 0x3bc00280070a3a 0x2c00085f30066 0x2c62780050006 0x4800b004e) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h62 h64 h79 h110 h116 h120 h122 h123 h128 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,Z962,Z1758,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z172,Z3944,Z172,Z172⟩,(R u85 Z1109 85),(R u37 Z1909 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z488,Z4020,Z488,Z488⟩,(R Z1337 u122 122),Z2112,Z3339⟩,⟨⟨Z615,Z4105,Z615,Z615⟩,Z1533,(R u110 Z2361 110),Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,Z1798,Z2636⟩,⟨⟨Z262,(R Z3962 u79 79),Z262,Z262⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,Z1378,(R (R Z2191 u44 44) u59 59),Z3427⟩,⟨⟨(R Z747 u16 16),Z4123,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u32 Z1562 32),Z2383,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3907,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1038 u116 116),(R Z1840 u44 44),Z2753⟩,⟨⟨Z402,(R Z3980 u79 79),Z402,Z402⟩,(R u120 Z1215 120),Z2016,Z3155⟩,⟨⟨Z533,Z4056,Z533,Z533⟩,Z1436,Z2252,Z3465⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4141,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2413,Z3672⟩⟩,⟨⟨⟨Z141,Z3927,Z141,Z141⟩,(R u85 Z1073 85),(R u37 Z1879 37),(R Z2830 u56 56)⟩,⟨⟨Z465,Z3999,Z465,Z465⟩,(R u121 Z1274 121),(R u120 Z2056 120),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4087,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u85 Z1481 85),Z2268,Z3522⟩,⟨⟨Z924,Z4161,Z924,Z924⟩,Z1726,Z2466,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,Z1765,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z177,Z3949,Z177,Z177⟩,(R u21 Z1130 21),(R Z1931 u46 46),(R u57 Z2924 57)⟩,⟨⟨Z495,Z4024,Z495,Z495⟩,Z1341,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3372⟩,⟨⟨Z621,Z4109,Z621,Z621⟩,Z1545,(R u110 Z2367 110),Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1013 u28 28) u52 52),Z1808,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z289,(R Z3967 u79 79),Z289,Z289⟩,(R u85 Z1168 85),(R u37 Z1974 37),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z518,Z4042,Z518,Z518⟩,(R Z1390 u123 123),(R Z2196 u59 59),Z3434⟩,⟨⟨Z816,Z4127,Z816,Z816⟩,Z1570,Z2388,Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3913,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),Z1845,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z411 1),Z3984,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1227 120),Z2029,Z3211⟩,⟨⟨Z542,Z4060,Z542,Z542⟩,(R Z1445 u96 96),Z2256,Z3500⟩,⟨⟨Z896,(R Z4146 u62 62),Z896,Z896⟩,Z1659,Z2425,Z3710⟩⟩,⟨⟨⟨Z151,Z3931,Z151,Z151⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R u120 Z2840 120)⟩,⟨⟨Z471,Z4003,Z471,Z471⟩,(R Z1309 u28 28),(R u57 Z2067 57),Z3319⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4091,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u85 Z1490 85),Z2276,Z3545⟩,⟨Z930,Z1730,(R Z2486 u128 128),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,Z1774,Z2594⟩,⟨⟨Z182,Z3953,Z182,Z182⟩,(R u21 Z1140 21),(R u110 (R u101 Z1936 101) 110),(R u57 Z2928 57)⟩,⟨⟨Z500,Z4028,Z500,Z500⟩,(R (R Z1364 u28 28) u59 59),(R u110 Z2144 110),Z3385⟩,⟨⟨Z671,Z4114,Z671,Z671⟩,Z1553,(R u110 Z2371 110),Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z1813,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z323 u5 5),(R Z3971 u79 79),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1182,(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨⟨Z522,(R Z4047 u60 60),Z522,Z522⟩,Z1422,Z2205,Z3445⟩,⟨⟨(R (R Z826 u79 79) u96 96),Z4132,(R (R Z826 u79 79) u96 96),(R (R Z826 u79 79) u96 96)⟩,Z1592,Z2392,Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),Z1855,Z2796⟩,⟨⟨(R u65 Z441 65),Z3991,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),(R u120 Z2045 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z554,Z4079,Z554,Z554⟩,(R u21 Z1452 21),Z2260,Z3509⟩,⟨⟨Z901,(R Z4151 u60 60),Z901,Z901⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3716⟩⟩,⟨⟨⟨Z157,Z3935,Z157,Z157⟩,(R u21 Z1083 21),(R u101 Z1895 101),Z2850⟩,⟨⟨Z475,(R Z4011 u60 60),Z475,Z475⟩,(R Z1313 u58 58),(R u57 Z2080 57),Z3325⟩,⟨⟨Z597,(R Z4097 u60 60),Z597,Z597⟩,(R u32 Z1501 32),(R u110 (R u101 Z2310 101) 110),Z3563⟩,⟨Z943,Z1737,(R u121 Z2516 121),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z988,Z1788,(R Z2617 u52 52)⟩,⟨⟨Z187,(R Z3958 u60 60),Z187,Z187⟩,(R u21 Z1144 21),(R u37 Z1959 37),(R u121 Z2941 121)⟩,⟨⟨Z505,Z4033,Z505,Z505⟩,Z1368,(R u110 Z2161 110),Z3410⟩,⟨⟨(R u110 Z713 110),Z4118,(R u110 Z713 110),(R u110 Z713 110)⟩,(R u32 Z1558 32),(R u110 Z2375 110),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3901,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,Z1822,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z359,(R Z3975 u79 79),Z359,Z359⟩,(R u32 Z1193 32),(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨⟨Z529,Z4052,Z529,Z529⟩,Z1429,(R Z2221 u123 123),Z3454⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4136,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R (R Z1603 u79 79) u96 96),Z2400,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3922,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R Z1868 u116 116),Z2806⟩,⟨⟨Z459,Z3995,Z459,Z459⟩,Z1256,(R u120 Z2049 120),Z3257⟩,⟨⟨(R Z564 u79 79),Z4083,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u21 Z1462 21),Z2264,Z3515⟩,⟨⟨Z908,(R Z4157 u60 60),Z908,Z908⟩,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3722⟩⟩,⟨⟨⟨Z161,(R Z3940 u79 79),Z161,Z161⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2895 120)⟩,⟨⟨Z479,Z4015,Z479,Z479⟩,Z1325,(R u121 Z2100 121),Z3333⟩,⟨⟨Z611,Z4101,Z611,Z611⟩,(R u32 Z1514 32),(R u101 Z2320 101),Z3569⟩,⟨Z954,Z1753,(R (R Z2562 u52 52) u58 58),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,Z1760,Z2577⟩,⟨⟨Z174,Z3945,Z174,Z174⟩,(R u85 Z1110 85),(R u37 Z1911 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z489,Z4021,Z489,Z489⟩,(R Z1338 u122 122),Z2117,Z3341⟩,⟨⟨Z616,Z4106,Z616,Z616⟩,Z1536,(R u110 Z2362 110),Z3577⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,Z1799,Z2639⟩,⟨⟨(R Z270 u5 5),(R Z3963 u79 79),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1159 85),(R u37 Z1970 37),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,Z1379,(R (R Z2193 u44 44) u59 59),Z3430⟩,⟨⟨(R Z748 u16 16),Z4124,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u32 Z1563 32),Z2385,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3908,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1039 u116 116),(R (R Z1842 u44 44) u52 52),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z404,Z3981,Z404,Z404⟩,(R u120 Z1218 120),Z2022,(R u110 Z3194 110)⟩,⟨⟨Z534,Z4057,Z534,Z534⟩,Z1440,Z2253,Z3467⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4142,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2414,Z3696⟩⟩,⟨⟨⟨Z147,Z3928,Z147,Z147⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1880 37),(R u120 Z2837 120)⟩,⟨⟨Z466,Z4000,Z466,Z466⟩,(R u121 Z1277 121),(R u120 Z2057 120),(R Z3263 u123 123)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4088,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u85 Z1482 85),Z2269,Z3524⟩,⟨⟨Z925,(R (R Z4165 u60 60) u62 62),Z925,Z925⟩,Z1727,(R u110 Z2472 110),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,Z971,Z1770,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z178,Z3950,Z178,Z178⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨⟨Z496,Z4025,Z496,Z496⟩,Z1355,(R (R Z2141 u44 44) u58 58),Z3375⟩,⟨⟨Z622,(R Z4111 u60 60),Z622,Z622⟩,Z1546,(R u110 Z2368 110),Z3601⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1014 u28 28) u52 52),Z1809,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z298 u69 69),(R Z3968 u79 79),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),(R u101 Z1985 101),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,(R Z1391 u123 123),Z2198,Z3436⟩,⟨⟨Z818,Z4128,Z818,Z818⟩,Z1571,Z2389,Z3652⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3915 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),Z1846,(R u120 Z2793 120)⟩,⟨⟨(R u1 Z421 1),Z3985,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1229 u96 96),(R Z2034 u56 56),Z3231⟩,⟨⟨Z546,(R Z4062 u60 60),Z546,Z546⟩,(R Z1446 u96 96),Z2257,Z3501⟩,⟨⟨Z897,Z4147,Z897,Z897⟩,(R u37 (R u1 Z1666 1) 37),(R Z2430 u79 79),Z3712⟩⟩,⟨⟨⟨Z153,Z3932,Z153,Z153⟩,(R u21 Z1079 21),(R u101 Z1891 101),(R u120 Z2841 120)⟩,⟨⟨Z472,Z4004,Z472,Z472⟩,(R (R Z1310 u28 28) u58 58),(R u57 Z2070 57),Z3321⟩,⟨⟨Z592,Z4092,Z592,Z592⟩,(R u85 Z1493 85),(R Z2299 u46 46),Z3546⟩,⟨Z932,Z1732,Z2488,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,Z1775,Z2613⟩,⟨⟨Z183,Z3954,Z183,Z183⟩,(R u21 Z1141 21),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z501,Z4029,Z501,Z501⟩,(R (R Z1365 u28 28) u59 59),(R u110 Z2154 110),Z3388⟩,⟨⟨Z677,Z4115,Z677,Z677⟩,(R u32 Z1554 32),(R u110 Z2372 110),Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1020,Z1814,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z333,(R Z3972 u79 79),Z333,Z333⟩,(R u32 Z1187 32),(R u101 Z1996 101),(R u57 Z3124 57)⟩,⟨⟨Z524,(R Z4048 u62 62),Z524,Z524⟩,Z1423,(R Z2217 u123 123),Z3446⟩,⟨⟨(R (R Z827 u79 79) u96 96),Z4133,(R (R Z827 u79 79) u96 96),(R (R Z827 u79 79) u96 96)⟩,Z1597,Z2394,Z3658⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3919 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1061 85),(R Z1865 u116 116),Z2797⟩,⟨⟨(R u65 Z447 65),Z3992,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1245 57),Z2046,(R Z3235 u64 64)⟩,⟨⟨Z558,Z4080,Z558,Z558⟩,(R u21 Z1455 21),Z2261,Z3510⟩,⟨⟨Z903,(R Z4152 u62 62),Z903,Z903⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3718⟩⟩,⟨⟨⟨Z158,(R Z3937 u60 60),Z158,Z158⟩,(R u21 Z1085 21),(R u101 Z1896 101),Z2851⟩,⟨⟨Z476,(R Z4012 u60 60),Z476,Z476⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2083 57),Z3327⟩,⟨⟨Z598,(R Z4098 u60 60),Z598,Z598⟩,(R u32 Z1503 32),(R u110 (R u101 Z2311 101) 110),Z3564⟩,⟨Z944,Z1749,Z2537,Z3776⟩⟩⟩,⟨⟨⟨⟨Z35,Z3833,Z35,Z35⟩,Z989,Z1791,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z188,(R Z3959 u62 62),Z188,Z188⟩,(R u21 Z1145 21),(R u37 Z1960 37),(R u121 Z2942 121)⟩,⟨⟨Z506,Z4034,Z506,Z506⟩,Z1369,(R Z2167 u122 122),Z3412⟩,⟨⟨Z736,Z4119,Z736,Z736⟩,(R u32 Z1559 32),(R u110 Z2377 110),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1029,Z1825,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z378 u16 16),(R Z3976 u79 79),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1194,(R u101 Z2000 101),(R u121 Z3143 121)⟩,⟨⟨Z530,Z4053,Z530,Z530⟩,Z1430,(R Z2222 u123 123),Z3456⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4138 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R Z1604 u79 79) u96 96),Z2401,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R Z1869 u116 116),Z2823⟩,⟨⟨Z460,Z3996,Z460,Z460⟩,(R u121 Z1265 121),(R u120 Z2051 120),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,Z1470,Z2265,Z3517⟩,⟨⟨Z920,(R Z4158 u62 62),Z920,Z920⟩,Z1712,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3724⟩⟩,⟨⟨⟨Z162,Z3941,Z162,Z162⟩,(R u85 Z1106 85),Z1905,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z480,Z4016,Z480,Z480⟩,Z1328,(R u121 Z2102 121),Z3334⟩,⟨⟨Z612,Z4102,Z612,Z612⟩,Z1517,(R u110 Z2356 110),Z3570⟩,⟨Z956,Z1754,(R (R Z2563 u52 52) u58 58),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,Z1761,Z2586⟩,⟨⟨Z175,Z3947,Z175,Z175⟩,(R u85 Z1111 85),(R u37 Z1912 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z491,Z4022,Z491,Z491⟩,(R Z1339 u122 122),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3351⟩,⟨⟨Z617,Z4107,Z617,Z617⟩,Z1543,(R u110 Z2365 110),Z3578⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1010 u28 28),Z1800,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z271 u5 5),(R Z3964 u79 79),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1166 85),(R u37 Z1971 37),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z516,Z4040,Z516,Z516⟩,Z1384,(R (R Z2194 u44 44) u59 59),Z3432⟩,⟨⟨(R Z749 u16 16),Z4125,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1566,Z2386,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3909,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1040 u116 116),(R (R Z1843 u44 44) u52 52),(R u120 Z2790 120)⟩,⟨⟨Z405,Z3982,Z405,Z405⟩,(R u120 Z1221 120),Z2024,(R u110 Z3204 110)⟩,⟨⟨Z538,Z4058,Z538,Z538⟩,(R Z1441 u96 96),Z2254,Z3488⟩,⟨⟨Z883,Z4143,Z883,Z883⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2416,Z3707⟩⟩,⟨⟨⟨Z149,Z3929,Z149,Z149⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R u120 Z2838 120)⟩,⟨⟨Z469,Z4001,Z469,Z469⟩,Z1288,Z2059,Z3317⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4089,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1487 85),Z2270,Z3525⟩,⟨⟨Z927,(R Z4166 u60 60),Z927,Z927⟩,Z1728,(R u110 Z2474 110),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,Z1771,(R Z2592 u122 122)⟩,⟨⟨Z180,Z3951,Z180,Z180⟩,(R u21 Z1132 21),(R u110 (R u101 Z1933 101) 110),(R u57 Z2926 57)⟩,⟨⟨Z497,Z4026,Z497,Z497⟩,Z1358,(R (R Z2142 u46 46) u58 58),Z3380⟩,⟨⟨(R Z643 u5 5),(R Z4112 u62 62),(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1547 u96 96),(R u110 Z2369 110),Z3602⟩⟩,⟨⟨⟨Z61,Z3881,Z61,Z61⟩,(R (R Z1015 u28 28) u52 52),Z1810,(R Z2646 u123 123)⟩,⟨⟨Z300,(R Z3969 u79 79),Z300,Z300⟩,(R u85 Z1170 85),(R u101 Z1986 101),Z3105⟩,⟨⟨Z520,Z4044,Z520,Z520⟩,(R Z1392 u123 123),Z2201,Z3437⟩,⟨⟨Z821,(R Z4130 u60 60),Z821,Z821⟩,Z1572,Z2390,Z3653⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3916 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),Z1849,(R u120 Z2794 120)⟩,⟨⟨Z429,Z3986,Z429,Z429⟩,Z1235,Z2042,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z547,(R Z4063 u62 62),Z547,Z547⟩,Z1447,Z2258,Z3505⟩,⟨⟨Z898,Z4148,Z898,Z898⟩,(R u37 (R u1 Z1672 1) 37),(R Z2432 u79 79),Z3713⟩⟩,⟨⟨⟨Z155,Z3933,Z155,Z155⟩,(R u21 Z1080 21),(R u101 Z1892 101),(R u120 Z2842 120)⟩,⟨⟨Z473,Z4007,Z473,Z473⟩,(R (R Z1311 u28 28) u58 58),(R u57 Z2074 57),Z3322⟩,⟨⟨Z595,Z4093,Z595,Z595⟩,Z1496,(R u110 (R u101 Z2304 101) 110),Z3547⟩,⟨Z936,Z1734,(R u57 Z2490 57),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,Z984,Z1782,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z184,Z3955,Z184,Z184⟩,(R u21 Z1142 21),(R u110 (R u101 Z1939 101) 110),(R u121 Z2939 121)⟩,⟨⟨Z502,(R Z4031 u60 60),Z502,Z502⟩,(R (R Z1366 u28 28) u59 59),(R u110 Z2156 110),Z3393⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4116,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R u32 Z1556 32),(R u110 Z2373 110),Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1023,Z1817,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R Z3973 u79 79),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1188,(R u101 Z1997 101),(R u121 Z3132 121)⟩,⟨⟨Z525,Z4049,Z525,Z525⟩,Z1424,(R Z2219 u123 123),Z3451⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4134,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1600 u79 79) u96 96),Z2395,Z3660⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3920,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),Z1866,Z2798⟩,⟨⟨(R u65 Z450 65),Z3993,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1248 57),(R u120 Z2047 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z559 u79 79),Z4081,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u21 Z1456 21),Z2262,Z3512⟩,⟨⟨Z904,Z4153,Z904,Z904⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3719⟩⟩,⟨⟨⟨Z159,(R Z3938 u62 62),Z159,Z159⟩,(R u21 Z1086 21),(R u101 Z1898 101),Z2852⟩,⟨⟨Z477,(R Z4013 u62 62),Z477,Z477⟩,Z1315,(R u121 Z2093 121),Z3328⟩,⟨⟨Z603,(R Z4099 u62 62),Z603,Z603⟩,(R u32 Z1511 32),(R u101 Z2313 101),Z3566⟩,⟨Z945,Z1750,Z2541,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,Z990,Z1796,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z258,Z3960,Z258,Z258⟩,Z1154,(R u37 Z1961 37),(R u121 Z2943 121)⟩,⟨⟨Z507,Z4036,Z507,Z507⟩,Z1372,Z2170,Z3417⟩,⟨⟨Z737,(R Z4121 u60 60),Z737,Z737⟩,(R u32 Z1560 32),(R u110 Z2379 110),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3904,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1036,Z1831,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z400,(R (R Z3978 u60 60) u79 79),Z400,Z400⟩,(R u32 Z1199 32),Z2009,(R u121 Z3144 121)⟩,⟨⟨Z531,Z4054,Z531,Z531⟩,Z1434,Z2250,Z3458⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4139 u62 62),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u32 Z1608 32),Z2409,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),(R Z1870 u116 116),Z2824⟩,⟨⟨Z462,Z3997,Z462,Z462⟩,(R u121 Z1268 121),(R u120 Z2053 120),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z567,Z4085,Z567,Z567⟩,(R u85 Z1475 85),Z2266,Z3519⟩,⟨⟨Z922,(R Z4159 u62 62),Z922,Z922⟩,Z1723,(R u110 Z2462 110),Z3733⟩⟩,⟨⟨⟨Z163,Z3942,Z163,Z163⟩,(R u85 Z1107 85),(R u37 Z1906 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z484,Z4017,Z484,Z484⟩,Z1331,(R u121 Z2106 121),Z3335⟩,⟨⟨Z613,Z4103,Z613,Z613⟩,(R Z1525 u62 62),(R u110 Z2358 110),Z3572⟩,⟨Z957,Z1755,(R (R Z2565 u52 52) u58 58),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,Z1763,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z176,Z3948,Z176,Z176⟩,Z1129,(R u37 Z1915 37),(R u57 Z2923 57)⟩,⟨⟨Z492,Z4023,Z492,Z492⟩,(R Z1340 u122 122),(R (R Z2139 u44 44) u46 46),Z3352⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,Z1544,(R u110 Z2366 110),Z3579⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1011 u28 28) u52 52),Z1801,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z287,(R Z3965 u79 79),Z287,Z287⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z517,Z4041,Z517,Z517⟩,(R Z1389 u123 123),(R (R Z2195 u44 44) u59 59),Z3433⟩,⟨⟨Z814,Z4126,Z814,Z814⟩,Z1569,Z2387,Z3649⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3910,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1041 u116 116),(R (R Z1844 u44 44) u52 52),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z408 1),Z3983,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1224 120),Z2026,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z541,Z4059,Z541,Z541⟩,(R Z1442 u96 96),Z2255,Z3495⟩,⟨⟨Z894,(R Z4145 u60 60),Z894,Z894⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2420,Z3708⟩⟩,⟨⟨⟨Z150,Z3930,Z150,Z150⟩,(R u21 Z1077 21),(R u101 Z1889 101),(R u120 Z2839 120)⟩,⟨⟨Z470,Z4002,Z470,Z470⟩,Z1305,Z2064,Z3318⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4090,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1488 85),Z2271,Z3540⟩,⟨⟨Z929,(R Z4167 u62 62),Z929,Z929⟩,Z1729,(R u110 Z2476 110),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,Z1773,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z181,Z3952,Z181,Z181⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨Z499,Z4027,Z499,Z499⟩,(R (R Z1363 u28 28) u59 59),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3384⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4113,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R Z1550 u96 96),(R u110 Z2370 110),Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1017,Z1811,Z2700⟩,⟨⟨Z308,(R Z3970 u79 79),Z308,Z308⟩,(R u85 Z1171 85),(R u101 Z1987 101),(R u57 Z3117 57)⟩,⟨⟨Z521,Z4045,Z521,Z521⟩,(R Z1393 u123 123),Z2203,Z3439⟩,⟨⟨(R (R Z824 u79 79) u96 96),(R Z4131 u62 62),(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,Z1573,Z2391,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3917,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1853,(R u120 Z2795 120)⟩,⟨⟨(R u65 Z434 65),Z3989,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),(R u120 Z2043 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z548,Z4064,Z548,Z548⟩,(R u21 Z1449 21),Z2259,Z3508⟩,⟨⟨Z899,Z4149,Z899,Z899⟩,(R u37 (R u1 Z1677 1) 37),Z2435,Z3715⟩⟩,⟨⟨⟨Z156,Z3934,Z156,Z156⟩,(R u21 Z1081 21),(R u101 Z1894 101),Z2849⟩,⟨⟨Z474,Z4008,Z474,Z474⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2076 57),Z3323⟩,⟨⟨Z596,Z4094,Z596,Z596⟩,Z1500,(R u110 (R u101 Z2307 101) 110),Z3559⟩,⟨Z941,Z1735,Z2511,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,Z985,Z1785,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z185,Z3956,Z185,Z185⟩,(R u21 Z1143 21),Z1958,(R u121 Z2940 121)⟩,⟨⟨Z504,(R Z4032 u62 62),Z504,Z504⟩,(R Z1367 u59 59),Z2158,Z3395⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4117,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,(R u32 Z1557 32),(R u110 Z2374 110),Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1026,Z1818,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3974 u79 79),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1190 32),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,Z1428,(R Z2220 u123 123),Z3452⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4135,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1602 u79 79) u96 96),Z2399,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3921,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R Z1867 u116 116),Z2804⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,(R u57 Z1251 57),Z2048,(R Z3237 u59 59)⟩,⟨⟨(R Z560 u79 79),Z4082,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u21 Z1458 21),Z2263,Z3514⟩,⟨⟨Z906,(R Z4156 u60 60),Z906,Z906⟩,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3721⟩⟩,⟨⟨⟨Z160,Z3939,Z160,Z160⟩,(R u85 Z1103 85),(R u101 Z1901 101),Z2858⟩,⟨⟨Z478,(R Z4014 u62 62),Z478,Z478⟩,Z1316,(R u121 Z2096 121),Z3331⟩,⟨⟨Z610,(R Z4100 u62 62),Z610,Z610⟩,(R u32 Z1512 32),(R u101 Z2317 101),Z3568⟩,⟨Z946,Z1752,Z2551,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,Z992,Z1797,(R Z2620 u59 59)⟩,⟨⟨Z261,(R Z3961 u79 79),Z261,Z261⟩,(R u85 Z1156 85),(R u37 Z1962 37),(R u121 Z2944 121)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,Z1375,Z2188,Z3424⟩,⟨⟨Z744,(R Z4122 u62 62),Z744,Z744⟩,(R u32 Z1561 32),Z2382,Z3632⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,(R Z1037 u116 116),(R (R Z1839 u44 44) u52 52),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z401,(R (R Z3979 u62 62) u79 79),Z401,Z401⟩,(R Z1205 u56 56),Z2011,(R u121 Z3150 121)⟩,⟨⟨Z532,Z4055,Z532,Z532⟩,Z1435,Z2251,Z3460⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4140,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2411,Z3670⟩⟩,⟨⟨⟨Z139,Z3926,Z139,Z139⟩,(R u85 Z1069 85),(R u37 Z1873 37),(R Z2829 u56 56)⟩,⟨⟨Z463,Z3998,Z463,Z463⟩,(R u121 Z1271 121),(R u120 Z2054 120),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4086,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u85 Z1478 85),Z2267,Z3521⟩,⟨⟨Z923,Z4160,Z923,Z923⟩,Z1724,(R u110 Z2465 110),Z3756⟩⟩,⟨⟨⟨Z164,Z3943,Z164,Z164⟩,(R u85 Z1108 85),(R u37 Z1908 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z486,Z4018,Z486,Z486⟩,(R Z1336 u122 122),(R u121 Z2109 121),Z3337⟩,⟨⟨Z614,Z4104,Z614,Z614⟩,Z1532,(R u110 Z2359 110),Z3574⟩,⟨Z959,Z1757,(R Z2566 u58 58),Z3787⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
