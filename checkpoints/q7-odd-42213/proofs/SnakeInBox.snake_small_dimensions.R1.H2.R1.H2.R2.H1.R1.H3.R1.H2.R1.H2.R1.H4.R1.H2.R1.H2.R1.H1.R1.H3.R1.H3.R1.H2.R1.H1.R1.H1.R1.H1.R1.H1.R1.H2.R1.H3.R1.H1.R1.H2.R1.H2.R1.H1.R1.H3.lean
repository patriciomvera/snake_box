import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2590300 : Store4 := (node (node (node (node (node (lf 155655) (lf 33538661834789) (lf 16980484269) (lf 155655)) (node (lf 18143082831881) (lf 1441187619047702560) (lf 3293443) (lf 18143082831881)) (node (lf 1532059) (lf 14027448463) (lf 3440961) (lf 1532059)) (node (lf 1417261) (lf 68725987057749) (lf 3391859) (lf 1417261))) (node (node (lf 1105927) (lf 4228177943) (lf 13577312605488510992432) (lf 1105927)) (node (lf 29138736029701) (lf 117111747289221) (lf 3424537) (lf 29138736029701)) (node (lf 122058542629006) (lf 62128917192721) (lf 3293515) (lf 122058542629006)) (node (lf 8707709976289488437388) (lf 139103053717709) (lf 3441023) (lf 8707709976289488437388))) (node (node (lf 2751537159) (lf 68723839311925) (lf 1007707) (lf 2751537159)) (node (lf 117108257235077) (lf 1477237857751433224) (lf 3309863) (lf 117108257235077)) (node (lf 12148121765) (lf 51132995510293) (lf 3539287) (lf 12148121765)) (node (lf 62125695688745) (lf 1585320401457348640) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 92919001391241) (lf 139100905971885) (lf 210014909087806) (lf 92919001391241)) (node (lf 1261025489527685140) (lf 14832738501) (lf 3424565) (lf 1261025489527685140)) (node (lf 10920940892388331913224) (lf 123709622493337) (lf 3178861) (lf 10920940892388331913224)) (node (lf 106114751766697) (lf 1605796) (lf 106114751766697) (lf 106114751766697)))) (node (node (node (lf 1089541) (lf 1387141674136125460) (lf 7584211023) (lf 1089541)) (node (lf 936845489248256140) (lf 141300197728433) (lf 3449251) (lf 936845489248256140)) (node (lf 12684845197) (lf 16040714383) (lf 3547567) (lf 12684845197)) (node (lf 4094009381) (lf 12839492374438441861196) (lf 3187075) (lf 4094009381))) (node (node (lf 2617434119) (lf 170428463366166) (lf 141303419363565) (lf 2617434119)) (node (lf 10182836929063844724740) (lf 1630279) (lf 3293467) (lf 10182836929063844724740)) (node (lf 53330676293657) (lf 132506252353741) (lf 3457359) (lf 53330676293657)) (node (lf 4228243495) (lf 1826911) (lf 1179664) (lf 4228243495))) (node (node (lf 2751537157) (lf 11658900736126696767532) (lf 1711436586065690684) (lf 2751537157)) (node (lf 1237015) (lf 1794255) (lf 3457321) (lf 1237015)) (node (lf 3154452519) (lf 1531274456545656852) (lf 3293533) (lf 3154452519)) (node (lf 62126769446957) (lf 141302345490649) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 13758505101) (lf 1564735) (lf 141304224686273) (lf 13758505101)) (node (lf 119307280507029) (lf 1695823) (lf 3359031) (lf 119307280507029)) (node (lf 96768366002340) (lf 6376104027) (lf 3244399) (lf 96768366002340)) (node (lf 132504104607917) (lf 7584161833) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 4630683653) (lf 12617949348) (lf 16175194287) (lf 4630683653)) (node (lf 1543675923) (lf 140750441922736) (lf 3178761) (lf 1543675923)) (node (lf 120958896783508) (lf 7583965263) (lf 3408201) (lf 120958896783508)) (node (lf 11879686309) (lf 139103053766869) (lf 3416479) (lf 11879686309))) (node (node (lf 13355786375) (lf 12819341499) (lf 1153054011597390000) (lf 13355786375)) (node (lf 117108257235091) (lf 13826056326) (lf 3277089) (lf 117108257235091)) (node (lf 1297089473536073744) (lf 1080987069898670284) (lf 3473749) (lf 1297089473536073744)) (node (lf 11879702695) (lf 794719) (lf 123158187999296) (lf 11879702695))) (node (node (lf 2751668233) (lf 139100906021045) (lf 140754468831452) (lf 2751668233)) (node (lf 1677910023) (lf 6241787981) (lf 3244331) (lf 1677910023)) (node (lf 11342766215) (lf 120960574849172) (lf 3440993) (lf 11342766215)) (node (lf 62126769446929) (lf 1153045214564942040) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1216014781417381894) (lf 516155) (lf 141304157569216) (lf 1216014781417381894)) (node (lf 118757524684948) (lf 7449731143) (lf 3506487) (lf 118757524684948)) (node (lf 96768365985928) (lf 104576584825608357357961242) (lf 3375473) (lf 96768365985928)) (node (lf 132504104607889) (lf 68727060930605) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 11074117765) (lf 103366241058964) (lf 1974385) (lf 11074117765)) (node (lf 1220629) (lf 5167947781) (lf 3178773) (lf 1220629)) (node (lf 12819062935) (lf 62128917192781) (lf 3162443) (lf 12819062935)) (node (lf 15906218149) (lf 139103322218709) (lf 3539325) (lf 15906218149))) (node (node (lf 7305658333200028598407) (lf 35738222026805) (lf 1666398938913718322) (lf 7305658333200028598407)) (node (lf 10268876933) (lf 1477237857751449668) (lf 3227941) (lf 10268876933)) (node (lf 1315075283132653572) (lf 5704933395) (lf 3408215) (lf 1315075283132653572)) (node (lf 16040583343) (lf 15101321423) (lf 1966192) (lf 16040583343))) (node (node (lf 92919001325703) (lf 12953559213) (lf 1153060608667254972) (lf 92919001325703)) (node (lf 10268893331) (lf 7315628109) (lf 3457327) (lf 10268893331)) (node (lf 26940786647049) (lf 188022797254726) (lf 3539297) (lf 26940786647049)) (node (lf 132503030849705) (lf 2900067) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 13892722831) (lf 105565935583406) (lf 3187075) (lf 13892722831)) (node (lf 155035032051730) (lf 100949364644900102929432590) (lf 3277117) (lf 155035032051730)) (node (lf 1433773) (lf 53332555817045) (lf 3482023) (lf 1433773)) (node (lf 3557187603) (lf 16980517101) (lf 3557187603) (lf 3557187603))))) (node (node (node (node (lf 141838207991812) (lf 33538661834773) (lf 15906480301) (lf 141838207991812)) (node (lf 26940249612297) (lf 1441187619047604256) (lf 3326211) (lf 26940249612297)) (node (lf 1794203) (lf 14966972615) (lf 3473729) (lf 1794203)) (node (lf 3288703013) (lf 68725987057741) (lf 3506547) (lf 3288703013))) (node (node (lf 1543577607) (lf 170428463464486) (lf 13577312605488510795824) (lf 1543577607)) (node (lf 46730922074117) (lf 13758931077) (lf 3490073) (lf 46730922074117)) (node (lf 122058542596238) (lf 132506252353743) (lf 3342667) (lf 122058542596238)) (node (lf 1433647) (lf 14832804045) (lf 3473791) (lf 1433647))) (node (node (lf 1140924421) (lf 68723839311917) (lf 1007675) (lf 1140924421)) (node (lf 117110136316053) (lf 181425459019852) (lf 3326247) (lf 117110136316053)) (node (lf 12148056197) (lf 1531274456545771588) (lf 3440987) (lf 12148056197)) (node (lf 35737416622097) (lf 1585320401457250336) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 756688309476966532) (lf 16980091061) (lf 210014908956734) (lf 756688309476966532)) (node (lf 1261021641035644936) (lf 15906480325) (lf 3473717) (lf 1261021641035644936)) (node (lf 92919941079177) (lf 15034163412) (lf 3309933) (lf 92919941079177)) (node (lf 97318390276241) (lf 15839297700) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 2483101701) (lf 1387137825643986964) (lf 7584210991) (lf 2483101701)) (node (lf 936845489248256136) (lf 106115624304816) (lf 3514795) (lf 936845489248256136)) (node (lf 14832607381) (lf 8781650092566125265038) (lf 3178821) (lf 14832607381)) (node (lf 3020201997) (lf 12839492372788973043788) (lf 3219847) (lf 3020201997))) (node (node (lf 4765048839) (lf 4228358203) (lf 1153054011731837104) (lf 4765048839)) (node (lf 10182981044251920580612) (lf 647239) (lf 3326235) (lf 10182981044251920580612)) (node (lf 53330676293649) (lf 123709085556881) (lf 3375445) (lf 53330676293649)) (node (lf 7449468967) (lf 6510338139) (lf 1245208) (lf 7449468967))) (node (node (lf 22541666230281) (lf 12953559227) (lf 1711436586065559612) (lf 22541666230281)) (node (lf 1677910035) (lf 14631420108) (lf 3522857) (lf 1677910035)) (node (lf 2751782919) (lf 119311307415701) (lf 3318163) (lf 2751782919)) (node (lf 35737416572945) (lf 141302345474265) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 13758472325) (lf 4362592315) (lf 141304224555201) (lf 13758472325)) (node (lf 119307280507017) (lf 6376005711) (lf 3408183) (lf 119307280507017)) (node (lf 792726454291169416) (lf 6241869907) (lf 3285391) (lf 792726454291169416)) (node (lf 106114751733905) (lf 197919610052648) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 4630814725) (lf 12617949332) (lf 132507191861423) (lf 4630814725)) (node (lf 1812127763) (lf 140750441906352) (lf 3244303) (lf 1812127763)) (node (lf 120958896783500) (lf 62128917192783) (lf 3424585) (lf 120958896783500)) (node (lf 15906250925) (lf 14832853205) (lf 3441021) (lf 15906250925))) (node (node (lf 10134610055) (lf 12685107355) (lf 1007699) (lf 10134610055)) (node (lf 12147925139) (lf 4765294601) (lf 3293473) (lf 12147925139)) (node (lf 1351717) (lf 1080978823360118928) (lf 3490133) (lf 1351717)) (node (lf 16040468655) (lf 778331) (lf 1572928) (lf 16040468655))) (node (node (lf 79790579942186610048679940) (lf 16980091067) (lf 140754468831420) (lf 79790579942186610048679940)) (node (lf 204823) (lf 7315529805) (lf 3260715) (lf 204823)) (node (lf 11745419399) (lf 990910679573102740) (lf 3473761) (lf 11745419399)) (node (lf 91882494582086001678942224) (lf 1153045214564942032) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 9731956871) (lf 516143) (lf 141304157438144) (lf 9731956871)) (node (lf 118757524684936) (lf 5302181903) (lf 3522871) (lf 118757524684936)) (node (lf 385069) (lf 14967070875) (lf 3408241) (lf 385069)) (node (lf 8855301943827497320592) (lf 62129722466349) (lf 8855301943827497320592) (lf 8855301943827497320592)))) (node (node (node (lf 13221601413) (lf 4228276263) (lf 62129856946257) (lf 13221601413)) (node (lf 29138736029715) (lf 5704818693) (lf 3227925) (lf 29138736029715)) (node (lf 104463940632718) (lf 7584096337) (lf 3195211) (lf 104463940632718)) (node (lf 12684992653) (lf 15101305045) (lf 3359103) (lf 12684992653))) (node (node (lf 1122313) (lf 68723839311931) (lf 1024123) (lf 1122313)) (node (lf 12147957909) (lf 1477224662940811272) (lf 3309861) (lf 12147957909)) (node (lf 11611218085) (lf 745555) (lf 3424599) (lf 11611218085)) (node (lf 16040452239) (lf 123160269373646) (lf 2064508) (lf 16040452239))) (node (node (lf 84122371432581) (lf 139101174472877) (lf 8255299679) (lf 84122371432581)) (node (lf 10268893319) (lf 100344827939109294114897932) (lf 3211569) (lf 10268893319)) (node (lf 10920688686960707141640) (lf 188022797254678) (lf 3228003) (lf 10920688686960707141640)) (node (lf 106114751783057) (lf 15906414757) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 11745222791) (lf 1581121) (lf 3195139) (lf 11745222791)) (node (lf 155037179535378) (lf 14027448519) (lf 3350935) (lf 155037179535378)) (node (lf 1532077) (lf 68725987057755) (lf 3506545) (lf 1532077)) (node (lf 483379) (lf 16175177933) (lf 483379) (lf 483379))))) (node (node (node (node (lf 1204357) (lf 33538661720085) (lf 1135039063399170220) (lf 1204357)) (node (lf 792713258540826760) (lf 1441187618913386528) (lf 3350935) (lf 792713258540826760)) (node (lf 12550627475) (lf 13893165199) (lf 3506497) (lf 12550627475)) (node (lf 4094042157) (lf 68725718556749) (lf 3252619) (lf 4094042157))) (node (node (lf 4764803079) (lf 170428463464470) (lf 13577312605488242360368) (lf 4764803079)) (node (lf 46732801155093) (lf 14295801989) (lf 3522841) (lf 46732801155093)) (node (lf 35736342700049) (lf 123709085573265) (lf 3457357) (lf 35736342700049)) (node (lf 3288719399) (lf 16980353237) (lf 3506559) (lf 3288719399))) (node (node (lf 22541666164741) (lf 68723570810925) (lf 2072701) (lf 22541666164741)) (node (lf 14295408773) (lf 1695949) (lf 3375401) (lf 14295408773)) (node (lf 810742502202318980) (lf 1531274456545771540) (lf 3178845) (lf 810742502202318980)) (node (lf 62126769446959) (lf 123710025212121) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 9731940485) (lf 16980091053) (lf 210014103650366) (lf 9731940485)) (node (lf 1261025489527685128) (lf 13758931085) (lf 3506485) (lf 1261025489527685128)) (node (lf 97318121808009) (lf 14564360344) (lf 3342701) (lf 97318121808009)) (node (lf 132503030833321) (lf 15839297700) (lf 132503030833321) (lf 132503030833321)))) (node (node (node (lf 4630585349) (lf 11363464594523139899412) (lf 1648379043718479918) (lf 4630585349)) (node (lf 936845489248239752) (lf 140750441922748) (lf 3547567) (lf 936845489248239752)) (node (lf 103364428988556) (lf 1712209) (lf 3227973) (lf 103364428988556)) (node (lf 7315234853) (lf 123709890978005) (lf 3375485) (lf 7315234853))) (node (node (lf 10134560903) (lf 8254890043) (lf 1085498367919390896) (lf 10134560903)) (node (lf 10268876947) (lf 581639) (lf 3211553) (lf 10268876947)) (node (lf 1297071879269580816) (lf 132505178579089) (lf 3391829) (lf 1297071879269580816)) (node (lf 7449600047) (lf 6510338139) (lf 1376296) (lf 7449600047))) (node (node (lf 1677860873) (lf 139101174472891) (lf 1711436585126035516) (lf 1677860873)) (node (lf 1677910035) (lf 1679437) (lf 3162411) (lf 1677910035)) (node (lf 1324083581899038726) (lf 120960776315028) (lf 3375457) (lf 1324083581899038726)) (node (lf 62126769446953) (lf 141302345441489) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 13758734477) (lf 532543) (lf 141303419248833) (lf 13758734477)) (node (lf 84122707067016) (lf 7449747535) (lf 3424567) (lf 84122707067016)) (node (lf 92919873962120) (lf 6376087635) (lf 3309935) (lf 92919873962120)) (node (lf 132504104607913) (lf 1941613) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 13221568645) (lf 12148048020) (lf 16040714415) (lf 13221568645)) (node (lf 82814444134824463330082835) (lf 1613893) (lf 3358995) (lf 82814444134824463330082835)) (node (lf 120958896734348) (lf 7583965261) (lf 3457353) (lf 120958896734348)) (node (lf 12684992677) (lf 16980353243) (lf 3473789) (lf 12684992677))) (node (node (lf 11208351879) (lf 104466222637210) (lf 1007667) (lf 11208351879)) (node (lf 14295408787) (lf 5436399625) (lf 3326241) (lf 14295408787)) (node (lf 29140078370853) (lf 696403) (lf 3539285) (lf 29140078370853)) (node (lf 12819226791) (lf 778319) (lf 1736788) (lf 12819226791))) (node (node (lf 84122371432583) (lf 12953559221) (lf 140754468700348) (lf 84122371432583)) (node (lf 188435) (lf 6241755205) (lf 3309867) (lf 188435)) (node (lf 1384489) (lf 5570617367) (lf 3490145) (lf 1384489)) (node (lf 106114751783081) (lf 1153045214564909264) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 113809185431687) (lf 12953575611) (lf 141303352131776) (lf 113809185431687)) (node (lf 118757524668552) (lf 7449862223) (lf 3391803) (lf 118757524668552)) (node (lf 483373) (lf 122060556427418) (lf 3441009) (lf 483373)) (node (lf 434227) (lf 1639371844329504812) (lf 434227) (lf 434227)))) (node (node (node (lf 13221666949) (lf 4228276247) (lf 62129856946225) (lf 13221666949)) (node (lf 46730922074131) (lf 1459212463857246212) (lf 3375385) (lf 46730922074131)) (node (lf 122056126677134) (lf 6510223377) (lf 3244363) (lf 122056126677134)) (node (lf 15906349229) (lf 15101305037) (lf 3383707) (lf 15906349229))) (node (node (lf 22541666164743) (lf 68723570860085) (lf 8389615707) (lf 22541666164743)) (node (lf 14295441557) (lf 1477237857080344584) (lf 3211559) (lf 14295441557)) (node (lf 12148088997) (lf 679955) (lf 3473751) (lf 12148088997)) (node (lf 8781505959783715618958) (lf 1843297) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 92918464454789) (lf 16980123837) (lf 7449862207) (lf 92918464454789)) (node (lf 1253401) (lf 14027432133) (lf 3375413) (lf 1253401)) (node (lf 10920940888539839889416) (lf 188021991850006) (lf 3342691) (lf 10920940888539839889416)) (node (lf 132504104607919) (lf 1933508) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 13892706439) (lf 35738356260897) (lf 3227907) (lf 13892706439)) (node (lf 155037179789339) (lf 14966989007) (lf 3375425) (lf 155037179789339)) (node (lf 1532079) (lf 68725718605909) (lf 3539313) (lf 1532079)) (node (lf 417811) (lf 16175177901) (lf 417811) (lf 417811))))) (node (node (node (node (lf 9798992004) (lf 1387141674136125476) (lf 1957999) (lf 9798992004)) (node (lf 936828446616682632) (lf 141300197744817) (lf 3416479) (lf 936828446616682632)) (node (lf 10403094669) (lf 16040845519) (lf 3522881) (lf 10403094669)) (node (lf 7315267629) (lf 12839366271999406669900) (lf 3449251) (lf 7315267629))) (node (node (lf 1543626759) (lf 170427658059798) (lf 13577312604388730732592) (lf 1543626759)) (node (lf 46732801122309) (lf 116561924366468) (lf 3195163) (lf 46732801122309)) (node (lf 53328528744465) (lf 132505178595473) (lf 3359055) (lf 53328528744465)) (node (lf 7449485359) (lf 16980353229) (lf 3539327) (lf 7449485359))) (node (node (lf 1677795333) (lf 11658630518499585720364) (lf 1711436586065690716) (lf 1677795333)) (node (lf 14295670933) (lf 1794253) (lf 3408169) (lf 14295670933)) (node (lf 1368103) (lf 1531270608053633044) (lf 3277149) (lf 1368103)) (node (lf 62125695672361) (lf 123710025179345) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 11611021453) (lf 9298023808194401697964) (lf 141304224686305) (lf 11611021453)) (node (lf 1261025489527668744) (lf 15906480269) (lf 3522869) (lf 1261025489527668744)) (node (lf 792726454291169416) (lf 15034163352) (lf 3211631) (lf 792726454291169416)) (node (lf 106114751766673) (lf 15973531814) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 2483200005) (lf 1387141674136010772) (lf 16175194319) (lf 2483200005)) (node (lf 1204243) (lf 1153027620231151792) (lf 3383707) (lf 1204243)) (node (lf 120956615032972) (lf 6510223439) (lf 3375433) (lf 120956615032972)) (node (lf 7315365933) (lf 15101305051) (lf 3391869) (lf 7315365933))) (node (node (lf 11208302727) (lf 94905178124558541550665754) (lf 1153054011731607728) (lf 11208302727)) (node (lf 99516071190675) (lf 13893165191) (lf 3244321) (lf 99516071190675)) (node (lf 1297089471455625232) (lf 132506252353681) (lf 3424597) (lf 1297089471455625232)) (node (lf 91277957943850287122137102) (lf 6510338127) (lf 1474612) (lf 91277957943850287122137102))) (node (node (lf 2751602697) (lf 12685107381) (lf 141304224653501) (lf 2751602697)) (node (lf 1677910023) (lf 5436448837) (lf 3195179) (lf 1677910023)) (node (lf 11745435815) (lf 118761551593620) (lf 3408225) (lf 11745435815)) (node (lf 62125695639569) (lf 1013431976714764496) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 918828891648401540) (lf 4362592303) (lf 141304157569248) (lf 918828891648401540)) (node (lf 972861642219094152) (lf 6375989319) (lf 3473719) (lf 972861642219094152)) (node (lf 96768366002312) (lf 6376087579) (lf 3342703) (lf 96768366002312)) (node (lf 132503030800529) (lf 68727060930637) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 10000375941) (lf 103366241058964) (lf 131957436039342) (lf 10000375941)) (node (lf 84672462880915) (lf 5704884293) (lf 3490067) (lf 84672462880915)) (node (lf 10403111055) (lf 5436448785) (lf 3539273) (lf 10403111055)) (node (lf 11611185293) (lf 123709890928845) (lf 3506557) (lf 11611185293))) (node (node (lf 13355835527) (lf 1548349) (lf 679987) (lf 13355835527)) (node (lf 117110136283283) (lf 7047012361) (lf 3178789) (lf 117110136283283)) (node (lf 29139809902597) (lf 6107603027) (lf 3359063) (lf 29139809902597)) (node (lf 12819226767) (lf 15101321435) (lf 1835104) (lf 12819226767))) (node (node (lf 92918464454791) (lf 139101174472885) (lf 139104060407996) (lf 92918464454791)) (node (lf 188423) (lf 7315497029) (lf 3326251) (lf 188423)) (node (lf 26940786663461) (lf 6375923735) (lf 3514795) (lf 26940786663461)) (node (lf 97318524493969) (lf 1153045214430691536) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11745239183) (lf 12953575599) (lf 3162371) (lf 11745239183)) (node (lf 1269787) (lf 7449731087) (lf 3178813) (lf 1269787)) (node (lf 163831125229612) (lf 1810525) (lf 3457393) (lf 163831125229612)) (node (lf 3959857203) (lf 1639378441399271468) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 13221798021) (lf 3422871575) (lf 13577312605488510992464) (lf 13221798021)) (node (lf 46732801122323) (lf 14295867589) (lf 3408153) (lf 46732801122323)) (node (lf 122058542629014) (lf 7583965201) (lf 3260747) (lf 122058542629014)) (node (lf 15906218125) (lf 16980386013) (lf 3408255) (lf 15906218125))) (node (node (lf 1677795335) (lf 35738221977645) (lf 8389615675) (lf 1677795335)) (node (lf 99516071190661) (lf 1477237857751449608) (lf 3227943) (lf 99516071190661)) (node (lf 11342749829) (lf 1744981) (lf 3490135) (lf 11342749829)) (node (lf 1450033) (lf 1585320401457348688) (lf 1450033) (lf 1450033))) (node (node (lf 92919001325701) (lf 12685058221) (lf 210014909087838) (lf 92919001325701)) (node (lf 18143619751945) (lf 15906513101) (lf 3391797) (lf 18143619751945)) (node (lf 10920940892388331929608) (lf 188022797156374) (lf 3342697) (lf 10920940892388331929608)) (node (lf 132503030849681) (lf 1933476) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 927837190414786694) (lf 1441187619047702576) (lf 3252619) (lf 927837190414786694)) (node (lf 1269907) (lf 16040730831) (lf 3408193) (lf 1269907)) (node (lf 12483674284) (lf 53332555767885) (lf 3359091) (lf 12483674284)) (node (lf 1482805) (lf 16980484301) (lf 1482805) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15422dec3a508ad 0x118a2dfc4a10b0e 0xcd41ad45c18876 0x6540cb810c8b87) (w 0x111c2198342832f 0x171e21984628b8b 0x8222e4c2e500dd 0x14da2e5c1f5014a)) (q (w 0x167427445cd8b3a 0x17462c8858e8b9f 0x52411145d38a9e 0x134409c817704e6) (w 0x11f423c847f096e 0x1fa2eac00308ee 0xfe4228407f8376 0x175e2e6849c88a3))) (q (q (w 0x176623184350449 0x122424585a109e2 0xd6a2edc53b0a7e 0x7d411245dd886e) (w 0x178619a83448bbf 0x16342f1c59d0b35 0x179e2e885728bcb 0x9de13a827702fd)) (q (w 0x14aa2f4c0c30699 0x13fa2f5c5370b3a 0x162c28d45ed8b22 0x17be2ce854c8a37) (w 0x15fc21c45f18b36 0x161c270448f891e 0x17ce2e784dc8aff 0x153c2fac5910a59)))) (q (q (q (w 0x14de2f785368bef 0x14142aac5570aa9 0x137a2f7c3c30a0b 0x161c29745ed8bda) (w 0x17ee219845e8bf3 0x4f41f045fd86b2 0x180613684628bff 0x129a301c59d09f9)) (q (w 0x7840bf44a78b16 0x181e0fa820a8c0b 0x1162304c59d0ae1 0x152c290460b87f2) (w 0x18360bb82c309aa 0xbce17982f70bf9 0xbde0bb848509ad 0x137a26bc3a50699))) (q (q (w 0x155c27245fd8b22 0x1846105860f8a66 0x18560fa8613868e 0x14ca301c6030b35) (w 0x110423146178aae 0x135626a81768c33 0xd6a2cdc6090b35 0x97414946098b8e)) (q (w 0x15fe2bf85928c37 0xb7c1ee461d8896 0x88a30fc2dd05bf 0x2e407a462184da) (w 0x18961b983ba8c47 0xc0e091811b0606 0x1034161851b0acd 0x159e09983de8a37))))) (q (q (q (q (w 0x168429dc5870a75 0x18a62c385128c4f 0x161c276462b8aa2 0x118c11184ed8b42) (w 0x18be14a83dc8c5b 0x664202463187da 0x5fa319c3dd07c2 0x112a128c25104c2)) (q (w 0x7d410345d38ba6 0x163e2c784488c6b 0x144231bc3b106b1 0xdd2296c52d0b22) (w 0xffc1ef46398206 0x18f60fa82228c77 0x18fe129826502fd 0x14fa241c4850905))) (q (q (w 0x14fe27884858aae 0x2cc109464186b2 0x190e136863c8167 0xf0a322c43b0895) (w 0x141414046478636 0x12242c984468a0b 0xd62324c3450a5e 0x2942f0464b866a)) (q (w 0x14fe29f82268c9b 0x193e06981f506be 0x163a328c3f10891 0x12342524487890e) (w 0x163e12c8276894b 0xf0a329c2930522 0x17e42c946558642 0xfb414a84470692)))) (q (q (q (w 0xd1232bc3df07c2 0x164c299844b0866 0x138427284890916 0x11fc23e80028917) (w 0x10d4099865688fb 0x11fe2458209041e 0x14bc1a244e18482 0x8242c984370912)) (q (w 0xf92244c48b0896 0x12221f2c3ed0266 0x111a244c0a50482 0x15841fa452f85ae) (w 0x14ce161851908f2 0x13ca265c48d0995 0x53c0bf44f3891a 0xc6c1f482be8caf))) (q (q (w 0x196e08081128cb3 0x139a303c0a50c0d 0x122c104448d891a 0x122412080a5086a) (w 0x122e26881768913 0x5fa268c51d0585 0x15da273c25f049e 0x164424f451d8af2)) (q (w 0x65410944df89be 0x14562bc85148aef 0x45232ec52d068d 0x1404141465f80ca) (w 0x198e20083de8cc3 0x19961f08295068d 0x127a333c43508c5 0x11dc00146698bea)))))) (q (q (q (q (q (w 0x15e4264447788f2 0x132629f835c88f3 0x1282335c0cf01c9 0x19b628084a18b0e) (w 0x117a337c3350c6d 0x137c1054671886a 0x2641bb834c89bf 0x19d615283e08ce7)) (q (w 0x44233bc43706b9 0x14dc1e1467981fe 0x18da33ec35f0cf7 0xa941a945378a6e) (w 0x25e07f80968cff 0x13a6274859d0989 0x46a340c1030221 0x914224468381fe))) (q (q (w 0x8cc133468587e2 0x99e0a182148467 0x57a343c5f30411 0x114a344c3e900a2) (w 0x1dc045468b8326 0x166e2cd84248d1b 0x1a296c52d0581 0x17ac1a2468f8286)) (q (w 0x9640bf45eb8b86 0x161c2ba46918496 0x1a4e2b884248b0f 0xa3414981e904ed) (w 0x1a5e05d82188d2b 0x109c289c5870a25 0x161e027831f0582 0xa3414981e704ed)))) (q (q (q (w 0x1a6e08082348d33 0x109a34ec1010221 0xb0234fc4470bce 0x120c00146a1863e) (w 0x1a7e21d869e8907 0x852351c04f0581 0x197415e45778aee 0x141e28485068d4b)) (q (w 0xc2a284c0190229 0x9dc14846a780f2 0x96c126817e8d53 0x17ae19a85ea8d57) (w 0x84a356c43b08c1 0xc2403f46af84ae 0x172600d85c880ff 0xbca130c2610d15))) (q (q (w 0x73c2c342f3876a 0x120624080028b0f 0x252001c47b0005 0x125c04a447b892a) (w 0x12562668176812b 0x5da24bc4cf02ed 0x13640d7417789a6 0x8be27a822e835f)) (q (w 0xb0a266c5190585 0x148416144cf8a3e 0xb0e29182c289a7 0xbe216dc52505b5) (w 0x14a417c44d98a4e 0xdc62a1837085f3 0xf6227ac55b07b1 0x160421c43d98aba))))) (q (q (q (q (w 0x10e62c184388a33 0x136223dc59d08f5 0x164411744d98b3a 0x14662c88518845f) (w 0xb6a0d7c579035d 0x15e417c42db8af2 0x128e2ab84a285f3 0x125204ac5570129)) (q (w 0x162426644958b12 0xe2c58002899b 0x126a24bc58b092d 0x161425c449b8b0a) (w 0x12fe2c284be8973 0x13d2286c5850a19 0x15ac0bb44f58b0a 0x133e2b584ce82ef))) (q (q (w 0x12ca254c54b0951 0x152c2a444b38a96 0x12062a584808a3f 0x12aa269c54b09a5) (w 0x13ec26144ab89f6 0x12d627d84b48987 0x89227dc3e90b0d 0x148e2d3852189e6)) (q (w 0xd7c19e82ad08f9 0x176c2e1452586b6 0x14a618d82c08a4f 0x79e0f381db02fd) (w 0xa2a2a1c0cb08f9 0xeb430c454984d2 0xc4c18c82c2875b 0x24e04980fa8627)))) (q (q (q (w 0xfda2a5c1e70b51 0x8922abc4d30ac6 0x1576065855b83fa 0x89a0bbc17709f1) (w 0x19c04244f98296 0x150a2b5c0730ac7 0x178c2ec4543819e 0x15e62ac854d09e6)) (q (w 0x118a123c4f7048d 0x14415f45818886 0x161601e866a8b07 0x11822b4c5690819) (w 0xc9c04445878886 0x15bc206458980f2 0x164631582c08b17 0x19b4073459d8786))) (q (q (w 0x18662f184628bb3 0x5fa315c27309a9 0x16720f4c1e903ba 0x16441df459d863a) (w 0x19ae12a82188b23 0x19b627e85cf0449 0xd12250c4a10cc1 0x117a330c3c10bee)) (q (w 0x117a1e0c3c10be2 0x1a408a468b8876 0x31c27382128d63 0x1ad616e82ca8d67) (w 0xefa35bc2410891 0xc741e146b98636 0x10cc1ad46bb824e 0x1afe03b811a8d7b))))))) (q (q (q (q (q (q (w 0xb6078802d01e9 0xbc420584430c19 0x178c1ac846508c6 0x5041ef46c18b9a) (w 0x17341ad414187fa 0x2e402d80ec87fb 0x92c0f386528d87 0x33406884828d8b)) (q (w 0x1344161852501a3 0xaac17984d88d8f 0xbce2f185cd0812 0x1a8226cc6c50d31) (w 0x143c15f46a1809a 0xda41b683448d8b 0x1b26069835c86db 0x188a365c1f50411))) (q (q (w 0x4a407046cd80be 0xec413685da8d9f 0x183e30782088da3 0x8622f4c3610bd1) (w 0x14842a04219827a 0x1b4e26e82088a43 0x104421646d5891e 0x1b5e3368280885b)) (q (w 0x72c14146d98482 0x1b7621d86008db7 0xd4a36fc1f50a31 0xfe41ef46e1872e) (w 0x1b9602680e48dc7 0x5ba373c3b10db9 0x49c32a46e980b2 0x1bae13b828a8cab)))) (q (q (q (w 0x442376c0db01d9 0xfe422946ef84aa 0x1bc60cf840488a7 0x1942307c60f068d) (w 0xe741e746518486 0x1bd613682248de7 0x1be606986f783ea 0x1bee0e8831f0849)) (q (w 0xdd2202c19d0809 0x7342124375871e 0x1bfe28e84228dfb 0xcb619680690119) (w 0x182a380c66901c5 0xbfc215470384c6 0x104c21544318862 0x182e233860a8827))) (q (q (w 0x8d2382c0bd01e1 0x17741134105820a 0xe74034810e846b 0x6ce0d984168e0f) (w 0x181220bc13d0421 0x764215460583aa 0x10ae22c863f0822 0x1c2613882730c19)) (q (w 0x654385c01f0289 0x120a0cac3df07ba 0x892386c09f014e 0x17342e780d30bba) (w 0x8c6118817e8e1f 0x3c2388c2450895 0x13e409c471386c6 0x122c24084b901ae))))) (q (q (q (q (w 0xec430444b989aa 0x17ec1ad471584da 0x1c5e05d86ae8bf7 0x118229fc53f06b5) (w 0x109238cc26d09da 0xb8c153471b8636 0x10ec1d8845e8e3b 0x1c862cf86008e3f)) (q (w 0x1142391c3810bc1 0xd8c077472588ce 0x1ca611b82068e4f 0xf5a395c1d70d19) (w 0x110428c472d85fa 0xb9e17386f08e5f 0xbce18883b505e5 0x1bc61bc837f0585))) (q (q (w 0x122a381c39f0e05 0x6b4115873189ea 0x111c2e0845f031e 0x12142e885190b4a) (w 0x7f406a85c30a72 0x8ac2454733866a 0x170422f818f035a 0x12142e885a5088e)) (q (w 0xab406b835d0a72 0x126e24c849b08ee 0x17040c7822b0c55 0x12142e885a5088e) (w 0x63c245462b8a72 0x9cc247858d088e 0x2a239ac21d0456 0x118c2cf85190406)))) (q (q (q (w 0x11f424183d90e6a 0x126e24d80d701a6 0x102426980f906e1 0x9cc24a856107ea) (w 0x170422f818f0456 0x17442d284a9088e 0x14e4242853b0c56 0xcd4399849b0b86)) (q (w 0x123a07cc2970536 0x35410e848307b2 0xd641ad85c1055a 0xd121b8c5cd0bc6) (w 0x1634295844b01f2 0x3e619a829b06e2 0x9cc0c787310871 0x111c225821d0456))) (q (q (w 0x178c2cb835b0b82 0xd0c29586170b9a 0xd0a07cc33501f2 0xb8c22c421d8a5a) (w 0x173c2e6823486e3 0x126e1b283d0846b 0x14b607085d70b85 0x89a2ebc0d301c5)) (q (w 0xd0a315c0d503fa 0x17442fa83850a5e 0x11dc24c80a88a5f 0x1cb639683d08153) (w 0x34c06a80d70151 0xca41ce83d28153 0x6940d584248e63 0x7d4336827e834b)))))) (q (q (q (q (q (w 0x66c118466d84da 0x4740878111036e 0x166c232419b823e 0x11041d9845e836f) (w 0xecc1da860c8463 0xcac19282ca8b37 0x1cd605680068e67 0x1cde05680b9000d)) (q (w 0x130624084c10299 0xb0a39cc4cf0a8d 0x120425d473b8e1a 0x184079473d8272) (w 0x119239fc5ab0b52 0xc6c0db4741876a 0xeac1bc8660836f 0x1d16069852c8e87))) (q (q (w 0xae23a3c4830585 0xdc23a4c30f0556 0x67408a42e185c2 0x15141c34371833e) (w 0x3c39e4387899a 0xf6239ec2070412 0x1d1a3a5c2ad0e1a 0x34c112474d852e)) (q (w 0xc4158474f83ea 0x1d4627a84d08063 0x1d4e21d83b101f1 0x38a3aac0a501c5) (w 0xfc43064757894a 0x19c633882088eb3 0xf723adc0d306bd 0x14623aec3df0e16)))) (q (q (q (w 0x2e4076475f89ea 0x1d8e06a835a8ec3 0x2a61a180110151 0x12222f6c5ed04fd) (w 0x1440b044898702 0x1d9e1d883be8ecb 0x3241fe47698636 0x17662ec828487fb)) (q (w 0x148e2ed85dd0a45 0x177613680d30dba 0x8222f9c5f3040d 0xec43ad476b846e) (w 0x1db624a85608eb7 0x4c23b7c09d01c5 0xe1a3b8c2c3096a 0x144160477385a2))) (q (q (w 0x122c0a5847c8eeb 0x1de60e6827e8eef 0x11223bdc3670699 0x122a3bec43f047a) (w 0xc4c1e1477f8816 0x133c2a383888f03 0x1e0e1da83b30a8f 0x12f23c2c2d50a8d)) (q (w 0xb442134787892e 0x1e1e3c3814c8f13 0x1e2e137826b09a9 0xd4a3c6c3350a5d) (w 0x31433f478f802a 0x1e4605d87128cff 0x1e4e24a84f70491 0x11f23b0c05f0ec1))))) (q (q (q (q (w 0x55c103479581ae 0x13cc246827f0c7a 0x5415341578a0e 0x1e660c784268f2f) (w 0x109236dc12b0db5 0x1d02175c2f505d6 0xac0ae47418f16 0x1c0e23387028f37)) (q (w 0xd1c1ae82b301c5 0xe7c24d479d866a 0x13523d0c46b0f3f 0xaac3a347a383f6) (w 0x8b424747a58536 0x1cc02a8038845b 0x4d411f820e8073 0xbc422082c28f4f))) (q (q (w 0x123a3d4c46508c6 0xa5c3d2874b0882 0x1602247c09f066a 0x4d42ea458184e2) (w 0x120c1ec47ab83ea 0x110c11584628f5b 0x151415584cc8f5f 0x1d422a2c2d50712)) (q (w 0x70424547b18556 0xb641fb47b3838e 0xe141be84d087ef 0xa5c15687a48f6b) (w 0x96012879a8f6f 0xd74014802302b9 0xb643c44023804a 0x9617583690a8e)))) (q (q (q (w 0xaf204ac0d50129 0x156a175c2ad0082 0x7ec116455b81aa 0x91e24a8246845b) (w 0xa2a3c4c0c901e1 0x11323cdc2770c0a 0x60c13f47b98482 0x13520c1c2070e7a)) (q (w 0xd723ddc239047e 0x74402947bd855a 0x1ef606b87bc80a7 0x45c31f81d70109) (w 0x1efe032810f022a 0x1f060ec81e502fd 0x19c3e1c10102fd 0x1f1631f81150222))) (q (q (w 0x66a3d0c33f0f41 0x1bec09747c781fe 0x18fc34e817e8df7 0x1f2e0d4814c8f93) (w 0x47a315c62b0ab6 0x1e6a019c1210066 0x9dc019479b8202 0x1e6c08840338f36)) (q (w 0x1bb23cdc28b03c2 0x3643e346ed80b2 0xa4c0f082768f8f 0x181435447cd851a) (w 0x1aa63e6825b049a 0x3243c847cf88d6 0x1f4e0d5814c8fa3 0x11823a6c29b0e99)))))))) (q (q (q (q (q (q (q (w 0xf6439747d58816 0x6360c682068e5f 0x27c053847d0f69 0xf723ebc3470686) (w 0x1f4c23247d987f2 0x120c39747d38c7a 0x14a2397c29b0e9a 0x63c12347db8022)) (q (w 0x112c223822b035a 0x10ec1c085c10d16 0x1f7e09d86628fbb 0x3643f0c0db000d) (w 0x169436e87dc81b3 0x170c29c84850ba2 0x7ac2d447dd8762 0x1f961dc82ca8fc7))) (q (q (w 0x1f9e1d886d10b85 0x97c0ec865702d1 0x4f420b84e7049e 0x4f405d821484bf) (w 0x17741d4849a8fd3 0x9ec222833f08e2 0x12143ce47eb8b56 0x13c42fa84a30fdb)) (q (w 0x42c10a47ef89d6 0x97c108813d0fd6 0x42e2db813d0fd2 0x1bb4076805f000d) (w 0x34c3c885aa84bf 0x42c1de87dd0192 0x15c2b5410b867e 0xbcc15586c48ad7)))) (q (q (q (w 0x4f412a82108d8b 0x842085c10b0b66 0x8462dd813d04c6 0x84234bc2630d2d) (w 0x94420b410b8216 0x6c60b681710362 0x1da2108c3810ea5 0x14dc3b442518bee)) (q (w 0x6c609e81b0882f 0x5a60a781d702d1 0x1c720ebc7570a81 0x761f083df003a) (w 0x1d620f1c1e30ad5 0xe74165453787de 0x42c2d7438f871e 0xd1c00587008217))) (q (q (w 0x6ae0d584608ad7 0xbb621382ed0841 0x744250c4a101c9 0xa5c2a345f7809a) (w 0x17de09285f68a8f 0x17d424287bd0fad 0x149c27584f1076a 0x1bb60fa826d044a)) (q (w 0xaac36e86270c95 0xcd43764701876a 0x1c7601f80e28ddb 0x1d3a3a9c40707cd) (w 0x14623abc0d30fde 0xa5c1da83b30ea2 0x894376852709d6 0x9b421d81f5066a))))) (q (q (q (q (w 0xf2c1e487c68ddb 0x1d323acc0f104be 0x1b741a38791876a 0x137427285e30c2e) (w 0x26423f820906fa 0x35c06a85ab0eb2 0xcd437680c901a6 0x16aa23fc1f50482)) (q (w 0x1f7604c80a50eb2 0x60a23fc47f0215 0x1d323f4c507091a 0x16643eb864506fa) (w 0x35438087e90a6a 0xcd413686ed01ae 0x1e72376c1f50482 0x13942e684a30c2e))) (q (q (w 0x1fae2e587d789ba 0x11fc2dd47f1814a 0x29406987ea88ff 0x11fc13d84728fd7) (w 0x11fe0aa86ec88e7 0x1e6c08cc1190221 0x53c09f81668ddb 0xf2c37682890d22)) (q (w 0x36402f80b90d9a 0xa2401946ed8b6e 0xf240a886e903c2 0x2b4003805901e6) (w 0x16cc37687610eb2 0x452019c4730b6e 0xdf430646e985ce 0x4c2b546ed870a)))) (q (q (q (w 0x9cc24a84b70272 0x1fbc3eb874f0c0e 0x34c3f8823d048a 0x55419a85ab014a) (w 0xce2dd80330216 0x17042a4c2370a91 0x17442d2856b8896 0x170c0f68539090a)) (q (w 0xef421d83b108de 0x1e6e2dd83810b66 0x1e6a3f8c6cd01b1 0x1e6e23980330192) (w 0x185c2f185970ad5 0x1c4c04c83450a56 0x7b421d8335067e 0xe041de846f0762))) (q (q (w 0xcc3cd85ab0b76 0x112a2b5c4730b66 0xec42e081ed0a92 0x16cc1de846f0876) (w 0x185c2cb852b0bc6 0x16ec1c080a5068a 0x42c019856b066a 0x1db41fa403388e6)) (q (w 0x1526318841e88e7 0x14a41e180430259 0x14c42fa85150a9e 0x12d43868483068e) (w 0xdfc1bc86f10f4a 0x10e155831b066a 0x16cc085847f0b75 0x15ae19182ca88ff)))))) (q (q (q (q (q (w 0x1cc40cd83d30206 0x19142f286e68337 0x1340e885d88bcb 0x16e42d485d9824a) (w 0xedc16583290656 0xd941eb83d10e5a 0x92c3e6432981ba 0xcc23f86530c0a)) (q (w 0x92e081810e8067 0x11fe1ef81330419 0xa0a302c2a90ea5 0x4ac2ce46318df6) (w 0x324079873f0076 0x16761d885ab0fce 0xec04c865d0a51 0xcfc3f880f30e26))) (q (q (w 0x7ca32ec3bd066a 0x5b40b88663029e 0x3a4075813f0f7e 0x2c15e40eb81b2) (w 0x8e427985150baa 0x183c29a8531047e 0x7ce0fa8615068e 0x1d3426e85cf0ab5)) (q (w 0x1c30a820b0042 0x1d8400e80ad0266 0x7d419a833f0eb2 0x9b41da83b30fba) (w 0x178c25e87d28bab 0xa6c26e80030b9e 0x9b40fa86150416 0xa9c002825e8df7)))) (q (q (q (w 0x4cc1f0863b003a 0x149c06b80d50df6 0xcd419f87dd0baa 0x11ac2d9826d02aa) (w 0x1b32002c10b0066 0x1406c839f01d6 0x16019846b08ce 0x167423a82950fb1)) (q (w 0x141b185b704f6 0x97e19f85ab0066 0x113c20081650dd5 0x3cc14a83dd07c2) (w 0x11a42dc87f10cba 0x16dc1b1825f0b66 0xcc2d5833f000a 0x1c4c3b08734800b))) (q (q (w 0x4ac0e8828282cb 0x1c3418a82c283a3 0x714205863084bf 0x168c26085070a3a) (w 0x9b4300862d0b4e 0x1f4a23ac47d095e 0x107a2cec4eb0b3e 0x14641fb82d108b6)) (q (w 0x15941618343047e 0x1c343db81830e96 0x121427e87bd06ba 0x13bc27885cf0a3a) (w 0x11140aa8335044a 0xed413681f50066 0x27c2fa85fd0766 0x144c20f45658216))))) (q (q (q (q (w 0xb64168845b0572 0xf6416183430a32 0x35c1ab870d0e9a 0xed40fa83350aca) (w 0x42c04f85f50766 0xd1c2a38344883f 0xcd42fa841f08b7 0xecc1da8033088a)) (q (w 0xae412f81f28a27 0x156c3de83570e9a 0x13ac2888539044a 0xcd41da83b30a26) (w 0x7ce136810b03ea 0x13042d1851d0349 0x12f413686430fa6 0x14c21341a58006))) (q (q (w 0x13bc28a851d0582 0xd0c16c82d1034a 0x17d40fa872f0586 0x29c23b84910e1a) (w 0xaac32081a480a7 0x55419a80530622 0x9b429380d501ae 0x11042ce810b014e)) (q (w 0x29c0018475097a 0x35c08581f502aa 0x14e136852701aa 0x824105823f0271) (w 0x97e1bc87b6834b 0xd1c1a2854506b9 0x13ac27885f5090a 0x11d60fa8335044a)))) (q (q (q (w 0x742248c5210b85 0x746190812b0bde 0x9f417b87430f01 0x16da190c335047e) (w 0x12f62d9846b0762 0x12f2289c5f508b5 0x16dc23385b903e6 0x1d02290c3b10066)) (q (w 0x1e141c484090a3e 0x147e2cf84628713 0xe24204823f0ce1 0x16941a382d50f0a) (w 0x1f5c29c84850bea 0x29419a85c30bd6 0x16e4085844501a6 0x16dc23585b308ce))) (q (q (w 0xe2600285210066 0x1e722a2c4410c01 0x12942fa853b01a6 0x15142d3859f0b42) (w 0x16dc23585b30712 0x42c00280a50066 0x4a429643898a42 0x9cc0bb452d814a)) (q (w 0x181c3d781890492 0x12342d287eb0bb6 0x14b42e18541090a 0xad41e14177888a) (w 0x17342a780e70cde 0x14d429585f5094a 0xad43178346856b 0x191a15ac33507f2))))))) (q (q (q (q (q (q (w 0x19ea2a2c5f50a9e 0xacc06883590626 0x1edc1ac400d801a 0x34073849d0b9a) (w 0x15141a380cd066a 0x4a43a182b50b72 0x5da006c335014a 0x14841c480cd81a6)) (q (w 0x16019810b000a 0x16ca094c2ff0595 0xc3415c41778f9e 0x14c428a839f07a6) (w 0x3aa15ac5b7068e 0xe7c1e8827b0e4a 0x107c2dc40eb8752 0x3ac37b84eb0336))) (q (q (w 0x16ac04c83a9073e 0x16dc0858033000a 0xecc136847481d7 0x111408580eb0713) (w 0x7cc2dc40eb8066 0xea404c839f0336 0xcc00285b70192 0xdb43c8419b81d6)) (q (w 0x12ec0d284e50c2e 0x66c15a829b0902 0xd5c0fa80d701aa 0x55419a83a901d6) (w 0x3ae01980050216 0x66e0fa826d0921 0x452029c0eb00a5 0xa5400d860f046e)))) (q (q (q (w 0x18ec00e83e1054e 0xcfc37d813303e7 0x7d40198155066a 0x16e402982b58216) (w 0x66c06a80d70e4a 0xcc08580eb0b6e 0x5dc2db8033073e 0xec4029c0330b6e)) (q (w 0xcfc04c872681d7 0x18406483bd02ef 0x11442dc81d10b52 0x3ac01980050fce) (w 0xad42d5826d00a6 0x1f9c06a80d701d6 0x1f04209419b80a6 0xfe422982530c7e))) (q (q (w 0x1f9c064817684a7 0x16a42d58061077a 0x1412985b903a2 0xe54165826d01d6) (w 0x14c019819b074e 0xefc18c86c082ef 0x178c2a7823f075a 0x14d429585f50fd2)) (q (w 0x94c2dc8177068a 0xddc1d383950596 0x9b406b80d50336 0x1401981550fce) (w 0x42c02981f501d6 0x1aa42d94053866a 0x14e002803300a6 0xca2075c0dd0f3d))))) (q (q (q (q (w 0xb2c1ff8459046e 0xcfc07583b9076e 0x42c02980a5000a 0x3ae2db8033073e) (w 0x3ac1d8800d0a59 0x3608580530066 0xea406e833f0935 0x3ae2db839f0b6e)) (q (w 0x8ac0bbc1890f25 0x89c2e586070352 0x12442a084f3091a 0x7d406980eb0b86) (w 0x14c0028033088a 0xa3a075c00d0216 0x124409382690fc6 0x34c12e83b10e8a))) (q (q (w 0x342d980eb03ea 0x42c0028053014a 0x13cc37b40058066 0x363de80d70a82) (w 0x183c36a829b0f59 0x14e13b828c8067 0x18da075c1370f55 0x137422085cd0f6e)) (q (w 0xcd4104860f0066 0xd1412f83468067 0x13942e686170c6e 0x3aa085c33509ba) (w 0x14d429584f3045a 0x10e424283588337 0x9241bc84430f6e 0x13dc0cd8345068e)))) (q (q (q (w 0x4dc241847707b2 0xcc085820b0312 0x7d41d880d501ae 0x5dc1054033866a) (w 0x9cc2a0848d0412 0xcc24885c304e2 0xd12019c3b103ea 0x1eb40cd41778c22)) (q (w 0x1234104820b026e 0x13220cdc1f50a6a 0xac20d4c14b055a 0xa5410e4037806e) (w 0xcd412883448457 0xa4c1308276845b 0x2943ab4249851a 0x75e0eb85c284a3))) (q (q (w 0x5fa129c0eb0415 0x96c170425f80f6 0xf7c00f870b054e 0x14fa130c3f907ba) (w 0x92215ac0d70296 0xff4078424984ae 0x8aa170c0990a9a 0xf8c027831f06ee)) (q (w 0x10040c885a908aa 0x97414980530d32 0x16e400285ad066a 0x1419f81ff04c2) (w 0x64438b85ae8323 0x102c30641918b56 0x1da4170822c8457 0xfb422b4293866a)))))) (q (q (q (q (q (w 0xc6c29e851d084e 0xab406a804285c3 0xcd4170863706b6 0xa4c12e81bf06ee) (w 0x11ac2db833f06c6 0x64425e84690b72 0x2643c440438b56 0xa2c13480330a4e)) (q (w 0x16b42d5825d0086 0x11142db84bd000a 0x644235833f06c6 0x2cc016868e800b) (w 0x16bc12b80bb0d2e 0x6442358363000a 0x16b2002c33f0b56 0x1aa4130402d8d52))) (q (q (w 0xb2019c33f03fe 0xb601985b907d2 0x1fc4079805902c9 0x16e41b183e90b5a) (w 0xcfc016846908d6 0x72016c0050b56 0xce2d68219027a 0x11a4124404387d2)) (q (w 0x16bc12b80430b72 0x16002833f005a 0x942016c54f077d 0x1aba021c28d04d2) (w 0x97402140b38132 0x16da021c0050b5e 0x142d784bd019a 0x75a021c04308d6)))) (q (q (q (w 0x2ce06980510166 0xea41d887a10b6d 0x1402180dd0166 0x10c12b833f0066) (w 0x77c34640058b66 0x40c03682ca8067 0x1812021c111022a 0x51c1f3406d828e)) (q (w 0x1884066c4070167 0x18dc33384650552 0x14ac27985cd0bc6 0x59613683b10a6a) (w 0x7c15383a708ad 0x1d741ee83df04ca 0x43200fc3f9067e 0x17340114191833e))) (q (q (w 0x1eea011c70d0996 0x75e0a4819f8902 0xc4c2a983f70dfd 0xc843a186610ac2) (w 0x9bc13e849505ee 0x8fc1d88445066a 0x198210cc0050472 0x9f417b84090de2)) (q (w 0xec419a823f0432 0x866002826f04d6 0x1bf421082d30aad 0x1c404082828493) (w 0x11e40d784fd02b6 0x52432184ef0b9e 0x11f43dd84930816 0x1c613681cd0902))))) (q (q (q (q (w 0x922040c63f08a9 0x14c4246851d0f4e 0xecc22d81cd0a6a 0x7d424741af876a) (w 0x153415685f50686 0xcd43b484170a9e 0x3f61b780fc8493 0xde417587490e75)) (q (w 0x196212bc34106fe 0xeac3a687b70082 0x95c1a183bf075e 0x15ec2fa86290aaa) (w 0xfa419a85730aea 0x8a020c09f0636 0xb0c28b850f026a 0xde412b84090aae))) (q (q (w 0x92437e842706fe 0xfa422283350082 0x8e002831b039a 0xc4417984090d25) (w 0x92618a82b88083 0x81a0e2c1c50f75 0x2e432f4257826a 0x111419a81ae84c3)) (q (w 0x8ac0db41af800a 0x8b410c837f06f2 0x8e411f80410762 0x1dd409741b7800a) (w 0xa5c18a82830d46 0x166c28385150966 0x117429a85310f76 0xecc0d7845b0816)))) (q (q (q (w 0x8e411f8041088a 0x7341f48335036e 0x110439041af800a 0x66c1a3845b0e5e) (w 0x9b415a852701aa 0x6dc020844503ea 0x6bc0e683e9066a 0x16b400f85b9000a)) (q (w 0x17b4104419b8b5e 0x66c0d7c1f504da 0x16b400281cd0b5e 0x1a0cdc01f0b72) (w 0x35c0d441b780aa 0x10419a80710353 0x80c10281cd07d2 0x7c2dc85ad000a))) (q (q (w 0x16bc0cd809f014e 0x9418a87a880e3 0xec1a182bd0582 0x178c2fa86290a3a) (w 0x140c076870d0e5e 0x35c27e84ff0a02 0x9b4336827f0192 0x264222833503ea)) (q (w 0xfa40208071013e 0x7c2dc8023039a 0x2942d580050b5a 0x25200fc5af0336) (w 0x10ec07c402383fa 0x6000862a804b 0x84a038c3110d89 0x8a04ac263018e))))))))) (q (q (q (q (q (q (q (q (w 0x2b43e34023867a 0x80e02885d681f3 0x86618a80490e8d 0x4cc19a81650cc9) (w 0x8ae1db87e482cb 0x35408581650415 0x16dc00281f50fce 0xe24293410b8b5e)) (q (w 0xcfc0f9416584da 0x1bec14b878283e7 0x7cc099861502ee 0x3540fa8155066a) (w 0x1114002816501ae 0x42c2d7839f077a 0x63c210410b8336 0x5de03b812082cb))) (q (q (w 0x16ac069826d0a4d 0x1f443f3418f800a 0x63c085833f0b6e 0x63e2db80050762) (w 0x17fc0d8863b0f2d 0x63c381810a8337 0xacc0af41b18b72 0x1cbc29d821f0c96)) (q (w 0x169c2cf85a10996 0xcd43a684410c02 0x9b429380d701aa 0x876024821c83e7) (w 0x119415480cd0445 0x17342f1864b0cce 0xd1c29a852b09e6 0x104136833503e6)))) (q (q (q (w 0x140d883e9039a 0x145412482c2819b 0xd1c02485310906 0x35c1ab874d0d4a) (w 0x7ce1f4833501aa 0x87210fc51309d5 0x1814230421d862a 0x14ac2e685e306ba)) (q (w 0x51c0a5874d068e 0x156c1128229086a 0x3341d981f3043e 0xef41368335088a) (w 0x140e68041031e 0xaf2066c1b107d2 0x63e1f482b90432 0x16b40cdc13d0335))) (q (q (w 0x336085833f019a 0x12e02581250941 0x84a085c22b07a5 0x6c6066809904c6) (w 0x1474277401f803e 0x2643f8871283e7 0x2942d5833f06c6 0x66c00f80cd0b5e)) (q (w 0x1c920cdc01f067e 0x13f40c14219873e 0x190c27585cf0bfa 0x9b40fa84c10f76) (w 0x1f240d1800d0902 0x29c04f8155066a 0x7c0cd87df073e 0x16bc00280cd0132))))) (q (q (q (q (w 0xe7c21540058362 0x1cf2006c46707f2 0x182a00fc1750472 0x135a066c3f9032a) (w 0x10442174175816a 0x65614a83e48307 0xa0a0cdc2d50539 0x6c63c58281038a)) (q (w 0x71603280c50229 0x40c08b8733010d 0x48c17e808a810f 0xe84165411780f2) (w 0xac41f3421f8722 0x8b60e4878a8447 0x60a124c13f0ce9 0x119c04081ef065e))) (q (q (w 0x21e03280868103 0x60e140822d0509 0x10d40fc87d5033d 0x67e107820b04fa) (w 0x18fc13f82690d35 0x5a410081c902fe 0x12dc09981a50272 0x1f7c0aa8477033e)) (q (w 0x60c0b987ba8273 0x13020c1c4810362 0x1b42fd419f867a 0x6963ad823500db) (w 0x4e20d8c0b50cf1 0x5b40a88007011e 0x82c11b8133038a 0xe6404085b90412)))) (q (q (q (w 0x17f427e85a70b52 0x1bdc27585cf09e6 0x384071803b03ea 0x1342da85b301a6) (w 0x34c071803f008e 0x1bdc2d94081800a 0x34c040849d0b9e 0x34c36785b68103)) (q (w 0xd6c139819e811f 0x34c2e6870f046a 0x23e04785b28273 0xec43ad86050bf5) (w 0x89c37b81470b62 0x12742e785cd0bc6 0x7d40698081011e 0x17342f181a48103))) (q (q (w 0x1152047c3b101a6 0x5aa0b6c39908d6 0x93410786570266 0x118a0b5c23704b6) (w 0x16d20cfc4f30b4e 0x8a0b6c00502da 0x1dc260812101ee 0x4e411383a904ee)) (q (w 0x68c26e84e50b9e 0x5b412d86ab02d6 0x7d40aa85a903d6 0x13406980e30076) (w 0x34c071803f008e 0x17f43b584548047 0xe640fa8023093e 0x8e002846b0b6a)))))) (q (q (q (q (q (w 0xbf40de87c30241 0x1a4234833105fe 0x9dc042808b08aa 0x1c0a881e300e6) (w 0xe940e281b103d6 0xec09385a904ba 0x16d406980e301c2 0x3de01185b7000a)) (q (w 0x16dc07b808f0939 0x8e2d780810046 0x16b427884a30405 0x8c2d980d30dee) (w 0x11ac12e84548103 0x142da808f8732 0xd6c19e825281ef 0x89c0a583b104e2))) (q (q (w 0x173c2e6874f03ea 0x34c24f849d0bfa 0x3dc2db81218406 0x16bc04080230b5a) (w 0xc41f340238b56 0x20614f82ca8063 0x28406f803d0305 0xbc42b4403d8136)) (q (w 0x37e1af85fb0a4a 0x17ec1ad81ad0b8d 0xe9431c40df81be 0x1c39481b08273) (w 0x1cac0b480570266 0x7d412487df0f92 0x1ccc27585fd074a 0x16d437b83a90272)))) (q (q (q (w 0x34c2fb85a9000a 0x18242db826d0b72 0x169c278848504da 0x1c5406986f709e6) (w 0x13c427984850b4e 0x4e606985b30dee 0xf40ad814b03ad 0x19b423c84fd040a)) (q (w 0x1bdc0e684ef0b9e 0x4e42d985b90b5a 0x26c05080d30132 0x4e60698714807b) (w 0x4e42db800d0199 0x13c427984850b4e 0x16d42d983a50dee 0x16bc0698005007a))) (q (q (w 0x4d425c400d8046 0xe94047877a807b 0x3404c80050b6a 0x13b4304400d8046) (w 0xec413686f70da2 0x17342f180de8047 0x3361f48774811f 0x16aa01ec1f50079)) (q (w 0xcec1ad40df801a 0x2aa0a5c3b30273 0x1dfa055c4770932 0xc54213842507e6) (w 0x1d8a0adc4d10f66 0x2440554169867a 0x9cc0a4863c8123 0x5ae1b087048157))))) (q (q (q (q (w 0x4a20b6c45d02d1 0x3043f0412985ba 0x35c27c41838162 0x75e17b858a834b) (w 0x48a0f1c4b5025d 0x1dc08b811b0c4a 0x13602685a8822f 0x1d3a0fcc4370c6d)) (q (w 0x137c10142018d0e 0x8b604c80e2840b 0x3b2124c7390715 0x114068425380aa) (w 0x77e0ef842c81a3 0x98e22f81ad0819 0x1a8c213819502c1 0x1e520cac1cf009e))) (q (q (w 0x26c241426581aa 0x7dc00f426b8142 0x50c15283e2803f 0x9be23485b283ef) (w 0x9f60fd85370891 0x1ada142c1490eed 0x178c2cc8461083a 0x8240d784dd091a)) (q (w 0x1c6a0d7c43b03ea 0xb5c1fa429387d2 0xace09583c28563 0x2841428543044d) (w 0x1fb215ac1f50136 0x184a160c4a30c2e 0x9e214dc1370536 0x5c03741b98372)))) (q (q (q (w 0x166a00bc1130222 0x412089c2430476 0x91412b4105849a 0x95e0a18674849b) (w 0x13f20cac31f0329 0x7d410042798c32 0xb5e19586f28403 0x161a16ec2ab06bd)) (q (w 0x9cc29b42e184e2 0xa5c1f785c485d7 0xbf61cd8352852f 0x112a189c38d07a1) (w 0x7d436c431986fa 0xa5e1c282968643 0xbf2194c0510ea9 0x10cc1ae42fd86c2))) (q (q (w 0xb7e16f86328663 0x212102c1f50409 0xf72042c08d0602 0xc3c33e430187f6) (w 0xa40724341875e 0x8f41424029807e 0x43c119811486bb 0xb3e167829c8467)) (q (w 0xbf21b1c3930699 0xe6c1a642fd817a 0xdbe14f86e086db 0xde624b84ad025d) (w 0xefa1bfc4090dd9 0x7ec14243898ba6 0x9c413982468717 0xe4629185c0848f))))))) (q (q (q (q (q (q (w 0x194c34a81dd0d21 0xfa40e38426872b 0xec406983908733 0x80c33485e0873f) (w 0xe9e04083008743 0xfe023803f08f9 0x118a123c26d048d 0x3043c7426384c6)) (q (w 0x3be05e80ee875b 0x1b92125c3930495 0xb3c15e4127824e 0x1cc04442bd857e) (w 0x79c348865a8113 0x9b436d41db83b6 0x1e2c16c84d283cf 0x1184224844b076a))) (q (q (w 0x178c2cc82310d16 0x8c621d84dd091a 0x50e0a182a307c5 0xf72151c4cb0ec9) (w 0x142da42cf8102 0x36e06d8252875f 0xf4a129c4370f79 0x1f2c11343e5865e)) (q (w 0x61c22443f3844a 0x1a2a0c3c24304fe 0x2320d6c5c1035a 0x9d408241db83b6) (w 0x3be1b080ee820b 0x12a13ac2ab0681 0x29c14d404b8396 0x56e1f4815a8397)))) (q (q (q (w 0x9214dc3230615 0xd321a0c37d0766 0xbbc38443f5816a 0x1734364874f06b6) (w 0x38a177c0d30b9e 0xa12022c0450146 0x7ec21a821b030e 0x9b4112822903fa)) (q (w 0x86e1db83128147 0xc4e34484e90451 0xdd21fbc3b30f21 0xe342f443758206) (w 0xff628386da871b 0xd1419b83390e99 0x34407343378692 0xec40d640d181c2))) (q (q (w 0x39e2cd868a81c3 0x8920d6c3b10bb9 0xce62e785cd0cee 0x79a150c2a106a5) (w 0x15620f3c5a70a0e 0x79c373434987fa 0xefc169844683cf 0x97434a42d38706)) (q (w 0xe661f8839887fb 0x1a7a067c0cf0e39 0x11f40ad43f18706 0x7ec138822e881b) (w 0x94c0d244138886 0x94e1c98680834b 0x42608486bf0d21 0x19242fa841b0059))))) (q (q (q (q (w 0xa82016c381068a 0x7f41c542a1872e 0x31405a800683fb 0x9342bf8710818b) (w 0xdd61db8374868b 0x1a721c5c23d0d95 0x7760ee81e90d22 0x65c1ef819d0321)) (q (w 0x14ec0fc82068323 0x1c7c2d385a1091a 0x82404d873c832f 0x7a60528722833b) (w 0x1ada0fcc5e30e3d 0x6c400343b78afe 0xcac1eb4417838a 0x10cc1db82088657))) (q (q (w 0x7e21dbc241086e 0x7a4052852b005a 0xb621d83b1066a 0x4d41c2837d05dd) (w 0xca410283a1093a 0x34c00285bb066a 0x2dc10b41e9814a 0x4e61d58138816f)) (q (w 0x7e62d780c70cd5 0x1b2a16ec2dd0d8d 0xab41af43298482 0x10f41c443a181ae) (w 0x6fc21143ab86f6 0x2a439141bf8516 0x167c12085f50fce 0xe0419a86e70bca)))) (q (q (q (w 0x1c343da83368153 0x17d436f83d909ea 0x146c0b98532866f 0x8940fe822882e7) (w 0x55e0fa815683fb 0xda416c82f502e5 0x191435b86dd08c2 0x10ec0ab85990b4e)) (q (w 0x9141ae41578482 0x55e136815682e7 0x9f2109c2130b5d 0x178c2e882250faa) (w 0x9fc27e84ff0b9e 0x28a13ec26d0876 0x163424e84f3008a 0x1b2419c854109fa))) (q (q (w 0x28e19a826d01a6 0x16ba13ec1cd04f9 0x102429b4095812a 0x111c175846085eb) (w 0xb8421d85970b4a 0xb8629585e30c2e 0xbae21d87190ded 0x1b2a1aec4090e11)) (q (w 0xbba1ecc4490afe 0x3f423d42ef887a 0x4dc01e8525067a 0x135415a84a9040a) (w 0x89c0a485cd0916 0x3f60fa80d30b9e 0x1b2c1ec82ef09b9 0xba41114205876e)))))) (q (q (q (q (q (w 0x11220a3c147080e 0x3f20c6c245031a 0x122a07ec1f5049a 0x7d412686cb056a) (w 0xad61cd83f48447 0xcaa177c26d0641 0x9542d74321873a 0xcae1cd872c84ab)) (q (w 0x11e02380a101c5 0x94c125825900dd 0x31c2d7433d858e 0xe8c14f8352818f) (w 0x2ee05d85ae86a7 0x3061b080c10541 0x16ba0f1c1e30585 0x30c2d74215842a))) (q (q (w 0x85e10b85ae8187 0x16ba057c0af0b5d 0x93c2d740bf817e 0x4f609e85ae849f) (w 0x16ba0a2c1ff0289 0x15dc2d742a189ce 0x99e13385ae873b 0x16ba1dbc6b30b5d)) (q (w 0x7fc00643f58dde 0x7de0fb85ae801b 0x37a12bc2570b5d 0x7fc11940df83fe) (w 0x50e0a185ae83ff 0x16ba119c38d0b5d 0x5042d740b7816e 0xe3613880ea8283)))) (q (q (q (w 0xdb2127c24f042d 0x1b41af436d86c2 0x1b62f185cd046a 0x3b2002c0050b75) (w 0x152c2b1441b8e6e 0x1e1a0bdc17b0b52 0x123400f87e9047e 0x107623483fc803f)) (q (w 0x107e2e685e30bf5 0x346068858504d5 0x178c2e683b10bf5 0xace18e82b284d7) (w 0x712210c3a30d61 0x1a120e2c3a504ba 0x10ec24682310b32 0x2a605480048463))) (q (q (w 0x173c2f181ab0c79 0x84400241ab84e6 0x17402b80068847 0xb1c19940578b5a) (w 0x10f418c405d8592 0x1e3436f87510593 0xcd4120843b0ba2 0xc5c04182ba8633)) (q (w 0x12bc268874d025e 0x180413283b306ae 0xa0413f86f70f7a 0x13ac28885390b3e) (w 0x29c04f831909fe 0x84421d83350482 0x61c15840838e02 0x16642b083470d6e))))) (q (q (q (q (w 0x1234266861709fe 0xdf41c284e50bfa 0x20c27086cb035e 0xcd4120843b0e02) (w 0x27e09e85ac8107 0x852053c1710b59 0x10d424340af815e 0x4f614086d709fe)) (q (w 0x16b20b8c2550425 0x2ec0b8405980b2 0x112c339820c82e3 0x6be05e836c830f) (w 0x177a007c00f0121 0x3740064091833e 0x67e16283a6801b 0x12016c02d0009))) (q (q (w 0x163c0844025804a 0x83638080048213 0xf2108c40b05e9 0x7842d6403d826e) (w 0x7960f285ac83c3 0x16b20eac1d50b59 0x7b42d641eb83d6 0x7be0f785ac83db)) (q (w 0x16b20ecc1d90b59 0x17c2d6406180c2 0x53e0a785ac80bf 0x16b20a8c1510b59) (w 0x4fc2d6413b8276 0x58e0b185ac827f 0x16b20b3c1670b59 0x5540a2416f82de)))) (q (q (q (w 0x18e0aa8062828b 0x5120aac09f07c1 0x84e1ee83e10332 0xae01580470981) (w 0x284071800b0415 0xac609d81668017 0x7960f281d902fd 0xe5c17ac09906a1)) (q (w 0x7ac0464317853e 0x128c071803b009a 0x7d4069820b09ca 0xd842d583170633) (w 0x27c09982e70c3e 0x67c2dc83e907c2 0xa7c1ee83ff058e 0x1adc15b8330862f))) (q (q (w 0x128c2cc809901c6 0x139424681ff0b9a 0x16ac069863509ba 0xc5c2d985bb0482) (w 0xb9c2018133013e 0xf841f483ed07fe 0xb1c0cf85b907ba 0x38e1b08397053e)) (q (w 0x7fe11b80c7042d 0x10f43dc82ed070d 0xf6428e85990392 0x138c2468241040a) (w 0xbd418c820b0b66 0x16ec2dc833f03ea 0xfb41ff82e70266 0xb3c30f815507c2)))))))) (q (q (q (q (q (q (q (w 0x67c14f82cd058a 0xe2c07e419f858e 0x80c24f849d0bfa 0x342dd83510132) (w 0xe5c14f80e3033e 0x361b085ab077a 0xa7c00680c706a1 0x159c0c3400d872e)) (q (w 0x38e21d844907da 0x59a0c3c04902bd 0x4fc33a419f827e 0x2fe05f82668393) (w 0x20e13680830009 0x3fc080825f000d 0x3b208fc11f0246 0x8ec1bc420380c2))) (q (q (w 0x97e0f6861a840b 0x1004133c13b07bd 0x16402f8006853f 0x64c0cc80a6856f) (w 0x66604c82028327 0xb2a101c1850f31 0x224045806900ea 0x1e416540758e66)) (q (w 0x10fc0fd822e8113 0x136c253849701f6 0x101410b40fb83a6 0xf7c1f0801d05c6) (w 0x53c0b741d3813e 0xb8c202416f83b2 0x8be03c838e83b3 0x188a162c09f02cd)))) (q (q (q (w 0x11a412f405f80be 0x4ee09d81a084bf 0x22619680890115 0xb2a045c06103de) (w 0x7bc1968089064e 0x93612684728343 0xa4e20581c10525 0xc3418e808b0b51)) (q (w 0x9e613c82808117 0x21403a8065000d 0x1a4165407580ae 0x15c3998075011a) (w 0x216137845080eb 0x1702009c0130539 0x178c342868b06ba 0x10ec2a7854d0ba2))) (q (q (w 0x195426c85a8811b 0x43a140c5ab011a 0x2d407f81b10212 0x4c050820a816b) (w 0x102c1bf4013853a 0xa7623683948213 0x87a05ac0b5000d 0x7b404283f90862)) (q (w 0x1b2a042c27b04de 0xe4c165421f8c3a 0x1f0c00b42c78746 0x8f4122848a802f) (w 0x2ac0f9829285c7 0x784348805283e7 0x11bc029c65303aa 0x3c405682b68527))))) (q (q (q (q (w 0x1b0c00340ad81e6 0x1a40ed40db81b6 0x47c0f0828a80d3 0x9dc0ea829081e3) (w 0x76e22a825b0d56 0x107c2c684dd01c5 0x53c03b81bd080e 0x7ac14782370d22)) (q (w 0x23413486550b52 0xec40fa80d30722 0xe0c2dc802d0b6a 0x37c2dd846f06f6) (w 0xb62d583bd06ce 0x53c00386910361 0xbfc17d83e702a2 0xdd404040778392))) (q (q (w 0x172203bc3d300ee 0x43c13b869102ee 0x99a071c1910222 0xc2c20a817f06e2) (w 0x1c16582af00fa 0x38c07f81010206 0x8ac1a58077079a 0x3dc0e4800d0c66)) (q (w 0x16dc1bb836500ef 0xbec1f340e3805a 0x187c02e83330252 0x1274116405d85be) (w 0xea4115806d06a6 0x34c026805d079e 0x7ac1ba807480bb 0xad4003815100ba)))) (q (q (q (w 0x16dc07b83770cfe 0x63408480e680bb 0xb042cb85a509ca 0x2941c2827304e2) (w 0x16e402e85b504a2 0x16dc07b85bb0876 0x16ac07180d303ea 0xa02016c5b3005a)) (q (w 0xec41bd838308de 0x16e406f85bb077a 0x17443be80fc80bb 0x145c288850f091a) (w 0xb6416a82d1019a 0x88c27a82e280eb 0x9c4279848d0a32 0xe442a0853904e6))) (q (q (w 0xe1c1d9836b0296 0x7d40f480d300ea 0x1441f480710876 0x37c2dd805d0b72) (w 0xb62d5802d0b66 0x1763a784ed0d59 0x1be203ac0df0b75 0x1adc066c59909e6)) (q (w 0xda41d8838705b2 0x1d42d585dd0876 0xc8411540e3805a 0x17642db85a90936) (w 0xcfc052848906ca 0x1114238837701c6 0x1d42d5824104f6 0x160a071c5b9005a)))))) (q (q (q (q (q (w 0x9c21b819d07d2 0xc4417c835f06b2 0x14ec31486510556 0x167c2d085a30ba2) (w 0x10241da82310d16 0x1d4120843b01c6 0x9e2dc85ab005a 0x1d3a016c22b079d)) (q (w 0x152435040e388ba 0x14742c98629063e 0x4c406840e78b2a 0xfc01582bc81a3) (w 0x9cc11380010016 0x39c06881f501a6 0x13cc2dc80e30d5a 0x178c2cc848d094a))) (q (q (w 0x12fc2c986290b1a 0x28436540d18a1a 0xc7c15d40e38d8e 0xac01f80290262) (w 0x89c00083f30026 0x7d4069874f04e6 0x13cc07180d107d2 0x17342cc848d094a)) (q (w 0x12fc16185930c52 0x133c25884d10a1a 0xcfc2dc858d05e6 0x165c2aa87690b56) (w 0x9c03a843b0896 0x62c25c40018b72 0x18d413880a10136 0x7d410f874f04e6)))) (q (q (q (w 0x1114319829505b6 0x166424684f30b2a 0xfbc166843b0896 0x1b2009c5b9062a) (w 0x4c000402981a6 0x601380750b56 0x17e4000864d0b69 0x9c2d5844b0b26)) (q (w 0xc4a000c0750876 0x70406982730292 0x1c24205805c8027 0x91411e83b50b36) (w 0x1494313868a8057 0x9cc023840905c6 0xa4048849d0e12 0x10ec2dc80d30056))) (q (q (w 0x403a85ab048a 0x1e1c01080c48053 0x6ac1138077069a 0x8f421d81f501a6) (w 0x8f407e839b048a 0x166424684f30b1a 0x165c2aa87690b6e 0x16e421d83ef088e)) (q (w 0xa403a80270b56 0xb82014c0010b66 0x1924295821105e6 0x16d405283350bc2) (w 0x16ac000823d0052 0x1d421d85b9004e 0x1734069814a8003 0x1d7c17140298b1a))))) (q (q (q (q (w 0x2440a582730a72 0xecc21d81f501a6 0x16ac014844b0676 0x403a843b004e) (w 0x90406686448003 0x42d58075004e 0x121400582dc8003 0x13ac27885fd0946)) (q (w 0x3600683528017 0x9e09385bf0d75 0x89c29f833b0015 0xb4c067818d0f0e) (w 0x163424e84dd0a9a 0x10ec0fa812100da 0xe7c13882730762 0x98c0a3868a8017))) (q (q (w 0x8415685a50c9e 0x149423e856f090a 0x13740c6848b05ee 0x28404d808f0b1a) (w 0xe7c13982710016 0x7d420c843b0762 0x37c2dd85ab0002 0x11b41ca80008017)) (q (w 0x16cc00585b70002 0x86348828a8017 0x2e2d580d30015 0xbba014c0570341) (w 0x2c03a85ab01a6 0x26c0c680fa8057 0x8040d385fd0ba2 0x9b433682eb09d6)))) (q (q (q (w 0x9040fa80d30df2 0x1d420c83b30876 0x2c2d5802b024a 0x10640ab402b8002) (w 0x2c01580750002 0x1d42ee85aa8003 0x1a000c0010016 0x53c0a8817f020a)) (q (w 0x2e0e483e70cc6 0xf9c06c816301d9 0x1a005c1c90016 0x2c1f380b102a2) (w 0x113c0df400b8392 0xddc0ed847f07da 0x13742a685710ed2 0x9dc005840704d6))) (q (q (w 0x16ec18d83af053e 0x1a0a015c5b90002 0xadc02c806100fe 0x36414f80ed04ee) (w 0xebc00081c90016 0xc1401b403f8132 0xfc01540378606 0x36414f8277006e)) (q (w 0x16ec1d783bd0392 0xae2d981f50002 0x8d40b485810509 0x4dc36985cd0bc6) (w 0xfe1d881f5026a 0x14a40e382d50e11 0x56c292804902c2 0x8940a585810ed2))))))) (q (q (q (q (q (q (w 0x11e428a851d0aaa 0x13942e785cd0bc6 0xfc10784dd09c6 0xec40fa83e90556) (w 0x123401f820e808f 0xec4023835f0a82 0x3640a98038807f 0x97413084170f8a)) (q (w 0x6543b485a906ee 0x1314287854d0ae2 0x1f6a01cc09907d2 0x14740ad85250092) (w 0xe3431a84e30a2a 0x8940a581690b02 0xe42e785cd0bc6 0x415482ab055a))) (q (q (w 0xec40fa83e9075e 0x362023c5bb007e 0x65401b85a9038a 0x145428e803904d2) (w 0x14f42e685db0996 0x4023835f0a82 0xfc1d883e9075e 0x16cc2dc85bb077a)) (q (w 0x60c07a402b8056 0x2142d9403981e6 0x9bc1fe403f875e 0xae2d985bb0056) (w 0xac1de84450525 0x1af422540478b66 0x153c2a685d10b9a 0x1a4428440598d72)))) (q (q (q (w 0x3641bb816f014e 0x40f680bd01da 0x112c047858c80bb 0x3b406c800900ba) (w 0x106405e843b0762 0x9642e4405d8002 0x3fc0d88351021e 0x1d41bb838880eb)) (q (w 0xadc03085a9063a 0x10ec1d880bd00ba 0x108c2da405d8002 0x16cc023805d00ef) (w 0x179c1cc40478056 0x5640cb405d8d0a 0x102415580710082 0xeac1c1805d0e12))) (q (q (w 0xec421d839100b2 0x11c2dc83e90636 0xb4c12640418056 0x163426e854d0892) (w 0x75c1c1834480b3 0x4e41af82f10a36 0x9c402c85cd04d6 0x7d421d839104e6)) (q (w 0x11c02083b10832 0x754355402b8056 0xb3a020c28d0522 0x1054091811b06e6) (w 0x11e355844f0376 0x6cc18483070245 0x2c02080470516 0xebc14f8277006e))))) (q (q (q (q (w 0xef406485bb0083 0xadc07640478002 0x16ec12f804680b3 0xa4a023c02b0b66) (w 0x18403a407f877a 0x16d405e80ed056e 0x1d600083770702 0xc7410481990b51)) (q (w 0x165c2468555077e 0xec421d844b0b32 0x4023807503ea 0x11e2d9802b0192) (w 0x142c1f6819b09f5 0x64152847707c6 0x100403740098012 0x2400cc5bd07fe))) (q (q (w 0x1406b80d50b52 0xac05e8115008e 0xe942d9825d0002 0x1f12002c5bb075e) (w 0xa542c84085822e 0x23e1a6834f06ee 0x170404984130b3d 0xb0c384860d0956)) (q (w 0x2441f783f08123 0xfa402781cf00e2 0x26618d83b10756 0x244001804900e1) (w 0x1d9c0968383095a 0xc6c06b80d50786 0x112a04dc3b107d2 0x153c04685d10706)))) (q (q (q (w 0xeac02e80990136 0xc6c1d8843b03e6 0x15b42cf8262811b 0xd543d884d30a32) (w 0x146c0cb40998556 0x994316813704e6 0xba420784d10166 0x10ec1d8841903ea)) (q (w 0x28615283508137 0x284109833d0101 0x2660fa80988103 0x178c31a858101d5) (w 0x16642c684f3091a 0x160401e40a58896 0x6c406d40b18c6a 0x32412e80bd000a))) (q (q (w 0x16cc01585bb075e 0x2c2002c3770002 0x1534279848d0bc6 0x7cc00286b90ab2) (w 0xac06a80470762 0x37404640058b72 0x16e4023802b0002 0x2d40404005800a)) (q (w 0x26c1f3802f0142 0xec421d80990192 0x108c2da80bd0832 0xdc01084110002) (w 0x7741c1837b077a 0x16ec05e80ed06ee 0x32421185b5083a 0xba404840218002)))))) (q (q (q (q (w 0x18b40c080430292 0x8413482770b1e 0xddc1bd8383017a 0x16ec21d83b103ea) (w 0x108c2da8001083a 0x3541d8843b014a 0x1420e85bb01ae 0x162d9802b008e)) (q (w 0x147413882030f25 0xae29e85db0043 0xec42a980210af1 0x98400485a88043) (w 0x2f408a83770b6a 0x1411b80010b6a 0x8843d4400986ee 0x16440ae86590532))) (q (q (w 0x135401e84810092 0x14742c0820305ee 0x13cc26585e30c52 0x15642a685510aa6) (w 0xfa418d83b10ed2 0xde06b80d503e6 0xb2c03580d9023d 0x1c2417483bb0086)) (q (w 0xaea023c11504d2 0x82c155830f0022 0x18a43068049026e 0x16840a48173091a) (w 0x170431680d50b4e 0xdec1c180470722 0x10ec0fa83b106ee 0x2f41298245047a)))) (q (q (w 0x108c2da82370002 0x1b42a64011877a 0x11e1d8831d0ece 0x4b413a81d70781) (w 0x9cc26a84b3008e 0x11e21d83b10722 0xc743b385f104c5 0x13b405540498762)) (q (w 0x9dc08f406d81c2 0x6c406c80588103 0xddc0e48001017a 0x108c2da8005046e) (w 0xb3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1245237),(1,216055242866692),(2,53330609406005),(4,22100707582397917271794775774464196614),(5,76473339700179966281064488),(6,123709353992340),(7,3099219650765100589062),(8,4612122918722627608617),(9,62125561421849),(11,8117486230121957654672),(12,9335011871381420875908),(14,14228422805),(15,71945783782003393962874756579727654918),(16,58654700612606150227847651938082865174),(17,53330676457494),(18,6308986965),(19,436900842579345425),(20,1085487366762799144),(21,56993165617875005276037428670475124758),(22,1013430876934635724),(24,130855709491337),(25,1085481871150817416),(27,34155733486828278218301463),(28,118761551241352),(30,93693891081162383117557778),(31,139104394674216),(32,76473413536693105556897832),(33,990905180337053844),(34,10330559509787341668357),(35,2535578528345104343001568800604182),(36,110621214004749045370306577),(37,2398355975300804952081),(38,9663881225),(41,17181450280),(43,80274080735272),(44,436900295441031208),(46,37783433377461888755277865),(47,118757524545576),(48,84122371432488),(49,684622468900487209),(52,8117504253867590819976),(54,563003283292413993),(56,62129386938376),(58,58336205382631256521875496),(59,1736801),(63,1135039060445503528),(64,999905231692284036),(65,46733606690840),(66,5132004293359403101890431344058504),(67,8301732974134400450693),(68,8892312542607792283784),(69,8892312512365920395304),(71,534854477731883431271871414280),(73,155037179535383),(74,16980287540),(75,10067542163),(79,11073388584),(81,4612068862882983780377),(83,96768030212136),(84,6510256193),(86,118757524684840),(87,90170222338100),(91,959370085729984564),(93,10268876852),(95,10268745780),(96,1013427027905290373),(97,117108257234996),(99,14295408692),(108,10268893316),(109,689133216293077137),(119,1013427024415604872),(120,67102504287611664443932712),(123,16980385985),(124,122060555886739),(133,1153045214430625996),(137,4612113902177792532526),(140,990896933999665300),(156,188022998654998),(157,8707709976289488240680),(158,37782916652445147639054358),(159,11074052136),(160,16174653492),(161,129756130484276),(162,774709854475821097),(165,22951976982),(167,11745419304),(170,13153763368),(178,111225344864159680141066285),(179,792724804889280552),(180,22952001555),(181,123709353566358),(182,188023937949715),(184,12953264180),(186,139102718173331),(187,999903582626201745),(189,869289845368881168),(195,10920940892388331929605),(199,6652910151650335343690840807718918),(201,130303738839080),(202,111233277801785856627122193),(207,792724803010207784),(208,1085487366695616552),(210,188037292433415),(212,45083332517895),(214,68725986828313),(215,15101239449),(216,120960574783635),(219,689131017068421252),(220,131404525985978),(229,3136315816840482070533),(232,4169401061503622692881),(233,1135039061720203304),(234,106114751782952),(236,1135039063399112893),(238,1085488469428805780),(239,1085497266528444561),(240,106114751766568),(241,29017540436006922503782416),(242,132503634845736),(243,563003284097671185),(245,106114751537192),(246,132504104607784),(247,132503030603816),(249,508960087763968041),(251,129756667355188),(252,117110941712436),(254,11437260573068826427396),(255,117108994711604),(258,2535538904591296874710678026518544),(262,5704900673),(264,4612194986215491715130),(266,11007066164),(267,103365100077108),(268,16980517089),(269,1153045214363582677),(270,2292169804549240283969725260963845),(277,15101321420),(279,123709890371727),(281,1013430326977044532),(291,34638710341676),(292,4575211414528975290444),(293,120410818642060),(295,102815344263220),(297,120410818969748),(298,12953559092),(299,14295277620),(309,227056533905430),(315,12953575596),(316,4501428928088392564768),(318,309519165296514431775775465494),(331,14021056788619625930829),(333,72846562295392469364818062),(334,16175079617),(336,12685000756),(337,15975348768584749056025),(344,792728653314195496),(345,1585320401457127441),(346,123709555384467),(347,84122438541352),(353,224306412503116),(354,792724803009544232),(355,14832804046),(356,1711436583985127484),(363,1013431976446238865),(371,138554573168781),(379,224854020571180),(382,123709353918617),(384,16174915780),(404,1387177409069359124),(405,1153045214162231503),(411,1032479776197258511466247921670),(412,227053849264150),(416,8389353557),(420,13023838200941087367185),(425,118761551667348),(433,120411020501140),(439,1013428677710028948),(442,1843419),(455,15101305038),(456,68725785477142),(462,11611045940),(464,22952001543),(470,8117540287059971874949),(471,2072788),(475,14295613492),(498,9445818456959444811921),(506,990898031229567028),(507,427888698475036678),(518,7464206535796402106590690380136452),(521,229252201406490),(523,990909028627521670),(525,84122706968710),(526,16980517057),(528,959379433189441681),(529,794709),(582,3547445),(594,3547417),(597,3350811),(609,3350823),(617,222657145061452),(633,3547447),(637,508966136084504593),(642,1589806406750928928),(643,3547457),(650,3481929),(654,3481969),(655,228706606628926),(663,15385147574503101579341),(667,37783101318059662709833774),(682,3514721),(686,170428463259667),(693,1085491219885859020),(700,194070111043606),(708,1085481321462112396),(711,12953575613),(736,210015110283326),(742,3383639),(743,3383607),(744,3416445),(750,68725785501721),(753,3383679),(761,1400652473018236964),(763,4169256928720676110353),(768,210014908956737),(769,3137857),(774,3320765255823988736044),(784,170428664791078),(801,170428664815654),(808,14020088513050473668653),(831,120960776315013),(840,12953559214),(851,8781650092566125265041),(854,210015110414398),(858,119860794867909),(865,84122707042437),(881,16980517028),(883,210015110307905),(884,9298240007367076315284),(885,106115489988780),(886,37782363340203724858834988),(890,170428664791062),(899,1013422626436186257),(900,405366852517617708),(918,1153045214430691535),(921,123709689569425),(923,10268876934),(947,193520556802128),(948,193521630584924),(951,10330559500991047294984),(952,29017540436006924584230928),(953,3542193746401240424526),(956,11806425149670295044137),(963,2140029502325107515398),(977,222104771739692),(987,405370700472819730),(994,1139531663681945745),(1002,1720442135448633391),(1015,1400666215034306580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2590300,get4 s2590300 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2590300 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xd7c20382a90015 0x108c2da800104d6 0x102005c5cd0762 0x16cc2a6800b0192) (w 0x1643b48001077a 0x2e2d9807f0b72 0x1d9c1bb811900e9 0x16d405e82530116)) (q (w 0x9a42e085a50aaa 0x16cc0f680010516 0x16ec1d88005046e 0x2e211800b007e) (w 0xa5416c84fb0b51 0x3641a8824901b6 0x4e41af80090556 0xec401581690742))) (q (q (w 0x2f40f983e90636 0xddc00580010362 0x108c2da8005046e 0x36c00480188057) (w 0xac06480d501ae 0xddc05e81b1022a 0x108c2da8005046e 0x262dd800b0002)) (q (w 0x243b480370041 0x7cc1f4831b000a 0x9a42bc40098016 0x11bc3b48037051a) (w 0x16e400484450022 0x2c1d88005046e 0x122004c5b3077a 0x1bac2d4804305d2)))) (q (q (q (w 0x10640d881dd01b6 0x2f420e85bb0876 0x1baa00cc4230b6a 0x16a40f8858900ce) (w 0x6416382e90092 0x11c17b80c90ade 0x8f4122801100da 0x106420e85bb0876)) (q (w 0x37421185b50012 0x1411b85b30002 0x52401e40058016 0x13c0e7816102be) (w 0x25c06d400987d2 0x2e06485a9017a 0xec4000802303a2 0x16e42dd83af04da))) (q (q (w 0x14141594011800a 0x17cc32140198256 0x7c28b402183ea 0x130c2af83eb0572) (w 0xf9c1548021029a 0xd4414a81670266 0xcc0dc81b5061a 0x184042817d0346)) (q (w 0x642d481ef0f8a 0x106413681f50762 0x35c06a80c90022 0xebc05e83a50046) (w 0x1413d83bd0b76 0x70c3c340198002 0x141c27982830c86 0x16a409582b30ab2))))) (q (q (q (q (w 0x6c412982b70342 0x6411b823f0472 0x35c008826d0762 0xebc05e83a50046) (w 0x6600080050b76 0x1b0c0bc81450dc5 0x7e05e83a50f8a 0x7c2d483490565)) (q (w 0x401180c90032 0xebc002826d0762 0x3a008c0110b76 0x8c194820701ae) (w 0x1b9c2d380a9091a 0x3740fa80110482 0x6da002c0050002 0x41c09d400f80b6))) (q (q (w 0x4742c78277050e 0xa1c15840118246 0x1ec34880f104ee 0x64c13b4019806a) (w 0x3a400c81230022 0x5a008c0b90e6e 0xa2408a806b03c2 0x4fc05381eb03aa)) (q (w 0xadc00880ed01b2 0x14c1e483cb01f2 0x142db85b30002 0x2b402f80d88023) (w 0x1ad2008c0110002 0x5e10d83d70e5a 0x19fc15b80d901dd 0x9ec00b847102ea)))) (q (q (q (w 0xbf41cd83610022 0x5e00080050b6e 0x5c00cc0830b69 0x5e000801101ba) (w 0x8ac125856b079d 0xe6c1b080c10036 0xada00dc0bd05fa 0x6c06c80ef056a)) (q (w 0x400285b706c2 0x406e8019002e 0xcdc28f40118022 0xc7c038805d0e12) (w 0xcd421d83e9009e 0x16a200bc02506fa 0xf14166801700d2 0x16ec1d4822b078e))) (q (q (w 0x7d419a81a901ee 0x5e00880050b6e 0x7f415f83570b81 0xcdc27585110b3e) (w 0xfa4027831f00e2 0xcd40e581a90876 0x5b4004401983ea 0x14e42b98271084a)) (q (w 0xcdc00c84eb098e 0x10ec0e7831f00ba 0x1c40fa83350352 0x8bc07c400987d2) (w 0x3fc383822b023a 0xec00485a9001e 0x4400285b70002 0x13c004400f8b72)))))) (q (q (q (q (q (w 0x16dc0b580008013 0x1cc0bd4019800a 0x106c00b80b90102 0x16a400080f301da) (w 0x16ec00c85b50012 0x4400285b701ee 0x15439b800e802f 0x16d400485a9002e)) (q (w 0x407b85bb0032 0x16e400285b70022 0x20c0b585b4801f 0x406e800f0b66) (w 0xe2007c0050b6e 0x41b0839b075a 0x1a4200bc0050b6e 0x434115858f02ee))) (q (q (w 0x16c03280870e0e 0x16d400485a90172 0x400880d9002e 0x142db80f70b76) (w 0x16d2004c00f0b72 0x406e8083035e 0x242d980050b6e 0x16dc0d780008013)) (q (w 0xa742d9400f800a 0x406e80830023 0x16d400285b70012 0x180c3564001801e) (w 0x6140b2400584fe 0x94c21082ca8013 0x404a85ba801f 0x3b402b85a8802f)))) (q (q (q (w 0xe4413c80c90256 0x16cc1d8843b04da 0x30c10b80af046e 0x16ac000809f002e) (w 0x16dc0d785aa8033 0x404f81f90032 0x79c00583908033 0x16cc00b83b104da)) (q (w 0xd841cd802c8017 0x411982cb0646 0x16dc1b080c306de 0xcaa00dc0010016) (w 0x111400d847106c2 0xdbc11982cb002e 0x2c2db83610186 0x2e2d580190002))) (q (q (w 0x3e0008255001d 0x400581710b55 0xf7c0ec83e08017 0x404f8017088a) (w 0x6e00082568033 0x8a411281490f45 0x8600081f8803f 0x11141ef80190dd1)) (q (w 0x4063809f002e 0x1340f782c48033 0x16ca011c0010076 0x6b400b40218042) (w 0x27c01085b70016 0x94c01440258002 0xa600080c7016e 0x406981ff0279))))) (q (q (q (q (w 0x11343b982ba8057 0xaa419c858d0a1e 0xa840a7802307ce 0xf940148429046e) (w 0xac09285a90736 0xe441d483b50766 0xf7c1f083ed052a 0x27c00b833f04da)) (q (w 0x941de800b01a6 0xe6c00c40238002 0x27c01080250046 0x10540bf40198002) (w 0x40415780670616 0x4541dc832500f2 0xe6c00783f5082e 0x3e00080c704aa))) (q (q (w 0x18c01782af07cd 0x7c419380888043 0xec42d980270b52 0x6c01080d3035a) (w 0xb2c00c8017081e 0xef41b3835306c6 0x4063800b01ba 0x1441d8808e8043)) (q (w 0x3741de8367018e 0x842dc831b07d2 0x8600080190016 0xd441db83db03bd) (w 0xcbc00080c7042a 0x34c136804b0b52 0x2c01085b70736 0x103c16540238032)))) (q (q (q (w 0xcbc1f2842f06e6 0xfd408a806f03e2 0x8c2d9846d04aa 0x341cd81410036) (w 0x406380210b6e 0x1ccc11b82528037 0xecc08585a904fa 0x177403884710096)) (q (w 0x31c069844504da 0x14413d83e90736 0x1ba011c0010b72 0xb9c0fb800f073a) (w 0x16cc1cd8255022a 0x16dc063800d0046 0x5c222801b0042 0x2e00080190016))) (q (q (w 0xa642698709003d 0x1da006c14b03fa 0x4150400f8016 0x660008246802f) (w 0x50200dc0010285 0x405d401f8002 0x8e000824e8043 0x27a012c00102a9)) (q (w 0x40b840278002 0xae00080be8053 0x16da000c00103a5 0x25c003402f801e) (w 0xa6a003c02101b2 0xee4207807d055e 0x10440a980308067 0x364003801701da))))))) (q (q (q (q (q (w 0xc04172801b022a 0x841c782cb07f6 0xac003401786ea 0x16ac01780170066) (w 0x60058000800f 0x16ea003c0070b71 0x53c0cf40178432 0xa9c0f2817f002a)) (q (w 0x9400e83fb0046 0x2c013801f07be 0xe3c20786a6802b 0xea419782d7005a) (w 0x12c2ee82a90b52 0x16d41b280a301a6 0x2c00a826d01ba 0x44003802f002e))) (q (q (w 0x1bd2003c5b9005e 0x8ec20984ab0126 0x4630682c303f6 0x5243ea84350c41) (w 0x562f185cf04da 0x157200bc0cb0edd 0x6e069809d0fde 0x106400583af0001)) (q (w 0xc941c74001800e 0xea41ea83d10b52 0x9b42ee84710bee 0x3741b2841904f6) (w 0x761d785bb01a6 0x180437683f70685 0x10ec19a85e3002a 0x8ec06a80d7041a)))) (q (q (q (w 0x61c001401f8486 0x4bc10284ad0292 0x143c2b88283032a 0xfa400784fd098a) (w 0xe1218007039a 0xd5c1fb8515031d 0x7c30085310766 0x9b421d80030bc6)) (q (w 0x16ec0008007041a 0x16ac01485b3075e 0x35406b800b0b6a 0x194416480108007) (w 0x102c2e785d10a5e 0x1de400284fd09fe 0x160e6826d0876 0xa0c14b819503c5))) (q (q (w 0x1314287852b0ae2 0xfa400784fd0b1a 0x44a008c007039a 0x7f400686ed043a) (w 0x442e785cd002a 0x90c00183910766 0x9b410680050476 0x16ec19a80290b66)) (q (w 0x2c1d785b50b56 0xe003800107d2 0xa5c07281950ee1 0x1314287852b0ae2) (w 0xfa4007858d093a 0x1a9a002c051000e 0xb5c1ba82cb0e66 0x101c10884fb0b52))))) (q (q (q (w 0x1ab415487b703f6 0x173c2f18339044a 0xe441d483b3000a 0x34c06e83650036) (w 0x16ec00e805100e2 0xfa400183af0b6a 0x2c01780070002 0x624151857c801b)) (q (w 0xfa400c81c70012 0x5c022840c8013 0x16642ca84a50a3a 0x117429b80090892) (w 0x17340d2835b0296 0x10ec06980130b9e 0xcd41f4805100e2 0xd04002400984e2))) (w 0x16d400e800d0012 0x34c1d785bb00e2 0xbc005800300a2 0x3800107d2))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h80 h92 h100 h114 h115 h116 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u115 Z3027 115) 121) 123)
  have u107 := (R u123 (R u121 (R u115 Z3039 115) 121) 123)
  have u91 := (R u123 (R u121 (R u115 Z3040 115) 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u27 := (R (R (R Z4062 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2590300 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1293,(R u114 Z2797 114),(R u1 Z9 1)⟩,⟨Z358,(R (R Z1629 u28 28) u64 64),Z3325,Z358⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1988 101),Z3616,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1076,Z2341,Z3835,Z1076⟩⟩,⟨⟨Z88,(R u27 Z1358 27),(R Z2881 u64 64),Z88⟩,⟨Z473,Z1756,Z3434,Z473⟩,⟨(R (R u79 Z774 79) u80 80),Z2031,Z3668,(R (R u79 Z774 79) u80 80)⟩,⟨Z1128,Z2372,Z3883,Z1128⟩⟩,⟨⟨(R u36 Z151 36),Z1513,(R u63 (R u57 Z3117 57) 63),(R u36 Z151 36)⟩,⟨Z500,(R (R u36 Z1844 36) u44 44),Z3505,Z500⟩,⟨(R u114 Z927 114),Z2135,Z3724,(R u114 Z927 114)⟩,⟨Z1189,(R (R Z2458 u44 44) u64 64),Z1189,Z1189⟩⟩,⟨⟨Z184,Z1544,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z184⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1936 101),Z3566,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1015 u28 28),Z2262,Z3810,(R Z1015 u28 28)⟩,⟨Z1219,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z1219,Z1219⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1311 u28 28) u58 58),(R u63 Z2814 63),Z35⟩,⟨(R Z403 u80 80),Z1647,Z3333,(R Z403 u80 80)⟩,⟨(R u78 Z705 78),(R u101 Z2000 101),Z3620,(R u78 Z705 78)⟩,⟨(R u21 Z1081 21),(R Z2353 u14 14),Z3866,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2887,(R u1 Z102 1)⟩,⟨(R Z480 u14 14),Z1765,Z3447,(R Z480 u14 14)⟩,⟨Z796,Z2051,Z3684,Z796⟩,⟨(R u21 Z1140 21),Z2382,(R (R Z3915 u60 60) u124 124),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1524 u14 14),(R (R Z3180 u58 58) u64 64),(R u36 Z157 36)⟩,⟨Z512,(R u101 Z1895 101),Z3512,Z512⟩,⟨(R u27 Z941 27),(R (R Z2143 u44 44) u58 58),Z3747,(R u27 Z941 27)⟩,⟨Z1197,Z2467,Z1197,Z1197⟩⟩,⟨⟨(R u78 Z288 78),Z1553,Z3305,(R u78 Z288 78)⟩,⟨Z595,Z1958,Z3572,Z595⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z2278 37),Z3821,(R (R Z1037 u92 92) u116 116)⟩,⟨Z1223,(R u36 Z2666 36),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u115 Z2839 115),(R u1 Z44 1)⟩,⟨(R u1 Z408 1),(R (R Z1657 u80 80) u92 92),Z3351,(R u1 Z408 1)⟩,⟨(R (R u78 Z720 78) u80 80),(R u36 Z2017 36),Z3653,(R (R u78 Z720 78) u80 80)⟩,⟨(R u85 Z1103 85),Z2361,Z3875,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1475 85),(R Z2911 u116 116),(R u65 Z118 65)⟩,⟨Z489,(R (R (R Z1813 u97 97) u100 100) u107 107),Z3472,Z489⟩,⟨(R (R Z801 u14 14) u15 15),(R Z2058 u100 100),Z3712,(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1156 85),(R u63 (R u43 Z2388 43) 63),Z4070,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1533,(R (R Z3205 u122 122) u125 125),(R u36 Z161 36)⟩,⟨(R u43 Z521 43),(R u37 Z1907 37),Z3521,(R u43 Z521 43)⟩,⟨(R u115 Z972 115),(R (R Z2168 u105 105) u122 122),Z3760,(R u115 Z972 115)⟩,⟨Z1202,(R Z2484 u80 80),Z1202,Z1202⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u63 (R u27 Z1566 27) 63),(R (R Z3312 u124 124) u127 127),(R (R Z322 u5 5) u15 15)⟩,⟨(R (R Z614 u80 80) u92 92),(R u37 Z1970 37),Z3578,(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1041 u92 92) u116 116),Z2299,Z3826,(R (R Z1041 u92 92) u116 116)⟩,⟨Z1228,Z2768,Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1340 u92 92) u122 122),Z2859,(R u65 Z67 65)⟩,⟨Z459,(R u36 Z1725 36),Z3412,Z459⟩,⟨(R u79 Z762 79),Z2025,Z3661,(R u79 Z762 79)⟩,⟨(R u85 Z1109 85),Z2367,Z3879,(R u85 Z1109 85)⟩⟩,⟨⟨Z139,Z1501,(R (R (R u57 Z2929 57) u58 58) u59 59),Z139⟩,⟨(R u78 Z496 78),(R (R u36 Z1839 36) u44 44),Z3491,(R u78 Z496 78)⟩,⟨(R (R Z906 u17 17) u50 50),(R u57 Z2074 57),Z3718,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1170 85),(R u79 Z2417 79),(R (R Z4162 u60 60) u124 124),(R u85 Z1170 85)⟩⟩,⟨⟨Z175,(R u78 Z1540 78),(R Z3210 u122 122),Z175⟩,⟨(R u79 Z539 79),(R u37 Z1913 37),Z3540,(R u79 Z539 79)⟩,⟨Z1001,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3764,Z1001⟩,⟨Z1215,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z1215,Z1215⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1601 u91 91) u127 127),Z3318,(R u79 Z335 79)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1983,Z3602,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1060 85),Z2330,Z3830,(R u85 Z1060 85)⟩,⟨(R u57 Z1245 57),(R u114 Z2790 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1294,(R u114 Z2798 114),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z370,(R (R Z1631 u28 28) u64 64),Z3327,Z370⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1995 101),Z3617,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1077 21),Z2343,Z3840,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2883 u64 64),(R u1 Z90 1)⟩,⟨Z474,(R u114 Z1757 114),Z3437,Z474⟩,⟨(R (R u79 Z775 79) u80 80),Z2045,Z3670,(R (R u79 Z775 79) u80 80)⟩,⟨Z1129,(R u78 Z2373 78),Z3884,Z1129⟩⟩,⟨⟨(R u36 Z154 36),Z1515,(R u63 (R u57 Z3118 57) 63),(R u36 Z154 36)⟩,⟨Z501,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3506,Z501⟩,⟨(R u114 Z929 114),(R (R Z2138 u44 44) u58 58),Z3737,(R u114 Z929 114)⟩,⟨Z1190,(R (R Z2460 u44 44) u64 64),Z1190,Z1190⟩⟩,⟨⟨(R Z191 u100 100),(R u78 Z1545 78),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z191 u100 100)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1937 101),Z3568,(R (R Z589 u28 28) u44 44)⟩,⟨Z1018,(R (R (R Z2270 u100 100) u107 107) u124 124),Z3816,Z1018⟩,⟨Z1220,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z1220,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1312 u28 28) u58 58),(R u63 Z2815 63),(R u1 Z38 1)⟩,⟨(R Z404 u80 80),(R (R Z1653 u80 80) u92 92),Z3337,(R Z404 u80 80)⟩,⟨(R u78 Z716 78),Z2009,Z3632,(R u78 Z716 78)⟩,⟨(R u21 Z1082 21),(R Z2354 u14 14),Z3868,(R u21 Z1082 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1449 21),(R Z2907 u116 116),(R u1 Z104 1)⟩,⟨(R Z481 u14 14),(R u43 (R u36 Z1770 36) 43),Z3449,(R Z481 u14 14)⟩,⟨Z797,Z2052,Z3707,Z797⟩,⟨(R u21 Z1142 21),(R u43 Z2383 43),(R (R Z3937 u60 60) u124 124),(R u21 Z1142 21)⟩⟩,⟨⟨Z158,(R u78 Z1529 78),(R (R Z3181 u58 58) u64 64),Z158⟩,⟨(R u27 Z515 27),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3515,(R u27 Z515 27)⟩,⟨(R u27 Z944 27),Z2158,Z3756,(R u27 Z944 27)⟩,⟨Z1199,Z2473,Z1199,Z1199⟩⟩,⟨⟨(R u78 Z291 78),(R u63 Z1557 63),Z3306,(R u78 Z291 78)⟩,⟨Z600,(R u37 Z1960 37),Z3574,Z600⟩,⟨(R Z1038 u116 116),(R u37 Z2281 37),Z3823,(R Z1038 u116 116)⟩,⟨Z1225,(R (R (R Z2669 u50 50) u51 51) u60 60),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2842,(R u1 Z45 1)⟩,⟨(R u1 Z417 1),(R (R Z1658 u80 80) u92 92),Z3385,(R u1 Z417 1)⟩,⟨(R (R u78 Z721 78) u80 80),Z2019,Z3654,(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1106 85),(R u78 Z2362 78),Z3876,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1481 85),(R u57 Z2924 57),(R u65 Z125 65)⟩,⟨(R u78 Z491 78),(R u36 Z1822 36),Z3473,(R u78 Z491 78)⟩,⟨Z883,(R Z2060 u100 100),Z3713,Z883⟩,⟨(R u85 Z1159 85),(R u63 (R u43 Z2394 43) 63),(R (R Z4076 u60 60) u124 124),(R u85 Z1159 85)⟩⟩,⟨⟨Z162,(R u78 Z1536 78),(R (R Z3206 u122 122) u125 125),Z162⟩,⟨(R u43 (R u27 Z522 27) 43),(R u37 Z1908 37),Z3522,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u115 Z981 115),(R Z2169 u122 122),Z3761,(R u115 Z981 115)⟩,⟨Z1205,(R Z2485 u80 80),Z1205,Z1205⟩⟩,⟨⟨(R u79 Z331 79),(R u63 (R u27 Z1571 27) 63),(R (R Z3313 u124 124) u127 127),(R u79 Z331 79)⟩,⟨(R (R Z616 u80 80) u92 92),(R u37 Z1971 37),Z3579,(R (R Z616 u80 80) u92 92)⟩,⟨(R u21 Z1044 21),(R u101 Z2317 101),Z3827,(R u21 Z1044 21)⟩,⟨Z1232,Z2769,Z1232,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u27 Z1352 27),Z2862,(R u65 Z68 65)⟩,⟨Z462,(R u36 Z1727 36),Z3415,Z462⟩,⟨(R (R u79 Z771 79) u80 80),(R u36 Z2028 36),Z3663,(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1110 85),(R u78 Z2368 78),Z3880,(R u85 Z1110 85)⟩⟩,⟨⟨Z141,Z1504,(R u63 (R u57 Z3106 57) 63),Z141⟩,⟨(R u78 Z497 78),(R (R u36 Z1840 36) u44 44),Z3495,(R u78 Z497 78)⟩,⟨(R u114 Z922 114),(R u57 (R u43 Z2076 43) 57),Z3719,(R u114 Z922 114)⟩,⟨(R u85 Z1171 85),(R (R Z2429 u107 107) u127 127),(R (R Z4165 u60 60) u124 124),(R u85 Z1171 85)⟩⟩,⟨⟨Z178,Z1541,(R u63 Z3225 63),Z178⟩,⟨(R u79 Z543 79),Z1931,Z3546,(R u79 Z543 79)⟩,⟨(R Z1010 u28 28),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3769,(R Z1010 u28 28)⟩,⟨Z1216,(R u114 Z2586 114),Z1216,Z1216⟩⟩,⟨⟨(R u79 Z343 79),Z1606,Z3319,(R u79 Z343 79)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1985 101),Z3613,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1062 85),Z2332,Z3831,(R u85 Z1062 85)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u114 Z2791 114),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1305,(R Z2803 u117 117),(R u65 Z21 65)⟩,⟨(R Z400 u80 80),(R (R Z1632 u28 28) u64 64),Z3328,(R Z400 u80 80)⟩,⟨(R u79 Z656 79),(R u101 Z1997 101),Z3618,(R u79 Z656 79)⟩,⟨(R u21 Z1078 21),Z2346,Z3854,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2884 u64 64),(R u1 Z92 1)⟩,⟨Z475,(R u114 Z1758 114),Z3439,Z475⟩,⟨Z794,Z2046,Z3675,Z794⟩,⟨(R u21 Z1130 21),(R u78 Z2374 78),Z3885,(R u21 Z1130 21)⟩⟩,⟨⟨Z155,Z1518,Z3158,Z155⟩,⟨(R u78 Z503 78),(R u101 Z1889 101),Z3508,(R u78 Z503 78)⟩,⟨(R Z930 u81 81),(R (R Z2140 u44 44) u58 58),Z3742,(R Z930 u81 81)⟩,⟨Z1191,Z2462,Z1191,Z1191⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1546 78),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u78 Z284 78)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1938 101),Z3569,(R (R Z590 u28 28) u44 44)⟩,⟨Z1027,(R (R (R Z2273 u100 100) u107 107) u124 124),Z3817,Z1027⟩,⟨Z1221,(R (R (R u114 Z2593 114) u116 116) u122 122),Z1221,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1313 u58 58),(R (R Z2829 u51 51) u53 53),(R u1 Z39 1)⟩,⟨(R Z405 u80 80),(R (R Z1655 u80 80) u92 92),Z3339,(R Z405 u80 80)⟩,⟨(R (R u78 Z718 78) u80 80),Z2011,Z3635,(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1083 21),Z2356,Z3873,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1456 21),(R Z2908 u116 116),(R u65 Z116 65)⟩,⟨(R u78 Z486 78),(R u43 (R u36 Z1774 36) 43),Z3470,(R u78 Z486 78)⟩,⟨(R (R Z798 u14 14) u15 15),Z2053,Z3708,(R (R Z798 u14 14) u15 15)⟩,⟨(R u21 Z1144 21),(R u63 Z2385 63),(R (R Z4031 u60 60) u124 124),(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1530,(R (R Z3184 u58 58) u64 64),(R u36 Z159 36)⟩,⟨(R u43 Z516 43),Z1905,Z3517,(R u43 Z516 43)⟩,⟨(R (R Z959 u17 17) u51 51),(R (R Z2166 u105 105) u122 122),Z3758,(R (R Z959 u17 17) u51 51)⟩,⟨Z1200,Z2478,Z1200,Z1200⟩⟩,⟨⟨(R u78 Z293 78),(R u63 (R u27 Z1560 27) 63),Z3310,(R u78 Z293 78)⟩,⟨(R (R Z612 u80 80) u92 92),(R u37 Z1961 37),Z3575,(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z2287 37),Z3824,(R (R Z1039 u92 92) u116 116)⟩,⟨Z1226,Z2753,Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u115 Z2851 115),(R u65 Z65 65)⟩,⟨Z429,Z1712,Z3401,Z429⟩,⟨(R (R u78 Z723 78) u80 80),(R u36 Z2023 36),Z3656,(R (R u78 Z723 78) u80 80)⟩,⟨(R u85 Z1107 85),(R u78 Z2365 78),Z3877,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1496 u89 89) u125 125),(R u57 Z2925 57),(R u65 Z126 65)⟩,⟨(R u78 Z492 78),(R u36 Z1825 36),Z3475,(R u78 Z492 78)⟩,⟨Z894,(R u57 (R u43 Z2067 43) 57),Z3715,Z894⟩,⟨(R u85 Z1166 85),(R u63 (R u43 Z2399 43) 63),(R (R Z4121 u60 60) u124 124),(R u85 Z1166 85)⟩⟩,⟨⟨Z172,(R u78 Z1538 78),(R (R Z3207 u122 122) u125 125),Z172⟩,⟨(R u43 (R u27 Z528 27) 43),(R u37 Z1910 37),Z3524,(R u43 (R u27 Z528 27) 43)⟩,⟨Z989,(R u43 Z2185 43),Z3762,Z989⟩,⟨Z1213,(R Z2486 u80 80),Z1213,Z1213⟩⟩,⟨⟨Z333,(R u79 Z1582 79),(R (R Z3315 u124 124) u127 127),Z333⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 Z1972 37),Z3591,(R (R Z617 u80 80) u92 92)⟩,⟨(R u21 Z1046 21),(R (R Z2325 u105 105) u125 125),Z3828,(R u21 Z1046 21)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2776 u50 50) u53 53),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u27 Z1353 27),Z2863,(R u65 Z70 65)⟩,⟨Z463,(R (R Z1737 u33 33) u50 50),Z3432,Z463⟩,⟨(R (R u79 Z772 79) u80 80),(R u36 Z2029 36),Z3665,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1111 85),(R u78 Z2370 78),Z3881,(R u85 Z1111 85)⟩⟩,⟨⟨Z149,Z1507,(R u57 Z3111 57),Z149⟩,⟨(R u78 Z498 78),(R (R u36 Z1842 36) u44 44),Z3500,(R u78 Z498 78)⟩,⟨(R u114 Z924 114),(R u57 (R u43 Z2080 43) 57),Z3721,(R u114 Z924 114)⟩,⟨Z1180,Z2435,Z1180,Z1180⟩⟩,⟨⟨Z179,(R u78 Z1542 78),(R u63 Z3231 63),Z179⟩,⟨Z565,(R u101 Z1932 101),Z3563,Z565⟩,⟨(R Z1013 u28 28),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3774,(R Z1013 u28 28)⟩,⟨Z1217,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z1217,Z1217⟩⟩,⟨⟨(R u79 Z344 79),Z1609,Z3321,(R u79 Z344 79)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1986 101),Z3614,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1066 85),Z2335,Z3832,(R u85 Z1066 85)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u114 Z2792 114),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1310 u28 28) u58 58),Z2806,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z401 u80 80),Z1641,Z3331,(R Z401 u80 80)⟩,⟨(R u78 Z702 78),(R u101 Z1998 101),Z3619,(R u78 Z702 78)⟩,⟨(R u21 Z1080 21),(R Z2351 u14 14),Z3861,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2885 u64 64),(R u1 Z99 1)⟩,⟨Z479,(R (R Z1760 u97 97) u100 100),Z3443,Z479⟩,⟨Z795,Z2047,Z3680,Z795⟩,⟨(R u21 Z1133 21),(R u78 Z2375 78),Z3886,(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1521 u14 14),(R (R Z3179 u58 58) u64 64),(R u36 Z156 36)⟩,⟨(R u78 Z504 78),(R u101 Z1891 101),Z3509,(R u78 Z504 78)⟩,⟨Z936,(R (R Z2141 u44 44) u58 58),Z3746,Z936⟩,⟨Z1195,Z2466,Z1195,Z1195⟩⟩,⟨⟨(R u78 Z287 78),Z1548,Z3304,(R u78 Z287 78)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1941 101),Z3570,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1036 u92 92),(R (R (R Z2274 u100 100) u107 107) u124 124),Z3820,(R Z1036 u92 92)⟩,⟨Z1222,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1314 u28 28) u58 58),(R u115 Z2838 115),(R u1 Z43 1)⟩,⟨Z406,(R Z1656 u80 80),Z3341,Z406⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 Z2016 36),Z3652,(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1085 21),(R u78 Z2359 78),Z3874,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1470,(R Z2910 u116 116),(R u65 Z117 65)⟩,⟨Z488,(R u115 Z1810 115),Z3471,Z488⟩,⟨(R (R Z799 u14 14) u15 15),Z2057,Z3710,(R (R Z799 u14 14) u15 15)⟩,⟨Z1154,(R u43 Z2387 43),(R (R Z4047 u60 60) u124 124),Z1154⟩⟩,⟨⟨(R u36 Z160 36),(R u78 Z1532 78),Z3199,(R u36 Z160 36)⟩,⟨(R u27 Z520 27),(R u37 Z1906 37),Z3519,(R u27 Z520 27)⟩,⟨(R u115 Z969 115),(R (R Z2167 u105 105) u122 122),Z3759,(R u115 Z969 115)⟩,⟨Z1201,(R Z2483 u80 80),Z1201,Z1201⟩⟩,⟨⟨(R Z296 u69 69),(R u63 Z1562 63),(R (R Z3311 u124 124) u127 127),(R Z296 u69 69)⟩,⟨(R Z613 u80 80),(R u37 Z1969 37),Z3577,(R Z613 u80 80)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z2291 37),Z3825,(R (R Z1040 u92 92) u116 116)⟩,⟨Z1227,Z2767,Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1339 u89 89) u122 122),(R (R Z2856 u117 117) u127 127),(R u65 Z66 65)⟩,⟨(R (R Z455 u89 89) u105 105),(R u36 Z1723 36),Z3408,(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z761 79),(R u36 Z2024 36),Z3660,(R u79 Z761 79)⟩,⟨(R u85 Z1108 85),Z2366,Z3878,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1500,(R u57 Z2928 57),(R u65 Z127 65)⟩,⟨Z495,(R u36 Z1828 36),Z3488,Z495⟩,⟨Z897,(R u57 Z2070 57),Z3716,Z897⟩,⟨(R u85 Z1169 85),(R u79 Z2412 79),(R (R Z4138 u60 60) u124 124),(R u85 Z1169 85)⟩⟩,⟨⟨Z173,Z1539,(R (R Z3209 u122 122) u125 125),Z173⟩,⟨(R u43 (R u27 Z532 27) 43),(R u37 Z1911 37),Z3525,(R u43 (R u27 Z532 27) 43)⟩,⟨Z990,(R u43 Z2188 43),Z3763,Z990⟩,⟨Z1214,(R Z2487 u80 80),Z1214,Z1214⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1587 79),Z3317,(R u79 Z334 79)⟩,⟨Z618,(R u37 Z1974 37),Z3598,Z618⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2329,Z3829,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1242 57),(R (R Z2778 u50 50) u53 53),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u27 Z1355 27),(R Z2880 u64 64),(R u65 Z71 65)⟩,⟨Z469,(R u114 Z1755 114),Z3433,Z469⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z2030 36),Z3666,(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1112 85),(R u78 Z2371 78),Z3882,(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1511,(R u57 Z3112 57),(R u36 Z150 36)⟩,⟨Z499,(R (R u36 Z1843 36) u44 44),Z3501,Z499⟩,⟨(R u114 Z925 114),Z2117,Z3722,(R u114 Z925 114)⟩,⟨Z1182,(R (R Z2456 u44 44) u64 64),Z1182,Z1182⟩⟩,⟨⟨Z181,(R u78 Z1543 78),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z181⟩,⟨Z576,(R u101 Z1934 101),Z3564,Z576⟩,⟨(R Z1014 u28 28),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3800,(R Z1014 u28 28)⟩,⟨Z1218,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z1218,Z1218⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1628 u28 28) u64 64),Z3322,(R Z349 u69 69)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1987 101),Z3615,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2340,Z3833,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1288,(R u114 Z2796 114),Z1288,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
