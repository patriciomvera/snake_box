import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2752868 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550840499) (lf 68725987057693) (lf 3244331)) (node (lf 7674638247921714299016) (lf 1135011022429847708) (lf 130307497681061) (lf 117657408552976)) (node (lf 88521223381137) (lf 876623) (lf 7449927727) (lf 15436374118)) (node (lf 8560118009301034123400) (lf 51132995510293) (lf 68727664902204) (lf 15772336214))) (node (node (lf 1409359877) (lf 846777897163456660) (lf 121510330736797) (lf 3260743)) (node (lf 46731190542357) (lf 8523341855) (lf 127008828350631) (lf 126454038577176)) (node (lf 55528894308389) (lf 7315529805) (lf 7248412720) (lf 136350717116456)) (node (lf 4094009381) (lf 14967038151) (lf 69827176415294) (lf 139653278580836))) (node (node (lf 4764803079) (lf 8254890043) (lf 69825364451359) (lf 3277151)) (node (lf 99516339658901) (lf 125907840344261) (lf 128108474212521) (lf 126454307012636)) (node (lf 8412490009117514285188) (lf 6375989319) (lf 1859763) (lf 14228676692)) (node (lf 4228243495) (lf 16711852233) (lf 3162371) (lf 4228243495))) (node (node (lf 110512261111943) (lf 8389107765) (lf 6510329948) (lf 3342703)) (node (lf 1677885448) (lf 113812943986823) (lf 7315693645) (lf 15435874334)) (node (lf 26940786663461) (lf 114912724066449) (lf 8389615675) (lf 16644636792)) (node (lf 26941055115281) (lf 8255168603) (lf 3227925) (lf 26941055115281)))) (node (node (node (lf 1106053) (lf 33538661720085) (lf 105180088500219139439820828) (lf 3178813)) (node (lf 369322658980069395) (lf 8523341883) (lf 1062977070778040484) (lf 139647641436176)) (node (lf 303139) (lf 1679555) (lf 140203773452495) (lf 16912769148)) (node (lf 1433773) (lf 50583239688212) (lf 141304224768237) (lf 125359358771296))) (node (node (lf 4630683653) (lf 409638) (lf 1826911) (lf 3195211)) (node (lf 29139004465157) (lf 4161241136) (lf 8781695141208057757862) (lf 138548666662936)) (node (lf 55528894275589) (lf 14027432133) (lf 811091) (lf 13423247412)) (node (lf 12685025453) (lf 14430150857) (lf 9445881521099734106302) (lf 138553901154406))) (node (node (lf 11208351879) (lf 16845873339) (lf 69825364353055) (lf 3162467)) (node (lf 99516339626117) (lf 125908377247941) (lf 1117020815994978472) (lf 138548935098396)) (node (lf 2751782919) (lf 14966972615) (lf 16712130791) (lf 15436636262)) (node (lf 16040468655) (lf 15101141145) (lf 3252619) (lf 16040468655))) (node (node (lf 92919001391241) (lf 33538661785629) (lf 1859683) (lf 3219847)) (node (lf 10404369013426501148690) (lf 127008023044231) (lf 68726792429645) (lf 16912449566)) (node (lf 26391030841380) (lf 6107603027) (lf 17114833147) (lf 123159530176596)) (node (lf 401449) (lf 16846119067) (lf 3326235) (lf 401449)))) (node (node (node (lf 1204359) (lf 32988905898004) (lf 123709890977949) (lf 3195205)) (node (lf 15944596496403) (lf 4228243487) (lf 1892455) (lf 92369177608216)) (node (lf 1351843) (lf 1794255) (lf 1144045712696787118) (lf 13423149096)) (node (lf 1532079) (lf 14295802005) (lf 1153060609606910172) (lf 136354475212896))) (node (node (lf 11074117765) (lf 136901614280857) (lf 53332690001999) (lf 3342667)) (node (lf 83417800140907063963435012) (lf 1630403) (lf 136904835916005) (lf 92369446043676)) (node (lf 99517413531813) (lf 13758931085) (lf 2056439) (lf 125356405981236)) (node (lf 15906218149) (lf 16711950551) (lf 9408965512754617893054) (lf 16912449643))) (node (node (lf 13745036271623) (lf 4094124085) (lf 140202833862871) (lf 3342691)) (node (lf 7822122132367603810436) (lf 8412670172895966150788) (lf 876643) (lf 11274616862)) (node (lf 6912532487) (lf 8781650092566125265038) (lf 16577781975) (lf 17047249022)) (node (lf 16040583343) (lf 1117015867253227672) (lf 3350935) (lf 16040583343))) (node (node (lf 9887797121270329483268) (lf 95509714816837451367415836) (lf 1876069) (lf 85771570872336)) (node (lf 1286173) (lf 15638012103) (lf 139104127590573) (lf 1597603)) (node (lf 101716168335525) (lf 14430150867) (lf 17114816699) (lf 15772319828)) (node (lf 97318390276241) (lf 68725987057755) (lf 3260709) (lf 97318390276241)))) (node (node (node (lf 1597587) (lf 846777897163571364) (lf 139103322218701) (lf 3342661)) (node (lf 46731190509587) (lf 8523341883) (lf 60480052543558) (lf 116558433779736)) (node (lf 1351717) (lf 1053962173398220994) (lf 7315529777) (lf 125355600674856)) (node (lf 1053944579064430754) (lf 6308946002) (lf 1153060608667254972) (lf 15301697636))) (node (node (lf 13221798021) (lf 136351858360472) (lf 53332689936415) (lf 3244381)) (node (lf 99516071190675) (lf 55531042086981) (lf 136904835915945) (lf 116558702215196)) (node (lf 125905424130181) (lf 1695823) (lf 2056419) (lf 136351522422836)) (node (lf 1433647) (lf 16711868569) (lf 141304224751841) (lf 138555109113976))) (node (node (lf 9739988966106397196292) (lf 68723570860085) (lf 1008928926708973774) (lf 3244399)) (node (lf 1253401) (lf 1468220762757849094) (lf 1925347) (lf 14227767326)) (node (lf 127004935774343) (lf 53331750395921) (lf 1153058410315186360) (lf 15302459492)) (node (lf 26941189333009) (lf 6376104027) (lf 3260681) (lf 26941189333009))) (node (node (lf 918828891648401540) (lf 103915996946589) (lf 59380406698052) (lf 98965710602256)) (node (lf 414347110381682700) (lf 647245) (lf 1135037413930401964) (lf 14362001443)) (node (lf 6789194545579406164104) (lf 14430134419) (lf 68727732019261) (lf 123159664394326)) (node (lf 3959857203) (lf 68725987057749) (lf 3227943) (lf 3959857203))))) (node (node (node (node (lf 155653) (lf 12148170899) (lf 68725718556749) (lf 3260715)) (node (lf 7674638256168252850312) (lf 1564735) (lf 130307766132901) (lf 123154966773776)) (node (lf 123705863938201) (lf 876635) (lf 8523735119) (lf 1335403)) (node (lf 8560118009301034107016) (lf 50583239802948) (lf 68727664771132) (lf 136353804124246))) (node (node (lf 2483101701) (lf 4228276263) (lf 139103053717661) (lf 3293511)) (node (lf 29138736029701) (lf 12819316910) (lf 131407143297191) (lf 10201423896)) (node (lf 55528088969221) (lf 6241755205) (lf 1007715) (lf 138549740404776)) (node (lf 7315234853) (lf 14430036119) (lf 69826371108926) (lf 15435915366))) (node (node (lf 4765048839) (lf 4228341787) (lf 69825364418639) (lf 3293535)) (node (lf 117108525703317) (lf 112713432342661) (lf 136904835670185) (lf 10469859356)) (node (lf 1368103) (lf 7449731143) (lf 1728691) (lf 14362894422)) (node (lf 7449468967) (lf 14295834777) (lf 3187075) (lf 7449468967))) (node (node (lf 110510650499205) (lf 4094009373) (lf 6510329936) (lf 3252619)) (node (lf 12416393365) (lf 127008023060679) (lf 7315693613) (lf 876574)) (node (lf 22542605918217) (lf 123709085524113) (lf 8523833435) (lf 16913072252)) (node (lf 3288702993) (lf 14967087323) (lf 3277077) (lf 3288702993)))) (node (node (node (lf 1204357) (lf 32988906012708) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 12013723795) (lf 516143) (lf 1044961022799544484) (lf 85772107743256)) (node (lf 319523) (lf 1794253) (lf 140203773452463) (lf 17046986878)) (node (lf 1417379) (lf 14295916693) (lf 141304224768189) (lf 126458870415456))) (node (node (lf 4630814725) (lf 507942) (lf 53332690034775) (lf 3244363)) (node (lf 46731190509573) (lf 507952) (lf 9076843046387410583718) (lf 139648178307096)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 811059) (lf 116560312827956)) (node (lf 15906250925) (lf 16711868629) (lf 9445881521099733975230) (lf 139653412798566))) (node (node (lf 11208417415) (lf 12819325107) (lf 105785658228184424664121374) (lf 3195235)) (node (lf 117108525670533) (lf 125908377182341) (lf 1925227) (lf 139648446742556)) (node (lf 6912548903) (lf 16040714439) (lf 16712130775) (lf 1597547)) (node (lf 12819226791) (lf 16711950489) (lf 3260675) (lf 12819226791))) (node (node (lf 110512261177481) (lf 68723570810925) (lf 6913040483) (lf 3309947)) (node (lf 102814874558611) (lf 7896134315035445444742) (lf 68726792429613) (lf 17046683678)) (node (lf 22542538801160) (lf 5704933395) (lf 16980599003) (lf 125358553464916)) (node (lf 3288670225) (lf 9224371956933029675162) (lf 3178789) (lf 3288670225)))) (node (node (node (lf 1335431) (lf 101716973740197) (lf 139103053766869) (lf 3227973)) (node (lf 29138736029715) (lf 8523341871) (lf 61029808365607) (lf 98966247473176)) (node (lf 1368227) (lf 1925327) (lf 7449976913) (lf 116559507521576)) (node (lf 1925295) (lf 990909030104334484) (lf 1153060609606910140) (lf 138553498501216))) (node (node (lf 13221601413) (lf 136901614182553) (lf 69825498701911) (lf 3178833)) (node (lf 83418980732527781374738436) (lf 1728707) (lf 128108608659657) (lf 98966515908636)) (node (lf 125905692598437) (lf 15906611405) (lf 2023651) (lf 126455917625396)) (node (lf 15906349229) (lf 15101255833) (lf 141304359002361) (lf 16913358972))) (node (node (lf 22541666164743) (lf 4094124061) (lf 140202833862863) (lf 3309933)) (node (lf 118207768879251) (lf 1630279) (lf 1007723) (lf 12080021534)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 2039929) (lf 14228717652)) (node (lf 16040452239) (lf 1117010369560772760) (lf 3178761) (lf 16040452239))) (node (node (lf 86321394720901) (lf 103916399665309) (lf 59930162520133) (lf 9663922192)) (node (lf 51131384569883) (lf 13490495625) (lf 130307497500845) (lf 1638435)) (node (lf 128104447402149) (lf 14698586323) (lf 16846119099) (lf 136353669906516)) (node (lf 97318457409704) (lf 53332555816989) (lf 3309861) (lf 97318457409704)))) (node (node (node (lf 873787397950718084) (lf 846777897163571348) (lf 123709890863261) (lf 3162439)) (node (lf 46732801122323) (lf 69823216705567) (lf 60480052543526) (lf 117657945423896)) (node (lf 29140078370853) (lf 1679437) (lf 7382859856) (lf 126455112319016)) (node (lf 3288703013) (lf 5839142982) (lf 2089087) (lf 15772450916))) (node (node (lf 1105927) (lf 1531963) (lf 69825498701855) (lf 3277149)) (node (lf 99516339626131) (lf 55531042021381) (lf 128108608430249) (lf 117658213859356)) (node (lf 125906229502117) (lf 5436465223) (lf 2056403) (lf 138550545711156)) (node (lf 3288719399) (lf 15101239497) (lf 141304291885280) (lf 139654620758136))) (node (node (lf 9740061023700435124228) (lf 68723570860061) (lf 1843297) (lf 3260783)) (node (lf 204820) (lf 1468229558850871302) (lf 2056427) (lf 14362001438)) (node (lf 783718705347707014) (lf 6510223377) (lf 2056315) (lf 15436677222)) (node (lf 3288719377) (lf 6241869907) (lf 3326217) (lf 3288719377))) (node (node (lf 113811198713999) (lf 139100905971885) (lf 59380406698020) (lf 13087408144)) (node (lf 8117414155484147122316) (lf 745549) (lf 1957999) (lf 14362632278)) (node (lf 8560118009301034123428) (lf 14698569875) (lf 68727731888189) (lf 125358687682646)) (node (lf 3557187603) (lf 53332555767837) (lf 3309863) (lf 3557187603))))) (node (node (node (node (lf 155655) (lf 12550824083) (lf 51132995575837) (lf 3309867)) (node (lf 7674638256168252833928) (lf 516155) (lf 130307497435301) (lf 9664552976)) (node (lf 123705863938193) (lf 1486246157188972620) (lf 8523735087) (lf 1925283)) (node (lf 385069) (lf 50583239802900) (lf 563017030879117372) (lf 138552827412566))) (node (node (lf 4630585349) (lf 4161159206) (lf 139103053652125) (lf 3342663)) (node (lf 46730922074117) (lf 4161241136) (lf 9076870068535266394310) (lf 15771828248)) (node (lf 55528894341157) (lf 7315497029) (lf 1007699) (lf 139649252048936)) (node (lf 7315365933) (lf 9076798001593970114710) (lf 141304358887647) (lf 15772467302))) (node (node (lf 11208302727) (lf 8254906427) (lf 52232641437727) (lf 3318163)) (node (lf 99516071190661) (lf 125908377215173) (lf 1117020816129425608) (lf 15771861020)) (node (lf 3154452519) (lf 7449862223) (lf 1126035161941164210) (lf 15033983072)) (node (lf 7449600047) (lf 16711852185) (lf 3195139) (lf 7449600047))) (node (node (lf 92919001325701) (lf 8389107757) (lf 6510313552) (lf 3187075)) (node (lf 1269787) (lf 127007083520135) (lf 8389501005) (lf 1925150)) (node (lf 26940786647049) (lf 1728595) (lf 8523833403) (lf 17047289982)) (node (lf 401453) (lf 14832853203) (lf 3293461) (lf 401453)))) (node (node (node (lf 1335429) (lf 32988906012692) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 7748434236364146507923) (lf 516127) (lf 1062975421309026468) (lf 10200793112)) (node (lf 417827) (lf 1925325) (lf 131407143362735) (lf 98967321215016)) (node (lf 1532077) (lf 117112149942421) (lf 141304224653501) (lf 15033262176))) (node (node (lf 11074084997) (lf 101716973658265) (lf 69825498701915) (lf 3260747)) (node (lf 46732801187861) (lf 491568) (lf 9076870068535266164902) (lf 10469228572)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 679987) (lf 117659824472116)) (node (lf 12684992677) (lf 14430150809) (lf 9445881521099197104318) (lf 16643981419))) (node (node (lf 13356032135) (lf 16845889723) (lf 105785658223678075989245982) (lf 3228003)) (node (lf 117110136348821) (lf 7822338331541218279556) (lf 893035) (lf 286750)) (node (lf 56627600613383) (lf 16040845519) (lf 17114783975) (lf 16644595832)) (node (lf 11745419407) (lf 16711753881) (lf 3293443) (lf 11745419407))) (node (node (lf 110512261243017) (lf 68723570810909) (lf 13060772241828668530722) (lf 3342715)) (node (lf 120407060603027) (lf 13490512069) (lf 110016824868412175078228012) (lf 11275624488)) (node (lf 26391030841352) (lf 6107619411) (lf 16980598971) (lf 126458065109076)) (node (lf 401425) (lf 1810525) (lf 3195173) (lf 401425)))) (node (node (node (lf 1597575) (lf 101716973625493) (lf 139103053766813) (lf 3260741)) (node (lf 46730922074131) (lf 8523341855) (lf 56631493189671) (lf 13087473688)) (node (lf 1466531) (lf 1794243) (lf 7449976881) (lf 117659019165736)) (node (lf 1532067) (lf 1761367) (lf 1153060609606779068) (lf 139653010145376))) (node (node (lf 11074183301) (lf 101716906541208) (lf 53332690001951) (lf 3244369)) (node (lf 83418980840614172431630340) (lf 1859779) (lf 128108608659625) (lf 13087506460)) (node (lf 99517145063557) (lf 15906480269) (lf 2023635) (lf 12080472116)) (node (lf 15906218125) (lf 16711868617) (lf 141304359002337) (lf 17046683755))) (node (node (lf 22541666164741) (lf 8389107771) (lf 140202699612375) (lf 3342701)) (node (lf 118207768879239) (lf 56630687948871) (lf 1941739) (lf 1597470)) (node (lf 96218610196615) (lf 6510223439) (lf 17249018089) (lf 14362935382)) (node (lf 1450033) (lf 1117015867118911640) (lf 3211529) (lf 1450033))) (node (node (lf 95118293082253) (lf 139100906021045) (lf 55531981545509) (lf 10939924496)) (node (lf 51131384569877) (lf 15638012041) (lf 139104127393965) (lf 1638563)) (node (lf 101716168319113) (lf 14295916691) (lf 9372081034554964132026) (lf 138552693194836)) (node (lf 1466419) (lf 68725718605909) (lf 3326245) (lf 1466419)))) (node (node (node (lf 1089541) (lf 828761849185206420) (lf 139103322218653) (lf 3211591)) (node (lf 15944596496389) (lf 4228243487) (lf 56631426072614) (lf 123155503644696)) (node (lf 55528357437477) (lf 5436448837) (lf 7382859824) (lf 11275165736)) (node (lf 4094042157) (lf 6308945990) (lf 69827176546398) (lf 136354743648356))) (node (node (lf 1006706695) (lf 4228358203) (lf 69825364451415) (lf 3342685)) (node (lf 117108525670547) (lf 1459212463857246212) (lf 136904835899593) (lf 123155772080156)) (node (lf 125906229436549) (lf 6376005711) (lf 2056371) (lf 139650057355316)) (node (lf 4228259887) (lf 16711950549) (lf 141304291852512) (lf 139654889193596))) (node (node (lf 110510650499207) (lf 4094074925) (lf 53332690051153) (lf 3285391)) (node (lf 1677885448) (lf 118211393167559) (lf 1941613) (lf 15033171998)) (node (lf 1035923583015338118) (lf 12396644407632502292496) (lf 8523849851) (lf 1638507)) (node (lf 401455) (lf 8255152219) (lf 3326221) (lf 401455))) (node (node (lf 113261375774854) (lf 139100905971869) (lf 55531914428452) (lf 13422952464)) (node (lf 8117414157133615890572) (lf 876621) (lf 8523735143) (lf 15033720928)) (node (lf 8560081976655523119240) (lf 8043744303020015894674) (lf 68726792364093) (lf 126458199326806)) (node (lf 483379) (lf 68725987057741) (lf 3162411) (lf 483379))))) (node (node (node (node (lf 1161947396767268868) (lf 1482805) (lf 68725718556701) (lf 3326251)) (node (lf 3422724115) (lf 4228341791) (lf 1062977070778040516) (lf 136349106503696)) (node (lf 123156108116120) (lf 1695949) (lf 110621361574202983892762670) (lf 16644333688)) (node (lf 10994736881380318609442) (lf 46734747664404) (lf 68726725247036) (lf 139652339056726))) (node (node (lf 2483200005) (lf 507954) (lf 8265136760400524181660) (lf 3162443)) (node (lf 46732801155093) (lf 507964) (lf 9076870068535266394278) (lf 136349643374616)) (node (lf 55528357404677) (lf 7315628109) (lf 1007667) (lf 13087703092)) (node (lf 11879686309) (lf 15101255893) (lf 9445881521099734106334) (lf 136354877866086))) (node (node (lf 13355786375) (lf 12819341499) (lf 69825364418591) (lf 3342687)) (node (lf 117110136316053) (lf 125907571875973) (lf 1117020816129196200) (lf 136349911810076)) (node (lf 56628003282983) (lf 16040730831) (lf 17114800375) (lf 15302418532)) (node (lf 11879702695) (lf 16711950537) (lf 3227907) (lf 11879702695))) (node (node (lf 110512261111941) (lf 8389107741) (lf 9445746397716005126304) (lf 3195259)) (node (lf 10404369013426501156891) (lf 127008023109831) (lf 8389500973) (lf 16643981342)) (node (lf 216195324652584968) (lf 5839167571) (lf 114248139091603012690067514) (lf 117661971955796)) (node (lf 3288670225) (lf 14967070931) (lf 3326229) (lf 3288670225)))) (node (node (node (lf 1597573) (lf 29140413874196) (lf 139103322218715) (lf 3178821)) (node (lf 1220629) (lf 1040447) (lf 1062977070777794724) (lf 10939990040)) (node (lf 811043) (lf 1695939) (lf 1076488969238724782) (lf 13087604776)) (node (lf 1433763) (lf 14832803989) (lf 139104127525053) (lf 15772418144))) (node (node (lf 13221568645) (lf 136901614280873) (lf 53332690034719) (lf 3293515)) (node (lf 46732801122309) (lf 1614019) (lf 9076870067985174806694) (lf 10940022812)) (node (lf 88255274414894044026257412) (lf 15906480325) (lf 67076786634802) (lf 123157382692916)) (node (lf 11611185293) (lf 15101255881) (lf 9445881518900173848766) (lf 16644923512))) (node (node (lf 1122313) (lf 1548349) (lf 140202833862875) (lf 3309923)) (node (lf 117110136283269) (lf 8412634141899923931268) (lf 909419) (lf 1335326)) (node (lf 6912598055) (lf 16040714383) (lf 17114783959) (lf 16913031292)) (node (lf 16040452263) (lf 1008923978503880856) (lf 3326211) (lf 16040452263))) (node (node (lf 7379454317793297612932) (lf 68723570745373) (lf 15504023779) (lf 83572547584016)) (node (lf 119859250946194) (lf 14027399367) (lf 139104127590605) (lf 12080930868)) (node (lf 26391030824968) (lf 5839151123) (lf 17114816731) (lf 14227955796)) (node (lf 97318524493969) (lf 53332555817045) (lf 3227941) (lf 97318524493969)))) (node (node (node (lf 1335443) (lf 103915996881045) (lf 139103322218709) (lf 3293509)) (node (lf 29139004465171) (lf 4228341791) (lf 61029808136231) (lf 13423018008)) (node (lf 1859747) (lf 1925339) (lf 7449747505) (lf 123156577386536)) (node (lf 1925307) (lf 51682885648454) (lf 1139548160517701820) (lf 126459138850916))) (node (node (lf 13221666949) (lf 136351858458776) (lf 69825498701903) (lf 3178845)) (node (lf 83418980840616371454885892) (lf 1613893) (lf 136904835915977) (lf 13423050780)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 2023603) (lf 15772057652)) (node (lf 8707709976289488437388) (lf 14430052505) (lf 141304358969569) (lf 17047576702))) (node (node (lf 22541666230281) (lf 33539064504349) (lf 140202699579599) (lf 3211631)) (node (lf 83573018345606) (lf 56630687883271) (lf 1958123) (lf 1638430)) (node (lf 127005338443943) (lf 6510223437) (lf 17249018041) (lf 15034024032)) (node (lf 3288719401) (lf 1794139) (lf 3227913) (lf 3288719401))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 59930162274341) (lf 92368640737296)) (node (lf 270231922305826828) (lf 8560226109437932765320) (lf 1067481769849749676) (lf 14228414548)) (node (lf 128105521160357) (lf 14698602707) (lf 2072701) (lf 139652204838996)) (node (lf 434227) (lf 53332555767885) (lf 3211559) (lf 434227)))) (node (node (node (lf 872488965) (lf 846776247694688404) (lf 139103053717709) (lf 3227975)) (node (lf 29139004497941) (lf 8523341871) (lf 128108608413863) (lf 125354526933016)) (node (lf 29139809902597) (lf 6241787981) (lf 7382630448) (lf 15771959336)) (node (lf 7315267629) (lf 14430134471) (lf 69827176546366) (lf 138553766936676))) (node (node (lf 2617319431) (lf 4094124083) (lf 52232909938719) (lf 3211615)) (node (lf 117110136283283) (lf 1459221259950268420) (lf 136904835899561) (lf 125354795368476)) (node (lf 6641602578041397330052) (lf 7449747535) (lf 1859795) (lf 1638595)) (node (lf 7449485359) (lf 15101239449) (lf 141304157634784) (lf 7449485359))) (node (node (lf 92919001325703) (lf 4094074909) (lf 53332622934096) (lf 3309935)) (node (lf 204808) (lf 127007486189767) (lf 8389501029) (lf 15301640222)) (node (lf 1384489) (lf 114912858284177) (lf 8389615707) (lf 1925320)) (node (lf 3288703017) (lf 6376087635) (lf 3178773) (lf 3288703017))) (node (node (lf 44533509398537) (lf 139100905906333) (lf 59380406452260) (lf 116557896908816)) (node (lf 34086941048846) (lf 745551) (lf 7449927759) (lf 15302156388)) (node (lf 8560118005452542083208) (lf 1744981) (lf 68727664902236) (lf 14362173526)) (node (lf 417811) (lf 53332555702301) (lf 3195179) (lf 417811))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9a2b3c4d30acd 0x10c41cb47bf851a 0x4d411047c185aa 0x15742d047c38192) (w 0x1f1e1b383988f8b 0x1f262bf85250705 0xbda3e5c5250b41 0xcc403c47cd8976)) (q (w 0x1f3e21a839c80f3 0x7dc3e8c0a70419 0x1f5605380da8fa7 0x1f5e0298055000d) (w 0x1f6629b8541094d 0x13da3edc4fd0b3d 0xcbc10f81370262 0x89a1c6c543071a))) (q (q (w 0x1f7e2d087dd8a4e 0x89a3f0c52d0731 0x15a42c847e383ee 0x1f9e1b383848fcb) (w 0x1fa605c80c50035 0x86a3f5c55d0b05 0xe6a0bac21f02ea 0x111c1cc47ed86ce)) (q (w 0x11ac24c47ef86ce 0x1ca41e0872a8fe3 0xf343a947f38e72 0xf0c3b947f5878a) (w 0x1a623fbc7f50ec2 0x1a9c3fcc6970782 0xf2c3ab47f78fee 0xf243b047fb879a)))) (q (q (q (w 0x1a723fec7fb0f22 0x1a9c3ffc697078e 0x19a431448018ffa 0x20162b485949007) (w 0x201e11682310e41 0x20263ab83c30ed1 0x20241e483bf0ea5 0x1d5c1db87789013)) (q (w 0x20361e487549017 0x12aa405c80b0766 0x14942ce480f85c6 0x1d941e487949023) (w 0x1b5c1e486dc9027 0x1c341198738902b 0x15a42c94807900e 0x4dc3cd8198902f))) (q (q (w 0x168240cc1110262 0x16d4402481b851e 0x207e0988198903b 0x208635980c70d71) (w 0x1ce2411c5370435 0x83a412c729079a 0x13742cb482783ee 0x16cc3b2482987da)) (q (w 0x164a416c7631057 0x31c3bb482f8a7a 0x191431748318e7a 0x20ce0c383050c0a) (w 0x181a41ac2030435 0x11f2303c1870ba2 0x9f42ca48378a56 0x20ee14182aa9073))))) (q (q (q (q (w 0x208406080c30e55 0x1c1c3a6801a8187 0xedc1e687828e0f 0x1d841dc87548e9b) (w 0x9f410d48218e9a 0x87c2a18392907b 0x151c2d98558907f 0x210e1fc86a89083)) (q (w 0x1b72422c22f0ab1 0x44c0bf41038206 0x13742cc48478222 0x212e2b185a09093) (w 0xe1a426c56b07d5 0x18140c3484f8a5a 0x12ec0ac81808c0b 0x214e20e883890a3))) (q (q (w 0x3b61bd80ed07d5 0x6a1bdc7cb0731 0x8aa1f5c6cf0daa 0x48410846d5851e) (w 0x215626f85868f97 0xab242bc5b10b75 0xa3c112485983d2 0x21763df868c90b7)) (q (w 0xab242fc1210415 0xa3436c486183da 0x219619784f890c7 0x1a32433c2c50915) (w 0xa343464869886a 0xc14401865690d7 0x21be13382ac90db 0x10cc42d85271035)))) (q (q (q (w 0x21ce14a82aa90e3 0x171a43ac5690b4d 0x1c30088778cc6 0x122c0d884f890f3) (w 0x6c40c1487b890e 0x3ea43ec4f90356 0x9ec0cc40eb81d6 0x22060a1887090ff)) (q (w 0x18aa43fc27510fd 0x21de182800710ee 0x872441c02b02d5 0x7dc105481f903e) (w 0x221e331862a910b 0xe5a444c3c10d2d 0xa3c155488b8866 0x223e2778486911b))) (q (q (w 0x1512448c4ef0911 0x81610288938ada 0x89244ac24f0435 0x9fc0cc489783ee) (w 0x73403e427f84ee 0x173e2e885ce9133 0x60c24581ab10c9 0x174611781370912)) (q (w 0x21961c1852908f1 0x226e1c182b7090d 0xb4c44ec367072d 0x1a5c171869b10d2) (w 0x20d2434c8890d32 0x1f0c00d88898176 0x22860908168913f 0x225a451c55d0afd)))))) (q (q (q (q (q (w 0x15ac2a248a5851e 0xfec0568384914f 0x1f4e13087d29153 0x1182455c2610419) (w 0x22be1fc88ad8852 0x1cc2455c1f71155 0x137426f84890fa6 0x22c60b883f90afe)) (q (w 0x72c2ac815b045e 0x22bc2d385af0ab6 0x127c02681130a92 0x22be43484a10946) (w 0x16bc2b881cb0545 0xf0417583490b4e 0x22ce02682b10ece 0x169a45ac3a10b5d))) (q (q (w 0xa8c12683a18742 0x22cc45bc8b50396 0x22e613082a69167 0x7a415548bb8e52) (w 0xd242b78458917b 0x116245fc5af0b52 0x169c2a2834907ce 0x72c151824d0496)) (q (w 0x15244598395117e 0x22bc25084a308b6 0xf9e2b88198849b 0x1d52457c2610559) (w 0x1602459c7670782 0x230613088bf89ce 0x1d92459c8811165 0x22cc3bb88c38782)))) (q (q (q (w 0x231628a85809167 0x22cc17183ab0ea5 0x22be0f488ae9167 0x118a459c24d1165) (w 0x28435948c786b6 0x232e1a984649193 0x1cf42ae88b10ab1 0x22c6250849f0a92)) (q (w 0x1224466c4dd0afd 0x21143e988b0919f 0x1a458c49f0a92 0x1dea468c5c90b8e) (w 0x234e26e84df090e 0x15fa46ac2610b05 0xfa404648d789be 0x4f42a2801b0aea))) (q (q (w 0x64c0c88213042a 0x15dc089815b046a 0x137c23c408d8ab2 0x8561c185290427) (w 0x15fc26e808d0911 0x10cc44e408d8aba 0xbb443888d287d3 0x23661bf845b079e)) (q (w 0xb8c46dc4df0eb1 0x22cc250814311b2 0xa3c45e48d9893e 0x1c5246fc71111bb) (w 0x2386438828f117a 0xfe42ae88d90afd 0x1fb43c348d99166 0x2364471c76505c6))))) (q (q (q (q (w 0x236612688b305a6 0x121a471c2d311c5 0x116c1e782ed119a 0x23362ae83f906fe) (w 0x23341d1839f0119 0xfe445888d911c6 0x1524158824d1166 0x21a4250849f009a)) (q (w 0x936192857e811b 0x6621d1c2030035 0x116c2dd48b182ae 0x2362cd808d0aee) (w 0x61a459c0a7104d 0xcbc166487990f2 0x1744244848b005e 0x6440ad48cd826e))) (q (q (w 0x80c18585450aea 0xe400d82cd06f2 0x44c15884870912 0x15c0b34575809a) (w 0x204388867d03d2 0x6640b3c1cd038e 0xcc42a285750ae2 0xde4101830d0652)) (q (w 0x4ec00d82cd00de 0x122401c8119026e 0x50c08982b1090e 0xcac0b341cd809a) (w 0x15c427c8199066a 0x1d9426a81430226 0x1bc1bc82030a8a 0x46409d813d0036)))) (q (q (q (w 0x15dc02681130562 0x56c0c484f880df 0x2334037848b065e 0x44c15881cd09aa) (w 0x832037c577009a 0x235413080a70a4e 0x1ca20e6c70d02cf 0x8a2194c3f902ce)) (q (w 0x1bc194432b8a5a 0x128424f8549011a 0x1be171837f10d2 0x2361fc816710d1) (w 0x15fa194c601030d 0x15fa2b8c3850a4a 0xfe42b845758a4e 0xb8c3ac84df0ae3))) (q (q (w 0x23562918478919b 0x233246cc62b0609 0x9cc0cc48cd80de 0x4d41d148e384f2) (w 0x1e6a1d1c2210436 0x238c35b48e590aa 0x239612783f911ca 0x136c29e8249103d)) (q (w 0x8bc47283a28493 0x13408982b102ae 0x14942c1481f85c6 0x15fa473c38311cb) (w 0xd5c18288e98abe 0x171c2e4862b06aa 0xa0c21485b08c57 0x18ac3eb816c91d7))))))) (q (q (q (q (q (q (w 0x1c4446d81e908ca 0xfe40a1875d0de6 0x25404782e3103e 0x23446687290142) (w 0x1be171886900de 0x2363cf85b30f41 0x1d943b185690741 0x18ae0c682a28743)) (q (w 0xb8c25185490741 0x1d8a1d0c2e3105a 0x7a445046f385c6 0x20b605086b6903f) (w 0xb8c03788df0741 0x80c4498198919b 0x22cc39448938262 0x224c26d854491db))) (q (q (w 0xac400d88ed0406 0x128402681130a92 0x224e0ab811905c6 0x2334449813511d9) (w 0x21a41718119073e 0x8642c585449127 0x7d40a1885a8b17 0x23222c5c58b11db)) (q (w 0x23be07088c9814e 0x23bc13f8075036d 0x23be0f88183009e 0x15b42a281f510b5) (w 0x1512477c8ef0332 0x44c477858911da 0x55c250849f0286 0x1626250858b0cfa)))) (q (q (q (w 0x162c2c487d50e6d 0x7b444645898942 0x1524171839f0b12 0x162603e8080873f) (w 0xe844498557073d 0x1ca21cfc86900de 0xe7c4228143114a 0xe84171849f0a92)) (q (w 0x13c4244439f80de 0xe7e1cf88cc8743 0x1a2c5c3f70705 0x227a2e0c5c30b82) (w 0xe7c37945c3845e 0xa34374406f80de 0x1bce169839a873f 0x1bc3c2889386ce))) (q (q (w 0x22961fd8460913f 0xf9a466c4350da5 0x234c2ba43e789b6 0x116c1e782ed0452) (w 0xdfc250849f0286 0x1bc44f889307f2 0x1374292889a913f 0x21542c385830ef6)) (q (w 0x171c3eb80de9137 0x171e0c386010b92 0x1b4a2e4c2950db5 0x21c439e4601852a) (w 0x36a3ebc1430e5a 0x21c437548d3811e 0x23be146822a91db 0x50c16987cf11d9))))) (q (q (q (q (w 0xe12476c89f0b66 0x21a405088f187f6 0x23cc296885a91e7 0x23b42d987870286) (w 0x2382479c89f00de 0x23cc35d827d0b86 0x1f543eb88ed0f0e 0x50c08982b10b66)) (q (w 0x21a4037889f009a 0x1f5e2b485a88b87 0x8aa434c1430da9 0x1e1c3eb88e18506) (w 0x21a43f681430a92 0x227c2e184a305a6 0xf043b3406f80de 0xeac3aa45c385c6))) (q (q (w 0x227e0fb822890d3 0x37a2e1c5c30ea5 0x21c43aa48ed809e 0x23ce089815a90e3) (w 0xe6a47ac3c10e21 0xb2c24548f78656 0x215e29e88568597 0x50c16988f70ea9)) (q (w 0x86a47cc3ab0782 0x170a47dc55910ae 0x23e40a182d311ee 0x218c155406f80de) (w 0x23e62cd85ba8b87 0x38247ec2610b01 0x149c2c148ff8146 0xa343564901841a)))) (q (q (q (w 0x241604980da9207 0x241e38a84330e49 0x21c2484c3b900dd 0x1baa438c9090286) (w 0x21d43b2490b851a 0xbac1a488711056 0x13415885491212 0x20ae03783cd0946)) (q (w 0xf14438c7ed0ee9 0x24243c2806f05a6 0x2b4106482b9056 0x243e1468896921b) (w 0xbaa488c2950b41 0x224c3c34913879a 0x10d41cb48938eee 0x226a48ac2d306ce))) (q (q (w 0x128424f891504c2 0x18fa44dc82b07f2 0x113622683051006 0x6a401c5531041) (w 0xf34037491580ca 0x1b6244dc89b0dae 0x226e44d806f078a 0x226a48bc525072d)) (q (w 0x1b4244dc143121e 0xee444d491983d2 0x233444e489b80de 0x1bc1e2872b05a6) (w 0x226e44d89090e5a 0x8740c182031229 0x24563fa806e913b 0xe8c0ad81cb11f5)))))) (q (q (q (q (q (w 0x15dc42b43a38226 0x15142ad858290af 0x23ee1fc83c506fa 0x2c166887b0281) (w 0x55c42b821d11f6 0xf1425081890396 0xe8c48a824f0622 0xbac18983070692)) (q (w 0x44c3f48909079a 0x15dc2ab889b00de 0x13424f84a308b6 0x128641585490562) (w 0x6640d681a91139 0x9242dd85b1048e 0xd241d184a102b6 0x1fa41e682eb0626))) (q (q (w 0x44c48485571136 0x127c02682b10a92 0x15dc037845b0946 0x8cc2ac41ad9056) (w 0x1342a4811302b6 0x9260d6806f093e 0x1d9a1d1c55d1035 0x12861e288810772)) (q (w 0x22d42d783491225 0x12843bb47e98562 0xfa441044a1878a 0x1fa425082d30aa6) (w 0x6b4124804d0396 0xfa62a484a300de 0x1fa41f483b91125 0x6b412481cb078a)))) (q (q (q (w 0x128c026854900de 0x6b647b877880df 0x16bc1a482eb078e 0x50c0ad81cb116a) (w 0x13415882d30226 0x16bc14188ba82b7 0x6b41e382eb0692 0x21c2124c2b105a6)) (q (w 0x9243c98785077a 0x13416981430ad2 0xd241e382ea8493 0x56c42282490b4e) (w 0x128c2a4849f00de 0x1de21a4c04d0562 0x169c2148349073a 0x56c42282d30492))) (q (q (w 0x152424f84a300de 0x9260a1822a82b7 0x128c2a488b702b5 0xd261e3876482b7) (w 0x1bc0ad83e98f2a 0x122c197848882b7 0x12861e586aa893f 0x36a251c4dd0a39)) (q (w 0x1bc1f447e98142 0x6b417187569057 0x20ac2db814305a6 0x1b720adc06f02b6) (w 0xee434e41ad8f7e 0x215e48786dc9057 0x11ea438c4471221 0x224e10788818a56))))) (q (q (q (q (w 0x126244dc4070fcd 0x86244ec39b0a52 0x6ac2c9853d034e 0x22d62038384834f) (w 0x1524258846f0955 0x22ee2858198916f 0x160a308c6690c21 0x50410c48fb880e)) (q (w 0x882484c18d0402 0x14a424e490f8232 0x244e26f85809223 0x86a48ac0c10441) (w 0x24441cd491b8a7a 0x247615b847c9223 0x86248fc0470955 0x150410e49218a82))) (q (q (w 0x173e2e780069247 0x1472492c46b0935 0x93c487492789fa 0x24a6235849c921f) (w 0x346008800901a1 0x1b02495c0ad1169 0x1ada496c7a904ce 0x184a497c76304ce)) (q (w 0x221e15f8305110e 0x16b62d685310b5d 0xc601881af0281 0x2262019c03300f1) (w 0x44401840498092 0x1e626b850e8063 0xdf20d7c2b105d5 0xabc16842eb8566)))) (q (q (q (w 0xb3615782cc85a3 0x572167c2af059d 0x135c288415d8226 0x13de26a84f686fb) (w 0x50227cc4d509f1 0x44409f41418222 0x13b626684ec827f 0x4aa0a9c10b02a5)) (q (w 0x133c283412b8212 0x11b6268846c8a0f 0x4ba096c1090259 0x184428412f8212) (w 0x69e13d81a68a1f 0x242213dc4d510f9 0x13541c64195832a 0x14462e68006871b))) (q (q (w 0x1a2d7c5c5000d 0x17f40c340078b96 0x172e2ff81868b8b 0xc120c3c603030d) (w 0x18a418245cd8c4e 0x17fe31683048bfb 0xc12301c62f0609 0x193423643058c62)) (q (w 0x18a6328846c8c4f 0x11b2316c64b08d9 0x1924236462f8c9e 0x18c6336856688db) (w 0x159a324c6670acd 0x199430d45678cd6 0x171633285c48c37 0x11b22e6c6650b99)))))))) (q (q (q (q (q (q (q (w 0x19a42f6446d8cca 0x16be33485ae8bdb 0x17f22e5c6690b95 0x19a431645fd8cd2) (w 0x192633486488c5b 0x17822ebc6630bad 0x198c2f745e18cc6 0x17e633185f88bdf)) (q (w 0x187a309c6630c25 0x198c313461f8cc6 0x17c632e85f08c4f 0x1762325c65d0cb5) (w 0x197430a45d98cba 0x188632e86208c2b 0x61a003c65d000d 0x19742ff41878cba))) (q (q (w 0x179632285e48bff 0x188a30bc6450c2d 0x191432146238c8a 0x144632285108c87) (w 0x17d2301c6450c05 0x18342f445f58c1a 0x176e30685da8bd3 0x17722f3c60d0bcd)) (q (w 0xc3c00d45dd8c1a 0xace159801a861f 0x6a157c2af0035 0xac400d460d8e96) (w 0xad615a801a8563 0x6a184c3090035 0x1c3c00d4315862a 0x19363a3801a8c8b)))) (q (q (q (w 0x6a327c73f0035 0x1d3c00d46518e82 0x19763a8801a8cb7 0x6a331c7430035) (w 0x1a5400d46658e92 0x19a63a2801a8ccf 0x6a335c7270035 0x1ad400d466d8cf6)) (q (w 0x6600c83188037 0xc6233dc6f10631 0x5418c400f801e 0xc66382867a802b) (w 0xad2306c7030c19 0x43c31442b5822e 0x18be087862e8c53 0x18b2236c10f08d9))) (q (q (w 0x43c313462d821e 0x189e3768644821f 0x193a322c6ff0c99 0x1bdc328464d8dea) (w 0x1946384865a8c9f 0x198a32dc70b0cb9 0x1c04332465d8df6 0x199634786668cc7)) (q (w 0x19aa333c6fd0cd1 0x19d433646698dde 0x6e357801a8cd7 0x224a2e8c4bf0ba1) (w 0x1374246466d8242 0xa343f146758b0e 0x1a56090847e8cf7 0x1ad609088370415))))) (q (q (q (q (w 0x1bc60fd81f910f1 0x3c00a80190e0d 0xa3411347018f5e 0x1c3e0d985948e0b) (w 0xa843f1472789ee 0x1d060fb820c8e7f 0x1d0e09b82030439 0xab23a2c295054d)) (q (w 0xc94419474784be 0x11ec23e84cd033e 0x16ac0e882a28e93 0x1d3e2b488750e97) (w 0x1d46222843f0c05 0xaaa3d7c4fd0e65 0x1c9c2c8483783da 0x214614686d68e4f))) (q (q (w 0x5ba43ec2670f7d 0xe4a02bc1eb00ae 0x159440d41eb856e 0x226612782ac9127) (w 0x65410080350431 0x65630782bc806b 0x11ec23c85cd0246 0x11ec291857e9213)) (q (w 0xdac1b488769263 0x24ce1ab846490ef 0x216249ac1b109ed 0xccc49a4937849e) (w 0x14dc2c985950432 0x213c10649358a62 0x51c0a68878909f 0x24ee2b485aa9273)))) (q (q (q (w 0x24f626e84fb0a39 0x86a2e1c1e90b85 0x212a01ac201006a 0xd5c182484b885a) (w 0x212c2e7893f86aa 0x13dc29e85969283 0xc403a8077043e 0x274070494381fa)) (q (w 0x251e0a58924928b 0x20a623288290a41 0x21e24a4c42f08c1 0x133c28e494b83fa) (w 0x4240b4494d899a 0x194c27641098216 0x25406d410b8c06 0x15402985ce929f))) (q (q (w 0x89a4a8c94f01be 0xfbc1c1495383fe 0x255e216846092ab 0x153c49d495987de) (w 0x25761f6884892b7 0x25224afc4650a42 0x14b4113494987de 0x258e239852e92c3)) (q (w 0x86c27d81f50a3a 0xf8404782bf0b62 0x11841c283830852 0x21dc30c893f07de) (w 0x14dc1ab835512a2 0x14c0fa82270506 0x23c05280df0436 0x24fc1f78369070a)))))) (q (q (q (q (q (w 0x57c06c823912a2 0x253408485691052 0x252437549658b86 0x257c4a8893f12b2) (w 0x4244a689650b7a 0x1b9a4a8c5c308b6 0x15b42ca4959851a 0x9c40c3860a92cb)) (q (w 0x259e1fb89328c17 0xe4c4a181b50065 0x108c066859701fa 0x3f4018821e8067) (w 0xca4a1c423019a 0x178a019c9430a7a 0xfcc4ab4007800e 0x11ec09182bc9287))) (q (q (w 0x254c4a0495788f2 0x242c1554941851e 0x37c02a80531282 0x242e4af894d0212) (w 0x242a167c039059d 0xaaa485c45b0b7a 0x57c1b880331206 0x240e04880da8067)) (q (w 0xa142e3c28b0b8d 0x42415682630556 0x25444a680331206 0xea419782ce8067) (w 0x3342cb83930442 0xdc411c81070846 0x57c22d80d90ad2 0xce4a8890b0066)))) (q (q (q (w 0x41e150843b0b45 0xcc155828d0db5 0xa861d487608067 0x1e0a167c3330b29) (w 0x24428843718542 0x11ac27e84989207 0xce44c80329217 0x1edc00780150cb5)) (q (w 0x1cc03180849283 0xa6e14d85a080e7 0x146a4a8c05301bd 0x25a6266895f899e) (w 0x1192019c1e90065 0x16043d8496b87f2 0x24fa4b6c4cd09a6 0x11942af82410c0e))) (q (q (w 0x24c24b7c5870afe 0x118a4b8c4df07f2 0x24fc182851f068a 0x157c4844973929a) (w 0xe7c15549098a46 0xaac0e2896e873f 0x25c426f811d0a3a 0x171a4bac3f9129a)) (q (w 0xaac12a8265129e 0x2534084839f055a 0x25bc1f88972873f 0x9941ab81c50c0e) (w 0xaac290851d04aa 0x1dd43b584df055a 0x7a4084894d073e 0x134c2bf439f8066))))) (q (q (q (q (w 0x25be1d487628b8f 0x5bc23f80550579 0x181c11e87c492ef 0x71415549798a0e) (w 0x11ac4bb811d12f2 0x17f4307865712ae 0xfc422e89730b9a 0xd5c48489130afe)) (q (w 0x137c290851d06aa 0x160a084c94d0212 0x242612d86578ac2 0x1d624abc54f0b61) (w 0x7a44b781090752 0xe7e019839f06fe 0x1e140f489750211 0xcc1cf86f90ef6))) (q (q (w 0x42611c82208067 0x167a150c2a10ee5 0x168a1cfc1bd037e 0x167a37cc1bd037e) (w 0x1b5a4b7c4d3099e 0xa423f49739292 0xaf42e7861892eb 0x134423d49778052)) (q (w 0x6f40dd822a92f3 0x171e26685c692f7 0x21924bec19d0b0d 0x195a432c4e90572) (w 0x23542bf465784aa 0x2da4bfc4e9063a 0x6ec4924007800e 0x29407040b7837e)))) (q (q (q (w 0x11ac23d498180aa 0xd041a284989307 0x261e18e82bc930b 0x25d24c4c46b08f1) (w 0xc9c23f49758246 0x244206498b8646 0x17fc468863b012a 0x14f42ca498d91b2)) (q (w 0x133c2ce498f843e 0xc9c23c499189a6 0x265617184a49327 0x10dc231833f0b39) (w 0x25e62668978886f 0x16024cbc289054d 0xa1c15348d591aa 0x23c10f499984aa))) (q (q (w 0x2676013816a9337 0x5ba4bec19f12f9 0xb424cfc12300aa 0x46423f43318662) (w 0x268e23b85869343 0x11e24d2c2910555 0x167a4d3c4cd09a2 0x108c35649a98aca)) (q (w 0x26b600c83ea9357 0x26be18e83210f91 0x118243cc26510f1 0x9544cb49b187f2) (w 0x75c0ef8604932f 0x33413e810883af 0x3c00a865c9367 0xe0a4dac7810032))))))) (q (q (q (q (q (q (w 0xd0c24e49b786d2 0x26e60a5846b128e 0xfb41fd88390d6d 0x253c4c088d09377) (w 0x47423f49bd92a2 0x25561b48954937f 0x25063db80191281 0xaaa4e0c5b3102d)) (q (w 0x14824e1c1e910a2 0xd6423249c589be 0x271e200846086b3 0x272608a81110431) (w 0x6a10ac3f90429 0x22f200dc0cd019e 0x99415640cf851a 0x6e05f801a9397))) (q (q (w 0x12ac25281cf11e5 0x273614682aa91e7 0x4644e7c14b02d1 0x274e0e8807893a3) (w 0x27024adc95b10ea 0x13dc4e042cf859e 0xcc1da89c29383 0x27562ae859c8067)) (q (w 0xcc4ebc0cf0db5 0x2766101821e8067 0x16c21a3c34706f9 0x76c4d249db8546) (w 0x269621786d083b7 0x118a4eec0b70555 0x10c16c4985930a 0xafc30b865285b3)))) (q (q (q (w 0xa2c0a782248ca7 0x27860a8822893bf 0x12624f1c6050a22 0x26164c2833f0676) (w 0xab24f2c1190439 0x10e423141e383c6 0xaec052838893cf 0x12940ad84a693d3)) (q (w 0x27ae2a3859b02b7 0x86a4f6c28f054d 0x13f44ea49ef8182 0x27ce26f851c93e3) (w 0x247a175c2eb0a89 0x10d42304045808a 0x27d61ad8464923f 0x24fa4fbc4fd0b45))) (q (q (w 0x4ac23289490bea 0x248c24549f98576 0x170430782be93f7 0x27fe2a4855893fb) (w 0x1be252806f094d 0x121a500c43508c5 0x1374501c4b108de 0x281e1da8710940b)) (q (w 0x1524258846f00dd 0x282e281859c9413 0xbda506c5471275 0x105c2cc48cb9196) (w 0xfc42158460941f 0x284e4be82ac9423 0x15742cf4a1584ca 0x254c0a7894a942f))))) (q (q (q (q (w 0xe124a5c22b044e 0x15121efc3d907be 0x27c06d4a1988de 0xa94462859e9437) (w 0x287621988a4918b 0x129250fc137043d 0x28862a6850905be 0x88205ac0b501f1)) (q (w 0x265207cc22d026e 0xa3441b4a238aa2 0x289e2428392944b 0x214a514c4230b2d) (w 0x11bc4334a2b8ad2 0x28be162848e945b 0x86a518c5b910a5 0x16cc5064a338462))) (q (q (w 0x28d614688b8941b 0x169a0f3c1e70555 0xa3c2cf474b8e96 0x28e614787da946f) (w 0x122a51dc32f09ed 0x89a448c891059a 0x28fe0fb8a3d851e 0x151c2d389d30b55)) (q (w 0x2906162848693a7 0x87a521c1f70a5d 0x8720bbc21b02ee 0x6d427c4a45826e) (w 0x2926237848a948f 0x22fa525c28f0549 0x6cc27c48bf84ca 0x293e0f482a4949b)))) (q (q (q (w 0x161a528c1e90a3d 0x9841054a5384c2 0x295e12782a694ab 0xe0a52cc15902fd) (w 0x20ec2d84a5b87f2 0x297e10482ac94bb 0x298620b85b50fc9 0x298e09b80b90439)) (q (w 0x169a532c1d50555 0x9f410f4a6788a2 0xe461c8848a94d3 0x193a535c7e10451) (w 0x1dc400a800f0032 0xdf60e4837c94db 0x29be09b82010431 0xc12538c54d0949))) (q (q (w 0x20ca539c32707b2 0x173a53ac299053e 0x239a53bc09b015e 0x643324a7987f2) (w 0x29ee352800f002a 0x66253ec7e1044d 0x16542c881b3048e 0x1bc6378820c848f)) (q (w 0x161a279c4f30919 0x29fe135820b0346 0x2a0611480430735 0x2a0e147843306f5) (w 0x26c2366c7050d99 0xa541bd4a85886a 0x99c153437b888e 0x2a1e14182a6888f)))))) (q (q (q (q (q (w 0x16c4544c4290731 0x204640883989517 0x1b32546c5430439 0x10cc1cc410d821a) (w 0x4ec1d046cd86ce 0x2a460af8238951f 0x1374549c24f0b2d 0x119429082ad07da)) (q (w 0x2a5e0f6835b152b 0x16b24cac46f1329 0xb3254cc4fb0852 0x2a760178a9b865e) (w 0x2a7e2a385b70ab1 0x6ba550c3f90fcd 0xe4a551c4a70696 0xb942554aa5858a))) (q (q (w 0x93c4244aa782b2 0xcd40da84f69093 0x2aae18f840c9553 0x10dc19d85251115) (w 0x9841fc8900955b 0xe601c82cc9203 0x1ce082836300e5 0x1ba523c335148d)) (q (w 0x152450c406f8a92 0x29ce2668a729433 0x2192531c22d14c5 0x15a41674aaf8806) (w 0x42e266810a859f 0x272a4adc54f12b5 0x14cc2564ab183ca 0x80c53144a98952)))) (q (q (q (w 0xb3e2d982ce895b 0x26ba4bfc31f12fd 0x1ac34349af8806 0x1843834a638e42) (w 0xfdc1824ab38e42 0x2744814ab587de 0x14ec5134903821a 0x108c2ca8599131e)) (q (w 0xe4a55bc0cd04fa 0x166429d81b11476 0x33413e8839131e 0x2aa407e4ab98846) (w 0x133c27183289577 0x4344fe4abd821a 0x2afe2da887493fb 0x50407d800b01dd))) (q (q (w 0x105441c40318062 0xcbc2cc4ac18ad6 0x2b161b7839a9587 0x2b1e11e823f0449) (w 0x112a4f7c22d13dd 0x11e2564c5fd0c7e 0xddc1d24acb89c2 0xfd41c14acd8a9e)) (q (w 0x4342e789fd060a 0x2b460ff8228959f 0x936201824d0705 0xe0c2c1802910f1) (w 0x141a43cc10d070a 0x177c0584ad38386 0x4ba56ac10d0b82 0x10d43c34ad78336))))) (q (q (q (q (w 0x10cc3754ad98876 0x12a256ccad90db6 0x135c45d4adb8a16 0x21d2257c54d095e) (w 0x10742cb48bb8b66 0x6ec0e1851e95bb 0x282e2928a0a95bf 0x146c28f819f0215)) (q (w 0x2b8e132858295c3 0x11ec19284e31065 0x1672572c10d08fa 0xe622b1c563087a) (w 0x1f742cf4ae7887e 0x2bae31282da95d3 0x36c02080a50b9e 0xe6c086894f01be))) (q (q (w 0x110c4194aed86ce 0xe4a577c10d087a 0xc7c2304af18a7e 0x43449c4af388c6) (w 0x1d2608687489273 0x16ba2e0c10d0b81 0x43443b45af821a 0x173e08685ce90ef)) (q (w 0x1442468c10d11a1 0x4343024511821a 0x181e08686068c0b 0x1712194c10d0651) (w 0x4342e545c5821a 0x61e08681868b97 0x75a419c10d1065 0x43430541d7821a)))) (q (q (q (w 0x26f608689bc8c17 0x1a4c6c10d1319 0x4344bb4007821a 0x278e08689e292ef) (w 0x29d24a5c10d1295 0x4343784a75821a 0x4360868a768de3 0x29de35383ad0f05)) (q (w 0x2bd628885fb02a5 0x2aac57bc5ff0c75 0x1dec516877c9557 0x12cc4ca4a2d8eaa) (w 0x2be62888604932b 0x174a57dc14302f1 0x2bf602d85d38b82 0x4b457fc5110be5))) (q (q (w 0x2c0e22185a29603 0x2c162a385490f55 0x6400780150ccd 0x173c1824b078f1e) (w 0xab414281d69613 0x14ac24d4b0b854e 0xcb45614b0d8452 0x2c3e090820e9587)) (q (w 0x5ee0c0802d02f5 0x6d60da81b301f9 0x1022458c1131161 0x2c02204c5cd0c6e) (w 0x18de105820d004e 0x140c2ce833d0a35 0x56417484aa8b3b 0x10ac46c4b018aa2))))))))) (q (q (q (q (q (q (q (q (w 0x97c4864b118862 0x2c4e2ae87da921b 0x2c5626a84db0b25 0xc3424380390911) (w 0x6ba01cc4d909aa 0x1342524047808e 0x187c16d404d894e 0x52c115430d91b2)) (q (w 0x136426a8a40894b 0x2c5e3e387809483 0x16a42d6854f0852 0x131a58cc4d709b6) (w 0x1354244848d058a 0x105c3f244c789b2 0x2c7627388329637 0x2c7e3db85470b51))) (q (q (w 0x46409082190e6d 0x2c8629b814b02d2 0x25da591c14b02d9 0x10cc4f84b258126) (w 0x2ca61e0875e964f 0x16a2520c4c11481 0xb4c2544b2b8a9a 0x2bae2e78aea965b)) (q (w 0x2cbe26a84db0b21 0x1b92598c24f043d 0x10d43724b338e8a 0x2cde219839c966b) (w 0xe6a59cc8730dc9 0x15342d84b3b92c2 0x136c141828f0f6e 0x27343724b3d89ae)))) (q (q (q (w 0x24741c94b3f83aa 0x2d0614686e4923b 0x16c25a1c28b1065 0x2d1626b84db08a2) (w 0x11ea5a3c0270255 0x299a5a4c1a1034a 0x299e26b84db0a9e 0x16a25a5c11908f5)) (q (w 0xf1c3af4b4d8546 0x1e041da875e969f 0x94412e860696a3 0x2d56132883296a7) (w 0x24422e9c5d300b1 0x684156491185ae 0x2d662f7832896af 0xfd42bf4b5b8256))) (q (q (w 0x24e40b44b5d8abe 0x1b560a586d496bf 0x82a5b0c3c90ebd 0x151c5a64b638232) (w 0x136c26b81970326 0xa3c52b8b14969b 0x260a5a6cb4d0f6e 0xa3c58f4b658242)) (q (w 0x2c7e26b84db0506 0x2d9e11787370fc6 0x2c7c5b388bd0e3d 0x2d9e2ae8580963f) (w 0x1e025b4cb290ee1 0x151c2a587b7164e 0x1edc219878096d7 0xfb42a3854b08c2))))) (q (q (q (q (w 0x135426d85910ab2 0x2dac2ac4b6d963e 0x1bc3d28b6d0f66 0x2c7e58f84d709b2) (w 0x2c7c5a7cb4f0f1d 0x2dae0e08832963f 0x13f4219828f0b45 0x135c03787a50b47)) (q (w 0x1e3c2d987b709b2 0x2d465a88b1f0b72 0x2db658f845b0b76 0x161a5b7c28f1625) (w 0x7a44e74b7187f2 0x11825b9c119139f 0x135c26d822711d6 0x151c1fc857507f2))) (q (q (w 0x1ecc26f85b70f1e 0x23ae5b48b1f16a2 0x1e045b4c3670705 0x1dc401c83f9076a) (w 0x1e6c24382b71652 0x2d443d984d511d6 0x2c7c2db878f09b2 0x168201ccb4f16da)) (q (w 0x22122d0c28f0866 0x10ec37248eb84c2 0xc4c22c89d2963f 0xe425b845b062e) (w 0x2c9c3db431389b6 0x1e945a687b30626 0x15543c08039096e 0x165a01cc3b50072)))) (q (q (q (w 0xc4e23083ed1132 0x20ca01cc0390ebd 0x1e3a18bc4e309c2 0xe63af8039078e) (w 0x28c2aac09313c5 0x2c9e0fc820a93a7 0x4aa594c2611665 0xfd44db4b338be6)) (q (w 0x48c15d847c969b 0x53416b8928969f 0x24a614489a8829b 0xe5e19d8a0b072d) (w 0x135426d827d15b9 0x1c7c0f48b389417 0x2ce6201857e95bb 0x1b163628a0b0e6d))) (q (q (w 0x2342505c607127d 0x14825a8c3290292 0xa0c5274b6d83d2 0x1dc458a824f1632) (w 0x1c7c26a85b51636 0x2c5a58acadd0f6e 0x20ec5a24b178a9e 0x2c5c3e387811633)) (q (w 0x1c7c0f48add0f6e 0x1545688ace962f 0xe6c591814b05ae 0xd9c265854d0f4a) (w 0x147c1a28acf94ba 0x2b743db84d709b6 0x1c7c35284e509be 0xcf45674b1b8852)))))) (q (q (q (q (q (w 0x1edc26b84db1636 0x1a9427284df15ba 0x1ecc58b84290e3e 0x153c58c4acf962a) (w 0x2b743db8acf0f02 0x2342567c71f03d2 0x14c1948a8b06de 0xa4406f899900aa)) (q (w 0x132c26b84db0dca 0x52c5354a8b8506 0x2a2e545854d0f4a 0x1e0458bc54f1689) (w 0xaac545c2831516 0x2b743db86a50e3e 0x2c6658a87b309ce 0x15343d289d1098d))) (q (q (w 0x2974263c71f0072 0x135c26d8b190852 0x137c3cd8acf0ee2 0x2c543d98add0f6e) (w 0x2a2a4e8c71f03d2 0x1a9456e87b71396 0x1e3c58a87b30e3e 0x272e38f81e90556)) (q (w 0x234429388bf0651 0x1540298ad10452 0x1e941428b230296 0xa0c0e285b10a9a) (w 0x1edc26584d709b6 0x14744e5842915ba 0x1ecc4e8871f0d4a 0x15fa4e5c78f162a)))) (q (q (q (w 0xaaa4e8c55f07b2 0x272e38f81e91396 0xc4a52ec3ed1525 0xc4e4e584d509b6) (w 0x131c11c8b210f35 0x2cac3b8824f0f4a 0x16fc4d882ad0b52 0x2b743db84d709b6)) (q (w 0xe44e5871f08b6 0xc4e18987b30506 0x118423183f1127d 0xc4e18982aa898f) (w 0x14840e281a30c09 0x14ac0fe893f0936 0x2b4411485110b9e 0x52c02a805302d2))) (q (q (w 0x1e043d2842b1646 0xa0c2d8854f0a9a 0x1edc26584d709b6 0x272c38f86a515ba) (w 0xc4e15583130852 0x272e2b082590b01 0xc4a545c2830b59 0x29f2189c71f03d2)) (q (w 0x105c597471f9682 0x299e2da8a669527 0x299c3db8b410fbd 0x299e0ce88328fbf) (w 0x1e3c38f87df0f01 0x8400347df8f66 0x984133804106de 0xab41ce839901b6))))) (q (q (q (q (w 0x1a943ef87c701be 0xdbc01088d0959f 0xe741cc80db0082 0x1b9406f89990652) (w 0x7943ef86a50996 0x1232567cacf03ba 0xa9240cc79b1032 0x2c5a56ec26503ca)) (q (w 0x1f1458ac7b70546 0x1f7c3c781970326 0x1f7e5a08acf0f02 0x136c2308a5d054d) (w 0x2d043d987df09aa 0x2b3e2df85a894bb 0x1dc458cc3a90ebd 0x1f7c38f87811362))) (q (q (w 0x284362471f94ba 0x1e3c3d980db014e 0x27b43db46c58d4a 0x2a4c2cb85b5049e) (w 0x136c3628771082e 0x1b163c787b309aa 0x23423efc1dd1065 0x37c04a80a50082)) (q (w 0xd9c58880db0736 0x2976352871f0996 0x164c2de854f13b5 0x65c0c984d709b6) (w 0x116c38f842909aa 0xe45a082a7049e 0x1ecc4b38a5d0f02 0xfc47b45938d8a)))) (q (q (q (w 0x2cd438f47b38082 0x1e02362c6c513b7 0x164c3b886c51632 0x119c1b183d28b27) (w 0x297602185ce8d8b 0x2062549c4cb1591 0x27444db84df056e 0x13540cb819307b2)) (q (w 0x164c38f831309b2 0x39e12180e689ab 0x1f740e2897d0c09 0x100c28d85210ac2) (w 0x23644d784e5049a 0xd043d9851111a2 0x254052839b01be 0x13541b3871f0996))) (q (q (w 0x36c35285930e6e 0x17da26cc6a50f02 0x54c0fe88198b96 0x8ac11385050086) (w 0x22fc59d8b13142e 0x57c265855d051e 0x14824bec5930626 0x29043af4b19863e)) (q (w 0xc4c4e884df0f36 0x22723cdc5930e3e 0x2a4c3d28341068a 0x1e96214828d167a) (w 0xa9c4a98267000d 0x9940f1805a913b 0x18fc32085cb0bb2 0xa2c3d282f90896))))))) (q (q (q (q (q (q (w 0x1e6c44e828d050a 0x36c06f80210f66 0xc4c0af84cb12fa 0x1dc42c986a50e3e) (w 0x146a0f1c78109b2 0x1366272857f063e 0x8dc1308b6302f1 0x8a406f8143009e)) (q (w 0x2cfc0f1820703ee 0xe42c983130d4a 0x145459c883283c7 0x132c26a82ab03ba) (w 0x1dc2189c593117e 0x167c2818313074e 0x164c2ae89971682 0x64c58a81e30f1e))) (q (q (w 0x64e0f1878f032e 0x164a0cbc81902a5 0xc4e0c987371652 0x1edc58b82831171) (w 0x78c0c987370626 0x1c7a0c9c5930f1e 0x64a0f1c193163e 0x16fc2d3431393b6)) (q (w 0x1edc18987810a9e 0x10a426b84db03c6 0x64c22d85770e3e 0x181201cc0390b26) (w 0x9320c9c2930512 0x2d8401c41e386ce 0x148c24d424d8f1e 0xc4e19f88328513)))) (q (q (q (w 0x2b52265c14b15a1 0x1f8438244d58292 0xff41ac44d7886a 0x93426b86e486b3) (w 0x136e1428328849b 0x126a2c9c1511221 0x1d7a2d3c1c1038a 0xe41268781076e)) (q (w 0x9360d285208073 0x1766486852d1151 0x104352c04302d9 0xcf428f46e585b6) (w 0x1b943f6471f868a 0x23ea39bc8d90c3e 0x16d449d475f84ce 0x5a45ab812e8ee3))) (q (q (w 0x1e3e4fe83828f03 0x147c28e832114e6 0x173c2f98781092e 0xe6c38f82d70a22) (w 0x25405283670f8e 0xb5c1cd478183d2 0x26da3d2c5cf0f37 0x186418282bf07b2)) (q (w 0x1f8616b87ec8f6f 0x206615c89930705 0x102a1eec3dd0a5d 0x102a2ffc5ff0c76) (w 0x14c352489d85fe 0x160a352c5cf0736 0x1b4247dc3f50abe 0x25f640e872506f6))))) (q (q (q (q (w 0x2c224c9c27d083a 0x52c4a38ad1099e 0x58c4bc85fc93b7 0x2bac16d8ad10c3a) (w 0xc8c15d87b313b6 0xe141c380dd07be 0x1f1c1b3839b0682 0xca408e89828bfb)) (q (w 0xa1414584cf157a 0x534252894711a2 0x2a4e1a08aea9483 0x2af64a88095014a) (w 0x17f405280951482 0x17f63e383670736 0x2b8c4a5c28b1295 0x264c0fe872310f2))) (q (q (w 0xf641f087170a5e 0x206446883051622 0xd0423582d70f4a 0x2943e383670736) (w 0x36c05086b1012a 0xd0457685fd0e3a 0x17f61b3839b0f8e 0xe6c4c9c04302d5)) (q (w 0x15842c04a4180a6 0x2c5e0f4816e962b 0x1a942e78ad71481 0x52457546a58bea) (w 0x290614786d50456 0xe6c1a083d90896 0x25435286470f8e 0x81c2fe80db014a)))) (q (q (q (w 0x133c51b4b1b86ce 0x11744af4b1f89a6 0x1a945398b1b156a 0x17f406d80a5012a) (w 0xd9c1cd8341040e 0x1294575495f8f8e 0x257c539c28d12a2 0x2543e3839b0682)) (q (w 0x257e1b380db014a 0xd9c1cd83411481 0xc0c17d87b69483 0xe6c1a08a410896) (w 0x25435286470f8e 0x81c2fe80db014a 0xc7415f4a4186ce 0x1a9430c8a4108ca))) (q (q (w 0x17f406d80a5012a 0xd9c4af8383040e 0x36c04a80a514e6 0x1f1c1b3839b0682) (w 0x5ac56b816c92bf 0x29ce01289fc9483 0x2b5e57484970455 0x2bac31f844b051e)) (q (w 0x148258dc3410b5e 0xc74192805b03da 0x1042d78a730baa 0x25405285fd01be) (w 0x257c1b3839b01b6 0x173c02080de8bfb 0xe6c1a0871d060a 0x9f44be4b2187b2)))))) (q (q (q (q (q (w 0xfb459084030e46 0x29438b85fd0706 0x36c05086b1012a 0x17f64af83670f8e) (w 0xe0c4bec31d08c9 0x1042e78305156a 0x1c742fe842b01be 0xd0406d8095014a)) (q (w 0x257c3e383670736 0x133426988fc8bfb 0x2c8605386d292bf 0x173a594cae70da5) (w 0x2ca439a830512a2 0x20642358abc9653 0xd9c1cd83411652 0xb6a55ec0a7012a))) (q (q (w 0xd0406f80530f02 0x25435286250736 0x1a960538abd06ce 0x110c2ae81e30609) (w 0x1a943e34781887a 0x1a964c080db0bfa 0x8422c5c2b90b15 0x1c3255ec25d024a)) (q (w 0x17f62fe86a50faa 0x1a2c35485b51455 0x28ae349869d0d56 0x2492594c81d0ec9) (w 0xac58b416182c2 0x4bc0b44b17804a 0x2cd612a8b14965f 0x29cc0a5888313f9)))) (q (q (q (w 0x25360f4894c9107 0x29ce16a81471065 0x267259cc2410a5d 0x9c0b7499d8042) (w 0x2cfe0f48b3d8042 0x2d0626984d10a5d 0xd0e19d83430a35 0x8420ecc1d90651)) (q (w 0xa6a5a2c11b04ba 0x185415f429b8aca 0x102e191840b0c76 0x221c30782d508d9) (w 0x102c2bd852f057e 0x9843d8446d8646 0xfd446c456592da 0x7840ec46158806))) (q (q (w 0x9741288b5e83b3 0x6ec2e9816a83c3 0x6ee468832903b2 0xca20ecc259164d) (w 0x161231dc2870522 0x227212dc56104b6 0x514194489d85f2 0xc8c4fe4b2782d2)) (q (w 0x8a25abc385070e 0x22743c74b5f8296 0x47c413478f85f2 0x75c593411f815e) (w 0x7dc105825d04a2 0x173c31e878e96c3 0x2d041308b0a8f1f 0x9142974b6383ee))))) (q (q (q (q (w 0x1044c94b75844a 0x64c15349938736 0x17fa08dc11b0412 0x42c290845d0e8e) (w 0xe1c1ef8b450646 0x7a438f894d070a 0x2dde1928520968b 0xf642ff83271631)) (q (w 0x2ddc1824b198e3e 0x297c4c94b77927e 0x25345bb8b79821a 0xd9c5a281e90e3e) (w 0x2de455a4b778856 0x1c7c4a68b770706 0x2d161b38b4503d2 0x47c079808916ad))) (q (q (w 0xe140fb820d1502 0x10c44434b5786ce 0xc8c5ab840b16ef 0x47c1c2838707be) (w 0x102e1b381f71682 0xf84323878f0895 0x2d7c314852f0236 0x2b45a0870516c2)) (q (w 0x26c4688511021a 0xd9c0fb8a810816 0x1f1c5a287c7023e 0x14444688b608237) (w 0x46c09088270136 0x7dc08f8b411502 0xd14528411b86ce 0xf84297440b867a)))) (q (q (q (w 0xfe4236839a8f1f 0xe141c383df041a 0x7dc5a0811f1256 0x14445b1446d86ce) (w 0x7dc540846d0136 0x46c3e3811f06ce 0x22840de889688db 0x9ac2888605028a)) (q (w 0x209c105809b04b2 0x2d04540846d0242 0xd9c08d81f7023e 0x47e30b85f28237) (w 0x221c236c3410735 0x7a454a46178002 0x7a441d893a9257 0x2d162028b18952b))) (q (q (w 0x23bc1cd814b0619 0x25345abc367088a 0xc8c1ef88ef0292 0x2d861b38385070e) (w 0x2d8e205894d1591 0x185c1828b170b9d 0xa3c4a9896f0886 0xb6c1cd496f96c6)) (q (w 0x2d8e2218367162f 0x173c015802502d5 0xf7c4b7402595a2 0xd9c1c283870646) (w 0x104520416b96c2 0xe6a520c14912df 0x17b42d7814912de 0x2de60a582da92df)))))))) (q (q (q (q (q (q (q (w 0x183c52080250c36 0xc0c3db82bf0bea 0xd9c1cd802905f6 0xe6a181c11b0f8e) (w 0x18840028ad116f2 0x112c31f864112de 0x46c3e383670606 0x3c4d643038052)) (q (w 0xe420c840f002a 0x5ac20583028c37 0x2b220b5c7c7019e 0xf644a681e9168a) (w 0x102c1b380cf0706 0x5ae46e87c702d6 0x17420ccc0390331 0xe413f43038072))) (q (q (w 0x102e01c88e284ff 0x21fa2e8c03910f5 0xe400746218072 0x5601c8014801f) (w 0x91a00cc0390031 0xe445842478072 0x1ede0fe852e8073 0x2dd243dc57702d5)) (q (w 0x2674058487f83fa 0x25f418248b195a2 0x185a471c0290b9e 0x10c41b388e312fa) (w 0xe0443d87c70856 0x18b4324852e935b 0x18b430e82da8c5b 0x21c4a9839b050a)))) (q (q (q (w 0x15dc1b389ad000a 0x21ec21584330862 0x7f459c462d8f8e 0xaac111852e8c93) (w 0x88e32481d70ace 0x179c3178b0b1162 0xfec1fb8ab50c06 0x46c1b3862d0706)) (q (w 0x253421584310d4a 0x1f1c2bb887b0866 0x88c012462d82be 0x180c30b862f1616) (w 0xe141c383f7156a 0x15dc1b3894d0c5a 0x1f1c21584330862 0xc744fe422390f6))) (q (q (w 0x2b541fd838308ca 0xfdc441462d933a 0x24443168385070e 0x21ec111814b15a2) (w 0x57c352811b06ce 0x18b62e387b08447 0x178e2f185f1025d 0x2b522f8c5610f6d)) (q (w 0x57c352811b0fc2 0x187c0a58b628f6f 0x3c334487b804a 0x185430b887a9107) (w 0x110c21e83670f02 0x1eda3c0c4030f8e 0x10ac5bb44cb8996 0x296c316802912fa))))) (q (q (q (q (w 0x88c3e3836707f2 0x264c2f180b08f6f 0xc945b645e3800a 0x1254317487b863a) (w 0x75c097852f02d2 0x216412a82650af6 0xd0430a86030bde 0xd9c56a80870736)) (q (w 0x1f1c1ec86a50236 0x112a2bdc40302be 0x25bc47d863f08da 0x264055887d04ce) (w 0x1edc08d87c706ce 0x43c3c7844a8c5f 0x5140c383290c82 0x178c56a808715a2))) (q (q (w 0x2b22087c39b0682 0x99447d8587064a 0x132c32b87b7021e 0xe0c014839b0682) (w 0xd9c352862f0236 0x1352087c15f0f8e 0x43c14688ef12a6 0x46c1b383830052)) (q (w 0x43e317815f0d4a 0xe6c47783411591 0x1edc1b3857b0292 0x100c3e383d90c5e) (w 0x23744a68b3f021e 0x132e1458604821f 0x1e0426ac46d1591 0x100c55083df070e)))) (q (q (q (w 0x43c5b08367070a 0x43c5b086e30f8e 0x185c471410f8f8e 0xe141c1831d0132) (w 0x1ec41b383fb08ca 0x5ac3e3842b0862 0x221a2bdc223021e 0xe141c187b10052)) (q (w 0x1f1c215843106ce 0x21ec087822302d6 0x2b822f1c3670706 0x180c32f814b15a6) (w 0x185c012462f8f62 0x179c31788b1070e 0x178c22e83f7156a 0x10c4219842b0af6))) (q (q (w 0x88c08787b102d6 0x1a9408d87c706ce 0x243c2c3402582be 0x5a20b5c931021f) (w 0xc344198a73016e 0x13ac4c9839b0682 0x160c2c3856108ee 0xe0c55787c711f6)) (q (w 0x2b52111c02506ce 0x11cc4c9852f010e 0x15ee1f089d108ee 0x5b40e281e700b1) (w 0x181c0028147124a 0x75c13280b10e6e 0xaec11185d70bc2 0x2c4418286030cae)))))) (q (q (q (q (q (w 0x10ac1fc8a5b1542 0x46c3e383670862 0x57c0128aaf0d4a 0x76c02c816c828f) (w 0x20cc56485d703ae 0xc3453988d90c06 0x79e002839b0682 0x2c42ef846d0b99)) (q (w 0x15744b188a28baf 0x15ec2eb808703ce 0x195c11182bb04ca 0x1a941b387e70706) (w 0x94557811b0f8e 0x75a0a3c14702be 0xe6c23b86e5166a 0x187c468814d1326))) (q (q (w 0x11fa0f3c8d90c06 0xa5c564422389be 0xc322bdca751066 0x2b441cd814b0682) (w 0x945578367000a 0x2c9a2f1c7c707b2 0x13ac2f881bb8376 0x6ea275c8d108e6)) (q (w 0x9bc2c241bb91a2 0x96c23d81bb0a46 0x99c4d1899309d6 0xe0c0a380990156) (w 0x57c3528367070a 0xd040f34147804a 0x2abc1b382bb0736 0x178c3e383d9004a)))) (q (q (q (w 0x137c01241bb828e 0x79c4ba85d683cf 0x101c2f181bb070e 0x1a941b3814707b2) (w 0x2abc0af811b0f8e 0x2c5a0a3c94d004a 0x18120ddc00513b6 0x8ac08e86e5037a)) (q (w 0x264c0a6839b03fa 0x6ec4688a810292 0x10ac58886030c3e 0x2d3c4ed41bb8862) (w 0x11ac4dc814d1032 0x13da0f3c02506ce 0x3f42cb8335036a 0xaec15c81ba81fb))) (q (q (w 0x943e383670706 0xd9c15d81ba836b 0x6d41fb80250f8e 0x22c45698a508377) (w 0x179c32f81bb070e 0x11741fb8ab50c06 0x10ac0f381b507f6 0x1f1c1b384310866)) (q (w 0x6d60af86a50236 0x2b24186814911dd 0xe0c15c81b503ce 0x1f1c1a0802506ce) (w 0x96e21f86e88377 0xe6c0a387c70376 0x61c320433586ce 0x89c225828b050a))))) (q (q (q (q (w 0x206408e852b0e0a 0x941b385ff1316 0x1f1c1ec81b5028e 0x13ae22286e8830f) (w 0x5242958b4f11a1 0xa34477870512a6 0x61c20286e911b2 0x1f1c19a83d909d6)) (q (w 0x1a320a3c147004a 0x6ec1cd4335887e 0x3f22c2c3670377 0x1b7207ec27d0ad2) (w 0x6d43e38585087e 0x175e42986ac8b0b 0x52c27d8a8b0455 0x2a522f1c429128e))) (q (q (w 0x16d42f186e10a9a 0x51c3e386eb0852 0x6ea012c585004a 0x1f1c1b38025087e) (w 0x5242028b56804b 0xf6422288ef030e 0x1d3a0c3c7c7004a 0x207413a86e10a9a)) (q (w 0x1b7437581bb8b6a 0xf640f38187036a 0x10a40a3802507da 0x46c0c386d30f8e) (w 0x1a42012c94d11ba 0xc1208dc0250bfa 0xe0c04a82b90f4a 0x51e1b389e9070a)))) (q (q (q (w 0x25c42c381a10255 0x51c576418789be 0x6d61048586828f 0x1cf435580a70709) (w 0x5ae26f816a83cf 0x61a2c2c1f71501 0x61e26f8971036a 0x221a0dac5850219)) (q (w 0x5444145e392ce 0x44410e45f18032 0xadc33a45fd822a 0xbe417d844a8c2f) (w 0x51e21f81468c5f 0x18fe00780190c4d 0x1d3a249c4930c91 0x86c33ac5370402))) (q (q (w 0x1cde590868c8d4b 0x23420dac3670369 0x1a4c04a80df0f66 0x25ec1554781836a) (w 0x181243dc28b0f6f 0x1e041824883942a 0x10ac218831d1622 0xe0c3f384650052)) (q (w 0x195c441478186ce 0x1041cd488390f6 0xd9c04a80df0b9e 0x180c44186e89163) (w 0x243e2158431086a 0x244609b84c113f5 0x243a4a3c79f0ec6 0x243e1b3838312fa))))))) (q (q (q (q (q (q (w 0xc124b1c5270415 0xa423288b1063a 0x25be3f383670706 0x254c058887d0d51) (w 0xc142f388b1051a 0xe0c014846d1592 0x1f9c1b3890f040e 0x21e44a58aea92eb)) (q (w 0xe6c57186570f66 0x25443cc0df06ce 0xd9c1c180290d1a 0xf8421f82ff0fce) (w 0x10fc37482ff92ea 0x254c058494b92ea 0xc14146887d0bce 0xd9c23649759592))) (q (q (w 0x1714145822a92fb 0x2c456a85df0086 0x12543038628933b 0x2b44297828b08e6) (w 0xe6c4ce808712a6 0x274447d8ae304ce 0x25f4314c97507c2 0xa4103890f0cae)) (q (w 0x3643f383670706 0x254c52e839a91f7 0x2b24182828d11de 0x23ec275825b12eb) (w 0xe0c014890f1296 0x220a12dc7e706ce 0x149c382844b0c86 0x78e17d82f903c6)))) (q (q (q (w 0xae415b808f128e 0x1c8a275c3670706 0x9412d84eb03c6 0x21e2275c7e7121e) (w 0x1b42321c97507c2 0x8b43148025088a 0x81c48782ff01b2 0x1f9c1b383830052)) (q (w 0x122a17fc65709d6 0xbfa43cc21f0a82 0x292217fc90f03c6 0x1efc58d4883896a) (w 0x87c3d4824f05ae 0x1304245854108de 0xae43cf8763026e 0x2541cd825b05f6))) (q (q (w 0xbfc391822d0d52 0xe0c15b802909d6 0x941b387e7011e 0x11dc31b425b921e) (w 0x294c1308a7f0416 0xe1404d858503ee 0x190a17fc3670706 0xa4349897d012a)) (q (w 0x13ae1b383850706 0x36431484450da5 0x243c01282ff09d6 0xd9c1c283830052) (w 0x243c0f1825b0cae 0xbfe24a815283c7 0x13ae11382290516 0x18a6128825d0c09))))) (q (q (q (q (w 0x1aa4321c3c90ec5 0x78c39d8793014e 0xd9c12d8385121e 0x96e13386b083c7) (w 0x23ee34e80a70e5d 0x154c1ca845b07a1 0x251e222868c921f 0x1424123841914f5)) (q (w 0x153455f893b0a16 0x251c19a89749297 0xe0c15c890f0052 0xcd61b3838506fe) (w 0x153402188e11275 0x252a487c6a115d6 0x251e2da85690d1e 0x252e218842b12dd))) (q (q (w 0x154c1ca837f07a1 0x175e2da85d687a3 0xe6c1a0814707a2 0xe1405081e30ad2) (w 0x1baa1e8c33506ce 0xf441cd8341028e 0x178c0a3c33506ce 0xd9c1c183850052)) (q (w 0x2c6a19ac42b0862 0x146c16b849711de 0x25d418e8325121e 0xe0c1c280290852) (w 0x78c34e85b506ce 0xb5c4fe43d18d56 0xbec1eb89470d42 0x1aac0f1842907a2)))) (q (q (q (w 0xd9c1c183850052 0x28ac04c839b0d3a 0x78c2bb8147066a 0x11b41b38385040e) (w 0x130443c42fb86ce 0x1af43ab813704fa 0x14cc55f43358f12 0x4dc28d848b09f6)) (q (w 0x214c35b86bf0982 0xc7419283350b6a 0xa4047842912ea 0xd9c1c182b7070a) (w 0xcd218ec1e30ad2 0xc742b4843f0bae 0x284047894b03c6 0xd9c1c182b7070a))) (q (q (w 0x122c2608764863b 0x4dc13e821f0a82 0xc72192c7a10d96 0x28415b832508da) (w 0xbec1c28383011e 0x46c0f18367028e 0xa142b3852e8237 0x21c4a9839b09d6)) (q (w 0x1d22058c0b1000a 0x20cc5a482ad0336 0x238c540852b03fa 0x94058809910f6) (w 0xa410381e30aee 0x10ac21886030fce 0xae458885f90bc2 0x46c06c83670706)))))) (q (q (q (q (q (w 0x10ac21885e2828f 0x1f9c1b383830052 0x9f407c4147828e 0x111421f897485f7) (w 0x1b7430d81ba863b 0x1fc437583390852 0x6ee1a08345088a 0x6ec4ba843f1029)) (q (w 0xaec0a381e306ce 0x11f20ddc11b0572 0x6ec1c1432588d6 0x19d410e41bb86ce) (w 0x1c421e8c137066b 0x9421fc7170792 0x248c2c6848c88db 0x8b409b80f907a2))) (q (q (w 0x93c3df86de87a3 0xf443c485b50d4a 0x1c1437544eb845a 0x4dc10e81f50acf) (w 0x11b411684eb0f42 0xe0c15b808f0852 0xd9c0a381bb070a 0x1a4a08dc11b03c6)) (q (w 0x51e464868b015a 0x6ee39880a70d3d 0x207412787bf0e6d 0x1e0447d8147083a) (w 0xd9c08d838503ce 0x6d405841e783c6 0x180c18285e10bf2 0x10ac21883671622)))) (q (q (q (w 0x2c415c86de8163 0xa42bb802501e2 0x3641b383850706 0x11b60f181e7086a) (w 0xe6c39982d30f99 0x119403687e106a6 0x264386872911c6 0xae418280b1036a)) (q (w 0xadc0f18577004a 0x46c1c283830052 0x10c40f380d906ce 0x176435f40b18856) (w 0x46c23680b10e62 0x11c401485e28163 0xe0c218842b0162 0x1ca2058c367070a))) (q (q (w 0x11b639781e38792 0x11cc0a9887f0651 0x146c3f881dd03ca 0xd0419e83450e3e) (w 0x225c0e1851c868b 0x974194828b03ba 0x11cc23a820b04a2 0xd1456483e10a5e)) (q (w 0x18bc468802503ee 0x14442fd81b50c8e 0x26c1c180290b0a 0x7dc3828367070a) (w 0x7dc38286df0162 0x2c40f3811b08da 0x1b4c5128678868b 0x79c08d846c88e7))))) (q (q (q (q (w 0x40c356411b8162 0x1c1431789fc8207 0x16140fb809b0c8e 0xd14238811b036a) (w 0xe141c180290162 0x40433940b186ce 0x9fc402411b8d5a 0x37c3d9898c83cf)) (q (w 0x2944584345814a 0x2ad421a868d08db 0x19ca275c0b10862 0x16362b48101152e) (w 0x3e436845d78d5a 0x175c13e80f981fa 0x1ba43568435011e 0x10d41f6802509d6))) (q (q (w 0x13ae05883fb07f2 0x8922ebc0db0d51 0xa1428382a70926 0x1374303851b03fa) (w 0x20a42cb81dd03ca 0x15a406d868b04fa 0xfe41f683670bae 0x197c55a845d07f6)) (q (w 0xfdc1ec84310c06 0x163407c44938162 0x1ba4356827d0182 0xfb401284eb0926) (w 0x2c41fd83f9086a 0x124e4be8ac881f3 0x13ae058840307b2 0x1472236c46d01b5)))) (q (q (q (w 0x25ec0e182a50afa 0x23bc56e81fd1066 0x100c222828d0e0a 0x13ac058857d87b2) (w 0x198424b8ad289d7 0x1ba447788b10a36 0xc7c1918387014a 0x1fb41a085ff064e)) (q (w 0xf641b384eb0d52 0x1fa435444eb8162 0x13ae05884eb080e 0x29404a87a50a0d) (w 0x2c641c3864b037e 0xc8c32086470a36 0xd042ff844b063e 0x28ac2cb87ed09ba))) (w 0xfb41b380f104fa 0x15dc07c80b107b2 0x58d8ad2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389360799403214108672004),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,959366236432547868),(18,5839167529),(24,37887460549781589250162963966414004372),(25,8412530502476195242009),(26,8412562077158187901096),(28,1040433780048076967),(34,9076843046387410083975),(35,963883583378350217),(36,13825794191),(38,9076870068535266394247),(43,22542404493329),(55,9187550532977523703905),(57,8301940153461960220805),(60,131407076245678),(70,9482747975546707083364),(88,38085627907360450193055829),(90,45860232044252777274487486149927469060),(91,56631627227183),(97,689132662241525788),(103,335903),(104,954848893111279751),(115,10404369016175280226331),(117,66497856896835771314626700),(118,9224371956933029240979),(124,5172462621311025173127612466913365),(126,631425893006340754539971584148),(129,725163659088871452),(131,69826371133471),(132,74960337607122626161082516),(133,37480722248671019093557292),(134,1842018980395655174),(135,55617266090229096470249509),(141,725163654659670032),(143,2662693),(149,10773132750418941878276),(150,10773348923201055662084),(151,10773348927599370608644),(159,810742502202318980),(160,1026915284316102788),(163,810733705034899477),(166,463926292795170823),(169,10847144907794660253702),(173,75264709141079201391853694),(174,126455515504774),(176,4058747622506346389541),(179,563000536660877337),(181,6789217052029918945372),(186,6936791021115222950025),(187,8597029514596345782420),(189,8560118009301034123397),(195,5922773119805065136858906117709828),(201,1819524075560099884),(202,1747442840008957956),(203,262474118076930293647676858374),(204,102266259734690),(211,9445872477612233072813),(214,15033172028),(215,963883583378350214),(218,1842020082055028757),(221,8412526029114077519893),(230,54407860551667615931891737),(235,1819512527466668073),(236,68723436593188),(237,3154370577),(240,2150190452073244173465270500868100),(241,123707138973748),(243,77380661434345522734579869),(245,990909030103941189),(258,9335160511064274591891),(265,68726255534148),(266,563005485268770884),(273,68726255288356),(291,77380587633858430155210914),(292,1368126),(294,43984559145005),(301,756690507694317608),(317,76171071437359852419358856),(319,1139514621251829917),(324,67627347927078),(333,69825297080351),(336,136353871233108),(343,887298196832829572),(344,896305396087570564),(345,950348591616016516),(346,124804368744580),(357,8560320698775009263749),(358,954875284611965060),(359,1148557009912176828),(360,1026937276964839556),(364,1468220762757849127),(373,619044376919506660841263349906),(381,76473007514655506098757780),(383,88859700516782703827542022),(385,76171514145718916993065096),(386,1837526928123871308),(388,923326993851793540),(390,32040297760945562395926534),(391,932334193106534532),(393,274854728576352975323606138924),(394,986377388634980484),(395,32947139749155317058322478),(396,119860593524899),(398,2555846082366163918018989942628356),(402,56631627382820),(404,1783483730447679532),(405,679974),(408,1026937276494618756),(410,633902378470167534939766292628),(417,7248404551),(418,20605184100368234455212325810492088341),(419,139654017458350),(420,139654688678014),(428,68725986926609),(440,136353737015382),(445,8523538463),(446,139654017433777),(454,71636714075510014758789289),(456,8560320698775009263765),(459,572008835561693263),(463,69827176046639),(464,9335097462319832473764),(465,8523849822),(488,5172640915810248770636939437219988),(494,441403896880578610),(495,52232909922324),(499,1148555905367113890),(500,139654687866976),(501,80273342496798),(516,262472305979671137239970709532),(517,851279847053607069),(539,69827176439887),(543,92369245175848),(547,8389115933),(550,311992929939422362203222278174),(566,224855967047705),(569,12080775220),(585,2555846082366163931532538208157726),(591,1044961022799618212),(592,1144051209650290712),(593,15905701936),(594,6912720937),(596,1071984270166769830),(598,1031423831812808851),(599,631419243840446821342454792354),(611,1837537374558232670),(613,1819512527802286124),(618,2555846082366163931532538006831134),(619,6510272543),(620,68727664918605),(621,1783483730783223852),(629,5111543591977791609799276808036437),(630,13429788191944442740780),(633,8449626711987856973988),(635,130307430383788),(636,138554371571884),(643,13503584176538181550126),(647,8523301086745796616327),(648,222652312633348),(682,17614360175956376107124712985208201220),(689,69826371084375),(690,16912310325),(691,17046683698),(696,563009333559468052),(698,68726725247027),(701,2150173131189928839054456491720748),(702,37782843000593885864566815),(706,47834259169287),(708,515045322516465967765447049350),(709,454916894383292493),(710,23295503635619402216113615030137204882869913550878),(713,6912925703),(718,69827176529999),(720,69827176439895),(721,69825901371479),(723,56631426015279),(726,1153061708313116862),(727,216055242866692),(736,213856219611140),(737,14227767337),(738,1751958533056086060),(739,8389484636),(740,117656267702335),(741,1769972931565568044),(742,1751958535203831884),(743,224851335888900),(744,9298203974172413624516),(745,885524789128048197636),(749,3350793),(750,3350797),(753,262473515053064705008577585156),(754,3318037),(755,3350805),(756,3350811),(758,3219749),(759,3252517),(760,981897982156111924),(762,3350821),(766,101167217795220),(767,307041169819187842248950251548),(768,98964569841716),(769,1824016129241759820),(770,1819512527466643500),(771,1842030525603495980),(773,307041168527758110209454997532),(774,80273342496875),(776,3219781),(777,3252549),(778,14610384314611744284750),(779,69219341839917901509337148),(783,3252551),(784,1139514621721690274),(785,3318087),(787,756685010740740136),(788,1819512527668027438),(789,12819218605),(790,16912310364),(792,15053110685878018850874),(795,247606143699950350403966746630),(797,1783483730783207455),(799,8043708269822064246824),(801,138553565847676),(802,1026900988382969956),(804,53881573187643),(806,109960961769604),(807,954843394345042004),(808,1134987379439861884),(809,1643868844672458756),(811,8389361723),(813,1143994578694602878),(814,963850593599782998),(817,1035908187637710950),(818,684627416702812184),(819,1008886589873487968),(820,810728206269186100),(821,657604719426961424),(822,486444288650321940),(829,434207),(842,486444289657053225),(858,454900949786730537),(866,42540326459839134726127979782523256977),(870,69825498636373),(874,8523669545),(882,12027736546106338050089),(888,262461424171356899302904479748),(889,13355376722),(892,69825296998447),(896,1117012568181407864),(898,409631),(899,1116972980930379896),(903,9445872513899875238061),(911,6375989296),(915,9445872513899271258316),(927,8523259935),(928,4026966036),(929,8449437547607555735699),(930,8523317279),(931,3557163037),(932,250093509938992619872183500836),(933,9445881521099733975226),(934,110511187230806),(935,9445881522749001416890),(936,14942340133497879494687),(943,68727664713757),(952,9408979023552627589310),(967,441404996392206386),(973,56630687973383),(978,15089900570890291265540),(983,1035926878865449012),(985,5838544903),(987,507951),(991,491551),(992,463924093772251215),(993,6936804533563372576901),(994,69827377741886),(995,6308946005),(996,563009333223923780),(997,454896551270359060),(998,69823140833611887920095368),(999,53332152991775),(1000,382838957232504857),(1001,68725181423641),(1002,5704687641),(1003,9445881522749001547966),(1004,1071984270166614182),(1005,69827176489022),(1006,1007678),(1007,32039854985043497118474284),(1009,507957),(1010,1153061709319864540),(1011,50583374045204),(1012,5704491033),(1013,69827377725500),(1014,5839167558),(1015,69824827531295),(1016,60480052568134),(1017,98964100251700),(1018,16711360596),(1019,8053751832),(1020,136899398893592),(1021,16711360608),(1022,10268639328),(1023,136899398991896),(1024,8053850136),(1025,16711360598),(1027,833250051756556328),(1028,10268442708),(1029,10268442710),(1030,123709420675158),(1031,74357498236005668642955430),(1032,69826371108951),(1033,139648245416032),(1035,1153061709319864508),(1036,454917444139106381),(1037,8523825246),(1038,1148557008301686972),(1039,55528894308390),(1040,10268639318),(1041,1112492474403037332),(1042,98966315139124),(1043,3557064724),(1044,9335178504564478967856),(1045,1121519466946756632),(1046,900805693085523989),(1047,1153060608666992819),(1048,9371635122109512581172),(1049,32039854985043497118449708),(1050,846777897163325587),(1051,507921),(1052,9445872513898734067869),(1053,1564720),(1054,9334881263146218266772),(1055,66498779274588898083504276),(1056,1148557009912398008),(1057,9297843613625530097688),(1058,9445854497302006636713),(1059,1044936279962443912),(1060,1153060607592603709),(1061,69825498669118),(1062,9335052421375286984858),(1063,382843355748802580),(1064,1638463),(1065,9445872513899069612189),(1066,68726255484988),(1067,123151745196070),(1068,491561),(1069,8523235366),(1070,10201038872),(1071,454896551270432809),(1072,491537),(1073,14227767359),(1074,563005484933226573),(1075,8560320698775009566884),(1076,136903493484630),(1077,10201063448),(1078,1652879343401680972),(1079,8389001245),(1080,69827176357919),(1081,8523218975),(1082,9445881522749001547998),(1083,32039670540121858879045636),(1085,47),(1086,8388861981),(1088,59380406312996),(1089,1040457421158686884),(1090,4026966052),(1091,32040223973969267557703684),(1092,846777897163399315),(1093,572010484829143110),(1094,1040432),(1095,9335097462319832735940),(1096,626467786025566783427505848452),(1097,8523595835),(1098,828761849185075261),(1100,1548336),(1101,562997787881611284),(1102,12839492374438441771036),(1103,434214),(1104,454892702644117542),(1105,69827377856604),(1106,53332622876701),(1107,9335160511064878760114),(1108,436895898602479645),(1109,8389042196),(1110,14966071388),(1111,8389042217),(1112,15089828512192916529156),(1113,46732801245209),(1114,562996688168656916),(1115,1121523316177813670),(1116,8389115957),(1117,9408979025203304448222),(1118,507945),(1119,8389607469),(1120,68727664451629),(1121,139654688579710),(1122,572025880340578364),(1123,6510329873),(1125,70125114020586610859188316),(1126,810701265616691252),(1127,70126147164337935236415580),(1128,218254266122244),(1129,1220633),(1130,563009333827764284),(1131,68727664844892),(1132,1783483732595425356),(1133,125357748363373),(1134,1040425),(1135,13423149183),(1136,1564710),(1138,68725651431484),(1139,563000536661000252),(1140,68726725247067),(1141,8389042212),(1142,1122329),(1143,311327),(1144,436895898602283028),(1145,74357498236005667501834374),(1146,136903493222440),(1147,5839044646),(1148,141304157438079),(1149,8264952076524132671509),(1150,68727664902197),(1151,29138735923205),(1152,563003285439946772),(1153,1823973793681547270),(1154,3556974611),(1155,9371909852130196578344),(1156,68725651234845),(1157,69825901404230),(1158,46732801359901),(1160,69218419646861845674139796),(1161,68727664844860),(1162,6936804533563037032601),(1163,67626274054214),(1164,11274690590),(1165,1130506872912519316),(1166,66498779337617297264885796),(1167,53332488675359),(1168,1022420481855627428),(1169,1022418282630906004),(1170,60480052568102),(1171,69826236964912),(1172,8523726907),(1173,1139548151188422697),(1174,1135033560404377661),(1175,138551888150589),(1176,563009333827960868),(1177,6510313549),(1178,77380587620352029118365877),(1179,1548329),(1180,262474420308376188456381071364),(1181,9445881522749001416894),(1182,16040960048),(1183,1837526928593731665),(1184,1144034165945630846),(1185,69825498669085),(1186,15944596389893),(1188,53332421550111),(1190,876585),(1191,5704458259),(1192,2751668231),(1193,507923),(1194,53332421550148),(1195,9408965508355497582782),(1196,16643981375),(1197,77380661434351023514378446),(1198,1153060605445120093),(1199,8389484597),(1200,679998),(1201,67623992074276),(1202,1153060607593251003),(1203,6510256205),(1204,876624),(1205,68725986992208),(1206,16912310332),(1208,563005485268770852),(1209,109957673082965),(1211,3099395315889445421062),(1212,7181475876),(1213,401455),(1214,52232641486927),(1215,68726255394893),(1216,46731995848709),(1217,59380540940324),(1218,56631426293839),(1219,1459212464192790532),(1220,59380540940356),(1221,55531578957860),(1222,20605184100368234123130370946324545540),(1223,77380587498732848476881044),(1224,8523702366),(1225,391858250309730311),(1226,9076870067985376272585),(1227,8523849787),(1228,8389091359),(1229,846776247694688277),(1231,454889953395154949),(1232,90716957876292),(1234,756658070088278056),(1235,7181475908),(1236,69826370846779),(1237,1139532216054038556),(1239,68725181653069),(1240,68725987065941),(1241,626472621138346745410595561624),(1242,981902380337037398),(1243,50583642480708),(1245,633901773896478182336214310997),(1246,218258762702873),(1247,486444289656987689),(1248,77078356174455572153204908),(1249,1638441),(1250,68726255386672),(1251,68725987065885),(1252,103366442524835),(1253,68726724976693),(1254,393247),(1255,6912548900),(1256,68726725271643),(1257,2150190451166549817764247190577173),(1258,69827377872990),(1259,14362001449),(1260,846776246755033235),(1262,56631627333679),(1263,6912622639),(1264,6912622599),(1265,262474420308403212803259908100),(1266,828761849185075237),(1267,53331683303455),(1269,9408961004756541432034),(1270,1040444),(1271,6936791021115223023769),(1272,69827377815646),(1273,68726859538480),(1274,6510313489),(1275,69825901346878),(1276,144296507045546231285026336913085018972191),(1278,3689691126247949647876),(1279,1153058409375654072),(1280,53332153073695),(1281,1121526065091354820),(1282,1121523316177797229),(1283,136903627440168),(1284,1121527164602982497),(1285,32040113293506473359687724),(1286,1148557009912316094),(1287,9445872506202488479932),(1288,68725987041367),(1289,68725651243053),(1290,8389361709),(1291,69827377872958),(1292,9224493560170953719986),(1293,3557007385),(1294,572010484829167645),(1295,8449455562006669369492),(1296,9408884439714182586569),(1297,8781695141208057897161),(1298,253969),(1299,71637304411861567680061588),(1300,9335178530960543547549),(1301,45943830283361617287807000),(1302,70125593703468927250366550),(1303,8707908163812835532964),(1304,9335178538108174377117),(1305,9187325324955051303060),(1306,8389042207),(1307,8523825262),(1308,8523825255),(1309,130307430326444),(1310,1040434),(1311,1040437),(1313,67076786634805),(1314,8449437547608159887508),(1315,16913375373),(1316,1044962122512498852),(1317,8523317296),(1318,138554371571901),(1319,4161241129),(1320,7382630441),(1321,68726725247029),(1322,68723033915428),(1323,1548350),(1324,70126220762165797121491079),(1325,563003285440184388),(1327,29140279664661),(1328,1148557009039925461),(1329,9150490359409638965264),(1330,1450046),(1331,262470492037476330044412796974),(1332,9334867750697129189524),(1333,6308945958),(1334,981901280825409620),(1335,8449455565305607004329),(1336,9408911461862038323398),(1337,17614360255194815450199064448174727207),(1339,1117009813630009368),(1340,563003285440069692),(1341,981897982155882520),(1342,6308945982),(1343,563000534513369133),(1344,47834259144711),(1345,8523620439),(1346,563003285574426655),(1347,1564732),(1348,14965989458),(1350,950360688592978068),(1351,9335097462319832539309),(1352,136351858229289),(1353,3763563672035219521540),(1355,139104998924305),(1356,1153061705090981983),(1357,1067469673342738564),(1358,1067469673342738569),(1359,1148554809748234424),(1360,563003285574426644),(1361,4990047236500344315685013342699654),(1362,8449599694789079015572),(1363,74357498236005667703169159),(1364,15906668685),(1365,2515281262251981731508037960171548),(1366,572010484829134927),(1367,68726255427661),(1368,1024045),(1369,74960817064825511073480744),(1370,15053020599040051159118),(1371,9445872502353392214173),(1372,9445872501803636400285),(1373,71637267518359673010102420),(1374,55528894341140),(1375,9408979023553500029150),(1376,1153060607526084765),(1377,1153060606586691772),(1378,5839044627),(1379,4094124070),(1380,311992929976338370547801489438),(1381,55531914502212),(1382,9408839397120100843670),(1383,631425591586668726654827495614),(1384,311315),(1385,13503584176538181550119),(1386,15717068780756244143063044),(1387,69825901158462),(1388,139652338819167),(1389,9408884439712303276198),(1390,8389115949),(1391,5369094183),(1394,262473817321413092963657302052),(1395,50033618206751),(1396,8523726910),(1397,3763487110841554223108),(1399,314468810017979606455237853228),(1400,1022438075987951764),(1401,6510329933),(1402,30829305680793252013326340),(1403,1571814550109012044),(1404,32038674249289996760563716),(1405,6789194545579271716903),(1406,1475820599486753849348),(1407,161079661477892),(1408,8560329705974398263431),(1409,572017631654699070),(1410,136905774579814),(1411,1008926177124515936),(1412,32039854985043494433767428),(1413,222108462841897),(1414,7382818854),(1415,454892702778335252),(1416,14610298741271156154444),(1417,69827377815614),(1418,68726724984891),(1420,37480611550194928112238620),(1422,309517956961044677848734318638),(1423,1040491),(1425,56628070391816),(1426,25390246427783929545269254),(1428,9335065932172893847678),(1429,9445881521099197178046),(1430,1071984270166507591),(1431,722987208006830026910370938884),(1432,815249400095998013),(1433,14905203422929881440260),(1434,8389492795),(1435,69825498636358),(1437,5839044670),(1438,26391030702085),(1440,7181320242),(1441,32039854985043497454092332),(1443,10773132750418941878293),(1444,55531914371117),(1445,90716957876322),(1446,68725584339012),(1448,262460819450183666109136388100),(1449,1842030525804879918),(1450,309517049676330112222100930606),(1452,1319612968828518444),(1453,262460819671553603842240454660),(1454,68726725238869),(1455,6912622633),(1458,486445391383273513),(1459,69827377856572),(1460,50583374045252),(1461,262470492037476331143924383783),(1462,7248412713),(1463,8523849831),(1464,563009333559468092),(1465,11073806377),(1468,12027628455864977121286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752868,get4 s2752868 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752868 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab4249c4050925 0x13ac05883d90b1a 0x1984283458d81f2 0x23bc45881bf092e) (w 0xc9c3f6851b1632 0xd9c1c380a5063e 0xf6422285ff0646 0x295a0dfc0b10aee)) (q (w 0x6fc51545d7851a 0x20720dfc57701f2 0x11b434e85d78bae 0x11140df8405060a) (w 0xf641f684eb0b1a 0x1e4a0dfc0f90162 0xbec07e44eb8c86 0x13ac21f86ad05f7))) (q (q (w 0x100c1918387011e 0xfb401283671592 0x3e408180b107b2 0xf64249897d037e) (w 0x1812081c0f90162 0x1d4415381db04ca 0x20dc341443f8806 0x20ca080c101051a)) (q (w 0x10fc1ae88bf15be 0x1f74477870503fa 0x100c2e68633051a 0x30408082fb0f26) (w 0x11141ec83ed0d7a 0x5fa080c0250e2e 0x1e2403681370982 0x2ac1c382bb0eae)))) (q (q (q (w 0x1014477831d0286 0xd9c38b822d0202 0x6fc07c80b1004a 0x95415341018206) (w 0xc7609b888285f7 0x10fe058857d0205 0xfb401285d70e45 0x98c3df44938162)) (q (w 0x7f4186814f1066 0x23bc382839b0086 0xf443ac430d880a 0x741e482cd0ec6) (w 0x14ac56a808f1032 0x254c1c3839b0086 0xc8c14688ef0e0a 0xd9c1bf85ff0636))) (q (q (w 0x10fc249830d01b2 0x6fc08184450202 0x2c41ec842906ce 0x11b418240f981f2) (w 0xd0405883d90806 0xd1406d41018fda 0x1fb41a083d907ee 0x51c08284728207)) (q (w 0x404081872f01b6 0x2c620dfc0b10d26 0x40c0f680db0142 0x119c1e983630cf2) (w 0x40c39785b5037e 0xdfc34981010e76 0xfb42148553072a 0x6fe0f180f90162))))) (q (q (q (q (w 0xb3607c88cd0e5d 0xb320f3c5b503cd 0x1b7207cc0f9037e 0x9ac2bd41bf888a) (w 0x6d43f18741053a 0xf6456482cd860a 0x3e405883f90806 0x6fe05883f9037e)) (q (w 0x23444a980e70111 0x6d410783870056 0x17a41b3858503ee 0x2ad41fb88d901cf) (w 0xf6421a83fb0862 0xe1a186c0f90162 0x112c1918647021a 0x18e21a2c3d91592))) (q (q (w 0xd1444e863d01ce 0x39e1b3858507b2 0x7dc48681f70e0a 0x3e405881bf061a) (w 0xc362f5812c837f 0x100c1ec84450599 0x2c41ec840309aa 0x3e41b381bf08b6)) (q (w 0x17dc17f852e859b 0x26c0da85af0c62 0xa5c1918387015e 0x17fc114839b053a) (w 0xb3407384450fc6 0x116c05883d9004a 0x7dc1b38585037e 0x11d409640e781f2)))) (q (q (q (w 0x170431885eb0a5e 0x3cc13480890b9e 0x8341c3802b04ae 0x39c0568407104e) (w 0xd9c07c858503ee 0x22605883d9004a 0x40435583c90ec9 0x22405883f90f2a)) (q (w 0x2241ca8ad881cf 0x1efc0fe860a81e7 0x7944bd86eb0e0a 0x17fc193831f0a42) (w 0xd0406d80a1014e 0xf6435581030fda 0x204c04480e70162 0x2263e3808901e6))) (q (q (w 0xaa2058c6210b29 0x32433240e7816e 0x1222079c68b0176 0x49410540f98a82) (w 0x5431f410184ba 0x6d60e081528207 0xb6a0dfcad112a6 0x54c2fd82578c46)) (q (w 0x8ac24b81c30086 0x9a61b3839b15d2 0xa5e04a80a50b9d 0xa3c221802504d1) (w 0x4dc52440898112 0x22604487c684d3 0xa762cf85150549 0x1472166c39f0549)))))) (q (q (q (q (q (w 0x23c52242ff8a0a 0xc9e4d383870f32 0xa410e8b4b13f9 0xf243514345811e) (w 0x1b8c21a80db0f1a 0x7fc17e84cd068a 0x14bc0fa83270eba 0x9438e84d109a6)) (q (w 0xbf6044873506ce 0xe6c02188ef0dc5 0xbf6044836705fa 0xe044d38a1f0f31) (w 0x15fc12780db011e 0x8b435184cd0b02 0x7d4012871d0e6a 0xd9c26982fd0a5e))) (q (q (w 0x1e62193c08909a2 0xd1608c813712f2 0x28410f827d0d85 0xc9c3d880db011e) (w 0x14bc0fa822d0d46 0xd14268836709a6 0x9438e873505fa 0x290a012c7c70112)) (q (w 0x22426884d306ce 0x2a8c2554025804a 0x28435340898972 0x12fc54f42fd8d8e) (w 0xd1621a86e6864f 0xf4636580a10d55 0xf4e34680a10d59 0x101635e80a10d39)))) (q (q (q (w 0x1c0221fc1330741 0x943b0444b8822 0xe1e1b3838688cf 0x11b626f88810e09) (w 0x11b408c88d30441 0x1a9c37387bf049e 0x119e01284670792 0x11b61fc891f0dcd)) (q (w 0x119e23380250f22 0x1b1c1b382fd1169 0x124e01287fc88e7 0x13dc229818d0e9d) (w 0x24d420784190e02 0x1eec2da881d102e 0x1b9c3dc84710fde 0x1a9a275c0250f22))) (q (q (w 0x124c17e857b81b6 0x943dc84eb04fa 0x124c21a87c68927 0x119e23380250dce) (w 0x124e12787bf0dcd 0x8640fa87050dcd 0x943ce81370926 0x13ae04783848927)) (q (w 0x1ff2233c4670925 0x1fa4363449388b6 0x163613e89148afb 0x6622ecc4f10331) (w 0x12ec52c43a18742 0x29bc49083a08bc3 0x5fc0c181c70c42 0x17e61e584668743))))) (q (q (q (q (w 0x186e25c850b13d5 0xfe4317c91f0dad 0x602319c7570c63 0x17e4319463983de) (w 0x18ce49785868bf3 0x884491861b0815 0x66410089ee8c7b 0x17e43b1463f8816)) (q (w 0x190621a86de8bf3 0x17e2321ca9b0911 0x27da2fcc467079a 0x1d5c219875b051e) (w 0x16cc45683348c8f 0x1d5c35b876507f6 0xf2c2c684b90c8e 0x5fc02f8088866b))) (q (q (w 0x191c3b2464b82ae 0xcd42ac85b30c96 0x87431085370796 0xe542fe82211246) (w 0x1adc4788756866b 0xf2c2c6808f06ce 0x17c0c04335866a 0x150425380890392)) (q (w 0x9f431f89ef02ae 0x192e16789c08c7f 0x9f435b83fb0c5d 0x4c432387650c96) (w 0x17e41e58757066a 0x44431f462f88ce 0x1d9231fc4b90262 0x198635b8757143a)))) (q (q (q (w 0x12e42ac85b30c7e 0xcd41ca83cb0c5e 0x1fea317c4670bf2 0x9f43b286b7143a) (w 0x17e431785471046 0x192c330462f88ce 0x18bc06082170796 0x119c2fc83350262)) (q (w 0x4dc42383a0842f 0x17c15a8890866b 0x4dc256833500ca 0x119c1bf8217097e) (w 0x85e23383cd0bf2 0x1d8a1d0c55d1225 0x27b2256c75b16de 0x18be11085f9849e))) (q (q (w 0x18bc04780db0d2d 0x1efc36b462f842e 0x1d2a330c24f0c7f 0x14f410087c70852) (w 0x16dc31f824f0432 0xf3c233862f0eca 0x16de10b839506fe 0x151c256c4ad0ec9)) (q (w 0x16de23385b70a92 0x24c2317c2970609 0x36c111c2230702 0x19d615c847c8c7f) (w 0x18fa341c297060a 0x85c34b876311b6 0x16de3ac85b70232 0x1adc518827d1235))))))) (q (q (q (q (q (q (w 0x36c31fc08f0142 0xe541bf8697079e 0x16de2db821708ce 0x9a41818a9d0911) (w 0x1a9609b84bf08de 0x122c24480371535 0x1a9419384ac806f 0xdc10e432786fe)) (q (w 0xc9a256c5330a6e 0x12b442283cf0b72 0xdfc2db84bf026e 0xc9e10b8467072a) (w 0x137c04789e50445 0x87408c8982895b 0x16de26f808f0a67 0x1a9623383c7064d))) (q (q (w 0x1a322f0c0610bc1 0x1aa410b83f9123e 0x1b0e10b86a50d3a 0xd1c18382d10f99) (w 0xb9425481c906fa 0xd1e03081590a1e 0xd1c33280f31069 0x2874345827d0f86)) (q (w 0x1cde2cd84c306fe 0x1cde39b85a30d41 0x1d2e2a385b31089 0x1a7436187370d56) (w 0x119c19384c3042e 0x4c40cc46c38d4a 0x1cde10d82210402 0x1fbc36e47818816)))) (q (q (q (w 0x1a943f6c6cd0fc3 0xfd426a87c68ff7 0x161c26ac3670806 0x1442402c4df0f7e) (w 0x1f0c30286670076 0x2014127825504ca 0x29404a85b70406 0x1bf404787810372)) (q (w 0x464234847a8b6f 0x16dc3c5863d0c36 0x1bf404784050f02 0x6b22dbc79509be) (w 0x16dc06d463d849e 0x23422dbc7930f12 0x20162748b110f36 0x88441981190ce9))) (q (q (w 0x2dc4127825504ca 0x11842188a11100a 0x19d6235836707f2 0x1e6c2888b330d05) (w 0x23c2358675030a 0x10c450880a5012a 0x19d61b383f908c2 0x16ec30d85410959)) (q (w 0x37a256c4c3108a 0x93c39b461b8f66 0x1b8425684df16e2 0x17f40af8675160a) (w 0x16dc1fc891f011e 0xc9c35286c30ff6 0x247c36f8467042e 0x1a943fd85b707f2))))) (q (q (q (q (w 0x12b623386c3042e 0x2541b387a51569 0xb541ce4675814a 0x247c37446838862) (w 0x2b6a33ac6830cea 0x19d43d481570de6 0x12b43de86c90f02 0xd9c04780a10bfa)) (q (w 0x1a943fd85b70986 0x1b0c2338217064e 0x16de1fc8384895b 0x12b636184ad01b5) (w 0x86c33ac1f5044d 0x23c202828f04fa 0x130c1a346c98d9a 0x1b2636480da868f))) (q (q (w 0x1a0c3448ab513e9 0x60414b87ab03de 0x55401d8061068e 0x1f0c44487810cb6) (w 0x23c05086cb04fa 0x130c3a5870b06fe 0x1d2c364879501b6 0x1a9436184ad0986)) (q (w 0xd1e2338327042e 0x248c181c2f30605 0x126a256c1371222 0x2c72344c501029e) (w 0x13ac25646a589ca 0xd9c354869d07f2 0x12b404780db078e 0xd1c2338327042e)))) (q (q (q (w 0x3cc50e869c895b 0x3ce35586650e86 0x199e33388d30e85 0x17f44888743055d) (w 0x196c05d86ca8d87 0x1b3437546c98d9a 0x1b0c36483fb123e 0x19c1e380f30cce)) (q (w 0x12b419a874b00c2 0x119c19384c3068e 0x106c00c40f3842e 0x3cc39442178822) (w 0x3cc0128824864f 0x941e3873888cf 0x1cea256c0f3064e 0xd9c256872f14b6))) (q (q (w 0x17bc0c3466781e6 0x29433382b91622 0x57c1b384610b6e 0x1a4c256872f07f2) (w 0x61e079873b08ce 0x29421885e30705 0x61c2db8a1108c2 0x1a4c256872f07f2)) (q (w 0x3cc1b3873b08ce 0x1cf43f786d2830f 0x178e1e3872888cf 0x130c42086cd0e79) (w 0x9439c8187064e 0x3ce07984ad0e5e 0x1b9a0c3c29701b5 0x3cc11783278fde)))))) (q (q (q (q (q (w 0x4ac11144ad804a 0x29426f87510be6 0x13543df82650f8e 0xfc57e42238806) (w 0x1a9c11180da89ab 0x15d41134223804a 0x201c111895909be 0x94079822f02be)) (q (w 0x148419f851c8447 0x16d4429857c8ccf 0x1eec11187b90ad2 0x201c3538791095a) (w 0x8bc012879d02be 0x941a2422381e6 0x8bc11184ad8f8e 0x9e44ec422381e6))) (q (q (w 0xb0416384f90e0e 0x1e9c23782690912 0x1854468803b0f36 0x1d8426086e7088a) (w 0xd9c0478095014a 0x1a9c2398577026e 0x1a9c06d8025045e 0x9a63e38025045e)) (q (w 0x89c0fa8b31054d 0x25641b384eb026e 0x9a6012822f04d2 0x207413cc3270f75) (w 0xc9e17e827d083a 0x110c2ff8323070d 0x3c413e881d0f76 0xfb401287910f72)))) (q (q (q (w 0xc9c353857d07b2 0x1f9c01287b90f22 0x1e443dc83270f8e 0x88c13484ad004a) (w 0x940798807045e 0xa34369422382be 0x1ce42f1872e84d3 0x1652193c0250446)) (q (w 0x1cec2ab856914ae 0x1b3439e83ed07f2 0x940798739064e 0x247c36940f38446) (w 0x9a4111832701e6 0x153455f40f38446 0x106c22542238a12 0x113c2298700864f))) (q (q (w 0xb3614982cc870f 0x12a217fc1dd05fd 0xac427444b89f6 0x82c23b8a52889f) (w 0x7dc1fc826114f2 0x12b61428b4288e7 0x572275c3cd0ead 0xfd4419415d838e)) (q (w 0xadc50243f58806 0x17fe01288008afb 0x22230ac3cd0d19 0xf1c3ac40898a92) (w 0xb5c16a8b088d87 0x112e169844a8d93 0x9e2379c59b0b79 0x19ec37347518b6a))))) (q (q (q (q (w 0xa2c2c588328ff7 0x7dc08087e3050a 0x20165ac812c8b17 0x17fa2f6c5ed0ba9) (w 0x17fe3e38025068a 0x79a265c2850995 0x1f542ff41e7883a 0x1f843ca45ff81e6)) (q (w 0x201e38286d68fc3 0x1c14346481383ee 0x1f54400481583ee 0x208e13f85949033) (w 0x1b5a2b3c1f70acd 0x1c143468825879a 0x1f5407981f70bfe 0xd3449d483581e6))) (q (q (w 0x20ba1a6c5690b52 0x16a61108a330906 0x8a4459816301b9 0x17c20b1c0a703ee) (w 0x2124336482f87c6 0xd544c648478422 0x21e61e6871090a7 0x4f4245487f8d22)) (q (w 0x12c2554881858e 0x225e28584a69123 0x220e16381391105 0x22761c2895d0cd9) (w 0x6400780150c99 0x66401c8896915b 0xb0444748978a9a 0x1d6c1e3878a911f)))) (q (q (q (w 0x8d442086aa9163 0x112e0a1844a9193 0x23360fb87050da1 0x1b82471c41d1039) (w 0xf3435548f18cf6 0x1932487c765121b 0x6400a8a7b079a 0xa0c45e4915801e)) (q (w 0x246e2a4890f069a 0x6ee3ac83cd0375 0x222c57580431141 0xf3447d488b83d2) (w 0x6ec44588a18eae 0x26c48a83391236 0x12441b380a7015e 0x2d7a47dc367070a))) (q (q (w 0x24be478891583ee 0x24ba4a3c1f710bd 0xfb420a842511f6 0x227412787ca91f7) (w 0x36c34f47cb86ce 0x22763e58759079a 0xbaa45dc4591175 0x9fc00b8115022e)) (q (w 0x1c9c18588bb0a16 0x246c48785690b2a 0xbae2a4839506fe 0x222c1aa85030a3d) (w 0x6ec17588a103d2 0x2bc05383670922 0x23ec44e892f0136 0x1e2445486be8137)))))))) (q (q (q (q (q (q (q (w 0x6ee04d83670f96 0x2b40a383cd0d6d 0x200204dc09b0376 0x26e04d845b02c6) (w 0x1b42056c0790fad 0x26c4664163886a 0x6ee2d985668137 0x1f1c218842b0b15)) (q (w 0x2343ca87b506ce 0x2362d985b90aee 0x26c04685b90fd9 0x26e2b685d8811b) (w 0x11841f688990b29 0x36c0f4890d0ad2 0x10d430a42eb9026 0x36c17584350dae))) (q (q (w 0x23220ddc1bb1032 0x1642175c4bd079a 0x1b5a2c5c4ef084a 0x29c0fb870505d6) (w 0x1182046c1bb011a 0x1f5443f41bb82c6 0x36c400408d811a 0x2002175c08d0d9a)) (q (w 0x23417580a70d9a 0xbae190810a811b 0xd34167882f0b29 0xab4141824f141a) (w 0x16462a385690556 0x16422ecc3c70e5d 0x23439e870d03d2 0x164436685d88b23)))) (q (q (q (w 0x119a2c8c08d0e52 0x23604685910b66 0x1662233ca010dbd 0x26e13f85950136) (w 0x18a2056c34d0159 0x107404d459183ba 0x2343fd87388bb3 0xd8403b83368f97)) (q (w 0xcde27782c1084a 0x2b320f0c20903c1 0x15444ca481988aa 0x21fe1b68ae6905f) (w 0x1cda3c0c5fd0f01 0x154c40047379392 0x1a9626686a49117 0x6fa18bc4cd062d))) (q (q (w 0xcf41cb41bf800a 0x22764bc8ae4872f 0x22220f0cb3d03c1 0x6c451d48a184fa) (w 0x165c2a18393090a 0x884211821b0a7a 0x2ae2454c27d019a 0x36c35548bb956e)) (q (w 0x23363b283cd1193 0x1a2a47dc91f0dd5 0x1f9c1f683fb1072 0x36c40085690b66) (w 0x1f9a486c08d119a 0x24343fe83cd1376 0x23446685b30ad2 0xf34366869c8fcf))))) (q (q (q (q (w 0x23363f380db078e 0x1f9c486c7ef0dad 0x1fbc34647e7919a 0x243e57f812a919b) (w 0x1a4a48dc75d1069 0x1cd4079492f902a 0x256606d892e9297 0x246a4aec7e70466)) (q (w 0x159c39e496f8986 0x1f9c4b7895d1082 0x25d6351883492bb 0x257406d87ef104a) (w 0x1ed407948258fce 0x25bc4aec74b040e 0x26563c680f292fb 0x267610386a301e5))) (q (q (w 0x25f63f3897d1049 0x2652170c2e105ed 0x26561e386cd040e 0x28c44d1c7e90d6d) (w 0x1d5c2dc88450a62 0x26564b786cd132a 0x3ca4cec3cd1339 0x26544ce82070eba)) (q (w 0x1f9e3f3882512fa 0x2baa412c7b51069 0x147241ac50309fa 0xd143e3497d834a) (w 0x15ea4cac7e7068b 0x1f9e3f389950ffa 0x1b224cac1d515f5 0x1aaa364c39b12ce)))) (q (q (q (w 0x2bac1cd48cd919a 0x254404a80a506ce 0x1b2439287c70862 0x1b343da87c70856) (w 0x23341b380a5012a 0x1d92364c7e70fc2 0x1b223f0c7e10d9a 0x1b2613c87e1079a)) (q (w 0x1f8634780a10d5d 0x2832466c2a30699 0x7a423084291076 0x16cc2b4883907da) (w 0x1f1c21a83d2933b 0x1b243e587e7133a 0xd613a80348f8f 0xd9c01a8a890e9d))) (q (q (w 0xd611885b30a8e 0x26762d985470e9d 0x267421489bb08c1 0xf3401a85a904ea) (w 0x23c3e382310ab2 0x151c3e585690fce 0x6ea01ac6c90b66 0x1ac441c823187da)) (q (w 0x15a43f386910142 0xd436485b30f96 0x1b9a01ac03510f2 0xd601a85a989ae) (w 0x2c1c0c4818d1199 0x9f456082cf0c96 0x1ff42d98547080a 0x1f2c01a87910fce)))))) (q (q (q (q (q (w 0x14244f547c78d92 0x1e2a43cc46f0962 0xd341418879094a 0x1014560858b160e) (w 0x1ff42d985470ad2 0x1c5c3f387cb0f8e 0xd636480350f22 0x263c2b681b10061)) (q (w 0x28c413e8ac10b32 0x1a5a018c5b9083a 0x28435844a5905a 0xf1c252458b8d22) (w 0x23c01886c98796 0xc604680350fce 0x24344a0850d02b5 0xa3c3ed88b082b7))) (q (q (w 0x2b0422d815b07d2 0x28c4298855b0a72 0x13bc24185d90b72 0x263c2cc8111078e) (w 0x56e2dc841d04fa 0x56c1e887ef07a5 0x23401a87e7011e 0xc601a83cb0062)) (q (w 0xc42b48a310d91 0xc601a87e7011a 0x156c3dd88710dcd 0x1ce413e883911c6) (w 0x1a9c17e80a7083a 0x23601880350fce 0x1d4404684930069 0x25d4018c031006a)))) (q (q (q (w 0xd4053894a806b 0xf3401ac0310fce 0x25bc4208764811b 0xc401a823302b7) (w 0xd41e587ed011a 0x236018895d006b 0xcd41638061055d 0x1e32119c9110e86)) (q (w 0x8cc1a384d30b42 0x8bc2fe8207011a 0xd44b787e7011e 0x1b340ad408d8062) (w 0xd4117808d0eae 0xf2c3ff408d8062 0xf1c22d87e70c7e 0xc40468035045e))) (q (q (w 0x1a8405086c0806b 0x7940ee8606811b 0x1eb42ff803082b7 0x662018c025006a) (w 0x1b7201ac62112ca 0x211a119c1f70e0a 0x7ec10742fd8242 0x84409486f0868f)) (q (w 0x226440e4129957a 0x15a438787e487a3 0xfa60e285c487a7 0x124e15385910555) (w 0x1646207841914d9 0x168623784b310cd 0x16e627782c90919 0x17660d1819b0a41))))) (q (q (q (q (w 0x1a342fec1e910e5 0x64e0f281928bff 0x18fe23781390595 0x107620b841d0d71) (w 0x1b2612982630c09 0x64e15381930559 0x2cea378c1f90419 0x92457484fb165a)) (q (w 0xdbc5a085ca8493 0x8f40a98af50bee 0x70401187b30342 0x1f8c11480dd0e82) (w 0x2042387c1f7104e 0x10cc59b8a6b0896 0x1d0e1e087568897 0x208a3a8c8411185))) (q (q (w 0x540d747c78846 0xb2425584a70696 0x15b42b583930072 0x12d423785310a76) (w 0xd2e48c82ac835f 0x1b62298ca5f02dd 0x104575456b86f6 0x1f2e1b283988adb)) (q (w 0x12ec22583bb0e5d 0x112e018872b0e52 0x112c3edc8bd0e19 0x2caa225ca3f051e) (w 0x128a3f2c50b150e 0x18a415644a3838a 0x144457e81ed03b6 0x1f9e076801883b7)))) (q (q (q (w 0x1d923f6c25d0c75 0xeec40947fd8776 0x2bd43148b0a8fff 0x8ca408c7b30a22) (w 0x41436247ff8ffe 0x1441ce867f0852 0xaaa028c3950082 0x76c0f482ad0fda)) (q (w 0x1dbc06f805111a2 0x1da42da841d0db2 0xc43ff87770d72 0x24c051809f0896) (w 0xa2c408405192b2 0x7dc3f180df0452 0x256404980a30922 0x2bd220ec44b0f6a))) (q (q (w 0x10c42b646c58f66 0x2bf22b6c3990736 0x24fc41447ed8f66 0x14c15685cf049e) (w 0x2a5c3f6894d03d2 0x124406f856d06da 0x1442b480930146 0x214a028c41d12b2)) (q (w 0x37c2318af30082 0x10763e7887f123e 0x107437547cf886a 0x1e541ca87b515b2) (w 0xef4051844b0aee 0x116220ec95900a2 0x22222cc3070616 0x8d43e380390026))))))) (q (q (q (q (q (q (w 0x12c450489ff0a16 0x9dc1e983c108de 0x15a42d984230b2a 0x1d3c11984590e4e) (w 0x1adc211859504ee 0x10742b485b30782 0x256404f8395077a 0x1b62028c0510a92)) (q (w 0x7dc01880898e0a 0x105c2eb405180a2 0x112c39e80310e56 0x1cba11ac0510da6) (w 0x144369823509ae 0x9de1b68398846b 0xdbc1cc43d3887a 0x112e0f48746883b))) (q (q (w 0x19da11ac235125d 0x8d22ebc1e903da 0x28fc3ca47c7877e 0x7aa3f6c7c70e5e) (w 0x15ac3bb41eb811e 0x25da3f6c0310fda 0x1a52408c21103f6 0x14a448e41eb83d6)) (q (w 0xdcc2a2469586ca 0x208e08a81170632 0x28320c4c1890c55 0x1e2a315c14b11c2) (w 0x1cbc38b878916ca 0x104c20f8b06905b 0x214e3d98510908f 0xa1430280930146)))) (q (q (q (w 0x40406d80df0516 0x23da080c1f70fc6 0x2a2449d48718296 0x23c1c9853506ca) (w 0x22c63f187410506 0x88a3e5c7cb0725 0x264c288422388a6 0x7e40fd802903ae)) (q (w 0x217c35a82110a5a 0x97c3a3812112f2 0x7ee1ff846483f3 0xe62229c6c90559) (w 0xfb417e808f0d2a 0x260a34ac12108c2 0x75c229416182c2 0x249c27e816088a7))) (q (q (w 0x7ae0f582fc82c3 0x11ac0948b2508f1 0x8d438d87f105ae 0x145c38883c30d22) (w 0x1c6438e870d0a32 0xa9c15681bd0062 0x12b2094c46315e6 0x10c421587270636)) (q (w 0x1c9409481e50ad2 0xa9c15681e90e3a 0x20cc14386d08253 0x1ac40f2835507e6) (w 0x7a445d81bd0e3a 0xa9c230846315e6 0x4a61278129055a 0xab409484351231))))) (q (q (q (q (w 0x93c1a54129849e 0x4a609483ed123e 0x64c28b85630c05 0x118c5798aad055a) (w 0x93c09484331322 0x15a411885948253 0x16542ad881a8327 0x241c118c46107da)) (q (w 0xb5e1ca81930e4a 0x1b2c1f986030d91 0x71434a873d1176 0x13742b4851d0f42) (w 0xfb41aa85990b2a 0x2534230846315e6 0xbf60f482ab055a 0x1cf422988bb0d95))) (q (q (w 0xd5c0e281eb0c06 0x15a45b6851d0f42 0x16642ca84dd0a76 0x2b620f5c1e9129a) (w 0x71428e84dd102e 0xd5c0f483951066 0xd2e4a684310856 0x20cc229c1c50a39)) (q (w 0x98c1a544ad8216 0x24f42d6434b847a 0x11941a586cb102e 0x10ac0f583ed0846) (w 0xa0c17e84290862 0x7a415682ab047a 0x10cc11841eb85ae 0x4a609481eb0463)))) (q (q (q (w 0xe4c04783c31191 0xfb416285950a76 0x7ae21a84610eca 0x1f3a16bc03f0ba5) (w 0x1bba17ec0db013a 0xf0c388434b9392 0x11841f688b08a33 0x1c44162824f0e1a)) (q (w 0x1ac417e86d08d2b 0x1c742bb86951176 0x7944f142fd8d22 0x28c049828b050a) (w 0x7dc3f1871b055a 0x1c74386823501b6 0x58c17e46958d22 0xbf609487250a32))) (q (q (w 0x146612788590a31 0x282a34ac8590d29 0x224c231894303ca 0x188435881b9055a) (w 0x10cc28c86951176 0x2164376871d05fa 0x64c39242fd849e 0x147454c84608327)) (q (w 0x205c2ca84dd07da 0x7ac37545198ad2 0x7a415582830a32 0x8c417e81290326) (w 0x24dc38b412985fa 0x112c38b41938252 0x15a42ca84230d7a 0x7ae09481930f2a)))))) (q (q (q (q (q (w 0x24d410f80c70471 0xaac141834d0a6e 0x154c27b81b103d2 0x211c40b83330e2e) (w 0x1cbc0c985690b2a 0x8c09742318252 0x2c8c19481690bde 0x2caa097c5010296)) (q (w 0x94c097878b1076 0x147427d81ad04c6 0x11c40f485690f1a 0x137438b81eb0462) (w 0x165421186bd102e 0x4a40c987950ad2 0x64c46e87168327 0x79426541298252))) (q (q (w 0x1b420c9c2ad054e 0x128c2cb41ad89ae 0xaac0f5c24f0d92 0x7c07b4231855a) (w 0x20a200fc09d01c2 0x8c4127860306ae 0xd5c0fd40f7855a 0x2aac43f86d083f7)) (q (w 0x2bcc230846306aa 0xbf638e80310aee 0x1ad21a6caf70819 0x1036090885f1022) (w 0x112e2118abb1451 0x23fa28cc0551289 0xb543f8469580aa 0x128c41946b589fe)))) (q (q (q (w 0x94c15585690b2e 0xd542de824f04c6 0xfcc42c81e9129a 0x2bcc230846307da) (w 0x6b422d81290aa6 0x1f3e1e186b68947 0x3f606186d301fa 0x2aaa225c44b0f9d)) (q (w 0xc42bb87cf84ee 0x1374047866c9023 0x103412785970896 0x207c090816f007e) (w 0xc407e81e90062 0x247c08d89ab0ad2 0x118c4a6835b1022 0x116c09485530b7a))) (q (q (w 0x3f657981ad0946 0x3f4251c35508c5 0x19b62b4892a81fb 0x1c400280e90169) (w 0x5a40b6812300b2 0x98c12986c90382 0x17a42ed85e70bba 0x24fc42c82ab0c06)) (q (w 0x11740f4835b06ae 0x7e42de894d0cda 0x116c09485530062 0x10ac21880d9035a) (w 0x119202cc0fd086a 0x10c40188577069a 0x3f402c894d0856 0x13845b64071835a))))) (q (q (q (q (w 0x1c60d68071016b 0x3a640f81c10c51 0x93c07480c30895 0xd6c42c82ab0236) (w 0x10c4018860303d2 0x15a44a684350856 0x154c0d680590b7a 0x3f4038845b0252)) (q (w 0x7aa02cc07106ae 0xd5442c82ab0c06 0x118c1f683f303d2 0x1c64a68af308c2) (w 0x1a340298ac50b9d 0x5b449281230dca 0x187c0e081c502d2 0x10c458883051066))) (q (q (w 0x98c15584350856 0x25340f4885904a6 0x16f40fd856900e2 0x6b422d81290aa6) (w 0x2044231407180b2 0x6b44a6807108c2 0x2d61ab80b48187 0x30e2518af30185)) (q (w 0x261c13884e3137d 0x180c309860901d2 0x10ac2188b110b9a 0x1194346899f047a) (w 0xd340f488590556 0x2534218843500b2 0x30c2158071035a 0x6b405a85770062)))) (q (q (q (w 0x98c0ef82ac80b3 0xfb41f980f680e3 0x118421584ac816b 0x94c4148355016a) (w 0x2164155824f04c6 0x16f42b487990aee 0x7a422d81290aa6 0x1b7a05ac1ad00b2)) (q (w 0x15dc230834d10fe 0xd5432087990062 0x7a442c824f1052 0x16f40d680b50ad2) (w 0x16422d81290aa6 0x2d41ab8466816b 0x1e94575405980b2 0x36c06f809100a6))) (q (q (w 0x40a05ac5190736 0x1182061c36106be 0x114a074c42b07e6 0x98c12986070216) (w 0x216449f83550556 0x3de579846303d2 0x3f61e189c30e21 0x37c1ce80411319)) (q (w 0xa9c121801f01b6 0x7740f286c91066 0x1c7434886030462 0xfb40fd80e90aee) (w 0x7e231835508c2 0x15dc00f894d01ed 0x94c256401f81d2 0x7a442c82ab04c6))))))))) (q (q (q (q (q (q (q (q (w 0x10c421a86d1129a 0x7ec2de8569003e 0x4a42a9857701d2 0x3f402c847108b6) (w 0x1f3a07bc2fd003f 0x2bcc1aa80f7129a 0xc42bb846108c6 0x3de0b1801f803e)) (q (w 0x5a428e814b15a5 0x180c0d081a50cbe 0x20a41ab823d095a 0x16f4155824f0ad2) (w 0x3dc0f4894d10b2 0x7c21984310856 0x116c09485530aee 0x1baa00fc05908e2))) (q (q (w 0xf0c36b405989ae 0x21ec36440f789ae 0x64a07ec6030326 0xa142e5411b8d92) (w 0x77e0fd80fc82c7 0x3dc0f5c4d70d19 0x1ecc54b8afc83f3 0x36c06f80a30126)) (q (w 0x15a400f815f03f2 0x3d403f82ac8463 0x118c230800715fa 0x2bf2121c021083a) (w 0x20a2138c0210122 0x176c2e5893f03ca 0x1ab413e805b0baa 0xa140af86d30dc6)))) (q (q (q (w 0x1c56889530382 0x90c2158a9704e2 0x36c06f87b30042 0x7c0af803103f2) (w 0x7e11884d70ad2 0x1baa0fcc6230bf5 0x7e00f84d71506 0x20fa118c4c10669)) (q (w 0x260c23c8119056e 0x90e235859709ba 0x37a138c4c110cd 0x24c14582290d8a) (w 0x7dc38787e30146 0x8041c6854485fb 0x15a42a6889704ea 0xd3648180da84eb))) (q (q (w 0x90c08c853b1239 0xe3623585530212 0x7c0a588ef0db9 0xe7600f878b0e2e) (w 0xf420f0c09303c1 0xf4435543f383d2 0xf460f48417077e 0x10d608581a50559)) (q (w 0x207426e89270ec9 0x7a4156824f141e 0x112e1ce84170e22 0x126c2b1892914e5) (w 0x58427184e11216 0x1d643b2846b09fa 0x112c2da87110eba 0xe5c21a4161873a))))) (q (q (q (q (w 0x158c4938a510642 0x1c443b284fd03d2 0x112c2da816108e2 0x1b820b0c39d0aee) (w 0x105c1f9439786f6 0x7a443986e087e7 0x58438d83f30f56 0xeec38b4161873a)) (q (w 0x1a721cec161003e 0xfce00f81610786 0x13842cb824f0819 0x1e24397882d09ba) (w 0x2264469838c881b 0x53406c8031081a 0x1e242de856903d2 0x154c00f839d07e6))) (q (q (w 0xd34302438d8252 0xaac12982630b4e 0xe3421186bd055a 0x1e24235814d03d2) (w 0xe741f9801f0f1a 0x36c0f082ac829b 0x7860f4801f0f1a 0x165c26e812f0a39)) (q (w 0xab4127825304c6 0x15a40f484710f1a 0x13c1a982e0869b 0xacc0b78b6d160e) (w 0x1374277837506e6 0x2a9408c813d0906 0x9f406689b30b2e 0x784397834d0d7a)))) (q (q (q (w 0x154c0f485bd0ad2 0x36400f81290dfa 0x2d432a4129858a 0xc8408584ed06da) (w 0xab41318a510a3a 0x94c131812f03d2 0xce40f48747055a 0x4a421188470d7a)) (q (w 0x1e341f9814d08e2 0xe740b0801f0aee 0x58205ac1610776 0x20c435541298776) (w 0x2d4094878a825f 0x7c3ab40b5803e 0x4a600f869d0786 0x8ca0a6c28f15d1))) (q (q (w 0x27842884161803e 0xa3c3b241e18996 0xd3627e8ae885c3 0x1a321b6c3bf0251) (w 0xac487437386f6 0x260c4c482a50336 0x298440e84dd049e 0xd3435542a5882e)) (q (w 0x20544358953054a 0x57c2c9836d0d3e 0x2cea094c129016a 0x4021a6c28f15ae) (w 0x240c08d436d8f1a 0x334121411b81b6 0x46a121c42304fa 0x90c35e838d8b26)))))) (q (q (q (q (q (w 0x169c1b6839d8e5e 0x1e542b4878d08d6 0x1f8c1ce436d803e 0x7c3c6846b0d12) (w 0x7c3ca856906da 0x4a4371810086db 0x1e3c5644101851a 0xdbc20e81ff1682)) (q (w 0xac15e860f0b82 0x1c9c4c189890636 0xc453085b509ba 0x164c20b846b003e) (w 0x90c365439d8d6a 0xe743da873d071a 0x15a41dd82e08487 0xdb414681010486))) (q (q (w 0x406094846b0b4e 0x90e20b8a571039 0x2dc12882091139 0x36c43f82ab054e) (w 0x90c37586b508d6 0x2de080812906da 0x1ff44a985930549 0x57c1b68101016e)) (q (w 0x22c205bc129016a 0x1e8440e824f0b6a 0x40600f8789082e 0xd435f81b90719) (w 0xcbc08087311176 0x16d440e81b309ee 0x1e643d0841714c2 0x7c05b87890dfe)))) (q (q (q (w 0x1a3205bc34d0252 0x5841468101877e 0x18f411041298fc6 0x1cbc09b80c7045a) (w 0x2d405b81290d3a 0x5861df8129803e 0x1aac40e824f10b9 0xeec34b41b3882e)) (q (w 0x4a609481610487 0xe4c0ed83650f35 0x37c04780930146 0x1d5c16286dd01b6) (w 0x286c35e84230f1a 0x2bc20b0c01f02be 0x46c35e8423019a 0xb1413884690d12))) (q (q (w 0x4dc3c685930eae 0x58600f81610e5e 0x1ff20edc3bb0dad 0x105c3df824f103a) (w 0x2dc1a6816103b6 0x1b8205ac129016a 0x105c40e824f0f7e 0x1eac00f80b50f16)) (q (w 0x2d605a8397016a 0x23ca05bc61b0235 0x1b72094c5370a82 0x1c5c0b0c1e9139a) (w 0x2d2430541db803e 0x7c119872e854b 0x1efc0fa889485c3 0x31c11686dd0e0a))))) (q (q (q (q (w 0x1ecc08d40c7803e 0x31c34e80df10f6 0x7c17081db0f1a 0x17ec1a18256818f) (w 0x1c1b781bf0736 0x36c06f87b30042 0x1e542b4859709ba 0x57c05a84910062)) (q (w 0x1a7413e8423040e 0x31c35e88a9045a 0x1bcc00f81db05c2 0xb8406386bd1176) (w 0x92200fc01f0aa6 0x1f1c05a40c7851e 0x7a0edc01f037f 0x12ec5534257877e))) (q (q (w 0x6ca170c53f0a6a 0x95c00f869111ba 0x25442888b0a8687 0x1ab406d8091013a) (w 0x2763df86d1129a 0x105c04e824f1651 0xd0c063809d9152 0x95c0ed80b50472)) (q (w 0xd0e2a984c9003e 0xd3606d83d10d21 0x165a1b6c5ff0d21 0xeec1a1438d865e) (w 0x95c0d94343803e 0x40400f4257803e 0x1882080c25706f6 0x1b3c2b485b50fca)))) (q (q (q (w 0x1b2a12bc24f0dd6 0x95a05bc7b5016e 0x2d4594824f0f7e 0x95e0ed801f082e) (w 0x17dc52581e50b95 0x70c0bb8153049e 0x10c0fa81fd099e 0x2cec115822715d2)) (q (w 0x124412b80c7051e 0xd0c0af81db016a 0x7c1dd810111a6 0x150c51385968203) (w 0x121410f41778a7a 0x5dc10d41c38b2e 0x7a452541778212 0x1a444f6809c84af))) (q (q (w 0x6fc1df85530472 0x95c0d94343803e 0x6cc12b809c8367 0xefc2a982390686) (w 0x5dc127801f037e 0xefc20b85530472 0x276080801f037e 0x274047836d0699)) (q (w 0x274469801f077e 0x1f640e4817c813b 0xe601c8199008a 0x2da022c3730d55) (w 0x12d413e8045018e 0xaba022c6210372 0x14dc10182010072 0x6bc02281c28073))))))) (q (q (q (q (q (q (w 0x9d41df8417072a 0xc7401c801f0912 0x18fc21f81db026e 0x404237809d096a) (w 0x54c1154039816a 0x98c12985cb0bee 0x1a2c14782ff054e 0x57c01886a3025e)) (q (w 0x124406d803b040e 0x2fc06682af011e 0x10fc31f82750072 0x4dc24484dd063a) (w 0x76c1df84b508de 0x2d4080801f013a 0x153411188228073 0xe4063870b0ad2))) (q (q (w 0x11bc09b85b9096a 0x40400f809d03b6 0xeec00f4039816a 0x5145a8401f8072) (w 0x1162da895a8073 0x27639580310e59 0x2d600f80310c9d 0x2de4da803114d9)) (q (w 0x29c2063c54f157d 0x36a097c50905ce 0x11ea010c0df0042 0x9545774127824e) (w 0x195c194414584ca 0x11443b84153942a 0x15a42de41778a9e 0xc120d7c5990b2e)))) (q (q (q (w 0x10424e41b387e2 0x6fe06f8041807e 0x37c0fe803f15f1 0x1edc113822b0042) (w 0xeb433241c392a6 0x1f2a0edc65d0066 0x8a212bc3ed08ba 0x15842af87dd16d6)) (q (w 0x24c42bf85750342 0x25fc1aa82570b0e 0x404328860d16da 0x13b2080c1db0c8a) (w 0x122a0edc6070caa 0xbc13d42578962 0xc400f876884eb 0xd0e019871485cf))) (q (q (w 0xb8c08981170955 0x17c21a6c6fb0aa2 0x2721b6c45708aa 0xc621cbc72d003e) (w 0x16cc05643198822 0x106c18c40ad8a8e 0x31e22880c68633 0x93c1cec7bf0d9d)) (q (w 0x44408a821f07a3 0x38c1a543f38dde 0x38e34783f307a2 0x38c1a5c67b07d5) (w 0x38e009800d002e 0x87a1b5c36b0709 0x111c12786ef0036 0x193c38482a71172))))) (q (q (q (q (w 0x45400b8025016a 0xa0c0888013001a 0x45c088849e87a3 0x4440c5848909f2) (w 0xea437a43f3822e 0x3438380b50cba 0x1bba206c013002e 0x23c05387e114d2)) (q (w 0x10d606c8111022a 0xb6624d82d90931 0x1bdc071843501b5 0x186415e440d881a) (w 0x2c541fc83fd0c0e 0x6f40f280290b0e 0x1c0c15382ad11aa 0x2cc4206870909be))) (q (q (w 0x23c08881150dde 0x1bec5888398886b 0x10fe15e83a90c26 0x11fc23d83fd0a52) (w 0x193c37a87031262 0x111e0098017001a 0x161c29283fd087d 0x111c10488d51226)) (q (w 0x10d405380a30c9e 0x1c2437a870309be 0x4c00b800d081a 0xfc4474420981c6) (w 0x1f043d28305086b 0xc6c1998aa506ca 0x198c24684dd09f2 0xea42d082c50df6)))) (q (q (q (w 0x29c05180930c9e 0x4c00680170316 0x1c2438181170222 0xf44567443f811e) (w 0x1e4552870b0a6a 0xc1c199855b0aba 0x123426e84f90b02 0x62c1d482c50df6)) (q (w 0x1c2422d818f022e 0x4c00b800d0e0e 0x87c12783f30966 0x239a0c5c111022a) (w 0x62c37b83f90c2e 0x10fc377821f049e 0x23c07182090dfe 0x1bd408b8111022a))) (q (q (w 0x38a08bc40d0e12 0x197208bc11701b6 0x4c0068017076a 0xc41e0864e8317) (w 0x1bd40098017001a 0x1ac3354209822e 0x5c0ea81ed02fa 0x44c0888013001a)) (q (w 0x1bb426182ad0227 0xf4637a811710b2 0x23c00d8aa10ded 0x99c377821f0316) (w 0x1c241e8824f04c2 0x45c37a8111022a 0x2b4385418b8026 0x2b60c78283051e)))))) (q (q (q (q (q (w 0x7a437684c30225 0x44e15581170dea 0x1bd425b82090699 0x2b4089418f822e) (w 0x2b60c5818f022e 0x22d2089c3c70c99 0x36a08bc40711ca 0x93c08881151336)) (q (w 0x2312071c0e3073a 0x1aba088c55d051e 0x98412f870911c6 0x38c334839d049e) (w 0x1bf40098017001a 0x1cfc1f540ad815a 0x38c33480ad0e16 0x360098017001a))) (q (q (w 0xf52009c2650995 0x18340e140178aa6 0x79445683b70cca 0xc54184830f0556) (w 0xa341f540ad801a 0x13942bf40ad815a 0xaac0f281c281c7 0x2540528510822b)) (q (w 0x236430f82d88317 0x82625b88f2831f 0x258a1a6c4bd0ba1 0xe76460826b024a) (w 0x18341e080f30c9d 0xc5445680ad136a 0xd2c0068309061e 0x100400d839287a3)))) (q (q (q (w 0xfa42f5401b87da 0xd4c09582270a36 0x148c10982f70056 0x235c2ba82410342) (w 0x191426f89310b0e 0x1ac0af82b10ba2 0xacc00d89f50cd6 0x3cc32783bb160e)) (q (w 0xabc1a586690c1a 0x26d405a8651056a 0x22b41e88707015a 0x34184830f062a) (w 0x17ac34485c487d3 0x15840158b490256 0x235c4c4846b0b0e 0x191433184df1262))) (q (q (w 0x6c1f484c10976 0x22b415983bb160e 0x3cc327865102be 0xabc1e88707016a) (w 0xc2418780ad136a 0x19a4306800d062a 0x140435243d18696 0x2c3421581fd0aea)) (q (w 0x21c453582d50452 0x198c0a583bb160e 0x22b415a85d10966 0x193c1e886270aee) (w 0xc2405689b5004a 0x3418a82af061e 0x137c469810087d3 0xeec58383e90c8a))))) (q (q (q (q (w 0xf0c33283d10c4e 0x19a4012864f115a 0xc2405689b50696 0x3418a82af061e) (w 0x198c25b84aa8203 0xfa615a81430296 0x11ec08e812303c1 0xfa43068ad1044a)) (q (w 0x151c10486630c4e 0xc3c18a88ad07a2 0xad400682b10612 0x191426f85270a46) (w 0x1c041578577069a 0xc3c18a88ad0202 0x235c15a800d0612 0x404380834d0c8a))) (q (q (w 0xad415788ad0aee 0x3418a8309061e 0x7862ae88d68247 0xd3432281230cb6) (w 0x22b42bb81010e02 0xabc184830f062a 0x2c1a080c2b5001a 0xf0432783f90226)) (q (w 0xc54184830f115a 0x2c1a089c101001a 0x94327801b0776 0xabc08081130e0e) (w 0x22b405689b50566 0x34184830f062a 0x1c0200dc34b0cd2 0x194405a80b70782)))) (q (q (q (w 0x22b405689b50036 0x34184830f062a 0x2d626582aa8037 0xcb41c6410183ae) (w 0x31432e41138a72 0x24c2d741238172 0x11ac2d380e68413 0x254c3f1800681cf)) (q (w 0x5940cd8b5a8613 0xab415382450e92 0x596235800301ce 0x17ac4bf8b6d0255) (w 0x182c2e288330af2 0x2772122c2410006 0x11ea187c46b0b4e 0xc3c30582450af2))) (q (q (w 0xf840b282411692 0x24c043852f1682 0x21e23580df01b6 0xc09585ed00b5) (w 0x4841a34003800a 0xfe43de41658126 0xff423242458062 0x1d941d48776862b)) (q (w 0xd1e44888f2865b 0xd2e0d2819f0559 0xbda1a6c2590071 0x284a1c6c2e500ba) (w 0x1643c3426f84de 0xeec3ca4059865a 0x1663b2877700b2 0xaaa12bc46f04ad)))))))) (q (q (q (q (q (q (w 0x26bc232432d8c76 0x74c03e43d187f2 0x354069866880fb 0x259c4c2818e81a7) (w 0xdfc1da809c81ab 0x154c3f987290e76 0x63e18384f6813b 0x1224245832f04e9)) (q (w 0x7f401c41d38272 0xf861aa844c84eb 0x3fa03ec34f00f9 0x51c06d40ff850e) (w 0x41c36941478d26 0x13ec41787ae869f 0xebc1a7872e87d3 0x15dc04e8739072e))) (q (q (w 0x4a4441801a869f 0x20642a2804b0116 0x142444785f106ee 0x20bc23784b30956) (w 0x1ce41cb854f05c6 0x12e2b48577013a 0x52c0a8809515f9 0x2c3401080db01be)) (q (w 0x2a5c34983a90e56 0xedc1d7872f0ad2 0x1cf40258733072e 0x15dc04e8739069e) (w 0x22e4a486d28097 0x8fc1f787050899 0x145c305846508c6 0xa0c15382ab03ca)))) (q (q (q (w 0x3c419b836d0b62 0x140454b81470cf2 0x1ccc2a7856909fe 0x13ec1f4882f0e7a) (w 0x1cbc39589670096 0x1cd41d783a9076e 0x27439c8397072a 0x12ec3ed404b8aee)) (q (w 0xa3c11581430952 0xd3c3d782e309f6 0x15dc04e8739072e 0x6040a188ee8253) (w 0x15dc04e86d3046e 0x1c3403584bb03aa 0xd3e0f6867903d2 0xedc1a789cd0da5))) (q (q (w 0x15dc04e8739072e 0x7f40ff8af8869f 0x774115822702a2 0x7414682ab03ca) (w 0xe5c39a80d30da6 0x27439c834f0e66 0x138415e401d8aee 0x17544c1847d0c22)) (q (w 0x2bf402d8003129e 0x11ac06f8021037e 0x1a4c1a787330e62 0x7b40f2804b003a) (w 0x240c305400383d2 0x6fc11e8b490c0a 0xaac156830f01b6 0x11ac00e86930006))))) (q (q (q (q (w 0x1cc439a834f0e66 0x1c32001c5770096 0x12ec32c872b137a 0x1ccc51185070752) (w 0x11a423584fb067e 0x138c5a4851d0a42 0x3c40a3401d830a 0x1b4a069c7350c16)) (q (w 0xea439580d30522 0xaac00e823d01b2 0x12c3988129055a 0x15dc04e8739072e) (w 0x1ce41d48396803b 0x5f2069c577013a 0x1fc40a185151696 0xb8c399846b093a))) (q (q (w 0xdb41d282f105a6 0x1cf42a7804b0e62 0x27439c83970252 0x1ac0ea80030aee) (w 0x7b433c81e90e1a 0xaec28a8988857b 0x14bc1b4887701aa 0x3c43058241047e)) (q (w 0x11ac4c281bf028e 0x1cc41cb83950e6a 0x12c06c80d30e56 0x7942bb809d0e72) (w 0x288a025c01d03ba 0xe940898ac30b4a 0x153c17184bb0f9a 0x1cbc228804481ab)))) (q (q (q (w 0x35439980458096 0xaf4183831b06c2 0x4a439e8003072e 0x1ac2bb809d0e72) (w 0x7b433c81e90e1a 0x112001c24f003a 0x27439c83970922 0xc1c094873d0aee)) (q (w 0xb0c15940458636 0x1ccc17182e10f9a 0x1ac3778361008a 0x7b433c81e90e1a) (w 0xe5c0018379003a 0x1162bb809d0e72 0x1ccc25d85091445 0xebc39789670096))) (q (q (w 0x14fc1bb80450be2 0x34c39583970006 0x27439c81290e7a 0x740f4870d0aee) (w 0xc13482a68007 0xc1db86928007 0x15dc04e8739072e 0xdd405e83928007)) (q (w 0xea4394401d858a 0x27b40ce82aa808b 0x2d52025c28f0386 0x266415582ad0522) (w 0x91c0e88874817b 0x822069c5690b56 0x8c41340d58146 0x1eea094c8ff0146)))))) (q (q (q (q (q (w 0xaba0a3c777004a 0x6a104c48b0596 0x229a104c209027a 0x17f436d424186ee) (w 0x9a609d84f2848f 0x2ee05d80c90035 0xabe38980310e29 0xace3b980310f05)) (q (w 0x9842ae829d11f9 0x6f41908832853b 0x195c15682a70b0e 0x7e40da41bd942a) (w 0x98c0e141f985b6 0x86c101801a84c7 0xc2215ec221027a 0x36c11580210086))) (q (q (w 0x6d411442c39676 0x69415441b5844e 0xb2e20b85908553 0x7e20edc4cd03b5) (w 0x28444d41f98086 0x54e2e3815285a7 0x1cea0dec5c70379 0x6a170c6a9014e)) (q (w 0x4dc32142f1801e 0x160a184c46f063a 0x1daa187c55f07b2 0x66c23d43218062) (w 0x12cc163848a867f 0x8fc11e8226858f 0x11bc259880e847f 0xccc2e8434f8aa2)))) (q (q (q (w 0xdb64de88d886d3 0x75c58580130555 0x4e4a880db0316 0x75e018801f0ed9) (w 0x7ca071c32301c5 0x1c4a0f9c18d0322 0x1d8a191c723003e 0x6741534375878e)) (q (w 0x943dc43798556 0x135c374439386ea 0x37c04a856c87b3 0xfae1b3898101b6) (w 0xe4e1c983d90f25 0x1e141ec83bf0f25 0xedc3c243d9875a 0x1d8c1ec87750726))) (q (q (w 0xfce26f853287b3 0xc52206c0450e55 0x10c42158305127e 0x135c3694315898e) (w 0x6562e68194887f 0x24fa196c9bd0659 0xe8a223c4df086a 0x2a1436944338866)) (q (w 0x11460c586048897 0x272229c3f916d1 0x1fcc2f1872f0896 0x1ca41da872d0aa6) (w 0x112e2b485be813b 0x1192152c46b0549 0xa2c2e241bd837a 0xf7c01482be88cf))))) (q (q (q (w 0x181c309893f136e 0x11842328ab102a6 0x1cb223dc87b12ce 0xc39d80450866) (w 0x10cc39d447f8e5e 0x1cc2241c72f0006 0xc39d81e107d2 0x120c3968601142e)) (q (w 0x1cec23f872b07f2 0x1a920f0c72f0006 0x78439443e9885a 0x10b621f872e83c3) (w 0xe39d80030e51 0x1cb4397840d1362 0x114396440d885a 0x25ec05e4045885a))) (q (w 0x1caa05ec44d1066 0x22c05e4045808a 0xf4450a896b067a 0x78439a83f90cae) (w 0x1cbc022840d085a 0x1160f180038006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15033860148),(3,25389360799403214108672004),(6,163),(7,119860593524869),(9,4612163446721026007065),(10,119860593524871),(11,1008922878186553465),(12,119860593524883),(13,9798992004),(14,8449599694788474675347),(15,139102516093015),(16,204805),(18,8120885333),(24,16979255381),(25,8412530502476195242009),(26,77380587498728999716487330),(27,70126147164364328548991125),(28,32038674240281149647765508),(32,56631425572871),(34,12080848948),(35,963883583378350217),(36,13825794191),(37,8523694105),(38,9076870068535266394247),(40,76473081297118850762317849),(43,22542404493329),(44,17046683732),(55,9187550532977523703905),(56,3020234781),(57,8301940153461960220805),(60,131407076245678),(62,16040190086),(67,255046176974984318072972845075),(68,14227767346),(70,8486204919017993052181),(77,77380587539282836839481501),(78,16711581748),(86,118207298977924),(88,77380587633858429484122274),(90,222108462743596),(91,9335034403677772824780),(93,99516339626118),(97,8043721778971679006760),(99,1148557009174143191),(103,335903),(104,954848893111279751),(105,77380661434359819607441570),(106,1769943792292634630),(113,68727664648261),(115,56631627317295),(116,53332421566493),(117,66497856896835771314626700),(118,9224371956933029240979),(121,761166616981053492),(123,117108256809047),(124,1062977070777655460),(126,477431043759636509),(127,32437673607182),(128,1819512527466627113),(129,981897982156013608),(131,69826371133471),(132,74960337607122626161082516),(133,37480722248671019093557292),(134,1842018980395655174),(135,55617266090229096470249509),(136,8523849788),(137,1139535514053419196),(138,7114047513),(139,562996686692261908),(141,477406851215073286),(143,2662693),(145,7896021699202881994838),(147,486444291670253573),(148,3556974597),(149,10773132750418941878276),(150,10773348923201055662084),(151,9408884439714182652111),(159,810742502202318980),(160,1026915284316102788),(162,314474552821487180410968842286),(163,1144050659022061655),(166,1040494),(169,217711691661358),(173,224857241894961),(174,126455716831366),(176,15033172009),(177,1769972931901112364),(178,454892702174224403),(179,563000536660877337),(181,6789217052029918945372),(186,6936791021115222950025),(187,1148557008301646014),(189,8560118009301034123397),(195,224855832338438),(196,1564845),(197,1824004580007124998),(199,130307430408364),(201,27112849468),(202,32039855012066195602448388),(203,262474118076930293647676858374),(204,102266259734690),(211,9445872477612233072813),(214,92365487005736),(215,9335169523762027266236),(217,123315045764145496264917068),(218,1324114368895713286),(221,756658069886918696),(222,4612122918174818156604),(223,56631425703943),(225,58278277382169),(230,54407860551667615931891737),(233,76170886956420411069636741),(235,1139537157682937943),(236,68723436593188),(237,37480722248663321169739820),(239,477434892855656477),(243,9408979012004332454045),(245,83569393983512),(249,12550807720),(252,3763487110844574400551),(253,6510190621),(258,9335160511064274591891),(260,574473397570477072627467960454),(265,68726255534148),(266,563005485268770884),(267,1013431426018943123),(273,1148557008704381135),(280,76473007604735746594119816),(281,15033172021),(282,1139537711398584407),(287,499771),(288,9335160511064878801074),(289,123709353558040),(290,9371513496330056687701),(291,117656267702313),(292,1044962115666501694),(294,43984559145005),(299,1121523316177797284),(301,756690507694317608),(305,477415649455611929),(308,8449626711987857039533),(311,68725651120157),(312,8449626716386238996644),(314,32038415985864117714042884),(315,6308978775),(316,1144050652847726677),(317,76171071437359852419358856),(319,1139514621251829917),(324,67627347927078),(331,1842018978516606982),(333,69825297080351),(334,69827377479733),(336,136353871233108),(338,2515281265274702005318794948755484),(340,59927544856621),(343,1139528367697362984),(344,896305396087570564),(345,1139547059529613432),(346,124804368744580),(350,8449455563656137965702),(353,391859351230578713),(355,8523427210626784854149),(357,1139534415615606868),(358,69827176136751),(359,1148557009912176828),(360,1026937276964839556),(361,562997787881611289),(363,1438954134037080383492),(364,12027772588649064611918),(368,9297969744653746610197),(371,1139533859148005463),(373,37480722248671019294900268),(376,981897982155833478),(381,8389115963),(382,459414994304696345),(383,8523710511),(385,623997043881729379004184961193),(386,1837526928123871308),(388,574474002144062851231320973444),(390,14315123785353289572356),(391,68725852823612),(393,274854728576352975323606138924),(394,1837537374558232663),(395,4021845121114304888878),(396,1013431426018992285),(398,1040457421158785193),(400,1139536064278200407),(401,6198664521646495924264),(402,56631627382820),(403,9150598491985956544632),(404,1783483730447679532),(405,679974),(406,32039670382477177874800665),(408,1026937276494618756),(410,76473118411300978417803400),(411,9335083938325132976273),(415,486444291670286381),(417,68916667739741308687400985),(418,1116958684795822165),(419,74357498236005667501834391),(420,139654688678014),(421,892973),(422,2535563662182861605787519361892356),(423,1040457422434017446),(428,68725986926609),(436,76171071437373599133704388),(437,50583239294995),(438,32039855016569795229589529),(440,136353737015382),(441,83571407249432),(442,138555177050236),(444,507949),(445,8523538463),(446,139654017433777),(451,9408956494009484279928),(454,70126220870269782511984775),(456,8560320698775009263765),(457,138546787311701),(459,1139528365549494324),(462,68726255165485),(463,69827176046639),(464,69827377799228),(465,8523849822),(488,68725986992205),(489,8523571287),(492,16912687228),(494,441403896880578610),(495,52232909922324),(496,2555846082668395386435645477584926),(499,1148555905367113890),(500,314474552932176656450661597230),(501,3763572688035063865369),(505,55617266225349730816024677),(506,309517049787042102961060036652),(514,8264843990133075779605),(516,262472305979671137239970709532),(517,851279847053607069),(526,6308945939),(537,69827377766487),(538,68726725288027),(539,69827176439887),(547,15053106172381310492753),(549,1157565308813115616),(550,311992929939422362203222278174),(551,3136216737647807332357),(552,262468980142196931472677576710),(553,563003285574426692),(556,123160269340877),(563,1751958533391728684),(566,9150148076490566852693),(569,563005485268770869),(573,37782843023114083360219194),(585,222108462858293),(592,1144051209650290712),(594,900805697582309397),(596,1071984270166769830),(599,631419243840446821342454792354),(613,222108462866476),(618,1475915176178910044164),(619,6510272543),(620,68727664918605),(621,1783483730783223852),(629,136904231297120),(630,13429788191944442740780),(635,130307430383788),(636,138554371571884),(643,13503584176538181550126),(647,8523301086745796616327),(652,22541934731269),(664,238717171281338376),(682,17614360175956376107124712985208201220),(690,16912310325),(691,17046683701),(693,116556756082772),(696,563009333559468052),(698,68726725247027),(701,136349643374612),(702,1121523316177084485),(706,47834259169287),(708,515045322516465967765447049350),(709,6198808653876867432469),(710,9334881263145278742681),(713,6912925703),(718,69827176529999),(721,69825901371479),(724,136347495702615),(726,1153061708313116862),(731,563003285440184340),(737,14227767337),(738,1751958533056086060),(739,8389484636),(740,117656267702335),(741,1769972931565568044),(742,1751958535203831884),(744,9298203974172413624516),(745,885524789128048197636),(747,11275468849),(748,5369077797),(749,3350793),(752,8523301086745326813319),(754,3318037),(759,3252517),(762,3350821),(764,1548415),(769,1824016129241759820),(770,1819512527466643500),(771,1842030525603495980),(773,307041168527758110209454997532),(777,3252549),(778,136902686785560),(783,3252551),(784,1139514621721690274),(785,3318087),(789,9408979025201692729385),(790,16912310364),(791,262470492295739762519723646982),(792,900788651461107797),(793,9298059818845384573020),(795,247606143699950350403966746630),(796,70124486727690471911596168),(797,1783483730783207455),(803,1035951073020338263),(804,53881573187643),(805,9408979025202096079020),(809,1643868844672458756),(811,8389361723),(816,1638589),(819,7248404528),(826,1466430),(829,434207),(833,56631359103055),(836,6913015855),(842,29139809804293),(850,4612176960270029504558),(858,56631627538511),(865,136904500322404),(870,69825498636373),(874,8523669545),(888,32989308690452),(892,69825296998447),(898,409631),(899,1116972980930379896),(911,6375989296),(915,9445872513899271258316),(923,6936804533563708219540),(928,4026966036),(929,136904231788640),(930,8523317279),(933,9408979025202364457129),(934,110511187230806),(935,9445881522749001416890),(936,9335174025161892888702),(943,68727664713757),(960,6789217066326523355284),(973,56630687973383),(985,5838544903),(991,491551),(993,6936804533563372576901),(994,69827377741886),(996,563009333223923780),(1000,382838957232504857),(1001,68725181423641),(1002,5704687641),(1003,9445881522749001547966),(1007,32039854985043497118474284),(1009,507957),(1011,75566055071188231870718099),(1012,5704491033),(1013,69827377725500),(1014,9372085527155850346583),(1015,69824827531295),(1018,16711360596),(1019,8053751832),(1020,136899398893592),(1021,16643981365),(1023,14294974517),(1024,8053850136),(1025,16711360598),(1026,262473513614020486333089488900),(1027,1638450),(1028,10268442708),(1029,10268442710),(1030,123709420675158),(1033,1638453),(1034,10200981528),(1036,1148538315932745878),(1038,1148557008301686972),(1040,10268639318),(1042,1144007222541082709),(1044,9335178504564478967856),(1045,1121519466946756632),(1047,1071983720276877513),(1049,32039854985043497118449708),(1050,4685972933314735030276),(1051,507921),(1052,9445872513898734067869),(1053,1564720),(1054,9334881263146218266772),(1056,1148557009912398008),(1057,9297843613625530097688),(1058,9445854497302006636713),(1060,1153060607592603709),(1061,69825498669118),(1062,9335052421375286984858),(1063,382843355748802580),(1064,1638463),(1065,1824005679048892420),(1066,68726255484988),(1067,123151745196070),(1068,491561),(1069,8523235366),(1072,491537),(1073,14227767359),(1074,563005484933226573),(1075,8560320698775009566884),(1076,136903493484630),(1078,1652879343401680972),(1079,8389001245),(1080,56630687875113),(1082,9445881522749001547998),(1083,32039670540121858879045636),(1084,1148554809681158351),(1085,47),(1086,8388861981),(1088,8560320698774204096645),(1090,4026966052),(1091,32040223973969267557703684),(1092,846777897163399315),(1093,16710893592),(1094,1040432),(1095,9335097462319832735945),(1100,1548336),(1103,434214),(1104,1139511872942481555),(1105,69827377856604),(1106,53332622876701),(1108,1139527816062607517),(1109,8389042196),(1110,119860593524936),(1111,8389042217),(1113,46732801245209),(1115,1121523316177813670),(1116,8389115957),(1117,1153060607123431581),(1118,507945),(1119,8389607469),(1120,68727664451629),(1123,6510329873),(1125,70125114020586610859188316),(1127,70126147164337935236415580),(1128,218254266122244),(1129,1220633),(1131,68727664844892),(1132,1783483732595425356),(1133,125357748363373),(1134,1040425),(1135,13423149183),(1138,68725651431484),(1139,563000536661000252),(1141,8389042212),(1142,1122329),(1143,311327),(1144,15435874357),(1146,136903493222440),(1148,141304157438079),(1149,1143983581094969431),(1150,68727664902197),(1152,563003285439946772),(1153,1823973793681547270),(1154,3556974611),(1156,68725651234845),(1161,68727664844860),(1162,6912647209),(1163,67626274054214),(1165,109962504888405),(1167,53332488675359),(1168,1022420481855627428),(1169,1022418282630906004),(1172,8523726907),(1174,1135033560404377661),(1177,6510313549),(1179,1548329),(1180,262474420308376188456381071364),(1183,1837526928593731665),(1187,55529364168745),(1188,53332421550111),(1190,876585),(1192,2751668231),(1193,507923),(1194,53332421550148),(1195,9408965508355497582782),(1199,8389484597),(1200,679998),(1201,67623992074276),(1203,6510256205),(1204,876624),(1205,68725986992208),(1206,16912310332),(1208,563005485268770852),(1209,109957673082965),(1214,60477233561645),(1215,68726255394893),(1216,46731995848709),(1217,59380540940324),(1218,56631426293839),(1221,55531578957860),(1222,20605184100368234123130370946324545540),(1226,6789163017631221293095),(1227,8523849787),(1228,8389091359),(1232,90716957876292),(1233,109961632456729),(1234,756658070088278056),(1235,7181475908),(1236,69826370846779),(1240,68725987065941),(1242,981902380337037398),(1246,218258762702873),(1249,1638441),(1250,68726255386672),(1251,68725987065885),(1253,68726724976693),(1254,393247),(1255,6912548900),(1256,68726725271643),(1257,2150190451166549817764247190577173),(1258,69827377872990),(1259,14362001449),(1263,6912622639),(1264,6912622599),(1265,262474420308403212803259908100),(1267,53331683303455),(1272,69827377815646),(1273,68726859538480),(1274,6510313489),(1276,144296507045546231285026336913085018972191),(1278,3689691126247949647876),(1281,1121526065091354820),(1283,136903627440168),(1284,1121527164602982497),(1286,1148557009912316094),(1288,68725987041367),(1290,8389361709),(1291,69827377872958),(1292,9224493560170953719986),(1293,3557007385),(1296,9408884439714182586569),(1297,8781695141208057897161),(1298,253969),(1302,70125593703468927250366550),(1303,8707908163812835532964),(1306,8389042207),(1307,8523825262),(1308,8523825255),(1310,1040434),(1311,1040437),(1315,16913375373),(1318,138554371571901),(1319,4161241129),(1321,68726725247029),(1322,68723033915428),(1329,9150490359409638965264),(1330,1450046),(1331,262470492037476330044412796974),(1339,1117009813630009368),(1342,6308945982),(1343,563000534513369133),(1344,47834259144711),(1345,8523620439),(1346,563003285574426655),(1350,950360688592978068),(1351,9335097462319832539309),(1352,136351858229289),(1353,3763563672035219521540),(1355,139104998924305),(1359,1148554809748234424),(1360,563003285574426644),(1362,8449599694789079015572),(1364,15906668685),(1367,68726255427661),(1368,1024045),(1369,74960817064825511073480744),(1370,15053020599040051159118),(1378,5839044627),(1379,4094124070),(1380,311992929976338370547801489438),(1381,55531914502212),(1384,311315),(1390,8389115949),(1391,5369094183),(1399,314468810017979606455237853228),(1400,1022438075987951764),(1401,6510329933),(1402,30829305680793252013326340),(1404,32038674249289996760563716),(1408,8560329705974398263431),(1409,572017631654699070),(1415,454892702778335252),(1416,14610298741271156154444),(1417,69827377815614),(1423,1040491),(1425,56628070391816),(1431,722987208006830026910370938884),(1434,8389492795),(1437,5839044670),(1438,26391030702085),(1440,7181320242),(1443,10773132750418941878293),(1444,55531914371117),(1446,68725584339012),(1449,1842030525804879918),(1454,68726725238869),(1459,69827377856572),(1462,7248412713),(1463,8523849831),(1465,11073806377),(1468,12027628455864977121286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752868 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27439c80c7072d 0x2b740e1408b8006 0x78636980bd851a 0x9439583bf0d26) (w 0xc39683970e76 0x27639a809d0e72 0x20620f0c73503c1 0x78434941e381ae)) (q (w 0x98c15341e1808a 0x11434942638e6a 0x5dc14186b304c6 0xc04e81e10e76) (w 0x22c0e881e70e7a 0x1bbc0f0873b02ee 0xe04e873d0006 0x1cd4022804b0d25))) (q (q (w 0x26457c40038006 0x118c0ce8312808b 0x1be4425829b15e6 0xa541558745020e) (w 0x103c20c89b48117 0x41e17484ae813b 0x74649083910441 0x2cc4a9828b09b5)) (q (w 0x4b42f985ef0bca 0x7c19041e1804e 0x98e0ff827483cf 0x9d63c283930ee9) (w 0x1a6a14dc33d08c9 0x1dda189c699004a 0xe463c38321804a 0xe5e35d80250d71)))) (q (q (q (w 0x10363be80250ed9 0x1ae2216c3d90d51 0x1df221fc3f90802 0xb9c3bc41d783ae) (w 0x79e0f3877a88ff 0x11bc18e83030611 0x149c47e43038962 0xdd61ba87928907)) (q (w 0x2862242c0310ef1 0x2b21f2c57307ca 0x8bc450827d0f86 0x12661328606891b) (w 0x1aea106c4830419 0x86a241c6b90062 0xcc001440b8816 0x73610381cc893b))) (q (q (w 0x102e047840b0b15 0x3a24fc3b50ead 0x1d52208c41b0822 0xe4a20dc763046a) (w 0x23ea251c0310fa6 0x20943c34245848a 0x12be0f489f2895b 0x12441e383eb0f29)) (q (w 0x1d943c384ad0e4a 0xf2c122879487d7 0x9163c383eb0d56 0xfae0188aa10725) (w 0x91612283b50ec9 0x91612283c10eed 0x2fe10180bf043d 0x1d9213bc42b04ed))))) (q (q (q (q (w 0x29340e84245848a 0x11bc24482570592 0x2bd401f80de8857 0x7dc3f1828b0452) (w 0x1d8a01fc0a30126 0x12de13a84ad8782 0x36c248815f007d 0xc5443d8606807f)) (q (w 0xbee14282fa898f 0x2a1437144c9898e 0x13243ae83c10ede 0xc3a584b71562) (w 0x9141ca84b9007e 0x11bc0e98302896f 0x13942c341d38972 0x13362a987f68607))) (q (q (w 0x1a5a26dc0310db5 0x13961dc84e1876a 0x1154120824b1419 0x92e24287688483) (w 0x1216473857d0b0d 0x89e11382630455 0x5400c80ad016d 0x3e20c8417001e)) (q (w 0x82c056c26b0699 0x1a6c0f5888a816f 0x25c2135c80304c7 0x43e1fc84df021e) (w 0x1b5c44584d704d5 0x98e2728263079a 0x2162135c0310ea9 0xbec263834d84ca)))) (q (q (q (w 0x1066389876f082f 0x85e20882170561 0x1c8a12dc25b0e45 0xac638e87150992) (w 0x12a2208c37b0db9 0x99c35d44c785d2 0x6400a82f08993 0x661d8849e802b)) (q (w 0x2112178c28f12c1 0xbec009449f8972 0xe4c3c6871709e7 0x235a288c2630ef2) (w 0x3cc28845158806 0x643c687790496 0x13cc48d871081e7 0x1d5413183c70eba))) (q (q (w 0x9ac1ba4511878e 0x6407983c70a22 0x1da41e3875281e7 0x115c43a40f381e6) (w 0x152424f426b8a12 0x3cc1de874286eb 0x22a42ab88ba81e7 0x211447c84b6893f)) (q (w 0x8fc41945118972 0x14be0ee81e50a2f 0x1bc15a8159098d 0x13c07042b58972) (w 0x14ce0ac8181098f 0x33405d8b01079d 0xba4450801a8a6b 0x12ac0c080470b76)))))) (q (q (q (q (q (w 0x724286850b02f6 0x11e29a878102ae 0x8bc09b842b03a5 0x281a0bdc4b90006) (w 0xc13183430066 0xed43b1403381e6 0x171c00941d384ea 0xfe417d8ab10562)) (q (w 0x98c1ca80f30aee 0x1c42158c0f30832 0xac41e0875d082e 0x98c2a4851101e6) (w 0x3cc2bb845b0006 0xd0e1e088688563 0x5ec46d8575100d 0xd0c3a983f90aee))) (q (q (w 0x161a20bc0f30562 0x234c39b4419849e 0xb9425481c90857 0x222400d81590a1e) (w 0xfe426f84190f86 0x105c1da87670ef6 0x8bc25c80f304c6 0x15dc0bd82b10686)) (q (w 0x132442a41c98006 0x18ca20bc43f0ef6 0x105c1da841991b6 0x15dc0bd81c9087e) (w 0x5ee158834301e6 0x1adc0e4c1e910dd 0x1c5220bc17b0e22 0x105c1da86bb0392)))) (q (q (q (w 0x1d720e4c2b102f6 0x2d220bc77f076a 0x2ac44b380b58c06 0x5ec38884c983d2) (w 0x1436158841701e6 0x14341da84c90e29 0xac420b80f302f6 0x1c441da87148993)) (q (w 0x66428582448a1b 0x144627d823b1252 0x13244aa857d16b9 0xac40bd803301e6) (w 0x62c28881008993 0xadc09d838912a2 0x13742738a030912 0x11bc131800d0006))) (q (q (w 0x143420b8a090962 0x3cc158817b0066 0xccc075801a8203 0x66401d813d148e) (w 0x95c50185d104d2 0x29415b850b13fa 0xe0c122808f012a 0x15fc292855d0b6e)) (q (w 0x98c242824f0202 0x11c42bb800d0006 0xcc50484b108de 0x72407982b102f6) (w 0x1d9a075c4c905f2 0x4061a18753076a 0xac408083f901d5 0x12c401940eb81e6))))) (q (q (q (q (w 0x904456413b8972 0x142c3108199059e 0x2a3c46f824510f2 0x1524019846f1412) (w 0x4ec00680f30006 0x3ac1bf81d30062 0xbc41c2413d876a 0x3640378047094a)) (q (w 0x1524422822f08b6 0xc3a5824501e6 0x74c018813b04c6 0x1292023c0eb06fe) (w 0x36c037c08f107a 0x4f411780470a82 0x74c001826301b2 0x11e1da80eb06fe))) (q (q (w 0xc409ec8dd0a19 0x5ee075837f03a6 0x10aa0e4c1570c71 0x5ec03581c90c42) (w 0x91414788370d02 0x1d5400685570b66 0x74c01880030276 0x98c02380eb06fe)) (q (w 0x5410083e48393 0x21e428580350332 0x28241228a8f111e 0xdd4019817b08de) (w 0x4ec02387550392 0xc1bf81d30062 0xd6075800d01e6 0x3cc26b83c10db1)))) (q (q (q (w 0x135c36b80350202 0xd601a810101e6 0x11e0798a830279 0xc7401782f30611) (w 0xc1c1be402f866a 0x1bc098853309ee 0x14e42a089210b2e 0x12343e18b01056a)) (q (w 0xf3c35b827d1142 0xfb422d826301b2 0x3cc08083fb0b36 0x8bc1a1802f006a) (w 0x1be00180470972 0x14e41be818f0b2d 0xb9409884ab0952 0x6c0ac85e10a1e))) (q (q (w 0x120c13e88a10f86 0xfec1f68549076a 0xbc01a80f30202 0xc25c822f0686) (w 0x2a0c023859b00de 0x12b40e9402f81e6 0x1c9c1ca8458808f 0x2c42858a090066)) (q (w 0x16cc2b4837501a6 0xfb4023802f048a 0x116c00680eb006a 0xbe2a4800301e6) (w 0xb3c24184150029 0x34c3e8824f04be 0xbc0fb82630a92 0x52019c5b3001a))))))) (q (q (q (q (q (q (w 0x16cc167859507c6 0x229424140358ad2 0xcc214803504fe 0xce006850b0a12) (w 0x1f4412781890c95 0x15240198a090fae 0x16cc131802f03ee 0xd412787d08067)) (q (w 0x9ac01781f704c6 0x22b201ac5490b66 0x97c16786b7082a 0xd406987d1049e) (w 0x152401983b504d6 0x144080834303ee 0x98c06c802f040e 0xce12285b3001a))) (q (q (w 0x15dc20d83c70ef1 0x364017820700a2 0x66019801904c6 0x62019c19710b5) (w 0x5200cc02f147e 0x5201ac415084a 0x1d9a028c413083e 0xfc131406f8fa6)) (q (w 0x10cc25b403f805e 0x48445982628163 0x227c01740d3805e 0xe6c549839881d7) (w 0x2b6056894681e7 0x2b2090c0a3161d 0x1dbc075812102ca 0xf0413181f701a6)))) (q (q (q (w 0x2b60178019008e 0xb6c30e80d51155 0x12441cd83990682 0x98c0178019008e) (w 0x98a069c39b0086 0x11c1da83c100de 0x8a2037c02f0032 0xbc0fb806f01a6)) (q (w 0x1da4058871281a7 0x2b4069806f06ce 0x11c1e083c704c6 0xfc389406f8032) (w 0x11c13187d30782 0xba01fc02f0032 0x11c056c2630fa6 0x36c13140d38032))) (q (q (w 0x7dc05b822881ab 0xfc00c80470232 0x24c1e080d30ede 0x98c01780d50146) (w 0x22dc0a18228807f 0x1dac01f825705da 0xf0401781f701a6 0x1f54131403f80de)) (q (w 0xeac01780190eea 0x222056c0ad00df 0x22e4017408983ee 0x1bc05683ab10c6) (w 0xbc51a86da80df 0x1be03780190f0a 0xbc1de87d50ea5 0x1ba056c03f04c6))))) (q (q (q (q (w 0x98c01f87570162 0x22bc388406f815a 0xbe01f802f00de 0x64017803f0ec5) (w 0xbe11780028033 0x236201fc28508cd 0x2a04468863709d2 0x14942af80970152)) (q (w 0x29fc2c187410b0e 0x245a037c1f704da 0x9b403785830676 0x2a64818604812f) (w 0x2b60a7815108a1 0x36a058c0250e25 0x1c5205bc6910b16 0x10ec04540d3804a))) (q (q (w 0x35601283228117 0xf1c1dd80b10e41 0x33606680028163 0xa075c3f30005) (w 0x80c00140c18182 0x281c0d687148243 0x14141cf851e8277 0x1ec400f876e827b)) (q (w 0x23f40cd896282cb 0x5ee12e834b055a 0xa098c1310005 0x87400141898432) (w 0x66e10d8002831f 0xa0e4c21f0005 0x32400141d38442 0x2e605c80028193)))) (q (q (q (w 0xa062c0c50005 0x4d40014203845a 0x5d60ba8002826b 0xa100c2010005) (w 0x4dc001421984e6 0x86e1038236826f 0xa09fc207027d 0x20e4001421d84fa)) (q (w 0x69e0d38002843f 0xa110c6210005 0x248c001422d9242 0x4260848002845f) (w 0xa0b5c16b0005 0x1d2c00142378b1a 0x91645480028483 0xa12bc8a10005))) (q (q (w 0x81c3f6425f9102 0x8c6118800284c7 0xb8211ac2070469 0x8240014207840e) (w 0x2ee05d80028413 0xa134c2bd0005 0x48c001426b951a 0x7460e880028247)) (q (w 0xa05fc0bf0005 0x43c00142738816 0xe24f8002821f 0x9f63b980190ed9) (w 0x84213fc46f058d 0x402158c0af089e 0xe7c53341018faa 0x167428e89d1047a)))))) (q (q (q (q (q (w 0x13644ea8a1716ce 0x112c2d642b58aba 0x1ba15ec54d0b62 0x25c22f406f8802) (w 0x160c269806f0862 0x1b62037c26d0802 0x2194419409789b6 0x9b626f8b5d07ea)) (q (w 0xb1e10082190391 0x1262170c22f0915 0xff418142ed84aa 0xbe628482bc85e3) (w 0x532181c2610e89 0x15ac3b3430989fa 0xc8e0cf833e863b 0x63a19ac0310725))) (q (q (w 0xe5c363433b8a6e 0xd2e21b8832867f 0xdd62608137091d 0xcea186c03f0619) (w 0x3040cd433b811e 0x137c402437d843a 0x160c53f85870ac2 0x66c0fa87048713)) (q (w 0x8944ca82aa8727 0x17c0c481f5051a 0x48e1c98123026e 0x93c09180cf0e29) (w 0x48e36d87bf0db6 0x1b6a0fac0bd0db9 0x22c36d4393817a 0x118c1ac8b10872f)))) (q (q (q (w 0x7a4591435991a2 0x4602780111566 0x1ee445789f514c5 0x1c1a1cfc3ed0846) (w 0x7457880cb0022 0xb141dd8791073e 0x1742008c46f0f4e 0x2acc00e84210846)) (q (w 0xb40d8813f02be 0x4417a8867090e 0x29340ba4011858a 0x422016c2c506ea) (w 0x5ba065c481149a 0x32c247813f8232 0xb6016872103d2 0x48421084230ba2))) (q (q (w 0x13c1e182c5003a 0x7617a8011019a 0x108c2e885410059 0x13c1e182c50842) (w 0xb617a8011019a 0x46455980570d0d 0x824433825f00ba 0xbd400e802d15e2)) (q (w 0xf0c35382c5001a 0x382008c011019a 0x44363804f013e 0x2fa00ec3c30d4e) (w 0x4dc0f68ab31132 0xb63908a6300ce 0x218407080f513e9 0x7a409f80be813f))))) (q (q (q (q (w 0x18c02e8707126e 0x13c016809f0d0e 0xf0c35380110d8e 0xea43c14011803a) (w 0xb61dd8790803b 0x216439040118022 0x9ac0cd8137049e 0x15ea02ec5430716)) (q (w 0x2a9404fc08f0786 0x2dcc0e9405d80ba 0xda205fc859049e 0x12cc510848700a2) (w 0x22343d387bb08de 0x7a402e82c5017e 0x9ea028c05d071e 0x13041ba82310666))) (q (q (w 0xb1402e80510e42 0xe3c0e440118022 0x1761998a4d00a3 0x150402e858f00a1) (w 0xb1409b837504e2 0x441e1823880a3 0x9c2028c0510023 0x27c5788011026e)) (q (w 0x1c82008c051058a 0x2f4368405191ea 0x3541df86910e3a 0x1c5a02ec3a70e2a) (w 0xd2a02ec05d035a 0xff41f8819f132e 0x1fac47e82cd055a 0x1b4204fc55d04c2)))) (q (q (q (w 0x1c4205fc7250116 0x17602e87150752 0x142040c1d50101 0xf1c388405180ba) (w 0x1c8409d871700bb 0x82c0d1851c8197 0x1472066c25d03ca 0x1c4206ac1e50552)) (q (w 0x1c4c0128715076e 0x8e413440e180a2 0x16c047821d0076 0x37c06d80210faa) (w 0x1a4402887130aa6 0x1c8c49f85db0077 0x118423189b107de 0x229435880e1118e))) (q (q (w 0x16e02887130e3a 0x16e02d813b0e41 0x16c38b83af0e21 0x9402e872081c3) (w 0x16c38b80e10e2a 0xe9202dc0510e26 0x11bc2148377068e 0x17617184b30aa2)) (q (w 0x1bb42de809b016d 0x40c09780510e26 0x12cc00c846f111e 0xebc1a7882f039e) (w 0x17602d805d076e 0x150c1b282730b6d 0x7341a38239074a 0x1a4402e872307f2)))))))) (q (q (q (q (q (q (q (w 0xebc0e78717076e 0x12cc417834f05c6 0x11bc02d84290dda 0x14438980190aa2) (w 0xa0c15e405d8e22 0x26e00c845b106e 0x13f409e8adf0511 0x3d61d7871681c3)) (q (w 0x144389871107f2 0x110422483048207 0x8f414986070da2 0x1c7427e84d91626) (w 0x228c2ae8583034a 0x17438d805b0206 0x148c30e82d88207 0x4be4d4859f0b96))) (q (q (w 0x4bc07082eb05fd 0x112427e829501aa 0x1c7408186d10882 0x1c6c1ca805b08e2) (w 0x2dc38940d580ba 0x10e436840b780a2 0x15a454b803a81c3 0x25ac55a87230bb6)) (q (w 0x2dc392871d08ca 0x1c8406a80510e26 0xebc38b83b7076a 0x37c29480408077) (w 0x29414b88870706 0x11741ab830501b6 0x1c74368842f0076 0xebc38b805b08e2)))) (q (q (q (w 0x14438983b70d22 0x1c5a01dc05d0e36 0xec02d83af01c2 0x14438980d30e22) (w 0x26940ef403b8196 0x1ac44528465067a 0xedc15740418e3a 0x273202dc71100a2)) (q (w 0x1b4432b842f0fbe 0x16c39183d1142a 0xec1f6871d067a 0xfb423080510e26) (w 0x1fc26a405b8076 0x1b4406f88ef139a 0x1a4406d8095014a 0x1194028871300b6))) (q (q (w 0x1c4201dc03b07da 0xec38b805b8162 0x1741d7871480bb 0xee388803b0e2e) (w 0x25c45588a5313f1 0x17626f83f9042a 0x1c7c0e2823d062d 0xaac15685210a3e)) (q (w 0xf407f407f88c6 0x36c06f8833131a 0x39436884390042 0x118c0618377109a) (w 0x1fc0ee85d703ca 0xfe41f783f70e46 0x1c6438e846507da 0x1c4c1d787170076))))) (q (q (q (q (w 0xd4c1db869100a2 0xf42148462807b 0xf61d7871706a6 0x46416c85131305) (w 0x23c14b81090c4a 0x6fc23280db0faa 0x1c64028871308d6 0x2ad203fc6910076)) (q (w 0x11ac0df807f030e 0xe5401d87190e3a 0xce434880510e26 0x20cc11d82a280ff) (w 0x1ec0ee86d11292 0xd441bc82ab0cee 0xbe428482830136 0xf438e807f0e36))) (q (q (w 0x1443898a0712ce 0xce41db83af0e2e 0x1f5410e407f85ba 0x144389807f012b) (w 0x1c4a03fc3b70d22 0x162204dc0510faa 0xc2c077819103e6 0x13dc005800900c6)) (q (w 0x42407d81b10282 0x19dc55480db011e 0xd404a8a970b2e 0x144389856900fe) (w 0xf4503803b0136 0xedc34883af0e2e 0x17421a83e08013 0x259c26f896b1362)))) (q (q (q (w 0xe044d081088017 0x165c26e80db011e 0x10a422b8461006a 0x1c8c2b480950012) (w 0x1c5c503809b0016 0x1c6438e859b075e 0xe5402887130076 0x1c7405f83b70d22)) (q (w 0x1c52004c71101ea 0x6ea005c00900b6 0xcd4005871707f2 0x14438980090e2a) (w 0x2e16983348013 0x101c26f825b0b0d 0xec38c8031066a 0x2435880510e26))) (q (q (w 0x1c4c1fd80408077 0x3d400486b100a2 0x26388803b0e2a 0x25a007c40f001d) (w 0x1f543b3403b8f7e 0x17dc1458162807b 0x7dc00281b50fc6 0x88c165881c800b)) (q (w 0x146147829c8083 0x16e3bb80310f0d 0x109a02ec00b0d79 0x22031c3070622) (w 0xf4120407f93ae 0x208434d84c30782 0xf63aa807f0aa6 0xbc46986750335)))))) (q (q (q (q (q (w 0x1fc01e87870b92 0x17e42a988210d36 0x1a6a01ec03d0f0e 0xf42a988210202) (w 0x1fe0c18008807b 0x2204ac5410335 0x4840c74097826e 0xfec35b409b8172)) (q (w 0x114c19a40b18ea6 0x9bc4848044816f 0x17e02f8008808b 0x72205cc17f0011) (w 0x643be40bf8192 0x1dd43b780bc8187 0x20cc27d897c8193 0x1184214842f0b62))) (q (q (w 0x32e232835506ae 0x34e22a84570029 0x2d4c419893f13cd 0xc7c20440d584ba) (w 0x39619a816481c3 0xaf2077c319042d 0x98410640f58032 0x3fe23581be81f7)) (q (w 0x22080c1f10011 0x12fc00441038262 0x4be26180088213 0x22098c4b50011) (w 0x12ec00441378982 0x4f60f780088277 0x22034c0690011 0x1b4004406b80d6)))) (q (q (q (w 0x196032800880db 0x22030c0610011 0x5540044135826a 0x5060ab8008827f) (w 0x220aac1590011 0x4e400441338266 0x19e03380088273 0x220abc1710011)) (q (w 0x80c004415982e6 0xbe017800882bf 0x220b1c1790011 0x5f400441658302) (w 0xcf418781bc8013 0x8c107417188ca 0x1e8a051c0a301ba 0x227a0b9c7ad0032))) (q (q (w 0x5d6294839b092a 0x5e63c182790ee5 0x5f6354801f0d31 0x4b20bfc01f0ea5) (w 0x18400d4181804e 0x554254406780ce 0x4d40e9418385ca 0x57405c40c5818a)) (q (w 0xc7c564415d80fe 0x67e12c86f08323 0x6b61cd83410731 0x13ac3c880251011) (w 0x6ee1778818836b 0x4cc03a8101036d 0x13c409984888203 0x6ac0d8807e8267))))) (q (q (q (q (w 0x6de0da87788363 0x3520adc15b0609 0x277c4b3894904a2 0x21443ad86d7054e) (w 0x6f63a9875d03ee 0x8ca0dfc19d0499 0x25c26241bd837a 0x20ca0b1c16302ca)) (q (w 0x894563852b130a 0x79415381630286 0x259c4a4887b03aa 0x1d742a989cd051a) (w 0x58c034867c82c7 0x1b5c3ad815f144a 0x1a63ab81bd0ea6 0x1b5c08ac28d0229))) (q (q (w 0x29415f8b4c82c7 0x154c03483d4814b 0x6f608a86dc80d3 0x77e34e81cd8f1a) (w 0x1b620f7c3db07b9 0x45437441f1822a 0x48e0af812283e7 0x149c4ef89e10089)) (q (w 0x4f40cc40458156 0x80e08a86728157 0x58e1d981630d2d 0x1a4012875d0eaa) (w 0x7cc21640698ea6 0x1e8c08a86e08413 0x83608a86da8417 0x279a107c3b700d1)))) (q (q (q (w 0x56c156421786aa 0x124c148828701aa 0x25244b382170c06 0x896351868d01ab) (w 0x8c610782330faa 0x11dc15f811f0259 0x84442784030346 0x9840b380fb0562)) (q (w 0xebc11840fb814e 0x7942aa411f80d2 0xa9c1568741050a 0x4b6094887b03ee) (w 0x974128890513c5 0x7dc43d8129025a 0x1a41db86990253 0x47e08f876d0ede))) (q (q (w 0x943bf80d50db5 0x940b3c779025b 0x1e4c07d869c8347 0x68a07dc47f036e) (w 0x1f5434d41a3823e 0x8c601283c90423 0x1a211cc3c900d1 0x47e08f81a30462)) (q (w 0x222080c4f10201 0x1dbc0f8411f823e 0x5ec0f041a38d32 0x255a0f0c8ab11d6) (w 0x6640e581cf01a6 0x25c00483370202 0x72e0358569026e 0x62c0c986490c09))))))) (q (q (q (q (q (q (w 0xaec27180db10ee 0x21ec23583251306 0x259c28b41cf81fe 0x252410b819d03ba) (w 0x72a10bc9cd0f7e 0x874080800d0156 0x2ac46982c68157 0x19cc34686df012e)) (q (w 0x1ab2055c569152e 0x2ae055868d0fd2 0x17cc0c98b49168d 0x3fc0e780db0316) (w 0x11ac3468967130a 0x83c03482170156 0x61c31240ab823e 0x1a8c24d82d902a2))) (q (q (w 0x9418084cf09a2 0x40405582088203 0x6f434e40ab841e 0x83c05581de8203) (w 0x2ac10586a08157 0x18b423d40ab841e 0x5461fc86570aee 0x4ac2f7887b02a5)) (q (w 0x161c10a802b04ca 0xfe40a8897109be 0x1e341db8100830f 0x47c03480ab030e) (w 0x40615c8aca8157 0x27343df89490a5d 0x261436d80250efe 0x48c3bd846b0202)))) (q (q (q (w 0x15c2080c0250ef2 0x1dfc1064187811e 0x40434d80250317 0x2ac012877d023e) (w 0x4061d780688157 0x1d7c1338045022d 0x1ec40f94045880e 0x6f608a86ac822f)) (q (w 0x1a6a080c1010155 0x4041e480250316 0x16da055c0690156 0xc4a080c3f911ca) (w 0x7c434c418b8726 0x2ac3b78069076e 0x1da426b86d88397 0x72c05581cf8ece))) (q (q (w 0x137407c81c883e3 0x754156851d049e 0x2b140a184970012 0x23c003804f15a2) (w 0x25c06d802101be 0x1a6407881370b26 0x21c20e404f8792 0x36c010800706de)) (q (w 0x13c3b586b501fe 0x3c40f883c90d32 0x72c3b3811f00d2 0x7c2027c0ab0eda) (w 0xa2c0e140698472 0x1a642c9811b030a 0x1dbc02786b900d2 0x2ac0e587670eda))))) (q (q (q (q (w 0x1a606486d8809f 0x15bc1f3807b0029 0x943bc407b801a 0x1d7406a86d6810f) (w 0xba403e40ab8466 0x12602484a70956 0x205203ec1b70d39 0x1d543ea80ab0766)) (q (w 0x4e413f40ab804a 0xddc102801b0193 0x223c09980150332 0x5040aa846f0276) (w 0x89434e40f9869e 0x3fe05587d5076e 0x3ee07f812d01f5 0x84407d83c90155))) (q (q (w 0x3ec01280ab075e 0x564083801a8157 0x31404a82010206 0x3041be8257046e) (w 0x13207dc15f043a 0x40c00d81990a16 0x8dc06280950402 0x874060837d04ae)) (q (w 0x3e2026c15f0a9a 0x4ec2a6846f1442 0x1241a98080812b 0x1374554851b0a3a) (w 0x288427d8035035e 0x4ec2a685531446 0x12604a806b043a 0xdc1978a4d03a5)))) (q (q (q (w 0x4c404b84890916 0xadc3e4408188de 0x25c244848b09ba 0x25cc07e40f988de) (w 0x22942328967067a 0x2c63ae80b10d6e 0x2ac1ec800d01f6 0x62207dc04f076e)) (q (w 0x3ec3ab40ff8402 0xedc05840fb876e 0x3402780ab009a 0xedc1ec80fb0eae) (w 0x3ee43685068163 0x1b7a00bc0b1002d 0x41e3cc869f022a 0x35c08181550011))) (q (q (w 0x6ec07684f70356 0xd400a81af08aa 0x15a409d835f06c2 0x2fa06bc06b043a) (w 0x44c23e82d10232 0x11a406b82f7056e 0x154c03580490a82 0x254171813b0162)) (q (w 0x874006804f002e 0x80c33740498156 0x15a454b81070092 0x5c006804f012a) (w 0x1ac46540498162 0x1a2c33783fb017f 0x19c41c080be81af 0xadc06b87e901b6)))))) (q (q (q (q (q (w 0x229414d80fc817f 0x1a2a06bc96707f6 0x2fc4aa80d7037a 0x2a5c171813b0092) (w 0x2c400b804f0ad2 0xadc03582f68093 0x25a44d3868506a6 0x4ec54b81070092)) (q (w 0x5c04a856905c6 0x77c058800d009e 0x55400d40178162 0x5c08b842c8093) (w 0x25609880f8802f 0x57c060816b0eb1 0xf541fc85770832 0x77433340b18aa6))) (q (q (w 0x4ac2f585cd0b8a 0xac5ae85871692 0x25c410a84df08ea 0x18b432b869f155e) (w 0x29205fc57707f2 0x36c4198613088e 0x28541aa81530c0e 0x2fc4b5887b07a2)) (q (w 0x15dc1fc862d0cae 0x25405883b7014b 0x5c1fc80ab009e 0x1a7205fc7570163) (w 0x1e3405f83b703ea 0x1d5200bc0170162 0x252436d40b1866a 0x1dfc02686bb01ae)))) (q (q (q (w 0x83434d404d8276 0x9d43bf80b1009a 0x2ac027800d066a 0x943bd404d802e) (w 0x137c0c3816a8163 0x2c4052815f07f2 0x13c02683f9012a 0x5c04380170156)) (q (w 0xebc3ae8162802f 0x93c01d404d802e 0x13c111809d103a 0x62a01dc017004a) (w 0x9d43bf87550792 0x5c012804d0076 0x1f8c01f85de802f 0x60201dc0270166))) (q (q (w 0x2cd40ec819f09be 0x5ec0ee85f50c0e 0xfe13082ad062a 0x1609280050075) (w 0x272c2928585032d 0x137c1ce8913113e 0x7dc52a830d04c2 0x5c1db87528077)) (q (w 0x5c0e780170346 0x93c3df86d8809b 0x5c026804f0082 0x21e00b87528083) (w 0x21c1e480690d31 0x5e00b804d0082 0x1b82020c94d01a9 0x10600b8041122a))))) (q (q (q (q (w 0x1043c5814b10ad 0x20ec0bb4041802e 0x1a60f986a8809b 0x102043c915002d) (w 0x10600b81e9009a 0x5c02088af0f51 0x24542064041810e 0x1b5a020c0170082)) (q (w 0x253406a804d876e 0x352043c233002e 0x25604387d50d46 0x25404387d50d19) (w 0xecc043c08703be 0x293c424851c812b 0x3c27d828303d2 0x16d411180c702ee))) (q (q (w 0x3e00b80870082 0x3c354820701b5 0x22bc00b400f812a 0x12cc447400f801e) (w 0x3c0b3404188de 0x3c012880d004a 0x3e00780250422 0xedc043c9c3002d)) (q (w 0x69443d860a812b 0x8f44ab84fb0a3a 0x7a442c82ab0506 0x15a40078017129a) (w 0x11dc4e7808c813b 0x20cc0ed895507be 0x165c03180790372 0x255c27d851d09ba)))) (q (q (q (w 0xcf412782530506 0x119442c80710556 0x3c41fd88a503f6 0x25340f48095013a) (w 0xcaa031c569002e 0xfb41b583851272 0x13ec28e84dd0b2e 0x93c129828312ae)) (q (w 0x146442c80710556 0x1e2c34e809d0142 0x25340f4809500c6 0x1a82031c569002e) (w 0x127434f81c5054a 0x6bc26e84ef0a3a 0x25342a9846107da 0x7a4155823d049e))) (q (q (w 0x199c1ae407190b2 0x6840d2863500ae 0x1b7419689bd037e 0x15e42c81e90d3a) (w 0xc6c02b88a500e1 0x3c031842901a6 0x5c4a68095072a 0x13b4329895480c7)) (q (w 0x14741aa81a50216 0x25241b640718a3e 0x259c03884ff0dd2 0x1274156898108e2) (w 0x18c3c986a90f52 0xe5400781e9129a 0x32a031c095002e 0xaac141823d0522))))))))) (q (q (q (q (q (q (q (q (w 0x5a416b816e80e3 0x1a7c34584770132 0xa42528041093a 0xf5c4aa83df002a) (w 0xd42308071089a 0x147426e859707da 0x3d41aa84fb0a12 0xaac12782831052)) (q (w 0xe542cd885912ce 0x7a403180950a9e 0x3c00b8a97129a 0x71407d400f8ad2) (w 0xfbc0d784dd0a3a 0x11844a6835507da 0x216412788290556 0x34c18d855303d2))) (q (q (w 0x5c2cd800f0852 0x3e2b480630922 0x165c01a840501b5 0x13ec284851d09ba) (w 0x2164127856901ea 0x1a740f482ab0506 0x34c18d80568053 0x25400b80290f1a)) (q (w 0x1a2007c00f00c6 0x25400780298f62 0x156c46b8150801f 0x118414184290b56) (w 0xfe40f4854f0556 0x15dc00b85530b7e 0x3e00b8161001e 0x21a01bc22d006d)))) (q (q (q (w 0x275a007c00f075e 0x3e0078017004a 0x24c298805311a1 0x1a5415580db0c76) (w 0x24ca020c2ad04ba 0x170c00b405387fa 0x8c2e9400f801e 0x164c4e78b2315a2)) (q (w 0xd6200bc1e90296 0x5c568802306b6 0x52c2c989cf1646 0x12bc597401783d2) (w 0xbb459e81c50382 0xc5406d82650bea 0x8e0f482ab055a 0x199c2c381910731))) (q (q (w 0x139c292855f16da 0x15e0f48265117e 0x15602a8b3d01b9 0x1074562871f05b5) (w 0x7a40a581490072 0x15c2658623050a 0x2b44429816c8073 0x45402b84cb0072)) (q (w 0x15411381e900aa 0xe60f4811500ae 0x56a02bc0bd0dad 0x3a031c9cd1332) (w 0x10040b840718752 0x15a03cc267138e 0xea434b40578eba 0x3c046c3ad010f))))) (q (q (q (q (w 0x1c43ae86d7022a 0x2561dc869680e3 0x2663b083b70d4d 0xa8404ec7d509ca) (w 0x2841da87528143 0x27605083ab013a 0xa140f280270aa9 0xab44ef88851156)) (q (w 0x9e0fb82611172 0x1a62050c1090ab1 0xd5c41940a59086 0x2c600681988157) (w 0x1ea2006c00d0441 0xcd2059c76d0fa6 0xd143b940bf88e6 0x32e410869a818f))) (q (q (w 0x1d6a01ec03d0f09 0xf0440940dd8782 0xcd404440f58ff6 0x3d404e87fb007a) (w 0x3ee00c875a81f3 0x15dc059876f004d 0x3e43e980f50032 0x3d404440278ff6)) (q (w 0x641e686a08113 0x1f448080888167 0x3d607c8027013a 0x2dc05f82f1057d) (w 0x9843cd810d0c32 0x3d4057836701f2 0x32c04487fb0166 0x204c013809d00fa)))) (q (q (q (w 0x2761e586988113 0x22422d80271001 0x226045868c804f 0x1ed2057c1d70f51) (w 0x2ce26984cf146e 0x1baa05bc02502f9 0x1c43be40bf822a 0x1c437540f58f56)) (q (w 0x1c43ca40f98db6 0x7dc4e941078ef2 0x1dfc03887b48217 0x44e1738792821b) (w 0x9c08ac11501f1 0x1e84038877a822f 0x45e51f8116823f 0x134c2678a370219))) (q (q (w 0xbf40138117822e 0x9c1ca8116824b 0x1dfc02080f8822f 0x28fc11a802703d2) (w 0x9c08b80af024a 0x7a402086e8815f 0x10609280af0f62 0x2be3aa83350ea5)) (q (w 0x9c09480e50efd 0x4b6007805a824b 0x10602081170249 0x27a08bc17f0ea9) (w 0x1d9204fc04112be 0x1aea092c75500e2 0x1fa098c6cb00e2 0xab408c81d511da)))))) (q (q (q (q (q (w 0x9c2a988eb0436 0x49409d804104c2 0x27e04f802701ea 0xfa08cc00f0eed) (w 0xfe020809f12be 0x4a204fc137145d 0xfe01f804112be 0x2a02094c3fd0365)) (q (w 0xec57a88c10a4a 0xee14581f712be 0x17640f784ff01c1 0xec0ba810b019a) (w 0x227c05183890126 0x128c45582850516 0x7dc4758a1b0fc6 0x10401f895f04c2))) (q (q (w 0x1b5c1d786da8077 0x24e01d80410606 0x24c09283bb0231 0x24e053803b004e) (w 0x24c08383030db9 0xec01f8041004e 0x10445780411156 0x3bc3f3403b902a)) (q (w 0x1e1c1df800e807f 0x24e51f81068083 0xec0138a3f0081 0x9c03885668083) (w 0x104053ca3f0147 0x9d2020c0270126 0x1ddc1478263053a 0x9c01287ff001e)))) (q (q (q (w 0x24e4788041072a 0xec06c806f03c1 0x23ac03788ab000a 0x1ba4049803b01b2) (w 0x24c00f84d70aca 0x16013837f0922 0x9c002867b01f1 0x3c1c84005947e)) (q (w 0x146028802700df 0x14413a8a3f00b5 0x28c0138005001e 0xf0c01d4005947e) (w 0x28fc0a340519026 0x140288553009e 0x28fc3c34093804e 0x14028804f0126))) (q (q (w 0xeb401d4005804e 0x1ed406a403b800a 0x3e4013800500e2 0x1c41ca8a3f0eee) (w 0x104013803b000a 0xe42002c005072a 0x29c028800f11ba 0x45a002c027000a)) (q (w 0xf0c1ec802786fe 0xf0c3b0403b875a 0xee01d83c50083 0x10c41a40298052) (w 0x53459d89530456 0x13e0f48055051e 0xa400f80870d35 0x2c7c025403b8076))))) (q (q (q (q (w 0x156086811480a3 0xa400f808780a2 0x46a01dc03b0053 0x254415586bb0516) (w 0x154c54881e9048a 0x24e002801f0d36 0xec1d483ab0ec1 0x4600887608147)) (q (w 0x11c01dc0050076 0x29e1bf87f6808f 0xf41e080190c8d 0x28e01d83bd0146) (w 0x1401781090ea1 0x3341e089c2819b 0x1401780a0819b 0x11c05180cc8143))) (q (q (w 0x48c34d403b8076 0x2360468047800a 0x28e04684330075 0x28c03e83bf06e5) (w 0x1222046c08d072a 0x237404640a3845a 0x3361e18124811b 0x6d206ac08d01ee)) (q (w 0x23406680d5077e 0x7ac34e40418082 0x23435580710d36 0x10412180410d4e) (w 0xad421b83e88083 0x2362ae875d0eae 0xea426e877f0569 0xa6414f808d013e)))) (q (q (q (w 0xec58984fd13e2 0x12a046c005012e 0x3561d4809f8eba 0x3543aa81371459) (w 0x1404b8471011a 0x734020405580aa 0x35605e80f8811b 0x64a02ac0550081)) (q (w 0x6b418a860305da 0x1c0ff836f1682 0x14c06f80210f66 0x9dc03c80db10f6) (w 0xec1bf8053800a 0x156046804100aa 0x21f4046c28d0585 0xec1dd805681c3))) (q (q (w 0x14008804100aa 0x33c44680f880ab 0x2de202bc05503d2 0xdbc5688ac5035a) (w 0xca2077c61f11a2 0x25441a680ef129a 0xec43d82fb0042 0xe6027803881df)) (q (w 0x15402080ef00ad 0x2932008c0050022 0xb8411784890592 0x106002803b0aee) (w 0x1a5a02ac3430021 0x15e00883c1078a 0x74402b88d30081 0x440178109012e))))))) (q (q (q (q (q (q (w 0xbb41564041800a 0xbb449f40578252 0x1a9402b858708ca 0xbec45e8a110516) (w 0x1d5c43881e905aa 0xec1de83c10eba 0x37402a80410022 0x572008c0110032)) (q (w 0x1aaa01dc01b00ca 0x1a9c351800f0112 0x14008815f0083 0x3407f80b080ab) (w 0x1fc05c81a7027e 0x32044c00500be 0x19406280b90282 0x26c044801b0076))) (q (q (w 0x35c35b400d800a 0x1d4c58f828f1096 0xedc3b081250022 0x15404b842d046e) (w 0x1b2a032c005008e 0x492022c0f5008a 0x3040e9824f0222 0x28e44964089800a)) (q (w 0x3162bb855d0fd6 0x10fc06280450eed 0x1d84008875d0112 0x4403285770102) (w 0x11c02a83b7012e 0x3c3b04045800a 0x11c00883b7008a 0x3e2020c0110082)))) (q (q (q (w 0x102022c1e9139a 0x106020804511ba 0x10402ac74d0d4d 0x1d4a020c0410ec2) (w 0x9d419a800d026e 0x57c04b83950022 0x3c1908433000a 0x2374190400d8022)) (q (w 0x10422d85bd001a 0x2da006c011001e 0x3c00686ab0866 0x122006c0410022) (w 0x6c405140498192 0x1404b807f0352 0x4400680c680cb 0x1dbc025400d8082))) (q (q (w 0x106012800f0eee 0x144040c7b50229 0x28e008800f0113 0x106008800d0082) (w 0x2de002822d119d 0x7b40a18a630011 0xa34155822b03aa 0x1409b80970dce)) (q (w 0x33c37340c58082 0x10602080c5018f 0x10422d80d907a9 0x3fa006c011001a) (w 0x74a020c0050432 0x93c05b4037806e 0x3205bc55d0fd6 0x4401b40c5899a))))) (q (q (q (q (w 0x2540654037800a 0x32c1da8553066a 0x342a980c5066a 0x326067868c812b) (w 0x18417980bb05c1 0xa02030c005012e 0x80424482f30362 0x63c0e9822f05c2)) (q (w 0x185206bc005012e 0x154c1da80cb123e 0x34062809507f2 0x63c047810081bb) (w 0x2e40e380b10402 0xec02f807f00ca 0xbc04b80190136 0x1a5c002800d0212))) (q (q (w 0xbc0848037049e 0x270c002800d012e 0xee062809501ba 0x25c0178109006d) (w 0xa345324037800a 0x18436c805f80fe 0x25600280970022 0x34433f806b02b9)) (q (w 0x25421f80d713ea 0x168c3bb88410eea 0x36400c80110ece 0x25c01d83b5097a) (w 0x256002800d005e 0x1b3401e83f9016d 0x28419d85b68137 0x1e1c13a85bb06ce)))) (q (q (q (w 0x25c22d801100b6 0x2c202dc005005e 0x1fc03280b9038e 0x1404b804100c2) (w 0x344263815c8083 0x210402080d7011e 0xbc04a809b00b6 0x36400c8011012e)) (q (w 0x3401d83b5097a 0x442e1405b800a 0xf619a803c80c3 0x1961fc85c709e5) (w 0xed402d8061007a 0x10202dc00d0076 0x10600284bd005e 0x2c17d86c10026))) (q (q (w 0x5cc3b6877d007a 0x6400883b500b6 0x4e01d800d0aa6 0x340098661006d) (w 0x66a006c0131386 0x140e44013800a 0xee00281d2806f 0x4aa02dc0050241)) (q (w 0x141004061800a 0x26e002821c812b 0x182a050c005043d 0x1400340b7800a) (w 0x316002849c800f 0x3aa001c0050005 0x1408740d1800a 0x30600280c081af)))))) (q (q (q (q (q (w 0xba05dc0050175 0x1404b402f800a 0x376002815e812f 0x40a075c0050269) (w 0x1401140ef800a 0x8e01f801a800b 0xe1201fc59b02f1 0x2b740a780ad07ea)) (q (w 0xa3453e8367088a 0x3440540f585f6 0x734006869d072a 0x28e43c540f7801a) (w 0x157401287910032 0x3dc125877904ea 0x3de00680110ed2 0x202c34b40f9875e))) (q (q (w 0x27c00680f9072a 0x1d8204fc0f7075e 0x4418e40f9875e 0x1dfc025804681ff) (w 0x3fe04f80ff004a 0x443a983c70ee5 0x9d401e82b28203 0x4404f803e8207)) (q (w 0x2dbc3ad403f81fe 0x40c01f8019078e 0x3dc00880ff0202 0x27c18e403f813e) (w 0x91c01f40ff8022 0x3fe04f80ff004a 0x40600886d504f9 0x31a061c0c30f05)))) (q (q (q (w 0x3dc1e3803f01fe 0x31c07d8760818f 0x404081855d1472 0x4404f80ff007e) (w 0x27e08c8772807f 0x3c09283b70d55 0x1e42063c0470022 0x31c04c40f7820e)) (q (w 0x28c07c4047808e 0xfc023800d01ee 0x1e0c0078786808f 0xfc00880470133) (w 0x374036805e808f 0x23ba02fc6a70dce 0x1b9c3d6833501ea 0x25c3b0813700be))) (q (q (w 0x4401f809f004a 0x124004406d808e 0x15bc07681ab00ce 0xb041c3801509f2) (w 0x28842458489064e 0x4dc3dd809708de 0x12403687a68093 0x4dc02f800b067e)) (q (w 0xe5401287910ec2 0x25c00680470062 0xc6008803f013e 0x3c35583b30f0d) (w 0x3c040803f0022 0x4401f800d01ee 0x1261d8882a808f 0x12403e8a9f0941))))) (q (q (q (q (w 0x1260178109001a 0x1de202fc00d0ead 0x17c1da804100ba 0x12400680110ed2) (w 0xd22020c03f0062 0x4240178041153e 0x3da018c03f0062 0x1aaa020c69d036a)) (q (w 0x1e42024c6a7001e 0x11a02ec795001e 0xfc02e80f9072a 0xc2023c011001a) (w 0x1bc373805d819e 0x46008803f008e 0x36006805d0db9 0xc400683c71385))) (q (q (w 0x4b4081400d8022 0x3c373401184ea 0xfe1cb87788063 0x1a3458f808b0099) (w 0x1d5a023cb1f0116 0x144023869d076e 0x1360ce80b6808f 0xfe023877f007d)) (q (w 0x79c3cf40479506 0x592028c00d0f3a 0x104401f405d827a 0x2f436f403f808e) (w 0x7c012856a808f 0xebc34d405f885a 0x1a5c033c03f0792 0xfc1d9875480db)))) (q (q (q (w 0x12a033c06700da 0x12e2cd80670166 0x1862e285eb00c1 0x2c0a02fc05f0095) (w 0x49a033c04b0a06 0x7f40cb8af5062e 0x8ac02185050a56 0x2cec1e9814d147a)) (q (w 0x19c4a9830901ca 0x154c025839500a2 0x13c02f4043851e 0xca021c04b0086) (w 0x11e4030852b0002 0x141457780e31316 0x1f1412a8265099e 0x137c4518b67142e))) (q (q (w 0x10c5b7855d0096 0x4ec3ac4001851e 0x12c00087970492 0x34147804316de) (w 0x1a9a000c28f117a 0x12a019c02f01ba 0x10e00086e706f6 0x13e02183bd007d)) (q (w 0xe5401f83c7015d 0x1fbc36f403f8096 0x17e006804b0ed6 0x5140ad850513e5) (w 0x45b7817304aa 0x12c1d1843d0886 0x2dbc3b685150742 0xfc2ae801900be)))))))) (q (q (q (q (q (q (w 0xcc2000c04f0086 0xefc3c4403f801a 0x47c3d0800f09ae 0x1e7436f8001001a) (w 0x10e006869f001a 0x10c0068799008d 0x1e743d0807100a2 0x1aaa021c001001a)) (q (w 0xcc023c69b00e2 0x1aaa019c00101ba 0x12e0008787075a 0x12c03883c30d35) (w 0x29dc00081250097 0x13c00f80a6809f 0x4023404f885a 0x441db8124808f))) (q (q (w 0x13c04f83350092 0xedc3b040518002 0x27c024801100a2 0x2fa008c001009e) (w 0x4014800f0f6a 0x1261b880298022 0x273411f81dd0099 0x1eb437387e90f7e)) (q (w 0xa40088001013e 0xa42d480118092 0x441ca82b3005a 0x1e42008c0290f72) (w 0x443b040498b52 0x30406b40118052 0x12c04f80790262 0x10c02380330022)))) (q (q (q (w 0xa600081250002 0x41c1df83b30131 0xa600080470052 0xa6014876100aa) (w 0x43401480d50021 0x2b447740338002 0x12e17d8ab101b6 0x7404f87ad0dce)) (q (w 0x400880290066 0x740198760803b 0x1841ab85d8803b 0x2cd4371802b032a) (w 0x84c4c18689086a 0x11ac26b84df0d6a 0xeec0204033804a 0x27c0088033009b))) (q (q (w 0x400e8043004a 0x13e26b86d68067 0xcc34b83bf0082 0x400e8025013e) (w 0x14601280528067 0x161c2af897f0811 0x18413288bf0bb2 0xac37184df166a)) (q (w 0x84c4c186b50d12 0x94046846b09be 0x2a2015c0f100a2 0x25b407382fb0646) (w 0x11ac133886f01b6 0xac07086ad0aee 0x4401980250b26 0x1a9a015c01d0086))))) (q (q (q (q (w 0x102019c02b0786 0x27c015801108da 0xf24000801d0066 0xac3b0802b0d4e) (w 0xac1dd80488067 0x1eb4025401d803a 0xcc008801d013e 0xac37380010056)) (q (w 0x162008c02b0ec2 0xedc3b2401d8002 0x22400080470f0e 0xac012801c8057) (w 0x3c066869a803b 0xae000801d00e2 0x3c1e181eb0099 0xce00e802b0002))) (q (q (w 0xae01584d70dae 0x3c01583bf0081 0xcc34b8001003a 0x7e2019c0870057) (w 0xdbc5628ad1035a 0x8416187b3000e 0x3c1bf80db01be 0x8a429680f2800f)) (q (w 0x8404887b315ea 0x1c06d80df10f6 0xac00e80330022 0x4c0ab8036800f) (w 0x1c1b8400f8176 0x12a42a0800e8027 0x4ec1718a230306 0x540aa81e2801f)))) (q (q (q (w 0x3bc27a80090fce 0x298c05b823b0162 0x20dc0ce81d503ba 0x3643d682a7139a) (w 0x4ec171802901e2 0x2842d285970a16 0x1eec2b48509006a 0x1e0c3dc809b001e)) (q (w 0x1b9c14680110f4e 0x18a004c001000e 0x1b9c4d8842f0872 0x9f43d6800912ce) (w 0x1d8400980070022 0x3e407b4009800e 0x400387830012 0xea43f4827c8013))) (q (q (w 0x2436387830022 0x1c3b08029000e 0x118c1aa80fc8013 0x3f2007c3ff01d2) (w 0x3a41ff800f0862 0x1c2d48008801f 0x1d84003802d0027 0xf243c84015800e)) (q (w 0x1d8400386a70026 0xb7c0114021800e 0x1ec1c382f7071a 0x21403a8077007e) (w 0xd8c08280730106 0x7540f6868714c6 0x1eec3b0813b139a 0x1b1c00987910f4e)))))) (q (q (q (q (q (w 0x4400a827d0016 0x1c37380210012 0xee406540078002 0x1a004c0070aa6) (w 0x18c419a400b8fea 0xf2c005800909d6 0x1fe4004c007079a 0x138401e400b800e)) (q (w 0x4fc02e4011800e 0x3bc07580b10036 0x2c2009c09500b6 0x2e403f813f0352) (w 0x254009803b02ba 0x4e017801901a2 0x1ac009808f07d5 0x32c05289f50cde))) (q (q (w 0xf1c1da812f0d3a 0xdfc00c86a10aa6 0x1c00580110aee 0x1a5c00680090d3e) (w 0x13c1a140098012 0x1c1e083bd0eae 0x634069874e8017 0x4604d864b059e)) (q (w 0x1d4c1e383b5039d 0x42005c0070016 0x3400385b30a96 0x243b287631346) (w 0x1c005803d076a 0x12c36b40118002 0xed4009c75b0eba 0x2c00880090032)))) (q (q (q (w 0x12c36d4015800e 0x2c00880150012 0xe14341862e8037 0x6c1b38a110b26) (w 0x44004896707f2 0x56c05a401b8016 0x1184508843105f6 0x1c2a9801b0186)) (q (w 0x544b383f91562 0xfe42e3800b0022 0x1baa00ac0110016 0x643da87ab0096) (w 0x1c00480110016 0x12c36e401b8002 0x6c54f878b0f1a 0x2c0178019025e))) (q (q (w 0x240088007002a 0x2400580190026 0x312003c011000e 0x2600680070b52) (w 0x2e000809d013d 0x1d9400e83c10f75 0x11400340118002 0xf0c34640138002)) (q (w 0x42a9804109ae 0x197c43d8506802b 0x10d433383570c06 0x1d6446d89c5095e) (w 0x10b40f48017002a 0x104009894d003e 0x3400080070aa6 0x1403440138fee))))) (q (q (q (q (w 0x36403880c50126 0x16003800d129a 0x1408380390225 0x160008007129a) (w 0x2ac23240098012 0x441e08008802b 0x3c23040098026 0xc31586b70852)) (q (w 0x1d6c3ae80c50ec6 0xe00680070032 0x260c02b811d0029 0xa1400188db1422) (w 0x1d6c34182ab0516 0x1d643ae87610032 0x4400281e90012 0x340038013018a))) (q (q (w 0x1c00985c28007 0x141df8696800b 0x1400580050776 0x1c0018160800b) (w 0x1d841d380268007 0xc1dd83bd0ec6 0x2e1dd80028013 0xef43b080390249)) (q (w 0x116c004800b0eba 0x1c00080050006 0xdfc001c0070b86 0xc0128044800b) (w 0x43dd80070002 0xa3445e80068003 0x260c08e826c8013 0x52c24d850109fe)))) (q (q (q (w 0xc00384df08d6 0xc2005c4df166a 0x60008009000a 0x31406440058772) (w 0x5840068007072a 0x41d88005000e 0xc0328006800b 0x30c26b86e08013)) (q (w 0x135c36f400f8f16 0x3400287890ef6 0x247c371800a8023 0x154c41081b507f2) (w 0x440028001007a 0x1a8c00540138006 0x14000803d0012 0x1e3400540098006))) (q (q (w 0x401e80130012 0x3c0018011000a 0x400285530032 0x2436180008013) (w 0x133c24d400d801a 0xf4235814b0016 0xc0068001000a 0xf1c3ad4003800e)) (w 0x2400080190006 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h11 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h108 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752868 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1268 121),Z2345,Z3521⟩,⟨Z402,(R Z1550 u96 96),Z2574,Z3908⟩,⟨Z814,(R u37 Z1880 37),(R u56 Z2813 56),Z4004⟩,⟨Z1040,Z2135,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4128⟩⟩,⟨⟨(R u1 Z37 1),(R Z1340 u122 122),Z2373,Z3647⟩,⟨Z472,(R u27 Z1572 27),Z2636,Z3933⟩,⟨Z898,(R u37 Z1908 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4031⟩,⟨(R u21 Z1081 21),(R u108 Z2201 108),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4147⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1456 21),Z2398,Z3754⟩,⟨Z497,Z1750,Z2689,Z3954⟩,⟨Z932,(R u37 Z1969 37),(R u121 Z2943 121),Z4082⟩,⟨(R u21 Z1140 21),(R u108 Z2263 108),Z3317,(R u21 Z1140 21)⟩⟩,⟨⟨Z177,(R u32 Z1513 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3825⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1798,(R u56 Z2765 56),(R Z3974 u79 79)⟩,⟨Z990,Z2050,(R u57 Z3112 57),(R Z4111 u36 36)⟩,⟨Z1194,(R u37 Z2290 37),Z3415,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1305,Z2351,Z3598⟩,⟨(R (R Z429 u11 11) u137 137),(R u32 Z1557 32),(R Z2589 u122 122),Z3917⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2849,Z4014⟩,⟨(R u85 Z1060 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3186,Z4133⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),Z2382,Z3663⟩,⟨Z476,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2643,Z3938⟩,⟨Z903,(R u101 Z1932 101),(R u57 Z2926 57),(R Z4038 u36 36)⟩,⟨(R u85 Z1104 85),(R u108 Z2251 108),Z3259,Z4152⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1482 85),Z2402,Z3765⟩,⟨Z502,Z1755,(R Z2699 u120 120),Z3959⟩,⟨(R u27 Z944 27),(R u101 Z1995 101),(R u121 Z3027 121),Z4090⟩,⟨(R u85 Z1159 85),(R u108 Z2267 108),Z3322,(R u85 Z1159 85)⟩⟩,⟨⟨Z184,Z1517,Z2488,Z3868⟩,⟨(R Z644 u5 5),Z1811,Z2770,(R Z3979 u79 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u57 Z2070 57),(R u121 Z3132 121),Z4115⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u101 Z2322 101),Z3449,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2359,Z3633⟩,⟨Z460,(R u32 Z1561 32),Z2594,Z3922⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R Z2856 u120 120),(R Z4022 u36 36)⟩,⟨(R u85 Z1066 85),(R u108 Z2158 108),(R Z3205 u122 122),Z4138⟩⟩,⟨⟨(R u65 Z67 65),Z1436,Z2387,Z3670⟩,⟨Z480,(R u101 (R u65 Z1698 65) 101),Z2675,Z3943⟩,⟨Z920,(R u101 Z1938 101),(R u121 Z2935 121),Z4042⟩,⟨(R u85 Z1109 85),(R u108 Z2255 108),Z3263,Z4158⟩⟩,⟨⟨Z146,(R u32 Z1501 32),Z2414,Z3774⟩,⟨Z507,Z1763,(R u37 (R u21 Z2719 21) 37),(R Z3963 u79 79)⟩,⟨(R u27 Z956 27),Z2009,(R u121 Z3039 121),Z4102⟩,⟨(R u85 Z1170 85),(R u108 Z2272 108),Z3328,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1525,Z2541,Z3896⟩,⟨Z671,(R u108 Z1852 108),Z2797,Z3992⟩,⟨Z1017,(R u121 Z2093 121),(R u121 Z3144 121),Z4119⟩,⟨Z1220,Z2332,Z3493,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1336 u122 122),Z2369,Z3641⟩,⟨Z466,(R u27 Z1566 27),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3929⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R u56 Z2875 56),Z4026⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R Z3210 u122 122),Z4142⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1445 u91 91) u96 96),Z2391,Z3745⟩,⟨Z488,Z1729,Z2682,Z3950⟩,⟨Z925,Z1958,(R u121 Z2939 121),Z4047⟩,⟨Z1129,(R u108 Z2259 108),Z3302,Z4165⟩⟩,⟨⟨(R Z163 u36 36),Z1507,(R Z2430 u79 79),Z3821⟩,⟨Z565,(R (R Z1787 u33 33) u36 36),(R u101 (R u85 Z2745 85) 101),(R Z3970 u79 79)⟩,⟨Z972,Z2026,(R Z3100 u122 122),(R Z4106 u36 36)⟩,⟨Z1188,(R u37 Z2278 37),Z3355,Z1188⟩⟩,⟨⟨(R Z296 u69 69),Z1543,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3901⟩,⟨(R (R Z693 u16 16) u142 142),(R u37 Z1873 37),(R Z2803 u120 120),Z3997⟩,⟨Z1036,(R u121 Z2106 121),Z3167,Z4124⟩,⟨(R u57 Z1242 57),Z2341,Z3501,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1271 121),Z2346,Z3522⟩,⟨Z404,Z1553,Z2580,Z3909⟩,⟨Z816,(R u37 Z1885 37),(R u56 Z2814 56),Z4007⟩,⟨Z1041,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4130⟩⟩,⟨⟨(R u1 Z38 1),(R u27 Z1352 27),Z2374,Z3649⟩,⟨Z473,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2639,Z3934⟩,⟨Z899,(R u37 Z1910 37),(R u57 Z2923 57),Z4032⟩,⟨(R u21 Z1083 21),(R u108 Z2205 108),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4148⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1461 21),Z2399,Z3755⟩,⟨Z498,Z1751,Z2693,Z3955⟩,⟨Z936,(R u37 Z1970 37),(R u121 Z2944 121),Z4084⟩,⟨(R u21 Z1142 21),(R u108 Z2264 108),Z3318,(R u21 Z1142 21)⟩⟩,⟨⟨Z180,(R u32 Z1514 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3854⟩,⟨(R u108 Z607 108),Z1799,(R u56 Z2766 56),(R Z3975 u79 79)⟩,⟨Z992,Z2055,(R u57 Z3117 57),(R Z4112 u36 36)⟩,⟨(R u32 Z1196 32),(R u101 Z2304 101),Z3417,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2353,Z3602⟩,⟨(R u65 Z446 65),(R u32 (R u27 Z1558 27) 32),(R Z2591 u122 122),Z3918⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z2850,Z4016⟩,⟨(R u85 Z1061 85),(R u108 Z2147 108),Z3188,Z4134⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),Z2383,Z3665⟩,⟨Z477,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2644,Z3939⟩,⟨Z904,(R u101 Z1934 101),(R u57 Z2927 57),Z4039⟩,⟨(R u85 Z1106 85),(R u108 Z2252 108),Z3260,Z4153⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1484 85),Z2406,Z3767⟩,⟨Z503,Z1758,Z2700,Z3960⟩,⟨(R u27 Z945 27),(R u101 Z1996 101),(R u121 Z3028 121),Z4093⟩,⟨(R u85 Z1166 85),(R u108 Z2268 108),Z3323,(R u85 Z1166 85)⟩⟩,⟨⟨Z186,Z1518,(R u57 Z2490 57),Z3871⟩,⟨Z650,Z1813,Z2771,(R Z3980 u79 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u57 Z2074 57),(R u121 Z3137 121),Z4116⟩,⟨(R u56 Z1201 56),Z2325,Z3488,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1316,Z2361,Z3635⟩,⟨Z462,(R u32 Z1562 32),Z2607,Z3923⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),(R u56 Z2862 56),Z4023⟩,⟨(R u85 Z1068 85),(R Z2168 u122 122),(R Z3206 u122 122),Z4139⟩⟩,⟨⟨(R u65 Z68 65),Z1440,Z2388,Z3689⟩,⟨Z481,(R u101 (R u65 Z1703 65) 101),Z2676,Z3944⟩,⟨Z922,(R u101 Z1939 101),(R u121 Z2936 121),Z4043⟩,⟨(R u85 Z1111 85),(R u108 Z2256 108),Z3291,Z4159⟩⟩,⟨⟨Z149,(R u32 Z1503 32),Z2416,Z3816⟩,⟨Z542,Z1765,(R u37 (R u21 Z2720 21) 37),(R Z3964 u79 79)⟩,⟨Z959,Z2011,Z3052,(R Z4103 u36 36)⟩,⟨(R u85 Z1171 85),(R u108 Z2273 108),Z3351,(R u85 Z1171 85)⟩⟩,⟨⟨Z284,Z1532,Z2547,(R Z3897 u79 79)⟩,⟨Z681,(R u108 Z1859 108),Z2798,(R Z3993 u36 36)⟩,⟨Z1019,(R u121 Z2096 121),(R u121 Z3150 121),Z4121⟩,⟨(R (R Z1230 u96 96) u120 120),Z2333,Z3495,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1337 u122 122),Z2370,Z3642⟩,⟨Z469,Z1569,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3930⟩,⟨Z894,Z1905,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4027⟩,⟨(R u21 Z1077 21),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3211,Z4143⟩⟩,⟨⟨Z88,Z1447,Z2392,Z3746⟩,⟨Z491,Z1732,Z2683,Z3951⟩,⟨Z927,(R u37 Z1959 37),(R u121 Z2940 121),Z4048⟩,⟨(R u21 Z1130 21),(R u108 Z2260 108),(R (R Z3314 u96 96) u120 120),Z4166⟩⟩,⟨⟨(R Z164 u36 36),Z1510,Z2435,Z3822⟩,⟨(R (R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44) u140 140),(R (R Z1788 u33 33) u36 36),(R u101 (R u85 Z2746 85) 101),(R Z3971 u79 79)⟩,⟨(R Z983 u91 91),(R u56 Z2031 56),Z3105,(R Z4107 u36 36)⟩,⟨(R u32 Z1190 32),(R u37 Z2281 37),Z3359,(R u32 Z1190 32)⟩⟩,⟨⟨Z336,Z1544,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3905⟩,⟨Z722,(R u37 Z1875 37),Z2806,Z3998⟩,⟨Z1037,(R u121 Z2109 121),Z3168,Z4125⟩,⟨(R u57 Z1245 57),Z2342,Z3505,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1280 121),Z2347,Z3524⟩,⟨Z405,(R u32 (R u27 Z1554 27) 32),Z2586,Z3912⟩,⟨Z818,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2815 56),Z4008⟩,⟨(R u21 Z1044 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190),Z4131⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2375,Z3651⟩,⟨Z474,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2641,Z3935⟩,⟨Z901,(R u37 Z1911 37),(R u57 Z2924 57),Z4033⟩,⟨(R u21 Z1085 21),Z2222,Z3245,Z4149⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1462 21),Z2400,Z3756⟩,⟨Z499,Z1752,(R Z2694 u120 120),Z3956⟩,⟨(R u27 Z941 27),(R u37 Z1972 37),(R (R u121 Z2945 121) u122 122),Z4086⟩,⟨(R u21 Z1144 21),(R u108 Z2265 108),Z3319,(R u21 Z1144 21)⟩⟩,⟨⟨Z181,(R u32 Z1515 32),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3866⟩,⟨Z618,Z1801,(R u56 Z2767 56),(R Z3976 u79 79)⟩,⟨Z1001,Z2064,(R u57 Z3118 57),(R Z4113 u36 36)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u101 Z2307 101),Z3418,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2354,Z3613⟩,⟨Z455,(R u32 (R u27 Z1559 27) 32),(R Z2592 u122 122),(R Z3919 u79 79)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),Z2851,Z4017⟩,⟨(R u85 Z1062 85),Z2152,Z3199,Z4135⟩⟩,⟨⟨(R u65 Z64 65),Z1434,Z2385,Z3666⟩,⟨Z478,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2645,(R Z3940 u79 79)⟩,⟨Z906,(R u101 Z1936 101),(R u57 Z2928 57),Z4040⟩,⟨(R u85 Z1107 85),(R u108 Z2253 108),Z3261,Z4156⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1488 85),Z2408,Z3769⟩,⟨Z504,Z1760,(R u37 (R u21 Z2710 21) 37),(R Z3961 u79 79)⟩,⟨Z946,(R u101 Z1998 101),(R u121 Z3036 121),Z4098⟩,⟨(R u85 Z1167 85),(R u108 Z2269 108),Z3325,(R u85 Z1167 85)⟩⟩,⟨⟨Z187,Z1519,(R Z2511 u33 33),Z3872⟩,⟨Z651,(R u108 Z1846 108),Z2778,Z3982⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2076 57),(R u121 Z3138 121),Z4117⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2329,Z3489,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1328,Z2365,Z3637⟩,⟨Z463,(R u32 Z1563 32),Z2610,Z3927⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u56 Z2863 56),Z4024⟩,⟨(R u85 Z1069 85),Z2170,(R Z3207 u122 122),Z4140⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1441 u91 91) u96 96),Z2389,Z3691⟩,⟨Z483,(R u101 (R u65 Z1704 65) 101),Z2677,Z3948⟩,⟨Z923,(R u101 Z1941 101),(R u121 Z2937 121),Z4044⟩,⟨(R u85 Z1112 85),(R u108 Z2257 108),Z3293,Z4160⟩⟩,⟨⟨Z155,(R u32 Z1504 32),Z2420,Z3817⟩,⟨Z547,Z1782,(R u101 (R u85 Z2736 85) 101),(R Z3968 u79 79)⟩,⟨Z968,(R u56 Z2019 56),(R u108 Z3095 108),(R Z4104 u36 36)⟩,⟨Z1182,(R u108 Z2275 108),Z3352,Z1182⟩⟩,⟨⟨Z287,Z1533,Z2551,Z3899⟩,⟨Z690,(R u108 Z1864 108),Z2799,(R Z3994 u36 36)⟩,⟨Z1029,(R u121 Z2100 121),Z3155,Z4122⟩,⟨Z1235,Z2335,Z3496,Z1235⟩⟩⟩,⟨⟨⟨Z35,(R Z1338 u122 122),Z2371,Z3644⟩,⟨Z470,(R u27 Z1570 27),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3931⟩,⟨Z896,(R u37 Z1906 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4028⟩,⟨(R u21 Z1078 21),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4145⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1449 21),Z2394,Z3749⟩,⟨Z492,(R (R Z1734 u33 33) u36 36),Z2687,Z3952⟩,⟨Z929,(R u37 Z1960 37),(R u121 Z2941 121),Z4049⟩,⟨(R u21 Z1131 21),(R u108 Z2261 108),(R (R Z3315 u96 96) u120 120),Z4167⟩⟩,⟨⟨Z174,(R u32 Z1511 32),Z2437,Z3823⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1796,Z2753,(R Z3972 u79 79)⟩,⟨(R Z988 u91 91),(R Z2033 u36 36),(R u57 Z3106 57),(R Z4108 u36 36)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u37 Z2284 37),Z3380,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1545,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3906 u36 36)⟩,⟨Z723,(R u37 Z1876 37),(R u56 Z2811 56),Z4000⟩,⟨Z1038,Z2112,Z3178,Z4126⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2343,Z3517,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1288,Z2348,Z3525⟩,⟨(R u1 Z414 1),(R u32 Z1556 32),(R Z2588 u122 122),Z3915⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1889 101),Z2832,Z4012⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4132⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),Z2377,Z3661⟩,⟨Z475,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2642,Z3937⟩,⟨Z902,(R u37 Z1913 37),(R u57 Z2925 57),Z4037⟩,⟨(R u85 Z1103 85),(R u108 Z2250 108),Z3258,Z4151⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1475 85),Z2401,Z3757⟩,⟨Z501,Z1754,(R Z2698 u120 120),Z3958⟩,⟨Z943,(R u101 Z1987 101),(R u121 Z3026 121),Z4088⟩,⟨(R u85 Z1156 85),(R u108 Z2266 108),Z3321,(R u85 Z1156 85)⟩⟩,⟨⟨Z183,(R u32 Z1516 32),Z2485,Z3867⟩,⟨(R Z642 u5 5),Z1808,(R u56 Z2768 56),(R Z3978 u79 79)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u57 Z2067 57),Z3129,Z4114⟩,⟨(R u32 Z1199 32),(R u101 Z2313 101),Z3420,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2358,Z3632⟩,⟨Z459,(R u32 (R u27 Z1560 27) 32),(R Z2593 u122 122),Z3921⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R Z2855 u120 120),Z4021⟩,⟨(R u85 Z1065 85),(R u108 Z2156 108),Z3204,Z4136⟩⟩,⟨⟨(R u65 Z65 65),Z1435,Z2386,Z3668⟩,⟨Z479,(R u101 (R u65 Z1692 65) 101),Z2646,Z3942⟩,⟨Z908,(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4041⟩,⟨(R u85 Z1108 85),(R u108 Z2254 108),Z3262,Z4157⟩⟩,⟨⟨Z141,Z1500,Z2411,Z3773⟩,⟨Z505,Z1761,(R u37 (R u21 Z2716 21) 37),(R Z3962 u79 79)⟩,⟨(R u27 Z954 27),(R u101 Z2000 101),(R u121 Z3037 121),Z4100⟩,⟨(R u85 Z1168 85),(R u108 Z2271 108),Z3327,(R u85 Z1168 85)⟩⟩,⟨⟨Z191,Z1520,(R u121 Z2516 121),Z3895⟩,⟨(R (R Z670 u69 69) u79 79),(R u108 Z1849 108),Z2796,Z3984⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u57 Z2080 57),(R u121 Z3143 121),Z4118⟩,⟨Z1214,Z2330,Z3491,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1331,Z2367,Z3639⟩,⟨Z465,(R u27 Z1565 27),Z2613,(R Z3928 u36 36)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1901 101),(R u56 Z2869 56),Z4025⟩,⟨(R u85 Z1073 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3209 u122 122),Z4141⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1443 u91 91) u96 96),Z2390,Z3742⟩,⟨Z484,Z1712,Z2681,(R Z3949 u36 36)⟩,⟨Z924,Z1957,(R u121 Z2938 121),Z4045⟩,⟨Z1128,(R u108 Z2258 108),Z3296,Z4161⟩⟩,⟨⟨Z158,Z1506,Z2425,Z3820⟩,⟨(R (R Z559 u79 79) u91 91),Z1785,(R u101 (R u85 Z2742 85) 101),(R (R Z3969 u36 36) u79 79)⟩,⟨Z969,(R u56 Z2025 56),(R u108 Z3097 108),(R Z4105 u36 36)⟩,⟨(R u32 Z1187 32),Z2276,Z3353,(R u32 Z1187 32)⟩⟩,⟨⟨Z288,Z1536,Z2560,Z3900⟩,⟨(R (R Z692 u16 16) u142 142),Z1867,(R Z2802 u120 120),Z3996⟩,⟨Z1030,(R u121 Z2102 121),Z3158,Z4123⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2340,Z3500,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1339 u122 122),Z2372,Z3645⟩,⟨Z471,(R u27 Z1571 27),Z2630,Z3932⟩,⟨Z897,(R u37 Z1907 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4029⟩,⟨(R u21 Z1080 21),(R u108 Z2198 108),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4146⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1452 21),Z2395,Z3752⟩,⟨Z495,(R (R Z1735 u33 33) u36 36),Z2688,Z3953⟩,⟨Z930,(R u37 Z1961 37),(R u121 Z2942 121),(R Z4080 u36 36)⟩,⟨(R u21 Z1133 21),(R u108 Z2262 108),(R (R Z3316 u96 96) u120 120),(R u21 Z1133 21)⟩⟩,⟨⟨Z175,(R u32 Z1512 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824⟩,⟨(R (R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44) u140 140),Z1797,(R u56 Z2764 56),(R Z3973 u79 79)⟩,⟨Z989,Z2044,(R u57 Z3111 57),(R Z4109 u36 36)⟩,⟨(R u32 Z1193 32),(R u37 Z2287 37),Z3412,(R u32 Z1193 32)⟩⟩,⟨⟨Z372,Z1546,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3907⟩,⟨(R (R (R Z745 u11 11) u16 16) u143 143),(R u37 Z1879 37),(R u56 Z2812 56),Z4002⟩,⟨Z1039,Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4127⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2344,Z3519,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
