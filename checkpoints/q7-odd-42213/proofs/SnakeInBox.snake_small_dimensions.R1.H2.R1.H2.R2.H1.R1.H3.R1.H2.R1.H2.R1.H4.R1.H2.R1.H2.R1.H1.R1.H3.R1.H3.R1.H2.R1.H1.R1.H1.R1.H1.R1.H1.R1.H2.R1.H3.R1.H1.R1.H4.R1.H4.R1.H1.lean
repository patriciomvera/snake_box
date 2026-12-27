import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s2596661 : Store4 := (node (node (node (node (node (lf 57349) (lf 175926021685296) (lf 3187075) (lf 57349)) (node (lf 46730922074117) (lf 5839151123) (lf 3195211) (lf 46730922074117)) (node (lf 29140078370853) (lf 1576312652513886286) (lf 1474612) (lf 29140078370853)) (node (lf 7583703087) (lf 131407143362735) (lf 7583703087) (lf 7583703087))) (node (node (lf 13221666949) (lf 127007486173319) (lf 3408135) (lf 13221666949)) (node (lf 1677910023) (lf 1761367) (lf 3277149) (lf 1677910023)) (node (lf 6912598055) (lf 15906414757) (lf 131955757547606) (lf 6912598055)) (node (lf 102266662445202) (lf 811091) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 22541666164743) (lf 7315497029) (lf 3424553) (lf 22541666164743)) (node (lf 10268893321) (lf 15101272217) (lf 3309935) (lf 10268893321)) (node (lf 11342766245) (lf 1044962122311188646) (lf 11342766245) (lf 11342766245)) (node (lf 170428463366166) (lf 16980599003) (lf 170428463366166) (lf 170428463366166))) (node (node (lf 7674566190327676371080) (lf 16040714383) (lf 3408183) (lf 7674566190327676371080)) (node (lf 87971266216078) (lf 68725718556749) (lf 83572547584016) (lf 87971266216078)) (node (lf 15906218149) (lf 16175177901) (lf 15906218149) (lf 15906218149)) (node (lf 8389107757) (lf 17248936127) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 9798992004) (lf 1613893) (lf 3260675) (lf 9798992004)) (node (lf 10182981059645083369476) (lf 14698602707) (lf 3342667) (lf 10182981059645083369476)) (node (lf 12148088997) (lf 53332690051105) (lf 1736788) (lf 12148088997)) (node (lf 7583703081) (lf 13577312605488510992432) (lf 7583703081) (lf 7583703081))) (node (node (lf 4764803079) (lf 647245) (lf 3211535) (lf 4764803079)) (node (lf 5838659591) (lf 1540278906820018198) (lf 3375457) (lf 5838659591)) (node (lf 127004935774343) (lf 129757540286628) (lf 127004935774343) (lf 127004935774343)) (node (lf 1387141674136125460) (lf 2056403) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 9740061023700435124228) (lf 14832738501) (lf 3195179) (lf 9740061023700435124228)) (node (lf 1532059) (lf 6376087635) (lf 3539313) (lf 1532059)) (node (lf 1433773) (lf 15638257833) (lf 1433773) (lf 1433773)) (node (lf 12080971928) (lf 16846119099) (lf 12080971928) (lf 12080971928))) (node (node (lf 1543675923) (lf 62128917192721) (lf 3408193) (lf 1543675923)) (node (lf 1318945) (lf 14832853205) (lf 116557896908816) (lf 1318945)) (node (lf 1433647) (lf 1135039063399170220) (lf 1433647) (lf 1433647)) (node (lf 16980091067) (lf 17181917374) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 4630683653) (lf 14295801989) (lf 3350935) (lf 4630683653)) (node (lf 10268876933) (lf 1531274456545771588) (lf 3424597) (lf 10268876933)) (node (lf 810742502202318980) (lf 1585320401323032608) (lf 1966192) (lf 810742502202318980)) (node (lf 132503030833297) (lf 141303419363565) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 13355786375) (lf 1794253) (lf 3408153) (lf 13355786375)) (node (lf 14429642899) (lf 118761685926038) (lf 3490145) (lf 14429642899)) (node (lf 26940786663461) (lf 13208364209916567371814) (lf 26940786663461) (lf 26940786663461)) (node (lf 12148170917) (lf 137454121795762) (lf 12148170917) (lf 12148170917))) (node (node (lf 9731940485) (lf 15906480269) (lf 3211569) (lf 9731940485)) (node (lf 14832377997) (lf 1126020867820241050) (lf 3219847) (lf 14832377997)) (node (lf 3288703013) (lf 1908905) (lf 3288703013) (lf 3288703013)) (node (lf 12550824091) (lf 1711436586065559612) (lf 12550824091) (lf 12550824091))) (node (node (lf 12013756563) (lf 132506252353741) (lf 3547567) (lf 12013756563)) (node (lf 6509830161) (lf 15101305037) (lf 1245208) (lf 6509830161)) (node (lf 11879702695) (lf 1648378493358686254) (lf 11879702695) (lf 11879702695)) (node (lf 16980091053) (lf 17249050865) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 13221568645) (lf 56630151012359) (lf 3514795) (lf 13221568645)) (node (lf 117110136283269) (lf 990910679573217476) (lf 3359063) (lf 117110136283269)) (node (lf 2751782919) (lf 1153045214430691488) (lf 126458065109076) (lf 2751782919)) (node (lf 483379) (lf 9445818463007429755056) (lf 483379) (lf 483379))) (node (node (lf 13355901063) (lf 5436448837) (lf 3522841) (lf 13355901063)) (node (lf 1261021641035644936) (lf 15101272279) (lf 3457383) (lf 1261021641035644936)) (node (lf 10920688686960707141640) (lf 127008828350631) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 846776247694688404) (lf 2056315) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 13892722831) (lf 14027448519) (lf 3473717) (lf 13892722831)) (node (lf 990895282450497676) (lf 68725718605909) (lf 3441021) (lf 990895282450497676)) (node (lf 12685025453) (lf 68727060930605) (lf 12685025453) (lf 12685025453)) (node (lf 8389107771) (lf 1153060609606910140) (lf 8389107771) (lf 8389107771))) (node (node (lf 29138736029715) (lf 5839167571) (lf 3342661) (lf 29138736029715)) (node (lf 10805780625) (lf 16980353229) (lf 1376296) (lf 10805780625)) (node (lf 16040452263) (lf 16175194319) (lf 16040452263) (lf 16040452263)) (node (lf 516143) (lf 17249050865) (lf 516143) (lf 516143))))) (node (node (node (node (lf 141838207991812) (lf 175926021685280) (lf 3195139) (lf 141838207991812)) (node (lf 46732801155093) (lf 14430150867) (lf 3244363) (lf 46732801155093)) (node (lf 29139809902597) (lf 1576312102422495310) (lf 117659824472116) (lf 29139809902597)) (node (lf 3288703017) (lf 1080995317645164718) (lf 3288703017) (lf 3288703017))) (node (node (lf 13221798021) (lf 127008023044231) (lf 3178761) (lf 13221798021)) (node (lf 47830433718279) (lf 52232641372183) (lf 3211615) (lf 47830433718279)) (node (lf 6912532487) (lf 129757943185604) (lf 138552827412566) (lf 6912532487)) (node (lf 1482805) (lf 811059) (lf 1482805) (lf 1482805))) (node (node (lf 22541666164741) (lf 7315628109) (lf 3457321) (lf 22541666164741)) (node (lf 10805780629) (lf 1008925627905638552) (lf 3375473) (lf 10805780629)) (node (lf 11879653543) (lf 62129454243881) (lf 11879653543) (lf 11879653543)) (node (lf 1482921) (lf 16980598971) (lf 1482921) (lf 1482921))) (node (node (lf 7674638247921714299016) (lf 1712209) (lf 3506487) (lf 7674638247921714299016)) (node (lf 104464343318678) (lf 12839492374438441861196) (lf 92368640737296) (lf 104464343318678)) (node (lf 15906349229) (lf 16980484301) (lf 15906349229) (lf 15906349229)) (node (lf 68723570810925) (lf 16846282943) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 1409359877) (lf 178125984538628) (lf 3293443) (lf 1409359877)) (node (lf 12147925139) (lf 14430134419) (lf 3244369) (lf 12147925139)) (node (lf 11342749829) (lf 1585320401457348688) (lf 1753174) (lf 11342749829)) (node (lf 7583703057) (lf 13577312605488510795824) (lf 7583703057) (lf 7583703057))) (node (node (lf 4765048839) (lf 745549) (lf 3178773) (lf 4765048839)) (node (lf 10268893331) (lf 1540282755446259734) (lf 3408225) (lf 10268893331)) (node (lf 127005338427527) (lf 129757942939812) (lf 127005338427527) (lf 127005338427527)) (node (lf 1387137825643986964) (lf 1859795) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 84122371432581) (lf 15906480325) (lf 3244331) (lf 84122371432581)) (node (lf 1794203) (lf 14832853203) (lf 3252619) (lf 1794203)) (node (lf 1532077) (lf 16175145191) (lf 1532077) (lf 1532077)) (node (lf 1531963) (lf 2072701) (lf 1531963) (lf 1531963))) (node (node (lf 10134659219) (lf 12396644407632502292496) (lf 3440961) (lf 10134659219)) (node (lf 2214797329) (lf 16980353243) (lf 117657408552976) (lf 2214797329)) (node (lf 4228259887) (lf 1957999) (lf 4228259887) (lf 4228259887)) (node (lf 12685058221) (lf 17181819070) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 4630814725) (lf 116561924366468) (lf 3416479) (lf 4630814725)) (node (lf 14295441557) (lf 1531274456545771540) (lf 3473749) (lf 14295441557)) (node (lf 1368103) (lf 123709890961617) (lf 2064508) (lf 1368103)) (node (lf 132503030800529) (lf 9445818464107210014896) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 11208351879) (lf 1794255) (lf 3424537) (lf 11208351879)) (node (lf 14429642887) (lf 118761685827734) (lf 3514795) (lf 14429642887)) (node (lf 22542605918217) (lf 13208337187768711561254) (lf 22542605918217) (lf 22542605918217)) (node (lf 12148170901) (lf 17248887001) (lf 12148170901) (lf 12148170901))) (node (node (lf 13758505101) (lf 1695823) (lf 3375413) (lf 13758505101)) (node (lf 14832607393) (lf 1810525) (lf 3375485) (lf 14832607393)) (node (lf 4094042157) (lf 16175145129) (lf 4094042157) (lf 4094042157)) (node (lf 16845856923) (lf 1711436585126035516) (lf 16845856923) (lf 16845856923))) (node (node (lf 14161240211) (lf 123709085556881) (lf 3178821) (lf 14161240211)) (node (lf 1319065) (lf 16980386013) (lf 116558433779736) (lf 1319065)) (node (lf 12819243183) (lf 16175194343) (lf 12819243183) (lf 12819243183)) (node (lf 1135011022429913260) (lf 17249050849) (lf 1135011022429913260) (lf 1135011022429913260)))) (node (node (node (lf 11074117765) (lf 56630687883271) (lf 3547567) (lf 11074117765)) (node (lf 1237015) (lf 990910679573217428) (lf 3473751) (lf 1237015)) (node (lf 6912548903) (lf 1153045214430625952) (lf 131955623329876) (lf 6912548903)) (node (lf 417811) (lf 1007715) (lf 417811) (lf 417811))) (node (node (lf 13356032135) (lf 6241787981) (lf 3227941) (lf 13356032135)) (node (lf 1261025489527685128) (lf 14564384921) (lf 3539303) (lf 1261025489527685128)) (node (lf 10920940892388331929636) (lf 131407143297191) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 170428463464486) (lf 8389615707) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 927837190414786694) (lf 16040730831) (lf 3506485) (lf 927837190414786694)) (node (lf 990895282853150860) (lf 53332555767885) (lf 3506557) (lf 990895282853150860)) (node (lf 15906250925) (lf 1639371844329504812) (lf 15906250925) (lf 15906250925)) (node (lf 68723570860085) (lf 1153060609606779068) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 46730922074131) (lf 6107603027) (lf 3227975) (lf 46730922074131)) (node (lf 15100813465) (lf 9298167940976811344076) (lf 116559507521576) (lf 15100813465)) (node (lf 16040583343) (lf 16175194287) (lf 16040583343) (lf 16040583343)) (node (lf 1564859) (lf 17249050849) (lf 1564859) (lf 1564859))))) (node (node (node (node (lf 1106053) (lf 175926021586976) (lf 3227907) (lf 1106053)) (node (lf 46732801122309) (lf 14698586323) (lf 3260747) (lf 46732801122309)) (node (lf 1315075283132653572) (lf 1843297) (lf 123157382692916) (lf 1315075283132653572)) (node (lf 7583703085) (lf 1974385) (lf 7583703085) (lf 7583703085))) (node (node (lf 1105927) (lf 117661570228358) (lf 3211529) (lf 1105927)) (node (lf 5838675991) (lf 1540282755446358086) (lf 3318163) (lf 5838675991)) (node (lf 10847144907794660253702) (lf 129757943185572) (lf 131956428636256) (lf 10847144907794660253702)) (node (lf 29140480991253) (lf 679987) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 22541666230281) (lf 14027432133) (lf 3522857) (lf 22541666230281)) (node (lf 7969714099905612644488) (lf 1794139) (lf 3457393) (lf 7969714099905612644488)) (node (lf 11342766217) (lf 16175145191) (lf 11342766217) (lf 11342766217)) (node (lf 1482905) (lf 2056411) (lf 1482905) (lf 1482905))) (node (node (lf 7674638256168252850312) (lf 62128917192783) (lf 3522871) (lf 7674638256168252850312)) (node (lf 104464343318670) (lf 139103322218715) (lf 98965710602256) (lf 104464343318670)) (node (lf 15906218125) (lf 16980484269) (lf 15906218125) (lf 15906218125)) (node (lf 12685107381) (lf 17181917422) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 4630585349) (lf 14295867589) (lf 3318163) (lf 4630585349)) (node (lf 14295408787) (lf 981902380739747986) (lf 3375445) (lf 14295408787)) (node (lf 12148121765) (lf 1585320401457348640) (lf 1835104) (lf 12148121765)) (node (lf 91882494582086001678942224) (lf 13577312605488242360368) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 79187223900077411688054791) (lf 181425459019852) (lf 3277077) (lf 79187223900077411688054791)) (node (lf 10268893319) (lf 118211661586583) (lf 3440993) (lf 10268893319)) (node (lf 95668787273862) (lf 1892455) (lf 95668787273862) (lf 95668787273862)) (node (lf 1387141674136010772) (lf 1859763) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 756688309476966532) (lf 13758931085) (lf 3309867) (lf 756688309476966532)) (node (lf 12550627475) (lf 16846135515) (lf 3449251) (lf 12550627475)) (node (lf 12483674284) (lf 15638257833) (lf 12483674284) (lf 12483674284)) (node (lf 12819341499) (lf 1711436586065690716) (lf 12819341499) (lf 12819341499))) (node (node (lf 10403094675) (lf 123709085573265) (lf 3506497) (lf 10403094675)) (node (lf 53328528744465) (lf 15101305045) (lf 123154966773776) (lf 53328528744465)) (node (lf 4228243495) (lf 62129856897103) (lf 4228243495) (lf 4228243495)) (node (lf 139100905971885) (lf 16779165886) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 78582687194285503361908741) (lf 1630279) (lf 3449251) (lf 78582687194285503361908741)) (node (lf 14295408773) (lf 1531270608053633044) (lf 3490133) (lf 14295408773)) (node (lf 3154452519) (lf 123709622460577) (lf 117661971955796) (lf 3154452519)) (node (lf 434227) (lf 8892402629997261095088) (lf 434227) (lf 434227))) (node (node (lf 13355835527) (lf 14631420108) (lf 3473689) (lf 13355835527)) (node (lf 1253401) (lf 14564384981) (lf 3539297) (lf 1253401)) (node (lf 26940786663433) (lf 13208364209916567142438) (lf 26940786663433) (lf 26940786663433)) (node (lf 12685058213) (lf 2105561) (lf 12685058213) (lf 12685058213))) (node (node (lf 1216014783430656015) (lf 6375989319) (lf 3391797) (lf 1216014783430656015)) (node (lf 990879889287708812) (lf 53332555817045) (lf 3391869) (lf 990879889287708812)) (node (lf 7315267629) (lf 1941613) (lf 7315267629) (lf 7315267629)) (node (lf 9224227824150620029082) (lf 139105067180253) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 7748434236364146507923) (lf 132505178579089) (lf 3195205) (lf 7748434236364146507923)) (node (lf 1319057) (lf 14832804045) (lf 123155503644696) (lf 1319057)) (node (lf 12819226791) (lf 132507192058063) (lf 12819226791) (lf 12819226791)) (node (lf 1564735) (lf 2105585) (lf 1564735) (lf 1564735)))) (node (node (node (lf 13221601413) (lf 1468229558850871302) (lf 3358983) (lf 13221601413)) (node (lf 1677910035) (lf 972894631594852500) (lf 3490135) (lf 1677910035)) (node (lf 56627600613383) (lf 1153045214162190496) (lf 138552693194836) (lf 56627600613383)) (node (lf 12550840499) (lf 1007699) (lf 12550840499) (lf 12550840499))) (node (node (lf 1122313) (lf 7315529805) (lf 3309863) (lf 1122313)) (node (lf 1261025489527668744) (lf 15101272277) (lf 3309933) (lf 1261025489527668744)) (node (lf 10920940888539839889416) (lf 1071984270166999238) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 170428463464470) (lf 8389615675) (lf 170428463464470) (lf 170428463464470))) (node (node (lf 44532435656713) (lf 16040714439) (lf 3522869) (lf 44532435656713)) (node (lf 10805797015) (lf 68725987057749) (lf 3539325) (lf 10805797015)) (node (lf 12684992677) (lf 16980517101) (lf 12684992677) (lf 12684992677)) (node (lf 4094074925) (lf 1153060608667254972) (lf 4094074925) (lf 4094074925))) (node (node (lf 46732801122323) (lf 5704933395) (lf 3293511) (lf 46732801122323)) (node (lf 15100813457) (lf 53332690034775) (lf 117659019165736) (lf 15100813457)) (node (lf 16040452239) (lf 16040911055) (lf 16040452239) (lf 16040452239)) (node (lf 1564847) (lf 17248952545) (lf 1564847) (lf 1564847))))) (node (node (node (node (lf 1204359) (lf 175925887369248) (lf 3252619) (lf 1204359)) (node (lf 10182981044251920580612) (lf 14295916691) (lf 3293515) (lf 10182981044251920580612)) (node (lf 11611218085) (lf 53332690051153) (lf 138550545711156) (lf 11611218085)) (node (lf 3288670225) (lf 62129722695729) (lf 3288670225) (lf 3288670225))) (node (node (lf 2617319431) (lf 126457663250566) (lf 3293453) (lf 2617319431)) (node (lf 5838659603) (lf 1540282755446358038) (lf 3342687) (lf 5838659603)) (node (lf 127005338443943) (lf 127558517031076) (lf 138553498501216) (lf 127005338443943)) (node (lf 1387141674136125476) (lf 2056419) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 9739988966106397196292) (lf 15906513101) (lf 3162411) (lf 9739988966106397196292)) (node (lf 1269907) (lf 6376104027) (lf 3482023) (lf 1269907)) (node (lf 163831125229612) (lf 1908967) (lf 163831125229612) (lf 163831125229612)) (node (lf 1384601) (lf 2056379) (lf 1384601) (lf 1384601))) (node (node (lf 7674638256168252833928) (lf 62128917192781) (lf 3375425) (lf 7674638256168252833928)) (node (lf 104464343285902) (lf 15101305051) (lf 1179664) (lf 104464343285902)) (node (lf 8707709976289488437388) (lf 15906480301) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 139100906021045) (lf 140754267521214) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 2483200005) (lf 13758931077) (lf 3326211) (lf 2483200005)) (node (lf 117110136283283) (lf 1744981) (lf 3391829) (lf 117110136283283)) (node (lf 12148056197) (lf 1585320401457250336) (lf 1884262) (lf 12148056197)) (node (lf 132503030833321) (lf 13577312604388730732592) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 11208302727) (lf 1695949) (lf 3375385) (lf 11208302727)) (node (lf 14429659287) (lf 118761685926086) (lf 3473761) (lf 14429659287)) (node (lf 1384489) (lf 13208364209916567371846) (lf 1384489) (lf 1384489)) (node (lf 12685058227) (lf 1728691) (lf 12685058227) (lf 12685058227))) (node (node (lf 1207006484530069517) (lf 15906611405) (lf 3326251) (lf 1207006484530069517)) (node (lf 14832607387) (lf 14698569883) (lf 3187075) (lf 14832607387)) (node (lf 1417261) (lf 1974505) (lf 1417261) (lf 1417261)) (node (lf 12685107355) (lf 1711436586065690684) (lf 12685107355) (lf 12685107355))) (node (node (lf 12013723795) (lf 132505178595473) (lf 3522881) (lf 12013723795)) (node (lf 6509830169) (lf 139103322218701) (lf 98966247473176) (lf 6509830169)) (node (lf 4228243471) (lf 62129856897071) (lf 4228243471) (lf 4228243471)) (node (lf 16980091061) (lf 2105597) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 11074084997) (lf 56630687948871) (lf 3457285) (lf 11074084997)) (node (lf 14295670933) (lf 1531274456545656852) (lf 3539285) (lf 14295670933)) (node (lf 56628003282983) (lf 1153045214430691536) (lf 123159530176596) (lf 56628003282983)) (node (lf 3959857203) (lf 9445818464106941382832) (lf 3959857203) (lf 3959857203))) (node (node (lf 11208417415) (lf 1679437) (lf 3490073) (lf 11208417415)) (node (lf 1261025489527685140) (lf 119311441764505) (lf 3359079) (lf 1261025489527685140)) (node (lf 57727112241161) (lf 128108608413863) (lf 57727112241161) (lf 57727112241161)) (node (lf 12148056213) (lf 17181769944) (lf 12148056213) (lf 12148056213))) (node (node (lf 9731956871) (lf 6375989263) (lf 3424565) (lf 9731956871)) (node (lf 990895282853200020) (lf 68725987057755) (lf 3416479) (lf 990895282853200020)) (node (lf 7315234853) (lf 68727060930637) (lf 7315234853) (lf 7315234853)) (node (lf 1548349) (lf 1153060609606910172) (lf 1548349) (lf 1548349))) (node (node (lf 1220629) (lf 1080987069898670284) (lf 3293509) (lf 1220629)) (node (lf 1843361) (lf 16980353237) (lf 138548666662936) (lf 1843361)) (node (lf 11745419407) (lf 132507192058031) (lf 11745419407) (lf 11745419407)) (node (lf 516155) (lf 2105569) (lf 516155) (lf 516155)))) (node (node (node (lf 11074183301) (lf 127008023109831) (lf 3383707) (lf 11074183301)) (node (lf 47830433718291) (lf 990910679573102740) (lf 3539287) (lf 47830433718291)) (node (lf 3154436103) (lf 1892579) (lf 123159664394326) (lf 3154436103)) (node (lf 12148170899) (lf 1007667) (lf 12148170899) (lf 12148170899))) (node (node (lf 13745036271623) (lf 6241755205) (lf 3408169) (lf 13745036271623)) (node (lf 10268893333) (lf 14564368537) (lf 3285391) (lf 10268893333)) (node (lf 10920940892388331929608) (lf 1071984270166999206) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 170427658059798) (lf 2072827) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 44533509398537) (lf 13893165199) (lf 3359031) (lf 44533509398537)) (node (lf 855771900466610318) (lf 68725987057741) (lf 3383707) (lf 855771900466610318)) (node (lf 11611185293) (lf 16175177933) (lf 11611185293) (lf 11611185293)) (node (lf 8389107765) (lf 17249034479) (lf 8389107765) (lf 8389107765))) (node (node (lf 29138736029701) (lf 6107619411) (lf 3162443) (lf 29138736029701)) (node (lf 1351717) (lf 53332690001999) (lf 123156577386536) (lf 1351717)) (node (lf 3288719401) (lf 16040911023) (lf 3288719401) (lf 3288719401)) (node (lf 4228358177) (lf 3162371) (lf 4228358177) (lf 4228358177))))))
set_option maxRecDepth 65536 in
private def p2596661 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9610b82ff0549 0x10cc294c4cd0959 0x14b613c82a68a57 0x10bc20f84990555) (w 0x20c0d4452f8176 0x137c24c4531832a 0x14d626f845e8a67 0x135c26a4537885e)) (q (w 0xf3429dc4ab0a73 0x10402180028a7b 0x16e0be805a8a7f 0xf922a0c0a5016d) (w 0x14cc21745438752 0x151e1d282a68a8b 0xa6c010808d0011 0x9e414945498532))) (q (q (w 0x153605782b08a97 0x2ae05580ad0011 0x153e27882bf0a11 0x154627882c10a19) (w 0x12022a9c4d708d1 0xefc1ed448189a2 0x155e26f84a88aab 0x126a2acc3ef076d)) (q (w 0x123a24dc4b9098e 0x156e25584b989ae 0x12c22abc5570931 0x1334248455d8966) (w 0x158626d83d08abf 0x119a2b1c3bf07b1 0x159e0dd85658a6a 0x121a0d5c1950355)))) (q (q (q (w 0x51c116844d094a 0x15ae04780088ad3 0x113e0a38411089d 0x8d22b6c0f30189) (w 0x15c6174856f85ea 0x12522b9c4d708a9 0x137c25b45758966 0x1b603680de896f)) (q (w 0xc7206fc44d028d 0x159410140fb81f6 0x8400f83268aef 0x15262b885488af3) (w 0x222b5c0990ad5 0x2fc061857900da 0x71c096817502ee 0x6241fa852080db))) (q (q (w 0xd5419240c3840e 0x39a2bcc0ff0ae3 0x3c427580650182 0x84414e40c181d2) (w 0xa0c05880090132 0x15341d483ec89d7 0x91412383228af7 0x154c26a427784ee)) (q (w 0x15f620d84dc8aa7 0xec11282830a91 0x15fe07f83248a93 0x15f6232857d079d) (w 0x10122c0c3bf07c9 0xc22585838996 0x161e10483228b0b 0x5841b4458986aa))))) (q (q (q (q (w 0x3622c5c323064e 0x7b40a640cd819a 0x160c24140d983ce 0xc2a0f3c22d0006) (w 0x7b61ab82df0a7a 0xc8a185c195034d 0x32c168453d86aa 0x16361b183248b07)) (q (w 0x5322c7c1950375 0x103a0f4c1e903e2 0xec09641f18822 0xd542c38290881f) (w 0x13541e883d3073a 0x12cc24e4411891e 0x82a2c8c4630b0f 0x11fc2c9c40108e6))) (q (q (w 0x14f41e6447f845a 0x165e16183b68b2b 0xf4229dc53b0621 0x5d41f5459989a6) (w 0x167601d812d0b37 0x124420a84d90799 0x168615a83b68b3f 0x13542b8c571079d)) (q (w 0x77c10184690826 0x50407785a38a02 0x7d40ba812d0386 0xec1f283eb0772) (w 0x169619b833b0672 0x50e0b881430259 0x5322d2c5a509e1 0x154c1e745a7878e)))) (q (q (q (w 0x6fa2d4c1df040e 0x65415585ab8b22 0xd641e745ad814a 0x11542bf81a68b5f) (w 0x81c1aa84690826 0x10e22bfc1df0b52 0x157c26c44398836 0xd5410483cd052e)) (q (w 0xa4a2afc325064e 0x136424a83d1073a 0x115c22d84150832 0xb740ef853108af) (w 0x101400144958106 0x3fc2af45a9880e 0x115c0d481ad073e 0xa4a2afc2dd03be))) (q (q (w 0x13641d284150922 0x124622b83d10352 0x13661e68589052d 0x20c19c83370abd) (w 0x77c248455f89e2 0x16c61cf81be8b13 0x16222d9c0230221 0x14a422045898106)) (q (w 0x106c22244418622 0x119620d8464888b 0x11720d5c0830355 0x16140a3445d8836) (w 0x9a422081388a53 0x14442738189008a 0x18c27c844181de 0x5342c2c17702e2)))))) (q (q (q (q (q (w 0x9341d883c707ea 0x134145819f048a 0x42408680090426 0xc8c192802301fe) (w 0x1612084c03b0226 0xda40a68251048e 0xec408983f5078e 0x24026828b033e)) (q (w 0xec07f810d021e 0xfd41b442458796 0xc9c125812d0292 0xec08481c3048a) (w 0x115c0d441098796 0x77c0418245873e 0xb7428082478b12 0x13c419c83370212))) (q (q (w 0x4262d282dd051e 0x8b222bc44b028d 0x7940a644838906 0x154c1e941e583d6) (w 0xa441ce83d08b0b 0x16d6209848f09aa 0x12bc262c4c70989 0x160a2dbc311071e)) (q (w 0xd9c1924583878a 0xf1c0a08235029a 0x5d41f2812d078a 0x144a1e3c03b07d6) (w 0x135c21845b987de 0x8c10944d788aa 0x144c2dc85808b77 0x3d403345b98676)))) (q (q (q (w 0x42608485b88b7b 0x11bc1c7841b0991 0x13600b804c8837 0x139a038c0710341) (w 0x11ac10244c984d2 0x17061b283248b7f 0x4b22e1c4b90861 0xffc00145c58386)) (q (w 0x14cc22944018802 0x110e26384428b8f 0x164c1ff4435886a 0x16ac15443ff8006) (w 0x2942e4c1950b27 0x17361dc83ec8b97 0x11a420984d507a2 0x170c05b45cf840e))) (q (q (w 0xe7c2ca45d18526 0x118c14881bf0412 0x107c20c848d09a6 0x2941548499093a) (w 0xce419b811304f2 0x140a20cc21505ba 0x144c20c855f0386 0x14fa24ec4f10212)) (q (w 0x165605b80bd013a 0x104c24784d509b1 0x101c20285950862 0x7840ec81470896) (w 0xfd429081890b9e 0x5d42e680ef05ba 0x127409684fd02d2 0xce419d83370076))))) (q (q (q (q (w 0x42428985a50832 0x824148449d89e2 0x8f4116853d04f6 0x8f42d883cc847b) (w 0xb4186831104ae 0x105420e845f095a 0x2ec2178433083e 0x121c29f80030142)) (q (w 0x1134203840d080a 0x7840ec81470896 0xb7424784d50822 0x28405d423d81de) (w 0x101429f800304af 0x7640a3844b080e 0x10c423480c303c2 0x13f4077823d0826))) (q (q (w 0x2042e28169024e 0x157c281849d00f6 0xec08982150832 0x4242788339066e) (w 0x10ca061c5130b4a 0x5a62358127899a 0xf9a061c3ef0185 0x30c2cb423d877e)) (q (w 0xcdc182828f0212 0xfbc19d85808187 0x101615a85488213 0x101e15483a5037d) (w 0xa6c06980cf01c9 0x34e0e184f8819f 0xea41f583b5019d 0x84419340cf8676)))) (q (q (q (w 0xa1c206c00901cb 0x6bc0da80cf0762 0x5dc2b58339066e 0x1032067c03b02ea) (w 0x126420341af833e 0x13ac158440788be 0x103601d82b50506 0x104619d83b507d5)) (q (w 0xa1c0dc80230011 0x15ac14d829f075e 0x33c0ba803b0822 0x6be0d881ae882b) (w 0x110403280d100c5 0xa1c14e8321072a 0x3fc026810f0012 0xb4c20881af0372))) (q (q (w 0xcec19b8113082a 0x70c2b584f10672 0x5c40ba817701a6 0x10341128259019e) (w 0x5a405d404d8076 0x4b2067c20700c7 0x13601d81c3009a 0x134061c0c30a11)) (q (w 0xf3c2bc81a6809b 0x163a068c45309a6 0xec11240d38aee 0x6a41cf83d082d3) (w 0x5c6209845509aa 0x34a0b4c40502d1 0x107c06840d383be 0x77c0ca80a5080e))))))) (q (q (q (q (q (q (w 0x7d41f683b90a16 0xcdc089821501a6 0x13c407783390676 0x144c0618169043e) (w 0x155c18740c38212 0x84414f40d18556 0x134061850081a7 0x30e0258060809b)) (q (w 0x39a084c3ef0b01 0x71c096416981e6 0x74c0e883b0835f 0xc8604d85c883a7) (w 0xc0c11684810945 0x14602880c28607 0x6ba061c1cf03e5 0x7ce01d81cf82ea))) (q (q (w 0x97c0f9832101cd 0xec10a8113044a 0x7ce074850b04f2 0x2405580c701c1) (w 0x14612c825f00a2 0x142055c1f30099 0x13401d822501f2 0x12cc236820681c3)) (q (w 0x62c13483110962 0x16e40ef82dd09ce 0x61c10341f38a22 0x2ac07081f2830f) (w 0x164415440ab87ea 0x3c402884e881c3 0x6242bf822501d2 0xec0ca851b09f6)))) (q (q (q (w 0x137c169859880a3 0x26c05f84070536 0xea41dc805102d2 0x4b40bb817507da) (w 0x85408981c7076a 0xcec19c83370076 0x77c05583f5009a 0x3042e740518b72)) (q (w 0x89414d825905a6 0x5dc0ba83ed0752 0x1b427e812d0312 0x148415f81c70286) (w 0xcdc01d80510a2a 0xfd4026833b0672 0x1462dc81df0156 0x71c09681750af5))) (q (q (w 0xcec028803b0576 0x7142804051809a 0x146028804d00db 0x136026803b035d) (w 0x132055c2bf076d 0x13619d80510b36 0x14601d81cf07d5 0x101c26f84d30ae1)) (q (w 0x147c28280a503be 0x162427240bf89ea 0xc6c03282d309d2 0x3062d180e901d6) (w 0x13bc0ef857d0b1d 0x7d419283550182 0x89412c825f07d6 0xedc10a80bf057a))))) (q (q (q (q (w 0x172c13c851c817f 0x149c2838523057a 0xefc1db80bf09ee 0xec10a81130772) (w 0x8142b281c0817f 0x50405f83e48183 0x50c2ce81c3028a 0xcec19b8339009a)) (q (w 0x87c1e340bf8076 0xcec19c8337017e 0x722028c33b00a2 0x50605a80bf8346) (w 0xa720a2c24b0649 0xfdc28641758506 0xd02028c04d00a2 0x5320bbc347063e))) (q (q (w 0x11427341af86fe 0x7ce2688474839f 0x97e08982150681 0xf62064c0c903a9) (w 0xc41a041d586ba 0xc862cf8290853b 0x11ba0f8c1f10005 0xdec2d3433788e2)) (q (w 0xfa219cc3eb07d2 0xe7c1dc81bd03ea 0xe561ab847e8677 0x169c0a681fb07d1) (w 0x16e130805a878f 0xa038c1d100e1 0x100c00141d18816 0xe20480028807)))) (q (q (q (w 0xb200ac4170029 0x111c0a3402d8842 0x51e2248146880b 0x8b2203c4850459) (w 0x12241164409890e 0x562638014845b 0x1012205c4b3086d 0x13442014405899e)) (q (w 0x51e26881468807 0x11ea206c4cb0875 0x12fc00144118996 0x101e25f84068007) (w 0x11da209c4a5084d 0x129423e4415894a 0x74625281d0882f 0x11a2204c4a50811))) (q (q (w 0x11940de441982e2 0x9f413d81e6883b 0x2f42e18296883f 0x91612284908843) (w 0x45e08b811d0a51 0x16a208ec3bf07d1 0x99c1164427813a 0x674064443384ca)) (q (w 0x10de0c482068193 0x67c14580b100e9 0x6f203ac08b018e 0x10ee04e808b8336) (w 0xf6a220c2d50521 0xc21643c38786 0x10b608d83328007 0x6fa223c24f07b5)))))) (q (q (q (q (q (w 0x99c18844498232 0x109e05084268897 0xf42226c2dd0621 0x54c1e94455877a) (w 0x117e0ec845482a7 0x2f2001c0030111 0x6ea044c0430102 0x10412b446f83ea)) (q (w 0x54e0aa815284af 0x37a0aac3f10aa9 0xa42238c17f0306 0x119425d447584f6) (w 0x11ee0fe833888ef 0xa6a220c27b0881 0x158a23ec283056a 0x10d405d448187de))) (q (q (w 0xb741864435827e 0x119c29a81bc890b 0xd642c28206890f 0x5e4096448983c2) (w 0x16fa096c341067a 0x46c060448f824e 0xc342ad82928923 0x12760bd83828933)) (q (w 0x22223c4470901 0x7f41f3428b8516 0xfd41db43e786f6 0x82c20a84bc8903) (w 0x4840dd435b86b6 0x48c0df412183f2 0x37c22b81d1084e 0xcf4028833e882b)))) (q (q (q (w 0xf3e0ef83ce80a3 0xa72213c28d0761 0x155c153402f805e 0x14ec1e9429d861a) (w 0xd8408683248947 0xcf4026833e894b 0x12b60fe83e8809b 0x12c61a3831f0645)) (q (w 0xf4c259c20906aa 0x13225ec5390b6a 0xcca026c347063e 0x9fc14e449b8936) (w 0x81a25fc2d705fa 0xa4a0a9c1e102a6 0xaa2164c2c70592 0xc7c1d844c7814a))) (q (q (w 0x13360ca81a88997 0xa6614c80210535 0xc62267c0ef016d 0xdec1f544d187ee) (w 0xa0c15b854c89ab 0x5860b08110856f 0x127a1bcc37907d5 0xefc256441d883a)) (q (w 0xad415843fb87f6 0x13661f7811c895b 0x77c26fc4870405 0x13a61fb83b689cb) (w 0xeda275c34b076d 0xe415844ef868e 0xa0c15a84fb855e 0x140e0ef853089fb))))) (q (q (q (q (w 0x141615c83fd076d 0x142283c3f709dd 0x12741f44515874e 0xea427d449d87ca) (w 0x1486143829a8a3f 0xb42291c16506d1 0x96c1f542d1878a 0x14f61a883b68a77)) (q (w 0xc7229fc1e10b5d 0x3dc268431d81ee 0x1526262838a89a3 0x14e13a805300cd) (w 0xac2033c227055d 0x58419142758512 0x57c0884161864e 0x155e0ef820282bf))) (q (q (w 0x3222a3c547037d 0x88c14540c983f6 0x14a2145c2b30562 0x4840df81f700d2) (w 0xb1c116455b8376 0xaf41db42438486 0x158e16e85b48abf 0xf5c0b181cd0299)) (q (w 0x2b42b6456587b6 0xca61b383288ad7 0x103405484490209 0x41606f845703a2) (w 0xe0a0abc15707a5 0x69a0bec17d04c2 0x14e42b981e302ae 0x9862d582a682af)))) (q (q (q (w 0x141a1c1c10d0b81 0x92c109440d8572 0x152e16e854a8adb 0x8922b8c35f0425) (w 0xdcc028457984ba 0x112e16d844a8af7 0x16821a5c34b0af5 0x16ea2bdc3f5069e)) (q (w 0xf74192832305f2 0x148a17cc1d5074e 0xa0c256425184a2 0x111e1df8446895b) (w 0x111a244c1850911 0x73c278444787de 0x6460c883988a47 0xbe61fc835d05f1))) (q (q (w 0xfe629a85330a8d 0x151605b85450a59 0xa4204fc09f054d 0x7c41ff822d05b2) (w 0x29c0cd81be8a8f 0x15f61ef83b08337 0x9c613882f10635 0x492243c4870401)) (q (w 0x108a092c1d1087a 0x1262024c0490802 0x151216ac2fd05aa 0x7dc2384423814a) (w 0xcc221ec203040e 0xcc625b81bf0746 0x58c06d449988ca 0x88c1a0416382ca)))))))) (q (q (q (q (q (q (q (w 0xbf424141298252 0x2940de416585fe 0xc41124545832a 0x15fe1a2833e8063) (w 0x161624184110439 0x19e27e828300cd 0xfe22c4c3590ad1 0x8410943f9814a)) (q (w 0x6fc1d284c68b23 0xc942d983228b2b 0xe401a81688b2f 0xdc0198168806b) (w 0xe60fc85688067 0xf320b4c0ef0409 0x15a22ccc3bb05b2 0x15dc2a2436f86de))) (q (q (w 0x105603c84148aef 0x16a22cdc1990375 0x80222bc4570232 0xb5c219459d8312) (w 0x155a187c30d061e 0x1284171455781de 0xb8e12a823f080e 0x29401480270b29)) (q (w 0x128605485a8880f 0x8042c78131034d 0x4c619b846508ba 0x163e02080a30171) (w 0x874014802b027d 0x4fe16384748053 0x2e412a800d08fd 0x8fc29682c90552)))) (q (q (q (w 0x87613c8293052a 0xb1e1bf81fd0479 0xd141b9831f0679 0x6e00d815e88eb) (w 0x57e18f83730afd 0x22a19ac11b0669 0xd94088408b814e 0x15fe0fc80de86e7)) (q (w 0xc06114822b0601 0xf4a26ac1fd09a9 0xe7c0d3459583be 0xc062538300873f) (w 0x15521cfc39f07a1 0x2ea1f9c3f303d2 0x3641ed403f807e 0x1ec04081f0894f))) (q (q (w 0x5342d380c88aab 0xa542e185408193 0x126c263459f84f2 0x16862c3821c8937) (w 0x118423184b90816 0xc94010856c8b47 0xf405c4021864e 0x101e20380ba807b)) (q (w 0xbfc132821701a1 0x169616e85d08adb 0x8d22c4c3570b11 0x162a178c2e705e2) (w 0x11ec1e345a98426 0x16ae0e1850088f7 0xd2a2d7c19d0299 0x5f41f6434b863e))))) (q (q (q (q (w 0x15d410e417d81ce 0x114c22d85330816 0x16c60528531043b 0x6fa2d9c28d0995) (w 0x71c27845b98226 0xb6c009847e8b77 0x8742e882ff0356 0xc42009c59f05aa)) (q (w 0x16c2076c0ed04d2 0x16ac10ec08303be 0x14f2134c5130b76 0xa8414781c70586) (w 0x86c10b81e685ab 0xb6e20e852c83cf 0x1076091821b0b25 0x14a60fb81f90a51))) (q (q (w 0xfca29ec1f70afd 0x117429842f385e6 0x14b416d81ff093e 0x2940ca80830846) (w 0x4e077801285b7 0xbca1f9c3ef04d1 0x71c27a82f387f6 0xfec18282d487f7)) (q (w 0x109a16ac26907e6 0xf1a038c071018e 0xefc0f483d906ca 0x20c13c8012818f) (w 0x131a009c0a505b6 0xa5414982c905c6 0x118423184b90b0e 0x4c08e81f50a8a)))) (q (q (q (w 0x9e416a808305b6 0xfcc13483cb0b56 0x9a6054841c8027 0x4b216ac2590635) (w 0x46413042db8af2 0xdcc19342e38152 0xdc1a043658646 0xbae17583da806f)) (q (w 0xbe20fdc1fb0299 0x7f406342f9869e 0x2ea063c3ef09b2 0x1416d41fd8082) (w 0xf66109836486e7 0x69a1b7c36d06dd 0xb3c14643f38202 0xad4033407380e6))) (q (q (w 0x3260f280c880cf 0x1c20f2c41f0a8d 0x9241eb40718196 0x92623b83328197) (w 0x164a09dc3430275 0xb3e052849b0746 0x142025c04b0189 0xcce18f834706fa)) (q (w 0x14d42998127080d 0x5321ebc46708d6 0x5321e1c0d90786 0x42c072417382e6) (w 0x54410340e5863e 0x8d2085c1dd035a 0x28c0fe41ad841a 0x416080810483bb)))))) (q (q (q (q (q (w 0x8d2080c1010271 0x65408241fd85d6 0x4261be8108820b 0x4240f4844703f9) (w 0x4261f783bf058e 0x1a4200842b010d 0x6240c584e280d3 0x15e02b8060810f)) (q (w 0x1202030c0a90891 0x135c26640a9869e 0xa141d8418b816e 0x6fc1d0824883fb) (w 0x16e41a042498b26 0xb3c1d28248858f 0xd0c2874249814a 0x13540fd42cf8a22))) (q (q (w 0x61429e41fb86f2 0x1282175c2070406 0xa8c16340a7814e 0x1e40f842a3842a) (w 0xa142c142c780fe 0x28c10d82aa8683 0x27e140809e8687 0x115a1d0c3470679)) (q (w 0x103c19e4115822a 0x15d42d043fb867e 0x3414b44018816 0x12d421c8081017a) (w 0xd02006c4ab0972 0x2c05b434185d2 0x86c124400b8176 0x2c0f842498246)))) (q (q (q (w 0x11ac29a81270876 0x14f4243400b88ce 0xe8618f83a0880f 0x57e23a803b02bd) (w 0x8b20f1c1e307e5 0xd1c19343f385ae 0xef41dd8588881f 0x8060ef8200877b)) (q (w 0xa4a0b0c34f02c1 0x171c263441d84fa 0xb5616a82248847 0xf42213c2b9055d) (w 0x78429e442b85b2 0x11260ca84e48877 0x115e03d808103a1 0x7f223bc39d0551))) (q (q (w 0x14f410241fd878a 0x22c2a28002890f 0x9e421185308117 0xf4c2a984368847) (w 0x61e07881868937 0xe7e2b98539073d 0x2ea250c2df0621 0x1336052830b09ae)) (q (w 0xd7e1a7835f0645 0x4ea26ac0ff0615 0x624100413b8312 0x135e12e82b28403) (w 0xaba01bc0370259 0x9542c244d9843e 0xd5c0b2826a89c7 0x122c1b88389071a))))) (q (q (q (q (w 0xa420b84110982 0xaa408d813504aa 0x27c140819b02da 0x10405280030116) (w 0xfc0c640298086 0x51c0e884510146 0x81c101816b01be 0x35406180da807f)) (q (w 0x27e18f840e8117 0xa6a051c2e90535 0x142047c287011e 0x5fc0b440c3863e) (w 0xfe412f82aa81ab 0x2209ac0a50a66 0x2ce14580b30162 0x51e26e849909a5))) (q (q (w 0xb52039c07303a5 0xc7c1d0833f0076 0xec0a14165868e 0xac20a1c33d067e) (w 0x1bc1d8416d80d6 0x5b414d82cd0516 0x892037c31f0506 0x9d20afc47502be)) (q (w 0x150c157416d815e 0x12720bfc25b04b2 0x63627783b7069e 0x15a20b6c2bb02d9) (w 0x4423f41d3854a 0x32e12580ca8023 0x4a618f83490251 0x13f4256806b0011)))) (q (q (q (w 0x80e1e2849c80d7 0xfa42b2817b0b01 0x1ac23e417b877e 0x95614182b50532) (w 0x7600e824d0425 0x5ce0e6815902e5 0xa54149823f07fd 0x8fe0db8020839b)) (q (w 0xca2031c063086d 0x7f411a424d821a 0x6b419141fd86fa 0x30e1a380c284b3) (w 0x9e405280e10381 0x3961a480e481c3 0x36a12dc3f509d5 0x6e00d808b02ba))) (q (q (w 0x36e12881630115 0x4614880110525 0x2f405d80a10aa9 0xbb415e84d0817b) (w 0x9b4139823482bb 0x97e046852082c7 0x138a135c34f0a09 0xa9c17082d90236)) (q (w 0xa4c03081bf098e 0x10bc25c85350a66 0x65405282790862 0x5dc287426d8106) (w 0x131c089811b042a 0x9e429a8533037e 0x66a089c0a5032a 0x6ac0e681330b46))))))) (q (q (q (q (q (q (w 0x10c0898453091a 0x20c136858f0172 0x31c28980a504f2 0x131c27182a68227) (w 0xdfc0644133814a 0x14f40a783f707d6 0x2e60fa80b908ae 0xfa418d83c502c5)) (q (w 0x2e429180fd07ee 0x127c21c81130a02 0xb8416c850d0266 0x144c13c82d305ba) (w 0x7d405280b5018e 0x7fc2b040b98a1e 0x115c14985d10aea 0xdfc2d3814f0a7a))) (q (q (w 0xfdc1f583e90676 0x294063851304f2 0x6f403080b903ea 0x2940df811b0a1e) (w 0x1444244811481fb 0x169412d808100f6 0x143416181f701de 0x9e4150828f01fa)) (q (w 0x143c05a80c70a26 0x1840df811b0172 0x13e205cc0a5037a 0x16aa009c0b90026) (w 0x812009c013032a 0x115c238843d0876 0x10e419b81dd0a82 0x147c11384268173)))) (q (q (q (w 0xae4277818d0752 0x37416840fd87ee 0x5fc11a82750512 0x3761fb82b9062e) (w 0xc7207ec22f01f9 0xae4173823502fe 0x37418c411387ee 0x3f41fb82b90226)) (q (w 0x3f615e84e881bb 0x10d2089c37f0b4d 0x16a20bfc04501d6 0x894096418d800a) (w 0x6f61e283e88357 0xc9400e81070115 0x36e18f80db0962 0x12820e6c0b50585))) (q (q (w 0xbfc17e822d0866 0x3bc2264227861e 0x7640cc84de84db 0x157400582268333) (w 0x5a4060846d023e 0x2e07780a50302 0x1202060c0a507ad 0x93c17d411f857a)) (q (w 0xa2419383230036 0xbc096401b8756 0x9e414840318062 0xccc0af418185ba) (w 0x6461b0819082bf 0x12a00ec01d02cd 0x8cc101404b8122 0xc7c1a284a482cf))))) (q (q (q (q (w 0x8ce16e82928407 0xda2120c24106b5 0xc7c04f8325041a 0xffa139c111068e) (w 0x774044844b00f6 0x49c2ae854b0522 0x11a4235846d0972 0xe5a0eec2dd04f2)) (q (w 0xa1e18a81438286 0x84c192810f0b2d 0x894117858b06d2 0xcfc19e81490256) (w 0x8d2095c31f07f6 0xb2c2654149841e 0x784227420f8792 0xa260f88226844b))) (q (q (w 0xa4e0ca81df0351 0x58610981610b51 0xfb214ac53d09bd 0x89c01f42998a2a) (w 0x69c1038151089e 0x15cc205855d08ce 0x3bc23084630a6a 0xfe0ef807f00f2)) (q (w 0x113c1e7824307a1 0xbfc29c853308ee 0x14bc218842f02a2 0xac05d84cd019e) (w 0xfc0df8125004e 0x77c2bb81f903ee 0x1e40ca80ef014a 0xcb4097851300fe)))) (q (q (q (w 0xdf414c40278212 0xfe08485128057 0xfa067c3410469 0x133c21885730526) (w 0x2a013c0a5004e 0x3bc113844f03f2 0x4960fb81988017 0x82013c0270b55)) (q (w 0x8606d83c7020e 0x5ea06dc0c70a25 0xae4268415187de 0x50c189816482f7) (w 0x50e2778347063e 0x13ba0b2c2c10a0d 0xcc0bb41998aa2 0xc7c0d58033806a))) (q (q (w 0x7d415d83b30056 0xae2dd84f10332 0x2b4049807101c5 0xc601881ab0ad6) (w 0x39c002804b00b5 0x3cc01880af0166 0xd1c19980c307be 0x1b4018c1a3063e)) (q (w 0x16ec0fa81990056 0xf84018402b89e2 0x71428084ef0186 0x6ac125818c8063) (w 0x57c199809f064a 0x69c07f831f068e 0x149201ac195018e 0x15cc23482010696)))))) (q (q (q (q (q (w 0x31c28984ff006a 0x77c036403580da 0xafc0638513006a 0xac27880310576) (w 0x654098402b8b76 0x13c40b2802a8063 0xd60a581a08057 0x84a025c5bb017d)) (q (w 0x27c1928367019e 0xdf41bf80c9021a 0xc7c2dd82db000a 0x1404015804d068e) (w 0xa14051404b8096 0x9cc01a81fc80b7 0x84c0e280ab0722 0xc7c2dd809f064a))) (q (q (w 0x1c015804d068e 0x6840fe8160806b 0xf2c2dd814b021a 0xac0268347063e) (w 0x7140884071800e 0x16ec01a80710147 0x16bc2be40358796 0x16ec051407186fe)) (q (w 0x132c1f180328147 0x4340d08259051a 0xc7c051814b06ce 0x1c015804d068e) (w 0x27a019c231045e 0xd401980a3828a 0xc7c02585bb05b6 0xdcc015804d068e)))) (q (q (q (w 0x16ec18f8347009a 0xb6c02840338056 0xc40308528806b 0x1352025c19508ca) (w 0xd5423483250ae6 0x21c264838b040e 0xcc15d80b2810f 0x6400b809e8157)) (q (w 0x2bc0558091018a 0x72407480330576 0x71427840918b76 0xd1c00d40918122) (w 0x9140a4807701e6 0x146c15982dd043e 0x77c15b854d0166 0xac1e583050a02))) (q (q (w 0xcc057816d0576 0x1314043401b8b76 0x69c062845901f2 0x27c07f801f002e) (w 0xd1c026814906d6 0x15341d582b3043e 0x5b415d802b0b76 0x77c0ca8033015e)) (q (w 0x71400d80ab0a02 0x5e1a584f10122 0xd1c00dc5590a25 0x6a00fc0170576) (w 0xd9200dc347002e 0xfbc0e283d90196 0xd42898005077e 0xc7c1a3801b057e))))) (q (q (q (q (w 0x6e00f80170b76 0x111c0ce820f0469 0xe0c06c84a7029a 0xefc1f7837f0392) (w 0xc7c1a3804d0666 0xac2dd801b09ee 0x14cc0994017802e 0x126c140846705be)) (q (w 0x7841ac81f1086e 0x12fc092800b044e 0x10402180a501de 0xa409b819a8037) (w 0x14cc26284cf0006 0x12bc2328439088a 0x11400d84b50952 0xe05280430082))) (q (q (w 0x10e40f084b50015 0x49400180bb00c6 0x264069400381de 0x15a005c08f0012) (w 0x6cc2be401b805e 0x7e18f83b70536 0xa614f81b7013d 0xebc014820d03f9)) (q (w 0xd1c18f83a1003e 0xa140d680288057 0xa6005802b0442 0xc7c1a3801f067d) (w 0x2c015803b0052 0xccc0d6400b8a02 0x96c18f83470b16 0x2c17b82e905ea)))) (q (q (q (w 0x4ac1b985a88017 0xbfc01c401f863e 0xa742448205046e 0x7c25f81dd024a) (w 0xb740c480a504f2 0x1444285850901de 0x13e400b85130a1a 0x14040e1800b068e)) (q (w 0xd1c27483470ab2 0xae01b82b28053 0x9440ad80190b79 0x67c192809f0012) (w 0xab4038857d021a 0x66111831f00a2 0xa2c0878149013d 0x9b2017c33304ea))) (q (q (w 0x73c26480bb0a56 0xac017809b0032 0xccc286827701de 0x1424289831f07ee) (w 0x70c00b84f90a22 0x14041a3800b076e 0x96c1a385590052 0x3dc17880d68017)) (q (w 0xdd41bb814d00e6 0x2d4161823f0406 0xc7c1a3800b002e 0xa1c0a140198a02) (w 0xa61fe8347063e 0x6d41928571013d 0xa416d8019000a 0xd1c18f85010386))))))))) (q (q (q (q (q (q (q (w 0x2c00b80b50586 0xd1c18f80a28033 0x6c408984ca8053 0x8c41468029021a) (w 0x70c16d8007003e 0xf7200fc347063e 0x16341b182ef036a 0xe041e082348057)) (q (w 0x16ca017c3c307b6 0x6d401782e507aa 0x84c04f84b10362 0x1400f83830056) (w 0xd1c18f82db000e 0x31c09540058386 0x14040e183b5000a 0x5c05a82c3068e))) (q (q (w 0x1432002c0190016 0x16002800b0572 0x2c00282bd0a19 0x1e1a58510800b) (w 0x1418281cd0015 0x13e200cc0170542 0xcb400c828f0006 0x5c0528005000e)) (q (w 0xad428540038b56 0x95c044841e8033 0x5a423581270022 0x4607784090a7a) (w 0x99c1ab8549095d 0xcdc0b4401f8896 0x1024008853d092e 0x3bc0c48489003e)))) (q (q (q (w 0xdac00b800709f2 0x4600285ab009a 0x7cc1c3820b0641 0x3fc2148139027a) (w 0x8d40b7802900aa 0x70410a825d005a 0x2840208119025a 0xd1c18f80250002)) (q (w 0x8ac2d584f9009a 0x441dd827b058a 0x12ac076843f08c2 0x60028007002e) (w 0xb0c11180750011 0x1ec04081e4803f 0x7e406a40298466 0x274267402b81be))) (q (q (w 0xbe01581d1005b 0x52019c1cb035d 0x104c027802f0086 0x3fc11580ed0056) (w 0x434019802b08ae 0xd6425883250412 0x15d426d859906aa 0x12ac00080290926)) (q (w 0x1c28084690862 0x1341a3831f002e 0x8ac2d584f9000a 0x1662000c01104f6) (w 0x12e429c84410966 0x600280110002 0x2d4012801f0259 0x7e42b34011860a))))) (q (q (q (q (w 0x5608a80df0056 0x5340bc801f02ed 0x4422b80150396 0xa5c1d2827d0102) (w 0x824011810d0522 0xd541ac84b1064a 0x641828501016a 0x1341a3831f002e)) (q (w 0xc2d584b909f2 0x460058005000e 0x94412780cd0011 0x9340a68025021e) (w 0xffc04f84b10b16 0x1ec040820906fe 0xe74119829100ee 0x12f40eb8011079a))) (q (q (w 0x140400b84b90a72 0xc7c00383cb070a 0x8a4002804d068e 0x12ac13640118002) (w 0x5c00082650022 0x1422000c005000e 0xb7400040078032 0x140058003000e)) (q (w 0x5c0a0800181b6 0x14d415181348007 0x654211853108a6 0x424a8016800b) (w 0x15bc12f4007807e 0x39426c800900de 0x142409482b50506 0x68c05a81c9000e)))) (q (q (q (w 0x1432003c0170002 0x1e2858007081a 0x4a005c34d01f9 0x142404185410a6e) (w 0x1c00b80010016 0x4609780028017 0x13e400580270a19 0x2e00b80070022)) (q (w 0x82008c01701de 0x68c1fb855f05e2 0xd1c18f81090002 0x6c00440138666) (w 0xd9c17a808b011a 0xd0412c823504a2 0x145c13b84ed01ca 0xccc1bf80030026))) (q (q (w 0x77c07580050186 0x68c008831f068e 0x3a41c281090002 0x144c00b80070016) (w 0x116c28140038212 0x157c28d80830802 0x441a5852507ee 0x5c00380a5068e)) (q (w 0x6000803f0006 0xe241c7823b06dd 0x1608d813a8007 0x22003c00102cd) (w 0x25c28040098422 0x4600080668017 0xe940cb816b03a5 0x42c16b8557040e)))))) (q (q (q (q (q (w 0x5c4299846d0352 0x10c4217840b0ae6 0xa7a009c0ef03be 0x91200ac2f5041a) (w 0x254035401783be 0x4c16f81708033 0xd5c25140138862 0x2c4004401b84ce)) (q (w 0x7e1fa83788013 0x1402010c1eb0a01 0x43428040238372 0x9e0f78500804b) (w 0x1402014c0c90a01 0x106421b402f894a 0xd60ec82248067 0x9c200dc2df0035))) (q (q (w 0x15d414b403781ee 0x8f40b983928073 0xfe1bd81e88077 0x7541a7835d0076) (w 0x2940c54043877e 0xd84012832a808b 0x13e0128022809b 0xbe2028c2f702a1)) (q (w 0x1dc0114027804e 0x17402f82068047 0x15e1dd842a80ab 0x116a02ec12f017d) (w 0xcac29882090072 0x17e0c080da8073 0x1a2031c35109f1 0x3bc2764067801e)))) (q (q (q (w 0x3c427a406989c2 0xfdc003406b81d6 0x1a60358068800f 0xea035c0010939) (w 0x40c082403b87e2 0x1c60ca840680df 0x13e2039c1c709f1 0x63c27c407586a6)) (q (w 0x21e0c984f880ef 0x13e2045c10709f1 0x77c009408d8b56 0x113411c81e68027) (w 0x127c25a805f098e 0x2e403d8081092e 0x12fc13c81250b4a 0x74202fc0ef014a))) (q (q (w 0x2f2047c457083a 0x1652048c1f9091e 0x135c1f2409585ba 0x5d2035c0af00d6) (w 0xa0c27d80190012 0x29c0384009895a 0xd5c00cc4830812 0x77c1e883d30776)) (q (w 0x140fb806e80e3 0x110c0dd819b0242 0x65422984590a6a 0x11bc1f640058236) (w 0xcd4216836b0746 0x1be08d8535096e 0x166a04bc1890921 0x2660c184710a7a))))) (q (q (q (q (w 0x8d204ec219065d 0xdb404e405980b2 0xd5c1ca839b07fe 0x158c02b83d307a2) (w 0x1ba02bc53905ba 0xac415983a9042a 0x3a40fa817c80df 0x13a04ec4370b3a)) (q (w 0x90404a40218042 0x6540f1404f82ae 0x27e0ed8454812b 0xb60e884570059) (w 0xc2050c099090d 0x164032403183be 0x8d202cc0f500a6 0x21c029805904de))) (q (q (w 0x16603984f080a7 0x14a032c2d302a1 0xb4c12a405381ea 0x6140078414810f) (w 0x484185829303ee 0x119422e8557040e 0x28e0ca81df066e 0x144c04382dd0a11)) (q (w 0x74195406580ca 0x7603b83610116 0x143203bc2bb0151 0xb4c0bd406580ca) (w 0x91c293406580ca 0x29e24a8512810f 0x13d428b80c7010d 0x142406380a6810f)))) (q (q (q (w 0xae404382b509e2 0xeda043c065056a 0x21c055c3ef00c6 0x4412983bc815b) (w 0x13740fc859507a2 0x26c0ca80a309be 0x3bc000850f095a 0x144c28881df09e2)) (q (w 0x91c28440118156 0x2ac28980110163 0x46278808700ca 0x27c0d28117037d) (w 0x1fc29a8539073e 0xcc233846900f2 0x3bc0ef8489086e 0x428784ad0136))) (q (q (w 0x2c4289851109e2 0x13c400880c70a26 0x18c274401180ca 0x26e04380088067) (w 0x18c27482470a2d 0x18c01984f480c7 0x19405685130136 0x4602e8011010e)) (q (w 0x77c289403380e6 0x119c035809d07de 0x2bc2a6806f0752 0x428782cf0576) (w 0x4600880330a22 0xd8404581d70071 0x7623d8083003a 0xea019c0a70a11))))))) (q (q (q (q (q (q (w 0x15ec17c835d007e 0x1742bd803300ea 0xfd400e40338022 0x1741358517069e) (w 0x4403280330af6 0x46008807709e2 0x81a009c013016d 0x3bc009401d8836)) (q (w 0xce19b80548027 0xa5201cc3f10239 0x254149830b00ce 0x11a429a857300c2) (w 0x77c0ca843d08ce 0x14e402785b48077 0xb7400b808503be 0x13e0288512807f))) (q (q (w 0xb1a028c0110a15 0x77c02282eb0182 0x143a02ac409045a 0x15406d40638002) (w 0x14417f82fd01de 0x36c0ef80ef0036 0x1e41a1828880ab 0x11424f84b500fe)) (q (w 0x18c07781df0146 0x143406d805100aa 0x19602c80558a22 0x1ae02a828f0a9d) (w 0x77c00d84090075 0x1194030855a8037 0x6c184807109ba 0x254149830b0206)))) (q (q (q (w 0xbf40ca811b000a 0x6e0c481df051e 0xee171806704c1 0x9fc00c826703d9) (w 0xc2c081803b073a 0x46c00280950526 0x8d4129801b032a 0x16c0c481df002a)) (q (w 0x142c03184f10126 0x154008850d01b6 0x1444032806b051e 0x15c230401582ba) (w 0x254025855b0976 0x65408d800504d2 0x21403e827903be 0x18c28482dd002e))) (q (q (w 0x14342858065059e 0x5406d80010022 0x11c08040198a22 0x10940c3855b0132) (w 0x100c2348461087e 0x9a408d803f03a2 0x12540ef8279032a 0x142200dc08500fa)) (q (w 0x14406d821d002a 0x137201fc0590077 0x14ec03881f50062 0x3c16982f104a6) (w 0xa4c18584d101f6 0xb041fb8005012a 0x3e0c481df09e6 0x94c02584dd00e1))))) (q (q (q (q (w 0xb4c178807d010a 0x1426880950526 0x6240ef83050aa2 0x442858063001e) (w 0x5400c803f0076 0xe2002c51101b6 0xbdc0aa400f83ea 0x3bc007857703ae)) (q (w 0x14400285130a1a 0x3c021851c801f 0xf4029400f800a 0x116c034840b0682) (w 0x29405a8293008a 0x53c19c401583be 0x12200cc2ff0ad2 0x344091849f0066))) (q (q (w 0x642d682ab0a5e 0x6611a823703ce 0x7d40fc801f0682 0x3bc2248125097e) (w 0x1fc03c850d0a1e 0x2940008005002a 0x6200ac1df00a2 0x7d40fc801f037a)) (q (w 0x49425f807f00f2 0x145c07780130892 0x3c0ef80150a32 0x402880a5000a) (w 0x1403a811e801f 0x36a007c00f0a12 0xfd40078051043a 0x6b41af400f800a)))) (q (q (q (w 0x1740074013846a 0xe9c009400f816a 0x153c05480048027 0xb040544015801e) (w 0x3e00784f08033 0x6c031401f80e6 0xb741c2801f002e 0x142c06d80050a1a)) (q (w 0x3c00c80150022 0xb7c1f94005800a 0x46002808c801f 0x8200ac3ad005d) (w 0x13c2005c0050016 0xad4004401780da 0x5400540098a16 0xf9a005c005069e))) (q (q (w 0x2c01481fb0026 0x2e00283f50682 0x1432009c005002d 0x784001401582ba) (w 0x12a42618437061a 0x62408d83f908ce 0x15b404b81f90b12 0x72001c0ef014a)) (q (w 0x3e183800f006a 0x126c2db80350865 0x7e42c48003001e 0x14440c4856d012e) (w 0x3bc25f8125059e 0x2c0528001009e 0xe00480110026 0x52004c5350661)))))) (q (q (q (q (w 0xe000850f0006 0x1401783ad0041 0x117c0a9802a8017 0x10e429c8257005a) (w 0x12d4255800d066e 0x9c289400d81de 0x1422007c0050006 0x8c21040158006)) (q (w 0x8241d681cf02b2 0x13401781910732 0x98c23d802506c2 0xd3c00683f504da) (w 0x5400882dd01de 0x1444009800f000a 0x22412b802c801f 0x11a423084310142))) (q (q (w 0x244202401581de 0x79423984790082 0x117c040807b0416 0x12e429c82c9027e) (w 0xc441328303002a 0x122400684850896 0x46c0c482dd00be 0x4428480db01de)) (q (w 0x143c0018013001e 0x14026400d8002 0x3e006850c800b 0x1554296830103c9) (w 0x12e42c3808100f6 0x118c2d182170436 0x2940e080e108c2 0x164400540158236)))) (q (q (w 0xc01b847b000a 0x1600783fd069e 0x1442005c0dd001d 0x2240474005800a) (w 0x10bc24681ff0a7a 0x51c00483d10a7e 0xc6c1dc836b05a6 0x7d40b183e907d6)) (q (w 0x5412484e701ee 0x62428580a502fe 0xb3c00385090236 0xfdc1798513070a) (w 0x44000800b0026 0x340078003000a 0x10a1e 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2596661 : (runProg 5 (evenMask 217) (s2596661,get4 s2596661 0) p2596661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  intro h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h92 h100 h111 h114 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have good : Claims4 f s2596661 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3318,(R u1 Z3 1)⟩,⟨Z474,(R u57 Z2080 57),Z3663,Z474⟩,⟨Z894,(R (R Z2406 u15 15) u63 63),(R (R Z4038 u36 36) u100 100),Z894⟩,⟨(R u32 Z1191 32),Z2851,(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z70 65),Z1810,Z3342,(R u65 Z70 65)⟩,⟨(R u27 Z520 27),Z2170,Z3746,(R u27 Z520 27)⟩,⟨(R u27 Z954 27),(R u114 Z2586 114),Z4129,(R u27 Z954 27)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u57 Z2926 57),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z149,(R u37 Z1911 37),Z3510,Z149⟩,⟨(R u92 Z599 92),(R u124 Z2268 124),Z3824,(R u92 Z599 92)⟩,⟨(R u92 Z1017 92),(R Z2644 u123 123),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R u121 Z3137 121),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨Z401,(R u101 Z2000 101),Z3574,Z401⟩,⟨(R (R u79 Z772 79) u111 111),Z2346,Z3895,(R (R u79 Z772 79) u111 111)⟩,⟨(R u85 Z1109 85),(R u114 Z2792 114),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u32 Z1515 32),(R u127 Z3246 127),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1712,Z3323,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z484 u14 14),(R u121 Z2102 121),Z3670,(R Z484 u14 14)⟩,⟨(R u114 Z924 114),Z2439,(R (R Z4103 u36 36) u100 100),(R u114 Z924 114)⟩,⟨(R u32 Z1200 32),(R Z2881 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1873 37),Z3384,(R u1 Z92 1)⟩,⟨(R u27 Z532 27),(R (R Z2194 u44 44) u59 59),Z3758,(R u27 Z532 27)⟩,⟨Z972,(R (R u114 Z2592 114) u122 122),Z972,Z972⟩,⟨(R (R Z1311 u28 28) u58 58),(R u121 Z2940 121),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R Z164 u36 36),(R u101 Z1936 101),Z3519,(R Z164 u36 36)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z2287 37),Z3832,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1060 85),(R u114 Z2677 114),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R u92 (R Z1441 u91 91) 92) u96 96),(R u121 Z3150 121),(R (R u92 (R Z1441 u91 91) 92) u96 96),(R (R u92 (R Z1441 u91 91) 92) u96 96)⟩⟩,⟨⟨(R u1 Z408 1),Z2031,Z3615,(R u1 Z408 1)⟩,⟨Z777,(R u78 Z2362 78),Z3907,Z777⟩,⟨Z1129,(R Z2803 u117 117),Z1129,Z1129⟩,⟨(R u78 Z1536 78),(R u127 (R (R Z3260 u111 111) u123 123) 127),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u114 Z1758 114),Z3328,(R u1 Z44 1)⟩,⟨(R u78 Z496 78),(R (R Z2138 u44 44) u58 58),Z3710,(R u78 Z496 78)⟩,⟨(R Z930 u81 81),(R (R Z2461 u44 44) u64 64),(R (R Z4110 u36 36) u100 100),(R Z930 u81 81)⟩,⟨Z1224,Z2887,Z1224,Z1224⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1891 101),Z3433,(R u65 Z118 65)⟩,⟨(R u79 Z551 79),(R (R Z2219 u111 111) u123 123),Z3762,(R u79 Z551 79)⟩,⟨Z990,(R Z2616 u59 59),Z990,Z990⟩,⟨(R u92 Z1316 92),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u92 Z1316 92),(R u92 Z1316 92)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 Z1941 101),Z3546,(R u78 Z284 78)⟩,⟨(R u78 Z712 78),(R Z2325 u111 111),Z3868,(R u78 Z712 78)⟩,⟨(R u21 Z1077 21),(R u124 (R u114 Z2688 114) 124),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u85 Z1490 85),(R (R Z3181 u58 58) u64 64),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z449 65),Z2051,Z3620,(R u65 Z449 65)⟩,⟨(R u32 Z797 32),(R u78 Z2370 78),(R (R Z3928 u36 36) u100 100),(R u32 Z797 32)⟩,⟨(R u85 Z1156 85),(R (R Z2832 u53 53) u63 63),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u78 Z1546 78),(R u127 Z3292 127),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1784,Z3337,(R u65 Z65 65)⟩,⟨Z505,(R Z2164 u122 122),Z3716,Z505⟩,⟨(R u27 Z944 27),(R Z2484 u111 111),Z4117,(R u27 Z944 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2911,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1906 37),Z3439,(R u65 Z129 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R u124 Z2255 124),Z3789,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1010 u28 28),Z2636,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z1339 u122 122),Z3105,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1985 101),Z3568,(R u79 Z335 79)⟩,⟨(R u78 Z722 78),Z2335,Z3876,(R u78 Z722 78)⟩,⟨(R u85 Z1104 85),Z2768,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u32 Z1504 32),(R Z3206 u122 122),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z462,(R u57 Z2067 57),Z3641,Z462⟩,⟨(R u79 Z808 79),(R u78 Z2375 78),(R (R Z4022 u36 36) u100 100),(R u79 Z808 79)⟩,⟨(R u85 Z1168 85),(R u127 Z2840 127),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R u124 Z3301 124),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3319,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z475,(R u121 Z2093 121),Z3665,Z475⟩,⟨Z897,(R (R Z2408 u15 15) u63 63),Z4040,Z897⟩,⟨(R u32 Z1193 32),(R Z2855 u117 117),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z71 65),Z1811,Z3351,(R u65 Z71 65)⟩,⟨Z521,Z2188,Z3752,Z521⟩,⟨(R u27 Z956 27),(R (R u114 Z2588 114) u122 122),Z4131,(R u27 Z956 27)⟩,⟨Z1288,(R u57 Z2927 57),Z1288,Z1288⟩⟩,⟨⟨Z155,(R u37 Z1913 37),Z3512,Z155⟩,⟨(R u92 Z603 92),(R Z2271 u100 100),Z3826,(R u92 Z603 92)⟩,⟨(R u92 Z1020 92),Z2654,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R u121 Z3138 121),(R u124 (R u92 Z1435 92) 124),(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨Z402,Z2011,Z3578,Z402⟩,⟨(R (R u79 Z773 79) u111 111),(R Z2353 u14 14),Z3900,(R (R u79 Z773 79) u111 111)⟩,⟨(R u85 Z1111 85),(R u114 Z2796 114),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1518,(R u127 Z3252 127),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1735 u33 33) u36 36) u50 50),Z3325,(R u1 Z37 1)⟩,⟨(R u78 Z491 78),(R u121 Z2106 121),Z3691,(R u78 Z491 78)⟩,⟨(R u114 Z925 114),(R (R Z2456 u44 44) u64 64),(R (R Z4104 u36 36) u100 100),(R u114 Z925 114)⟩,⟨(R u32 Z1202 32),(R Z2883 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1875 37),Z3412,(R u1 Z104 1)⟩,⟨(R u79 Z539 79),(R (R Z2195 u44 44) u59 59),Z3759,(R u79 Z539 79)⟩,⟨Z981,(R (R u114 Z2593 114) u122 122),Z981,Z981⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2942 121),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z178,(R u101 Z1937 101),Z3521,Z178⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z2307 101),Z3854,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1062 85),(R u124 Z2678 124),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1447,Z3158,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z434 65),(R Z2033 u36 36),Z3616,(R u65 Z434 65)⟩,⟨(R u32 Z794 32),(R u78 Z2365 78),Z3908,(R u32 Z794 32)⟩,⟨(R u21 Z1131 21),Z2806,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u78 Z1543 78),(R u127 (R (R Z3262 u111 111) u123 123) 127),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1760 u97 97) u100 100),Z3331,(R u1 Z45 1)⟩,⟨(R u78 Z498 78),(R (R Z2140 u44 44) u58 58),Z3712,(R u78 Z498 78)⟩,⟨Z936,Z2472,(R (R Z4112 u36 36) u100 100),Z936⟩,⟨Z1227,Z2907,Z1227,Z1227⟩⟩,⟨⟨(R u65 Z126 65),(R u101 Z1895 101),Z3434,(R u65 Z126 65)⟩,⟨(R u79 Z556 79),(R (R Z2221 u111 111) u123 123),Z3763,(R u79 Z556 79)⟩,⟨Z992,(R Z2618 u59 59),Z992,Z992⟩,⟨(R u92 Z1317 92),(R u124 Z3095 124),(R u92 Z1317 92),(R u92 Z1317 92)⟩⟩,⟨⟨(R u78 Z288 78),Z1958,Z3563,(R u78 Z288 78)⟩,⟨(R u78 Z713 78),Z2329,Z3873,(R u78 Z713 78)⟩,⟨(R u21 Z1078 21),(R u124 Z2691 124),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u85 Z1493 85),(R (R Z3184 u58 58) u64 64),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u65 Z450 65),Z2052,Z3632,(R u65 Z450 65)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u78 Z2371 78),Z3929,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1157 85),(R u127 Z2837 127),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R Z1548 u96 96),(R u127 Z3293 127),(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1785,Z3339,(R u65 Z67 65)⟩,⟨Z512,(R Z2166 u122 122),Z3721,Z512⟩,⟨(R u27 Z945 27),(R Z2485 u111 111),Z4120,(R u27 Z945 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u57 Z2923 57),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1907 37),Z3491,(R u65 Z130 65)⟩,⟨(R (R Z590 u28 28) u44 44),(R u124 Z2259 124),Z3792,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1011 u28 28),Z2639,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u57 Z3111 57),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1987 101),Z3569,(R Z349 u69 69)⟩,⟨(R u78 Z723 78),Z2340,Z3878,(R u78 Z723 78)⟩,⟨(R u85 Z1106 85),(R (R Z2776 u50 50) u53 53),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1507,(R Z3207 u122 122),Z1507,Z1507⟩⟩,⟨⟨Z463,(R u57 Z2070 57),Z3645,Z463⟩,⟨(R u79 Z810 79),Z2376,Z4023,(R u79 Z810 79)⟩,⟨(R u85 Z1170 85),(R u127 Z2841 127),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u124 Z3302 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3321,(R u65 Z19 65)⟩,⟨Z479,(R u121 Z2096 121),Z3666,Z479⟩,⟨(R (R Z906 u17 17) u50 50),Z2435,Z4041,(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1197 32),Z2859,(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨Z88,(R (R Z1813 u97 97) u100 100),Z3352,Z88⟩,⟨(R u27 Z522 27),(R (R Z2191 u44 44) u59 59),Z3756,(R u27 Z522 27)⟩,⟨(R Z959 u17 17),(R (R u114 Z2589 114) u122 122),Z4137,(R Z959 u17 17)⟩,⟨Z1296,(R u57 Z2928 57),Z1296,Z1296⟩⟩,⟨⟨Z158,(R u101 Z1932 101),Z3515,Z158⟩,⟨Z613,Z2276,Z3829,Z613⟩,⟨(R u92 Z1023 92),(R u114 Z2674 114),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u124 (R u92 Z1436 92) 124),(R u127 (R u121 Z3143 121) 127),(R u124 (R u92 Z1436 92) 124),(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨Z404,Z2019,Z3579,Z404⟩,⟨(R (R u79 Z774 79) u111 111),Z2358,Z3901,(R (R u79 Z774 79) u111 111)⟩,⟨(R u85 Z1112 85),(R u114 Z2797 114),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u78 Z1532 78),(R u127 (R (R Z3258 u111 111) u123 123) 127),(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u114 Z1755 114),Z3326,(R u1 Z39 1)⟩,⟨(R u78 Z492 78),(R Z2112 u97 97),Z3707,(R u78 Z492 78)⟩,⟨(R u114 Z927 114),(R (R Z2458 u44 44) u64 64),(R (R Z4105 u36 36) u100 100),(R u114 Z927 114)⟩,⟨Z1205,(R Z2884 u64 64),Z1205,Z1205⟩⟩,⟨⟨Z113,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3417,Z113⟩,⟨(R u79 Z543 79),Z2211,Z3760,(R u79 Z543 79)⟩,⟨(R (R Z983 u81 81) u91 91),Z2594,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2943 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R Z191 u100 100),(R u101 Z1938 101),Z3524,(R Z191 u100 100)⟩,⟨(R u78 Z650 78),(R u101 Z2310 101),Z3861,(R u78 Z650 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u124 Z2682 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1475 85),(R (R Z3179 u58 58) u64 64),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z437 65),Z2046,Z3618,(R u65 Z437 65)⟩,⟨Z795,(R u78 Z2368 78),Z3909,Z795⟩,⟨(R u21 Z1140 21),Z2812,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1544,(R u127 (R (R Z3263 u111 111) u123 123) 127),Z1544,Z1544⟩⟩⟩,⟨⟨⟨Z61,Z1765,Z3333,Z61⟩,⟨(R u78 Z503 78),(R (R Z2141 u44 44) u58 58),Z3713,(R u78 Z503 78)⟩,⟨(R u27 Z941 27),Z2479,Z4114,(R u27 Z941 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2908,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3436,(R u65 Z127 65)⟩,⟨Z565,(R u124 Z2252 124),Z3764,Z565⟩,⟨Z995,(R Z2619 u59 59),Z995,Z995⟩,⟨(R u92 Z1325 92),(R u124 (R u92 Z3097 92) 124),(R u92 Z1325 92),(R u92 Z1325 92)⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R u37 Z1969 37),Z3564,(R (R Z324 u5 5) u15 15)⟩,⟨(R u78 Z719 78),Z2330,Z3874,(R u78 Z719 78)⟩,⟨(R u21 Z1080 21),Z2753,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1496,Z3192,Z1496,Z1496⟩⟩,⟨⟨Z455,Z2053,Z3633,Z455⟩,⟨(R u79 (R u78 Z805 78) 79),(R u78 Z2373 78),Z3931,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1166 85),Z2838,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1553,(R u127 (R u124 Z3295 124) 127),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1788 u33 33) u36 36),Z3340,(R u65 Z68 65)⟩,⟨(R u27 Z515 27),(R Z2167 u122 122),Z3722,(R u27 Z515 27)⟩,⟨Z946,(R Z2486 u111 111),Z4122,Z946⟩,⟨(R u121 Z1268 121),(R u57 Z2924 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z141,(R u37 Z1908 37),Z3505,Z141⟩,⟨(R (R Z591 u28 28) u44 44),(R u124 Z2261 124),Z3816,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1013 u28 28),(R Z2641 u123 123),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u57 Z3112 57),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨Z371,(R u101 Z1996 101),Z3570,Z371⟩,⟨(R u79 Z751 79),Z2341,Z3879,(R u79 Z751 79)⟩,⟨(R u85 Z1107 85),(R u114 Z2790 114),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u32 Z1511 32),(R Z3210 u122 122),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z469,(R u57 Z2074 57),Z3649,Z469⟩,⟨(R u78 Z818 78),Z2383,Z4024,(R u78 Z818 78)⟩,⟨(R u85 Z1171 85),(R u127 Z2849 127),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R u124 Z3307 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3322,(R u65 Z25 65)⟩,⟨(R Z481 u14 14),(R u121 Z2100 121),Z3668,(R Z481 u14 14)⟩,⟨(R u114 Z922 114),Z2437,Z4048,(R u114 Z922 114)⟩,⟨(R u32 Z1199 32),Z2872,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1814 u97 97) u100 100),Z3378,(R u1 Z91 1)⟩,⟨(R u27 Z528 27),(R (R Z2193 u44 44) u59 59),Z3757,(R u27 Z528 27)⟩,⟨Z969,(R (R u114 Z2591 114) u122 122),Z4139,Z969⟩,⟨(R (R Z1310 u28 28) u58 58),(R u121 Z2939 121),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R Z163 u36 36),(R u101 Z1934 101),Z3517,(R Z163 u36 36)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z2278 37),Z3830,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u124 (R u114 Z2675 114) 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u124 (R u92 Z1440 92) 124),(R u127 (R u121 Z3144 121) 127),(R u124 (R u92 Z1440 92) 124),(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨Z405,Z2025,Z3614,Z405⟩,⟨(R (R u79 Z775 79) u111 111),(R u78 Z2359 78),(R (R Z3906 u36 36) u100 100),(R (R u79 Z775 79) u111 111)⟩,⟨Z1128,(R u114 Z2798 114),Z1128,Z1128⟩,⟨Z1533,(R u127 (R Z3259 u123 123) 127),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u114 Z1757 114),Z3327,(R u1 Z43 1)⟩,⟨Z495,Z2117,Z3708,Z495⟩,⟨(R u114 Z929 114),(R (R Z2460 u44 44) u64 64),(R (R Z4107 u36 36) u100 100),(R u114 Z929 114)⟩,⟨Z1221,(R Z2885 u64 64),Z1221,Z1221⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1889 101),Z3432,(R u65 Z117 65)⟩,⟨(R u79 Z545 79),(R (R Z2217 u111 111) u123 123),Z3761,(R u79 Z545 79)⟩,⟨Z989,(R Z2615 u59 59),Z989,Z989⟩,⟨(R u92 Z1315 92),(R u121 Z2944 121),(R u92 Z1315 92),(R u92 Z1315 92)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u101 Z1939 101),Z3525,(R (R Z271 u5 5) u14 14)⟩,⟨(R u78 Z707 78),(R u101 Z2320 101),Z3866,(R u78 Z707 78)⟩,⟨Z1076,(R u124 (R u114 Z2684 114) 124),Z1076,Z1076⟩,⟨(R u85 Z1481 85),(R (R Z3180 u58 58) u64 64),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z446 65),Z2047,Z3619,(R u65 Z446 65)⟩,⟨(R u32 Z796 32),Z2369,Z3923,(R u32 Z796 32)⟩,⟨(R u21 Z1143 21),Z2813,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u78 Z1545 78),(R u127 (R u124 Z3291 124) 127),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1782,Z3334,(R u65 Z64 65)⟩,⟨(R u78 Z504 78),(R (R Z2143 u44 44) u58 58),Z3715,(R u78 Z504 78)⟩,⟨Z943,(R Z2482 u111 111),Z4115,Z943⟩,⟨(R u57 Z1242 57),Z2910,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z128 65),Z1905,Z3437,(R u65 Z128 65)⟩,⟨(R (R Z588 u28 28) u44 44),Z2253,Z3784,(R (R Z588 u28 28) u44 44)⟩,⟨Z999,Z2630,Z999,Z999⟩,⟨(R u92 Z1328 92),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u92 Z1328 92),(R u92 Z1328 92)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1973 37),Z3566,(R u79 Z331 79)⟩,⟨(R u78 Z720 78),Z2332,Z3875,(R u78 Z720 78)⟩,⟨(R u21 Z1083 21),Z2767,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1500,(R Z3205 u122 122),Z1500,Z1500⟩⟩,⟨⟨Z459,(R Z2058 u100 100),Z3639,Z459⟩,⟨(R u79 (R u78 Z807 78) 79),(R u78 Z2374 78),Z3938,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1167 85),Z2839,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R u127 (R u124 Z3296 124) 127),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1808,Z3341,(R u65 Z69 65)⟩,⟨Z516,(R Z2169 u122 122),Z3724,Z516⟩,⟨(R u27 Z953 27),(R u121 (R u114 Z2516 114) 121),Z4124,(R u27 Z953 27)⟩,⟨(R u121 Z1271 121),(R u57 Z2925 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z146,(R u37 Z1910 37),Z3509,Z146⟩,⟨(R u92 Z594 92),(R u124 Z2265 124),Z3823,(R u92 Z594 92)⟩,⟨(R Z1014 u28 28),(R Z2642 u123 123),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u127 (R u121 Z3132 121) 127),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨Z372,(R u101 Z1997 101),Z3572,Z372⟩,⟨(R u79 Z771 79),Z2343,Z3881,(R u79 Z771 79)⟩,⟨(R u85 Z1108 85),(R u114 Z2791 114),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u32 Z1513 32),(R u127 Z3239 127),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z473,(R u57 Z2076 57),Z3661,Z473⟩,⟨Z883,Z2387,Z4025,Z883⟩,⟨(R u32 Z1187 32),(R u127 Z2850 127),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u32 Z1609 32),Z3317,(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2596661 ok2596661)
