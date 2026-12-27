import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2598907 : Store4 := (node (node (node (node (node (lf 57349) (lf 29140413874196) (lf 53332555735073) (lf 3211591)) (node (lf 44533509529617) (lf 6912925767) (lf 69826572574799) (lf 139650057355316)) (node (lf 10268876937) (lf 6510223437) (lf 16443416757) (lf 10268876937)) (node (lf 3288703013) (lf 119311441764505) (lf 17249050873) (lf 3288703013))) (node (node (lf 11074084997) (lf 4228341811) (lf 1099008067021586596) (lf 3293535)) (node (lf 14161240211) (lf 5369282628) (lf 1144046262788145326) (lf 126458199326806)) (node (lf 122056126677134) (lf 1080987069898670224) (lf 8523833403) (lf 122056126677134)) (node (lf 4228259887) (lf 6376087635) (lf 3326211) (lf 4228259887))) (node (node (lf 11208351879) (lf 16980091053) (lf 131407143297191) (lf 3187075)) (node (lf 10268876933) (lf 7315497029) (lf 9445818464106941382832) (lf 10268876933)) (node (lf 99517413499013) (lf 51132995625029) (lf 68726725247036) (lf 99517413499013)) (node (lf 1450033) (lf 1826911) (lf 3227941) (lf 1450033))) (node (node (lf 84122371432583) (lf 1564861) (lf 68727060930605) (lf 136349643374616)) (node (lf 14429659287) (lf 6375989263) (lf 2023603) (lf 14429659287)) (node (lf 22542605918217) (lf 51682885648454) (lf 9445881521099733975230) (lf 22542605918217)) (node (lf 16174686381) (lf 15101321431) (lf 3309875) (lf 16174686381)))) (node (node (node (lf 1106053) (lf 1482921) (lf 53332488618016) (lf 3244363)) (node (lf 936845489248256140) (lf 56630687883271) (lf 13503521126143398363182) (lf 1884262)) (node (lf 1269907) (lf 6510223377) (lf 17114783975) (lf 1269907)) (node (lf 7315234853) (lf 136904298930389) (lf 141303956250849) (lf 7315234853))) (node (node (lf 11074183301) (lf 9224227824150620029082) (lf 1099008067021340836) (lf 3228003)) (node (lf 46730922074131) (lf 647245) (lf 62129856946225) (lf 126458870415456)) (node (lf 999903581216882830) (lf 6107603027) (lf 16980598971) (lf 999903581216882830)) (node (lf 7449600047) (lf 16846119067) (lf 3211543) (lf 7449600047))) (node (node (lf 13356032135) (lf 16980091053) (lf 9076843046387410583718) (lf 116557896908816)) (node (lf 12147925125) (lf 14027432077) (lf 1007667) (lf 12147925125)) (node (lf 810742502202318980) (lf 50583239802900) (lf 1153060609606910140) (lf 810742502202318980)) (node (lf 62125695672361) (lf 69825498701911) (lf 3227943) (lf 62125695672361))) (node (node (lf 756683911430455428) (lf 140750240579760) (lf 16980517101) (lf 1376296)) (node (lf 963853893275631750) (lf 14966989007) (lf 1859795) (lf 963853893275631750)) (node (lf 26391030841352) (lf 122610110882003) (lf 141304359002361) (lf 26391030841352)) (node (lf 16174686353) (lf 140202699612375) (lf 3162431) (lf 16174686353)))) (node (node (node (lf 1089541) (lf 16711590041) (lf 1153045214564909264) (lf 3178833)) (node (lf 5570207763) (lf 127007486173319) (lf 132507192058063) (lf 2080894)) (node (lf 12684845197) (lf 132506252353743) (lf 17249018073) (lf 12684845197)) (node (lf 12684992677) (lf 1008925627905638552) (lf 3162371) (lf 12684992677))) (node (node (lf 1105927) (lf 1423171021246464044) (lf 61029808136231) (lf 3309933)) (node (lf 46732801155093) (lf 1794253) (lf 62129789599792) (lf 131956831289446)) (node (lf 1351717) (lf 12470404365078758055954) (lf 1144052860663316666) (lf 1351717)) (node (lf 16040468655) (lf 68725718605909) (lf 3326231) (lf 16040468655))) (node (node (lf 1677795335) (lf 174830805049390) (lf 16712016103) (lf 139647641436176)) (node (lf 1237015) (lf 1695823) (lf 67076786634802) (lf 1237015)) (node (lf 56627600613383) (lf 1098997070630109380) (lf 69827176546398) (lf 56627600613383)) (node (lf 11879702697) (lf 12913153249393756520526) (lf 3195179) (lf 11879702697))) (node (node (lf 13758505101) (lf 1459212463857246212) (lf 16980484301) (lf 138549740404776)) (node (lf 18143619768329) (lf 13893165199) (lf 16980582645) (lf 18143619768329)) (node (lf 385069) (lf 9076798002144061571270) (lf 141304358969585) (lf 385069)) (node (lf 12550840499) (lf 14967038159) (lf 3326271) (lf 12550840499)))) (node (node (node (lf 2483200005) (lf 136351522816152) (lf 1892579) (lf 3277149)) (node (lf 10403094675) (lf 5436399685) (lf 140203773452495) (lf 131955623329876)) (node (lf 12617728140) (lf 123709085556881) (lf 8523849851) (lf 12617728140)) (node (lf 15906218125) (lf 1794139) (lf 3252619) (lf 15906218125))) (node (node (lf 4764917767) (lf 16980091067) (lf 60480052314150) (lf 3244399)) (node (lf 10268876947) (lf 5436448837) (lf 9445818464107210014928) (lf 139654889193596)) (node (lf 1315079681447600132) (lf 14698602707) (lf 68727664902236) (lf 1315079681447600132)) (node (lf 12819226767) (lf 68725718556749) (lf 3293473) (lf 12819226767))) (node (node (lf 2751537157) (lf 17114325167) (lf 16175145129) (lf 117657945423896)) (node (lf 1252047976952643590) (lf 6375989319) (lf 2007251) (lf 1252047976952643590)) (node (lf 127004935774343) (lf 1098995421161226388) (lf 141304358985967) (lf 127004935774343)) (node (lf 132503030849681) (lf 140202833862875) (lf 3326251) (lf 132503030849681))) (node (node (lf 113809185431687) (lf 116561924366468) (lf 1957999) (lf 117659824472116)) (node (lf 17593863946248) (lf 1712209) (lf 16980549845) (lf 17593863946248)) (node (lf 1433773) (lf 9076798002144061472918) (lf 17249067249) (lf 1433773)) (node (lf 29140480991253) (lf 1843297) (lf 3227973) (lf 29140480991253))))) (node (node (node (node (lf 155653) (lf 32988905898004) (lf 53332622934096) (lf 3227975)) (node (lf 2951695242168969035784) (lf 5839052807) (lf 69826572574767) (lf 1736788)) (node (lf 14563877013) (lf 7583965261) (lf 17114800375) (lf 14563877013)) (node (lf 4094042157) (lf 136904298930391) (lf 141304224686305) (lf 4094042157))) (node (node (lf 10000375941) (lf 12819341499) (lf 1062977070576468132) (lf 3318163)) (node (lf 7748434236364146507923) (lf 4698177544) (lf 1144045712428351662) (lf 131955757547606)) (node (lf 122058542629014) (lf 1080987069898653840) (lf 13946306041455445753914) (lf 122058542629014)) (node (lf 7449485359) (lf 8255168603) (lf 3350935) (lf 7449485359))) (node (node (lf 13355835527) (lf 2072765) (lf 9076870068535266394310) (lf 3219847)) (node (lf 14295441557) (lf 7315628109) (lf 9445818463007429755056) (lf 14295441557)) (node (lf 12148121765) (lf 51132995624981) (lf 1153060609606975724) (lf 12148121765)) (node (lf 26941189333009) (lf 53332690034775) (lf 3309861) (lf 26941189333009))) (node (node (lf 92918464454791) (lf 1564849) (lf 62129722466349) (lf 138548666662936)) (node (lf 118207768879239) (lf 7449731087) (lf 2056419) (lf 118207768879239)) (node (lf 26940786647049) (lf 51682885648406) (lf 9445881521099197104318) (lf 26940786647049)) (node (lf 11879653521) (lf 140202833862863) (lf 3178813) (lf 11879653521)))) (node (node (node (lf 1204357) (lf 1482905) (lf 123709958062288) (lf 3260747)) (node (lf 936845489248256136) (lf 12027736550504854511622) (lf 13503584177088541343790) (lf 1966192)) (node (lf 1532059) (lf 7583965201) (lf 17114783959) (lf 1532059)) (node (lf 7315365933) (lf 123709622493337) (lf 17249018097) (lf 7315365933))) (node (node (lf 13221666949) (lf 1548349) (lf 1892455) (lf 3309923)) (node (lf 46732801122323) (lf 745549) (lf 62129789829200) (lf 131956428636256)) (node (lf 53328528744465) (lf 5704933395) (lf 17114816731) (lf 53328528744465)) (node (lf 4058562945784431820814) (lf 1126021967331868826) (lf 3227927) (lf 4058562945784431820814))) (node (node (lf 7305658333200028598407) (lf 1564735) (lf 9076870068535266164902) (lf 117657408552976)) (node (lf 14295408773) (lf 15906480325) (lf 811091) (lf 14295408773)) (node (lf 1368103) (lf 46734747664404) (lf 1139548161054703804) (lf 1368103)) (node (lf 62125695639569) (lf 69825498701903) (lf 3260711) (lf 62125695639569))) (node (node (lf 1155085) (lf 1613893) (lf 16175177933) (lf 116559507521576)) (node (lf 1253401) (lf 16040730831) (lf 1859763) (lf 1253401)) (node (lf 26391030824968) (lf 122610110881991) (lf 141304359002353) (lf 26391030824968)) (node (lf 3959857203) (lf 14967070935) (lf 3211583) (lf 3959857203)))) (node (node (node (lf 1409359877) (lf 1384601) (lf 140752589619408) (lf 3211601)) (node (lf 3422740499) (lf 127008023044231) (lf 132507192058031) (lf 117661971955796)) (node (lf 103364428988556) (lf 123709085573265) (lf 16712016089) (lf 103364428988556)) (node (lf 15906218149) (lf 1117012018962530456) (lf 3187075) (lf 15906218149))) (node (node (lf 1543577607) (lf 1423205656064114732) (lf 60480052543558) (lf 3342701)) (node (lf 46732801122309) (lf 1794255) (lf 62129655382064) (lf 139653412798566)) (node (lf 29140078370853) (lf 14430150867) (lf 2072701) (lf 29140078370853)) (node (lf 12819226791) (lf 53332555767885) (lf 3178785) (lf 12819226791))) (node (node (lf 2751537159) (lf 1564859) (lf 15638257833) (lf 98966247473176)) (node (lf 47830433718291) (lf 5436465223) (lf 2023669) (lf 47830433718291)) (node (lf 1324083581899038726) (lf 972894631594852500) (lf 69827176546366) (lf 1324083581899038726)) (node (lf 97318524493969) (lf 12913288357932669026382) (lf 3244331) (lf 97318524493969))) (node (node (lf 13758472325) (lf 14295867589) (lf 16980484269) (lf 139649252048936)) (node (lf 18143619751945) (lf 16040845519) (lf 2040053) (lf 18143619751945)) (node (lf 483373) (lf 8191327264458147414166) (lf 141304358969569) (lf 483373)) (node (lf 12148170899) (lf 17114587351) (lf 3350935) (lf 12148170899)))) (node (node (node (lf 4630683653) (lf 4228358203) (lf 15906709701) (lf 3293533)) (node (lf 12013707411) (lf 4765294601) (lf 140203773452463) (lf 136353669906516)) (node (lf 103364428988556) (lf 132505178579089) (lf 8389615707) (lf 103364428988556)) (node (lf 8707709976289488437388) (lf 6376104027) (lf 3260675) (lf 8707709976289488437388))) (node (node (lf 4765048839) (lf 1548469) (lf 131407277777095) (lf 3285391)) (node (lf 12147925139) (lf 6241787981) (lf 9445818464107210014896) (lf 12147925139)) (node (lf 11611218085) (lf 14430134419) (lf 68727664902204) (lf 11611218085)) (node (lf 16040583343) (lf 12839366271999406669900) (lf 3326241) (lf 16040583343))) (node (node (lf 1677860873) (lf 2089151) (lf 1117024664621465768) (lf 123155503644696)) (node (lf 10268893331) (lf 7449731143) (lf 2056439) (lf 10268893331)) (node (lf 127005338427527) (lf 1098997070629994644) (lf 141304358953199) (lf 127005338427527)) (node (lf 11879686313) (lf 15101321435) (lf 3178801) (lf 11879686313))) (node (node (lf 11745239183) (lf 1630279) (lf 69826572574823) (lf 123157382692916)) (node (lf 17593863929864) (lf 6510223439) (lf 16980549813) (lf 17593863929864)) (node (lf 1532077) (lf 9076798001593970114710) (lf 17249067233) (lf 1532077)) (node (lf 33538661720085) (lf 53332690051153) (lf 3293509) (lf 33538661720085))))) (node (node (node (node (lf 155655) (lf 12148056213) (lf 53332622934048) (lf 3162443)) (node (lf 792713258540826760) (lf 6912794631) (lf 69826438291535) (lf 1753174)) (node (lf 14563877001) (lf 62128917192781) (lf 16712130791) (lf 14563877001)) (node (lf 7315267629) (lf 123709622509721) (lf 17249050865) (lf 7315267629))) (node (node (lf 11074117765) (lf 12550824091) (lf 1099005867595432100) (lf 3162467)) (node (lf 1220629) (lf 5369282568) (lf 1974385) (lf 136353804124246)) (node (lf 122058542629006) (lf 1728595) (lf 17114833147) (lf 122058542629006)) (node (lf 4228243495) (lf 16846151899) (lf 3178773) (lf 4228243495))) (node (node (lf 11208417415) (lf 12685058221) (lf 9076870068535266394278) (lf 3309947)) (node (lf 99516071190661) (lf 14027432133) (lf 1007715) (lf 99516071190661)) (node (lf 11611185285) (lf 51132995510293) (lf 9445872513900345131196) (lf 11611185285)) (node (lf 62125695688745) (lf 69825498701915) (lf 3326245) (lf 62125695688745))) (node (node (lf 84122371432581) (lf 2105535) (lf 1639371844329504812) (lf 139648178307096)) (node (lf 14429642899) (lf 4058707078566841466894) (lf 2056403) (lf 14429642899)) (node (lf 26391030841380) (lf 47834259308566) (lf 9445881518900173848766) (lf 26391030841380)) (node (lf 16174686377) (lf 15101321423) (lf 3309885) (lf 16174686377)))) (node (node (node (lf 1204359) (lf 2039989) (lf 140752589668568) (lf 3293515)) (node (lf 936845489248239752) (lf 127008023109831) (lf 13503584176538181550126) (lf 2031736)) (node (lf 1794203) (lf 62128917192721) (lf 16577781975) (lf 1794203)) (node (lf 11879686309) (lf 136903762026649) (lf 17249018081) (lf 11879686309))) (node (node (lf 13221798021) (lf 68723570860085) (lf 61029808365639) (lf 3342691)) (node (lf 29138736029701) (lf 181425459019852) (lf 62129789829168) (lf 138553498501216)) (node (lf 158331889188880) (lf 6107619411) (lf 17114816699) (lf 158331889188880)) (node (lf 11879702695) (lf 53332555817045) (lf 3277079) (lf 11879702695))) (node (node (lf 1122313) (lf 174826577149998) (lf 9076870067985174806694) (lf 123154966773776)) (node (lf 14295670933) (lf 13758931085) (lf 811059) (lf 14295670933)) (node (lf 25841275035655) (lf 50583239688212) (lf 1153060609204256956) (lf 25841275035655)) (node (lf 11215841098488869093392) (lf 69825364451415) (lf 3326247) (lf 11215841098488869093392))) (node (node (lf 9731940485) (lf 5704884293) (lf 16175177901) (lf 117659019165736)) (node (lf 18143619768341) (lf 14966972615) (lf 1728691) (lf 18143619768341)) (node (lf 11342766245) (lf 119311441649815) (lf 141304359002337) (lf 11342766245)) (node (lf 3557187603) (lf 17114587355) (lf 3244351) (lf 3557187603)))) (node (node (node (lf 2483101701) (lf 2039977) (lf 1859683) (lf 3162451)) (node (lf 5570224147) (lf 117661570228358) (lf 140203907735759) (lf 123159530176596)) (node (lf 10335977612) (lf 132505178595473) (lf 9445854497302812360920) (lf 10335977612)) (node (lf 12684992653) (lf 1117015867454570648) (lf 3195139) (lf 12684992653))) (node (node (lf 4764803079) (lf 12685107381) (lf 60480052543526) (lf 3162479)) (node (lf 10182836929063844724740) (lf 14631420108) (lf 141303419363565) (lf 138554572243056)) (node (lf 29139809902597) (lf 14698586323) (lf 68727731888189) (lf 29139809902597)) (node (lf 11745419407) (lf 68725987057749) (lf 3211553) (lf 11745419407))) (node (node (lf 22541666164741) (lf 17114325179) (lf 132506789404841) (lf 1245208)) (node (lf 47830433718279) (lf 6376005711) (lf 2056437) (lf 47830433718279)) (node (lf 1324114368627269638) (lf 1098997070630109332) (lf 69827176415294) (lf 1324114368627269638)) (node (lf 11879702673) (lf 12913288357382577635406) (lf 3260715) (lf 11879702673))) (node (node (lf 918828891648401540) (lf 117111747289221) (lf 15906480301) (lf 1474612)) (node (lf 17593863946260) (lf 16040714383) (lf 16712114389) (lf 17593863946260)) (node (lf 483375) (lf 9076798002144061571222) (lf 17249067257) (lf 483375)) (node (lf 102266662445202) (lf 17114587343) (lf 3178821) (lf 102266662445202)))) (node (node (node (lf 4630814725) (lf 4094124083) (lf 15906414757) (lf 3211615)) (node (lf 10403111059) (lf 5436399625) (lf 131407143362735) (lf 138552693194836)) (node (lf 12617678988) (lf 132506252353681) (lf 8389615675) (lf 12617678988)) (node (lf 1433647) (lf 6241869907) (lf 3293443) (lf 1433647))) (node (node (lf 11208302727) (lf 16980091061) (lf 128108608413863) (lf 3342703)) (node (lf 14295408787) (lf 7315529805) (lf 8892402629997261095088) (lf 14295408787)) (node (lf 12148088997) (lf 981902380739747986) (lf 68727664771132) (lf 12148088997)) (node (lf 16040452239) (lf 12839492374438441861196) (lf 3178789) (lf 16040452239))) (node (node (lf 2751602697) (lf 17114325179) (lf 1941613) (lf 126454038577176)) (node (lf 118207768879251) (lf 5302181903) (lf 2023651) (lf 118207768879251)) (node (lf 95668787273862) (lf 1761367) (lf 9445881521099734106334) (lf 95668787273862)) (node (lf 97318390276241) (lf 123710025162959) (lf 3244337) (lf 97318390276241))) (node (node (lf 13892722831) (lf 5839118407) (lf 62129856897103) (lf 131953475846196)) (node (lf 119307280507017) (lf 7583965263) (lf 2007253) (lf 119307280507017)) (node (lf 1532079) (lf 123709622509781) (lf 141304224751857) (lf 1532079)) (node (lf 32988906012708) (lf 53332690051105) (lf 3342661) (lf 32988906012708))))) (node (node (node (node (lf 141838207991812) (lf 9002857884217955877012) (lf 53332622835744) (lf 3195211)) (node (lf 7674638247921714299016) (lf 56630687948871) (lf 69826438291503) (lf 1835104)) (node (lf 972861642219094152) (lf 7584096337) (lf 16712130775) (lf 972861642219094152)) (node (lf 4094009381) (lf 136903762043033) (lf 17249050849) (lf 4094009381))) (node (node (lf 13221601413) (lf 16845856923) (lf 1099008066618687652) (lf 3195235)) (node (lf 29138736029715) (lf 5369266184) (lf 62129856946257) (lf 139652339056726)) (node (lf 122058542596238) (lf 5839167571) (lf 16980599003) (lf 122058542596238)) (node (lf 7449468967) (lf 14967070875) (lf 3162391) (lf 7449468967))) (node (node (lf 13355901063) (lf 16980091061) (lf 8781695141208057757862) (lf 1179664)) (node (lf 117108257235077) (lf 15906513101) (lf 1007699) (lf 117108257235077)) (node (lf 12148056197) (lf 50583239802948) (lf 1153060609606975676) (lf 12148056197)) (node (lf 26941055115281) (lf 53332690001999) (lf 3211559) (lf 26941055115281))) (node (node (lf 92918464454789) (lf 2105533) (lf 1639378441399271468) (lf 98967321215016)) (node (lf 14429642887) (lf 14027448519) (lf 2056371) (lf 14429642887)) (node (lf 22542538801160) (lf 51682885550102) (lf 9408965512754617893054) (lf 22542538801160)) (node (lf 132503030800529) (lf 17114603743) (lf 3326269) (lf 132503030800529)))) (node (node (node (lf 9798992004) (lf 16711590057) (lf 140752589668560) (lf 3342667)) (node (lf 1543675923) (lf 118211393151111) (lf 140203907735783) (lf 2064508)) (node (lf 14698373275) (lf 101553901350691461298487312) (lf 2039929) (lf 14698373275)) (node (lf 15906250925) (lf 136904298930329) (lf 17248952545) (lf 15906250925))) (node (node (lf 7231862348606289805445) (lf 68723570810925) (lf 61029808365607) (lf 3178861)) (node (lf 46730922074117) (lf 1695949) (lf 508967238280806448) (lf 139653010145376)) (node (lf 158336117121040) (lf 5839151123) (lf 16846119099) (lf 158336117121040)) (node (lf 11879702671) (lf 68725987057755) (lf 3293463) (lf 11879702671))) (node (node (lf 22541666164743) (lf 174830805049402) (lf 16175145191) (lf 126453501706256)) (node (lf 7822230218758660702340) (lf 15906480269) (lf 679987) (lf 7822230218758660702340)) (node (lf 56628003282983) (lf 119311307415701) (lf 2089087) (lf 56628003282983)) (node (lf 11216124826914795126800) (lf 69825364418639) (lf 3162411) (lf 11216124826914795126800))) (node (node (lf 11611021453) (lf 5704818693) (lf 139104396091565) (lf 131952670539816)) (node (lf 13745439023113) (lf 16040714439) (lf 9224480056518695862450) (lf 13745439023113)) (node (lf 11879653543) (lf 118211661586583) (lf 17249067261) (lf 11879653543)) (node (lf 1378133375302656018) (lf 140202699579599) (lf 3277119) (lf 1378133375302656018)))) (node (node (node (lf 4630585349) (lf 2039961) (lf 23757373539) (lf 3178845)) (node (lf 10134659219) (lf 126457663250566) (lf 140203907735727) (lf 126458065109076)) (node (lf 12617728148) (lf 132506252353741) (lf 2056315) (lf 12617728148)) (node (lf 15906349229) (lf 1117015867454554264) (lf 3227907) (lf 15906349229))) (node (node (lf 2617434119) (lf 1548475) (lf 56631426072614) (lf 3211631)) (node (lf 10182981044251920580612) (lf 1679437) (lf 132507192107185) (lf 139654083887216)) (node (lf 1315075283132653572) (lf 14295916691) (lf 68726792364093) (lf 1315075283132653572)) (node (lf 16040452263) (lf 68725987057741) (lf 3244321) (lf 16040452263))) (node (node (lf 1677795333) (lf 1564847) (lf 16712081641) (lf 116558433779736)) (node (lf 1252013892092182534) (lf 7449747535) (lf 2007267) (lf 1252013892092182534)) (node (lf 127005338443943) (lf 9002984002601856041108) (lf 69826371108926) (lf 127005338443943)) (node (lf 16174686383) (lf 123710025195735) (lf 3309867) (lf 16174686383))) (node (node (lf 9731956871) (lf 14295801989) (lf 1135039063399170220) (lf 116560312827956)) (node (lf 13745371906056) (lf 8781650092566125265038) (lf 2072821) (lf 13745371906056)) (node (lf 163831125229612) (lf 9076770979996205891734) (lf 141304358904033) (lf 163831125229612)) (node (lf 1482805) (lf 9371954918371161194702) (lf 3195205) (lf 1482805)))) (node (node (node (lf 9463472261) (lf 8254890043) (lf 1099008067021586628) (lf 3277151)) (node (lf 12013756563) (lf 5436383241) (lf 1080995317645164718) (lf 139652204838996)) (node (lf 104463940632718) (lf 1080987069898670284) (lf 8523833435) (lf 104463940632718)) (node (lf 3288719399) (lf 8255152219) (lf 3318163) (lf 3288719399))) (node (node (lf 13355786375) (lf 1548461) (lf 127008828350631) (lf 3252619)) (node (lf 117110136283283) (lf 6241755205) (lf 9445818464107209818288) (lf 117110136283283)) (node (lf 11342749829) (lf 1744981) (lf 563017030879117372) (lf 11342749829)) (node (lf 8781505959783715618958) (lf 12839492372788973043788) (lf 3195173) (lf 8781505959783715618958))) (node (node (lf 2751668233) (lf 17114325167) (lf 68727060930637) (lf 131951596797976)) (node (lf 10268893319) (lf 7449862223) (lf 2023635) (lf 10268893319)) (node (lf 1384489) (lf 52232641372183) (lf 9445881521099734106302) (lf 1384489)) (node (lf 11879686289) (lf 140202833862871) (lf 3326257) (lf 11879686289))) (node (node (lf 113811198713999) (lf 6912860231) (lf 62129856897071) (lf 138550545711156)) (node (lf 14563877015) (lf 62128917192783) (lf 2007221) (lf 14563877015)) (node (lf 12483674284) (lf 136903762043093) (lf 141304224751841) (lf 12483674284)) (node (lf 32988906012692) (lf 53332689952801) (lf 3162439) (lf 32988906012692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd8235dc28106c1 0x3d235ec287078e 0x14642aa46bf8162 0x1b0e19383628d83) (w 0x1b1629c84c7068d 0x96612a825902fd 0x1522363c4c70aa9 0x7fa2a4c54d09aa)) (q (w 0xfbc1b8454d8162 0xa041b346c98a16 0x108c26b84288d97 0x10a623d85528847) (w 0x1b3626f84e50ab9 0xd8a367c05b01f1 0x2f400746d1899e 0x1b4e1a883550056))) (q (q (w 0xd4e1ad84d906a5 0xdd21adc3270691 0x3a36ac0e10a16 0xde236bc0db01be) (w 0x172a1b9c37309be 0x11a434e43798c76 0x163435645cb8d32 0x95c0bf46d98b02)) (q (w 0x15bc2a346db84a6 0x160435c46dd8a4a 0x190c30346df8aea 0x1b8e29285468dc3) (w 0x1b9611e84fb0db9 0x1032373c4f50a29 0x96c2b046e98af6 0x84c33446eb87e6)))) (q (q (q (w 0xdd2377c6550ddb 0x131c2a846f187c2 0x151237ac3610de7 0x15b437146f78a4a) (w 0x1bee2d480d68df3 0x16ba37ec4690a91 0x13e434d459f8b3e 0x84c33345af89e2)) (q (w 0x188c30646ff8416 0x1c060bb82ad0bae 0xb7616e82e30de9 0xb8e27d823d0a8d) (w 0x17660bb85a30bb1 0x49a37ac33306a9 0x14a40bf470384b6 0x1b561f986d48e0b))) (q (q (w 0xd522d5c63f0b55 0x168c2d8470789f2 0x1c26084800e8b63 0xeaa385c51f0aa9) (w 0x133c1a5470d8a4e 0x175e2eb81768e1f 0x155a388c3e70821 0xf9c381471388f6)) (q (w 0x5740be81f48e07 0x108238ac215041a 0x1b4042471788ba 0x1c6e28c853c8e33) (w 0x1c7616282c7083d 0x47c17683a707ed 0x133c0ff43a7824e 0x1c7e1e4836087ef))))) (q (q (q (q (w 0x165a390c5250ab9 0x1c2e987238c7e 0x164c2fa82708e4b 0x11da393c2ad0c0a) (w 0x1ca620f84250326 0xab400387230c11 0x1cae08683aa8e47 0x5fa396c4710841)) (q (w 0x168211cc2390492 0x1c5c29c42498b46 0x13bc28b85388b43 0x1c5e22e85388b47) (w 0x1cbe27783a90a61 0x49c04e836f0e2a 0x14e204ec049024a 0xc1c201436f8a32))) (q (q (w 0x1cc629384ee8e2b 0x101a399c3910a29 0x6cc0934735860e 0x102239bc15d036a) (w 0xdac2ae4739860e 0xdac26a85148e77 0x145239ec5650abe 0x57239fc4f506fe)) (q (w 0x12439e81b3042a 0xbb412d85648e83 0x11040248741052a 0x5723a0c505087a) (w 0x5fa0b7c1ad02de 0xc1c15247438a5a 0x9ec3a3c05f0e8b 0x1a2a3a5c6690e93)))) (q (q (q (w 0x1d2c14a82e70982 0x1240ae81ad0e97 0x1d3610a843d0882 0x5f40da81b30139) (w 0x2761b5821502ba 0x12428285150e9a 0x13cc299843f087a 0x1a0dac7410caa)) (q (w 0x16822cbc5990b2e 0x13cc20f459989e6 0x1a423a7c26b0e9b 0x133c1a447418e82) (w 0x6b413447518402 0x9ac1a641ad8366 0x48a3a9c4f3084a 0xb0429c47558216))) (q (q (w 0x164c31784648eaf 0x5fa3acc2ad0c0a 0x92c2a9475b82ae 0x1d7e08581188ebb) (w 0x1d42392c72502ed 0x2c42cc87618262 0x17c15245998a32 0x19f43a386668ec7)) (q (w 0x9ec2cc858b042a 0x6d432a843f087a 0x5f40ae4667876a 0x7cc15884ef0a62) (w 0xb400782790676 0x13cc024874d0842 0x14641da87168ecb 0x108409e87648ecf)))))) (q (q (q (q (q (w 0x14142a786670ece 0x14cc19f843f087a 0x15d43b2466789e6 0x1d962798421027a) (w 0x3c19d81f30b45 0x11742798049028e 0x5e42c584768b47 0x168c21282cb02ba)) (q (w 0x14cc0248765041e 0x2c43a8420f89e6 0x2c43b087528b47 0x199c10785750d02) (w 0x195421f843d0a0a 0x83e0da83b5067e 0x14e22e9c5d302ed 0xa8a333c349098e))) (q (q (w 0x1824156475180be 0x91411a817e8c13 0xd1c263853c846b 0x149439d85148ea7) (w 0x139c103473b89e2 0xfb4395476185c6 0x11d421047658a56 0x5b415a817f0ecf)) (q (w 0x15740ae852b0a5a 0x145439e836b0366 0x1ae436f84f30092 0x10fc220843d0a0a) (w 0x1cec348416d851a 0x10f4282816d0dbe 0x2c4100416d8882 0x27e04f81f48367)))) (q (q (q (w 0x1cda39dc06d0239 0x160428a836b06da 0x13c421e80490a0a 0x11cc210436b842a) (w 0x1cf6135834a8e6f 0xd1a3b4c4c90aa9 0x1644003476b8766 0x27428a45918b26)) (q (w 0x10f4024850509e6 0x162c0b6854f087e 0x424091409d8d6a 0x8543a3867082db) (w 0x83c1b5809d04f6 0x1cf4212409d8caa 0xed4058835a841f 0x164e2ba869086d7))) (q (q (w 0x1db6193827b0e3e 0x10f42ba85990d4d 0x6d43b683b5087e 0x19e22ccc655013a) (w 0x6d43b68599041a 0x16042ccc09d0d1e 0x1db62f5824c8cf3 0x157a3b7c10d0569)) (q (w 0x19e439947718a4a 0xcfc04e859909e2 0x27621e83f90a0a 0x1d2a2ccc0ad01f5) (w 0x19e6278851506fe 0x1d1c34c85cb0975 0x8540b786790cd6 0x10f4024850504f6))))) (q (q (q (q (w 0x14cc04e86550882 0x9dc212416f8b02 0x11062c5868a887b 0x19543a4858b0d31) (w 0x2740b7869d036a 0x172c10a866a8b97 0x124369409d813a 0x274199837f09ea)) (q (w 0x19ae02482948b97 0x13ba33cc109022d 0x4a40858531013e 0x19ac15982f105da) (w 0x1b0419280d10496 0x1a141e4871f06ce 0x9ec2a785cb0d1e 0x8340b7843f0a0a))) (q (q (w 0x14f204ec09d09ea 0x164a094c1ff0992 0xc24203409d813a 0x10fe13b83528567) (w 0x164e33683c90ce5 0x1a3a2e5c32d0e3d 0x2760b7809d036a 0x2140458071063d)) (q (w 0x27610b809c82df 0xdd20dac10d022d 0x894277466b8666 0x8bc29d4227844e) (w 0x1b8430e46d388c2 0xf561ea86e1855a 0x1542399c3b50811 0x4c4101474b8906)))) (q (q (q (w 0x1dd602f81688ee7 0x1aba3bbc26b06a5 0x1de63a0809d0b1a 0x1de23bdc30b0965) (w 0x3da3a0c7410aea 0xccc1ab477980be 0x130416384ba8efb 0x1e0614683908eff)) (q (w 0xd943c1c4cb0865 0x1e1e18582a48f0b 0x5fa3c4c47b0aa1 0x15823c5c237047e) (w 0x190c2fb478d87ce 0x1e3e17784a08bef 0x1e4624284870e01 0x10ca3c9c4cb086d))) (q (q (w 0x14642a84795898a 0x1e6618884108f2f 0x1e6e18883dd0821 0x11323cec3d70819) (w 0xc2c153479f84f6 0x6fa3d1c05d0f43 0x42c11447a580f6 0x19ae1be866a8453)) (q (w 0x1a5a3d3c10b022d 0xb8a3d4c69908f6 0xfc22442e38b0e 0x1eb623d87968f57) (w 0xa9a3d7c44d08b5 0x92400347b184d6 0x113c28684488493 0x17415347b38832))))))) (q (q (q (q (q (q (w 0x1adc0e586508f6b 0x1ee614083648f6f 0x152a3ddc47b0959 0x157a3dec45d0a2e) (w 0x106422147bf8e86 0x1f0e28c85528f83 0x15942b084970e85 0x1f1e27184268f8b)) (q (w 0x9742b047c98a86 0x15923e5c74302fe 0x1cfa2b1c56309b6 0x89404f45658a0e) (w 0x89627b872c813f 0x10f2396c4f70e6d 0x13dc3e4443d89fa 0xb761e782dc8e6f))) (q (q (w 0x1a2cec59d000d 0x166c00345958b2a 0x166e2e78176800f 0x5da2e7c5d102ed) (w 0x17840f741778baa 0x174630282ac83df 0xab22eac6070559 0x183415645e18c16)) (q (w 0xab630782ac8c0b 0x105a198c6150661 0x18b420b46078c52 0x183631384168c17) (w 0x105a307c62b082d 0x191429144178c4a 0x17a632085e88a47 0x17fa2d3c6410b4d)))) (q (q (q (w 0x190431a45ff8c82 0x166e320859a8c2b 0xcc22e8c6410ba1 0x190420b43318c82) (w 0x16fe32185be882f 0x173a2cac6430b29 0x190c2ea45cf8c86 0x1836321860c8bab)) (q (w 0x17222e0c63f0b81 0x18fc2fc45c98c7e 0x180e31f86028bf3 0x1a303c63f0c0d) (w 0x18ec0bb40078c76 0x178631d85e082ef 0x17ea2dcc6230b71 0x188c30d45fb8c46))) (q (q (w 0x188631186208c37 0x18122cec6230b39 0x17cc2f846058c46 0x17162f985c48be3) (w 0x179a2e6c5f30b99 0x17cc2dd45e78be6 0x177e2f985de8b77 0x4d40f681eb0e49)) (q (w 0x165a2f9c20303fe 0xd9c19786238506 0x9ac1ac462586c6 0x18a623c85528c4f) (w 0x18ae19583290e45 0x7fa316c307054d 0x63c38246358e1e 0x158231dc5490a8e))))) (q (q (q (q (w 0x7540bf463f8a4a 0xf1438541df83be 0xbfc18282ac8c83 0x8a60f8822885ff) (w 0x190e13481df0a52 0x149c1f583390e55 0xcec07280a28c8b 0x28e05d810903e6)) (q (w 0x7ce06c80070b59 0x1c16302863108cd 0x18fa385c3ad068d 0x5d4128470f8a16) (w 0x96c3484175849e 0x9461f482b4849f 0x1c3a392c077024d 0x1c3e2b783f304b6))) (q (q (w 0x1cae27d80cd06a9 0x1cfe25587bd0aa1 0x12aa3dec56f0c7d 0x96c13447c988ba) (w 0x1c9607387248f9b 0x1f3e03b806f0109 0x3e2182c3050811 0x11ec25547d180be)) (q (w 0x166c2f182308fa7 0x1f5612582688463 0x14f23ebc3f106e5 0x39c00747d98a3a) (w 0x68c2a947db81ca 0x68c2ab47dd8342 0x15bc37b47df8342 0x1f862cd85da8def)))) (q (q (q (w 0x174430841cf839e 0x1f8e10e84d08c23 0x3ea3f2c039086d 0x1f923f3c055015e) (w 0x161434547e5806e 0xefa3f5c68f0fd3 0x17842cb86190152 0x9342a947ed8c12)) (q (w 0xe7404883308fdf 0x161435b40918686 0x15e435c43438ade 0x1d821a1c3430d6a) (w 0xccc1ac476189f6 0x1fce17d82a48fe3 0xa9a3fac05f01f5 0x3341ac47f78612))) (q (q (w 0xf041b947f98666 0x7a432347fb84f6 0x18e424447fd8d16 0x200629085528fff) (w 0xc54248828d05ed 0x9a218ac3f100fa 0x15e412d87c503c2 0x20160c587589007)) (q (w 0x14f2244c63d0911 0x14a42a548078a36 0x202e12c87c49013 0x9643df480d8af2) (w 0x1efe2bc81e103ae 0x15420f4c1e904d1 0x1fc045480f88f2 0x204613d837280ff)))))) (q (q (q (q (q (w 0x1812409c5290a89 0x182240ac3cb078a 0x1c2a40bc3cb078a 0xfcc34f470b8652) (w 0xccc1bf83549033 0x7840eb817e9037 0x207e13d837a903b 0xed4347482181a2)) (q (w 0x110c0db815c9047 0x2fc1ab48258892 0x209e0dd849e817f 0x472414c33b001d) (w 0x1ec044482b80e2 0x1dc04241d983b2 0x140c2b88514905b 0x1fde02d87f6905f))) (q (q (w 0xbec15082d9080d 0x20ce2fd86309063 0x20d616b82d30865 0x1d0622187410889) (w 0xa5a41bc5030a9e 0x4ac159483985de 0xd5e27a83568567 0x13ba41dc5830a85)) (q (w 0x123c3df433d867a 0xfc14b47bf8a12 0xf601e87aa807f 0x47a3d5c56f0ee1) (w 0xc34259483d80f6 0x21061e08402907f 0x210e23e827f0865 0x211626984dd0849)))) (q (q (q (w 0x10823c9c7930d75 0xd62423c46d0286 0x274222441d883a 0x1064210409d8886) (w 0x114420c874c9093 0x213619983769097 0x12b2427c2430db9 0x106404e48518382)) (q (w 0xd22429c50508a2 0x35412448558162 0xab4312885781a6 0xb7417248598c12) (w 0xb96240827d05bb 0x158242dc5c10c11 0xdf437a485d8aea 0x217e02d87a08deb))) (q (q (w 0x10123c3c05b0f0d 0xd22430c3af0786 0x1f0a431c39b0742 0x1bf2432c4790496) (w 0xac1aa48678b0a 0x151a434c4f506a2 0x125c2b1486b8486 0x158c0de8126892f)) (q (w 0x21be27e835490db 0x1b52438c31d081d 0x150a36ac3330702 0x158a439c46909ee) (w 0xdda43ac49507c6 0x64c0a448778a1a 0x21ee121854890f3 0x21aa43ec58f081d))))) (q (q (q (q (w 0x22062b7887f89ee 0x158a441c3e70ac5 0x152a24ac49507ea 0x9042a2488589f2) (w 0x151623984f70a4a 0x41a378c0d10de1 0x7e060811d003e 0x221e1ba82ed06ed)) (q (w 0x2226283837f06e9 0xdd2445c4510a29 0xdca446c371008e 0x2232447c0e7051e) (w 0x2246283833306fe 0x141c1c185890a29 0x225623484209127 0x222e28284f31115))) (q (q (w 0x158244bc4750291 0x209e281855d104e 0xd52147c28f06f5 0xccc1c084f90186) (w 0x136c272888c9133 0x226e23d87c2911b 0x130a44ec23b022d 0xcdc1aa489f83ca)) (q (w 0x204e23488129143 0x10920ccc19908ed 0xf5c38648a38832 0x229627c884e8e1b) (w 0x232453c30b0961 0x101a046c31b00e2 0xfac1ba48a98782 0x21e420f48ab8672)))) (q (q (q (w 0x21e626c84e9084a 0x1bf2456c2f9081d 0x15ac2a148af8b06 0x22c627b852508d2) (w 0x8a2459c4f906a1 0xa4c414422984ba 0x20a6286837306ea 0x22d605c80c1001d)) (q (w 0xa5245bc5090885 0x22e622284470a1a 0x22ee161839b0559 0x522373c3890dcd) (w 0x1d340c888bd805a 0x1bf42a184e30842 0x54a45fc57d08d2 0x23062198437034e))) (q (q (w 0x230e15280f1080d 0x231612185850a91 0x20260bf82391011 0x231e05580b30491) (w 0x1c323a9c3b50ea5 0x88c0bf470d8672 0x151c2a181970447 0x6412488ba9193)) (q (w 0x7f429e81ff0a76 0x233606f81069197 0x127a467c22f0a79 0xd8a24fc1bd05ea) (w 0x70413446f38de6 0x123c284877091a3 0x235616082a091a7 0x235e23c83c10ac5)))))))) (q (q (q (q (q (q (q (w 0xdea46cc2cb04f1 0x1e2246dc56709ca 0x154246ec5190792 0xd6a46fc5190792) (w 0x119429d48e1876a 0x111c17388b891c7 0x239614c84029173 0x1d1a182c3b30609)) (q (w 0xba420948e78502 0x23a622b851485d3 0x128a475c3b50251 0x23b625d84c305d6) (w 0xccc27c837d06a9 0x666167819891df 0x222240dc4f51035 0x15bc2a248898666))) (q (q (w 0x234e2b588d28a8b 0x2723fcc5010ff1 0x140c42e409d8a0a 0x204e27b881290bb) (w 0xb9245fc4f3117d 0xabc19042e5879e 0x137422543218646 0x115c45f4323888e)) (q (w 0xb9617e82e4888f 0x462225c2430c85 0xecc15644dd859a 0x139420e4643875a) (w 0x91c2a385490ec2 0x13c0b3441d819a 0x15b4390476182a2 0x23c62be86fc917f)))) (q (q (q (w 0xa0419780d306c9 0x23d61c9840c91e7 0x189a47bc2810865 0x189e1b082a1064a) (w 0x11ec1b280370871 0x1814124860f0506 0x23e626582e5055a 0xd2247dc56f10f5)) (q (w 0x34c1b148fd8996 0x175430e83d291ff 0xee43ab83469203 0x16442d280b49207) (w 0x24160c08138816b 0x15662ad855909dd 0x100a174c2e90819 0xf7c1bd455b876a))) (q (q (w 0xc5c20749078a16 0xe741d084029213 0x67c0d384b09217 0x243e1be88b2921b) (w 0x1c123c6c25b0f19 0x244625584b1030a 0x45c0dc81950445 0x4860918121022a)) (q (w 0x2c1f080e51051 0x147c1e68550832b 0xf341e787008373 0x15360f5854c8447) (w 0xc6618c83130569 0x244e20382bb0809 0x1a9248ac2fb0e01 0x1962330c6610702))))) (q (q (q (q (w 0x1966330837f071a 0x198634983870cad 0x1982352c5e10c31 0x170a32cc50f0cb2) (w 0x54a330c1370b3a 0x12c248bc5d30b92 0x14143594919860e 0x9f4150491b8a06)) (q (w 0x1174428491d85f6 0x247e1c2841290a3 0x24862e886170775 0x7f40ff80190cc1) (w 0x65c0c782688cc3 0x154416a84aa831f 0x231c30541978902 0x1bea491c2810506))) (q (q (w 0x23c05a46fb8b2a 0xf1c1e18608924b 0x24a61368722924f 0x1b023cfc14b0f3d) (w 0x113c222492b8792 0x24be3038608925b 0x344498c0b101ed 0x24d619386ba9267)) (q (w 0x157a49bc4610e01 0x175a2afc5750a06 0xa041504939845a 0x10402281269277) (w 0x24f602f87b08083 0x107a49fc02b04f1 0x134245ec421117a 0x181c2684941865e)))) (q (q (q (w 0x251628487aa9287 0x251e0238043024d 0x1aea487c333121d 0xa043c949498d8e) (w 0x252e02f816a8f27 0xfe1bb803f020d 0x18f21bbc0ab0df5 0x11fc380463d8bb2)) (q (w 0x253e28c853a929b 0xc1c14088c306cd 0x1aec26588f69187 0x254e1e0879692a3) (w 0x255618383c90805 0x4a24abc0b10c69 0x10c14b49598456 0x2576014814892b7))) (q (q (w 0x257e134822b03fd 0x1c8a4b0c3af0805 0x7ac0fe4963814e 0x259e242855092cb) (w 0x166c31749698796 0x25b60f681f292d7 0x1022308c611061d 0x25be18082a7057e)) (q (w 0x25c62eb85b9025d 0xa9a3b6c5cf0ed9 0x6940b4497380be 0x146c1cd853892eb) (w 0x1474116853a92ef 0x25ee24185d292f3 0x12aa4bec1830e01 0xef24bfc4b1030a)))))) (q (q (q (q (q (w 0x102230cc5e10c32 0xe5438349818766 0x261615d84b29307 0x12aa4c3c45f1241) (w 0x262622f85390576 0x1e5623d87950851 0x24324c5c3271205 0x161c43d498d8616)) (q (w 0x2646065843e931f 0x8ca4c9c4c50869 0x10d24cac59b0bc6 0x14f221ac1a50352) (w 0x62c2594997876a 0x13c06a80f69333 0xb7c16a84b0809f 0x249601c89249337))) (q (q (w 0x267619386c306c2 0x18fa4cfc2d906c9 0x61c2eb49a18ada 0x26961cf84d09347) (w 0x201a4d3c2db0f2d 0x8840f748078762 0x5ac0cf81549353 0x149417149ab82ce)) (q (w 0x26be3488687135b 0xf1c07a88570c85 0x26c6193834907fa 0x26be1e183cd135d) (w 0x15824d9c03b02cd 0xf2412786910ade 0x138427382e30d0e 0xf0427d8247040e)))) (q (q (q (w 0x26d630b83bc848f 0x134409c817303dd 0x171c2e1839f1356 0x182c02f827d10b2) (w 0x34c42b85950b3a 0x7be15f836101aa 0x1c04317851d11c5 0x552471c3b10ba2)) (q (w 0x241409c816902e2 0x9bc0f749b79356 0xd2c36181f7126a 0x1a1a0f7c3270692) (w 0x8ec13486910af6 0x17344d549b9849e 0xa044db49bb855a 0x16542ce85c70b86))) (q (q (w 0x3540f780af01de 0xc9c361836101a6 0xb5415641ef83ee 0x26f61af88570ec6) (w 0x26d24dfc42f09a1 0x2442471c5d111c6 0xf3c2e849b588f6 0x1b941de86910c2e)) (q (w 0x26fc3e149c18a66 0x1c04471821b043a 0xf4c0e581c70a32 0x16ec30f89ab025e) (w 0xc9c15685e10b9a 0x5ac0b3819f07fa 0x270434789b9079e 0x1f9c0b581c107fa))))) (q (q (q (q (w 0x218c4de8017003a 0xd2c15f804f03de 0x71e3bc83270692 0x4e40c484af0ff9) (w 0x704035816b0106 0xf3c11d89b9023a 0xe6c15682d505be 0x61c29f406b83ee)) (q (w 0x7040b581390312 0xf344d7868f1372 0x249c03589bd0746 0x1b6c468406b83ee) (w 0x4c40a1858702d6 0x8ec34782470d0e 0xdbc16083468107 0xc9c1e980830772))) (q (q (w 0x1022041c2ab0552 0x20c32183470572 0x18742e1806b0552 0x16542ce82490b2e) (w 0x2bc05281ef064e 0x3bc07680d50152 0x148c268406b838e 0x171c2e189b68107)) (q (w 0xa0c09cc5950b3a 0x2a41b2805f0502 0x7be19381f7015e 0x91e34786e50d21) (w 0x148e0b3890502d1 0x1ae0e3806b03dd 0x71e1b2829b01ed 0x26c41fe801701f5)))) (q (q (q (w 0x7be193834b0692 0xd2a08fc10b023d 0x19a20e3c327038e 0x2c433a406b80d6) (w 0x1e5c16d87008a7f 0x200c11f87c48c3f 0x171c21989aa8ef3 0x67c38085cf05be)) (q (w 0x862219c16702d6 0x1ae035850f01d6 0x1e5c36081a90c3d 0x1f162bd88f48c3f) (w 0x196c33289ad0cc5 0x97c3b847e78ca6 0x23d23b8c5090936 0x171430547fd8aee))) (q (q (w 0x16f42e489b69007 0x1132468c5d10c12 0x154432e8479035a 0x11cc32f817f0f12) (w 0x145c29485490dfa 0xb8c2c384db09c6 0xc9c1b0827b047a 0x16f42e689b6835b)) (q (w 0x2342171c4170c16 0x24c17184d1073e 0x9f439141398272 0x82c33a42e384de) (w 0xa1c0a7870091a3 0x26b610f84d091c7 0x9bc13e829b0271 0xe415f83270d76))))))) (q (q (q (q (q (q (w 0x198c37286648273 0x149444046538ca6 0xd8409c86c28dcb 0xc9c1a4834b064e) (w 0x4c00c816a8273 0x26be10586549103 0x6b610581ad0cb5 0x1e5c16d84311375)) (q (w 0xe433183b90762 0x640d6820b02ce 0x4e4035899d0026 0xc9c1b081f70d86) (w 0xb4c16d84aa835b 0xd8401c86fa9363 0x24924dbc6c3064e 0x1b0c1a383610036))) (q (q (w 0x249609c806b064e 0xdda0d6c1ad03ee 0x60c10149b98166 0x147c15649bb8266) (w 0x26f62ab855505b6 0xdda4dfc18502d5 0x1b0c19383610072 0x6b433a43778166)) (q (w 0x27060358654835b 0x174a457c8af0d15 0x1d2c2aa86070436 0x13dc2a3851709a2) (w 0x4cc11588af0502 0x26dc0f6820103fe 0x1d2e193858706c2 0x22bc2e3878902a9)))) (q (q (q (w 0x8ac0c1819f0b9e 0x5ac0b384c903d6 0x4d400b82010406 0x1b0c1b080390e96) (w 0x22ba3a5c3270696 0xa044d548af8486 0x2cc37d49c38536 0xddc3a549c58072)) (q (w 0x1d2e34381ad00d6 0x1a3c1d8822d0c3d 0xafc1b081ed03fe 0x187e19383490696) (w 0x26ac21887970465 0x174c2cd85c90bc6 0x5ac0f5819f1376 0x5c100820302ce))) (q (q (w 0x1b0c1b08039026a 0x187a4e3c3270696 0x26dc0f682010266 0xd8401c89b9138e) (w 0x12a30fc6c3064e 0x187c0d649c980ee 0x26aa0d6c06b0e96 0x16b42ea83790d7a)) (q (w 0x17244d543798b52 0x16a60b385d311c6 0x1c2c1d9837901ad 0x4c00d8019068e) (w 0xc9c1b08039133a 0x1ac09c86c3011e 0x86c2aa4379835a 0x179c119461f8a42))))) (q (q (q (q (w 0x9f430f83b50c86 0x4cc4db81ed03fe 0xc9c1a48361026a 0x7b44e389b68bcf) (w 0xe44dc85e70402 0xde4361832706c2 0x1aaa0d6c1ad00d6 0x11a435b82390df2)) (q (w 0xde613584f70e6e 0x7140b481a7095d 0x123c20c88b6895f 0xde434745e7889e) (w 0x174c0ce84af0686 0xec4268846703d6 0xb8c14c860f073e 0x167414d86330502))) (q (q (w 0x4d409982490b2e 0xa6615f83270262 0xd2c2ca85c71385 0x1b0c19383610072) (w 0x178c1d882328537 0x26ec0cf859b0b52 0xa6c00b816702d6 0xa64100820303d6)) (q (w 0xe41a4834b057e 0xa66361832706c2 0xef430b827d0ba1 0xa04497429b857e) (w 0x14d4268837984fa 0x1a4214dc2bf0536 0xec434784f70dba 0xe7e11583270536)))) (q (q (q (w 0x9f41bc86050105 0x7b41cf81fe8107 0xd841a4834b0532 0xa660d68139064e) (w 0xe7e0e481c50ba5 0xef61dc83b10c11 0x1f9a233c22d12c9 0x23c4e246bd91a2)) (q (w 0xa6403583768df3 0x1c2e04786fa86ef 0x1b0c19383610072 0xab42e681548e97) (w 0xec40aac27d0502 0xd1c0cf86bd0772 0x6c00c888102ce 0x6b4035874b0026))) (q (q (w 0xc9c1b080390532 0x150200dc3770d86 0x23941a342998582 0x20c4d681fe86ef) (w 0xc9c1bc82e303da 0xecc32188c70696 0xddc13e8327075a 0xc9c36183610072)) (q (w 0x20c1da83768107 0x6c0d6832706c2 0x19fc458867c8107 0x82c32943778d02) (w 0x2674009862d06ee 0x20c09c834500d6 0x6e0d6801b076a 0x6e00d80831249)))))) (q (q (q (q (q (w 0x20e29288730d15 0x20e041856b0d15 0x1bf411587730e6d 0xa0c171413988d2) (w 0xd44d941ad84da 0xdc01981668417 0x1a3a105c20b06ca 0x2312041c6910106)) (q (w 0x22bc355437788d2 0xf241bcc68f06ee 0x12ca041c01b0106 0xb0c4c2456b8582) (w 0x194e4cd839b0c32 0xbfe17f856b0559 0x1a422b5c2c10e09 0x2144134467f8ade))) (q (q (w 0x158c23c82430dee 0x1a4427b856f049e 0x20c00d868f0782 0xd2c15f86188d7b) (w 0xf341e783270692 0x1bde35e801b0792 0x13440e285210445 0xdc09981f902d2)) (q (w 0x231c1b2820b00a6 0xc9c47c82ad035a 0x2ac05983cf079a 0xc4c3b7473784da) (w 0x191c2c3840f022e 0xadc0e586870486 0x1cdc1a386190ca6 0xf0419386f7014a)))) (q (q (q (w 0x6c1e783cd0792 0x20e34780830d7a 0x7b417186fb06c9 0x1e4421c42e3864e) (w 0x181c30e814f07a6 0xf4e30485d50e02 0x182c21c81610549 0x58c0b081aa8c3b)) (q (w 0x17c42ec8175054a 0xb8416f83cf0c3a 0xa6c26883d305aa 0x7fc099822d0a6a) (w 0xee41da82e30402 0xc9c1a588630692 0x7140e1830e82c3 0x184c0a682a502d2))) (q (q (w 0x1754380828300a6 0xd9401982a482eb 0xb8616c81ab85aa 0x82c09981eb02ea) (w 0xa6c0d5817485c7 0x4cc17181ff045a 0xee41da81610416 0xc9c1a588630692)) (q (w 0x67c2d4843282c3 0x5ac26681eb045e 0x5c100820302ce 0xee40b08001026a) (w 0xc9c1a4834b10c6 0x1bec4e1836482c3 0x7e410585950b8e 0x5d605580b3064e))))) (q (q (q (q (w 0x165c1de86fb133d 0x2ac05983270416 0xc9c0fc8175068e 0xe8c268417582c2) (w 0x1bec1b281ad1246 0x6ae19380ab0166 0x142420c848f1259 0x5840ba81aa8537)) (q (w 0xc9c170890082eb 0x7ec38d88070532 0xc9c1a281750416 0x1ac00d808302c2) (w 0x18c43a284648357 0xb04302828300a6 0x6ac1e383c30a82 0x5d4105813303f6))) (q (q (w 0x6c0418161068a 0xd920bac32700d6 0xab42d682d901ae 0x2cc19388c7000e) (w 0x14c15140078156 0xee400380d78506 0x5840ba83470736 0xc9c041801b00d6)) (q (w 0x20e12386748037 0x107a0b0c3c70d0d 0x160c345417589c6 0x26bc33a41ab8d0e) (w 0x107a00dc01b00d6 0x11cc0a4406b889e 0x1ae20c806a8417 0x123200dc15f0035)))) (q (q (q (w 0x91e25584b30346 0x12ac24681c50965 0xb860c584648533 0xb8e0d381a50f85) (w 0x6c377853f06b5 0xd1610489c0861f 0x6c334430f861e 0xc3e187835b8426)) (q (w 0x19521d1c25f092d 0x10ce33a83d38162 0xba24bc7e51181 0x114c451402f80da) (w 0x196c058867a8a7f 0x18fc24d88c88a83 0x127c09345a9917e 0x5fc284825d0ac6))) (q (q (w 0x97c43645ad8f96 0x197c058867c8c27 0x16b630985ac8c3b 0x184e00780730569) (w 0xd161a2801b0dfd 0x14fe27f813d0a7d 0x19d231fc07b0109 0xed43434345868a)) (q (w 0x7bc32a4653861e 0x7be1a281f70866 0xafc1cd81610c31 0x7bc2a083270696) (w 0x194c1a281f7061e 0x7be085817e82c3 0x8e408e811700de 0x5861ad8160861f))))))))) (q (q (q (q (q (q (q (q (w 0x143c1ae833f0f89 0x4da0b0c1610782 0x14ec2c881890b7a 0x7fc10184c9003a) (w 0x2c406a80d312ae 0x142424f46538036 0x15b438187bd0ac6 0x19ee3fe868f04b6)) (q (w 0x586348835b02c1 0x270433ec2090ce9 0xc9c42a86ee8d7b 0x1b9434746f78036) (w 0x1af635e86f7076a 0xc9c1a388e506c1 0x12dc256866e8dcb 0x70426987ab08f2))) (q (q (w 0x23ec13486dd08ba 0xed4338856f0486 0x58400d825b0dca 0x152200dc6bd0426) (w 0x42409046718322 0x6e00d86868243 0xec432a80d30359 0x584361834b0692)) (q (w 0x1af61a283d3064e 0x3441ae83e70cf5 0x1b0c287833f0d7a 0xc9c1b0801b02c2) (w 0x6e348835b02c2 0x4820b0c47f0961 0x4412440db81b6 0x11fe13789288243)))) (q (q (q (w 0xa8a33dc4830aa5 0x1af614183650066 0x198a372c2bb054d 0x1c1dc840d0b0e) (w 0x1af41a580b10a82 0xf041a281f7064e 0xe4c00d83cd0792 0xd6c19f850f06ba)) (q (w 0x7f2003c327068e 0xc4420743478312 0x120c25646fb8b06 0x1a2c2c788f48dff) (w 0x14dc2eb87dd0dfe 0x71c329822f045a 0xafc30c86050a32 0x1a1c32a843310aa))) (q (q (w 0xc9c1ae833f06b6 0xf041a281f70a1e 0x6c1e783cd0792 0x2c437c4007800e) (w 0xc9c361834b06c2 0x5d20e3c007068a 0x21cc22c846909ee 0x6a40f5824c82eb)) (q (w 0x26f430585ed09a2 0x215c2cb851f0372 0xc9c13781ad0502 0xafc00d80d501a6) (w 0x19541b086c3038e 0x1c193834506b6 0x4da003c3450dee 0xaec150401b830e))))) (q (q (q (q (w 0x71e40e8268835b 0x6a415dc18b0461 0xd6e19387b8868b 0x11122f6c13b0e59) (w 0x1d0c11446198926 0xf9415a422982fe 0x1bde1f286fa8ca7 0x5fa37cc0630f9d)) (q (w 0x1f7437f46fb88e6 0x108401588d88dff 0x11ec47b402b884a 0x1be60ee86f88e6f) (w 0x21723a5c45f126d 0x9e4394476f84b6 0x1eae07982a68ee7 0x1ef6093849f0acd))) (q (q (w 0xd2a3e2c01d0c69 0xec438047cb88fe 0x25ac23247cf8772 0x156e183855a8fcf) (w 0x9e23fec47911ed 0x9743aa4851862e 0x215618b841284bb 0x255a42ec3e70819)) (q (w 0x43408a486d84d6 0x34c19387ca9103 0x83e098820e8f97 0xa920e8c1d10c75) (w 0xfd415a43098612 0x42419e48a387da 0x203c04e433d813e 0xbb4173840e901f)))) (q (q (q (w 0x22be021829485db 0x1952458c4510d11 0x151412c48bf842e 0x230610686748a8b) (w 0xe7a223c1f7088d 0x7ac4d5816b0b92 0x1b0c06a842b0366 0x1064345820f00be)) (q (w 0x13c422380b1064e 0x24c406a87ca841f 0x83c1e783cd00be 0x83e33484510162) (w 0xf3c223c3cd08fd 0x34c15189350d87 0xa0402f87b901aa 0x19a410783270d12))) (q (q (w 0x83e45f82151182 0x90c29284f10a8d 0x83e10785810d22 0x1b6a3e5c05f1261) (w 0x6440a448c588de 0x83c003868c918f 0x107c1058424841f 0x114224420b89ee)) (q (w 0x204e409881c91b3 0x251244ac4f71129 0x15162a282390936 0x238e33782130cbd) (w 0x9a20e3c6db038d 0x239627b81d183a2 0x23d625d84930471 0xeaa47cc46f02fd)))))) (q (q (q (q (q (w 0x63421043ab821e 0x149c15a418d917a 0x2126227884891f7 0x203e2718517101d) (w 0x150a37dc5290df5 0x138c45e492388e2 0x1bec2a445438a86 0x82a37dc2390a8e)) (q (w 0x19c4396492584f2 0x11f44a6467188e6 0x24a609981fc8e5b 0x5a239dc0c10e75) (w 0x13fc20e492d80a6 0x1e362bd878c883b 0x8a2491c4f71245 0x13dc37d4229846a))) (q (q (w 0x1de612d87788df7 0x36a0aac28302a9 0x15e43bc40b98172 0x1de6173844281b7) (w 0x1c8e18180590e45 0x151c2a4852911f1 0x16c07d48f98472 0xcf6086833c926b)) (q (w 0xa8a49bc18b0959 0x268a391c2a10e46 0x18f424649458b3a 0x48e08681228c7b) (w 0x41a4a6c1350401 0x126441b495780ca 0x1d0241bc41908a2 0x22f24b2c2b5093a)))) (q (q (q (w 0x64620c88490322 0x25ae27184d70a8d 0xd8a4c2c1ed0401 0x15fc373499d81aa) (w 0x268e189840a933f 0x26be05e83370e0d 0x141434186e70d0d 0xad236cc5330db2)) (q (w 0x152424e852708e2 0x160412186fb0a8e 0x16bc22886d910a6 0x151436e45af841e) (w 0x1b6624984c08a8b 0x18ea2d7c5af0d19 0x216231dc26903aa 0x15c17d829d0b96))) (q (q (w 0x16bc28782188b97 0x23e40eb82688b5f 0x544a246e78486 0x4d44d548538436) (w 0x1b4065811c928b 0x26de03e81269367 0x26e60c481810965 0x26ee2d782150d19)) (q (w 0x16a24dec5450d21 0x1494284856d07ce 0x1b6c12188e48adb 0x161c22984190bda) (w 0x8040d488528b53 0xcbc363803503fe 0xd8c1b386d10de6 0x3dc45286910792))))) (q (q (q (q (w 0x27222f6c20f0d06 0x106426f8159007a 0x26bc13d8351001e 0x18b41ca82a504d6) (w 0x13e4287835d060e 0x1a0c068868708a6 0x191c12189b3041e 0x83c341812b01e2)) (q (w 0x1a2c2d486870bda 0x17b627c89bc807b 0x161443d88c50dcd 0x83c34184f9007a) (w 0x101c48985ca807b 0x17b41e4803d01f6 0x19d434185a90d0e 0xf62d7820f1376))) (q (q (w 0x19522d4c1eb03fd 0x2f433c403d807a 0x15fc1c4888a8b5f 0x17b633885428b97) (w 0x112422282ef0569 0x149c1ac875b04e6 0x13e426d84e50a52 0xad2177c4530832)) (q (w 0xb6c3ff467184e6 0x18961b386f30c4a 0xbba33cc05101f1 0x90c4c7854708e6) (w 0x29410c84f90d0e 0x90c37e42ef807a 0x151c27289828da3 0x13e4052835d0486)))) (q (q (q (w 0x1a0c01e82ef07f2 0x161c34342ef841e 0xc941b146e785de 0xe5439a870701da) (w 0x161c34580a506ba 0x1b9c34183c90b0a 0xbbe177803d041e 0x17c31683950eed)) (q (w 0x1d6e15c82a28dcf 0x1b1a33cc0d50cf1 0x189437983630352 0x172e2e586868c4b) (w 0x90c2a388b1101d 0xf242c084f10856 0x83c34182ef0b96 0x172e452869085df))) (q (q (w 0x13dc2b646c785de 0x83c363869f0d2a 0x22ec123456d85de 0x9241b187390c6e) (w 0x1af407780f30b2a 0xc94135862d123a 0xc1c1ca870706a6 0x29c05680a506ba)) (q (w 0xbbc21586b707f2 0x1a0c452856d007a 0xbbc3484247841e 0x15b412d88d28adb) (w 0x259437d4247848e 0x47429382cf08a2 0x90c43d854712d6 0x141427885330dbe))))))) (q (q (q (q (q (q (w 0xbbc01e80a5048e 0x1dc411c8546807b 0x91e2b4852509e2 0x1a0410788a50ced) (w 0xd8a01ec03d05de 0x2da177c3cd065a 0x25ea05bc5910b4a 0xc0c25984b108c6)) (q (w 0x1952231c609073e 0x23c05b403d807a 0x15b6061803c816f 0xd4c2c382e90ce1) (w 0x15b41c58707066a 0x12222b6c687007a 0x11bc0e344898bb2 0x71e2a385490a52))) (q (q (w 0x20ba237c20f0d05 0x113c0c845a588ae 0x13e40e3419188d2 0x19de2658360838f) (w 0x19c2340c33509dd 0x5d643981750a4e 0xd6235ec05b0611 0x12521acc42712ba)) (q (w 0x235c3c2449584b6 0x1b7e27288b28d8f 0x1b7a26dc4db133d 0x13e42a485470836) (w 0x139449182b48dbf 0x136a379c6711166 0xe2427c85470dbe 0xc441f2841089b7)))) (q (q (q (w 0x1c1e05280f68dbf 0x19ce27c86dd0ce5 0x1b7612184f90dc5 0x1adc3db883f0ca1) (w 0x117423986db0c76 0x19cc36e84f90a92 0x1aea339c6d10486 0x1f5236ec789098e)) (q (w 0x12cc2aa87718382 0x15242a3845d0a2e 0x1a2c27c83c9060e 0x19ce12186730da2) (w 0x1eec22e845b0a85 0x150e28784f90856 0x90c27c86e30d5d 0x1dc42a946af8ce6))) (q (q (w 0x15b4354847b0a86 0x15242a384730a2e 0x1b4433986ab09f2 0x150e20e86af0486) (w 0x215a1dfc6a5077d 0x1542cc467380aa 0x15bc2c9873480ab 0x150c2c2866f06ba)) (q (w 0x16142a1459387f2 0x9c2337c3f90b33 0xc1c3a282a100b2 0x12340b887048d4b) (w 0x18dc35282810532 0x24442e885d50bea 0xc1c345448d860e 0xd0a337c66f080e))))) (q (q (q (q (w 0xf241e383c3091a 0x150c10785330cde 0x19fa246c59307f2 0x150c24689130792) (w 0x16dc096448d87f2 0x18b43d180590b2e 0xcbc1df82bf01ae 0x88426840d7865a)) (q (w 0x16cc30685e9049a 0x886075812d0b6a 0x109c211841908b5 0x5ac135845d0262) (w 0x72c02e87b50966 0x187c10188d0884f 0x4b438585b50b9e 0x120c0e4816300b2))) (q (q (w 0xafc25584b30c5a 0xd8414183bf0586 0x100c17280d706c6 0x14cc10780eb060e) (w 0x6e40d4822082c7 0x109c0b1851f0c82 0x1a4417286dd01ae 0x14cc3f483070806)) (q (w 0x123428784f9041e 0x16142b786ed01d6 0x12a0b1c3f90a86 0x18406f89470082) (w 0xc3c007825700f6 0x90c06189b30172 0xffc1a184270ca2 0x16140b183c10792)))) (q (q (q (w 0x143c27c85330ade 0x1bb424683f90a86 0x17442d9812c8083 0xfe43f485428097) (w 0x58e066803c81bf 0x199446186e70d66 0xd42110c3f906ba 0xc1c19280d7127a)) (q (w 0x110c20d888481af 0x11e426f84e506a6 0xf439f872b019a 0x13e432e82430832) (w 0x26440668878861f 0x9ac1a8816308b6 0x9ec18789730dce 0xb9436e80d706c2))) (q (q (w 0x83c29984030442 0x19a4183858509f2 0x143c1ca85430ade 0x1b9a06bc3f906ba) (w 0x17c3a3835f0e0e 0x19a406b83c90cca 0x12342a1856f01be 0xfe41ae850f0082)) (q (w 0x132c24b83668083 0x10206bc6bb0502 0xc0415640df8426 0x17244b4860882c7) (w 0x1aec06b84c7065a 0x8862c2889e81af 0x88425d82eb02e9 0x11a422c858503ca)))))) (q (q (q (q (q (w 0x9c2110c04102eb 0xc3e15282a1002e 0x106e18785f9124d 0x922246c019026d) (w 0x1bba24bc0ad014e 0x137e02084bb82be 0x244c0af80d70d21 0x1ac206bc8a50082)) (q (w 0xf406b82210e6a 0xf242e540d781be 0x35e020820901ae 0xf4344847b0e7d) (w 0x74417c82090fd6 0x18c03b86db0116 0x1a4400783c90df2 0x22944d985af03c6))) (q (q (w 0x13e429982430c8e 0x35c09580df0082 0x1bdc338404189be 0x138c2a4824106b2) (w 0x11a441d84e50a4e 0x8f42cc858309f2 0x166423485830a92 0x37e140875081af)) (q (w 0x17b20e8c0410d0d 0x103c20a82f90f92 0x1b7423d83c111ee 0x9ac19288b28413) (w 0xbe41e082a10d76 0xa041c58413081a 0x197c10486908443 0x82645284f90442)))) (q (q (q (w 0x54415681210415 0xb9447b8439082a 0x23cc3b1826b0572 0x11ec0dc828101be) (w 0x229410486910d16 0x143c06b845b0d12 0x7442c3866903a2 0x35e0e88587083a)) (q (w 0x23fa090c3350ec9 0xa243c24209865e 0x12ec06b420b81aa 0xc0c02b82a48443) (w 0x54c2e385d50b2a 0x10e42628553034a 0xb9410581b911ee 0x23cc2e5868b08f6))) (q (q (w 0x8840ba815f0502 0x15b206bc68901ae 0x161c20e80d70082 0xc1c255404183a2) (w 0xccc1be837081af 0x5d624887c082a7 0xd420dcc4510885 0xfdc1a441d18ce2)) (q (w 0x9061f289a28443 0x19da144c2c108c9 0x5721acc83505aa 0x57622284430092) (w 0xfde07c88210549 0x7fc019805712d9 0x1e3225dc0f501f6 0x11e43d744df8a16))))) (q (q (q (q (w 0x8c03a454384f6 0xdc2011c119022e 0x13dc212884509d2 0x13a61f0840c8233) (w 0x155a2b6c587070a 0x22da2abc3cb0902 0x26822b7c499051a 0x6e22c9c50b07be)) (q (w 0xa6a0dcc5050832 0x24a214dc5e70092 0xebc1564599845e 0xcc00b862a8b8f) (w 0x3d407d834d0692 0x140406686f48067 0x138427683708b97 0x11be237868489c3))) (q (q (w 0x1b72276c30b084d 0x114421245e98792 0x27423c88de884b 0x18361e087928bdb) (w 0x19be19683cd0d75 0x19de10780410d29 0x10e423c860d0ac5 0xafc0d6460d8502)) (q (w 0x19fe37083d0835b 0x142c17882f511b5 0xcac1a442f5824e 0x1ec43f840ab8156) (w 0x732352c0a501e6 0x117c36246af8fc2 0x14d40ff46c584da 0xba437945358992)))) (q (q (q (w 0xcb41e6899c8dc3 0x2c405383bb0b3a 0xa52371c61b015a 0x29443742ed85da) (w 0x1b161dc86c48dcf 0x112422181b70941 0xd5e1bf8356836f 0x44a224c3f30edd)) (q (w 0x2941a9411380de 0xc340e584b28de7 0xcb44bb8360861b 0xc1c1e184028deb) (w 0x1be626383648def 0x1c1e4cd84810f2d 0x2172385c0a70b29 0xedc204472b8ae6))) (q (q (w 0xa340ba473f8602 0x1d162c588e882eb 0x1d9622b846b083d 0xccc016802906ad) (w 0x110c179837086af 0x17c1fb42f38a1a 0x1dbe46c882487ef 0x2fe19b8501017d)) (q (w 0x9c219bc8b90981 0x1e7437045018572 0x106421246e18b0e 0xfac338442589e6) (w 0x60c0c082028ee3 0x106448d87408303 0x1dde072800e8e83 0x256a3d1c7db1051)))))))) (q (q (q (q (q (q (q (w 0x1e2c13447af85e2 0x36e1f980da8f63 0x1dc22d2c4f30b49 0x434092477187e2) (w 0x7260e484b2821b 0x6e4222804905d9 0x12628284510832 0x204a0dcc2270e5d)) (q (w 0x742176c1d70472 0xe9427741d189fa 0xd5404b809b06ea 0x106428684fd0666) (w 0x5d628681748137 0xe96338846b00d5 0x13be02b80510b2d 0xa6e2f3829b0529))) (q (q (w 0xbac17386cd0d91 0x145422b882685cf 0x145628184f31116 0xbb22f3c5f9061d) (w 0x9b43b542ed8b0a 0x5d622781748d93 0xbec2a882db0541 0xd414542db8796)) (q (w 0x100a366c2a1054e 0x1e5a397c3cb05f6 0x1c6c10d8539068a 0x18aa1a2c5190d82) (w 0x15e4251476b85b6 0x203225ec4bd0986 0xa4c43b47b58a16 0x49c03786da8f6f)))) (q (q (q (w 0x22a41ba4085810a 0x1f261ef86e88f83 0x22444448097001d 0x1f562c78854812f) (w 0x1b3a0e8c33303a1 0x140415146cf8256 0x13f43f847db854a 0x22603b80888fc3)) (q (w 0x7540ef878b0ebd 0x13f413b87f083ab 0x23240dd87208ebf 0x206a0ddc5250ac2) (w 0xccc1bf8869012e 0xa3e073828e812f 0x4b2390c4ef0c11 0xb3413c47e980ba))) (q (q (w 0x2b43854027804e 0xb4e16983588e17 0xcbe196832f0e45 0x47e0ef8253023d) (w 0x62414488330a01 0x13fc4234253803a 0x1c8e19c873086b3 0x1cc627e8671083d)) (q (w 0x19c439888970849 0x212a3ffc4510832 0xaea166c2cf059a 0x11443a042bb8436) (w 0x101c1d78914859f 0x2352202c913080a 0x1d060d6836f057a 0x1b04406c1a90f2d))))) (q (q (q (q (w 0x204e0858124901f 0xb3a24ac5790929 0x15fc26d42cf8856 0x1d16279874489b7) (w 0xb9a3b2c4f30ec9 0x13dc0c842e787de 0xbd61fa82f48323 0x2612179c28d05e5)) (q (w 0x221c01f481b814e 0x13b60af84ec807f 0x103a0c7c18f083d 0x24bc26848218af6) (w 0x1d2c1dd836e905f 0x14f22e8c5d10c2e 0x260228dc51b0736 0xe2439546178602))) (q (q (w 0x20ce05e88a08e57 0x1a5a41ac4571125 0xc6241dc20f0082 0x19fa209c4130f3a) (w 0xb644d3479d90c6 0xb5c16a879685b3 0x6940d4843885ab 0x48e1f6812285af)) (q (w 0x104221cc3db0819 0x126c3a142e785ce 0xabc00487728823 0x6de20c81b7104a) (w 0x15823b9c2951049 0x6fa1f6c52b07da 0x113c0ad83230086 0xefe1cd83be8087)))) (q (q (q (w 0xd24194832b08fd 0x19cc07d447f869a 0xf24407467381ea 0x13bc3ad82a4907f) (w 0x122c31b86390baa 0x18de13e87f28917 0x1d8a13ac27506a5 0xc941ba463985f2)) (q (w 0x13cc41a475b81a2 0x19e633c82488fe7 0x14641b782bb0a79 0x20d627e88488577) (w 0x1cc2422c3e3081d 0xb4c156473188ea 0x100c15e8538908f 0xfec20d4849876e))) (q (q (w 0x106e0e0894a87f7 0xa6a429c4610391 0xf143a5429b892a 0x6460c886fc90bb) (w 0x2112434c057054d 0x1aba422c58f0622 0x1abe25584b1030a 0x1e62437c62b0695)) (q (w 0xf6437443e387c6 0x8f611e867487b3 0xd6215fc2bf0ead 0x1e923abc419089e) (w 0x14ac2b047998926 0x75431f47a58a12 0x20f43c548778f16 0xafc380483d8222)))))) (q (q (q (q (q (w 0x21ee12b878a90f3 0x1eda128c3ef04a1 0x2c447543ef81c6 0x95c23688ec910b) (w 0x632443c2630db6 0x123c16744b7896e 0x222612188f0859f 0x25023ecc22d0fb1)) (q (w 0x24c434f489383da 0x1c34f48978cca 0x62410146a78d4e 0x2286117894f113f) (w 0x75c40e878b0f4d 0x1e9e41d86a083af 0x52241dc76d0d81 0x64c1028029042a))) (q (q (w 0xd3e1a7884b084a 0x64c3a684dd04f1 0x26410a8149118e 0xac1028029019e) (w 0x10642798103069e 0x15d4250402b88a2 0x9cc23b40998b16 0x106427984250842)) (q (w 0x1a42067c14908a2 0x1a3c445857511be 0x114420c809d08f2 0x64e39882b48207) (w 0x163434281030d0d 0x1dbc3db41039116 0x2fc3ff42058526 0x3c04d82b50ce2)))) (q (q (q (w 0x854199820505e6 0x26e282841908a2 0x106404d83570879 0x274343409b88a2) (w 0x114420c8589096a 0x12840fa8558817f 0x8340bc817b02ba 0xad419c80bf08ee)) (q (w 0x13cc21284210596 0x2094146800b1116 0x141420c84510012 0x262102c103042a) (w 0x2094081888b051a 0x141420c84510012 0x72c25642cb842a 0x6c40de80870c8e))) (q (q (w 0x9401084790596 0xb1c334868b08ba 0x22f444580bf08ee 0x114410a84f3028a) (w 0x8610281470832 0x8404e858d0d0d 0x8644584510832 0x1a1c0ad8195001d)) (q (w 0x141404e815d088a 0x85408184510832 0x5e40a440258042 0xed428c878f0b42) (w 0x8343438691036e 0x1414252858d0aea 0x222c228841909e6 0x26c34182150d1e))))) (q (q (q (q (w 0x110401280210206 0x160444540219116 0x83401e40218042 0x841c6837f0d0a) (w 0x5f40fa8722804b 0x20943c0878f056a 0x1064492800b0012 0x5e445e408788de)) (q (w 0x21c15784710942 0x83412381910832 0x13cc2828581042a 0x114420c809d07f2) (w 0x84012846f070e 0x21e3a7834c804b 0x1a1c1c4838308dd 0x45a012c021004a))) (q (q (w 0x5fc15a8237021e 0x214204dc46d08d6 0x1d3421084c3005a 0x124424984b70136) (w 0x162420c820d0056 0x13cc22880210712 0x1a1c1c185890092 0x51c45e40498042)) (q (w 0x1ca423b82790842 0x5e40ad8295055e 0x10640ae84450886 0xc9c39e874c8137) (w 0xea424d8530817f 0x47419e878b046e 0x10cc05f8199022a 0x1a0c3428419041a)))) (q (q (q (w 0xe0c024809b071e 0x13cc22886870712 0x94010802b0a0a 0x2b44b14049842a) (w 0x1d0c29581928137 0x64c0fa8680817f 0x3400480cf02f6 0x13cc28280bf0ee6)) (q (w 0x153c1678215004a 0x12404e849b106e 0x2382004c4510832 0x85c00486830866) (w 0x9434780490d0a 0xda4113811a8013 0x3612a852d0ac2 0x340bf8475010d))) (q (q (w 0x126c2798505059a 0x362288419013a 0x8ac006893d0e51 0xc1c1da8433110a) (w 0xe1c1bf86550d06 0x13cc288802b0012 0x19a401084510832 0xb3c3458675042a)) (q (w 0x9434780490a9e 0x114420c85ec8013 0x1a3c00486910092 0x130c250400d804a) (w 0x9e415782c50132 0x63445e802d02f2 0x168438b84f30e9a 0x1a141bf8683076a))))))) (q (q (q (q (q (q (w 0x243488519001a 0x94347802109e6 0x114420c8049013a 0x1982004c20d042a) (w 0xc7a006c1ff014e 0x16bc007402185d6 0x29c33c40259366 0xb24010402b815a)) (q (w 0x3c07387b68043 0xae01586728093 0x21e3e080d10fa1 0x266107836b0d1d) (w 0x13d4199837f06a1 0x2fe13a82b4813b 0x3a067c3f30f45 0x20a2071c82901c6))) (q (q (w 0x1f5a06ec0e301ba 0xefc20340e381c2 0x43e2b481ba8207 0x46e03d825f0249) (w 0x46c11482350225 0x19fa05dc0bb0212 0xd1c29d41138a3e 0x3941ba4125845e)) (q (w 0xf5c15a415b8676 0xce41f583aa82bb 0x5f611d867482f7 0x10e43ea86df0569) (w 0x6463b88096831b 0x5b20c9c2770ef9 0x5b612d83f301ca 0x26da0cac0cb0ebd)))) (q (q (q (w 0x2b407b419987ea 0x8fc03a41b780ae 0x1d615881b51102 0x6ee24187df0961) (w 0x1d044cb880506dd 0xf2c1e28519076a 0x7d628e8892837b 0x19d2102c5cb0ce9)) (q (w 0xfcc40540cd819a 0x89e4798720841b 0x30c11ac27306a5 0x4962678124846f) (w 0x1f1a11dc8f309dd 0x13f41d2423f89aa 0x9562da812e848f 0x9d624187dd0961))) (q (q (w 0x8b413cc1eb0019 0x1eea14ac5190da6 0xc1c42941898312 0xa9a158c7010ba2) (w 0xd92162c2bf0606 0xb5c197882f0126 0x262414e829f0b2e 0x120c33d827508c6)) (q (w 0x16402982e50a32 0x17643058892858f 0xc0c23d81c90462 0x118c15885971312) (w 0x1464163874b129e 0x72602c805305ca 0x174c2ce80931285 0xd8c14e88530bae))))) (q (q (q (q (w 0xf341b086dd101e 0x14c28c81c9065a 0x91433a405380b2 0x24e0a0867480b3) (w 0x19d20a0c2110ce9 0x13fc33a41c9840e 0x3260648674840f 0x19d2062c0c50ce9)) (q (w 0x7c433a421189f6 0x4f609e867483e3 0x19d20a1c1430ce9 0x7dc10c4147828e) (w 0x5260fb81488433 0x19d204fc1f7013d 0x112c33a40a38146 0x9163fc86748463))) (q (q (w 0x19d2158c89d0ce9 0x7dc2a042c7883a 0xb2e29f86748593 0x1872114c2290ce9) (w 0x7dc01e42cd83ee 0x7de1ac8674807b 0x19d2167c7570ce9 0x133c0d940bb8176)) (q (w 0x5c00a82f38696 0x1a6c0048696802b 0x5ae0e5816a802f 0x13dc17488fb0a8d) (w 0x77c03f42e98b0e 0x19b4276864b0626 0x84c08282b502fe 0x1a8c2a385270a52)))) (q (q (q (w 0xe4c37e84f708e6 0x161c2a4850f05d2 0x90c2c3854908e2 0x1b0416f867e80ff) (w 0xa92082c5190aa6 0x80a109c2d505b2 0x108a059c0b30f8a 0xa9426b814b0a86)) (q (w 0x9ac098845d0962 0x1dec18584ed02d2 0x72c02e87a102d6 0x5ae0af84a50a1e) (w 0x72e0b4879f0549 0x80a017c0c1005d 0x2b44a640c18266 0xc7e03e871885d3))) (q (q (w 0x25dc10d87dd12f9 0x1f0c4a78197095a 0x65e28c89890f2e 0x5e00b820f0d41) (w 0x10fa0e8c37d03a1 0xfa42ae40c7818e 0x253a197c50b0a56 0x4cc1178165030a)) (q (w 0x61611e886682cb 0xd7419cc04108dd 0x1a141be86e08677 0xcf634786870d06) (w 0xcee19e833b0d1d 0x1952107c20f0d1d 0x1fc2b686690eea 0x1fe1078687067e)))))) (q (q (q (q (q (w 0x78c34588a70c8d 0x161c11c826903ca 0xcec347807f0d0e 0x6740d081a50352) (w 0x16dc097407f8496 0xf7c17341a18b2e 0x6a609989be834b 0x1192173c0e106f5)) (q (w 0x9d442e433b8586 0xdbc3978403067b 0x1464183871b045a 0x5cc19d8978868f) (w 0xd3e264853a8677 0xad20b0c1c502c1 0x50c2114335866a 0x1e0c1b0435188da))) (q (q (w 0xd5e1e3847d050e 0xad21acc85b026d 0x15dc43a4247848e 0x16404981c886c3) (w 0x50e0a181c88127 0x166c40a880d0c81 0x1cbc31786310eb2 0xd8e0c5853708ca)) (q (w 0x43a1b2c3cf0f11 0xc5c0ae410f8a06 0xe1448f840d0f36 0x86c1b1415d8b1e) (w 0x265c1da836f1092 0x4721b1c5190d82 0x7a1b4c06d0192 0x38406e840d04ce)))) (q (q (q (w 0x12aa00fc38507c2 0x4c4179426785fa 0x2c420f842104d6 0x9d4486899285e7) (w 0x24e405a436b88f6 0xcac00980f30b3a 0xc044818617054e 0x62c23f875904da)) (q (w 0x265c0de836f050a 0x14641e283cb076a 0x1f740cf89928027 0x67e0a381c8816b) (w 0x4dc194826d10b5 0x168c1a4834d003a 0x3443e542a78162 0x1c3404f8722870f))) (q (q (w 0xe3e33e8668813f 0x5aa175c2eb0ef1 0x57c287842709a6 0x182430885e68727) (w 0x12141e782dc874b 0x208c34142dd85aa 0xeae00386848753 0x18a425f43bf8d06)) (q (w 0x1a643d48918878f 0xb5431343e98d3e 0x85433443f5879e 0x113c3bf82b4842b) (w 0x15e4247832f02ea 0x2002197c29b0f7e 0x7840cd441d8436 0x109616f84888337))))) (q (q (q (q (w 0x2da213c07f0cf5 0x3240cf40b78032 0xfd613e83f4833f 0x1e8a19cc3390d09) (w 0x9ec1e084e1033e 0x19a402f82a50806 0x10ce103817d0cfa 0x108c1b8843b0acd)) (q (w 0xf04348824f047e 0x100c1a3832504d6 0x11740988349069a 0x10cc05886670b46) (w 0x1c34283070a1a 0xd1e29983a90d06 0xa9c23f87e50f95 0x88447e81871086))) (q (q (w 0x3da21dc0b10b46 0x182423f84ef0fca 0x218c421832b04da 0x10fe47e8349069a) (w 0x7240738147001d 0xa9413d84e106e6 0x110610380a501e6 0x10ec051817d087e)) (q (w 0xc1c20484030782 0x110221dc0070d0a 0x24cc1ba443f8162 0x11fc19280510866) (w 0x1e8c005843f0692 0x100c34883c10e5e 0x143420482430e1e 0x1a3c34180070d0a)))) (q (q (q (w 0xc1c21d8689068e 0x7ac4ca400b8d06 0x4c410181b30316 0x152c28b823f04ea) (w 0x90c058826b09ee 0x15c3b541b388ba 0xd2c31684c700a2 0x153410f87e2868f)) (q (w 0x60430487010c0e 0x12cc240847b0906 0xd1c1a081b301ae 0xc1c058870f0d22) (w 0xecc1da80070d0a 0xec29141b3875a 0x19a402f87471356 0x9ac13782cb120a))) (q (q (w 0x17142e686030d9a 0x11ec32186090d12 0xc1c06b84b30902 0xb2e1d683b3000e) (w 0x4f40a3804908b5 0x138c135823f083e 0x126108854b09ca 0x1294024845d0595)) (q (w 0x12634680070d0a 0x15c07988310fd9 0x124316834700a2 0x6cc11e80830146) (w 0xed41d983ad0752 0xfe407583970016 0x1a0c34680070d0a 0x1dc08f80848017)))))))))) (q (q (q (q (q (w 0x90c39d800f00c2 0x20b2024c0e10172 0x75408e88b50202 0xfc415a80710486) (w 0x11bc024c0490c8a 0xe3434640838186 0x2334024846f0672 0x3a030c0610106)) (q (w 0xe34419835304ee 0xce427c80c30d1a 0x126024806108de 0x8ac05280270239) (w 0x101a030c753069a 0x14bc0bd4083853e 0x2e61f8888e810b 0x2fa00bc7a7002d))) (q (q (w 0x19401740bf8196 0x196278810e805f 0x209a065c3850f91 0x262c10741018012) (w 0x10e2498042821f 0x20f208fc50b0419 0x68c05a413d90f6 0x51e14382dc816b)) (q (w 0x19a200ac0af0029 0x774334417b83b6 0x6ce0f186688347 0x19a20eac1e50cd1) (w 0x114c33441db88b2 0x78e22a866883bb 0x19a20f2c1e70cd1 0x19c33441d383a6)))) (q (q (q (w 0x18e031866880cf 0x19a20abc1570cd1 0x4ec334415982b2 0x4fe09f86688277) (w 0x1a20a4c15f0291 0x57c10c406982be 0x79e25284ec82bf 0x253a106c4a50725)) (q (w 0x36a0d4c22f0352 0x10d42a940db8a16 0x163c2744211890e 0x324049421986fa) (w 0x21aa049c4e709aa 0xf2c32140c98a4e 0xb9a11fc409080e 0x1ef409384e50f5e))) (q (q (w 0x9de070850b07e6 0xa1e23582730845 0x99a165c5fd0fb5 0xbf4187426788fa) (w 0x13bc12486090bfa 0x158216ec05700a2 0x1a22173c5630822 0x5a1a0c6850d96)) (q (w 0x5e1ae803d0082 0x7ac233848d03fd 0xf62df85cf045a 0xd601a803901ed) (w 0x77420c813f0879 0xdd61f889b6868f 0xdcc1c6c7af024d 0x1c4c3fd87948727))))) (q (w 0x107e11685a88823 0x10ce429863d0955 0x1bc21dc0631059 0x23d437e41a38346) (w 0xbb6176844f08d2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8120885333),(4,2040039),(5,1117009263404523545),(6,18135842874295424141959174),(9,314474553042884143591335829550),(10,382835107062423557),(11,9334737114967692730421),(13,1315084628981489668),(15,127008694263961),(16,1080995317242536077),(17,918837689620578448),(18,117110606012550),(19,14228693133),(21,15089828494601804316697),(23,882795697186939013),(25,27808430148951556166459412),(26,39034340671495),(30,14499703821029274386472),(31,609136020532996765649315479700),(32,139102516093015),(33,8892371079507343696007),(36,16979796113),(37,3320765255822310834192),(39,391835709247488007),(41,314474553079705566995408035849),(42,238713322386694149),(44,12684992564),(48,64080337019743673732735044),(49,79723788034088),(50,140204713124062),(51,79723788017704),(52,648593671881523241),(53,1099010816069132484),(58,120406456533124),(63,558512880690389039),(65,436900845532217353),(66,14698602683),(67,4990007617582793082260203461935129),(68,936845489248239751),(70,1085480221950484616),(72,1751951388109856789),(73,138000320208948),(75,136904097587413),(76,436896998315434009),(77,27203708975707365537128454),(78,136903627808964),(79,626472017819337763989004935221),(81,14429610036),(85,50583239565331),(89,46733271146501),(90,69825900978223),(91,3099219650765100589062),(92,118761685901447),(93,1148539960636350516),(95,981903480318443653),(96,270245117720600596),(98,84122639835188),(99,118761551241349),(100,140754468896987),(101,140202833797273),(102,14295408692),(103,1148544913069760644),(107,62129789829217),(109,17114734807),(110,8523395679932774555780),(111,463918594938707993),(113,972895730905170073),(128,77380661420850671200747726),(129,307038449625372706996845379616),(130,38388006891177951707627582),(134,122060489080974),(135,67076048461901),(137,38387933104204405648506956),(140,626467785767267332048431906980),(141,1148539962515472529),(143,1153061708514386092),(144,17114554581),(145,140202430939286),(146,563017029201076269),(148,563000534983155732),(156,9445872508949320081428),(157,11611185192),(158,103913916342413),(159,11074052136),(160,16711360564),(161,9002857882568352759860),(163,572025879065714767),(164,774709854475821097),(169,9076811516241478590662),(170,3320805788221507485735),(171,127005338427432),(172,127004801294376),(173,1108007568621101203),(174,132506252402841),(175,136349642825769),(176,508963388110790697),(177,1837521980321570894),(178,4686035973815725793318),(181,1107952036370259985),(182,17114521747),(183,72543814246061062355009672),(186,132506655056079),(187,220455974060076),(189,11879686184),(190,1548340),(192,29140346839060),(194,16980516916),(196,4685981958108189401125),(198,140753663434968),(199,77380255511403608961171629),(200,136903627808965),(201,9002984003701568602245),(202,14430150789),(203,572025879736991852),(204,1148531717184864401),(205,8892393596405767504012),(207,1098981675117879348),(208,3541923490836615577604),(209,95117487693864),(210,9445881507353825304783),(212,4686035973815725793288),(213,141304223629408),(214,6241755206),(217,11879456808),(218,14698381460),(219,29138736037893),(220,628949711360505988119847649435),(221,572019281391910959),(222,38388006963239394640306246),(227,1153060609002741948),(228,9002857882567748780084),(229,609138438938087785239549386760),(231,4132331908230449299472),(232,1013429777355940046),(233,97318524297256),(234,16174686248),(235,16174686356),(236,1085481871150817420),(237,16175145000),(238,15638257704),(239,12483698833),(241,132506789404712),(242,132503030603816),(243,1117026855590109201),(244,1153054008510218385),(247,11678351515),(248,12550823988),(249,387322213545590788),(250,4612127419023585878035),(251,1085495068713132084),(258,123709488275508),(259,2007092),(260,51682885181459),(261,495452589698260999),(262,544997682687844369),(263,8322211925),(264,572024229798363183),(265,69827377618952),(266,2039848),(268,132506252402901),(272,414377898989232148),(273,38386900045993434027507756),(274,1139538264241840292),(275,31133160660866022603169801),(276,140199410892852),(280,1153060605579632692),(282,118761551667348),(283,118761551667353),(284,16980091054),(285,1787985682753593353),(286,16980090932),(287,15053115174631689027616),(288,123709555335313),(290,118211795779636),(291,1085494518420775118),(292,224851335888900),(295,1564798),(296,140202699579596),(297,4132561611055247695909),(298,215510721765392),(300,17114325164),(302,140202632241302),(307,62129655570511),(314,572024230469304367),(315,9408920467960707399833),(316,18136064248735107538690054),(323,1085495067840979108),(324,1639371844329447468),(327,9076798001593970188423),(330,314474553079579449162203340806),(332,906210194089666827543739220009),(333,140203907670230),(339,27808430148938912588169241),(342,224306412503116),(344,10335977524),(345,53332622385169),(349,4686035995257410584622),(351,68727664648261),(354,563017031214538760),(355,140754468642868),(356,8264825944947502260245),(357,1837514832153214980),(358,8855121764102300934165),(359,132506654711860),(361,56630687965263),(362,69827377635407),(363,56629546967087),(364,69827377619015),(365,572024229395554372),(366,279801652808832587723102633993),(368,1639371844329504829),(369,69827377356839),(370,69826572378191),(371,77380661402826375878394028),(372,238718270792998917),(373,9076843046387410673871),(374,140754468872423),(375,69825095983126),(377,73753182904654534634020889),(378,1148536116372553878),(383,123314603001751481291939888),(386,508960089911697440),(388,53331011706888),(390,508966138030661649),(391,1459212464125739078),(394,1085494518219399313),(396,123709689569425),(399,932341889620836485),(400,131956429430928),(401,1071984270166769830),(407,17114734823),(408,14351972260597132320786),(410,117112150016204),(411,5192893617573409778599405383106694),(412,16980295801),(413,13429792697192867651637),(414,21104030036377521703014940302641840186),(416,126458199261206),(417,141295700902000),(418,572025878461775924),(419,127007888285736),(423,68726724984883),(424,1085495066699866164),(425,118761551593620),(427,508963389251969103),(428,27203708975702418741567492),(429,56630687997974),(432,1148550411231813822),(433,4686036006254808907861),(434,4686022496006085206095),(436,103363824885812),(437,572019281995890735),(439,69827377856604),(441,999917878962077846),(442,968387732090044561),(443,2072817),(444,8322416736),(451,680090276534231065),(454,1035949973442117782),(455,426024),(457,8486502191785355755670),(463,1783487578738401321),(465,1153061708514443439),(466,277327586340388211200069517328),(467,76775054650753708889129102),(468,138552692973661),(469,14362288213),(478,1783494178157273166),(479,14363033721),(483,633898146602546530435076145214),(489,83568588398613),(490,4649007398023202455628),(492,140202833830104),(497,9445881516150522314959),(500,76775645018628802216624176),(502,1153061708849963198),(503,8523368657784918974599),(506,73752333976070352154583119),(507,609133602644441458769637146649),(509,29319956425911362040463430),(514,37782510954677715259981856),(520,65289927034751441219412030),(521,1153045214162247825),(523,26106183779),(525,97309530816537),(526,69826370838587),(527,68723436593172),(529,129757942939812),(530,33854018585813373099032620),(531,38387970114800438842490927),(532,572024230469492798),(537,20937876514619975096159613612529664041),(538,56631426015279),(540,140752589643992),(541,792713258406567976),(547,314465485176818754946649440262),(548,140204511797463),(563,68723436593188),(567,16980295892),(575,414377900196921350),(580,33854018585804027250196524),(581,2555860942179922658157415312334866),(586,17114734799),(587,1842001386330562566),(591,131957436235919),(599,4169450593401734242312),(605,3173110225794890932244),(606,596758434119235748101247860910),(621,1139547610023633084),(623,140204511600855),(628,140752589619415),(631,218254735982601),(640,1459212464192790532),(650,77380661420850669992739022),(653,68725852823612),(657,10773132748769539981316),(666,563017579627978772),(674,140204713083111),(676,140754468831420),(678,382838957635182617),(683,572019281593229374),(685,563012082338611285),(687,1148555360645005502),(689,1153061708313116862),(690,1153058409375523029),(693,4575283472122610491436),(694,139103322169497),(695,9408884439714182652111),(712,213856219611140),(713,1148557008301646014),(714,216055242866692),(715,218254266122244),(716,562979093835259945),(717,213858904293420),(718,222652312633348),(719,3318039),(721,414377898519330841),(722,140204444623064),(723,3186967),(725,3252503),(726,9445881515600564813974),(727,14295728275),(728,3350807),(732,3318049),(733,3350817),(735,3219749),(736,3252517),(738,3350821),(739,15053106167432971141196),(740,3252519),(743,216057927548972),(745,217707194990636),(746,216060075294796),(747,222105241501740),(748,224854020571180),(751,3350833),(752,220458121805900),(756,572019281996030039),(760,3350847),(761,18135842856281025699545094),(763,3219781),(764,3252549),(765,3318085),(767,3187015),(769,3252551),(770,222657145061452),(771,26643054691),(772,217709342736460),(774,9445881488104787468326),(775,27112816739),(777,981897978263478406),(778,3187055),(779,53332018831392),(780,74357830281905344559308966),(781,3318109),(783,69825297096763),(784,3318111),(785,1787976885586771972),(786,38387527302855832113430532),(789,3136320334185749331972),(790,62128917086216),(794,382843355748802580),(795,53332153065480),(796,114903663058969),(797,9445872510598185975953),(799,792729751416569992),(800,69825498669118),(801,1837521980522930254),(802,16980336855),(809,123710025187532),(812,1121515609998917656),(821,9076811516241478590614),(823,69825901322327),(824,119861063303365),(827,1139533859148005463),(829,572024230469156911),(831,3542202753600629358668),(850,73752408055754778074095637),(851,1144031967324389497),(855,34156213048129349400985616),(861,56631157776466),(862,53331011772433),(863,382835107532316694),(864,69827377741886),(865,38386900045998382567800838),(866,68727060734029),(867,633902376145341804362129260566),(868,53332018872397),(869,56631157776406),(870,12027736550504988786756),(871,53327991848977),(872,17181942001),(873,563017031214342189),(874,140202162692249),(875,10268893316),(876,77380144830941916288123055),(877,1564844),(878,572019281996005463),(881,8214690355266556165292223898001429),(882,51132458631176),(883,118761551708181),(884,140202833854680),(885,1153061709118619863),(886,1253416),(887,327704),(888,9076811512942943682583),(889,118761551593493),(890,563009333156831302),(891,508960090381574231),(892,67625804152854),(893,17181941934),(894,140754468872380),(895,572024230469533743),(896,3320765255823988736044),(897,140202833264782),(898,4575283472122610548780),(899,572025879736737840),(900,10402971780),(901,1769943792292634630),(904,1153061707440652496),(905,572019281996005438),(906,62128917299292),(909,69827377725500),(910,1099005867595538637),(911,572010484829143110),(914,999917327528108167),(915,3320792278522472734724),(917,140204444491989),(918,34156250045217882449068076),(919,69825498677327),(921,563003285440167968),(922,62128917299232),(923,572019281996038231),(924,62128917282848),(927,68725986926624),(928,69827377602630),(930,136905708413144),(931,508960088904769561),(932,896278454763593753),(933,37783101318059662709833774),(934,1121526065158439108),(936,38487470710809),(938,122058542899350),(940,4132561614353581309996),(941,9076798002144060530711),(942,105011884277870),(944,463893304023654407),(945,43985163067417),(946,1121528813534683332),(947,9003056067342383816868),(948,69825297104947),(950,34638508965932),(954,26391030841369),(955,118207634522244),(962,495452589698629654),(963,62127104794641),(964,572024230469492830),(965,1548462),(966,140204511772897),(968,38387490413869084560539692),(969,56631157776422),(971,69827377872990),(972,72846303883324159557943441),(974,29017724939481407440912404),(977,1040453574210543748),(978,9445881510652762874046),(980,8855473099851636269140),(981,360325355799781397),(982,572025879736934494),(983,15436669071),(984,140750240481454),(985,1085494518219325606),(986,1148550411030552748),(988,56630687973398),(990,631424986976148929156377723030),(993,69827377872958),(997,382835108136296470),(998,140754602655920),(999,37782363340203724858834988),(1000,22542136057878),(1001,572019282331623504),(1002,132506252411085),(1004,68725651234869),(1005,1459212463454093316),(1006,69827176046639),(1008,118211795779732),(1010,56631425687559),(1011,4132561606655657492524),(1012,1297059234885861385),(1013,17247993968),(1015,11732701255109542625326),(1016,1098996520874180756),(1017,136905372737751),(1018,22542136057876),(1019,53330877554705),(1022,131398552535127),(1025,19663732835),(1027,68725584339004),(1028,1139544861982441644),(1031,69827377741871),(1032,999917878961684551),(1033,122058542899342),(1034,1824027674583752780),(1035,1783495277937418316),(1036,1004420928631717972),(1037,29139474259987),(1038,16174760113),(1039,9076798001593969721415),(1040,140202833854672),(1041,138544975421525),(1045,112712559526033),(1047,36876001039406278252265522),(1050,1085497268072259748),(1052,131407076188294),(1053,4686035996356586618924),(1055,572025878663061551),(1056,122602056810576),(1057,62129319985231),(1058,140203907621071),(1059,15053007084392475664460),(1060,563017030140936269),(1062,9076770979996407218326),(1063,17114833140),(1065,563012081197359145),(1066,1153054010859258061),(1067,1842020078028251140),(1068,28413077566733106960080900),(1071,62126970576913),(1072,563003285842878496),(1074,131404458352765),(1076,43985028718597),(1078,887255859863134233),(1079,25692551701197325070286852),(1080,1153054010859307153),(1081,140754468946161),(1083,103913580757128),(1084,309521885379608566890307633196),(1085,1564861),(1086,132506252460240),(1087,17181942010),(1089,1153061708313141438),(1090,4612122914324513988633),(1091,9445877012551364821183),(1092,16980582641),(1094,1130525566757953671),(1096,1121518367436087431),(1098,1139543212446990500),(1099,76774611649632621593542664),(1100,139102651064473),(1101,572025879736934462),(1103,490925348289355796),(1104,572025875709927444),(1105,17114587340),(1106,17114833109),(1109,1108005919353659542),(1110,140752589668433),(1111,117661570228367),(1117,1837528577726980174),(1119,2039832),(1120,2039860),(1121,4169428084752600719385),(1125,2535603286540910613948541442342918),(1127,563017029805056045),(1128,1253428),(1134,4686036006804967399511),(1135,572025879535558743),(1137,131948911853592),(1139,4169428084752130580505),(1143,1139534415213011092),(1145,56630687506451),(1147,60480052543575),(1148,1153060609204297902),(1150,54432000286740),(1152,4649011904371877331020),(1155,9408852905719624155286),(1156,1153054010859307213),(1157,53332421533776),(1158,62127776063527),(1159,1139534415213011140),(1163,2140029502325107515398),(1168,3542193746401240399948),(1169,140754468946125),(1171,1783478785128718412),(1173,572025878663061566),(1174,26391030841351),(1178,17593863929873),(1179,508967235126427693),(1181,56630687957060),(1183,116561924366485),(1185,1787996129121157170),(1186,88859811116179601865359365),(1188,572013783833829438),(1189,26391030824985),(1191,69827377856572),(1192,60480052510807),(1193,122604070346862),(1194,572019281593335895),(1195,7969682573058819367045),(1196,851249055224209428),(1199,9445588746429071245332),(1200,563003286044237904),(1203,572024229798330447),(1204,572024229798355023),(1207,53331481591816),(1208,3542036096222341898256),(1209,43985028849689),(1210,283753167957860360),(1211,68726725271643),(1212,68726724976693),(1215,62129789599789),(1219,309519165997571786765207502926),(1220,563017031214809165),(1222,62125561405457),(1226,558479892791279660),(1227,563017030140862524),(1228,508950742452011053),(1229,62128782958640),(1234,441403896880578610),(1236,1819488887564034066),(1238,441397847553171506),(1240,62129655373895),(1241,117110606012549),(1242,314474250848322724232163868748),(1244,62127776047141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598907,get4 s2598907 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598907 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f60f181570c31 0x1bf409c822b10d9 0x52209cc6550162 0x5ec0bf4149805a) (w 0x158c134852d0936 0x4ec3b3417b8ac2 0x14b415a849b02fe 0x15843d2856309aa)) (q (w 0x8ac0cd443f8832 0x108c13580270c6a 0xf4c0ed813b08da 0xf6415a44418d06) (w 0xad21ecc38b10aa 0xe2c20644438622 0x112e1be84e8888b 0x133c19682e910b1))) (q (q (w 0x10e432944518d76 0x55c021833688a7 0x10e20c81e30926 0xcde09d846d1069) (w 0x10e0ea80430f61 0x13dc239813b0841 0x116626c881e88ab 0x1a1c345800b0ca9)) (q (w 0x60c4cc400b8a1e 0x223441c837088b7 0x142c2b0856309ca 0x126024864686e3) (w 0x1861da826b00c1 0xc221cec39d1349 0x16c1e080d11022 0xd62184c2b30d9e)))) (q (q (q (w 0x132426686d31086 0x2cc40381ff0406 0x14dc47e40b38d8a 0xad2133c84304ce) (w 0x224045807100f2 0x241a044c31900f3 0x1ef409384e50f5e 0x22e073850b07be)) (q (w 0x15dc1b083ed0569 0xd8603e82b486b3 0x9da231c1a7122d 0xe3213bc00b04b6) (w 0xfcc1b8438d84b6 0x143c376839704b6 0x1a3a232c2770af2 0x11ce2a7824f0b26))) (q (q (w 0x208439682f90955 0x99c15383b10a6e 0x1a2c36280b3045e 0x1a241ef80b1083e) (w 0x11941c784730dde 0xf7c22087b48167 0xe3c23280cb0166 0x89a059c3bf0d06)) (q (w 0xd5c49d82a5057e 0xad2113c281060e 0x2a091c1230332 0x77405942678dda) (w 0x119627b85448883 0x99e059832f04cd 0x10642b7825b087d 0xeac284857b07be))))) (q (q (q (q (w 0x2ce22080b304ce 0x17e430182710d99 0x1cd2133c3070c12 0x1a0a197c73f124e) (w 0x74c0df40b38166 0x126c0ab825f00f6 0x10fe0a8892c84bf 0x57a13bc277077d)) (q (w 0x9dc059850f0196 0x110623282778756 0x5fc0078145005d 0x974093807b00ee) (w 0x191c127816d01c2 0x1a1c2a7806102d6 0x110434782770a12 0xf042ad402f8166))) (q (q (w 0x1a1c220868f005e 0x8b428e8996805f 0x165c3ec85d2828b 0xbc00540ab8156) (w 0x57a017c0cb0d16 0xbc05980cb8a1e 0x2344017c0070d0a 0x1640a140b38016)) (q (w 0x106c1344059840e 0x5f40e4825b0262 0x96c1734143840e 0x3c04982288393) (w 0x1f3404585630362 0x5f405184df04b6 0x2cc1ef802f0af6 0xa4c07389068117)))) (q (q (q (w 0x137c2728093001e 0x142c2bd81c90146 0xbc059808b07be 0x22e0708956805f) (w 0x1a12059c17d0f99 0xbe3418007005e 0x24340aa83c312c1 0x7d42c841c9860e)) (q (w 0x9c42fa859b082e 0x1dd40b381c5026a 0xc1c429805f0392 0x10ca0e4c2830502) (w 0x72422f8979095e 0x1d1c4b986370502 0x14e20e4c30700be 0xba0fac9b11242))) (q (q (w 0x102212ec3ab01b6 0x9de14f805d025a 0x62e29e818b0a71 0x1b5412ec25d0d05) (w 0x18c033800e8507 0x19c384811485cf 0x794046807100c6 0xeae038843a80c7)) (q (w 0x11e14b80470719 0x94173861310ed 0x191c07280e70242 0x97406886870d9e) (w 0xe360ca800e852f 0x11c1bd80e501ce 0x11e285825d0666 0x191c0d982e7063d)))))) (q (q (q (q (q (w 0xbd400780d10d9e 0x1a1c127828f02da 0x974199850b0a9e 0x11e02386ef01cb) (w 0xdf42bd824f06e1 0x11e12e854f008e 0x372147c12b1269 0x9740238381068e)) (q (w 0x97c3c5802485eb 0xa4c152805b0c8e 0x39414b837b04f6 0x142c3458655060e) (w 0xbd412e80470666 0xd1c06740e58d0e 0x394023837d04ba 0x13bc151404784ba))) (q (q (w 0x3960818408819f 0x25e2023c0db008d 0x3da081c1730eb2 0x13f41bd80d10d4a) (w 0xc1c02f827b07ee 0xccc34586550e8e 0x1a1c023850b04ba 0x13f40c940478506)) (q (w 0x11e06d80468327 0x36e316826b0489 0xdf437442458d16 0x11e1f9825d008e) (w 0xa0e1b788cf0eb1 0x198a14bc6450d71 0xc1c20483b50c8a 0xbd637686570cbe)))) (q (q (q (w 0x199418389b50cb9 0x4fc08c431f808e 0x1e8c366826b03ba 0x180c18f842b051a) (w 0xed41d98663102e 0x1cd420483c10736 0x1bb432b8665072e 0x11c1ae850f060e)) (q (w 0xad447182d107f2 0x4dc40d411985ea 0x171400a845b09de 0x8fc07d84bb102e) (w 0x1cd418380b1060a 0x177c18481cc827f 0x2d406b897f1176 0x11c1f486970f52))) (q (q (w 0x1cd41e58739060e 0x2a11fc35d027e 0x4641fc82f581d6 0x13bc00d881a8233) (w 0x6e00a88170b82 0x101c17d829f10dd 0x54028801b053f 0x1a4200ac0fb0976)) (q (w 0x10641124305808e 0x1cc08e802903ba 0x198c18f82430f46 0x143c1da86ed072e) (w 0xf141e583c107f2 0xc1439a83070812 0x195a014c119056e 0xa647180290dda))))) (q (q (q (q (w 0x20240ee841908a9 0x13dc238807b0f5e 0x266c32881c102de 0x1ae4026805b06e6) (w 0x1ccc07d80d107aa 0xd7434f80b10d7e 0x46415b82af008e 0xfe428780eb072e)) (q (w 0x1ce41cd83c1060e 0x99a039c0290e6a 0xf2c21587a30022 0xe6c039823f027e) (w 0xd7439a87390782 0x3ac1cb8119056e 0x4601483f90a1e 0x1a6435b82cd0029))) (q (q (w 0xd7401480eb0022 0x4608c82b7008e 0xbec15a8733052d 0xf54041401585a2) (w 0xcc31583ad0696 0x19440f2808d002a 0x185c058804706ba 0x14402d8057009a)) (q (w 0xd7400d84ba802b 0xa7c05880fb0c2e 0x3ec02b8051002a 0x1bbc34180b10c2e) (w 0x146414140118022 0x153200ac3c50796 0x1da40ff401b8c3e 0x17c4380824d08b6)))) (q (q (q (w 0xecc1d680b10c86 0x1abc24081bb0036 0xa9a00dc01b0376 0x1cbc2d18221030e) (w 0x1a3c3f581388053 0xff41da801b0016 0x1a4407583f90802 0x11c00886ef0256)) (q (w 0x2c402386910052 0x108a008c6830dde 0x11b409d819b004e 0x1a3c3f582ec8037) (w 0xc1c19e855a804f 0xdbc397868b0a32 0x2652014c3b5028a 0x1240054033883a))) (q (q (w 0x44183820d07f2 0x2c014868e8017 0x1b42005c68b060a 0xa6252868f0fd6) (w 0x4c36484cb0421 0x14641da8363002a 0x4e25286890052 0x1aa00ac4a5004d)) (q (w 0xf040de80e108b2 0xdbc1b1806108ba 0x4c2868015076a 0x57c182800b094a) (w 0xb6a005c0110a1e 0x4d43ac85fb04e2 0x25e419d84670c62 0xebc1db851902e6))))))) (q (q (q (q (q (q (w 0x149449182508027 0x36200ac0650ad2 0x1c7415a40278fca 0x1360c8809c8093) (w 0x138c44a81490e99 0x5e422b846910e6 0x186278857d11f2 0x1961c1857f09d1)) (q (w 0x11ac0ec84a30971 0x112a035c31b00e2 0x242415a40718b06 0x1d12039c8450aee) (w 0x18410a40838a0e 0x1ac159864880c3 0x115c1f583f1056a 0x162c1e0854f0012))) (q (q (w 0x208c1bf835d0cb2 0x1ae04180610d0e 0x25c03083a90d0d 0x74c31f406180d6) (w 0x21c1fe878880d7 0x18ec18683070c9e 0x95c272851708ba 0x90c37d85470a92)) (q (w 0x141c2c084f10012 0xdb417b40838d16 0x6c419083f1024e 0x9a431d82b5035e) (w 0x1bec2a4825708e2 0x13c4043c2430192 0x85403080830b02 0x302041c6870caa)))) (q (q (q (w 0x934082408d845e 0x1dd204bc1770bde 0x23404b81c5029e 0x1aa41dc83b1083e) (w 0x1aac10a835d0012 0x196c34a868f0592 0x184041804d0752 0x5600a869080c3)) (q (w 0x26a041c84f0d21 0xea204bc27f050a 0x1a1c0308015009a 0x13600e8270802b) (w 0x21da00ac0150d19 0x1864d9806d00ce 0x4242d7813d0229 0xf740e84067817a))) (q (q (w 0x9bc434406d87ae 0x21ec00d86da8137 0xe0c206401b8086 0xf8400a868d0b1a) (w 0x85c3464015802a 0x3a00ac0150087 0x7bc011409d80ce 0x8b411785d28047)) (q (w 0x30628586ea817b 0x14e4194826d0eb1 0x1d2a064c349069a 0x8543464109845a) (w 0xe0c2c08086822b 0x24344408789e2 0x25a41e281088233 0x14643d687d30252))))) (q (q (q (q (w 0x21c08c81610d1e 0xc1c1bf86830162 0x2d40b441098caa 0x8bc0644129829e) (w 0x1ad428c888512d2 0x197c35882cd010e 0x241bf86830212 0x21c1c18686810f)) (q (w 0x1a3400a81150d22 0x1084016800e810f 0x49c22e80e70e9a 0x158c23c849f0956) (w 0x96c0b6851309c6 0xc1c40c84f30182 0x153c1bf80090d32 0x144c0c7402d8aea))) (q (q (w 0xfcc12d85ad09c6 0xe1c27985750182 0xb4058834d04d6 0x21c08a86870caa) (w 0xb634680150706 0x1a0c3e5875b0691 0x2c428383071082 0x1d2442640878d06)) (q (w 0x22443bb40c18a0e 0x2940c984030782 0x17c06080d101ee 0x19543458087060e) (w 0xb43468015022a 0x1a1c032868c810f 0x254c2064065810e 0x1634344869108f6)))) (q (q (q (w 0x194347868b0012 0x1a34043802d0d0e 0x306125839280cb 0x1032043c0870d0d) (w 0x19404383df0ae6 0x1a3410b868d005a 0x1963468457005b 0x22240f489590d1d)) (q (w 0x1fd40958647110e 0x2432a868307a6 0x5403285650b16 0x1a34016858b022a) (w 0x543f98686802b 0x12f200ac02d0d1a 0x11b4271852b0092 0x1254224817903c2))) (q (q (w 0x115c2b88009023e 0x1a34016801509e6 0xaa00ac68d042e 0x107c126402d825e) (w 0x203c3608859015a 0x1db2024c5e10bde 0x1961e686c1101e 0x21e28c876d0851)) (q (w 0x5ec2b1849b0f15 0x42612d85090af6 0x1ec203ac0750569 0x1ca08fc58f0db2) (w 0xbc445740738242 0x98c3aa413b874e 0xcd41aa413d903a 0x52608c868c827f)))))) (q (q (q (q (q (w 0x13d434385e90105 0x1a3400a86850d1e 0x11bc34e40838292 0x54342820f0106) (w 0x840df40838d16 0x5fc0e9806b00f2 0x68c03b82591026 0x1a3c12184da8043)) (q (w 0x83c341868d0106 0x1a12035c0150d0a 0x239c0a44079802a 0x20e343811500f2) (w 0x101c430802b02c5 0x1954041868a8057 0x102a041c68d042e 0xe2436e83c10c72))) (q (q (w 0x1a420afc1190502 0x54342815f0e56 0x22fc34681150106 0x57e341868b0d1a) (w 0x146436e8365088d 0x1c0c24f888282c3 0x5840b1c691049e 0x344069858d01be)) (q (w 0x1ac346800906b6 0x2c408a8083009e 0x1a3403c811902be 0x1ae345868d117e) (w 0x1aa041c3890319 0x25a401541198052 0x45408c85190292 0x2522015c0790792)))) (q (q (q (w 0x7fc116822f0eda 0x1aec1b384cf01da 0x52414088df090e 0x1ac01583770d1e) (w 0x1aea015c0790792 0x37c02780d30d86 0x1a0c19380b106b6 0x524343858b0106)) (q (w 0x1a3403c811500d6 0x1ff42af402b8056 0x1d92041c4e3082a 0xfb404182b50ce2) (w 0x1254127858b0a06 0x1ac03c802b0d22 0xe442d240838d1a 0xfe40a486910106))) (q (q (w 0x3ac035868d002a 0x138c3b240158056 0x9ac127878d06b2 0x1a1c348850301be) (w 0x1ac34680150292 0x5608a802b00f2 0xb2a015c3cf12cd 0x69c21b406b90ae)) (q (w 0x1a3400a88be80f3 0x20e01d87da802b 0x24da076c7411029 0xd406c41158306) (w 0x13bc1e480f7054a 0xc1c0ff81ed0ed2 0x73417f41198b56 0x25bc316812b0293))))) (q (q (q (q (w 0x181408c80a709de 0x1db42ed86410aae 0x174c2eb85d90b36 0x5e00b868e8233) (w 0x242c198415f802a 0x4dc2de841709a2 0x7fc00c80a702c3 0x14840f5854d03fa)) (q (w 0x154200cc3070232 0x1220b6c4810796 0x25540af8961076e 0x14840b680190792) (w 0x18b200cc3070232 0x146400680510ad6 0x35c1e283cb0992 0x6424181bb04ea))) (q (q (w 0x6b439c400d860e 0x190415282ad01e6 0x17ac300824d0516 0x6618385950492) (w 0x4434784f90d49 0x3e4024c0150d0a 0x6402882a50072 0x132405686d302be)) (q (w 0x26e440d81fd0406 0x5cc0b8897f0902 0x16f2006c307001a 0x6b409b828b0bfe) (w 0x3ec39c80e500ae 0x743164019860e 0x524366403980ae 0x642ff85dd0256)))) (q (q (q (w 0x142de85c50b82 0x4419f8161026e 0x120424183070d0a 0x1600a82010072) (w 0x6602880350549 0x86c10e86410009 0x116c0af89950a42 0x162418307001a)) (q (w 0x190449588790d99 0x8b405e876d0c06 0x120c24080050a32 0x16183800d08b6) (w 0xb042de85ff0d99 0x80401c8705026e 0x9d41e283cb0992 0x116c0af89950376))) (q (q (w 0xd620e80d7060e 0x14643e182750ed9 0x1420e80350073 0x16183800d08b6) (w 0x13bc25985dd0399 0x3944b782c300b6 0x57c02483070e72 0x29c058830708b6)) (q (w 0x1204241800d000a 0x19041628700806b 0x8b405e876d09de 0x120c24080350a32) (w 0x29c183800d08b6 0xb043664005800a 0x17941e588150bfe 0x265411981bb0bc6)))))))) (q (q (q (q (q (q (q (w 0xe4183845b02be 0x116c00280d7083a 0x1a443458307001a 0xa1402882a4800b) (w 0xdac13c8118801b 0xc1c006847b12fe 0x10740438994806b 0x11ec1b5897f006a)) (q (w 0x14348868b060e 0x5406586ef0d0e 0xd630f8994800b 0x59a01cc0cb0029) (w 0x7ec2fd859d0106 0x1263ec853d0bae 0x20e0e289750cf5 0x1b4c058841f12e1))) (q (q (w 0x21e02f85190106 0x25c49082d50ec5 0x2c405380490736 0x146402f80550fea) (w 0x1b34026846680ab 0xed42fc86030bae 0x102440b88150792 0x136183873f0e6a)) (q (w 0x1401788a50d1d 0x11c34240bd802a 0xd7c35e40d7802a 0x56401040e58d9e) (w 0x862d7802505ce 0x394323825f0f16 0xbc06b86890242 0x5439a83c1000a)))) (q (q (q (w 0x86090802081cb 0x8401283ab1145 0x191c0d9825f0f16 0x54002802f0d12) (w 0x8634580e50256 0x1a12072c6f3083d 0xcfc2a780bd0392 0x840028047005e)) (q (w 0x1be2010c68b002a 0x8ec113832f01e2 0xc1c46182a50786 0x2f4342868b0502) (w 0x540108005008e 0xc06c81b6800b 0x1600286868007 0x8613e82fd0ec5))) (q (q (w 0x2f614086c70d95 0x1bda002c0050ca9 0x117c2ea40f1875e 0x16cc30a85b50532) (w 0xaa413e830e81e7 0x3ce2da85f701e6 0x3d208cc50d0d11 0x4ae199837d0dce)) (q (w 0xdf42c384130c8d 0x464378812a8293 0x524135885e8257 0x526002868f121e) (w 0x27c38e82eb0569 0x57e27b841903ba 0x11c415a83dd081d 0x7740af82f3013e))))) (q (q (q (q (w 0x161c34484f70832 0x1434781190d06 0x27e01c86850292 0x102a0a4c27b1099) (w 0x9d43cb82f90782 0x4aa0afc5190906 0x54a095c33306fa 0x4bc1e0878704f6)) (q (w 0x175c3b685b90d82 0x217c12a415387f2 0x54c072826b007a 0x46428c86d302be) (w 0x1a441be83f90256 0x200c268412b8d0a 0x7b440d832b026e 0x3ec028805703e6))) (q (q (w 0x146436980b101ea 0x27c002812b0d06 0x1f3c05540f58d22 0x26c13a801905b2) (w 0x1464369830b0f0e 0x1e5a00cc0b1083e 0x1f7424187070f3a 0x6409785b5007a)) (q (w 0x146436980b10d8a 0xfe407a812b0d06 0xf6348809f000a 0x9ac26981490ea1) (w 0xdf4199835306aa 0x29405880d10d06 0x26e02f87f501f2 0xccc02f86e701ed)))) (q (q (q (w 0x344036866a8157 0x141be81190156 0x6404340ab807a 0x141fc86830033) (w 0x59c0fc839c810f 0x186c3ed803b0776 0x175c2fc86070b2e 0x124053805f0ba6)) (q (w 0x29c02f82c50da6 0x14d40f689428077 0x11fc0f983bd0c56 0x4d4486803705fa) (w 0x25c40e2894b0eea 0x107c04686c502d6 0x225c28680150162 0x2ac04386b30d3e))) (q (q (w 0x27c00283f90136 0xf6342803d00be 0xbf418181130e25 0x1fe1b5807f084e) (w 0x21e0c081890405 0x25fc17c806d0815 0x154a036c37d08f6 0x7fc26481eb0eda)) (q (w 0xfe403f847b0066 0x23bc347407f802a 0x1fc05280b10d06 0x21c058868280ff) (w 0x11ec03f811500da 0x1fe14287da80db 0x1b4342409b8b3a 0x21a036c03d000a)))))) (q (q (q (q (q (w 0x1b43484087822a 0xdac14e82d680db 0x226c20f80fb0eda 0xa9204fc5190da6) (w 0x19fc04b82d505ba 0x11ec28c89890f5a 0x3e2055c0a70162 0xb5c142829d03e6)) (q (w 0x146c116876d06d6 0x27c05680a70156 0x146436987ad1136 0xe0018136813f) (w 0x16d42d985bf0b4e 0x1334142812f0402 0xdac21a82d70616 0x1464369889b0eda))) (q (q (w 0x68207ac41f013e 0xdac16b830b050a 0x2ac28d822d0eda 0x27c07a80ad014e) (w 0x226c3d685190da6 0x1403683f90d22 0x11ec043409f807a 0x3d620f876c810f)) (q (w 0x29c055839b0091 0x15400c80f5015a 0x11ec36980831312 0x17c44d87ad0a32) (w 0xfe404f806d0d22 0x42200cc03d000a 0x35c00c403d87ce 0x15600a80170033)))) (q (q (q (w 0x1b62e489450b2d 0xd7435380410d71 0x154c20e876c813f 0x133426281ff084e) (w 0x27c23d8737010e 0x6400283f900aa 0x261c4a74087802a 0x5417280070e36)) (q (w 0xb143a581f48157 0xc2c02d878704ea 0x1b6c086405b8a32 0x10ec044806f07b6) (w 0x6cc01282e700ee 0x8ac02d85af0c8e 0xb9445080650156 0x5420f800707f2))) (q (q (w 0x541ae83bf0d22 0x4bc4c6877480b7 0x1b42db85d3073e 0x23402780f701a6) (w 0xfe402d805f0fea 0xb5c3b6405b883e 0x1a4420f889b1142 0x14043805b0502)) (q (w 0x3bc165405b8032 0x11ec1058785092e 0x1c04f80550502 0x16c05680150032) (w 0x182431182a280ab 0x35414a406d8e4e 0x146436982ef00ca 0x1c162806c80cb))))) (q (q (q (q (w 0x117c37f4077802a 0x13bc14a86090ba6 0x1dc28c86d300a2 0x196172851900ca) (w 0x1b8c0f5860f0739 0x1c02480770076 0x1b4c17280a7015a 0x146402f82c50106)) (q (w 0x29c0568065002a 0x6402d80550d22 0x1da01dc00507f2 0xb94337874105ba) (w 0x5414080070a32 0x29c02a803b0d22 0xee00c805b015a 0x1a2202ac0410d1d))) (q (q (w 0xf601d8005007a 0xf202dc34f03fd 0x2f201ec0150196 0x153c12d816301a2) (w 0x15ec00c803d0856 0x1aa002c0050076 0xee056801981de 0x1f0a002c0050d15)) (q (w 0xf63b686c1084a 0x7ec0fc814d1195 0x1f741e7894b02d2 0x1464053805f101e) (w 0xb0c371863080cb 0x12401e89790676 0x146405380ad00be 0x12602f81a900ca)))) (q (q (q (w 0x1e4438082d70f85 0x51c33787411142 0x1b2032c41f0502 0x19430480ad0476) (w 0xa040a3866f0e82 0x88c41d406591e6 0x1b4c02982c50106 0x1432a40538a32)) (q (w 0x1ae2c281c6800b 0x8e413081570f31 0xad2035c1d500d6 0x1a4a031c64500c6) (w 0x1b600a86950022 0x44147806b0c8d 0xc54031406b802a 0x1fc413587f70c8e))) (q (q (w 0x4427c806b014a 0x1a1c342868f0d12 0x1a0a031c015000a 0x1a3c0d580710272) (w 0x129403183f90d0a 0xc143424063800a 0x5fc042824680d7 0x5d420c8337087a)) (q (w 0x5c03140778a1a 0x189200bc039002a 0x1dc0084039836e 0x1a2434380150d0a) (w 0x2c3414011800a 0x1f7417181688017 0x51400940638a32 0x18c0d4803d0fb2))))))) (q (q (q (q (q (q (w 0x20d434a407780be 0x25e42a6813108ba 0x6a401e822d08ce 0x1dc354805f00c6) (w 0x1400b8077894a 0x78c00d40118022 0x1434482190b1e 0x1304432811e8037)) (q (w 0x6c34240878b1e 0x24426840118022 0x1f6419d862f082e 0x146401e81eb083e) (w 0x129402f80630352 0x460088017000a 0xc8c0ac80610139 0x191c12580d10276))) (q (q (w 0xacc360803908f2 0x2641e488df0d06 0x1294344868703c6 0xd742a78017000a) (w 0x107c01e401b8022 0xc5c03a40399142 0x21c1a3831d0622 0xf60ea81e3014a)) (q (w 0x242443883370045 0x67440783c10f16 0xefc2c7803d0072 0x14252801b0d12) (w 0x441ae8015002e 0x1c02480388037 0xfe400a805f00c6 0x4400b801b00ee)))) (q (q (q (w 0x52008c005094a 0x6e008801780d6 0xd74344829b0009 0x4600886910036) (w 0x1200dc3e700e5 0x3400140238052 0x170436088150602 0x175c2e9876d0b3e)) (q (w 0x204a001c8a1083e 0x11b40bf808506c2 0x76c27e82870842 0x1e5c20a824b0782) (w 0x67424382110f86 0x191c28c81310006 0x9c07b4003851e 0x175c2e9859f09de))) (q (q (w 0x206c10084cd0422 0x340018684801b 0x228420f80050a32 0x322001c0230022) (w 0x1294001806d076a 0x228428c8969000a 0x3b2001c0230022 0x1db42ce86c1050a)) (q (w 0xafc3d5400d8bae 0x25a013c3010e7e 0x1f0c3cb82d7078a 0xe628c8027090e) (w 0xf63ec83af0205 0x25c3048727019d 0x2c44b488cf075e 0x146401380a7015a))))) (q (q (q (q (w 0x25a401c803d001a 0x146401380a7015a 0x129400880230006 0x110a001c687000a) (w 0x25dc22e83c7062e 0x188424283d10732 0x1db42eb87c30d82 0x257a006c3f90a32)) (q (w 0x1f0c1258435099a 0x107c2c7800d090e 0x1a0a006c1d51142 0x163c00680b10896) (w 0x4400280030d0a 0x26a001c0170046 0x19dc356400d8bf6 0x5402a8682802f))) (q (q (w 0x8e00a800700ca 0x1f6a013c3390d1d 0x170c2c885fb00a2 0xdc23140398b7a) (w 0x133c47b84370f72 0xa0409b8201099a 0x23dc2318436806f 0x80c100822f099a)) (q (w 0x402b82a3003a 0x16a000c41f0502 0xe401b822f113e 0x1c140841f0002) (w 0xd74013801511e6 0x1e42454001802a 0x1e14265832d05be 0x23cc14086cb0f72)))) (q (q (q (w 0x40568019003b 0x1c14084a50046 0x440028003002a 0x2d40c089948003) (w 0xba44a5820303d6 0x10b44d64003826a 0x7fc0998033132a 0x7cc0f6881b012a)) (q (w 0x17c09480f70006 0x10c43e14003850a 0x2340e7876d02d2 0x17c0948003083e) (w 0x187c0ff4019851e 0x10fc3f281cf099a 0x8c01a85f28047 0x4cc0c0894a8047))) (q (q (w 0x8c20f883a806b 0xa3c00c876307fe 0x4a401a80f70fea 0x13343f2401980be) (w 0x5a2011c5f303fe 0x16ec217812f0102 0x14041d085fd09a2 0x187c174879d0cfe)) (q (w 0x265424281eb043e 0x8c00c87f50066 0x17c07b80350252 0xc3a887630572) (w 0xaac3f389768007 0x154c310848507a2 0x14642eb876d0aaa 0x640118003045a)))))) (q (q (q (q (q (w 0xd402f80f70252 0x1400a84a500d6 0x175a001c0010022 0x2b4058805f001a) (w 0x17ec03f400d814e 0xcec31786310b22 0x129400680290fb2 0x4a405380ad0162)) (q (w 0x10c43f7400d80be 0x17f42f584c90fb6 0x60c24b870b03fa 0x4cc4a5876102ce) (w 0x2b4058800d02e6 0x54035805f0252 0x400880050006 0x19443e80168007))) (q (q (w 0xf0417c80070792 0xb4c06f82b908a2 0x3600a82810ec6 0x129400b83431159) (w 0x16ec0e1802c802f 0x18cc4a5841f0fce 0x5c37a828904a6 0xae400a8007094a)) (q (w 0x1fd41ff8901006a 0x37c15c84510782 0x34140876305a6 0x1c006801d0076) (w 0x4400080030502 0x195400284a5002a 0x1464092871e8003 0x1600987d88007)))) (q (q (q (w 0x173c31b85b50fd1 0x237c00284050912 0x54003883f0792 0x20fc00285d6801b) (w 0x1c02002c015000e 0xe94081805d0252 0x1d0430280050e82 0x54003866f028e)) (q (w 0x1bd442340058502 0x5400387e7061e 0x462ec85fd0502 0xedc15082770549) (w 0x175c2dc80110602 0x5443c940118502 0x119c1db83fb016e 0x54003841f0fb2))) (q (q (w 0x1741d240138502 0x1d0400281a90006 0x54003866f028e 0xedc2e340058502) (w 0x166426486d2800f 0x663768000802f 0x111200ec56d0d1d 0x8e2c787d508a6)) (q (w 0x1a1a005c00b0029 0xb6000800b02ba 0x1a3c34388990015 0xd5200ec001003a) (w 0x384061803f09a6 0x226a019c3330002 0x1a1c34583e10182 0x74019800b005a))))) (q (q (q (q (w 0x1a2400a80470d22 0x1a1a00ec00101c2 0x741c283810016 0x19c034401d8002) (w 0x38a016c0bf001e 0xb40834033851a 0x22ac01983ef0186 0x6400583810666)) (q (w 0x4070801d0a1a 0x2c00f86868017 0x8a005c001003a 0x2c013401d8716) (w 0xf8c1ec401f802a 0x233c1d781548047 0x14006800302ca 0x146400c800101d6))) (q (q (w 0x1a1c1e48849107e 0x7c28c800b0d0a 0xe3458001003a 0x4c26785990021) (w 0xd0435d8793034e 0x7c00c80eb12a2 0xa6c34486870d0a 0x400186910016)) (q (w 0x13342cc40058d16 0x4c23c801111ee 0x183405e8563029e 0x1a2400283c1049e) (w 0x7c00c80eb0536 0xc34885790d0a 0x2c00086870d16 0x141c58022800b)))) (q (q (q (w 0x1a2c00186910af2 0x12c02640038002 0xf2446e816d1092 0x40758519107e) (w 0x1600c80f1002e 0x16d407983570ba9 0x1c5439a83b7025a 0xc1c00c800101d6)) (q (w 0x31c36b400d81e2 0x4600082370246 0x30c41580ff0245 0x3f443b40138002) (w 0x1ec08d81270222 0xf0400880130f16 0x14348824f001a 0x143c27e81e70c8e))) (q (q (w 0x1a1400f833f0032 0x2c00a86870006 0x90409f40058002 0x107c07280a504e6) (w 0x3627e80010716 0x15ec38884390631 0x191c00680530d22 0x141c584fd03ce)) (q (w 0xcfc00f86850006 0x64005850f0002 0x2c00a83bf002a 0x6d441582b48003) (w 0x1600088d08007 0x9a2005c001071d 0x36000817d03ae 0xe3400180e706e9))))))))) (q (q (q (q (q (q (w 0x4600080cd0146 0x912002c0050ca9 0x14014805f0002 0x1c434340138016) (w 0x193200ac68f0026 0x1aac13281e70022 0x81c102823d058e 0x2c34780010a1e)) (q (w 0x10434280150026 0x4460868d0d1e 0x4e00088c08023 0x42c780cd0019) (w 0x40be8002801b 0xbdc24e817e8007 0x1f4085829100de 0x9408e83e50626))) (q (q (w 0x3340be80030562 0x15ec05940038002 0xafc37240158002 0x6615d80179242) (w 0x1d6415e82bf12e5 0x7628c836f0316 0x77a006c24b0019 0x15ec00a814303e2)) (q (w 0x3c01880d8802b 0x4400381950b62 0x1e00086850146 0x84c1a283c50039) (w 0x1a00fc00100be 0x84c3fa87d1011e 0x44035801f00be 0x1c2008972800f)))) (q (q (q (w 0x1a1400f87e104d6 0x4066801100d6 0x2c02f868501b6 0x1e00080050d0e) (w 0xc944d486bb105d 0xebc06683550c0a 0x24ac1a282091092 0x4410385190792)) (q (w 0x11422640238002 0x1064284849901d2 0x93c34481990176 0x79c13d82810c8e) (w 0xad424a868b0e8e 0x33409082351146 0x18dc0118691040e 0x3ac1ae839500be))) (q (q (w 0x1434380070016 0x81434240078002 0x72011c001000e 0x5e28c805f002e) (w 0x5c1e6800d0d81 0xfe419f820707ea 0x425280cd0022 0x3400d8690801b)) (q (w 0x19bc00c889a801b 0x1a2200bc0010a32 0x146404180170006 0x8402f83f9067e) (w 0x3434581e70c8e 0x1410380070016 0xe00080110046 0x191c00180150d21))))) (q (q (q (q (w 0x334006868b03ce 0x140058007040e 0x4c34680010046 0x7dc27580588007) (w 0x7c00540078002 0x1294002868f0752 0x614001825d0d22 0xbd4002400d8002)) (q (w 0x3600183f9001a 0x4629c82e10a79 0x4460800d0d19 0x2e44468100801b) (w 0x40be401587e6 0x6600080a2802f 0x81a00dc0010189 0x40f8401f8002))) (q (q (w 0x8e000823c8043 0x148a012c0010461 0x411440278002 0xb600082ce8053) (w 0xda2018c0010281 0x41a840338002 0xde0008092806b 0x6e2000c001033d)) (q (w 0x408b800f0142 0xa4c0bf878b0042 0x106400f87b30c32 0x6286844f005a) (w 0x1a010c3a30051 0x24240108035127e 0x72003c3e70006 0xde200ec2ab0772)))) (q (q (q (w 0x5440134021801a 0x42014c5c50492 0x4631982ad0762 0xa605780a90051) (w 0xf84125813d04d1 0x3dc3ce80d10d82 0x1a1c00b858f06ba 0x1a240a58000805b)) (q (w 0x2940578029004e 0x442e28533005a 0x146402f8213003a 0x14005854f0042) (w 0xc341800d0d16 0x4447982488003 0x13c06f826f04da 0x42002c5190056))) (q (q (w 0x17c0028029021e 0x2434485190056 0x1a3401882150caa 0x11bc34283bf0d1e) (w 0x600186830002 0x15dc3468457000d 0x1a1c000869104ba 0x600680030d16)) (q (w 0x25dc25384a90395 0x1f0c360810508f2 0x3a002c519058a 0x1c9400b80190066) (w 0x4600d808a800f 0x104200bc01f03cd 0x37200cc42b0182 0x191c00c86890022)))))) (q (q (q (q (w 0xf843488385002e 0x195400086ef01c2 0x1954018800d0d0e 0x4401780428023) (w 0x425280030caa 0x18ec28b875c8023 0x7c2c3802310fe 0x201a00cc00d0d0e)) (q (w 0x84c33f876d0436 0x1eb4362819708c2 0x191c00c868f1136 0xd7428780170252) (w 0x17c0018683001a 0x423d80110016 0x4e009868c802f 0x69428a4017802e))) (q (q (w 0x5412c800f006e 0xe0c2b9815b06e2 0x1a44035850b0d1a 0x129421583e1002e) (w 0xd7400686870002 0x9412b86fa801f 0x4640b586470b0e 0x1a24004868d0002)) (q (w 0x34343800b001e 0x141258006802b 0x191c1f080150d1e 0x1064346806b02d6) (w 0x3c34481190012 0xd74008800b00be 0x600686870002 0xc00083bf0025)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h52 h58 h59 h64 h78 h79 h91 h92 h96 h100 h110 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598907 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2450,Z3644⟩,⟨Z373,(R u36 Z1773 36),Z2814,Z4049⟩,⟨(R u92 Z605 92),(R u36 Z2022 36),(R u121 Z2982 121),(R u92 Z605 92)⟩,⟨(R u21 Z1077 21),Z2253,(R u96 Z3303 96),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1458 21),(R u114 Z2589 114),Z3755⟩,⟨(R u65 Z450 65),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2856 u117 117),Z4126⟩,⟨(R (R u79 Z772 79) u80 80),(R Z2062 u100 100),(R u57 Z3118 57),(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 Z1131 21),(R u37 Z2287 37),Z3327,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1541 96),Z2639,Z3866⟩,⟨(R u78 Z496 78),(R u37 Z1911 37),Z2910,(R u78 Z496 78)⟩,⟨Z926,Z2122,(R (R (R Z3184 u58 58) u64 64) u190 190),Z926⟩,⟨Z1182,Z2382,Z3491,Z1182⟩⟩,⟨⟨Z172,(R u96 (R u92 Z1633 92) 96),Z2768,Z3937⟩,⟨(R u79 Z545 79),(R u37 Z1973 37),(R u121 Z2938 121),(R u79 Z545 79)⟩,⟨Z992,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3260,Z992⟩,⟨(R u96 Z1223 96),(R u79 Z2415 79),Z3560,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u96 (R u92 Z1431 92) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨(R Z403 u80 80),Z1785,(R Z2829 u53 53),(R (R Z4058 u27 27) u91 91)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z2029 36),(R u121 Z3036 121),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1083 21),Z2261,Z3307,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1496,(R u114 Z2593 114),Z3769⟩,⟨Z463,(R u37 Z1873 37),Z2863,Z4134⟩,⟨(R u79 Z776 79),(R u57 Z2070 57),(R u121 Z3138 121),(R u79 Z776 79)⟩,⟨(R u21 Z1144 21),(R u101 Z2322 101),Z3424,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u78 Z1546 78),Z2644,Z3907⟩,⟨(R u78 Z502 78),(R u101 Z1935 101),(R u57 Z2925 57),(R u78 Z502 78)⟩,⟨(R Z930 u81 81),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3208 u110 110),(R Z930 u81 81)⟩,⟨Z1195,Z2388,Z3501,Z1195⟩⟩,⟨⟨(R Z190 u100 100),(R u96 (R Z1656 u80 80) 96),(R u114 Z2790 114),(R (R Z4018 u27 27) u91 91)⟩,⟨(R Z562 u91 91),(R u101 Z1986 101),(R u121 Z2942 121),(R Z562 u91 91)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2197,Z3291,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1228 96),Z2420,Z3606,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1436 92),(R Z2486 u80 80),Z3689⟩,⟨(R u1 Z415 1),Z1810,Z2838,(R (R Z4064 u27 27) u91 91)⟩,⟨(R u78 Z705 78),Z2045,(R u92 Z3097 92),(R u78 Z705 78)⟩,⟨(R u85 Z1107 85),(R Z2271 u100 100),Z3317,(R u85 Z1107 85)⟩⟩,⟨⟨Z88,(R (R Z1521 u14 14) u32 32),Z2613,Z3816⟩,⟨Z475,(R u101 Z1891 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4150⟩,⟨Z883,(R Z2086 u33 33),(R Z3155 u117 117),Z883⟩,⟨(R u85 Z1159 85),Z2335,Z3430,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R Z1578 u15 15) u27 27) u32 32),(R u114 Z2675 114),Z3917⟩,⟨Z512,Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z512⟩,⟨Z946,(R Z2164 u110 110),(R (R (R Z3232 u59 59) u64 64) u191 191),Z946⟩,⟨(R u96 Z1213 96),(R Z2404 u15 15),Z3519,(R u96 Z1213 96)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1737 u33 33) u50 50),(R u114 Z2796 114),Z4032⟩,⟨Z570,(R u101 Z1997 101),(R u121 Z2973 121),Z570⟩,⟨(R u21 Z1044 21),Z2217,Z3295,(R u21 Z1044 21)⟩,⟨(R u121 Z1268 121),(R u79 Z2426 79),Z3612,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 (R Z1444 u91 91) 92),(R u121 (R u114 Z2516 114) 121),Z3746⟩,⟨(R u65 Z437 65),(R u36 Z1819 36),Z2849,Z4120⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),Z2052,(R u57 Z3106 57),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨(R u85 Z1112 85),Z2276,Z3322,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u78 Z1536 78),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3821⟩,⟨(R u78 Z486 78),(R u37 Z1906 37),Z2906,Z4167⟩,⟨(R (R Z908 u17 17) u50 50),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1169 85),Z2346,Z3473,(R u85 Z1169 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1588 96),(R u114 Z2686 114),Z3930⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1969 37),(R u121 Z2933 121),(R (R Z538 u15 15) u27 27)⟩,⟨Z972,(R Z2168 u110 110),Z3239,Z972⟩,⟨Z1218,Z2411,Z3525,Z1218⟩⟩,⟨⟨Z333,(R (R Z1760 u97 97) u100 100),Z2806,Z4040⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2011,(R u121 Z2978 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),Z2221,(R u96 Z3299 96),(R u85 Z1060 85)⟩,⟨Z1296,Z2435,Z3635,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨(R Z379 u136 136),(R u36 Z1774 36),Z2815,(R (R Z4054 u27 27) u91 91)⟩,⟨(R u92 Z607 92),(R u36 Z2023 36),(R u121 Z3026 121),(R u92 Z607 92)⟩,⟨(R u21 Z1078 21),Z2255,Z3304,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1475 85),(R u114 Z2590 114),Z3756⟩,⟨Z455,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2858 u117 117),Z4129⟩,⟨(R (R u79 Z773 79) u80 80),(R Z2063 u100 100),(R Z3129 u53 53),(R (R u79 Z773 79) u80 80)⟩,⟨(R u21 Z1133 21),(R u37 Z2290 37),Z3328,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u78 Z1542 78) 96),Z2641,Z3868⟩,⟨(R u78 Z498 78),(R u37 Z1913 37),Z2911,(R u78 Z498 78)⟩,⟨(R u114 Z927 114),Z2124,(R Z3205 u110 110),(R u114 Z927 114)⟩,⟨Z1188,Z2383,Z3495,Z1188⟩⟩,⟨⟨Z173,(R u96 (R u92 Z1637 92) 96),Z2769,Z3938⟩,⟨Z547,(R u37 Z1974 37),(R u121 Z2939 121),Z547⟩,⟨Z1001,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3261,Z1001⟩,⟨(R u96 Z1225 96),Z2416,Z3598,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 (R u92 Z1432 92) 96),(R (R Z2483 u80 80) u110 110),Z3666⟩,⟨(R Z404 u80 80),(R Z1791 u33 33),(R Z2830 u53 53),(R (R Z4061 u27 27) u91 91)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z2030 36),(R u121 Z3037 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u21 Z1085 21),Z2262,(R u96 Z3308 96),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1500,Z2594,Z3773⟩,⟨Z469,(R u37 Z1875 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4137⟩,⟨Z795,(R u57 Z2074 57),(R u121 Z3143 121),Z795⟩,⟨(R Z1154 u151 151),(R Z2325 u110 110),Z3425,(R Z1154 u151 151)⟩⟩,⟨⟨Z139,Z1553,Z2645,Z3908⟩,⟨(R u78 Z503 78),(R u101 Z1937 101),(R u57 Z2926 57),(R u78 Z503 78)⟩,⟨Z936,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3209 u110 110),Z936⟩,⟨Z1201,Z2390,Z3503,Z1201⟩⟩,⟨⟨Z247,Z1712,(R u114 Z2791 114),Z4023⟩,⟨Z565,(R u101 Z1987 101),(R u121 Z2943 121),Z565⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2201,Z3292,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),(R u79 Z2421 79),Z3608,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 (R u92 Z1437 92) 96),(R (R Z2487 u80 80) u110 110),Z3690⟩,⟨(R u1 Z420 1),Z1811,Z2839,Z4114⟩,⟨(R (R u78 Z718 78) u80 80),Z2046,(R u92 Z3098 92),(R (R u78 Z718 78) u80 80)⟩,⟨(R u85 Z1109 85),(R Z2273 u100 100),Z3318,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1524 u14 14) u32 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3817⟩,⟨Z479,(R u101 Z1895 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4153⟩,⟨Z894,(R u121 Z2093 121),Z3158,Z894⟩,⟨(R u85 Z1166 85),Z2340,Z3469,(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u96 (R u79 Z1582 79) 96),(R u114 Z2677 114),Z3923⟩,⟨Z516,(R u37 Z1959 37),(R u121 Z2930 121),Z516⟩,⟨(R (R Z957 u17 17) u27 27),(R Z2165 u110 110),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z957 u17 17) u27 27)⟩,⟨Z1214,(R Z2406 u15 15),Z3521,Z1214⟩⟩,⟨⟨(R u78 Z291 78),(R u114 Z1755 114),(R u114 Z2797 114),Z4033⟩,⟨Z576,(R u101 Z1998 101),(R u121 (R u114 Z2974 114) 121),Z576⟩,⟨(R u21 Z1046 21),Z2218,Z3296,(R u21 Z1046 21)⟩,⟨(R u121 Z1271 121),(R u79 Z2427 79),Z3613,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1449 21),(R u114 Z2579 114),Z3747⟩,⟨(R u65 Z440 65),(R u36 Z1822 36),Z2850,Z4121⟩,⟨(R (R u78 Z722 78) u110 110),Z2053,(R u57 Z3111 57),(R (R u78 Z722 78) u110 110)⟩,⟨Z1128,(R u37 Z2278 37),Z3323,Z1128⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u78 Z1538 78) 96),Z2626,Z3823⟩,⟨(R u78 Z491 78),(R u37 Z1907 37),Z2907,(R u78 Z491 78)⟩,⟨(R u114 Z922 114),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u114 Z922 114)⟩,⟨(R u85 Z1170 85),(R Z2351 u14 14),Z3475,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u96 (R u79 Z1589 79) 96),(R Z2698 u100 100),Z3931⟩,⟨(R u79 Z539 79),(R u37 Z1970 37),(R u121 Z2935 121),(R u79 Z539 79)⟩,⟨Z981,(R Z2169 u110 110),Z3242,Z981⟩,⟨(R u96 Z1219 96),(R u79 Z2412 79),Z3545,(R u96 Z1219 96)⟩⟩,⟨⟨(R u79 Z334 79),Z1765,Z2811,Z4041⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z2016 36),(R u121 Z2979 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1062 85),Z2222,(R u96 Z3300 96),(R u85 Z1062 85)⟩,⟨Z1305,Z2437,Z3639,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u92 Z1328 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨(R Z400 u80 80),(R u36 Z1775 36),Z2823,(R (R Z4055 u27 27) u91 91)⟩,⟨(R u92 Z611 92),Z2025,(R u121 Z3027 121),(R u92 Z611 92)⟩,⟨(R u21 Z1080 21),Z2256,(R u96 Z3305 96),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1490 85),(R u114 Z2591 114),Z3765⟩,⟨Z459,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2859,Z4130⟩,⟨(R (R u79 Z774 79) u80 80),Z2064,(R u121 Z3132 121),(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1140 21),(R u101 Z2316 101),Z3412,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u78 Z1543 78),Z2642,Z3871⟩,⟨Z499,(R u101 Z1932 101),(R u57 Z2923 57),Z499⟩,⟨(R u114 Z928 114),Z2135,Z3206,(R u114 Z928 114)⟩,⟨Z1189,Z2385,Z3496,Z1189⟩⟩,⟨⟨Z178,(R u96 (R u92 Z1639 92) 96),(R (R Z2776 u50 50) u53 53),Z3939⟩,⟨(R u79 Z551 79),(R Z1983 u167 167),(R u121 Z2940 121),(R u79 Z551 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3262,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1226 96),(R u79 Z2417 79),Z3603,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 (R u92 Z1433 92) 96),(R (R Z2484 u80 80) u110 110),Z3668⟩,⟨(R Z405 u80 80),Z1808,(R Z2832 u53 53),(R (R Z4062 u27 27) u91 91)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2031,(R u121 Z3039 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1103 85),Z2265,(R u96 Z3309 96),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1507,Z2606,Z3774⟩,⟨Z473,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4139⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u57 Z2076 57),(R u121 Z3144 121),(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1156 85),Z2330,Z3427,(R u85 Z1156 85)⟩⟩,⟨⟨Z141,(R (R (R Z1574 u15 15) u27 27) u32 32),Z2646,Z3909⟩,⟨(R u78 Z504 78),(R u101 Z1938 101),(R u57 Z2927 57),(R u78 Z504 78)⟩,⟨Z942,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3210 u110 110),Z942⟩,⟨(R Z1203 u32 32),Z2394,Z3506,(R Z1203 u32 32)⟩⟩,⟨⟨(R u78 Z284 78),(R u36 Z1723 36),(R u114 Z2792 114),Z4024⟩,⟨Z566,(R u101 Z1995 101),(R u121 Z2944 121),Z566⟩,⟨(R u92 Z1017 92),Z2205,Z3293,(R u92 Z1017 92)⟩,⟨(R u57 Z1245 57),(R u79 Z2424 79),Z3609,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 (R u92 Z1438 92) 96),Z2488,Z3697⟩,⟨(R u1 Z421 1),(R (R Z1813 u97 97) u100 100),Z2840,Z4115⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z2047,Z3099,(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u85 Z1110 85),(R Z2274 u100 100),Z3319,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1527 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3818⟩,⟨(R Z480 u14 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2887,Z4163⟩,⟨Z897,(R u121 Z2096 121),Z3168,Z897⟩,⟨(R u85 Z1167 85),Z2341,Z3470,(R u85 Z1167 85)⟩⟩,⟨⟨Z155,(R u96 Z1583 96),Z2680,(R (R Z3924 u27 27) u91 91)⟩,⟨Z521,(R u37 Z1960 37),(R u121 Z2931 121),Z521⟩,⟨(R (R Z962 u17 17) u27 27),(R Z2166 u110 110),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z962 u17 17) u27 27)⟩,⟨(R u96 Z1216 96),(R Z2408 u15 15),Z3522,(R u96 Z1216 96)⟩⟩,⟨⟨(R Z296 u69 69),Z1756,(R u114 Z2798 114),(R (R Z4034 u27 27) u91 91)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z2000 101),(R u121 Z2975 121),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1050 21),Z2219,(R u96 Z3297 96),(R u21 Z1050 21)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u79 Z2428 79),Z3632,(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1452 21),(R u114 Z2586 114),Z3752⟩,⟨(R u65 Z443 65),(R u36 Z1825 36),Z2851,Z4122⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z2057,(R u57 Z3112 57),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1129,(R u37 Z2281 37),Z3325,Z1129⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1539 96),Z2630,Z3825⟩,⟨(R u78 Z492 78),(R u37 Z1908 37),Z2908,(R u78 Z492 78)⟩,⟨(R u114 Z924 114),(R Z2112 u97 97),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u114 Z924 114)⟩,⟨(R u85 Z1171 85),(R Z2353 u14 14),Z3488,(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u79 Z1595 79),Z2753,Z3933⟩,⟨Z542,(R u37 Z1971 37),(R u121 Z2936 121),Z542⟩,⟨(R (R Z983 u81 81) u91 91),Z2170,Z3258,(R (R Z983 u81 81) u91 91)⟩,⟨Z1220,Z2413,Z3547,Z1220⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z1770 36),Z2812,Z4046⟩,⟨Z600,(R u36 Z2017 36),(R u121 (R u114 Z2980 114) 121),Z600⟩,⟨(R u85 Z1066 85),Z2250,Z3301,(R u85 Z1066 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2439,Z3641,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1339,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨Z402,Z1782,Z2824,(R (R Z4056 u27 27) u91 91)⟩,⟨(R Z613 u80 80),(R u36 Z2028 36),(R u121 Z3028 121),(R Z613 u80 80)⟩,⟨(R u21 Z1081 21),Z2259,(R u96 Z3306 96),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1493 85),(R u114 Z2592 114),Z3767⟩,⟨Z462,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2862,Z4132⟩,⟨(R (R u79 Z775 79) u80 80),(R u57 Z2067 57),(R u121 Z3137 121),(R (R u79 Z775 79) u80 80)⟩,⟨(R u21 Z1142 21),(R u101 Z2317 101),Z3422,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u78 Z1545 78),Z2643,(R (R Z3902 u27 27) u91 91)⟩,⟨Z500,(R u101 Z1934 101),(R u57 Z2924 57),Z500⟩,⟨(R u114 Z929 114),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3207 u110 110),(R u114 Z929 114)⟩,⟨Z1194,Z2387,Z3500,Z1194⟩⟩,⟨⟨Z179,(R u96 (R u92 Z1645 92) 96),(R (R Z2778 u50 50) u53 53),Z4017⟩,⟨(R u79 Z556 79),(R u101 Z1985 101),(R u121 Z2941 121),(R u79 Z556 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3263,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1227,(R u79 Z2418 79),Z3604,Z1227⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u92 Z1435 92),(R (R Z2485 u80 80) u110 110),Z3670⟩,⟨(R u1 Z408 1),Z1809,Z2837,(R (R Z4063 u27 27) u91 91)⟩,⟨(R u78 Z654 78),Z2035,Z3052,(R u78 Z654 78)⟩,⟨(R u85 Z1106 85),Z2268,(R u96 Z3310 96),(R u85 Z1106 85)⟩⟩,⟨⟨Z87,Z1518,Z2607,Z3810⟩,⟨Z474,(R u101 Z1889 101),(R (R Z2882 u52 52) u184 184),Z4140⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u57 Z2080 57),(R u121 Z3150 121),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1158 85),Z2332,Z3428,(R u85 Z1158 85)⟩⟩,⟨⟨Z149,(R (R (R Z1576 u15 15) u27 27) u32 32),(R u114 Z2674 114),Z3911⟩,⟨Z509,(R u101 Z1941 101),(R u57 Z2928 57),Z509⟩,⟨Z943,Z2158,Z3211,Z943⟩,⟨(R Z1206 u32 32),Z2399,Z3517,(R Z1206 u32 32)⟩⟩,⟨⟨(R u78 Z287 78),(R u36 Z1727 36),Z2794,Z4030⟩,⟨Z567,(R u101 Z1996 101),(R u121 Z2945 121),Z567⟩,⟨(R u92 Z1020 92),Z2211,(R u96 Z3294 96),(R u92 Z1020 92)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2425,Z3610,(R (R Z1256 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 (R u92 Z1439 92) 96),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3742⟩,⟨(R u65 Z434 65),(R (R Z1814 u97 97) u100 100),Z2841,Z4117⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z2051,Z3105,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u85 Z1111 85),(R Z2275 u100 100),Z3321,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u78 Z1529 78) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3820⟩,⟨(R Z481 u14 14),Z1905,Z2889,Z4164⟩,⟨(R (R Z906 u17 17) u50 50),(R u121 Z2100 121),Z3178,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1168 85),Z2343,Z3471,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u96 (R u79 Z1587 79) 96),(R u114 Z2684 114),Z3929⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 Z1961 37),(R u121 Z2932 121),(R (R Z533 u15 15) u27 27)⟩,⟨Z969,Z2167,(R (R (R Z3236 u59 59) u64 64) u191 191),Z969⟩,⟨(R u96 Z1217 96),Z2409,Z3524,(R u96 Z1217 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u114 Z1758 114),(R Z2803 u117 117),Z4039⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2009,(R u121 (R u114 Z2977 114) 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2220,Z3298,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1288,Z2429,Z3633,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1456 21),(R u114 Z2588 114),Z3754⟩,⟨(R u65 Z449 65),(R u36 Z1831 36),(R Z2855 u117 117),Z4123⟩,⟨(R (R u79 Z771 79) u80 80),(R Z2058 u100 100),(R u57 Z3117 57),(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1130 21),(R u37 Z2284 37),Z3326,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u78 Z1540 78) 96),Z2636,Z3854⟩,⟨Z495,(R u37 Z1910 37),Z2909,Z495⟩,⟨(R u114 Z925 114),Z2117,(R (R Z3183 u58 58) u190 190),(R u114 Z925 114)⟩,⟨Z1180,(R Z2354 u14 14),Z3489,Z1180⟩⟩,⟨⟨(R u36 Z161 36),(R u79 Z1599 79),Z2767,Z3936⟩,⟨(R u79 Z543 79),(R u37 Z1972 37),(R u121 Z2937 121),(R u79 Z543 79)⟩,⟨Z989,Z2188,Z3259,Z989⟩,⟨(R u96 Z1222 96),Z2414,Z3551,(R u96 Z1222 96)⟩⟩,⟨⟨Z336,(R u36 Z1771 36),Z2813,Z4048⟩,⟨(R u92 Z601 92),Z2019,(R u121 (R u114 Z2981 114) 121),(R u92 Z601 92)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2252,Z3302,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2444,Z3642,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
