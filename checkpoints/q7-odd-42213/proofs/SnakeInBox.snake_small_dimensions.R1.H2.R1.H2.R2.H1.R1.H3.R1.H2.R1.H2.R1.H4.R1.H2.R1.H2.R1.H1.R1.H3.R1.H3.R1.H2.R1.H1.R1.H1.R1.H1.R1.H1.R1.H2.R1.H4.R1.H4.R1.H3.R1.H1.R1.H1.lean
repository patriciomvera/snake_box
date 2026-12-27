import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s2612503 : Store4 := (node (node (node (node (node (lf 57349) (lf 29140480991253) (lf 17114587351) (lf 98966247473176)) (node (lf 7674638256168252833928) (lf 139100905971885) (lf 140753461969072) (lf 7674638256168252833928)) (node (lf 122058542678170) (lf 127008023044231) (lf 68727731888189) (lf 122058542678170)) (node (lf 3288703013) (lf 51132995510293) (lf 3326247) (lf 3288703013))) (node (node (lf 11074117765) (lf 1107989974287270054) (lf 56631493189671) (lf 1572928)) (node (lf 46732801122309) (lf 1564859) (lf 2023603) (lf 46732801122309)) (node (lf 1315075283132653572) (lf 1695949) (lf 69827176546398) (lf 1315075283132653572)) (node (lf 1433647) (lf 51682885648406) (lf 3178821) (lf 1433647))) (node (node (lf 22541129293831) (lf 106115288703129) (lf 2072813) (lf 138553901154406)) (node (lf 47830433718291) (lf 35738154827808) (lf 2007221) (lf 47830433718291)) (node (lf 1324114368627269638) (lf 7449862223) (lf 17249018049) (lf 1324114368627269638)) (node (lf 35737416622121) (lf 1117012018962530456) (lf 3293515) (lf 35737416622121))) (node (node (lf 11342585993) (lf 68723570860085) (lf 16040911023) (lf 11342585993)) (node (lf 972878684850651272) (lf 1613957) (lf 2056315) (lf 972878684850651272)) (node (lf 468400752277356552) (lf 14027432081) (lf 3277077) (lf 468400752277356552)) (node (lf 12953460905) (lf 1567320846287716428) (lf 3178861) (lf 12953460905)))) (node (node (node (lf 1106053) (lf 29140413874196) (lf 23757373539) (lf 138548666662936)) (node (lf 3422740499) (lf 69823350956091) (lf 1007667) (lf 3422740499)) (node (lf 158331889188880) (lf 14564335813) (lf 68727664771132) (lf 158331889188880)) (node (lf 7315365933) (lf 50583239688212) (lf 3260715) (lf 7315365933))) (node (node (lf 1105927) (lf 135252682358950) (lf 468430992672604198) (lf 117661971955796)) (node (lf 117108257235091) (lf 17114325167) (lf 1859795) (lf 117108257235091)) (node (lf 11611218085) (lf 7315497029) (lf 9445881521099734106334) (lf 11611218085)) (node (lf 4228243495) (lf 1108007568621101266) (lf 3293509) (lf 4228243495))) (node (node (lf 9739988966106397196292) (lf 4228358203) (lf 16980484269) (lf 9739988966106397196292)) (node (lf 18143619768341) (lf 9445602264933595545760) (lf 16712130775) (lf 18143619768341)) (node (lf 15503532199) (lf 14966989007) (lf 3195139) (lf 15503532199)) (node (lf 26941055115281) (lf 6376087635) (lf 3244381) (lf 26941055115281))) (node (node (lf 13758505101) (lf 68723570810925) (lf 140203773452495) (lf 13758505101)) (node (lf 1269907) (lf 1630279) (lf 8523833435) (lf 1269907)) (node (lf 828759099802173604) (lf 6107603027) (lf 3162395) (lf 828759099802173604)) (node (lf 1466419) (lf 16980353237) (lf 3342701) (lf 1466419)))) (node (node (node (lf 2483101701) (lf 6936804533563976614036) (lf 129757540286628) (lf 117659019165736)) (node (lf 945853788618653843) (lf 12953575611) (lf 2023669) (lf 945853788618653843)) (node (lf 10805780625) (lf 114362498449544) (lf 9445872513900345131228) (lf 10805780625)) (node (lf 15906250925) (lf 8117540287063797563540) (lf 3227955) (lf 15906250925))) (node (node (lf 4764917767) (lf 16711622837) (lf 1108016365720846534) (lf 1753174)) (node (lf 10268876933) (lf 35738356260913) (lf 16980582645) (lf 10268876933)) (node (lf 12148121765) (lf 15906480325) (lf 9445881518900173848766) (lf 12148121765)) (node (lf 12819243183) (lf 14564384981) (lf 3227975) (lf 12819243183))) (node (node (lf 10268778631) (lf 12819341499) (lf 15906480301) (lf 10268778631)) (node (lf 13745371906056) (lf 1613893) (lf 2089207) (lf 13745371906056)) (node (lf 1035923583082487942) (lf 13893165199) (lf 3260675) (lf 1035923583082487942)) (node (lf 11879702697) (lf 16846151899) (lf 3211615) (lf 11879702697))) (node (node (lf 11745239183) (lf 12685107381) (lf 17248936173) (lf 11745239183)) (node (lf 990879889287708812) (lf 1468229558850871302) (lf 16980599003) (lf 990879889287708812)) (node (lf 828759099802157192) (lf 14430150867) (lf 3195173) (lf 828759099802157192)) (node (lf 1482931) (lf 69825364418639) (lf 3342703) (lf 1482931)))) (node (node (node (lf 4630683653) (lf 9002857884217955877012) (lf 1892455) (lf 1474612)) (node (lf 46732801122323) (lf 17114341567) (lf 2007219) (lf 46732801122323)) (node (lf 12953329817) (lf 647245) (lf 9335178535360133824700) (lf 12953329817)) (node (lf 12684992653) (lf 9003002018649834291348) (lf 3244349) (lf 12684992653))) (node (node (lf 11208351879) (lf 12416524441) (lf 66527500754985) (lf 1884262)) (node (lf 12147925125) (lf 292768064666468384) (lf 2072821) (lf 12147925125)) (node (lf 1368103) (lf 7449747535) (lf 17249067257) (lf 1368103)) (node (lf 16040452263) (lf 136903762043033) (lf 3162443) (lf 16040452263))) (node (node (lf 10268778629) (lf 9224227824150620029082) (lf 69826438291503) (lf 10268778629)) (node (lf 119309428007049) (lf 1679557) (lf 2039929) (lf 119309428007049)) (node (lf 216195324652584968) (lf 14027448465) (lf 3350935) (lf 216195324652584968)) (node (lf 97318390276241) (lf 1810525) (lf 3342687) (lf 97318390276241))) (node (node (lf 6493974569610265067656) (lf 12953559213) (lf 140753462198480) (lf 6493974569610265067656)) (node (lf 12819062927) (lf 15503909063) (lf 16846119099) (lf 12819062927)) (node (lf 1433773) (lf 14430134419) (lf 3326245) (lf 1433773)) (node (lf 1466515) (lf 14967070935) (lf 3342715) (lf 1466515))))) (node (node (node (node (lf 155653) (lf 33538661720085) (lf 17114587343) (lf 105563317338136)) (node (lf 1543675923) (lf 16980091061) (lf 140753327751344) (lf 1543675923)) (node (lf 122058542678158) (lf 1035945575865442438) (lf 68726792364093) (lf 122058542678158)) (node (lf 4094042157) (lf 50583239802948) (lf 3162411) (lf 4094042157))) (node (node (lf 11074183301) (lf 135252682408114) (lf 61029808136231) (lf 126456722931776)) (node (lf 10182836929063844724740) (lf 17114325179) (lf 2056419) (lf 10182836929063844724740)) (node (lf 1315079681447600132) (lf 14631420108) (lf 69827176546366) (lf 1315079681447600132)) (node (lf 3288719399) (lf 47834259308566) (lf 3195205) (lf 3288719399))) (node (node (lf 22541666164743) (lf 106115288604825) (lf 1941709) (lf 139653412798566)) (node (lf 47830433718279) (lf 141300197695665) (lf 16443416757) (lf 47830433718279)) (node (lf 11745435815) (lf 7449731087) (lf 1157564759124410560) (lf 11745435815)) (node (lf 26941189333009) (lf 1794139) (lf 3342667) (lf 26941189333009))) (node (node (lf 11342651529) (lf 35738221977645) (lf 17114718415) (lf 11342651529)) (node (lf 972878685320454280) (lf 14295867589) (lf 8523849851) (lf 972878685320454280)) (node (lf 101716168335525) (lf 1712273) (lf 3211543) (lf 101716168335525)) (node (lf 11879653521) (lf 14832853205) (lf 3195245) (lf 11879653521)))) (node (node (node (lf 9798992004) (lf 32988905898004) (lf 1892579) (lf 139648178307096)) (node (lf 5570224147) (lf 69823350956079) (lf 811059) (lf 5570224147)) (node (lf 1319065) (lf 14564335753) (lf 563017030879117372) (lf 1319065)) (node (lf 3984766962290204639244) (lf 121510599237843) (lf 3309867) (lf 3984766962290204639244))) (node (node (lf 1543577607) (lf 12953526453) (lf 495453140528185382) (lf 1736788)) (node (lf 12147925139) (lf 2089151) (lf 1859763) (lf 12147925139)) (node (lf 12148088997) (lf 7315628109) (lf 9445881521099734106302) (lf 12148088997)) (node (lf 7449468967) (lf 1108004270019068102) (lf 3342661) (lf 7449468967))) (node (node (lf 92918464454791) (lf 4094124083) (lf 15906480301) (lf 92918464454791)) (node (lf 13745439023113) (lf 9445602264933595480224) (lf 2040055) (lf 13745439023113)) (node (lf 11745419399) (lf 16040730831) (lf 3219847) (lf 11745419399)) (node (lf 35737416605713) (lf 8255168603) (lf 3277149) (lf 35737416605713))) (node (node (lf 13758734477) (lf 11658900736126696767532) (lf 140203773452463) (lf 13758734477)) (node (lf 1532059) (lf 56630687948871) (lf 8523833403) (lf 1532059)) (node (lf 792726454291169416) (lf 5704933395) (lf 3293473) (lf 792726454291169416)) (node (lf 3959857203) (lf 16980353229) (lf 3211631) (lf 3959857203)))) (node (node (node (lf 4630585349) (lf 9002857885867424759972) (lf 134155586797732) (lf 1376296)) (node (lf 1220629) (lf 140200686117051) (lf 2056437) (lf 1220629)) (node (lf 12953329817) (lf 118760544960648) (lf 9445872513900345131196) (lf 12953329817)) (node (lf 12684992677) (lf 9003002018649834406036) (lf 3277107) (lf 12684992677))) (node (node (lf 4765048839) (lf 12953526441) (lf 1108016365720846502) (lf 126458199326806)) (node (lf 12147957909) (lf 35738356260897) (lf 2040053) (lf 12147957909)) (node (lf 11611185285) (lf 8707854109071898083468) (lf 9408965512754617893054) (lf 11611185285)) (node (lf 16040468655) (lf 136903762043093) (lf 3260743) (lf 16040468655))) (node (node (lf 11342520455) (lf 16845889723) (lf 139104127393965) (lf 11342520455)) (node (lf 17593863946248) (lf 1459212463857246212) (lf 16577781975) (lf 17593863946248)) (node (lf 1384489) (lf 16040714383) (lf 3293443) (lf 1384489)) (node (lf 12953460911) (lf 14967070875) (lf 3277151) (lf 12953460911))) (node (node (lf 13892722831) (lf 139100906021045) (lf 16040960177) (lf 13892722831)) (node (lf 990895282853200020) (lf 14430101703) (lf 16980598971) (lf 990895282853200020)) (node (lf 385069) (lf 14698586323) (lf 3227941) (lf 385069)) (node (lf 12550840499) (lf 1576312102422495310) (lf 3252619) (lf 12550840499)))) (node (node (node (lf 4630814725) (lf 9002857885867424645268) (lf 61029942616135) (lf 126455917625396)) (node (lf 29138736029701) (lf 12953575599) (lf 2056439) (lf 29138736029701)) (node (lf 1351717) (lf 745549) (lf 9445872510601273245884) (lf 1351717)) (node (lf 15906349229) (lf 1761367) (lf 3211583) (lf 15906349229))) (node (node (lf 13356032135) (lf 16711622825) (lf 1941613) (lf 2031736)) (node (lf 14295408773) (lf 35738289143856) (lf 16980549845) (lf 14295408773)) (node (lf 56628003282983) (lf 6375989319) (lf 17249067201) (lf 56628003282983)) (node (lf 12819226767) (lf 16711885013) (lf 3195211) (lf 12819226767))) (node (node (lf 11342520453) (lf 1548349) (lf 1648378493358686254) (lf 11342520453)) (node (lf 828750302635262088) (lf 13758931077) (lf 1153058410315284696) (lf 828750302635262088)) (node (lf 468400752277372964) (lf 14027448465) (lf 3178761) (lf 468400752277372964)) (node (lf 11879686313) (lf 68725718605909) (lf 3162467) (lf 11879686313))) (node (node (lf 7674566190327676371080) (lf 139101174472877) (lf 140753462198448) (lf 7674566190327676371080)) (node (lf 14966841487) (lf 14430036103) (lf 1144052860663316666) (lf 14966841487)) (node (lf 1532077) (lf 14698569875) (lf 3211559) (lf 1532077)) (node (lf 1482805) (lf 17114587355) (lf 117657408552976) (lf 1482805))))) (node (node (node (node (lf 155655) (lf 32988906012708) (lf 1144036915530088654) (lf 117657945423896)) (node (lf 3422724115) (lf 16980091053) (lf 1007715) (lf 3422724115)) (node (lf 1318945) (lf 14564253893) (lf 68727664902236) (lf 1318945)) (node (lf 4094009381) (lf 50583239802900) (lf 3195179) (lf 4094009381))) (node (node (lf 13221798021) (lf 135252279705766) (lf 495453140528414790) (lf 138551351017536)) (node (lf 10268876947) (lf 17114325179) (lf 2056403) (lf 10268876947)) (node (lf 99517413531813) (lf 1679437) (lf 69827176415294) (lf 99517413531813)) (node (lf 4228259887) (lf 9076798002144061571270) (lf 3227973) (lf 4228259887))) (node (node (lf 22541666164741) (lf 136901614182553) (lf 1941677) (lf 138555109113976)) (node (lf 1252013892092182534) (lf 7121298999747529801888) (lf 17114800375) (lf 1252013892092182534)) (node (lf 127005338443943) (lf 4058707078566841466894) (lf 3162371) (lf 127005338443943)) (node (lf 35737416622097) (lf 6376104027) (lf 3178845) (lf 35737416622097))) (node (node (lf 9731940485) (lf 68723839311925) (lf 17114718383) (lf 9731940485)) (node (lf 7969822190145161560200) (lf 13758931077) (lf 8389615707) (lf 7969822190145161560200)) (node (lf 101716705222823) (lf 1728595) (lf 3277079) (lf 101716705222823)) (node (lf 12953460881) (lf 16980353243) (lf 3244397) (lf 12953460881)))) (node (node (node (lf 1089541) (lf 103916265447589) (lf 134156258132164) (lf 98967321215016)) (node (lf 14161191059) (lf 1432179870104240174) (lf 679987) (lf 14161191059)) (node (lf 1319057) (lf 118761216065732) (lf 68726725247036) (lf 1319057)) (node (lf 11879686309) (lf 119311307530389) (lf 3326251) (lf 11879686309))) (node (node (lf 4764803079) (lf 12416622761) (lf 127008828350631) (lf 126458065109076)) (node (lf 14295408787) (lf 17114325167) (lf 1728691) (lf 14295408787)) (node (lf 11342749829) (lf 14832771277) (lf 9445881521099733975230) (lf 11342749829)) (node (lf 7449600047) (lf 1108007568621101254) (lf 3162439) (lf 7449600047))) (node (node (lf 9731907719) (lf 4228341811) (lf 16980484301) (lf 9731907719)) (node (lf 18143619751945) (lf 9445602264933327044768) (lf 17114783975) (lf 18143619751945)) (node (lf 15503581351) (lf 14966972615) (lf 3227907) (lf 15503581351)) (node (lf 35737416572945) (lf 14967087323) (lf 3293533) (lf 35737416572945))) (node (node (lf 918828891648401540) (lf 12953559227) (lf 140203773255855) (lf 918828891648401540)) (node (lf 1794203) (lf 56630687883271) (lf 13946306041455445753914) (lf 1794203)) (node (lf 828755251310133384) (lf 6107619411) (lf 3326241) (lf 828755251310133384)) (node (lf 3557187603) (lf 1826911) (lf 3244399) (lf 3557187603)))) (node (node (node (lf 4630618117) (lf 9002857885867424759956) (lf 1099008066618687652) (lf 139649252048936)) (node (lf 29138736029715) (lf 12953575599) (lf 2007267) (lf 29138736029715)) (node (lf 12953329809) (lf 118761216065672) (lf 9445872513900345000124) (lf 12953329809)) (node (lf 11611185293) (lf 9002984002601856041108) (lf 3309875) (lf 11611185293))) (node (node (lf 11208302727) (lf 12953526425) (lf 1108012517094375590) (lf 136353804124246)) (node (lf 14295441557) (lf 35738356162593) (lf 16712114389) (lf 14295441557)) (node (lf 12148056197) (lf 1695823) (lf 17249067261) (lf 12148056197)) (node (lf 12819226791) (lf 16711885015) (lf 3293511) (lf 12819226791))) (node (node (lf 9731907717) (lf 12550824091) (lf 1957999) (lf 9731907717)) (node (lf 17593863929864) (lf 178125984538628) (lf 2023655) (lf 17593863929864)) (node (lf 26940786647049) (lf 8781650092566125265038) (lf 3318163) (lf 26940786647049)) (node (lf 11879702673) (lf 14698569883) (lf 3293535) (lf 11879702673))) (node (node (lf 13892968591) (lf 16980091067) (lf 17248936113) (lf 13892968591)) (node (lf 990895282853200012) (lf 15503843527) (lf 17114816731) (lf 990895282853200012)) (node (lf 483373) (lf 14295916691) (lf 3260709) (lf 483373)) (node (lf 12148170899) (lf 1576329145188302926) (lf 3187075) (lf 12148170899)))) (node (node (node (lf 10000343173) (lf 12819308711) (lf 61029808365639) (lf 139650057355316)) (node (lf 46730922074117) (lf 140200686117039) (lf 2023651) (lf 46730922074117)) (node (lf 29140078370853) (lf 745551) (lf 2089087) (lf 29140078370853)) (node (lf 15906218125) (lf 52232641372183) (lf 3277119) (lf 15906218125))) (node (node (lf 891803995215036551) (lf 16711622809) (lf 200119438647372) (lf 2064508)) (node (lf 14295670933) (lf 35738289143840) (lf 16980549813) (lf 14295670933)) (node (lf 56627600613383) (lf 7449731143) (lf 17249050873) (lf 56627600613383)) (node (lf 16040452239) (lf 14564368537) (lf 3244363) (lf 16040452239))) (node (node (lf 92919001391241) (lf 35738222026805) (lf 17114718439) (lf 92919001391241)) (node (lf 972865490711117960) (lf 1745093) (lf 1153058410315284664) (lf 972865490711117960)) (node (lf 468396903785332744) (lf 1712333) (lf 3326217) (lf 468396903785332744)) (node (lf 12953460909) (lf 68725718556749) (lf 3228003) (lf 12953460909))) (node (node (lf 7674638256168252850316) (lf 16980123837) (lf 130857723101360) (lf 7674638256168252850316)) (node (lf 104464343318670) (lf 15503777927) (lf 2072701) (lf 104464343318670)) (node (lf 12483674284) (lf 981902380739747986) (lf 3227943) (lf 12483674284)) (node (lf 33538661834789) (lf 140202699579599) (lf 1179664) (lf 33538661834789))))) (node (node (node (node (lf 141838207991812) (lf 32988906012692) (lf 1859683) (lf 1245208)) (node (lf 1812127763) (lf 1564735) (lf 1007699) (lf 1812127763)) (node (lf 35736342700049) (lf 14564253833) (lf 68727664902204) (lf 35736342700049)) (node (lf 7315234853) (lf 46734747664404) (lf 3244331) (lf 7315234853))) (node (node (lf 7231862348606289805445) (lf 135252682408102) (lf 495453140528414758) (lf 139650862661696)) (node (lf 99516071190675) (lf 1564847) (lf 2056371) (lf 99516071190675)) (node (lf 95119098552453) (lf 6241755205) (lf 69826371108926) (lf 95119098552453)) (node (lf 7449485359) (lf 999917878962176198) (lf 3260741) (lf 7449485359))) (node (node (lf 22541666230281) (lf 9150449853405299277976) (lf 16980484301) (lf 139654889193596)) (node (lf 1253401) (lf 9445602264933595545776) (lf 16712130791) (lf 1253401)) (node (lf 11342766215) (lf 14027448519) (lf 3187075) (lf 11342766215)) (node (lf 35737416605737) (lf 8255152219) (lf 3195229) (lf 35737416605737))) (node (node (lf 11611021453) (lf 68723839311917) (lf 16040714415) (lf 11611021453)) (node (lf 155037179535378) (lf 14295801989) (lf 8389615675) (lf 155037179535378)) (node (lf 6789194545579406164104) (lf 5839167571) (lf 3293463) (lf 6789194545579406164104)) (node (lf 7084346957107568115856) (lf 14832804045) (lf 3309933) (lf 7084346957107568115856)))) (node (node (node (lf 1409359877) (lf 101716973625493) (lf 134156258132132) (lf 105564391079976)) (node (lf 14161240211) (lf 1432213954964701230) (lf 67076786634802) (lf 14161240211)) (node (lf 1581217) (lf 972891882010476680) (lf 141304224653533) (lf 1581217)) (node (lf 12685025453) (lf 9003002018649834406084) (lf 3162419) (lf 12685025453))) (node (node (lf 2617434119) (lf 12416622745) (lf 131407143297191) (lf 136353669906516)) (node (lf 117110136283283) (lf 1581121) (lf 9224480056518695862450) (lf 117110136283283)) (node (lf 99517413499013) (lf 15906513101) (lf 9445881521099197104318) (lf 99517413499013)) (node (lf 11879702695) (lf 1108007568553951430) (lf 3211591) (lf 11879702695))) (node (node (lf 92919001325703) (lf 4501284810151336230938) (lf 16980484269) (lf 92919001325703)) (node (lf 17593863946260) (lf 9445602263833815416992) (lf 17114783959) (lf 17593863946260)) (node (lf 15503515783) (lf 16040714439) (lf 3252619) (lf 15503515783)) (node (lf 106114751783081) (lf 16846135515) (lf 3342685) (lf 106114751783081))) (node (node (lf 9731956871) (lf 139101174472891) (lf 1144045712428351662) (lf 9731956871)) (node (lf 846764701211852940) (lf 1468220762757849094) (lf 17114833147) (lf 846764701211852940)) (node (lf 828759099802173576) (lf 5839151123) (lf 3178789) (lf 828759099802173576)) (node (lf 1378133375302656018) (lf 69825364451415) (lf 3285391) (lf 1378133375302656018)))) (node (node (node (lf 2483200005) (lf 9002839869819446395028) (lf 134156257886372) (lf 105565196386356)) (node (lf 46730922074131) (lf 1581247) (lf 2007251) (lf 46730922074131)) (node (lf 10805780625) (lf 118761216049288) (lf 9445872513899808129212) (lf 10805780625)) (node (lf 15906218149) (lf 9003002017000365523092) (lf 3178813) (lf 15906218149))) (node (node (lf 13355786375) (lf 16711688377) (lf 1108016365720617126) (lf 139652339056726)) (node (lf 99516071190661) (lf 35738221944865) (lf 16712114357) (lf 99516071190661)) (node (lf 810742502202318980) (lf 6376005711) (lf 141304359002305) (lf 810742502202318980)) (node (lf 11745419407) (lf 14564384921) (lf 3342663) (lf 11745419407))) (node (node (lf 92919001325701) (lf 16845856923) (lf 69826438291535) (lf 92919001325701)) (node (lf 101715094446217) (lf 14295867589) (lf 2023639) (lf 101715094446217)) (node (lf 57727649128485) (lf 1712335) (lf 3326211) (lf 57727649128485)) (node (lf 106114751766697) (lf 9224371956933029675162) (lf 3318163) (lf 106114751766697))) (node (node (lf 927837190414786694) (lf 12953559221) (lf 15906513073) (lf 927837190414786694)) (node (lf 990895282853150860) (lf 13893165191) (lf 17114816699) (lf 990895282853150860)) (node (lf 163831125229612) (lf 14698602707) (lf 3309861) (lf 163831125229612)) (node (lf 1532083) (lf 140202699612375) (lf 3219847) (lf 1532083)))) (node (node (node (lf 11074084997) (lf 104465954128038) (lf 61029808365607) (lf 117660629778496)) (node (lf 46732801155093) (lf 17114341567) (lf 2023635) (lf 46732801155093)) (node (lf 29139809902597) (lf 181425459019852) (lf 69827243532351) (lf 29139809902597)) (node (lf 8707709976289488437388) (lf 51682885648454) (lf 3350935) (lf 8707709976289488437388))) (node (node (lf 1122313) (lf 106115288703145) (lf 200118431744044) (lf 2080894)) (node (lf 117110136283269) (lf 35738289045536) (lf 2007253) (lf 117110136283269)) (node (lf 1324083581899038726) (lf 5302181903) (lf 17249050817) (lf 1324083581899038726)) (node (lf 1450033) (lf 16711884953) (lf 3260747) (lf 1450033))) (node (node (lf 10268844169) (lf 68723839311931) (lf 16040911055) (lf 10268844169)) (node (lf 972878685320454292) (lf 14295801989) (lf 1121531563521802424) (lf 972878685320454292)) (node (lf 468400752277372936) (lf 14027432081) (lf 3178773) (lf 468400752277372936)) (node (lf 11879686289) (lf 1567303803656110156) (lf 3309923) (lf 11879686289))) (node (node (lf 7674638256168252850312) (lf 12685058221) (lf 1153052362329948336) (lf 7674638256168252850312)) (node (lf 122056529363086) (lf 127007486173319) (lf 68727732019293) (lf 122056529363086)) (node (lf 1417261) (lf 1744981) (lf 3309863) (lf 1417261)) (node (lf 33538661834773) (lf 14967038159) (lf 92369177608216) (lf 33538661834773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89a324c3e90a31 0x86a10fc21f0942 0x9fc108c2110932 0x88a097c0b9025e) (w 0x138c292421b83e2 0x192e1b383a0844f 0x3be0c9819501dd 0xa4e149829d02f9)) (q (w 0x145e28d84930a2d 0x85228dc09f040d 0x105a326c2770482 0x1da208c411092a) (w 0x125c1c84077837a 0xd9c1c241bd8732 0xe9c24f83ac8723 0xb7e16f83948733))) (q (q (w 0xa46148829b02f9 0xa6e30383bf0c75 0xe9e27785370a29 0x136a1d6c5f70b75) (w 0xedc31844178962 0x193e155821e8a6f 0x194626882ab0445 0x183a329c4410819)) (q (w 0x180a307c2350472 0x183e30785ff0466 0xe7c32ac4870a41 0x19660f886508caf) (w 0x5f232dc5630189 0xb5c0de465d83ae 0x197e08580fe85af 0x159a330c4410a2d)))) (q (q (q (w 0x12ec31745558aaa 0x175c2e045678962 0x198e0bb831f0b16 0x195a332c46502f9) (w 0x2a19fc33f0686 0xa7c166434385f6 0x1632333c1130caf 0x88a2c6c1770ab2)) (q (w 0x51c10f466989a2 0x5f2336c2970cd7 0x6340be466f89e6 0xfac22385168ce3) (w 0x19ce1b38386888f 0x85233ac2fb0755 0x50c10f46778506 0xa8e151817c8cf3))) (q (q (w 0x19ee24f84ad0449 0xe1a33ec4d10449 0x162c0bb467f891a 0x1a061a7846e8b17) (w 0x19de0f884bd0ced 0xb5a341c1e102dd 0xb741ca42d787ce 0x1a1e27185088d0b)) (q (w 0x1012072c0b101c9 0xb7420943d387a6 0x1a2627c84ae880b 0x116c18f83ad0bd5) (w 0x1a3627785288d17 0x1c2c385f30a99 0x9cc140817c8d1f 0x15242a5865a84e7))))) (q (q (q (q (w 0x3b41eb4281800e 0x3b41f283d68a97 0x196e226840c87af 0x9d613a828502f9) (w 0x2422abc5590aad 0x64c0be455983ea 0x86c10b82150542 0x7dc257469183e2)) (q (w 0x151c2d082d48d27 0x1a5e18f85b90d2b 0x141234cc1f702f9 0xfb41cf469b89c6) (w 0x27c24682088d3b 0xd1c22583228d3f 0x13721a3c48108f6 0xeec26d46a18966))) (q (q (w 0x1a9613282c08d47 0x1412353c4f702f9 0x121c1c246a98876 0x153c2a680068d57) (w 0x153e259840c8a9b 0x1ab6104848d0709 0x1a22357c0eb0201 0x994284468986ee)) (q (w 0x1ace2c685f08d63 0x88a35ac3290a09 0x1ae60a686b78d32 0x148a35dc1f10425) (w 0x1a3c0bb46bd850e 0x1afe09886ba8d1f 0x81a356c09f0d59 0x99404f86c18912)))) (q (q (q (w 0x161c0bb46c38d62 0x16f62de831e8b0f 0x1b1613f827102f9 0x121e1c184870a11) (w 0x152e27a83fb0a95 0x822363c1930429 0x8c435d46c9813e 0x1b3622785188d97)) (q (w 0x103a367c2310435 0x122429246d1889e 0x151c2a280068da7 0x1b5607481008a8f) (w 0x151600386950a89 0x13d434ac3fb0a65 0x1b662cd828c8daf 0x14aa36dc3670745))) (q (q (w 0xa2435946dd89de 0x148429281ad08b6 0x1b7e1dd84de8d67 0x3da370c2e70825) (w 0xaac29946e3821e 0x81c24485088dcb 0x15a62fa85688dcf 0x6f2374c1df00f9)) (q (w 0x3a404842e785ce 0xdd40fc80ad0dd7 0x1bbe15285328ddb 0x12ba378c0ed01e5) (w 0x174212ac25704aa 0x1bba12bc31f075a 0x8f426f43ad89ee 0x1bbe1dc823d8966)))))) (q (q (q (q (q (w 0x17f2379c135042d 0x11442a746f5808e 0xd3426d8323060a 0x14c424984f50d4e) (w 0x131c0a6821d0a56 0x131c350842f085a 0x12dc11884dc885b 0x10b6216863e8def)) (q (w 0x18fa37cc09f0ce5 0x1b7a216c42d0a72 0x1c403f46df896a 0x131c20584348df7) (w 0x9b413c817c8dfb 0x168e2fb85a284db 0x198a37fc19501ed 0x10ca380c45708b2))) (q (q (w 0x6d40a847038816 0x1c16256867b0446 0xa42383c4e30a41 0xb2616482cf03ba) (w 0x962072c05901c9 0xa64110470981d6 0x1104289470b89a2 0x19c60d886708e1b)) (q (w 0x85a387c0370869 0x1a388c4950956 0x53c11245578aae 0x1bce26086f28e27) (w 0x1fa38ac0710205 0xaa4151471780de 0x86c0da82248547 0x135410d471983e2)))) (q (q (q (w 0x1b1e36382168e37 0x40a38ec287043d 0x6de153821f036e 0xd52348c7190d21) (w 0x1a9c295471f80e6 0xd401c80788e43 0x110c16c840c8e47 0x9ec137817c8e4b)) (q (w 0x1ca6253852a8e4f 0x87a395c40b0861 0x138c291472d852e 0x14b423286a68e5f) (w 0x128c20a47318a62 0x14bc24d85308e67 0x1de1a980768a5f 0x1b3a298c4b70d95))) (q (q (w 0x132c37b46cb8996 0x1bde11786588d9f 0x1012326c0b30c99 0x12e43684405897e) (w 0x1b8625f86e08da3 0x1c1235cc4d50d71 0xfc419f4705893e 0x154e2a98006867f)) (q (w 0x1a2a4c549000d 0x160c0bb40078aa2 0x160e2c281768aa3 0x7ba0bbc58902ed) (w 0x164c0f745858b22 0x16462ca81ee8b13 0xc7a0f7c58f03dd 0x16ec18f458f8b72))))) (q (q (q (q (w 0x16562df831e8b27 0xc7a2dcc5c1063d 0x1774204431f8b86 0x16fe2ef84088b77) (w 0x13b2204c5db0811 0x17d42d644ed8bf2 0x15462fa85508b5b 0x163a0f7c5f503dd)) (q (w 0x17d4204458f8bea 0x15c62fb85708813 0x178a2e0c5f70b8d 0x17dc2a445c38bee) (w 0x160e2fb85828a93 0x15ca2c9c5f70b25 0x17cc2be45738be6 0x16962f985a48afb))) (q (q (w 0x16122d8c5f30b61 0x17cc2dd45858be6 0x15d62f785748b77 0x16ca2d3c5ef0b4d) (w 0x17bc00345b38bde 0x5de2f78176800f 0x15aa2cac5ef0b29 0x175c2d4456b8bae)) (q (w 0x16d62eb85b48b53 0x17522e3c5d70b99 0x175c2a945cd8bae 0x16e62eb85b88aa7) (w 0x16022bcc59f0af1 0x167c2ae45818b3e 0x15b62cf856c8abb 0x87a2cfc2330cd9)))) (q (q (q (w 0x7ac34745d58d72 0x81c08f85d783da 0x135421a45db8416 0x19a22efc1490bbb) (w 0x52421945e38546 0xb3614a82cc8bdf 0x81a2f9c4550a45 0x64433745f58cfe)) (q (w 0x1a3a0c8c5170a2a 0x14b22fbc13b027a 0x21c07345f989de 0x39e25283aa810f) (w 0xf5a334c1f30e11 0xf5e27883f906ee 0x3a40fa83790121 0x133c2fc466d8156))) (q (q (w 0xffc1fc83228cdf 0x19402a80808cff 0x1c5e02687168d73 0xb1239ac29f0595) (w 0x19c03c47378456 0xa5c39b473980de 0x1cee1ff83988e6f 0x148a39ec4e70a11)) (q (w 0x8620d2c1a5034e 0x14ec39a473f83e2 0x7c411582148e6b 0x1d0e29a868c8e83) (w 0x161a2fcc2ab0bf1 0x1cf23a2c24d0b0a 0x43c39a473d84be 0x11404e80d48e8f))))))) (q (q (q (q (q (q (w 0xa2427585248e93 0x117417c84308e97 0x1d3e14482bc8e9b 0x14ca3a8c0250015) (w 0xa1c292475388ba 0x1d5e27585228eab 0x1d66039835b00f9 0xb2a35ec4550d79)) (q (w 0xa7c087873103ba 0x17c422d475b8a76 0x1d76133868e8be3 0x10ca3afc4f30e11) (w 0x97c3a7476188ba 0x7040e3858a8e9f 0x1d9614582be8ec7 0x1d9e230814d0865))) (q (q (w 0x10c23b4c59d051d 0xbe422e83af0952 0x1db626b83a88ed7 0x57233ac4d70ce9) (w 0xda41c1476f8272 0x14ec149873086d3 0x74c14987208ee3 0x5f2149c53b03ba)) (q (w 0x13cc21a84310372 0x145c28a84490946 0xd5c1ae83228e43 0x144e27985128ee7) (w 0x5f23bac461086d 0x8923bbc1dd03a6 0x12a421a476f8ede 0xbcc1914779875e)))) (q (q (q (w 0x1df6057800a8ef7 0xb6e1af82db062d 0xe923bfc2670581 0xb6a1d2c2f307fe) (w 0x2bc1ca42db80aa 0xe561bc800a815f 0x1f23c0c06901ed 0x8523c1c1d500e2)) (q (w 0x136a3c2c0bd0d8a 0xbba3c3c4c50a72 0x16a42f347898066 0x643c5c43f05aa) (w 0xb020c4c3850312 0x50c11041cb8396 0x1d36267874c8f1b 0x1474218842d0865))) (q (q (w 0x994283442d898a 0x15442f0843e898b 0x1e4622085188f1f 0xb323c9c34d0605) (w 0xb2413787270eee 0xb2626a871284df 0xa4e266845d0525 0x1c3a166c43b0821)) (q (w 0x110c241470f806a 0x6e421781508e27 0x14fc13741b98076 0x10be33d83aa84df) (w 0x104a33dc0510015 0x1dc29947118e22 0x124424e841280ef 0x1de25380768f2b))))) (q (q (q (q (w 0x153a3cbc40b081d 0x2ac00547998816 0xeec16e81bc8f37 0x1bf60a786fc8f3b) (w 0xe123cfc139043d 0xcfc1a247a1813e 0xd161da84de867f 0x1afa379c0b90de5)) (q (w 0x2e43cd46bf84fe 0xf141e483848f37 0x12cc20584ae8793 0xb9e05d82e68f47) (w 0x11a43d2c2f50861 0x1d40814469899a 0x133422e85288f4f 0x1a1625f86848f53))) (q (q (w 0x8423d5c197026d 0x14ba3d6c12b047e 0x19223d7c4630806 0x15cc09046498976) (w 0x1ece1d983a88f63 0x1ed6088805d01b5 0x10923c3c4b30f0d 0x131c26d47b788aa)) (q (w 0x13241b887b28f73 0x1eee220840e8f67 0x1eb23dec357062d 0xe4a3d6c09304ee) (w 0x110428947bf86ea 0x1f060d8847e8a27 0x1c323e1c3750d09 0xbe421b470d8972)))) (q (q (q (w 0x131c3d1443789a6 0xd8403480808f47 0x120c1a5847a8f8b 0x11ee205840c8697) (w 0x1f1e13986cd02f9 0x1f261bb83f90751 0xea23e5c35d062d 0x1eac206437786ee)) (q (w 0x1eae24b84a90826 0x38a054c0a90f85 0xaac11447c380a2 0x1f3e26b82288f9b) (w 0x13bc22085350a21 0x134437247d18972 0x1f4e14c821e8dcb 0x10ba3eac1490449))) (q (q (w 0xde26b8035006e 0xefc11ec4cb0479 0x7c42608216877f 0x1f662be81408faf) (w 0x1f320cac195026d 0x4ac3eb47cd89a2 0x102c3a647db845a 0xa9615286688e9b)) (q (w 0xe641d483010729 0x2c4005439589a6 0x135c3774669814a 0x19760e7865c8ddf) (w 0x1a4a3eec4cd0861 0x9409b469389aa 0x103c2a781930fbf 0x110433085110946)))))) (q (q (q (q (q (w 0x6ac09f46618a7a 0x177a09fc4250852 0xd6438f41ab8816 0x264050855686b3) (w 0xa9c15087c68e3f 0x1f86128817c8f8f 0x14222ebc5d7040d 0x6c14047e384d2)) (q (w 0xe04103820b03da 0xcac0c3878e8fcb 0x14323f3c5090a0e 0x1fa61348205030e) (w 0x1a1a14ac2950f19 0x125c048478d87b2 0x1c0e0a687028fd7 0x1aa23f6c2a7043d))) (q (q (w 0x38a354c40d07b2 0xec43424037806e 0x12941d740e386e2 0x42c06d47ef8a66) (w 0x1fce21f85068fe3 0x1dd23b5c4cf0ed5 0xef43424145828a 0x13c06d4775816a)) (q (w 0xb7425f8396809f 0x1fde09681708feb 0x882216c45d0859 0x8ec26f47f983ee) (w 0x18c06d47fb8996 0xf6425c87908ffb 0x8ec26e47918706 0x24c10544dd8996)))) (q (q (q (w 0x1c0e26a87028fff 0x1442400c1f70e11 0xef4054451187d6 0x1afe26086be8153) (w 0x13a289c4b90a25 0x135c217404f8472 0x1e162618784885f 0x1d4a330c4b30cc1)) (q (w 0x10c0ae4753899a 0x14f43674803827a 0x17e626885f88d9f 0x20162c985d107e9) (w 0xe4a05fc0bf0ef9 0x2fc1cb877d860a 0xc7c1ed8382817f 0x20262ab8545100f))) (q (q (w 0x1ad61ee86b50705 0xe0c28480190eb9 0x157c051475d870a 0x604091480b8a8e) (w 0xa5c119821e901b 0x20461338508901f 0x1f820e5c1070395 0x3c407981bb0332)) (q (w 0x1482078c1010cbe 0xbc20ccc4e907de 0xfc433141bb8b6e 0x7ac28d465f87de) (w 0x125425483968a37 0x132429e8416872f 0x12561328686882f 0xb523f0c53d09b9))))) (q (q (q (q (w 0x102c2f748138b4a 0x65c0c6847c8bdf 0x156e2a3855a832f 0xc8a3f0c4b10fc1) (w 0x205e1f5881587ca 0x1c6240cc3790ed9 0x17141ef481b845e 0x4cc208481d8b1e)) (q (w 0x1da60bb8768903f 0x202a410c22d0d75 0x69c22d48238106 0x178c0a1869888b7) (w 0xa8c2994825843e 0x1f5626a87d4904f 0xbc22f7c4d50bdd 0x16f22d8c5bd0b62))) (q (q (w 0x12cc1a248298b76 0x133429543458992 0x6ee2ab81ba9057 0x1f7e20787df0819) (w 0x36a1b7c36f091d 0x8d406f482d8162 0x20c6052800a905f 0x45e08b866901b9)) (q (w 0xc52419c239043d 0x1bc01e431580be 0x11642c3403d809a 0xc561db8314906b) (w 0xb022adc55b0091 0x15cc2c34837830a 0x13941ed85049073 0x124425082129077)))) (q (q (q (w 0x20f604c82808427 0x141a41fc11b0409 0x7ac102484189c6 0x211622b85209087) (w 0x1b24104809b05a5 0x211e211815c85a7 0x1b62424c09f0be9 0xf1428246d98b06)) (q (w 0x30c2ab484b89ca 0x984283484d8182 0x8b410d484f89ce 0x16542e583e090a3) (w 0x162a429c3270b2b 0x1ad242ac28b0512 0xcf418f46b586ce 0x2166242842690af))) (q (q (w 0x109a3d8c7b10b0d 0x1baa42dc1a9035a 0x30c06846eb83f2 0xcc0af485d8086) (w 0x2186178802d10bf 0xe7c431c0311045 0xe8a432c3670c96 0x6142c548678676)) (q (w 0x5842a981a90492 0x30c15f82c102be 0x48a434c0c90196 0x57c0ad80cd106e) (w 0x155c17683a2906f 0xf141b4486b909a 0x21b62d5831f05aa 0xbb40af802b0db5)))))))) (q (q (q (q (q (q (q (w 0x92c15d413d827a 0x201a36dc591049a 0x1c1a403c5ab05aa 0x21be1f8839f067a) (w 0x217a438c31d07c1 0x21342ab83a30086 0x161c22d875690bf 0x139428445ed8bda)) (q (w 0x1494313487387b6 0x21de126859090eb 0x5740b081a30281 0xce019815c90f3) (w 0x21ee06180430746 0x165243ec5c507c1 0x1f3431384fd0332 0x6c0ae81390846))) (q (q (w 0x30417585450026 0xe1c193839f0186 0x21fe3258367070a 0x30c440c0c10a89) (w 0x10d2442c3271107 0x4c00d815d0272 0x188c26a840b110a 0x221e1b3839f05d2)) (q (w 0xe1c44381f110fd 0x21fe3258367070a 0x222628c84e10a41 0x189c43f87070c49) (w 0x57409c84230f9a 0x221c2a280130036 0x192c06180c103e2 0xe141c38327073e)))) (q (q (q (w 0x1f3431f487f86ce 0xad4293888783e2 0x5740b081390846 0x1514009801b0e92) (w 0x16d443882f09117 0x21e42bd857f0b82 0x222c44280130036 0x3041b3839f09fa)) (q (w 0x1fca438c3270186 0x198c2f0888b89ce 0x1f32446c3db0b1e 0x2246323888f83e2) (w 0x71c15a8527111a 0xadc09c813b0846 0x6c3a4815d02c2 0xc9c17585450026))) (q (q (w 0x225627385069127 0xbc42c1831d07c2 0x17042e185b5087e 0x68c2bd857f038e) (w 0x57443c8161056e 0x2214009801b0e92 0xc9c43f88711126 0xd9c1cf8385070e)) (q (w 0x170632580c30182 0x48c0af81730281 0x21a2438c879101a 0x30c2a9874b0ec6) (w 0xa3c15c487f8182 0x48c0ba8173030a 0x4e444342b9901a 0x188443f82b902ba))))) (q (q (q (q (w 0x15242a9859b0aee 0x170404e80c90196 0x192c06180c103f6 0x4e4115872c8573) (w 0x4c00d85c182ba 0x192c1c28387110a 0x8ac108487f86ce 0x43c39b48938236)) (q (w 0x9dc4498161037e 0x21fc04980cb1127 0x163a15cc64b0572 0xf842e2888707e2) (w 0x107c247487f89fa 0x21f220fc24b0eae 0x93a43ec58f111a 0x17842b48551010e))) (q (q (w 0x122c2428507087e 0xd041f884251122 0xadc0e382b510fa 0x4e41ce887f0c42) (w 0x6c0b0815d0346 0xc9c44087490026 0xe141c383c910ba 0x189a043c2b906ce)) (q (w 0xfc4443424f911e 0x21c43c857b0b26 0x4c00d815d0272 0x21741c283271102) (w 0xd9c1c382b90792 0x2204009801b0b82 0xe141c3832710ba 0x11434b408786ce)))) (q (q (q (w 0x21c1d180d10676 0xe141c383c9064e 0x222a043c2b906ce 0x1d8c0e3856984be) (w 0x10ac09c824f10d2 0x21b41f0834107e2 0x151c2e285e70aae 0x15ec2a9857710e2)) (q (w 0x30c04e80970a92 0xe7406583c503f6 0x13ac20f82bc849f 0x20343b1815d0512) (w 0x107e1fa862110d2 0xae41e2824f0632 0x21c41b385d10192 0x15242bd85530aee))) (q (q (w 0x21c04e80cb012e 0x107a127c1fb0186 0x15dc43885d10192 0x32c2a4857b0aa6) (w 0xc6418d81fb0186 0xd9c12783831106 0x21c04b809d0572 0x21c06580931126)) (q (w 0x155c406887a8193 0x148a065c57910be 0xad40ae84eb0846 0x93e2bb880d0ec6) (w 0x123c0c2851f0575 0x58436d84210246 0x6ec2bb824f02be 0x17b2127c33b0aa6)))))) (q (q (q (q (q (w 0x70440682b50ae6 0xbb443d88610302 0xe8c19d80d3049e 0x123a0c0c0cb0b6e) (w 0x1d5c15e841d0496 0x71c3b1885509d6 0x147c210848e849f 0x93c15f88370db6)) (q (w 0x3342a981bb0aee 0x21b20c0c1810086 0x602127c3f50636 0x27404b83a30676) (w 0xe8c19d824f06ce 0x27404b80cb0bb2 0x32415c862106ce 0x1d02064c1fb010e))) (q (q (w 0x24c065c2770982 0x574406815e8303 0x21c0c080c8849f 0x3261938544810f) (w 0x1512043c0870c25 0x4c34b42b98026 0xbb61d180d10676 0xe40be80eb01f9)) (q (w 0x87c35f879b035e 0x8ac3a082970e6e 0xbb2115c2770982 0xe1c193864b0792) (w 0x8aa20fc367070a 0x140c105422b821e 0x135426886428a07 0x2214325451f844a)))) (q (q (q (w 0x15261b38385070e 0x18622e0c4230a4d 0x21d22e2c2b70416 0x87c3278489050e) (w 0x4e42e286170d92 0x6c3a4815d02c2 0xd9c1c385490026 0x17b604f86188b8b)) (q (w 0x31c04382470b8a 0x17b42a445c589b2 0x9ac2a885968a93 0x1b2410581eb0306) (w 0x198a313c2af0c32 0x198a327c707067a 0x134432186db85d6 0x193c14b822909aa))) (q (q (w 0x82c0f481eb04d2 0x189c1ed86190d92 0x5740b081390346 0xe141c383270036) (w 0x17142a4809d008a 0x15260438367073e 0xbb642e888105d9 0xbb202ac0550621)) (q (w 0xe141c383270792 0x1642176c54906ce 0x9e439845918aa6 0x1ad418f42798eb6) (w 0x17161f783f109c6 0xbb604385ed05d9 0x21e2043c0870c31 0x160c1a0857b084a))))) (q (q (q (q (w 0x5740b081a30cc6 0x122c0f581830c4f 0x58404386c90416 0x344193801b073a) (w 0x1141c283870792 0x15241768001013a 0xf1c42b408786ce 0x154c42a85250a4e)) (q (w 0x89c0d6864e81a3 0x21c30942ed8e0e 0x11ac15686dc8a93 0x1bdc31f4643899a) (w 0xbc420e848e8c9f 0x1b7618e83c70332 0x16b42e4873787c2 0xb5404485a10b4a))) (q (q (w 0xe7c01883270a8a 0x16c22d6c64b06ce 0x1a5c009801b108e 0x17261ed8707067a) (w 0x19de059822f0ced 0xa1c26a85c10c45 0x8bc0f8821f044a 0xd9c1cf86170272)) (q (w 0x50436e86da8b83 0x160c2bd85870b0a 0x1d2c0e387630b6a 0x5840ae81a30b82) (w 0x16b400180130036 0xd9c1cf8031064e 0xc419385c90c96 0x5063258367073e)))) (q (q (q (w 0x19f22c2c64f0c31 0x155406245ad845e 0x5060a085848b93 0xf6c331825f10f9) (w 0x193e12f88948b0b 0x15a62e185690b05 0x161417588790af6 0x5840ae81a3038e)) (q (w 0x170e19380130036 0xd9c1c28141070d 0x1f4a0a0c5490c0e 0x16a416a467d846a) (w 0x32a36ec5770db7 0x504065c6190166 0x3420a0c5490c0e 0x4ec33140d18aae))) (q (q (w 0x1f642c3474185d6 0x1e6e0a784348eb7 0x126c27087550445 0x1f4e14882228eab) (w 0x3c00b85c102b9 0xd9c1cf80311046 0x15240a086030c96 0x3c00b81608b83)) (q (w 0x17262e487628fb3 0xa0401880830fb2 0x20c2a485c10e96 0xd9c1cf80310282) (w 0x7c42d645c18c96 0x19de33b86068b5b 0x16122d6c5ad0c8d 0x8bc0f8851f05d6))))))) (q (q (q (q (q (q (w 0x181c2d683dd0272 0x7040e381390cee 0x3c00b87d902ba 0x147e1b3839f10ca) (w 0x5042a485c10c42 0x7ec0c081408b5b 0xa020c0c1fb0b5a 0xd9c1cf85ad8062)) (q (w 0x70c2c346478c96 0xe7c00c88628387 0x15241b3864b0706 0x6060c081fb0282) (w 0x20de08e82630415 0x82c0b082b10da5 0xac6009801b0412 0x34241ec0a11079))) (q (q (w 0xe1c41b83270562 0x4740c1820a81a3 0x13a419e85948563 0x2152423c5250a4e) (w 0x20dc36dc8470db6 0xc9c27e839f0c42 0x215e1b38385070e 0x215c00180d10c41)) (q (w 0xd9c1cf8031070a 0x15242e0883d0c96 0x192c1b3839f0062 0xc405082808b83) (w 0x8d4089826e90af 0x284323426f8c0e 0x9bc2e0485f8132 0x60430c426f8a92)))) (q (q (q (w 0xe7c36d86248303 0xd9c1c28387064e 0xf6c13082ec8b83 0x7b410385c10db7) (w 0xe7c08f811d0c8e 0xd9c1c28387064e 0xf6c13482ec8b83 0x7b40f580d10c4a)) (q (w 0xc42e082090416 0xe1c193864b073e 0x9aa068c367070a 0x165c43c84230e0e) (w 0xac42c385510afa 0x5740b081eb0346 0x47c00982090416 0xe1c325839f0062))) (q (q (w 0x1b6c31e42ed86ce 0x7b41048207023a 0x34415782ed0c8e 0xe7c1c28387064e) (w 0xe7c018883d06ce 0x9bc0c0864b06ce 0xcf42dc40d18a92 0x1224369852110ee)) (q (w 0x1d042be88788303 0x1492137c15d0b0e 0x1f72124c4eb0492 0xa02176c45d0816) (w 0x582211c031023e 0x7ac2d680130b92 0x108e01884230412 0x13ae193811f0a89))))) (q (q (q (q (w 0x3261c280c9070d 0x192c1b3839f0062 0x165c1ed826a8afb 0xac40d1855104de) (w 0x15f4009815d02c2 0x13ac104820b03d6 0xe141c383270846 0x192c1b3839f0062)) (q (w 0x12e422084148563 0xf1c247840705a2 0x99408d863d06ce 0x172c2d382d4878f) (w 0x161a1f0c32707c2 0xf1c1f044239026 0xbac20443c784ca 0x123c16a86970b42))) (q (q (w 0xf8619383e10a02 0x188425c83a70c7d 0xd9c1f083db0c7a 0x81c1e3825b07b2) (w 0xac400181ed0412 0xd9c1cf8385070e 0x50606885490282 0xac61ee83db0b79)) (q (w 0x10420e1c1c90385 0x156c0ae41c98882 0x15342c381c30346 0xf1e13088428387) (w 0x215a065c0cb0c0d 0x70c0ad44eb8106 0x10840ad41c38bee 0x9ac2768183091e)))) (q (q (q (w 0x15342cc81c304d2 0x9ae275839e8387 0x13ae0a0854910bd 0xc4276c0830501) (w 0x15463258367073e 0x641c1851f0c31 0x50406885490aa2 0x1882068c4eb06ce)) (q (w 0x34427585490196 0x506194850c81a3 0x153415888090706 0x906120821089d7) (w 0x18f428fc3d90fa1 0x156e29a85f88aa3 0x1cc434682510cc9 0x7242068193093a))) (q (q (w 0x13bc38684410972 0xe0c16883ed0a6a 0x34431e83670a3e 0xb4019451f8c7e) (w 0xbc015815c805b 0xe1a016c02d0746 0x1a5a019c38510a6 0xa9c3d3457d8142)) (q (w 0x146407682750646 0x1dba2cbc10b01e2 0xc44186803f01b2 0x165c1f2832306ae) (w 0xb414083a305d2 0x46c24e84a30956 0x12e422081c9081a 0xd9c19280d98c0e)))))) (q (q (q (q (q (w 0x284049857d05a2 0xa1437f457d8132 0x364170840f026e 0x110408585970946) (w 0x3441f685490972 0xd9c1c183d903f6 0xe0c2ca83250c0e 0x28404983ed0afa)) (q (w 0xfbc1f880330132 0xd9c2a4851f01a2 0x14fc31040338c7a 0xc962fc863e81b3) (w 0x15120cac0210329 0x1c04215451f83da 0x16ec2e8813b07ea 0x15f62de85930cc6))) (q (q (w 0x10aa2cbc5ab05a9 0xb542d084090276 0x15f41a085970b1a 0x98428083e1091e) (w 0x147c1048207023a 0xe1c1e4838507ba 0x179c3f9451f86ce 0x7f42bec2d50b52)) (q (w 0x7f6016811d0912 0x165e16a85a90b7d 0xe8c1a0802f0856 0x14041f08697091e) (w 0xf7428f81fd040e 0xd9c1c383c9070a 0x68c137862683fb 0x58424581eb04d2)))) (q (q (q (w 0x4c104820b02ba 0xf740fe8001023e 0xd9c1c283870792 0x142c194854482bb) (w 0xb40ff84890702 0x26405083670402 0xac414088668347 0x2841b3802d0a9a)) (q (w 0x68c1c181fd8132 0x68e0ae83670402 0x1fa42868329087d 0x1d820ffc5e904ca) (w 0x14b2137c4cd0816 0x6ea1f0c4d10532 0xe8c10182610386 0xc6418d828109d6))) (q (q (w 0x16ac2e281ff05aa 0x68c04c80a10e3e 0x6ee0ae838106ce 0x16a42f3843f0a19) (w 0x4741c080a105aa 0x5041b3802d0406 0xe040dd802d0406 0x344019815d06ce)) (q (w 0x3141d141418a92 0xc7c2b281bb8676 0x2841b3871f000e 0x70444640078132) (w 0x21541fa41c387ba 0x164c2e881c30576 0x70e1ee83c50b72 0x1674084828f0579))))) (q (q (q (q (w 0x5de2c581770ad6 0x7fe21f85bb0bc9 0x139c44a84cd891e 0x10ac0e681c102ee) (w 0xe8c015802f02be 0x70c19d834107e2 0x1fca0e1c3dd06ce 0x179c2e883f509c6)) (q (w 0xf741e285b90b26 0x123c0ff850689d7 0x188429d83e083ff 0x18fc21581ff09c2) (w 0xd041f883a3005e 0x1c0e184eb0676 0xf740fe811d0406 0x68c0a08383078a))) (q (q (w 0x3441f6854902ba 0x18fa003c3670066 0x1b7412740338a6a 0xcec1d1802b005e) (w 0x434b81418002 0x68e37b860682bb 0x10320e1c0190d2d 0x19dc30c41fd8946)) (q (w 0x80e00385490c7a 0x56a1f0c44f026d 0x61c09144eb830e 0x123c12585888a17) (w 0x142c2b785750812 0x70c1e5884b10e6 0xb400280190406 0x54c06880070282)))) (q (q (q (w 0x1024247424b86ce 0x202416a80850b42 0x3441b381c30796 0x92c00c81530406) (w 0x102427688668813 0x21c00c80d10496 0x93a125c36702a6 0xbe1d1802f0056)) (q (w 0x1026016880d10c2 0x102427682f10745 0x17442e985710b66 0xc6c194869b07ea) (w 0x21c1b3824b0632 0x54c101800701a2 0xba125c0190702 0x15842c785750676))) (q (q (w 0x1400080a30abe 0xe8c19d85b08003 0x15540dd400589da 0x21e42bd857f0b26) (w 0x14001800f002e 0x15d440640058002 0x202c2b0802d027a 0x21c00383670146)) (q (w 0x13b41d1401782a6 0xb618c833b0282 0xbe30c81a30c7d 0x54c00380870195) (w 0x4ec0ad40a38c42 0x143413385830246 0x173419485710ec6 0x92c1fa88050ba2))))))))) (q (q (q (q (q (q (q (q (w 0x6439e800701a2 0xd9c0a980a30706 0x142c0e0815a8197 0x21b421085790b1a) (w 0x21440883a3091e 0xc6c1e5884b0106 0x34412580cb002e 0xe0c00c873d000e)) (q (w 0xb41b381530146 0x21c1b383830032 0xb60a9800701a2 0x208c1d1833b1009) (w 0xf14043800706ce 0x32e1ee815301a2 0x31606285690ac5 0x71c2c2833b0746))) (q (q (w 0x32c00187d90382 0xb41e283dd0002 0x21c00380d106ce 0x56a016c0a302a6) (w 0x21540e682670fce 0x1cbc024828b0512 0x123c210841d049e 0x5c41180850746)) (q (w 0x141f885b90002 0x1c1f784e30d6a 0x17142ae857906ce 0x28c0688087005a) (w 0x71c2c2400182a6 0xe0c00087d90382 0xfc41f783670386 0xb427186b501a2)))) (q (q (q (w 0x123a000c1530146 0x108a002c5010b2e 0x224002842b0276 0xcec1a083a30502) (w 0x99c12f815d100a 0x7040e68176800b 0x56c36e8122802f 0xb40d4875a805b)) (q (w 0x7fc27380170576 0x1094242857c802f 0x168c16a4017802e 0x71c15d828f0b36) (w 0x22400b817502e6 0xcec1a083a30502 0x1c002815d100a 0x3441e48387010e))) (q (q (w 0xd9c000838507ba 0x312002c1530146 0x5841d181c1038e 0xc00d80130b86) (w 0xe141ee838702ba 0x1c05180010792 0xd9c0a9808701a2 0x141f886968007)) (q (w 0x3441e483870006 0xd9c000838507ba 0x60a9820302a6 0xe00085490bfd) (w 0x1630e87a10c15 0x1e29d81e10cad 0x5e09584c10e21 0xb61c887ad0005))))) (q (q (q (q (w 0x14bc3a3846504d9 0xc14f853b03c2 0xb41b3800507da 0x126222840e805b) (w 0x9b439a84730819 0x14bc248849d08ca 0xfb429d829f04f2 0x18541c1811905a2)) (q (w 0x216016800106ce 0x14ec0f082430ccd 0xb60168085010f 0x21609484450821) (w 0x2092016c02d0c7d 0xa8c39840a38556 0x1ed403b8102818b 0x134402782ab0ca2))) (q (q (w 0xb60168620809f 0x1de18c831b07e9 0x32e148865d0589 0x21aa027c10b009d) (w 0xd9c300861b012e 0x4f6116800281a3 0x12240a0c83f0821 0x14340aec5090876)) (q (w 0x994286417584ca 0x68e244820482ef 0x180209ec22f0279 0x104a0ddc6090d62) (w 0x162a0ffc2190956 0x178a101c25d04c6 0x430a87d70262 0x4f40f883910126)))) (q (q (q (w 0x92e1c880930fb6 0x502131c5ed0c0d 0x12240bb82650876 0xe0c16881bb0c02) (w 0x5061258367005a 0xcec1d180c30a89 0x640a08097100a 0x5061c883670706)) (q (w 0x34403bc5d900ed 0x1da140c2e90356 0x180414083a3109a 0x640a0832902ee) (w 0xb41c883670706 0x201a03bc0030496 0xd9c17481ab01a2 0xe8c426880681a3))) (q (q (w 0xf2c0dd809f01a2 0xc03b831d0636 0xe441b383830032 0x142203bc24b005a) (w 0x5d430640d18346 0xd9c1c1824b05a2 0x18720a0c001005a 0x24c12583ed009e)) (q (w 0x1dc0a082390722 0x50636e812080ef 0x142424487e9040a 0x1dc0bb82650652) (w 0xd9c1c883830032 0x6631e802d0002 0x12f4095828303fd 0xe0c16883850126)))))) (q (q (q (q (q (w 0xe001801906ce 0x20ca016c6f70c29 0x9cc0168143054e 0x41c88093042a) (w 0xc09e81f1097a 0xfb42ad40038032 0x111c40a8516805b 0xa8c23182750892)) (q (w 0x13a03bc2a90a6a 0xb400c404f8472 0xb608587fc8033 0xe140bac0930472) (w 0xc00c8615000a 0x2082001c00106ce 0x12f414180058256 0x6ae09e86588033))) (q (q (w 0x7fe1e283dd1009 0x175a0d5c1ab0c31 0x99416081cb038a 0x43c08686210bfa) (w 0x33c06a80c30026 0x8cc003424b820a 0x10940a48638800f 0x81c0f4848b0f9a)) (q (w 0xd04003862104ca 0xe1c12581ff0676 0x7ec1b3860704c6 0xc00086130356) (w 0x7440ed817c800f 0xaac335866883ff 0x184c0038239009e 0xa003c3ed0002)))) (q (q (q (w 0x5f2001c0070aa2 0x3cc033800781d6 0xc92027c27501ee 0x130400240f38a6a) (w 0xa9c150817c800b 0xe001863e8497 0xa0609e82330c2d 0x32200cc0190c11)) (q (w 0x64c28b428f8036 0xbc63ed86188553 0xc8a078c0e901e1 0x18f218cc3fb0806) (w 0x6c1d3854d0562 0x81c10482eb04b6 0x5240f484990c72 0x1884119880f0ca2))) (q (q (w 0x1e841ec80010c26 0x17f218ec367070e 0xfc03080d5020e 0xc741c382d10626) (w 0x30c060839f05d2 0xf0430382630c96 0x13641b3839b06fe 0x184c0d581fb0006)) (q (w 0x19a43fe43138002 0x184c0438620863b 0x31c41e40878002 0xe1c0f6828e864b) (w 0xc941b382070416 0x14621bfc03104ca 0x96c24c832308a6 0x1f9432883fb0806))))) (q (q (q (q (w 0x28c27780c701e6 0xe141c383d90472 0xc41bf863d064a 0x43098367073e) (w 0x6ac18980870c96 0xa3c10540038006 0x28e0f887d4810f 0x184a001c0030c7d)) (q (w 0x14fc16340f38002 0xa3e42685c48357 0x84a065c0eb0195 0xa84362817d024a) (w 0x51c112821f054e 0x1f6c05580b90016 0x402075c0f303e2 0x32e16281d70196))) (q (q (w 0x3cc14080eb0c31 0x4960a187ec81d7 0x934247841d0b7d 0x3ca109c4e30a42) (w 0x11642c2424d8fb6 0x96c16685068503 0xb44271812b000a 0xc1b38093070e)) (q (w 0xfbc1c883270b2a 0xd9c049838707e2 0xb36079824d0006 0x9ce32082730009) (w 0xbc605982f101e5 0xe1c126c0930499 0xe043ae431386ce 0x2240c040838106)))) (q (q (q (w 0xf6c2d8841d091e 0xa2c19e80830722 0x138c11387070d6a 0xd9c1cf80310e96) (w 0x20e00180eb0c96 0x9cc26087c70cf1 0x62a044c0a30c82 0x7bc3a285e1087a)) (q (w 0x13a40cc841d091e 0x165414582b3056a 0xbac00c80d5108e 0x4c00d80150112) (w 0xc9c1ec874b06ce 0x1cda00ac1f10eaa 0x155c2c885b70b9e 0xd9c1cf80310e96))) (q (q (w 0xe7c00a80f28033 0xc9c00c82f106ce 0x192c041824d0722 0xc4c00180eb059a) (w 0x4ac0e44015827a 0x3cc00a80c10c12 0x20c16882f10c96 0x5630c8313059a)) (q (w 0x18c1c380930fe1 0xaea00cc23906ce 0xe1a041c52308b6 0xd9c00c81fb04c6) (w 0x660008613002a 0x22612586af02f9 0x20a051c26d0195 0x5fc13285230502))))))) (q (q (q (q (q (q (w 0x32e0d282ba8107 0x188414380830495 0x19a41c8859f0cd6 0x42c2f587fd0126) (w 0x5427186b50b26 0xc11c83f107de 0xfc41f788528107 0x24c01640eb8006)) (q (w 0x8e404180eb0722 0x6dc051402d8032 0x61c00d81208107 0x28e13285070416) (w 0x188414b810f0105 0xfb400083810146 0x17142bc801509c6 0x181a041c0190006))) (q (q (w 0xb404180f38f42 0x92a041c367002a 0x13540a48229010a 0x7a4245813f0c46) (w 0xa3c061801b05a6 0x28c307841f073a 0x15e416880150002 0x163c2d085c50b02)) (q (w 0xfbc1f884e30d6a 0x20c11980190006 0xe040dd8602827b 0x20c119813d013e) (w 0x7ec00184fd09c6 0x20e0168019002a 0x3cc04180eb0031 0x184c0168367002a)))) (q (q (q (w 0x1534158402d8002 0xe1c1c180990142 0x84c051828c8107 0x164c2dc85730b36) (w 0x1ad41c083db0562 0xcf404181ad09c6 0xd9c1cf80310e0e 0x264050868e8107)) (q (w 0x1a1c1c287e30492 0x1c1c01881ad0106 0x138c113864b073e 0x54001800106ce) (w 0xacc1054083805a 0xae406480d50036 0xc9c1c083670182 0x19ac18e40998062))) (q (q (w 0x8e442382870216 0xa8433840a3864e 0xd9c051839e81d7 0x64041802d0006) (w 0x181c04c88468147 0x192c1b3839f064e 0x1c9c0f081aa8133 0x188411982970cf2)) (q (w 0x5400c80990c7a 0xc01680830146 0xb4135864a8007 0xc1b383850f42) (w 0x6140904003802a 0xc3094015840e 0x12cc26e40018002 0x6609486d08007))))) (q (q (q (q (w 0xa92016c4610865 0x852041c17d0d4e 0x7d405580e90fd6 0x12e02587388133) (w 0x842051c44f02f9 0x12a079c0b30d8a 0x11b4299404b83b2 0x4f60a3800a8243)) (q (w 0x4fe22182d90821 0x1312065c28b0195 0x17d20c0c2650d82 0x9b4162401b8036) (w 0xf741ed86628317 0x69621d84c48333 0x120a0d5c2a70451 0x9b416741bb86ba))) (q (q (w 0xc1c0b741ef8232 0x5f2109c1490bbe 0x8a425581f7005a 0x17d2016c4d50496) (w 0x9d43904087810e 0x9d428a4145828a 0x9360df81608493 0x36a135c0591059)) (q (w 0xf84209427380a2 0x104a140c4b9081a 0xc8a146c2e1026a 0x13c43bb82d90696) (w 0x12e43dd428f881a 0x144c251828e854b 0xa3e22084b90e1a 0xa3a064c1ed0191)))) (q (q (q (w 0x196a147c53f04fa 0x75437d42b185b2 0xb3622f87a48573 0x1e7a167c80102f9) (w 0x120a169c15b0496 0x1f7c2078309031a 0x1f7c0c9840e85e3 0x12e424d849d0e1a)) (q (w 0x153a184c53d0882 0x119c13a42f185e2 0xd5c25184790e1a 0x1984220881705e2) (w 0x12e429e830909b6 0x13c41f285188613 0xc26184863a8627 0x175218ec24b0205))) (q (q (w 0x41c06a43258496 0x154c101433d808e 0x28e27980a28407 0x1464227824b059d) (w 0xd2e2268510859f 0x145a1bfc11d0409 0x28e13a85150146 0x1b420d5c14d0355)) (q (w 0x1c0a154c44f0552 0x1a4199439188d6 0x113416c83eb06be 0x6ae26a81aa873b) (w 0x96404783d506f9 0xa32047c1f70d26 0x13543b342598982 0xd2e25c834a851b)))))) (q (q (q (q (q (w 0x1de21bec4d1104d 0x1b1404143a389a6 0x2fe26180be8107 0xbc213cc29f04f1) (w 0x12e4167429f8966 0x12e086804a859f 0x9e2078c0a501e1 0x9d416742798a76)) (q (w 0xbc63678308859f 0xc261ab84670901 0x128c279801902f9 0x1f841784019859e) (w 0xe9e17b831085e3 0x37a00cc1790031 0xf0608587c30cd2 0x8a2178c2f10c75))) (q (q (w 0x3d21e4c49b094e 0x7f428c406d80da 0x2220fec3d905a2 0x4021e5c24b0e2a) (w 0x47c10443d581da 0xf8601a83108413 0x48620182ad0241 0xc8a156c53d0f71)) (q (w 0x7f41c243138626 0x18e20fec3670ce6 0xfd630983e58872 0x64c16682b10625) (w 0x11043cb840b0fbe 0xb3419144098972 0x108624d84f1083b 0x10240c9849b0f21)))) (q (q (q (w 0xb443cb83670fbe 0x110425c840b081a 0x1e4415884208327 0x103416881930506) (w 0x110425c83670816 0x64e178800107ea 0xac624e84ab0445 0xbc616882830f21)) (q (w 0x102611482870a4d 0x30c060825b010d 0xd9c04f841f03fa 0x46c0e440878972) (w 0xe1c12d82d10416 0x110425c836703fa 0x106e20d839e83fb 0x64c04381750c0d))) (q (q (w 0x21e30c844103fa 0xa940e484a305e1 0x21c0c983670256 0x5d642a82be810f) (w 0xaf20c9c0c30741 0x110414f41fd90aa 0xa7e20582ad0a7a 0xa0428780230f39)) (q (w 0xb7420286a30a9e 0x131c20585670c56 0xb743294281810e 0x21c317840b0ace) (w 0xbf401e42ad8502 0x1d8c0ba403d829e 0xb040aa820a82eb 0xc9420582a882ab))))) (q (q (q (q (w 0x1fb2154c4d9048e 0x129c16742f1829a 0x13542ea822302f2 0x1b32167c4d9048e) (w 0x8a220fc32504ea 0x81c148814d03d2 0x135412d827b0e4e 0x10860e0876484f7)) (q (w 0x21c31583e90551 0x154c12e81748553 0xcc06c883702aa 0x35406180c1008a) (w 0x186415686130552 0x128c3874045819e 0x107c0ef800b00f2 0x3dc07a80bb01f2))) (q (q (w 0x1bb4033828502f2 0x17f419283e9059e 0x12ec26a84d9048e 0x18ac3108105020e) (w 0x1161568045010e 0x1e603280bb01ed 0x18aa060c0730205 0x1e400540f9810e)) (q (w 0x102c20240798dda 0x40c1a4807e82ab 0x5341e4417580e6 0x14fc16585150322) (w 0x12ec13d829707d2 0x64630c804501f2 0x41408a86f501a9 0x181c02286130322)))) (q (q (q (w 0x135411d86de808b 0x6460d8817c822b 0xfa40a480190059 0x1af4219401981f2) (w 0x146425184e10792 0x3e626a802d0892 0x1120d8c12d0dc1 0xa1c38440198032)) (q (w 0x7ae0f58206808b 0x190c25d83e90491 0x12a43be83968493 0x12ec0a280a3051a) (w 0x6404983e909aa 0x9ee1718322828b 0x91c1f482f10145 0x21c31584bb028a))) (q (q (w 0x3e4142802c8147 0x18ac1f484bb0292 0xa1403c40f9810e 0x17f40868325007a) (w 0x30c101403d87d2 0xafc16080d30516 0xf402381cd020e 0x18ac07c82470c26)) (q (w 0x25404d808701b2 0x1fd201ec0a30032 0x9f41f48515094a 0xf400c80930976) (w 0xf429f80870c56 0x18ac08a80198c32 0x1364140403d810e 0x92200cc03d0032)))))))) (q (q (q (q (q (q (q (w 0x64019863f09de 0x6630380870c56 0x1ea019c10d009d 0x16342f8403d80de) (w 0x3f41e98102809f 0x5f203cc07102ea 0x8bc348407b83aa 0xe8401885b08147)) (q (w 0x2d40de4031873e 0xa1409b40b5877a 0xe5c32480bb017a 0xb740e4840d0946) (w 0x30e25d844107d2 0x2a069c2dd0621 0x58c11440d980de 0x92c255849d0562))) (q (q (w 0xb7404281c9081a 0x30e06184410976 0x152a07cc48b10b5 0x53c11440fd86e6) (w 0x5162018532822b 0x5f20b1c0bd0fe9 0x13dc1468431068e 0xa4c41584a309ea)) (q (w 0x5d614c853b08ba 0x156a0dec4390849 0x117c39541c98802 0xd7423781968407) (w 0x1fea124c1790642 0x138c262427d8966 0xa4e01d82288503 0x3f2073c49b01cd)))) (q (q (q (w 0xec13740fd87c6 0xbd4101403b85da 0x9a41bf420389a6 0xde40fc80908553) (w 0x12240d284108123 0x99410582070236 0x21c061862a855b 0xb2e195881c8563)) (q (w 0x1fba12bc25707e5 0x40c267835106a6 0xbc61b58384859f 0x109217ac5410d41) (w 0x64a190c4270f12 0xf7c2a9836d07de 0x171c04d809f012a 0x64e19d82ee812b))) (q (q (w 0x25e04b809d0aa5 0x2a177c0ad0015 0xf2053c0a7016e 0x8dc17a403d809a) (w 0xf8c191404d8996 0xbd634c87d2846f 0x2ba11bc3e7046d 0x3c2057c3750986)) (q (w 0x8d401b40f18216 0x19cc16882ac806f 0xfe413d4347813e 0xd261f1839284f7) (w 0x6ea1a8c3b5082d 0x2c406e41bb8896 0x9e6200827886a7 0x1c4a13dc3ff04f5))))) (q (q (q (q (w 0x133c13c436d86ba 0xdfe08d816084f3 0x4021cbc44308f5 0xedc3b643a1821e) (w 0xf4e26887708793 0xdda1efc53b0f51 0x11ea1f4c4c90772 0x16433d43f3888a)) (q (w 0xff42678742882f 0x4341e5441f88c6 0x120c29d846e8797 0x7e4112442388fa) (w 0x2b43fa442589ae 0x14c17b80d28863 0x60e0c182be81a7 0x64221ec06f00f9))) (q (q (w 0xf20c7c251031e 0xbf43cd403d86be 0x1c94191419189aa 0x102c2ee834f05fb) (w 0x8521afc37b0982 0x8760f88251043a 0x104c20783310839 0x23c38d820d04a3)) (q (w 0x1294260840b09aa 0x23e1bd837906ea 0x23c10e835f0865 0x130420584d5011a) (w 0x1c6c1078250811b 0x95427c82530ab2 0x102c26a808d095e 0x862046c4c103e2)))) (q (q (q (w 0x4c4207819b0156 0x7c4205814d02fa 0x122047c08d0982 0x6ac112817d041e) (w 0x23c04684c103e2 0x862024c4d50816 0x1304098840f0336 0x23c0d5817c811f)) (q (w 0x7c4205808d0092 0x64412c800a8093 0x1e6a024c0490816 0x452046c4d50602) (w 0x654199408f89aa 0x87c0f88246822b 0xf1434541918452 0x149429181a70682))) (q (q (w 0x138c262832b0576 0xfca0cac2650d0e 0xa520cdc4bf05ba 0x1edc29941a78466) (w 0x1c1a10ec4e1090a 0xfa2128c227035a 0x13440ba425387f2 0x95620182ce82eb)) (q (w 0xa7a14ac2970741 0x5740bb429f8962 0x57613282d10702 0x4562218115027d) (w 0x70e1c181c30709 0x19ca167c2d9072d 0x6241b443018d2e 0xc6c1ed88731076)))))) (q (q (q (q (q (w 0x106c383418986ce 0xd7e15187f88637 0x70a0e5c2670395 0x20a424741c38d6a) (w 0x13941e2850886d3 0x1ac225833286f7 0xb86170841280d7 0x1efa01ec0690079)) (q (w 0x30c3164333815a 0x1c1a061c633010e 0xd4a19bc339066e 0xfec296433980b2) (w 0xf840a8435389ea 0xf8c3fa41b98372 0x1ee0ef807a8703 0x45e17d805f022d))) (q (q (w 0x12a43d5801f0809 0xe5e03386e88707 0x12941b2869d0a65 0x5f4353869286cb) (w 0x24607480908743 0x7960f283630e2d 0x1fda1e2c6a70dc9 0x127c05143e980b6)) (q (w 0xf8c37840a3892e 0xfe6024861887e7 0x1e2a16fc0bb05bd 0xfdc1bb43298652) (w 0xbdc1864377899e 0xdbe0f6836e861b 0x82a209c035043d 0x9a4420841b830e)))) (q (q (q (w 0x8ae1158618883b 0x18c2219c3d90fe9 0x19541c242b18562 0xdcc3ff8392888f) (w 0xc23a82128727 0x13ea001c40b0476 0xde43d1421387a2 0x102c046875103f2)) (q (w 0xe001827c811b 0x18c213ec3fb07a9 0x12414f4379810e 0x1884140863e853f) (w 0x1243cc843b0c32 0x18f4205842d009a 0x1be414d4281853e 0xeec31584d90c62))) (q (q (w 0x12430c828105a2 0x84c1ca4281876a 0x153c2078025011a 0x10b4259817b088a) (w 0x1a24191408d8816 0x1f7c0be844303ee 0x1242638203011a 0xa0414f840b051a)) (q (w 0x6943ef408d8966 0x12430c86210816 0xbfc1c98322834b 0xb8c199800b0dfa) (w 0x46c01286f90c56 0x11142a7840f05a2 0x23431884e3034a 0x102c216863f0c0e))))) (q (q (q (q (w 0xa7c31e862104ca 0x12430c804d047a 0x18fa012c4b30502 0x9431e82650f1a) (w 0x134216829f0c42 0x9602486190816 0xe01280030bdd 0xe3a012c6c501ed)) (q (w 0x12625a83710766 0xd22046c3790c55 0x3b419141a586e6 0x8f613b86188427) (w 0x186213bc27b0f65 0xd9c0e1416382c6 0x30620180c08387 0x1cea13dc4450845))) (q (q (w 0x1312140c2f3076e 0x18620d1c2650346 0x1f04295428d817a 0x1004062429b88ca) (w 0x2ce0598618818b 0x186214fc2650dcd 0x7d430c42d18d96 0xb8e29c87ae83eb)) (q (w 0x1cca012c0bd0049 0xaac1a940bd8926 0x9fe13f861885e7 0x186217fc64d0c31) (w 0x4bc30c4217842e 0x86e10d8618825f 0x186210ac2150c31 0x86430c42318462)))) (q (q (q (w 0x84610886188433 0x18621a4c4c10c31 0x2ac30c40b98172 0x2de05b86188157) (w 0x1862107c20f0c31 0x130c30c4379896e 0x8fe11f86188727 0x1862116c22d0c31)) (q (w 0x7c430c422f845e 0x7ce0f9861883e3 0x1862138c2710c31 0x4c430c412b8256) (w 0x4d609a86188263 0x4da123c1fb048d 0x83430c413783f6 0xa0e1418618841b))) (q (q (w 0x18621cac6bb0c31 0x1a4430c43b38a62 0xf56362861887a3 0x18621fdc6f70c31) (w 0x1c6430c442d8d8e 0x113e3368618889b 0x1862229c73f0c31 0x1afc30c445b8f0a)) (q (w 0x1186379861888bf 0x1862235c1fb0f55 0x2fc30c446d8fae 0x11be40d8618817f) (w 0x98a239c8510c31 0x5c30c426383f6 0x20e0418618802f 0x186204cc0990c31))))))) (q (q (q (q (q (q (w 0x3cc30c4005800a 0x96612c861881e7 0x186200cc1fb0031 0x2bc30c42418482) (w 0x4560fd8114815f 0x18620fdc1fb0705 0x28c30c40a7814e 0x9601286188147)) (q (w 0x4c008869f070d 0xb8620582e08023 0x148c113834104ad 0x6c105438389c6) (w 0x26c104401b8142 0x7cc13882188137 0x21041bd82ca8143 0xfdc29441f38d0e))) (q (q (w 0x18f2104c4cf09ea 0x128410b4087810e 0xedc06e42178922 0xcac21f40dd80a2) (w 0x8661328509098a 0xb1a138c12b0821 0xc5a0e9c53b03a6 0x1443f8437b8ee6)) (q (w 0x85409a81f50016 0x96c1a480b30422 0x4ac059846c80a3 0x36c03780a68423) (w 0x4441b1805f00fe 0xb040df81cd0bf6 0x146108861100a2 0x414059853701bd)))) (q (q (q (w 0x9cc005405180a2 0x8f40fa8241026a 0x187c1a480b305fe 0x14430f811300a2) (w 0x10540ce802680a3 0xef418b40278266 0x17e16e80a9082e 0xc8a053c4890a0d)) (q (w 0x17c1b9832d06ae 0x17e3ba82dd016a 0x16c00e81fb0d09 0x1ef4191401d85ba) (w 0x11ac005872500a6 0xb9c19984a906e6 0x2a616e84bf071e 0x11ac005835701a5))) (q (q (w 0x2d616e83750646 0x34e19183570619 0x34c05a82ef0d09 0xb7405483e707c6) (w 0x37c00e837a81bf 0x7616e80a907c6 0x12a406982590015 0xa3416b8685034a)) (q (w 0xb7400e80af097e 0x2a61468380803b 0x2be06880930865 0x34616e8265055a) (w 0xc8a057c0af0415 0xfa409e40d386e6 0xab431081e10d06 0x446049838081bf))))) (q (q (q (q (w 0xab406f82330c41 0xc8c18582dd0222 0xd5c06982b10c7a 0x44e00e83b106ba) (w 0x9c423b822d02e1 0xc2c16e81130256 0x2a41914113803a 0x4f61ae835701a6)) (q (w 0x9442ed82610db1 0x18fc1f68227083a 0xa5c07e80ed0202 0x217415681050c42) (w 0x11c09e811101aa 0x17c30382dd0c26 0x18c41b185fd0646 0x34c1d882b10c7a))) (q (q (w 0x3f600e835d06ae 0x44c09ec3e30861 0xd5c069832301fa 0x8cc06f40fd86ba) (w 0x1fd405d800b00a6 0xab431083e3027a 0xec4158863d0222 0x2a6054801d05ba)) (q (w 0x5f418481210a85 0x5c050823f03fe 0xac41dd84bf051a 0x1e54042801d0762) (w 0x4ac20284a305ba 0x28602983a6802f 0x4ac09f80170645 0x2ec17740178152)))) (q (q (q (w 0x37e16e80fd0142 0x18840f0853b0901 0x18fc23181770227 0x37c3fa83d90d36) (w 0x4fc20883230876 0xac431e80fd05ba 0x7400b80a90762 0x118c068811281bf)) (q (w 0xec4158863d01fa 0x37c08d801d002e 0x1cbc022817c8227 0x128c255845508ce) (w 0x1a6c21d840d08fa 0x78405687f507b2 0x2bc068825b0c42 0xac431e84bf0c7e))) (q (q (w 0x7400b80850762 0x3f4050800b0236 0x44c06f812d05ba 0x7840d38422808b) (w 0x127425580d10c42 0xc8c39282cf0886 0x5c06f811b008a 0x18f407e84bf0152)) (q (w 0x5e00e83b10562 0x1c940d880b50255 0x5c2548373080a 0x1b8c1234017897e) (w 0x18fc420870504b6 0xb341a6834f06fa 0x9c01083110876 0x103439283230012)))))) (q (q (q (q (q (w 0xe2c23581fb080a 0x12942548373071a 0xeec16e84bf093e 0xec4158863d01fa) (w 0x2602f801d002e 0xd3434d83d30c7d 0x7c3fa831107b2 0x10ec22281370046)) (q (w 0x34431080fd05ba 0x18f400480170236 0x8600e83b10562 0x11e409c82c30441) (w 0xba41a7842908fa 0x207c00f82910622 0x103420384ab093a 0x1cba013c4bf05ba))) (q (q (w 0x109c31f813b0db2 0x5fc0cb845508c6 0xfd41e38027026e 0x103423d84070c72) (w 0x3f416e84bf0042 0x46c06886210c26 0xac431e8009002e 0x452010c01d0762)) (q (w 0x5c07e82dd07ce 0x5e40ee827a804f 0xf8c3fa80bb026e 0x5c068862101fa) (w 0xec4158863d0012 0x7408d80270646 0xf7c31f40458042 0xf641e683cf0d36)))) (q (q (q (w 0x10ec09b80230fea 0xc8c022847b0336 0x3443108021004e 0x18f416e84bf0236) (w 0x7400b83b10562 0x79403640218012 0x2ec005810f01da 0x96c1f1813d0fea)) (q (w 0x4fc068820b0c42 0x8416e8411088a 0x4441d882b10c7a 0x1a52011c01d0012) (w 0x9e151835308e2 0x17dc2a68835084d 0x18fc271884f06de 0x8c08e811f004e))) (q (q (w 0x1e54004811110ba 0x101420384a307ea 0xb7420884450876 0x840aa86390c62) (w 0x17c30380170c26 0x741d882b10c7a 0xc4401a82288047 0x2ec056800b05ee)) (q (w 0xf6431087f50522 0x3f4271869b098a 0x101425587950012 0xb7420884450876) (w 0xc8c1d882b10c7a 0x8409f801d0046 0x118c15181448013 0x8c19180090c7e))))) (q (q (q (w 0x101420884a3088a 0xb740108795027e 0xeb403a817c8013 0x86231840306aa) (w 0x8e25184f505f9 0x110c08d824d08f9 0x9e2998319027e 0x8c01384650105)) (q (w 0x12fc01f83070042 0x86151801d0c26 0x14cc05f84a30d51 0x1e4c231821d06ca) (w 0xc4417482930606 0xa8c31c83f50042 0xb7425f83f903e2 0xac431e863101fa))) (w 0x2400e80170762 0x111409884108043 0x47 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,2040039),(2,12617850932),(3,11678351515),(4,14295179317),(8,3136185197056112009221),(10,88253540411941717050294276),(11,1745065),(12,1139537709519003701),(13,46733271146501),(14,1769685),(16,1148553159205290105),(17,13154754612),(18,8117526754821082808372),(22,15503556774),(23,8456142872),(24,30831076793430702073430092),(25,1139531663681945745),(27,7969961819876021706887),(29,17114652807),(30,112710680453255),(36,1121517267924459716),(37,95119098388615),(38,2040001),(39,4095636594410358423596),(40,963871485595402292),(42,936857587298738309),(47,1745049),(53,990906280989720749),(59,140204713042111),(60,628938224498878040071654744200),(61,12483698833),(65,140199410892852),(67,8322211925),(68,122057469034656),(70,16980295892),(71,127006345150599),(72,14429618323),(74,1002769818647417039807144206357),(75,1824004580007124998),(76,103366442246196),(77,238718270792998917),(81,116008745599028),(83,68726724984883),(85,10000425012),(89,10268876852),(91,84122639835188),(92,10000310324),(94,138004548583588),(96,1148531717184946321),(97,139103657705574),(98,1153061708849930412),(100,25692699171557777468342276),(101,572024227247915055),(105,117112150016204),(108,80274080784516),(110,968361891083747463),(113,14430150804),(114,972878685320454277),(115,138003206561990),(117,12819243173),(119,779213455983067284),(120,122060555886739),(121,828757999954894900),(124,468430990323638319),(126,1745105),(139,972895730367930513),(146,12349464745),(149,11342749748),(151,101166680678452),(152,11611185204),(154,11074052148),(155,774711505958502453),(159,1679524),(160,2804215871770080878596),(170,15503892644),(174,4612068862333228064789),(177,120960574963764),(186,17114652865),(192,563009331411722260),(193,292768064733552672),(196,68725584355413),(197,7121298997547969659040),(199,12819341489),(200,74962477478986867266601112),(201,1468225711097044998),(202,4686036000755103023157),(204,37782363340203724858834988),(209,563009331411722276),(213,15503605935),(219,122058140147872),(220,72241804161104485893341351),(221,140751247114413),(222,4464607518428148318249),(225,37783433282891796420665422),(228,17114833111),(229,562985690569318417),(233,9408708776786176442543),(245,32989308690452),(247,9445602261634255274137),(248,1466420),(249,4686035996908087525436),(254,14905541204448148553760),(257,15503909071),(260,1153061708313092311),(262,103916265316404),(263,101715899752500),(265,13826097307),(266,9002857885867223187508),(267,1112490274037334068),(268,13429792702688546693164),(269,135252682407988),(271,12752191654),(275,69827377741886),(277,1581108),(278,12416524340),(279,12416393268),(280,16711622708),(283,14832804046),(291,9150449853404493840437),(292,1144040762948034725),(293,1564844),(295,88255421988844984502124548),(296,69827377741871),(297,136903896260761),(298,1148536116372553888),(299,427891448395448396),(305,83568588398613),(309,101165808427141),(310,12953559214),(311,17114652838),(314,16980091054),(315,136903627808965),(316,17114521793),(318,140202430939296),(319,12684992564),(320,14430101657),(321,16980090932),(326,14295408692),(327,2072769),(330,14899749018),(333,77380661420849021664755887),(335,563000535318700052),(337,17114325164),(338,16980394148),(340,562979093835259945),(344,2072790),(348,936844940499099784),(356,127005942497415),(357,490943492714561614),(359,16376455373),(360,16711663668),(361,6789176495438848925732),(365,118761014304901),(367,1098997070630109317),(368,134155922079877),(369,140204444344510),(371,120960776315013),(374,17114652870),(376,50583239294995),(377,140754603131099),(378,1107991623554678956),(384,27204041057646836273283076),(393,9335151509362309693628),(394,968388282382753937),(397,38388006931717495716503634),(398,122057334718606),(399,224306412503116),(400,98531513050719486512644174),(402,15503655084),(404,59928014585860),(411,69827377635407),(412,118757994471557),(414,292756517445337105),(415,38387453479846891496267846),(417,118210855846020),(418,16711868600),(419,4612077878328575827993),(420,2007092),(421,140754468946125),(424,16980582615),(428,1071978770998018193),(431,9408947465916891103398),(436,36876001039406278252265522),(438,17181548720),(443,140202431152343),(444,16712114228),(447,743151116342337544),(449,4686035994159442657342),(456,17114652847),(457,16443416628),(458,1098981675520786484),(459,936843840987472014),(460,122060287959238),(462,16980222097),(464,77078024051996352979517612),(465,1040453574143295654),(466,1108004270019068111),(473,136901815468084),(479,2039961),(480,14497022105),(482,1148548761762775212),(483,68723436593188),(484,122060220809369),(485,14899576977),(488,1108019661100974132),(490,12685000756),(491,16980336855),(496,936857587298918535),(498,126451958226985),(505,986405429000274068),(506,126455112474729),(508,1892404),(509,17114013748),(516,9076599816266760175710),(520,15839297700),(521,104465953792135),(525,490925348289355796),(526,572025875709927444),(527,140204712845519),(528,571992889958408224),(530,118209849376915),(534,9002839868169843277876),(535,972895730301075622),(539,130857387614374),(542,7674638256168252833927),(547,4685968442364458082324),(550,135252279681076),(551,14429610036),(553,1098981674178478132),(557,959367887646474292),(559,12349448244),(560,101167016222772),(564,140203236540623),(566,101166076821556),(567,135251675521076),(569,135252682285108),(579,563000536661000252),(586,572025878327337013),(610,563017030878896181),(614,36876259347866505580003372),(629,4021858608821228085286),(641,4612176961917619044372),(653,382838957635182617),(675,213856219611140),(681,222652312633348),(694,3350817),(697,3252517),(705,216057927548972),(707,217707194990636),(709,222105241501740),(722,3252549),(724,3318085),(730,3318087),(749,18135842856281025699545094),(753,140200082030764),(761,131400163344446),(762,382843355748802580),(807,68726725025851),(808,17114267826),(815,38386900045993434027507756),(819,9445881489759491457177),(820,10268876934),(823,9445881522747390746814),(824,105015844151461),(825,47834460618772),(826,118761685926023),(830,140200685912217),(831,14967038156),(832,1144045712428294318),(835,69827377725500),(843,405366852517666820),(845,69827377856604),(848,140754200477880),(850,562985691106377760),(851,140204578291884),(853,67626139820052),(854,414377898519330841),(857,38387896237737305700835372),(858,563017029469773901),(859,1107989974287237292),(860,936845490254913669),(865,4612100396326712680473),(868,382835108740366361),(874,122058542678163),(875,1148553160883396798),(876,288265014660677676),(883,563000534983155732),(885,14094074003),(886,1745043),(887,16711868569),(899,69827377872990),(901,1148524020201046182),(910,12349390911),(913,6494006103054195196039),(914,16376414413),(916,9445881518900173586611),(918,12953518246),(919,69827377872958),(932,382828510462550021),(933,69825297129531),(934,17114652887),(935,572025876515348512),(937,1148555359436914878),(939,69826370846779),(940,932341890627543180),(943,1139515171947372722),(945,1819489987478298665),(948,567488191557648428),(949,140203236507863),(957,119861197504711),(959,562985690770808864),(960,8117490733720645304465),(961,936844940499099788),(963,17114800344),(967,490934144717930540),(984,2140029502325107499012),(994,923334691372802184),(996,135254628827351),(997,118761014722696),(998,17114218662),(999,118210252128422),(1018,120960574963860),(1025,3837386660635610390535),(1036,122060287959187),(1047,972883633122779284),(1048,84122639843460),(1051,292763115857453076),(1052,161082346160172),(1056,69827377856572),(1058,572024229798330447),(1060,382843355748802585),(1062,1842020078028251140),(1066,1819524072808636460),(1068,554003234286264358),(1070,391835709247488007),(1079,572025877991931983),(1092,626471413061253009550160543838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612503,get4 s2612503 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612503 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2401184d10041 0xf640b1402185ba 0x127c206843b0d36 0x2416e84bf093a) (w 0xac431e80210c7e 0x642013c01d0762 0x34c00582f707c2 0x1bb422987f5026a)) (q (w 0x141c1ec825b051a 0x12fc21d84430d36 0x18f427180fd0776 0x92c01380170562) (w 0x17c010863f0456 0x24011801d0762 0x6e40c8404585ba 0x11423c84830366))) (q (q (w 0xfe411585430496 0xac402f80fd0776 0x2401180170762 0x9c00e802105ba) (w 0x741dd80098c76 0x761f38780802f 0x3da010c25d03d5 0x1ab2011c0650172)) (q (w 0xaf2013c09f0a06 0x16bc19040458306 0x1d5c2918583090a 0x1b622f824a80cb) (w 0x184a03ac1c3010d 0xfc419f40858486 0x1f3a050c33708ae 0x184a054c14b054e)))) (q (q (q (w 0x4ac30940ad800a 0x1461178050815f 0x184a05ac5f308fd 0xd2410a40bb82e2) (w 0xcc4197830e817f 0x34e0b6861281a3 0x542027c341009d 0xf2c081817900de)) (q (w 0x1f206fc2ab0802 0x9403881af06c2 0xfec303402587ce 0x4012862a80e3) (w 0xc8c31883f500d2 0x30423980df0c76 0xaac3e6827d05a2 0x134408281f10bfa))) (q (q (w 0x961fc8071020e 0x92c11284910859 0xd60f88413006a 0x7c10b846f01e5) (w 0x8bc08280b701b6 0xd4375800a803f 0x8bc05980db0146 0xde426583d0806b)) (q (w 0x7c082803480e3 0xd60f88460803f 0x181a036c06d0435 0x135c036407d820e) (w 0x12c16483f480db 0x18ac04c800b0002 0x92c22d83d5025e 0x12e0f8821b089a))))) (q (q (q (q (w 0xa9c005841300f1 0x18ac22d86ed03aa 0x18c401a81f10002 0x7c03e85fd00da) (w 0x1201ac105004a 0xd41fa812507aa 0x1b4318804b09aa 0x1600f807d0bfa)) (q (w 0x2c1d986710e45 0x2e405583d500ce 0x894226824b0542 0x18ec26582d100e2) (w 0x17f4002810503e2 0x181a002c01f00fa 0xfe431c401f803e 0x3341bf8452806b))) (q (q (w 0x22025c6130126 0x13ac0cc40098462 0x1f3c34388410272 0x116422b82870566) (w 0x1b63a58707044e 0x1dec33f83590645 0x1c622a83d7073a 0x1e631d80010c62)) (q (w 0x1e444483d9088d 0x18f414184410096 0x18ac000863100da 0xd241fc86390012) (w 0x17f4116861303e2 0x18ec012863f020e 0x2600f80050462 0xac429380710c79)))) (q (q (q (w 0x2415a82270c7a 0x9431f81070bfa 0xfac0194009803e 0x67c3ac820f0646) (w 0x5e4224806703be 0xa0c15883d70796 0x3bc1b082128067 0x10ec0cf80b5041e)) (q (w 0x138c343869b0566 0x77c033875904fe 0xd841cb404b820a 0x2c076806f0646) (w 0x12c1ec802301ea 0x9fc03381df0eb2 0xabc2a1844f0796 0x241f680330c7a))) (q (q (w 0x18fc08281070bfa 0x7c0028231004a 0x3fc15c80068047 0xd6c039803f072e) (w 0xfcc08d832302c2 0x96c15b8453003a 0x18ac0f98393051a 0x8c318800107e2)) (q (w 0x241f680330c7a 0x17f41168613020a 0x18ec012863f020e 0x1e00f80050462) (w 0x18ec00383f907e9 0x160028231045a 0x17f2003c4d105e5 0x43401e400980fa)))))) (q (q (q (q (q (w 0x7e14e81d2803b 0x312011c6b5010d 0x6240434025899e 0xf61db81168067) (w 0x28201fc4e30195 0x274008404b85d6 0x1b612286128023 0x184a037c1d70c25)) (q (w 0x76c309407183b2 0x1f6093861280f3 0x184a04cc1cf0c25 0x8ec309409d83c2) (w 0x28e11986128143 0x184a05ac1e30c25 0x59430940b783a2 0x17602e86128173))) (q (q (w 0x184a030c0610c25 0x15c309406380c6 0x14e029861280af 0x184a060c2390c25) (w 0x50c30940c5845a 0x3360a486128197 0x184a06fc1290c25 0x51c309405b80b6)) (q (w 0x3ce0b4861281df 0x184a07ac1670c25 0x5ac30940f782de 0x3fe0a9815081fb) (w 0x79a088c153026d 0x54c123411382a6 0xee403684de822b 0x10d2036c4b30992)))) (q (q (q (w 0x1ca41104117819a 0x135408b412189a2 0xb14065826c822f 0x4960518297043e) (w 0x41e08381cb03f9 0x49e26580a10d41 0x3f603c80df01f9 0xb52064c48d0191)) (q (w 0x154a094c387064e 0xea2095c09705e2 0x19fc096c3af060a 0x104420782d9093a) (w 0x19fc248812c825f 0x4b620882d9025e 0x2de03c80b702f9 0x19a417d80ef085d))) (q (q (w 0x30403183b701c2 0x334051870a81c3 0xe6c00c80c2825f 0x39401b8830826f) (w 0xde11a8119105e 0x18aa03ec07d01e9 0x8dc17340e5802e 0x46605b847c81eb)) (q (w 0x24c04f80e30c55 0xc8c1fe839881c7 0x42209dc3770ef6 0x3bc33e40418082) (w 0x4f612481108213 0x137a0a1c2d90f95 0x6d407f41458142 0x51e0fc84250446))))) (q (q (q (q (w 0x3ee12580fb072d 0x7dc10f80cb02f9 0xb4a0a4c5e30546 0x52e0bf811d038e) (w 0x40a8c05f0c55 0x5861df863b02a7 0x2c04480ef01f9 0x42c13580f1036e)) (q (w 0x12c1f6807507b2 0x18f427180330636 0xd9c031839b0562 0x10e4060805f0c56) (w 0xce1df863b02c2 0x65203ac0af08d9 0x18e406680c10e3a 0x13540f8822481e3))) (q (q (w 0xcc31c80cd0182 0x334060872c81fb 0x3f407886210c72 0xe6c158863d0066) (w 0x65414b862081e3 0x89414381f101fb 0xe6c158863d043e 0xd20b1c63909aa)) (q (w 0x4cc17041658066 0xc9424c81f90016 0xcc31c8163029e 0x88c14380fc829f) (w 0xcc31c84d5029e 0x5941cd82b10c7a 0x53e0bf878e81fb 0x42c01883ed0111)))) (q (q (q (w 0x18ac1b383db10de 0xfc144814f00be 0x99428484c50656 0x18840ca81ab09c6) (w 0x18f40b280fd046a 0xcc31c839b0562 0x7a4154878e829f 0x142401f832b029e)) (q (w 0x9940ca84c50512 0x59407e82350c42 0xac431e84e301e2 0x2fa019c0330736) (w 0x2cc1ea822f03e2 0x37c0a440bf8342 0x17f402e80bb8176 0x17606081bf038a))) (q (q (w 0x19a4005805701b5 0x87c32880ef03f2 0x1a9415d8105050e 0x17613280c100ba) (w 0x4fc23486d70645 0x3c631c840b08ba 0x57c0ac84390236 0x54c21c80f081fb)) (q (w 0xcc31f83bf0c76 0x151c2b6804081e3 0x3c10c85e10bd2 0x814105848903da) (w 0x1a9406380f10236 0x99415d828701fa 0x18f4019863f0c42 0xefc31d839b0562))))))) (q (q (q (q (q (q (w 0x1740e082bb0352 0x188405f826509a2 0x18fc1cd82b10c7a 0x7ba007c1730066) (w 0x10e429d8085013a 0x18e402f862b0002 0xcc31f83bf0c76 0x18fa020c00f0342)) (q (w 0x3c02ec03302ea 0x18e421c816080bf 0xefc31d805f017f 0x1bc02b807c80bf) (w 0x12b40fc83a10016 0x42406684990956 0x17c0208085025e 0xcc31f81a1001e))) (q (q (w 0x10613081ea801f 0xefc31d805d017d 0x14ec04e866680af 0x15c04280330c7e) (w 0x30403180ba80af 0x52202ec0330c7e 0x17e019863f0172 0x18fc03ec4d106bd)) (q (w 0x1e405b805f0066 0x133202ec0c100ba 0xf1202fc11d0402 0xf1c3c7814d02fe) (w 0x17e31c84ff00be 0x4740ab87690575 0xfb402f81a30c9e 0x121c17483dd073e)))) (q (q (q (w 0x57422e826f05da 0x41b384390c72 0xcc31f826502a2 0x15c310805d001e) (w 0x18ec1cd82b10c7a 0x10e401a4033877e 0xefc31d805d006b 0x17e1df863b02a6)) (q (w 0xcac3c740338066 0x20dc0c086e70082 0x174019805f04ca 0x18f402b8621001e) (w 0x3ca007c39b0562 0x1cba019c221031e 0x51202bc28b08b2 0x17625a84cb0776))) (q (q (w 0xb1c00f81dd05e9 0x1dc337401f8532 0x17e15883f70412 0x13bc02f834b0645) (w 0x17e31e82b1083e 0x48200fc0a3003d 0x2f203bc4650196 0x216228813305ca)) (q (w 0x18c205bc2750a31 0x9f4191400f801e 0x32c1ea40b984aa 0x17a019c0ad0066) (w 0xca02fc63d0a6a 0x1cc1914033815e 0x7c03b826c8177 0x82c0c38328803f))))) (q (q (q (q (w 0x9940c0801b1092 0x1884303826300be 0x61c0a0407781c2 0x6c10585f507ba) (w 0x27c13286c30302 0x1043c78180817b 0x1de03b862a817f 0x3c31e80bd0c0d)) (q (w 0x18ac31080770562 0x81c07c876880ef 0x7c401940bd8082 0xce03b84d1018a) (w 0x134414c80a3003d 0xce019801f8a76 0x20203bc00f0c0d 0x1c6086806700e2))) (q (q (w 0xe1a040c33b0379 0xe407f40e185aa 0x12b429987cd08ca 0xe61e484cf094a) (w 0x21c31881c90c79 0x1a9c042800a81e3 0xee3a9803b0722 0x2f201cc4010071)) (q (w 0xe408a82630296 0x2e4074803b0c72 0xb0408281030202 0xabc143851d09b2) (w 0x1004078803304ca 0x10e43b586388073 0xe601984010072 0xe4318834700ed)))) (q (q (q (w 0x19c21e403981e2 0x3fc1b1807b021a 0x57c023876b0bfa 0x20c0bd81390802) (w 0xbc3b487cd0342 0x97c01a80010c62 0x7c400282c104ce 0x3c4019851d0072)) (q (w 0x413c8630805f 0x18840ba86390872 0x12017c033005e 0xafc15d805f04ca) (w 0x9e4310802f805e 0xee13c86208073 0xe600080390c61 0x1882023c3e50065))) (q (q (w 0xe4017804702ea 0xe601e8314805f 0x98c36183dd017d 0x17f41b180390c0e) (w 0x17c0e381c1039a 0x36201cc033005e 0x4341e583970d72 0x6fc2008363089e)) (q (w 0xbc01981cd0bfa 0x4318803b0072 0x68a01dc0470073 0x1dc01a8087004e) (w 0x5d43a686210c62 0xcc01d803902ae 0x71c3bf4027805e 0x9e013862a805f)))))) (q (q (q (q (q (w 0x2ec03f4033802e 0xc8a01cc10d0f8a 0x2d43e2803906b6 0x1bc04c82f48073) (w 0xe5c1ff831c8077 0xf6086835b00e6 0x12201cc10d0071 0x92c35b404784ee)) (q (w 0x112c34081188093 0xa9c150824b06ba 0xe943e482230646 0x51424b84990756) (w 0xed426480030142 0xb3c18940678a3a 0x11c315406f8882 0x3ec3e7404787b2))) (q (q (w 0x3fc005881903f2 0x1a416d801d0f06 0xd8c01e810d0646 0x17f426480030f92) (w 0xed43038263067a 0x4ea033c06700d3 0x9403c83b50376 0x1a4033863f0a72)) (q (w 0x9631d86ef008e 0x94023c04d0c41 0x43c09240258c76 0xee05184d70076) (w 0x19d41d280f50015 0xec41b884d70dda 0x1a63e4832280cf 0x1414246809b0651)))) (q (q (q (w 0x1aac04f83850712 0x16409e4073813e 0x1661918143027e 0x18ea03cc6c30c55) (w 0x5c03c4047808e 0xd4401280470c7a 0x1254305407b8c76 0x13430183510c12)) (q (w 0x1e1c31d802500f6 0x162012c63b076a 0x1b41dc828104a6 0x941dc87870006) (w 0x94436c40258c76 0x62a026c3ef044e 0xb2c2834059821e 0x352036c4e30d0e))) (q (q (w 0x4c1c3407b813e 0x27c03d80cf109a 0x1b0c1ee831f06ce 0x16c029800a8027) (w 0x16e012863080a7 0x18f203dc1270c75 0x1fe31d807b0a7a 0x4a041c0030c71)) (q (w 0x18ac03c83db0096 0x18ec023808300ba 0x122009c07f00b6 0xd8c03080710572) (w 0x31c00981050012 0x18ec05084cb008e 0x18ec03d85390c7e 0x17601f85da8027))))) (q (q (q (q (w 0x2112038c0830c75 0x47c105407987e2 0xf74180407b84ca 0x27c13286e707b6) (w 0x138c03c807b010e 0x1c40098087013e 0x16e02d80e5008e 0x77c18180550221)) (q (w 0xdb400e813f05b2 0xaac17180070646 0x14e40098003004a 0x44a001c3630c76) (w 0x110c0c684a30536 0xc1b6813f0e4a 0xabc26580130966 0xb8c191835d008e))) (q (q (w 0x18ec29c80070556 0xc02d863e8007 0x1902001c02500ee 0x1ec410540078186) (w 0x29c10340138a36 0x1cbc0278226803b 0x9620e80410db2 0x28c023c1a100b1)) (q (w 0x5fc016404f852e 0x25431c8855019a 0x994343832b032a 0x18fa016c4e3098a) (w 0x17c31f40558066 0x9a420d801c80b7 0x33c01580d4803b 0xe603080388057)))) (q (q (q (w 0x12ac22a83ed0811 0x33408b84370746 0x18e431882f909a6 0xf5c01c405b80b6) (w 0x4dc31e40098012 0xe440be405b80b6 0x17e06680a300fa 0x1ba030c28f0c41)) (q (w 0xc9414284b90406 0x18426c82af022a 0x18f4001863900b6 0x1c00c863080b7) (w 0x1b22003c63d00b6 0x5604f80c9002a 0x16a4095808b0251 0x542b785770a8e))) (q (q (w 0x3540158011013e 0x394004809f019e 0x2a004c2b100c2 0x135c33a82df028e) (w 0x18ac1d884bb06e2 0xf419140118832 0xcf42fe83d7073a 0xac40308011013e)) (q (w 0xabc26c8009022a 0x1e001800700c2 0x16402980cb01ed 0x2605182970dda) (w 0x22003c0070c79 0x37c0aa4009813a 0xec310401180be 0x38c31840158c62)))))))) (q (q (q (q (q (q (w 0x18fc00880268033 0x4600186390c42 0x94310809d009d 0x2431540118022) (w 0x44004c09f0c42 0x11c32f4011800e 0x41b380230636 0x27414b80a301ca)) (q (w 0x7402084e30c42 0x18fa004c0090006 0x440048621003e 0x1aca004c007002a) (w 0x81c32f848d10de 0x654144802d003a 0x2104195803f09c6 0xc02a82650d0e))) (q (q (w 0x1e3a008c0070012 0xcac02b8021003a 0x5613286871082 0xf0c08380390bf9) (w 0x5404f806d012a 0x1a1c420804b0656 0xc008805504ca 0x64008c0070012)) (q (w 0x7401f8012802b 0x18aa009c2650036 0x24009863100ce 0x15400a8011000e) (w 0xfc05f40098006 0x27c14f83dd003a 0xb64035401184ca 0xcd4076832306ba)))) (q (q (q (w 0xfb412b82950112 0x1b640d081ad0e0e 0xf641ed83dd0706 0x10400e801100e6) (w 0x44310810f013e 0x1c00480170c56 0x4e132805c8023 0x2a00ac85d003a)) (q (w 0xfb4006808f0daa 0xc434b863903d2 0x43c21c886f06d2 0x41b386730046) (w 0x188414b80170c56 0x74020804d09c6 0x392006c003002a 0x1c008800d013e))) (q (q (w 0x15400140078012 0x1a2003c607000e 0x1a004c3b70502 0x3ac07b400d801e) (w 0x36a007c21f01a6 0x3c077810b0cd2 0x3e00380c100c6 0xce406e80910015)) (q (w 0x2da008c0070216 0x12b431e80a907d6 0x39c0688013092e 0x35c1a180290cea) (w 0xf0405280b10cd2 0x20dc00384d70012 0x1884008800f0126 0xedc00180330c7e))))) (q (q (q (q (w 0xedc01b4003800e 0xe0068003000e 0x1e00180510c09 0x3cc069818f0825) (w 0x2600180ef018a 0x110415284a90259 0x3e001844e801b 0x7c2008c0030691)) (q (w 0xc09140138006 0x660018130802b 0x83200dc0030269 0xc1ca401d8006) (w 0x8600182d0803f 0x117a011c00307a1 0xc23040258006 0xae001846e8053))) (q (q (w 0xfe2016c003049d 0xc11540318006 0xde00180aa8067 0x8c201cc003045d) (w 0xc059403b8006 0xfe00180ae807b 0x312002c0030009 0xc05640418006)) (q (w 0x12e0018074808f 0x18ea001c0030069 0x9c31b403580aa 0xdc00540278c6a) (w 0x10402580130052 0x26023803f0012 0x9d400f80190091 0x135c00880390056)))) (q (q (q (w 0xa601d8344803f 0x7e31e801f0c0d 0x56c0c288390029 0x1214040402b8582) (w 0x115429180650a4e 0x7342fe836308fa 0x108415f8045037e 0x64c29040378872)) (q (w 0x10c22a88590856 0x15cc1b1802d08fa 0x1d8c2c385fd0b6a 0x240df81c7039a) (w 0xa243e781390056 0xe6c0098037050e 0x1407287490842 0x18f422080090872))) (q (q (w 0xc431c401f803e 0x1d7c0be401f803e 0x4c007800b0152 0x6c1258223003a) (w 0x135c009800d0032 0x2e01a801f0c8a 0x181c01c803d0045 0x382006c4d70022)) (q (w 0x154c095836b07ba 0xc007c803012e 0x5400480310c72 0x15cc2d2800d0e92) (w 0x1d3c21085870b16 0x240728005005e 0x2e31d800b006a 0x3601080250495)))))) (q (q (w 0x18f2005c0290015 0x4600b800b011a 0x15cc2d28015001d 0xbc3a785870b16) (w 0x10e421087490022 0x18a40028635004e 0x1c0188633002e 0x32002c0090016)) (q (w 0x1600280078076 0x39400480030001 0x1884003863b000a 0x66) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h48 h58 h59 h64 h75 h78 h79 h81 h91 h100 h112 h114 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u120 (R u114 (R u100 Z2685 100) 114) 120)
  have u56 := (R u120 Z2859 120)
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612503 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1296,(R u79 Z2427 79),Z3923⟩,⟨Z405,Z1544,(R u120 (R Z2910 u116 116) 120),Z405⟩,⟨(R u79 (R Z773 u75 75) 79),Z1811,Z3168,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u21 Z1077 21),Z2135,Z3506,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u91 Z1389 91),Z2610,(R (R Z4070 u48 48) u112 112)⟩,⟨Z479,(R u91 (R u79 Z1591 79) 91),(R u121 Z2938 121),Z479⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1889 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z906 u17 17) u50 50)⟩,⟨Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3632,Z1129⟩⟩,⟨⟨Z147,Z1432,(R u120 (R u114 Z2790 114) 120),Z4152⟩,⟨Z516,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 (R u114 Z2981 114) 121),Z516⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1972 37),(R u120 Z3308 120),(R (R Z962 u17 17) u27 27)⟩,⟨Z1187,(R Z2272 u112 112),Z3668,Z1187⟩⟩,⟨⟨(R u100 Z186 100),Z1507,(R u120 Z2839 120),(R u100 Z186 100)⟩,⟨(R Z615 u75 75),(R u114 (R u100 Z1754 100) 114),Z3105,(R Z615 u75 75)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 Z2053 120),Z3417,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),(R (R Z2353 u14 14) u48 48),Z3810,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3938⟩,⟨(R u1 Z420 1),Z1557,(R u57 Z2925 57),(R u1 Z420 1)⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),(R u100 Z1855 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z799 u14 14) u15 15) u48 48)⟩,⟨(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3522,(R u21 Z1085 21)⟩⟩,⟨⟨Z88,(R u91 (R Z1393 u75 75) 91),(R (R Z2618 u59 59) u179 179),Z4114⟩,⟨Z489,(R u91 Z1597 91),(R u121 Z2942 121),Z489⟩,⟨(R u114 Z922 114),(R u37 Z1911 37),Z3258,(R u114 Z922 114)⟩,⟨(R u21 Z1140 21),(R Z2219 u75 75),Z3639,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1449 21),(R u120 Z2794 120),(R Z163 u36 36)⟩,⟨Z566,Z1655,(R u121 Z3028 121),Z566⟩,⟨(R u91 Z971 91),(R u101 Z1986 101),Z3319,(R u91 Z971 91)⟩,⟨Z1194,(R u37 Z2287 37),Z3745,Z1194⟩⟩,⟨⟨(R u78 Z288 78),Z1518,Z2849,(R u78 Z288 78)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1765,(R u57 Z3117 57),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1037 u116 116),(R u57 Z2070 57),Z3441,(R Z1037 u116 116)⟩,⟨Z1235,(R u78 Z2374 78),Z3817,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1335,(R (R u114 Z2590 114) u116 116),Z4024⟩,⟨(R Z455 u75 75),(R u79 Z1582 79),(R u121 Z2930 121),(R Z455 u75 75)⟩,⟨(R u79 Z808 79),(R (R u100 Z1867 100) u116 116),Z3205,(R u79 Z808 79)⟩,⟨(R u85 Z1106 85),Z2165,Z3557,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1424 91),(R Z2641 u116 116),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u78 Z496 78),Z1608,(R u121 Z2973 121),(R u78 Z496 78)⟩,⟨(R u114 Z927 114),(R u101 Z1937 101),Z3262,(R u114 Z927 114)⟩,⟨(R u85 Z1157 85),(R u100 Z2251 100),Z3645,(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1475 85),(R u114 Z2798 114),(R u100 Z176 100)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1712,(R u121 (R u91 Z3038 91) 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z985 u81 81),(R u101 Z1997 101),Z3323,(R Z985 u81 81)⟩,⟨(R u120 Z1215 120),(R u101 Z2316 101),Z3752,(R u120 Z1215 120)⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1532 78),(R u120 Z2887 120),(R u79 Z334 79)⟩,⟨(R u78 Z719 78),(R (R Z1788 u33 33) u36 36),(R u121 Z3137 121),(R u78 Z719 78)⟩,⟨(R Z1041 u116 116),(R u121 Z2093 121),Z3489,(R Z1041 u116 116)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2399,Z3825,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1339,Z2594,(R (R Z4041 u48 48) u112 112)⟩,⟨Z469,(R u91 Z1586 91),(R u121 Z2934 121),Z469⟩,⟨(R u78 Z815 78),(R u37 Z1873 37),Z3209,(R u78 Z815 78)⟩,⟨(R u85 Z1110 85),Z2169,Z3601,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1428 91),Z2656,(R (R Z4134 u48 48) u112 112)⟩,⟨(R u78 Z502 78),(R (R Z1627 u28 28) u160 160),(R u121 (R u114 Z2977 114) 121),(R u78 Z502 78)⟩,⟨Z936,(R u37 Z1961 37),(R u120 Z3295 120),Z936⟩,⟨(R u85 Z1168 85),Z2259,Z3661,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z182 100),Z1496,Z2824,(R u100 Z182 100)⟩,⟨Z611,(R u114 (R u100 Z1750 100) 114),Z3052,Z611⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z2044 100),Z3328,(R (R Z1010 u28 28) u148 148)⟩,⟨Z1220,Z2329,Z3757,Z1220⟩⟩,⟨⟨Z400,(R u78 Z1540 78),(R u120 (R Z2906 u116 116) 120),Z400⟩,⟨(R u79 Z764 79),(R u100 Z1799 100),(R u121 Z3150 121),(R u79 Z764 79)⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),Z3496,(R u85 Z1060 85)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u79 Z2421 79),Z3872,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1305,(R u79 Z2428 79),Z3925⟩,⟨(R u1 Z408 1),(R u78 Z1545 78),(R u120 (R Z2911 u116 116) 120),(R u1 Z408 1)⟩,⟨(R u79 (R Z775 u75 75) 79),(R Z1817 u97 97),Z3178,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3517,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u91 (R Z1390 u75 75) 91),Z2613,Z4072⟩,⟨(R Z480 u14 14),(R u91 Z1592 91),(R u121 Z2939 121),(R Z480 u14 14)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3633,(R u21 Z1130 21)⟩⟩,⟨⟨Z149,Z1437,(R u120 (R u114 Z2791 114) 120),Z4153⟩,⟨Z521,Z1650,(R u121 Z2982 121),Z521⟩,⟨(R u91 Z967 91),(R u37 Z1974 37),(R Z3313 u112 112),(R u91 Z967 91)⟩,⟨Z1188,Z2276,Z3670,Z1188⟩⟩,⟨⟨(R u100 Z187 100),Z1511,(R u120 Z2840 120),(R u100 Z187 100)⟩,⟨(R Z616 u75 75),(R u114 Z1755 114),(R u57 Z3106 57),(R Z616 u75 75)⟩,⟨Z1017,(R u120 (R u100 Z2056 100) 120),Z3424,Z1017⟩,⟨(R u120 Z1227 120),(R u78 Z2362 78),Z3811,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 (R u114 Z2516 114) 121),Z3939⟩,⟨(R u1 Z421 1),Z1562,(R u57 Z2927 57),(R u1 Z421 1)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u100 Z1862 100),(R (R Z3183 u58 58) u190 190),(R u79 (R u78 Z804 78) 79)⟩,⟨(R Z1102 u150 150),Z2144,Z3524,(R Z1102 u150 150)⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1421 91),(R (R Z2619 u59 59) u179 179),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u78 Z491 78),(R u91 (R u79 Z1598 79) 91),(R u121 Z2943 121),(R u78 Z491 78)⟩,⟨(R u114 Z924 114),(R u37 Z1913 37),Z3259,(R u114 Z924 114)⟩,⟨(R u21 Z1142 21),(R Z2220 u75 75),Z3641,(R u21 Z1142 21)⟩⟩,⟨⟨Z173,(R u21 Z1452 21),(R u120 Z2795 120),Z173⟩,⟨Z567,Z1656,(R u121 (R u91 Z3029 91) 121),Z567⟩,⟨(R u91 Z979 91),(R u101 Z1987 101),Z3320,(R u91 Z979 91)⟩,⟨Z1196,(R u37 Z2290 37),Z3746,Z1196⟩⟩,⟨⟨(R u78 Z293 78),(R Z1524 u14 14),Z2850,(R u78 Z293 78)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1782,(R u57 Z3118 57),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1038 u116 116),(R u57 Z2074 57),Z3473,(R Z1038 u116 116)⟩,⟨(R u57 Z1242 57),(R u78 Z2375 78),Z3820,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1336,(R (R u114 Z2591 114) u116 116),(R (R Z4025 u48 48) u112 112)⟩,⟨Z459,Z1583,(R u121 Z2931 121),Z459⟩,⟨(R u79 Z809 79),(R (R u100 Z1868 100) u116 116),Z3206,(R u79 Z809 79)⟩,⟨(R u85 Z1107 85),Z2166,Z3559,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1425 91),(R Z2642 u116 116),Z4126⟩,⟨(R u78 Z497 78),Z1609,(R u121 (R u114 Z2974 114) 121),(R u78 Z497 78)⟩,⟨(R u114 Z928 114),Z1957,Z3263,(R u114 Z928 114)⟩,⟨(R u85 Z1159 85),Z2252,Z3647,(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1488 85),Z2799,(R u100 Z177 100)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1734 u33 33) u36 36),(R u121 Z3039 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z989,(R u101 Z2000 101),Z3325,Z989⟩,⟨(R u120 Z1217 120),(R u101 Z2317 101),Z3754,(R u120 Z1217 120)⟩⟩,⟨⟨(R u79 Z335 79),Z1533,(R u120 Z2889 120),(R u79 Z335 79)⟩,⟨(R u78 Z720 78),(R u100 Z1796 100),(R u121 Z3138 121),(R u78 Z720 78)⟩,⟨(R u21 Z1044 21),(R u121 Z2096 121),Z3491,(R u21 Z1044 21)⟩,⟨(R u121 Z1268 121),(R (R Z2404 u15 15) u48 48),Z3854,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1340,Z2600,Z4043⟩,⟨Z473,(R u79 Z1587 79),(R u121 Z2935 121),Z473⟩,⟨Z883,(R u37 Z1875 37),Z3210,Z883⟩,⟨(R u85 Z1111 85),Z2170,Z3608,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1429 91),Z2753,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u78 Z503 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2978 121),(R u78 Z503 78)⟩,⟨Z943,(R u37 Z1969 37),(R u120 Z3299 120),Z943⟩,⟨(R u85 Z1169 85),(R u100 Z2263 100),Z3663,(R u85 Z1169 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1500,(R (R Z2829 u53 53) u56 56),(R u100 Z183 100)⟩,⟨(R Z612 u75 75),(R u100 Z1751 100),(R Z3099 u116 116),(R Z612 u75 75)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 Z2047 120),Z3351,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1221 120),Z2335,Z3765,(R u120 Z1221 120)⟩⟩,⟨⟨Z401,Z1541,(R u120 (R Z2907 u116 116) 120),Z401⟩,⟨(R u79 Z770 79),(R u100 Z1800 100),(R Z3155 u117 117),(R u79 Z770 79)⟩,⟨(R u85 Z1062 85),(R u121 Z2109 121),Z3500,(R u85 Z1062 85)⟩,⟨Z1288,(R u79 Z2424 79),Z3908,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2429 u112 112),Z3930⟩,⟨(R u1 Z414 1),(R u78 Z1546 78),(R u57 Z2923 57),(R u1 Z414 1)⟩,⟨Z777,(R u100 Z1846 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z777⟩,⟨(R u21 Z1081 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3519,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R Z1391 u75 75) 91),(R (R Z2615 u59 59) u179 179),Z4077⟩,⟨(R u78 Z486 78),(R u79 Z1595 79),(R u121 Z2940 121),(R u78 Z486 78)⟩,⟨Z920,Z1905,(R (R (R Z3234 u59 59) u64 64) u191 191),Z920⟩,⟨(R u21 Z1131 21),Z2217,Z3635,(R u21 Z1131 21)⟩⟩,⟨⟨Z155,Z1440,(R u120 (R u114 Z2792 114) 120),Z4165⟩,⟨(R (R Z533 u15 15) u27 27),Z1653,(R u121 Z3026 121),(R (R Z533 u15 15) u27 27)⟩,⟨Z969,(R Z1983 u167 167),Z3317,Z969⟩,⟨Z1190,(R u37 Z2278 37),Z3742,Z1190⟩⟩,⟨⟨(R u78 Z284 78),Z1513,(R u120 Z2841 120),(R u78 Z284 78)⟩,⟨Z617,(R u114 Z1757 114),(R u57 Z3111 57),Z617⟩,⟨Z1020,Z2064,Z3427,Z1020⟩,⟨(R u120 Z1228 120),(R u78 Z2365 78),Z3813,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨Z35,Z1325,(R (R u114 Z2588 114) u116 116),Z4017⟩,⟨(R u65 Z441 65),(R (R Z1574 u15 15) u27 27),(R u57 Z2928 57),(R u65 Z441 65)⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R u100 Z1865 100) u116 116),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1103 85),Z2147,Z3525,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1422 91),Z2636,Z4117⟩,⟨(R u78 Z492 78),(R u79 Z1599 79),(R u121 Z2944 121),(R u78 Z492 78)⟩,⟨(R u114 Z925 114),(R u101 Z1933 101),Z3260,(R u114 Z925 114)⟩,⟨(R u21 Z1144 21),(R Z2221 u75 75),Z3642,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1458 21),(R u114 Z2796 114),(R u100 Z174 100)⟩,⟨Z576,Z1657,(R u121 Z3036 121),Z576⟩,⟨(R u91 Z980 91),(R u101 Z1995 101),Z3321,(R u91 Z980 91)⟩,⟨Z1199,(R u101 Z2304 101),Z3747,Z1199⟩⟩,⟨⟨(R Z296 u69 69),(R u78 Z1529 78),Z2852,(R Z296 u69 69)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1785,(R Z3129 u53 53),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1039 u116 116),(R u57 Z2076 57),Z3475,(R Z1039 u116 116)⟩,⟨(R u57 Z1245 57),Z2382,Z3821,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1337,(R u114 Z2592 114),Z4033⟩,⟨Z462,(R u91 Z1584 91),(R u121 Z2932 121),Z462⟩,⟨(R u79 Z811 79),(R (R u100 Z1869 100) u116 116),Z3207,(R u79 Z811 79)⟩,⟨(R u85 Z1108 85),Z2167,Z3560,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1426 91),(R Z2644 u116 116),Z4130⟩,⟨(R u78 Z498 78),Z1614,(R u121 Z2975 121),(R u78 Z498 78)⟩,⟨(R u114 Z929 114),Z1958,(R u120 Z3292 120),(R u114 Z929 114)⟩,⟨(R u85 Z1166 85),(R u100 Z2257 100),Z3649,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1490 85),Z2806,(R u100 Z180 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1735 u33 33) u36 36) u50 50),(R u121 (R u91 Z3040 91) 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1001,Z2009,Z3326,Z1001⟩,⟨(R u120 Z1218 120),(R u101 Z2320 101),Z3755,(R u120 Z1218 120)⟩⟩,⟨⟨(R u79 Z346 79),(R u78 Z1536 78),(R u120 Z2894 120),(R u79 Z346 79)⟩,⟨(R u78 Z721 78),(R u100 Z1797 100),(R u121 Z3143 121),(R u78 Z721 78)⟩,⟨(R u21 Z1046 21),(R u121 Z2100 121),Z3493,(R u21 Z1046 21)⟩,⟨(R u121 Z1271 121),(R (R Z2406 u15 15) u48 48),Z3866,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1372 91),Z2606,Z4049⟩,⟨Z474,Z1588,(R u121 Z2936 121),Z474⟩,⟨Z894,(R u37 Z1879 37),Z3211,Z894⟩,⟨(R u85 Z1112 85),Z2188,Z3610,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z139 u75 75),(R u91 Z1430 91),(R (R (R Z2774 u50 50) u53 53) u56 56),(R (R Z4139 u48 48) u112 112)⟩,⟨(R u78 Z504 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2979 121),(R u78 Z504 78)⟩,⟨Z946,(R u37 Z1970 37),(R u120 Z3301 120),Z946⟩,⟨(R u85 Z1171 85),(R u100 Z2264 100),Z3665,(R u85 Z1171 85)⟩⟩,⟨⟨Z184,Z1501,(R u120 Z2837 120),Z184⟩,⟨(R Z613 u75 75),(R u114 (R u100 Z1752 100) 114),(R Z3100 u116 116),(R Z613 u75 75)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 (R u100 Z2049 100) 120),Z3359,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1223 120),Z2346,Z3769,(R u120 Z1223 120)⟩⟩,⟨⟨Z403,(R u78 Z1542 78),(R u120 (R Z2908 u116 116) 120),Z403⟩,⟨(R u79 (R Z771 u75 75) 79),(R u100 Z1801 100),Z3158,(R u79 (R Z771 u75 75) 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2112 u97 97),Z3501,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1293,Z2425,(R (R Z3909 u48 48) u112 112),Z1293⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2488,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u1 Z417 1),Z1553,(R u57 Z2924 57),(R u1 Z417 1)⟩,⟨Z794,(R u100 Z1853 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z794⟩,⟨(R u21 Z1083 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3521,(R u21 Z1083 21)⟩⟩,⟨⟨Z87,(R u91 (R Z1392 u75 75) 91),(R (R Z2616 u59 59) u179 179),Z4078⟩,⟨Z488,(R u91 (R u79 Z1596 79) 91),(R u121 Z2941 121),Z488⟩,⟨Z921,(R u37 Z1910 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z921⟩,⟨(R u21 Z1133 21),(R Z2218 u75 75),Z3637,(R u21 Z1133 21)⟩⟩,⟨⟨Z158,Z1446,(R u120 Z2793 120),Z4167⟩,⟨Z565,Z1654,(R u121 Z3027 121),Z565⟩,⟨(R u91 Z970 91),(R u101 Z1985 101),Z3318,(R u91 Z970 91)⟩,⟨Z1193,(R u37 Z2284 37),Z3743,Z1193⟩⟩,⟨⟨(R u78 Z287 78),Z1515,(R u120 Z2842 120),(R u78 Z287 78)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u114 Z1758 114),(R u57 Z3112 57),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1036,(R u57 Z2067 57),Z3428,Z1036⟩,⟨Z1229,(R u78 Z2373 78),Z3816,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1328,(R (R u114 Z2589 114) u116 116),Z4019⟩,⟨(R u65 Z450 65),(R (R Z1579 u15 15) u27 27),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z450 65)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1866 100),Z3198,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1104 85),Z2164,Z3553,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1423 91),Z2639,Z4121⟩,⟨Z495,Z1606,(R u121 Z2945 121),Z495⟩,⟨Z926,(R u101 Z1934 101),Z3261,Z926⟩,⟨(R u85 Z1156 85),(R Z2222 u75 75),Z3644,(R u85 Z1156 85)⟩⟩,⟨⟨Z175,(R Z1470 u157 157),(R u114 Z2797 114),Z175⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1658,(R u121 Z3037 121),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z982 91),(R u101 Z1996 101),Z3322,(R u91 Z982 91)⟩,⟨Z1213,(R u101 Z2310 101),Z3749,Z1213⟩⟩,⟨⟨(R u79 Z331 79),Z1530,(R Z2858 u117 117),(R u79 Z331 79)⟩,⟨(R u78 Z718 78),(R (R Z1787 u33 33) u36 36),(R u121 Z3132 121),(R u78 Z718 78)⟩,⟨(R Z1040 u116 116),(R u57 Z2080 57),Z3488,(R Z1040 u116 116)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2394,Z3823,(R (R Z1256 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1338,(R (R u114 Z2593 114) u116 116),Z4035⟩,⟨Z463,(R u91 (R u79 Z1585 79) 91),(R u121 Z2933 121),Z463⟩,⟨(R u78 Z814 78),(R (R u100 Z1870 100) u116 116),Z3208,(R u78 Z814 78)⟩,⟨(R u85 Z1109 85),Z2168,Z3598,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1427 91),(R Z2645 u116 116),Z4132⟩,⟨Z499,Z1620,(R u121 Z2976 121),Z499⟩,⟨(R Z930 u81 81),(R u37 Z1960 37),Z3294,(R Z930 u81 81)⟩,⟨(R u85 Z1167 85),(R u100 Z2258 100),Z3651,(R u85 Z1167 85)⟩⟩,⟨⟨Z181,(R u85 Z1493 85),Z2823,Z181⟩,⟨Z605,(R u100 Z1749 100),(R u121 (R u91 Z3041 91) 121),Z605⟩,⟨Z1002,(R u120 (R u100 Z2043 100) 120),Z3327,Z1002⟩,⟨Z1219,Z2325,Z3756,Z1219⟩⟩,⟨⟨(R Z349 u69 69),(R u78 Z1538 78),(R u120 Z2901 120),(R Z349 u69 69)⟩,⟨(R u78 Z723 78),(R u100 Z1798 100),(R u121 Z3144 121),(R u78 Z723 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2102 121),Z3495,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2420,Z3868,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 (R Z1388 u75 75) 91),Z2607,Z4069⟩,⟨Z475,(R u79 Z1589 79),(R u121 Z2937 121),Z475⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3227,Z897⟩,⟨Z1128,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3613,Z1128⟩⟩,⟨⟨Z141,Z1431,(R (R (R Z2776 u50 50) u53 53) u56 56),(R (R Z4140 u48 48) u112 112)⟩,⟨Z505,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 (R u114 Z2980 114) 121),Z505⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1971 37),(R u120 Z3305 120),(R (R Z957 u17 17) u27 27)⟩,⟨Z1182,(R u100 Z2269 100),Z3666,Z1182⟩⟩,⟨⟨(R u100 Z185 100),Z1504,(R u120 Z2838 120),(R u100 Z185 100)⟩,⟨(R Z614 u75 75),(R u100 Z1753 100),(R Z3102 u116 116),(R Z614 u75 75)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z2050 100),Z3412,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1224 120),(R (R Z2351 u14 14) u48 48),Z3773,(R u120 Z1224 120)⟩⟩,⟨⟨Z404,(R u78 Z1543 78),(R u120 Z2909 120),Z404⟩,⟨(R u79 (R Z772 u75 75) 79),Z1810,Z3166,(R u79 (R Z772 u75 75) 79)⟩,⟨Z1076,Z2117,Z3505,Z1076⟩,⟨Z1294,(R u79 Z2426 79),Z3922,Z1294⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
