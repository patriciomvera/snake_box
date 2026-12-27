import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2716268 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12396644407632502292496) (lf 141838207991812) (lf 141838207991812)) (node (lf 5838921751) (lf 123709890978005) (lf 5838921751) (lf 5838921751)) (node (lf 12953460911) (lf 2023669) (lf 12953460911) (lf 12953460911)) (node (lf 139101174472885) (lf 3309887) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 4764917767) (lf 14698569875) (lf 4764917767) (lf 4764917767)) (node (lf 1794203) (lf 1576312652513886286) (lf 1794203) (lf 1794203)) (node (lf 12550856883) (lf 8255135803) (lf 12550856883) (lf 12550856883)) (node (lf 12953575599) (lf 3342685) (lf 12953575599) (lf 12953575599))) (node (node (lf 13758505101) (lf 51682885648454) (lf 13758505101) (lf 13758505101)) (node (lf 99517413499013) (lf 1013431976714764496) (lf 99517413499013) (lf 99517413499013)) (node (lf 34088551759894) (lf 141304224555201) (lf 34088551759894) (lf 34088551759894)) (node (lf 14295867589) (lf 1835104) (lf 14295867589) (lf 14295867589))) (node (node (lf 3556941829) (lf 8255152219) (lf 3556941829) (lf 3556941829)) (node (lf 15906250925) (lf 8389501005) (lf 15906250925) (lf 15906250925)) (node (lf 9224227824150620029082) (lf 3326235) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6241755205))) (node (node (node (lf 2483101701) (lf 14027432081) (lf 2483101701) (lf 2483101701)) (node (lf 14429642887) (lf 123709890928845) (lf 14429642887) (lf 14429642887)) (node (lf 11879686289) (lf 2056439) (lf 11879686289) (lf 11879686289)) (node (lf 139100905971885) (lf 3342661) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 13355901063) (lf 46734747664404) (lf 13355901063) (lf 13355901063)) (node (lf 120958896783500) (lf 123710025162959) (lf 120958896783500) (lf 120958896783500)) (node (lf 29140413874196) (lf 2072701) (lf 29140413874196) (lf 29140413874196)) (node (lf 35738356260897) (lf 3252619) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 113809185431687) (lf 9076798002144061571270) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282355879) (lf 7315431461) (lf 12282355879) (lf 12282355879)) (node (lf 9076653869361651826838) (lf 3187075) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5839052807)) (node (node (lf 12147925139) (lf 9224371956933029675162) (lf 12147925139) (lf 12147925139)) (node (lf 3288719399) (lf 1957999) (lf 3288719399) (lf 3288719399)) (node (lf 68723570860085) (lf 3309863) (lf 68723570860085) (lf 68723570860085)) (lf 5436465223))) (node (node (node (lf 10000343173) (lf 5704933395) (lf 10000343173) (lf 10000343173)) (node (lf 2147663892) (lf 15101305037) (lf 2147663892) (lf 2147663892)) (node (lf 3959857203) (lf 2056371) (lf 3959857203) (lf 3959857203)) (node (lf 35738356244535) (lf 3195211) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 9731907719) (lf 8117540287063797563540) (lf 9731907719) (lf 9731907719)) (node (lf 6510092321) (lf 1843297) (lf 6510092321) (lf 6510092321)) (node (lf 9002857885867424759956) (lf 68727664902204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 35738154827808) (lf 105562780467216) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 936845489248256136) (lf 9076798002144061472918) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 163831125229612) (lf 7449665575) (lf 163831125229612) (lf 163831125229612)) (node (lf 12953526453) (lf 3260675) (lf 12953526453) (lf 12953526453)) (lf 1777861)) (node (node (lf 14295408773) (lf 68725718605909) (lf 14295408773) (lf 14295408773)) (node (lf 7449468967) (lf 7382859856) (lf 7449468967) (lf 7449468967)) (node (lf 68723570810925) (lf 3260715) (lf 68723570810925) (lf 68723570810925)) (lf 7449862223))) (node (node (node (lf 1543577607) (lf 14698586323) (lf 1543577607) (lf 1543577607)) (node (lf 155035032051730) (lf 16980353237) (lf 155035032051730) (lf 155035032051730)) (node (lf 11289668611578937106450) (lf 16443416757) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 106115691405495) (lf 3342667) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1122437) (lf 9003002018649834291348) (lf 1122437) (lf 1122437)) (node (lf 3557072901) (lf 53332622934096) (lf 3557072901) (lf 3557072901)) (node (lf 34638307680295) (lf 9445872513900345000124) (lf 34638307680295) (lf 34638307680295)) (node (lf 1613893) (lf 1490998) (lf 1613893) (lf 1613893))) (node (node (lf 7748434236364146507923) (lf 15101272277) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315267629) (lf 1941613) (lf 7315267629) (lf 7315267629)) (node (lf 4228341811) (lf 3178761) (lf 4228341811) (lf 4228341811)) (lf 14631420108)) (node (node (lf 3691175955) (lf 68725718556749) (lf 3691175955) (lf 3691175955)) (node (lf 35737416605713) (lf 1007699) (lf 35737416605713) (lf 35737416605713)) (node (lf 12685107381) (lf 3309875) (lf 12685107381) (lf 12685107381)) (lf 53331750412305)))) (node (node (node (node (lf 9798992004) (lf 15101206735) (lf 9798992004) (lf 9798992004)) (node (lf 12282159251) (lf 15101305051) (lf 12282159251) (lf 12282159251)) (node (lf 11879702673) (lf 2056437) (lf 11879702673) (lf 11879702673)) (node (lf 12953559213) (lf 3326271) (lf 12953559213) (lf 12953559213))) (node (node (lf 4765048839) (lf 1744981) (lf 4765048839) (lf 4765048839)) (node (lf 14698111123) (lf 1576312102422495310) (lf 14698111123) (lf 14698111123)) (node (lf 12282388627) (lf 1702428837122097210) (lf 12282388627) (lf 12282388627)) (node (lf 12819325111) (lf 3211615) (lf 12819325111) (lf 12819325111))) (node (node (lf 11610988677) (lf 51682885648406) (lf 11610988677) (lf 11610988677)) (node (lf 3691372583) (lf 1153045214564942040) (lf 3691372583) (lf 3691372583)) (node (lf 7010591510958326464662) (lf 17249042624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295801989) (lf 2064508) (lf 14295801989) (lf 14295801989))) (node (node (lf 5704425477) (lf 6376087635) (lf 5704425477) (lf 5704425477)) (node (lf 15906349229) (lf 8389500973) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 3178789) (lf 1548349) (lf 1548349)) (lf 7315628109))) (node (node (node (lf 4630585349) (lf 15101206673) (lf 4630585349) (lf 4630585349)) (node (lf 14429905047) (lf 139103322218709) (lf 14429905047) (lf 14429905047)) (node (lf 106114751766673) (lf 2023635) (lf 106114751766673) (lf 106114751766673)) (node (lf 16980091061) (lf 3211591) (lf 16980091061) (lf 16980091061))) (node (node (lf 7305658333200028598407) (lf 50583239688212) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 120958896734348) (lf 15101321431) (lf 120958896734348) (lf 120958896734348)) (node (lf 32988905898004) (lf 68727732019261) (lf 32988905898004) (lf 32988905898004)) (node (lf 35738289143856) (lf 3187075) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 11745239183) (lf 8191327264458147414166) (lf 11745239183) (lf 11745239183)) (node (lf 12282290311) (lf 884804) (lf 12282290311) (lf 12282290311)) (node (lf 9076653868811560468630) (lf 3195139) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1468220762757849094)) (node (node (lf 14295408787) (lf 1810525) (lf 14295408787) (lf 14295408787)) (node (lf 4228259887) (lf 909391) (lf 4228259887) (lf 4228259887)) (node (lf 35738221977645) (lf 3326247) (lf 35738221977645) (lf 35738221977645)) (lf 6376005711))) (node (node (node (lf 13221601413) (lf 6107619411) (lf 13221601413) (lf 13221601413)) (node (lf 1476558856) (lf 16980386013) (lf 1476558856) (lf 1476558856)) (node (lf 3557187603) (lf 1728691) (lf 3557187603) (lf 3557187603)) (node (lf 35738356211759) (lf 3244363) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 9731907719) (lf 9003002018649834406036) (lf 9731907719) (lf 9731907719)) (node (lf 53330676293649) (lf 53332690051105) (lf 53330676293649) (lf 53330676293649)) (node (lf 9002839869819446395028) (lf 68727664771132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 869299194305118384) (lf 1179664) (lf 869299194305118384) (lf 869299194305118384))) (node (node (lf 936845489248239752) (lf 123709622509781) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12483674284) (lf 901190) (lf 12483674284) (lf 12483674284)) (node (lf 4228358203) (lf 3293443) (lf 4228358203) (lf 4228358203)) (lf 972891882010476680)) (node (node (lf 14295670933) (lf 53332555767885) (lf 14295670933) (lf 14295670933)) (node (lf 7449600047) (lf 7382859824) (lf 7449600047) (lf 7449600047)) (node (lf 11658900734477227950124) (lf 3309867) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 14966989007))) (node (node (node (lf 2617319431) (lf 14295916691) (lf 2617319431) (lf 2617319431)) (node (lf 155037179789339) (lf 1826911) (lf 155037179789339) (lf 155037179789339)) (node (lf 12282405043) (lf 16577650871) (lf 12282405043) (lf 12282405043)) (node (lf 12953575611) (lf 3342673) (lf 12953575611) (lf 12953575611))) (node (node (lf 1187977) (lf 1761367) (lf 1187977) (lf 1187977)) (node (lf 1315079681447600132) (lf 53332622934048) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 34088551858214) (lf 9445872513899808129212) (lf 34088551858214) (lf 34088551858214)) (node (lf 5704884293) (lf 1572928) (lf 5704884293) (lf 5704884293))) (node (node (lf 1220629) (lf 123159866687700) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 1024109) (lf 4094009381) (lf 4094009381)) (node (lf 4228341787) (lf 3227913) (lf 4228341787) (lf 4228341787)) (lf 5436448837)) (node (node (lf 5838659603) (lf 12839366271999406669900) (lf 5838659603) (lf 5838659603)) (node (lf 4362477613) (lf 1007667) (lf 4362477613) (lf 4362477613)) (node (lf 139100906021045) (lf 3309885) (lf 139100906021045) (lf 139100906021045)) (lf 6510223437)))) (node (node (node (node (lf 1089541) (lf 14027448465) (lf 1089541) (lf 1089541)) (node (lf 14429642899) (lf 14832853205) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783057) (lf 2007251) (lf 106114751783057) (lf 106114751783057)) (node (lf 16980123837) (lf 3350935) (lf 16980123837) (lf 16980123837))) (node (node (lf 10134560903) (lf 50583239802948) (lf 10134560903) (lf 10134560903)) (node (lf 103364428988556) (lf 123710025195735) (lf 103364428988556) (lf 103364428988556)) (node (lf 32988906012708) (lf 16980599003) (lf 32988906012708) (lf 32988906012708)) (node (lf 12819292335) (lf 3318163) (lf 12819292335) (lf 12819292335))) (node (node (lf 918828891648401540) (lf 47834259308566) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691307015) (lf 1153045214564909264) (lf 3691307015) (lf 3691307015)) (node (lf 9076653869361651925142) (lf 17248813248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1630279)) (node (node (lf 5704687637) (lf 8255168603) (lf 5704687637) (lf 5704687637)) (node (lf 15906218125) (lf 8389501005) (lf 15906218125) (lf 15906218125)) (node (lf 35738222026805) (lf 3309861) (lf 35738222026805) (lf 35738222026805)) (lf 14832738445))) (node (node (node (lf 4630683653) (lf 5839167571) (lf 4630683653) (lf 4630683653)) (node (lf 118209782145159) (lf 15101305045) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953460881) (lf 2023603) (lf 12953460881) (lf 12953460881)) (node (lf 16980091053) (lf 3293511) (lf 16980091053) (lf 16980091053))) (node (node (lf 1122313) (lf 121510330671253) (lf 1122313) (lf 1122313)) (node (lf 4362346513) (lf 14967070935) (lf 4362346513) (lf 4362346513)) (node (lf 6936804533563976614036) (lf 68726792364093) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 35738289143840) (lf 3219847) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 792713258540826760) (lf 9076798002144061571222) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1450151) (lf 884772) (lf 1450151) (lf 1450151)) (node (lf 12416639157) (lf 3227907) (lf 12416639157) (lf 12416639157)) (lf 14430101703)) (node (node (lf 117110136283283) (lf 53332555817045) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 909359) (lf 7449485359) (lf 7449485359)) (node (lf 68723839311925) (lf 3162411) (lf 68723839311925) (lf 68723839311925)) (lf 7449747535))) (node (node (node (lf 11074183301) (lf 5839151123) (lf 11074183301) (lf 11074183301)) (node (lf 2147663880) (lf 139103053717709) (lf 2147663880) (lf 2147663880)) (node (lf 3959873587) (lf 16980549845) (lf 3959873587) (lf 3959873587)) (node (lf 1432179870104240174) (lf 3260747) (lf 1432179870104240174) (lf 1432179870104240174))) (node (node (lf 1122439) (lf 9002984002601856041108) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 53332689952801) (lf 1351717) (lf 1351717)) (node (lf 9002857884217955877012) (lf 68726725247036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1153027620231151800) (lf 1474612) (lf 1153027620231151800) (lf 1153027620231151800))) (node (node (lf 1543675923) (lf 14564384981) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 901158) (lf 3288703013) (lf 3288703013)) (node (lf 4094124083) (lf 3326211) (lf 4094124083) (lf 4094124083)) (lf 647245)) (node (node (lf 117110136283269) (lf 68725987057749) (lf 117110136283269) (lf 117110136283269)) (node (lf 8781505959783715618958) (lf 7382630448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12953559227) (lf 3326251) (lf 12953559227) (lf 12953559227)) (lf 1712209))) (node (node (node (lf 4764803079) (lf 14698602707) (lf 4764803079) (lf 4764803079)) (node (lf 1269907) (lf 53332690034775) (lf 1269907) (lf 1269907)) (node (lf 12550840499) (lf 8389615707) (lf 12550840499) (lf 12550840499)) (node (lf 106115691372719) (lf 3178845) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 9731940485) (lf 52232641470535) (lf 9731940485) (lf 9731940485)) (node (lf 12148121765) (lf 53332622835744) (lf 12148121765) (lf 12148121765)) (node (lf 34088551858198) (lf 9335178535360133824700) (lf 34088551858198) (lf 34088551858198)) (node (lf 5704818693) (lf 1736788) (lf 5704818693) (lf 5704818693))) (node (node (lf 3556941843) (lf 6376104027) (lf 3556941843) (lf 3556941843)) (node (lf 7315234853) (lf 893005) (lf 7315234853) (lf 7315234853)) (node (lf 8254906427) (lf 3326217) (lf 8254906427) (lf 8254906427)) (lf 6241787981)) (node (node (lf 3691175943) (lf 12839492374438441861196) (lf 3691175943) (lf 3691175943)) (node (lf 4362477585) (lf 679987) (lf 4362477585) (lf 4362477585)) (node (lf 16980091067) (lf 3211583) (lf 16980091067) (lf 16980091067)) (lf 53331750395921)))) (node (node (node (node (lf 1409359877) (lf 15101206733) (lf 1409359877) (lf 1409359877)) (node (lf 12282159239) (lf 16980353243) (lf 12282159239) (lf 12282159239)) (node (lf 12953460909) (lf 2007219) (lf 12953460909) (lf 12953460909)) (node (lf 12685058221) (lf 3178821) (lf 12685058221) (lf 12685058221))) (node (node (lf 13355786375) (lf 50583239802900) (lf 13355786375) (lf 13355786375)) (node (lf 120958896783508) (lf 15101321435) (lf 120958896783508) (lf 120958896783508)) (node (lf 32988906012692) (lf 16980598971) (lf 32988906012692) (lf 32988906012692)) (node (lf 1581121) (lf 3285391) (lf 1581121) (lf 1581121))) (node (node (lf 9731956871) (lf 51682885550102) (lf 9731956871) (lf 9731956871)) (node (lf 1324087980348203014) (lf 1153045214430691536) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 9076626847213796245654) (lf 3162371) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 5839118407)) (node (node (lf 46732801122309) (lf 4501428942933745877018) (lf 46732801122309) (lf 46732801122309)) (node (lf 1433647) (lf 15906472108) (lf 1433647) (lf 1433647)) (node (lf 68723839311931) (lf 3227943) (lf 68723839311931) (lf 68723839311931)) (lf 15906480269))) (node (node (node (lf 4630814725) (lf 6107603027) (lf 4630814725) (lf 4630814725)) (node (lf 2214780949) (lf 139103322218701) (lf 2214780949) (lf 2214780949)) (node (lf 3691421747) (lf 2056403) (lf 3691421747) (lf 3691421747)) (node (lf 1564735) (lf 3162443) (lf 1564735) (lf 1564735))) (node (node (lf 1188959098322862084) (lf 9003002018649834406084) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6509830161) (lf 14967038159) (lf 6509830161) (lf 6509830161)) (node (lf 9002857885867424759972) (lf 68727664902236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 35738289045536) (lf 3342715) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 936845489248256140) (lf 9076770979996205891734) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1515685) (lf 557092) (lf 1515685) (lf 1515685)) (node (lf 12953526455) (lf 3252619) (lf 12953526455) (lf 12953526455)) (lf 14430036103)) (node (node (lf 12147925125) (lf 68725987057755) (lf 12147925125) (lf 12147925125)) (node (lf 4228243495) (lf 7449747505) (lf 4228243495) (lf 4228243495)) (node (lf 68723839311917) (lf 3244331) (lf 68723839311917) (lf 68723839311917)) (lf 6375989319))) (node (node (node (lf 1105927) (lf 14430150867) (lf 1105927) (lf 1105927)) (node (lf 2147647496) (lf 14832804045) (lf 2147647496) (lf 2147647496)) (node (lf 3691405331) (lf 16980549813) (lf 3691405331) (lf 3691405331)) (node (lf 1432179320012849198) (lf 3293515) (lf 1432179320012849198) (lf 1432179320012849198))) (node (node (lf 9731907717) (lf 9003002017000365523092) (lf 9731907717) (lf 9731907717)) (node (lf 3557138469) (lf 53332555735073) (lf 3557138469) (lf 3557138469)) (node (lf 9002857885867424645268) (lf 9445872513900345131228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1153027620231119024) (lf 105565330604086) (lf 1153027620231119024) (lf 1153027620231119024))) (node (node (lf 3025491222364862709779) (lf 15101272279) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094042157) (lf 573478) (lf 4094042157) (lf 4094042157)) (node (lf 8254890043) (lf 3350935) (lf 8254890043) (lf 8254890043)) (lf 181425459019852)) (node (node (lf 1237015) (lf 68725987057741) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 7248412720) (lf 1450033) (lf 1450033)) (node (lf 139101174472891) (lf 3178801) (lf 139101174472891) (lf 139101174472891)) (lf 6510223439))) (node (node (node (lf 2617434119) (lf 14430134419) (lf 2617434119) (lf 2617434119)) (node (lf 1532059) (lf 53332690001999) (lf 1532059) (lf 1532059)) (node (lf 12148170899) (lf 8389615675) (lf 12148170899) (lf 12148170899)) (node (lf 12953575607) (lf 3277149) (lf 12953575607) (lf 12953575607))) (node (node (lf 11611021453) (lf 52232641372183) (lf 11611021453) (lf 11611021453)) (node (lf 12148056197) (lf 53332488618016) (lf 12148056197) (lf 12148056197)) (node (lf 30239925518358) (lf 9445872510601273245884) (lf 30239925518358) (lf 30239925518358)) (node (lf 1459212463857246212) (lf 1753174) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 5704425491) (lf 6241869907) (lf 5704425491) (lf 5704425491)) (node (lf 7315365933) (lf 892973) (lf 7315365933) (lf 7315365933)) (node (lf 3959840795) (lf 3293467) (lf 3959840795) (lf 3959840795)) (lf 7315529805)) (node (node (lf 5838659591) (lf 12839492372788973043788) (lf 5838659591) (lf 5838659591)) (node (lf 11215908654132681342992) (lf 8187953202) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12953559221) (lf 3277119) (lf 12953559221) (lf 12953559221)) (lf 6510223377)))))
set_option maxRecDepth 65536 in
private def p2716268 : Prog := (q (q (q (q (q (q (q (q (w 0x50e0a1830d0291 0x4b60968307026d 0x30603780c1030e 0x4de03780bf0259) (w 0xcea0a4c20d0485 0x49a183c33f0606 0x24219dc10f00ca 0xbf4121433f8102)) (q (w 0x8e41828230878b 0x8e6087813c8463 0x9421e3c20d044d 0x734125c24b0616) (w 0x70c11a42518552 0x34a1e4c0750617 0xe420d0c19b0342 0x67c1dc43cb875a))) (q (q (w 0xf3e0878128879b 0x92a0e0c1c1045d 0x41c06943d1839e 0xdcc1d2839687a7) (w 0x51a1eac0d103ae 0x2f409643d78196 0x3441ab837487b3 0x67c065814286eb)) (q (w 0xae065802a87b7 0xf760c583170671 0x8ca1efc32701a5 0xf3a1f0c299062a) (w 0x27402c43e38012 0xf9e035812307cb 0x50a1f4c18b0261 0xc4c11b43eb8192)))) (q (q (q (w 0xbf411443ed826a 0xdce1b980d087df 0x28e11080a304d1 0x88608d831707d1) (w 0xdbc1f4c3a90699 0x62406943f18002 0xfa41c9417b82f6 0x4920c4c1d70002)) (q (w 0xa1c13443e9821e 0x63406942878142 0xd5c1aa417d82fa 0xd560348220831b) (w 0xaf21abc2e30661 0xd3400043f383fe 0x46c097434d869e 0xfd603283ce869f))) (q (q (w 0x49a1f8c3f101a1 0xdbc06843f785f6 0x89c17c832e86df 0xe4e1c981d687f3) (w 0x5e60c3817901a5 0x61e11282f90665 0x5821fdc0a104d1 0xd1c0004161813e)) (q (w 0x43c09f43478692 0x91417e813e8693 0xff616d832e85fb 0x29a1ffc061012d) (w 0xbec1994401813a 0x1ac1f24403824e 0xf9e10d83e687cb 0x101617181710661))))) (q (q (q (q (w 0xa8c0eb83cb0745 0x101e15582c08797 0x142204c1b90461 0x60c069440b8096) (w 0x2d4096417582ea 0xa3c10382c68307 0xb1615582c4851f 0x103615282830585)) (q (w 0x3d2207c2db0661 0x634000404b8096 0x60e0b1818281eb 0xf6a0c6c25704a1) (w 0xd4c0004251810e 0xd2e1a5800086a7 0x342000c3510001 0xdc4068435186da))) (q (q (w 0x4661bc811881a3 0x75a1b6c38f03ad 0xe540eb43718722 0xe3e1cb81d686f3) (w 0xc8a0ebc39903ad 0xeac1a84323875e 0xdb61d5836c86a3 0xdc21a5c3ad0695)) (q (w 0xea41ad4371875a 0xd9e1d4836686b7 0x342000c3a70001 0xe9c1bc40d1874e) (w 0xd7e1d2835e86f3 0xd4a1c6c3a50719 0xe941c74353874a 0xe0e1c28382871f)))) (q (q (q (w 0xdaa1b0c38506c1 0xe141ae436b870a 0xe160a7825086bb 0x8c410d81c30005) (w 0xe4618a828b0466 0xe56089811107e1 0x38e17380e30671 0x6ba1cbc10f024d)) (q (w 0x2fc099439981fa 0x38e0718336874b 0x6fa00ac015025d 0x83c0c44337870e) (w 0x2d416742118422 0x8ac02d812d070f 0xea61f78126874f 0xc1c19c80e107bd))) (q (q (w 0x42c08280d281c3 0x42e03c834c820b 0x7de0fb81fb03ad 0xa1a1d5c11507e1) (w 0xa1e19282ad043a 0x16610f808500b1 0x47e034809d023e 0x87e03c81170279)) (q (w 0x8ca1d6c2550465 0xebe18b829900e6 0x14a0e0c2950381 0x13201bc03d006e) (w 0xafa01fc047007e 0x7c4178429583f6 0x42e03e810a87b7 0xb2a044c08907a1)))))) (q (q (q (q (q (w 0x3441bf43d185b6 0xfc60a983df832a 0xcca208c11505fd 0xc641e44333863e) (w 0x6fc07a83888793 0x95412641bf801a 0x6940254389842e 0x35e06b83348097)) (q (w 0xb2a209c1670665 0xb5a172c2e503b6 0x3a416a40218042 0x6ec10840ed81da) (w 0xb4a20ac2270456 0x8220bc1ef03e2 0x17c13f401f803e 0xe4c1bc834d073e))) (q (q (w 0xeb610b83ac8043 0xc5c09a83110671 0x35e06c80d6826b 0x93a19cc37f032d) (w 0x93e18d81cf011a 0xaea20cc3270679 0x974151441b83d6 0x7f60fe82be883b)) (q (w 0x61e1d38163030d 0x7621d3c17f0259 0x85c1e4441f839a 0x108618e832e8793) (w 0x108e0e682af0491 0x4c200ac0150261 0x6ba0bcc07302f2 0x105c15e442581da)))) (q (q (q (w 0x10a601181ca884f 0x4ea20dc41b057d 0x4fa09dc1930186 0xdbc1a9810b018a) (w 0x7a4169442b86e6 0x109e21381ed83da 0x8aa07cc0f90361 0xcc2216c1bd00c6)) (q (w 0x194113442f82da 0x5bc06b81b08863 0x87c06183aa81af 0x89a0a0c141027a) (w 0x9121d5c25d04c6 0x2c404844338102 0x1c40e18230886b 0x82e10582c0886f))) (q (q (w 0xcf2208c1570821 0x6b221cc3150532 0xa4126443b82da 0xc540e040298492) (w 0xfca0e0c21704aa 0xabc04443f3815e 0xaac12b8088887b 0x110610382c0887f)) (q (w 0xd5a054c0410151 0x104029435782de 0x93610e824c80a7 0x4fa221c14d0261) (w 0x4041e94445878a 0x111e106824487a7 0x11260f1825d03ad 0xb4c16b80f1018d))))) (q (q (q (q (w 0x34c0be84188897 0x80c10381d88833 0x2041e2813c8407 0xe561ca8126878b) (w 0x5c409280dd0669 0xc6403a83a4889b 0x23604683d6874b 0x50a1e4c2550791)) (q (w 0xb9a1ebc0c9034a 0x8da072c1e701ca 0x16c204444f861e 0x102e081840a8813) (w 0xbda0f9c1f3058d 0x232163c1e303ba 0x9641c8408d8636 0x5e618c81788723))) (q (q (w 0x1146136827303ad 0x4d418880cf0261 0xa64039818b07ba 0x79c17340cf862a) (w 0x39607280aa826b 0x2e409441e7860e 0xf760408092860f 0x25c04a8055037d)) (q (w 0x6fe03d824280ab 0x1ec229c1c70311 0xa8222ac1490482 0xb2a22bc3710746) (w 0xb6c166445985ba 0x7ce0f982c288b7 0x11760cf814f0285 0x3c607480f105e9)))) (q (q (q (w 0x3e2221c11b0885 0x9c125445f815a 0x77415d4025804a 0xde41cf4027857a) (w 0xd4c1b480c683bb 0xc440648146818f 0x51e19e84190612 0xd66017834706b1)) (q (w 0x11861b6839d04f5 0x4f21d2c14d0749 0xf52231c10f0102 0x2bc15f42e385c6) (w 0x37c166446583fe 0x72416b446781b6 0x11ae05881ae88d3 0x11b6180830d025d))) (q (q (w 0x11be030805d0855 0x6220dbc19f036d 0x94c160418980ba 0xf92129c28d0556) (w 0x48e10d81230106 0xea21d6c3150759 0x95c20343a980ca 0x101e040814887cb)) (q (w 0x11c618e825d065d 0xaec15e826f03ed 0x1ec03f80f488e7 0xc7c0b4833088eb) (w 0x10ee058843a88ef 0xde61bc839f04f9 0xbf20dbc14f036d 0xbf6040801d0036))))))) (q (q (q (q (q (q (w 0x45c02b815b0135 0x75c1b080f5043e 0x7dc17082f080af 0x45e00f84468137) (w 0x7f20adc29d07a9 0x31423441fd84ee 0x3bc07982d4843f 0xd860fa81d281e7)) (q (w 0x7c60f881eb05e9 0x9121ccc0ad0731 0xe7e23a80f50392 0x4640ac81550355) (w 0xbfc19582cc82ab 0xdec0aa81730176 0xd4c0a9846706ca 0x23c00f81af0362))) (q (q (w 0x57e0af826682ab 0x45a0b9c26105fd 0xe8413e41178392 0x91412084750756) (w 0x834113822903c2 0x5060c981408357 0x46617d815f0231 0x6ac1ce81ef06d9)) (q (w 0x8a40f083ab04fa 0x11420afc20d044e 0xacc14f809108ea 0xe9a0d5c20d044e) (w 0xbf402b427d816a 0xf741d581e1037a 0x10cc0f782270452 0x15e0408149041a)))) (q (q (q (w 0x79e1a0829303cd 0x25a18fc31f0661 0x89c0d582b30016 0x79a0d5c20d0452) (w 0x2c415f41e7830a 0x5ac05b812a8657 0xc7e0b3831e86cb 0x5140cc819d01a5)) (q (w 0x9e413883928333 0xdbc19082fe833b 0x3d40eb80ed0232 0xc8a08cc353069a) (w 0x7620abc26102ae 0xb1c1bc4261864a 0xf020f8c1f104ba 0xa4c16142c78682))) (q (q (w 0xb1e16383ba8587 0x50a07bc0f70365 0x64c1b94321810e 0xb340c183348647) (w 0x6ec1cf81d68307 0x10b4113822500be 0xdee14e829f041a 0xb321cec41708ad)) (q (w 0xb6c1e3805b04fa 0xf0c1dc83bb029e 0x9941fe83c284fb 0x10cc0dd81ef08ae) (w 0x8341bd827d044a 0xe9e21883b484fb 0x60a13ec20d04fa 0x7ac1ed418385b6))))) (q (q (q (q (w 0x7ae16d847108ae 0xeae0d083d30365 0x4b409880bd023a 0xf6e1e3815100b6) (w 0x6d20f3c05b03cd 0x6041ed41b5879a 0x9f410683a7062e 0x5de0bb83d284fb)) (q (w 0x112a13ec27d0775 0x5b419a43d3803e 0x3d400e824487b7 0x2c402f8475012a) (w 0xbec0924245841a 0x9140ed81d687bb 0x834112800d0656 0x3614f829d078e))) (q (q (w 0x7aa0a0c14106dd 0x83411281bb06f6 0x5940b5837283b7 0x76e0ed83c283d7) (w 0x3ec22f820105ed 0x4540a0846705be 0x45c1cd82ff069a 0x994040820d073e)) (q (w 0xee421981ef08ae 0x6ec113805f085a 0x9f4006820d044a 0x3ee02d8220801b) (w 0x834006814d044e 0x3610683a703b6 0x18c04a82fd0041 0x45e0318244822b)))) (q (q (q (w 0xbca0a0c20d0865 0x59c0d641db865a 0x9cc08a81aa844b 0x7bc040825d0566) (w 0x3f40f841158282 0x45c0d540fd822a 0xbec1648330822f 0x1941d481270256)) (q (w 0x6940d180d283e3 0x9e412e839c8347 0x7c20d2c00d04ea 0xd5400141f182da) (w 0x46c0c08015070a 0xf0c1da814f062e 0x6da00ac3b90776 0x6ac16381b502ee))) (q (q (w 0xeec0a7801500ca 0x561dc81a50786 0x45e14f811708a1 0x16c1bc81e10451) (w 0x9741068221082e 0x5340d283c3001a 0x3400a81170772 0x6940de815e82ef)) (q (w 0x194114800d022e 0x540bb83b5041a 0xc00b834a802b 0xf4150809d0746) (w 0x3f41d980ab014e 0xed40c581e70776 0x16c031805f00ca 0x5041e081ef00ae)))))) (q (q (q (q (q (w 0x3412e826b022a 0x3600a81a50786 0x25c15e802d06c1 0x3d40ab82fe802b) (w 0xb61138127060e 0x15e0b580b70249 0x53c0ba80cd0365 0x1dc22e80c9079a)) (q (w 0x3420383b90292 0x35c08c40b78776 0x6740c381550376 0xed40478063069a) (w 0x9c40de845480c7 0x18c114822703c2 0x5340e3807b00fe 0x90420383b9076a))) (q (q (w 0x3405b8149041a 0xb3416c814680c7 0x62c09780b5017a 0x89c13583170236) (w 0x53403183c301f6 0x101c1dc820d076a 0x18e006814900ee 0xf0412d80b10029)) (q (w 0x9040e2823b0446 0x83403282290372 0x80417682f4802b 0x3b407981af015a) (w 0xd4c1cd836506e6 0xac411481e108ea 0xb40888431002a 0x1fc03d81f100ca)))) (q (q (q (w 0x9040e380630292 0x6f4006820d016e 0x18c10680650452 0x5604f83aa801b) (w 0x434022402d814e 0xb405281b303ca 0xa00ac0150342 0xc82016c0870106)) (q (w 0x1fc1a940458196 0x4dc1ec801480c7 0xc401f401582fe 0x47405e80d2807f) (w 0xfa041c131025a 0x30c16a403f8212 0xb8417140a585da 0x2b600d82d6814f))) (q (q (w 0x2de09f80ef07e1 0xc8a066c1c908a5 0x72416940ed8322 0x3f608d83a481f7) (w 0x8ca00ac1510029 0x4c4189823703a2 0x62c03983170532 0x45e0a68220822b)) (q (w 0x46618483110295 0xa041c17b0105 0xc5c0414125810e 0x4ac05c83948107) (w 0x86c1f0412f86ca 0x1c4055413180d6 0x35417b403d807a 0x34419c40dd81ba))))) (q (q (q (q (w 0x10c0d1811881a3 0x1c407280ab067a 0xcf4009844e8087 0xa2c03880e50156) (w 0xf9c01f80028027 0x10e1d980430346 0x4ba055c1eb025d 0x1ec03140e58352)) (q (w 0x49c18381a90122 0x1ee00582ce80c7 0xb9a088c111024d 0x34c20c809f0152) (w 0x100204fc1090206 0x3540d840a980d6 0x6b2084c16b0256 0x8641fd41378162))) (q (q (w 0x7620a0c299064a 0x7a401040a38146 0x5261098242828f 0x17403082fd06a5) (w 0x2540c9819106e6 0x20423180570122 0x984071414b821e 0x5560ee827e81c7)) (q (w 0x55e17581c705a5 0x57e104820503b1 0x5de17881e302a9 0x606030805d01e9) (w 0xe0c0ca8153072e 0x5de0bb82be82a7 0xaec0138213028d 0x51e1238243057a)))) (q (q (q (w 0xafc0f084490595 0xd3407a839303f6 0xeec00a83b500ba 0x1c0a3829f053a) (w 0x24404a805b05fa 0x75a0a3c3290102 0x71c15c82f103c6 0x8c168815303ee)) (q (w 0x3bc12382430426 0x8e0408445078a 0xeec1da80730029 0x57c02840158046) (w 0xf40018031008e 0xa640548141021a 0xa6c1dd83b3030a 0x560a380af002a))) (q (q (w 0x33a011c0b10295 0x69c01183b5068a 0x45200ac2b1002a 0x8f41694023829a) (w 0x8540308358819f 0x7241218091012a 0x18401040ef848e 0xaec12180910426)) (q (w 0x6140d94021804e 0xecc0a78027821a 0xeec1dc8115879a 0x50600a82bd03fe) (w 0x91c0fc801d0041 0x8615e80ef012a 0x1ee1ff80b900f5 0xa05cc0150771)))))))) (q (q (q (q (q (q (q (w 0x38401e8051008e 0xf9c01d840b02fa 0x7fc1a280b90766 0xc54194802100ee) (w 0xaf40fa81a70562 0x5041da82bb04d6 0x24411f83d28043 0xa7414f8154807b)) (q (w 0xa7414f817681df 0xf61b5803c8283 0xf4030805d073d 0xa740fb8140807b) (w 0x3da01ec0cf007a 0x3bc0f182f7030a 0xf340068329057e 0x7fc01383b2819f))) (q (q (w 0xee40a783cd019e 0x9e01080150776 0xbbc1c781eb0361 0x78c16540cf83f6) (w 0xca415f80ef03c2 0xf417680cf001a 0xa7c00a800d0652 0xed40138021053a)) (q (w 0x63c1f5817a8043 0x9e0a68163026e 0x45c1c2806d0005 0xf61dc83bb01fa) (w 0xb2c05a81b907d9 0xc5419e82d9059a 0xc0d18044819f 0x110c1a7806d017a)))) (q (q (q (w 0x53407e802d004e 0x5418a803d0772 0x4541dd40218042 0x8405780b1002a) (w 0x38a00ac3c10172 0xa2c18a828f03e6 0xeec00a834104b2 0xfac03680828043)) (q (w 0x1740308352804f 0x6a402b812701da 0xf610f814b021e 0xb5416981c9018d) (w 0x5740ac82fe80af 0xdfc1c981970426 0x6fa000c001069a 0x1840724083842a))) (q (q (w 0x174031407b80f6 0x1cc06740638226 0x8205cc2990316 0x2e41da403d807a) (w 0xed412c83ae8173 0x5401e80b9061e 0x2ac20482ca807b 0x6000835305ba)) (q (w 0x402e80630155 0x60ab80f304b2 0x6c049805b0721 0x5c03f81c905ae) (w 0x5c03d8000802f 0x5401e80f30516 0x9c00140018042 0x53407e8045005a))))) (q (q (q (q (w 0xf400083b9076a 0xba402b4001831e 0x40c02e80610096 0x58c0be812f0192) (w 0xfc09a804c804f 0x27c0018031008e 0xc5400980a90872 0x39c013403d8516)) (q (w 0x5c01e802782fa 0xe641d984630772 0x32c0218118807b 0x4c054802d0006) (w 0x5c013828b062a 0xee41cc83b3007a 0x4010801508c6 0x96410583b28027))) (q (q (w 0xa2c1e2829b0732 0xee401183b4802f 0x540008013002e 0xc1412440018042) (w 0x95c0e682488027 0xc0400940158552 0x95c15582c28027 0x1c04840178682)) (q (w 0x104c1b74007812a 0x6420a402181ae 0x8e2168091012e 0xb5a013c26f03ad) (w 0x7c04a801b003a 0x760f184608037 0x3fa00fc2910881 0x10a4169402d815e)))) (q (q (q (w 0x9bc210403d85aa 0x2941f88396807f 0xaa4014404388c6 0xa61528028808b) (w 0x1092025c05d0695 0x9dc15f404d81e6 0x66409080d280af 0xa5c14281d880c7)) (q (w 0x1fe0dc838680f7 0x8ba04fc45b0785 0x2d404f83150532 0x9541de807f042e) (w 0x3640d8407f877a 0x404f40a981be 0x1fc1de80b5077e 0x27e05a82cc80ff))) (q (q (w 0x932055c0b70279 0x78423040b7854a 0x2f605881b08173 0x12a027c047009d) (w 0x1841f1404b80c2 0xf4c12340c787fe 0x1a403780028197 0xa610e802880df)) (q (w 0x107a067c28d086d 0xa0c134401f803e 0x7dc02b40a18142 0x11cc14f829d03ae) (w 0x34e1b6833680af 0xcba067c259019d 0x36613b82b903be 0x60a00fc257003d)))))) (q (q (q (q (q (w 0x1e421540df84ea 0xa402281d881c7 0x1c40358002808b 0x1c6038830a81cb) (w 0x282073c43f0005 0xc3402c40a1854e 0x214035809d0712 0xc04211807a80b3)) (q (w 0x1640018071086e 0x16612a82170112 0x1840ca8169072d 0x3641c780cd0702) (w 0x91c17c8213038e 0x30c23182430106 0x1ee0878081027e 0x63204ec1690665))) (q (q (w 0x106c0114085810a 0xefc00683bc8047 0x46008800281b3 0xdd2076c0610311) (w 0xa740a440ef82de 0x3de0c8822481e7 0xed207ec10b0471 0x66c0b0410b82fe)) (q (w 0x8aa089c17f023a 0x1cc1da41158592 0x45e0b6840280e7 0x6c421780d507b9) (w 0xed2054c16b0152 0x3041da41198266 0x47609683b48183 0xed2034c0690769)))) (q (q (q (w 0x1d41da406d80da 0x48618b83b480eb 0xed2093c3190769 0x2fc1da412d82a2) (w 0x4be0a683b4817f 0xed208dc11b0769 0x5e41da411f823e 0x4d61e483b48267)) (q (w 0xed209bc46d0769 0x37c1da406f80de 0x44e08983b481bf 0x4f60de83ef060d) (w 0x94a077c16701dd 0x10dc073413f840e 0x762035c06b04ae 0x70c00180a3054a))) (q (q (w 0x11400a83030462 0x85c03582330602 0x76200ac257027e 0x541448281010a) (w 0x74c0128010808b 0x70c0734011845a 0xaa40098011046a 0x95c0ec8203083e)) (q (w 0x541448281042e 0x3bc07c4011808a 0x560b281108027 0x4f2012c3270225) (w 0x41de404580ce 0x1ae1df8067801a 0xc7405c4017802e 0x28e13a83f8810b))))) (q (q (q (q (w 0x2e603c807d068d 0xaa073c10b0239 0x46c046402b808e 0x2361e883c2808f) (w 0x50c0d980c902e9 0x3260a7808b033e 0x4a2077c34d0041 0x24e03080930012)) (q (w 0x1ce096807301cd 0x11a073c1690221 0x4240714047825e 0x3e612f817281c7) (w 0x144020804903b1 0x80c1f24041809e 0x6c0e5844a8093 0x10b402f80ee809f))) (q (q (w 0x1162028c04d0036 0x16c05140ef8376 0x44e13b82948223 0x28e13a81150145) (w 0x43c09d80e30869 0x31c1cb81650162 0x22c03140c78162 0xaa031c1070202)) (q (w 0xab40ec402b8062 0xa1c10182c08063 0xc2405040e38556 0x124050c21d016e) (w 0xc6c03180c88093 0xa4c0714063829e 0x103410140b784ae 0x38e21e81d88193)))) (q (q (q (w 0x386081817d01c1 0x40609182510005 0xd601c80350005 0xae00180870055) (w 0x9dc15980830199 0xdbc1ef80fc8073 0x21e087809d089a 0x3f60b883f70809)) (q (w 0x272081c1310005 0x11ba00ec477003a 0x36c1e74107821e 0x7dc17b40db872e) (w 0x24400c8096822b 0x4a614c83ac8033 0x38a098c3bf077a 0x88c09880e5050e))) (q (q (w 0xbd2071c1c104aa 0x7dc1758427005a 0x10ac208820f0422 0xcec08780a501de) (w 0x11407a806501b6 0x1e402280b906ee 0xcec06d80ab00fa 0x38c08783bd00ca)) (q (w 0xeec03183b8805b 0xb603383bf005a 0x31c02d80650261 0x109c02740458476) (w 0xdcc1b7838d06ce 0x5605880150212 0x954038824f0205 0x52027c315042e))))))) (q (q (q (q (q (q (w 0x13c1de8065009a 0x2c411d80450772 0x5940834015805a 0xb6087813b02d6) (w 0xfa406a8191020d 0x31c01681b1035a 0xb6087813b0162 0x12200ac01500d5)) (q (w 0xef2022c2570116 0x1ac024c3c10022 0x36405b83c0809f 0x5600a804f0446) (w 0xf0a027c14f0201 0xcc0204015802a 0x414019c0370006 0xabc018403782be))) (q (q (w 0xec0af80528063 0xfcc0ec83b3021a 0x16414d82af055a 0xfd201dc3bb077e) (w 0xec1de80650146 0xeec03183be8077 0xee00a803b0772 0x3ac06882db08ed)) (q (w 0x10ec05e80a9005a 0x5401d816d0162 0x9dc076833e8077 0x1ec043829f0566) (w 0x314087809301e6 0x10604083490186 0xb5415d80e903b5 0xdd422582ed047e)))) (q (q (q (w 0x11d4004812b02e2 0x24404b801906d6 0x9a004c0e700ae 0x20c04c401984ee) (w 0xa74109831d04ce 0x9c0538114804f 0xd7c1bb80ff0032 0x9e1ba837306a2)) (q (w 0xadc029c0f105a9 0xad4029405985da 0x13c1dc405385da 0xec4091802a80b7) (w 0x714002805b076e 0x14c04180cb069a 0xef41c7839306d2 0x3ec0578157001a))) (q (q (w 0xc741fe400585da 0x2bc0138059000a 0x104004815701ce 0xb840fd82f0800b) (w 0x55c01382ed000a 0x10400480af01ce 0x5407e80150076 0x2540e480ac800b)) (q (w 0x18402b84750302 0xacc01c82468013 0x26c066402b81e6 0x18407d82d30302) (w 0x2404780f300ba 0x29c0b883348073 0x27401c82ed004e 0x2bc04780f30056))))) (q (q (q (q (w 0x5400280610012 0xaf2002c03b02ae 0x252004c29f03da 0x3340c08475015a) (w 0x18413b826f0032 0x274058800900ba 0xb407580d101ce 0x2c421d80bd0152)) (q (w 0x5401d800502da 0x2602483be800b 0x1dc12580a1003d 0xee4087833b0156) (w 0xefc03182570556 0x3f41dd80090782 0x9e067804e803f 0x5400f80650011))) (q (q (w 0x3f4021401f800a 0x9ec0ea801c8057 0x6041be83a1032a 0x3e401580650096) (w 0xd2406280c3010e 0x43c23180810126 0xee401383ba803b 0x7400683bd0782)) (q (w 0x760028015003e 0xb6c207808507b5 0x5b400683d102ae 0x7e00a801d000a) (w 0x19400f80050011 0x4600883be8013 0xcec13580450771 0x441de83bf022e)))) (q (q (q (w 0x5b400f80090782 0x1600a8005003a 0x1ca004c15f0065 0x140124011800a) (w 0x1408f8287006e 0x760028118802b 0x47200fc0050181 0x140364025800a)) (q (w 0xae0028074804f 0x482016c0050175 0x140934033800a 0xe6002811a806f) (w 0x42a01dc005023d 0x140994041800a 0x11600281348087 0x37a024c005026d))) (q (q (w 0x14034404b800a 0x14e002806e809f 0x2fa02bc0050259 0x140974059800a) (w 0x16002804680b7 0xa023c0b70785 0xc402282550112 0x9e09481c1004e)) (q (w 0xdc01580590039 0xae1398294803b 0x2601d82870011 0x514001801f0345) (w 0xc6c01c808b0076 0x92002c00500b6 0xe029800300b2 0x48c092805b07ad)))))) (q (q (q (q (w 0x16c01c801d0086 0xd441b1802c803b 0xf0c01383be803f 0x9c00083c2804f) (w 0x10b402f834a8003 0x9e1b8826d0046 0xecc13580e10011 0x2601983f30576)) (q (w 0xafc09c82ef08d5 0x994131841d05fe 0xb5c1a280090546 0xe2c1d1803d0396) (w 0xac00d8427004e 0xee40d383c10162 0xef400680d9008e 0x34a000c0010786))) (q (q (w 0x44c01f80550016 0x6c11182db07a2 0x8a004c0b1084e 0x2e058827500a2) (w 0x400580090779 0xd0c06482c48013 0xca40d383bf04ae 0x2600483c10002)) (q (w 0xf52005c4270795 0x4e13780190026 0x4c15d80d702b5 0x3dc026842703fa) (w 0x6401040138166 0x4c017835d06b6 0x109c0268095000e 0x1e10f80810162)))) (q (q (q (w 0xcd418e82e508c1 0x7c0b7835701ba 0x29400782db063e 0xb6c1e882cd02ae) (w 0x41dc8007001a 0x1e00e80018012 0xef40068005077d 0x42000c001000e)) (q (w 0xef400083bb00fe 0x2bc00583f2800b 0x9cc13680150766 0x41dd83c3001a) (w 0x119400a83b2800f 0x41dd83c3000e 0xb6c088804a800f 0x1400683bf000e))) (q (q (w 0x1e00083bb00ae 0x74c02480290405 0x23416681b9016a 0x15c01a8003039e) (w 0x95c00b83c305b6 0xe00083bb0082 0xc027809f0049 0xf0c16d80570082)) (w 0x36400083bb002e 0x1c1e080050446 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2716268 : (runProg 5 (evenMask 217) (s2716268,get4 s2716268 0) p2716268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h20 h28 h33 h44 h58 h59 h63 h64 h78 h79 h80 h100 h116 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u84 := (R (R (R Z4033 u20 20) u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u50 := (R (R (R Z4147 u63 63) u114 114) u127 127)
  have u51 := (R (R (R Z4153 u63 63) u115 115) u127 127)
  have u56 := (R (R (R Z4164 u63 63) u120 120) u127 127)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2716268 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z2033 u36 36),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z522 12),Z2356,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u84 Z1213 84),(R u121 Z2930 121),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1539,Z3611,Z1539,Z1539⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z2109 121),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z2406 u15 15) u63 63),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u121 Z1274 121),(R u57 Z3124 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u79 Z1587 79),Z3749,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z926,(R Z2483 u80 80),Z926,Z926⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z3306,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1749 100),(R (R Z4140 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u12 Z473 12),(R u37 Z2284 37),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u85 Z1106 85),(R u56 Z2767 56),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1496,Z3449,Z1496,Z1496⟩,(R u37 Z1910 37)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u100 Z2050 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z556 79),Z2366,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1220 84),(R u121 Z2935 121),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1544,Z3641,Z1544,Z1544⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u78 Z721 78) u80 80),Z2413,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3158,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1609,Z3854,Z1609,Z1609⟩⟩,⟨⟨Z333,Z2217,Z333,Z333⟩,⟨(R u84 Z967 84),(R u50 Z2560 50),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1392,Z3318,Z1392,Z1392⟩,(R u51 Z1785 51)⟩,⟨⟨(R u78 Z491 78),Z2325,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u21 Z1130 21),Z2806,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1507,Z3505,Z1507,Z1507⟩,(R u37 Z1959 37)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z2074 57),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u78 Z2370 78),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1242 57),(R u121 Z2941 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1554,Z3663,Z1554,Z1554⟩⟩,⟨⟨(R u84 Z173 84),Z2165,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u12 Z796 12),Z2435,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨Z1337,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1337,Z1337⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3903,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R Z404 u80 80),Z2221,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u51 Z2613 51),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u84 Z1431 84),Z3323,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u116 (R u100 Z1858 100) 116)⟩,⟨⟨(R u78 Z503 78),Z2335,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u21 Z1142 21),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1518,Z3522,Z1518,Z1518⟩,(R u37 Z1972 37)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u121 Z2096 121),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z2374 78),(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R Z1256 u17 17),(R u121 Z2982 121),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1580,Z3670,Z1580,Z1580⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z2169,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u50 Z903 50),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1352,Z3207,Z1352,Z1352⟩,⟨Z1712,(R (R Z4064 u63 63) u127 127),Z1712,Z1712⟩⟩,⟨⟨Z455,(R u100 Z2260 100),Z455,Z455⟩,⟨(R u21 Z1080 21),Z2753,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u21 Z1458 21),Z3351,(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨(R u12 Z515 12),Z2346,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1196,(R u57 Z2924 57),Z1196,Z1196⟩,⟨(R u78 Z1532 78),Z3560,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2020⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u100 Z2042 100),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z550 79),(R u78 Z2359 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1214 84),(R u121 Z2931 121),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u78 Z1540 78),Z3612,(R u78 Z1540 78),(R u78 Z1540 78)⟩⟩,⟨⟨(R u1 Z104 1),Z2117,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u78 Z651 78),(R (R Z2408 u15 15) u63 63),(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u121 Z1277 121),(R (R Z3129 u53 53) u63 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u79 Z1591 79),Z3752,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u51 Z954 51),(R Z2484 u80 80),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1388,(R (R (R Z3312 u120 120) u124 124) u127 127),Z1388,Z1388⟩,⟨(R u100 Z1753 100),(R (R Z4167 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R u12 Z474 12),(R u37 Z2287 37),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u85 Z1111 85),(R u56 Z2768 56),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1500,Z3488,Z1500,Z1500⟩,(R u37 Z1913 37)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u100 Z2055 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z557 79),Z2367,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1222,(R u121 Z2937 121),Z1222,Z1222⟩,⟨(R u78 Z1545 78),Z3644,(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨Z139,(R (R (R Z2143 u44 44) u58 58) u170 170),Z139,Z139⟩,⟨(R (R u78 Z723 78) u80 80),(R u79 Z2415 79),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3167,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3866,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u79 Z334 79),Z2218,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u84 Z970 84),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1393,Z3319,Z1393,Z1393⟩,(R (R Z1787 u33 33) u36 36)⟩,⟨⟨(R u78 Z492 78),Z2329,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u21 Z1131 21),(R u56 (R u51 Z2812 51) 56),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1511,Z3506,Z1511,Z1511⟩,(R u37 Z1960 37)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z2076 57),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u78 Z2371 78),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1245 57),(R u121 Z2944 121),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1558,Z3665,Z1558,Z1558⟩⟩,⟨⟨(R u100 Z174 100),Z2166,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z797,Z2439,Z797,Z797⟩,⟨Z1338,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1338,Z1338⟩,⟨(R Z1653 u80 80),(R (R Z3917 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩⟩,⟨⟨(R Z405 u80 80),Z2250,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),Z3325,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u100 Z1866 100)⟩,⟨⟨(R u78 Z504 78),Z2340,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u21 Z1144 21),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R Z1525 u14 14),Z3524,(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u101 Z1986 101)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u121 Z2100 121),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z2382,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u121 Z1265 121),(R u121 Z3041 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u79 Z1582 79),Z3696,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z2170,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3208,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u50 Z1729 50),(R (R Z4078 u63 63) u127 127),(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩,⟨⟨Z459,(R (R Z2272 u76 76) u124 124),Z459,Z459⟩,⟨(R u21 Z1081 21),(R u56 (R u50 Z2764 50) 56),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u21 Z1461 21),Z3353,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u37 Z1906 37)⟩,⟨⟨(R u12 Z516 12),(R Z2351 u14 14),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u56 Z1197 56),(R u57 Z2925 57),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1533,Z3603,Z1533,Z1533⟩,(R u56 Z2025 56)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u100 Z2044 100),Z35,Z35⟩,⟨(R u79 Z551 79),(R u78 Z2362 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1216,(R u121 Z2933 121),Z1216,Z1216⟩,⟨(R u78 Z1542 78),Z3613,(R u78 Z1542 78),(R u78 Z1542 78)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u78 Z718 78) u80 80),Z2409,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z3137 121),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1596 79),Z3756,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u51 Z956 51),(R Z2486 u80 80),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1390,(R (R (R Z3315 u120 120) u124 124) u127 127),Z1390,Z1390⟩,Z1765⟩,⟨⟨(R u12 Z475 12),(R u37 Z2290 37),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u85 Z1112 85),(R u50 Z2770 50),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1501,Z3495,Z1501,Z1501⟩,(R u101 Z1940 101)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z2067 57),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z558,(R u78 Z2368 78),Z558,Z558⟩,⟨(R u84 Z1225 84),(R u121 Z2938 121),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u78 Z1546 78),Z3649,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨Z141,Z2161,Z141,Z141⟩,⟨(R u12 Z794 12),(R u79 Z2421 79),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨Z1335,Z3178,Z1335,Z1335⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3868,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R Z400 u80 80),Z2219,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u116 (R u84 Z1022 84) 116),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨(R u84 Z1422 84),Z3321,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u100 Z1796 100)⟩,⟨⟨Z495,Z2330,Z495,Z495⟩,⟨(R u21 Z1133 21),(R u56 (R u51 Z2813 51) 56),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1513,Z3517,Z1513,Z1513⟩,(R u37 Z1961 37)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z2080 57),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2372,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1248 57),(R u121 Z2978 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1577 u15 15) u63 63),Z3666,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z2167,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z883,Z2444,Z883,Z883⟩,⟨Z1339,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1339,Z1339⟩,⟨(R Z1655 u80 80),(R (R Z4049 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩⟩,⟨⟨(R u1 Z408 1),(R u100 Z2251 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1077 21),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u21 Z1452 21),Z3327,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u37 Z1873 37)⟩,⟨⟨Z505,Z2341,Z505,Z505⟩,⟨Z1180,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z1180,Z1180⟩,⟨(R u78 Z1529 78),Z3525,(R u78 Z1529 78),(R u78 Z1529 78)⟩,Z2011⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u121 Z2102 121),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2383,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u121 Z1268 121),(R u57 Z3111 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1584,Z3742,Z1584,Z1584⟩⟩,⟨⟨(R u78 Z284 78),Z2181,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u84 Z920 84),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z3209,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u50 Z1732 50),(R (R Z4123 u63 63) u127 127),(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩,⟨⟨(R u12 Z462 12),(R u37 Z2278 37),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u21 Z1083 21),(R u56 (R u50 Z2765 50) 56),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u21 Z1462 21),Z3359,(R u21 Z1462 21),(R u21 Z1462 21)⟩,(R u37 Z1907 37)⟩,⟨⟨(R u12 Z520 12),(R Z2353 u14 14),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u56 Z1202 56),(R u57 Z2928 57),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u78 Z1536 78),Z3608,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u100 Z2048 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z555 79),(R u78 Z2365 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1219 84),(R u121 Z2934 121),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u78 Z1543 78),Z3632,(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u78 Z720 78) u80 80),(R u79 Z2412 79),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z3138 121),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1606,Z3823,Z1606,Z1606⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z957 u17 17) u20 20),(R Z2487 u80 80),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1391,Z3317,Z1391,Z1391⟩,(R u51 Z1782 51)⟩,⟨⟨Z479,(R Z2299 u173 173),Z479,Z479⟩,⟨Z1129,(R (R (R Z2802 u114 114) u117 117) u120 120),Z1129,Z1129⟩,⟨Z1504,Z3501,Z1504,Z1504⟩,(R u101 Z1941 101)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z2070 57),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u12 Z566 12),Z2369,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u57 Z1239 57),(R u121 Z2940 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1553,Z3661,Z1553,Z1553⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z2164,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u12 Z795 12),(R u79 Z2426 79),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨Z1336,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1336,Z1336⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3872,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R Z403 u80 80),Z2220,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u116 (R u84 Z1030 84) 116),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨(R u84 Z1425 84),Z3322,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u100 Z1800 100)⟩,⟨⟨(R u78 Z502 78),Z2332,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u21 Z1140 21),(R u56 Z2869 56),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1515,Z3521,Z1515,Z1515⟩,(R u37 Z1969 37)⟩⟩,⟨⟨⟨Z88,(R u121 Z2093 121),Z88,Z88⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u78 Z2373 78),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1251 57),(R u121 Z2979 121),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z1579 u15 15) u63 63),Z3668,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩⟩,⟨⟨(R u100 Z180 100),Z2168,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u50 Z901 50),Z2450,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1340,Z3205,Z1340,Z1340⟩,⟨(R Z1657 u80 80),Z4050,(R Z1657 u80 80),(R Z1657 u80 80)⟩⟩,⟨⟨(R Z429 u137 137),(R u100 Z2254 100),(R Z429 u137 137),(R Z429 u137 137)⟩,⟨(R u21 Z1078 21),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u21 Z1456 21),Z3328,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨⟨Z512,Z2343,Z512,Z512⟩,⟨Z1182,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z1182,Z1182⟩,⟨Z1530,Z3545,Z1530,Z1530⟩,(R u56 Z2019 56)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u121 Z2106 121),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2387,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u121 Z1271 121),(R u57 Z3112 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u79 Z1585 79),Z3746,(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨(R u78 Z287 78),Z2188,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z923 84),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z3210,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R (R Z1734 u33 33) u36 36),(R (R Z4132 u63 63) u127 127),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨(R u12 Z463 12),(R u37 Z2281 37),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u21 Z1085 21),(R u56 (R u50 Z2766 50) 56),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u21 Z1464 21),Z3447,(R u21 Z1464 21),(R u21 Z1464 21)⟩,(R u37 Z1908 37)⟩,⟨⟨(R u12 Z521 12),(R Z2354 u14 14),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1203 u20 20),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u78 Z1538 78),Z3610,(R u78 Z1538 78),(R u78 Z1538 78)⟩,(R u56 Z2031 56)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2716268 ok2716268)
