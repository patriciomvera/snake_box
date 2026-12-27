import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2742139 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139653412798566) (lf 286725) (lf 286725)) (lf 1925295) (lf 132506252353743) (lf 8523833435)) (node (lf 42333143965709) (lf 33538661834789) (lf 6510338139) (lf 3309863)) (node (lf 1476558856) (lf 103915996946589) (lf 60480052314150) (lf 3211631)) (node (lf 95119098552453) (lf 15637995657) (lf 110621361578709332567638062) (lf 11274838056))) (node (node (lf 1409359877) (lf 15906218125) (lf 14698602707) (lf 68727664771132)) (node (lf 44533509398537) (lf 12819259543) (lf 140202833862871) (lf 3227955)) (node (lf 846764701413179532) (lf 12819243169) (lf 16175145189) (lf 125353990062096)) (node (lf 10846892702916925472774) (lf 1794253) (lf 62129856946257) (lf 126455917625396))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 1108007568553951430) (lf 1148555360443678910)) (node (lf 12013723795) (lf 4228358203) (lf 15101313232) (lf 3342661)) (node (lf 6509830173) (lf 1630403) (lf 62129722662989) (lf 10469859356)) (node (lf 26940786663433) (lf 3984911095072614285324) (lf 1007715) (lf 1597547))) (node (node (lf 11208417415) (lf 16174686381) (lf 16846119067) (lf 3211529)) (node (lf 810733704834072708) (lf 68723570810909) (lf 55531914428452) (lf 3342673)) (node (lf 811043) (lf 56630687883271) (lf 139104127590605) (lf 15033720928)) (node (lf 385069) (lf 14966989007) (lf 1728691) (lf 126458870415456)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449643) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 132506252353741) (lf 16980598971)) (node (lf 918828891648401540) (lf 32988906012692) (lf 69825498701903) (lf 3244331)) (node (lf 10404369013426366930962) (lf 1564735) (lf 9076870068535266394310) (lf 3252619)) (node (lf 125905424130181) (lf 1044949476048404616) (lf 132507192058031) (lf 125355600674856))) (node (node (lf 2483200005) (lf 3288719375) (lf 1720516) (lf 16980590780)) (node (lf 7674638247921714299016) (lf 855785096216887446) (lf 1008928926708973774) (lf 3277117)) (node (lf 6375612439) (lf 12416589985) (lf 9150666052579048063144) (lf 138548129792016)) (node (lf 127005338443943) (lf 1925327) (lf 62129789829200) (lf 138550545711156))) (node (node (lf 4764803079) (lf 26941055115281) (lf 1108007568553853078) (lf 9408965512754617893054)) (node (lf 1946329107) (lf 12819341499) (lf 123709957996704) (lf 3293511)) (node (lf 2214830097) (lf 55530505150469) (lf 68726792429645) (lf 139648446742556)) (node (lf 26391030841352) (lf 13758931085) (lf 811059) (lf 16913031292))) (node (node (lf 1140924423) (lf 16174686353) (lf 68725718605853) (lf 3244303)) (node (lf 188423) (lf 12685107381) (lf 130307497435301) (lf 3178845)) (node (lf 1859747) (lf 14430101703) (lf 9298240007368015970476) (lf 15436374118)) (node (lf 385059) (lf 16040845519) (lf 17114783975) (lf 138553498501216)))) (node (node (node (node (lf 1597573) (lf 138554572243056) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 132506252353681) (lf 9372081034554964132026)) (node (lf 9961593105863934074886) (lf 103915996881045) (lf 6376087639) (lf 3178801)) (node (lf 1286173) (lf 1564859) (lf 9076870068535266164902) (lf 9663963152)) (node (lf 6641602578041397330052) (lf 647245) (lf 140203773452463) (lf 131952670539816))) (node (node (lf 11074084997) (lf 7449600047) (lf 1605780) (lf 69827243663423)) (node (lf 5570207763) (lf 1107989974287171734) (lf 53332690051153) (lf 3244351)) (node (lf 6375858199) (lf 104466222547104) (lf 876643) (lf 92369446043676)) (node (lf 11745419399) (lf 1679437) (lf 132507192107217) (lf 15033172035))) (node (node (lf 4764917767) (lf 11216124826914795126800) (lf 6241869907) (lf 3227907)) (node (lf 3556941829) (lf 16845856923) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 123705863938193) (lf 13758931077) (lf 110016824881924623630434348) (lf 12080930868)) (node (lf 128104984289445) (lf 5436465223) (lf 2023651) (lf 125358687682646))) (node (node (lf 2751602697) (lf 3557187603) (lf 68725718491165) (lf 3277077)) (node (lf 14429642887) (lf 139100906021045) (lf 1062975421309026468) (lf 3318163)) (node (lf 29139809902597) (lf 14430036103) (lf 62129856897103) (lf 1925283)) (node (lf 876603) (lf 62128917192781) (lf 2023655) (lf 15772450916)))) (node (node (node (lf 1335443) (lf 12684992677) (lf 12470404365078690807826) (lf 68727731888189)) (node (lf 113261375774854) (lf 846776247694688404) (lf 8523604047) (lf 3309873)) (node (lf 88521223397525) (lf 17114325167) (lf 128108608659625) (lf 9664225296)) (node (lf 8412526040113556504708) (lf 876635) (lf 8855513644349823500462) (lf 13087703092))) (node (node (lf 11074183301) (lf 12819226791) (lf 47834259308566) (lf 69827176415294)) (node (lf 10403094675) (lf 1515689) (lf 53332622934048) (lf 3195205)) (node (lf 423372451980984334) (lf 581699) (lf 1925347) (lf 117658213859356)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 8892402629997261095088) (lf 15435874371))) (node (node (lf 11208302727) (lf 16174686383) (lf 4501428942933745877018) (lf 3293443)) (node (lf 99516339626117) (lf 68723570860085) (lf 59930162520101) (lf 3178833)) (node (lf 1335331) (lf 15369609413) (lf 132507057823917) (lf 1597603)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 2056403) (lf 131955757547606))) (node (node (lf 9731907717) (lf 12148170899) (lf 12839492374438441746460) (lf 3309861)) (node (lf 2214780937) (lf 16980091061) (lf 60480052543558) (lf 3244397)) (node (lf 55528894275589) (lf 8486466157489704943750) (lf 62129856700463) (lf 16912769148)) (node (lf 1532077) (lf 12396716465226540220432) (lf 2056315) (lf 15435915366))))) (node (node (node (node (node (lf 155655) (lf 16107044971) (lf 155655) (lf 155655)) (lf 1053944579064430754) (lf 132505178595473) (lf 8523833403)) (node (lf 9887797121271134789636) (lf 33538661834773) (lf 53332690001999) (lf 3326247)) (node (lf 2147663880) (lf 139100905971885) (lf 131407277777063) (lf 3285391)) (node (lf 125905692598437) (lf 14027366537) (lf 110621361574202983892762670) (lf 13087604776))) (node (node (lf 2483101701) (lf 1433647) (lf 14430134419) (lf 68726725247036)) (node (lf 44533509529617) (lf 12819161239) (lf 140202833862863) (lf 3309875)) (node (lf 4228128795) (lf 12685090993) (lf 132506789388457) (lf 126453501706256)) (node (lf 10847144907794660253730) (lf 1925325) (lf 62129856946225) (lf 12080472116))) (node (node (lf 1006706695) (lf 1450033) (lf 999917328870719638) (lf 1148555360443547838)) (node (lf 14161207443) (lf 8254890043) (lf 123709957996704) (lf 3162439)) (node (lf 270353) (lf 1728707) (lf 62129722662957) (lf 15771861020)) (node (lf 26940786647049) (lf 14027432133) (lf 1007699) (lf 16107044931))) (node (node (lf 13355901063) (lf 11879653521) (lf 1126021967331868826) (lf 3260685)) (node (lf 1237015) (lf 68723570745373) (lf 59380406452260) (lf 3162451)) (node (lf 1351843) (lf 12027736550504854511682) (lf 139104127590573) (lf 15301640227)) (node (lf 368675) (lf 16040730831) (lf 1126035161941164210) (lf 15033262176)))) (node (node (node (node (lf 1106053) (lf 16913358972) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 16175079633) (lf 17114816731)) (node (lf 918828892453707908) (lf 29140413874196) (lf 6510338127) (lf 3260715)) (node (lf 120407060603027) (lf 8523341883) (lf 9076870068535266394278) (lf 3187075)) (node (lf 99517413499013) (lf 127556637982856) (lf 140203907735759) (lf 126455112319016))) (node (node (lf 4630683653) (lf 7449485359) (lf 1720468) (lf 139105000063164)) (node (lf 7674638256168252833928) (lf 1107989974287270054) (lf 1144037465621479630) (lf 3309885)) (node (lf 6375612431) (lf 855787295642878112) (lf 1925227) (lf 139647641436176)) (node (lf 11342766215) (lf 1794243) (lf 62129789829168) (lf 139650057355316))) (node (node (lf 1543626759) (lf 62125695672361) (lf 9076798001593970114710) (lf 3162371)) (node (lf 3556941843) (lf 12685107355) (lf 15101198496) (lf 3342663)) (node (lf 6509830173) (lf 1459208065340948484) (lf 68726792429613) (lf 11274616867)) (node (lf 26391030824968) (lf 15906480269) (lf 679987) (lf 17046683715))) (node (node (lf 2751537159) (lf 8855234388183685070992) (lf 68725987057741) (lf 3260687)) (node (lf 712727) (lf 12685107357) (lf 1062977070778040516) (lf 3277149)) (node (lf 1351717) (lf 15503843527) (lf 9298226494919463764140) (lf 876579)) (node (lf 483375) (lf 1712209) (lf 17114783959) (lf 139653010145376)))) (node (node (node (node (lf 1204359) (lf 139654083887216) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 1728595) (lf 2072701)) (node (lf 113809185431687) (lf 846777897163571364) (lf 8523604059) (lf 3211569)) (node (lf 51131384602653) (lf 17114325179) (lf 9076870067985174806694) (lf 10939924496)) (node (lf 8412526040113757855906) (lf 745549) (lf 140203773255855) (lf 138549740404776))) (node (node (lf 13221568645) (lf 11879702695) (lf 1761367) (lf 69826438225983)) (node (lf 5570224147) (lf 1107989973884518550) (lf 53332690051105) (lf 3277119)) (node (lf 279240770828025870) (lf 104465954111648) (lf 1007723) (lf 98966515908636)) (node (lf 15503581351) (lf 5436448837) (lf 132507192107185) (lf 15033983072))) (node (node (lf 4765048839) (lf 11879702697) (lf 8255152219) (lf 3252619)) (node (lf 10182836931262867980292) (lf 9224227824150620029082) (lf 15504023779) (lf 3260747)) (node (lf 15100813469) (lf 1876165) (lf 110016824868412175078228012) (lf 548899)) (node (lf 101716168319113) (lf 6376005711) (lf 2023635) (lf 126458199326806))) (node (node (lf 9740061023700435124228) (lf 11289668610479358230546) (lf 12839366271999406604316) (lf 3277083)) (node (lf 117657878806662) (lf 139100906021021) (lf 1062977070777794724) (lf 3228003)) (node (lf 55528894308389) (lf 15503777927) (lf 62129856897071) (lf 16107044899)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 2023639) (lf 131956697071716)))) (node (node (node (lf 1597587) (lf 11611185293) (lf 1761491) (lf 68726792364093)) (node (lf 1187857) (lf 846777897163456660) (lf 123710025195735) (lf 3326257)) (node (lf 6936696433977169445004) (lf 17114325167) (lf 16175145191) (lf 13087408144)) (node (lf 1368103) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 117659824472116))) (node (node (lf 13221666949) (lf 11745419407) (lf 51682885550102) (lf 69826371108926)) (node (lf 12013707411) (lf 2039993) (lf 53332622835744) (lf 3227973)) (node (lf 423372451980951566) (lf 680003) (lf 2056427) (lf 123155772080156)) (node (lf 1384489) (lf 7315497029) (lf 1085498367919390896) (lf 15436636262))) (node (node (lf 13355786375) (lf 11879686313) (lf 14967070931) (lf 3326211)) (node (lf 10537312389) (lf 68723570860061) (lf 59930162274341) (lf 3211601)) (node (lf 303139) (lf 15369543813) (lf 139104396091597) (lf 14362001443)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 2056371) (lf 138552827412566))) (node (node (lf 11342520453) (lf 1532083) (lf 1826911) (lf 3326245)) (node (lf 2214764553) (lf 12684992669) (lf 60480052543526) (lf 3309933)) (node (lf 88253503491431971867082756) (lf 15637995717) (lf 69826438291535) (lf 17046683683)) (node (lf 1925293) (lf 15101206735) (lf 8523849851) (lf 15772467302))))) (node (node (node (node (node (lf 286727) (lf 16108052592) (lf 286727) (lf 286727)) (lf 1417261) (lf 15101206733) (lf 17114833147)) (node (lf 86321394720901) (lf 33538661720085) (lf 69825498701911) (lf 3162411)) (node (lf 2147647496) (lf 139100905971869) (lf 128108608413863) (lf 3309935)) (node (lf 99517145063557) (lf 127557309087940) (lf 140203907735783) (lf 117659019165736))) (node (node (lf 4630585349) (lf 3288719399) (lf 14698569875) (lf 16980590828)) (node (lf 2951623176328392572936) (lf 16577454231) (lf 140202699612375) (lf 3178813)) (node (lf 6375612443) (lf 12685090977) (lf 15638241449) (lf 15771762704)) (node (lf 10847144907794593103878) (lf 1695939) (lf 62129856716849) (lf 15772057652))) (node (node (lf 1543577607) (lf 26941189333009) (lf 1108007568553951382) (lf 1148555359906676926)) (node (lf 7748434236364146507923) (lf 4228341811) (lf 15101313184) (lf 3211591)) (node (lf 794657) (lf 1859779) (lf 68727060930637) (lf 131951865233436)) (node (lf 26391030841380) (lf 15906513101) (lf 1007667) (lf 16107724912))) (node (node (lf 13356032135) (lf 16174686377) (lf 68725987057755) (lf 3162383)) (node (lf 188435) (lf 11658617006051033448476) (lf 130307766132901) (lf 3195219)) (node (lf 1368227) (lf 12027664488512300269574) (lf 130307497500845) (lf 15302156388)) (node (lf 483373) (lf 14966972615) (lf 16712130775) (lf 15772418144)))) (node (node (node (node (lf 1204357) (lf 17046683755) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 15101206673) (lf 17114816699)) (node (lf 1140973575) (lf 32988905898004) (lf 8523620447) (lf 3309867)) (node (lf 102265051635858) (lf 8523341871) (lf 8781695141208057757862) (lf 3219847)) (node (lf 125906229502117) (lf 127557309087880) (lf 140203907735727) (lf 11275165736))) (node (node (lf 4630814725) (lf 4228243495) (lf 14094467220) (lf 16980476092)) (node (lf 1543675923) (lf 1107989974287270038) (lf 1144036915530088654) (lf 3326269)) (node (lf 6375858209) (lf 104466222612656) (lf 893035) (lf 10469269532)) (node (lf 15503532199) (lf 1925339) (lf 62129789599792) (lf 14362001475))) (node (node (lf 4764852231) (lf 62125695639569) (lf 1794139) (lf 3187075)) (node (lf 1946329093) (lf 16845873339) (lf 1859683) (lf 3162443)) (node (lf 6509830161) (lf 1679557) (lf 68726792233005) (lf 11275624488)) (node (lf 128104447402149) (lf 1062963875027648652) (lf 67076786634802) (lf 17047249022))) (node (node (lf 1140924421) (lf 1466419) (lf 53332555702301) (lf 3178773)) (node (lf 5838659591) (lf 16980091067) (lf 1062977070778040484) (lf 3293533)) (node (lf 29140078370853) (lf 13893165191) (lf 1957999) (lf 1925155)) (node (lf 876591) (lf 62128917192783) (lf 2089207) (lf 126459138850916)))) (node (node (node (node (lf 1335431) (lf 139654889193596) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 6107619411) (lf 68727732019293)) (node (lf 113811198697607) (lf 846777897163571348) (lf 69825364418639) (lf 3244337)) (node (lf 51131384569877) (lf 1564847) (lf 132506789404901) (lf 92368640737296)) (node (lf 8412490009117514285188) (lf 876621) (lf 9372026984762366017742) (lf 139649252048936))) (node (node (lf 11074117765) (lf 12819243183) (lf 51682885648454) (lf 69827176546398)) (node (lf 3025491222364862709779) (lf 1515701) (lf 53332555735073) (lf 3350935)) (node (lf 423355958903881742) (lf 103366442483872) (lf 1941739) (lf 10469531676)) (node (lf 127005338427527) (lf 6241787981) (lf 1085498367919587536) (lf 15301640259))) (node (node (lf 2582715319200744800263) (lf 132503030849705) (lf 6241869851) (lf 3260675)) (node (lf 10537312403) (lf 1548349) (lf 8634112179769926238370) (lf 3293515)) (node (lf 15100813457) (lf 1613957) (lf 139104396091621) (lf 1597475)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 2023603) (lf 14362173526))) (node (node (lf 92918464454791) (lf 1482931) (lf 12839492374438441861148) (lf 3293467)) (node (lf 2214780949) (lf 12685058221) (lf 1892455) (lf 3178861)) (node (lf 55528088969221) (lf 127008023109831) (lf 69826572574799) (lf 16107462768)) (node (lf 1433773) (lf 62128917192721) (lf 2039929) (lf 138553766936676)))) (node (node (node (lf 873787397950718084) (lf 15906218149) (lf 1794259) (lf 68727664902236)) (node (lf 44531361898505) (lf 12819308695) (lf 140202833862875) (lf 3162419)) (node (lf 720662262378037388) (lf 12819341489) (lf 132506789404841) (lf 117657408552976)) (node (lf 56628003282983) (lf 1695949) (lf 9372022478413690945710) (lf 123157382692916))) (node (node (lf 13221798021) (lf 16040452263) (lf 135804653068487) (lf 140204578824383)) (node (lf 14161191059) (lf 12416622761) (lf 53332488618016) (lf 3260741)) (node (lf 1318945) (lf 811075) (lf 1941613) (lf 125354795368476)) (node (lf 26940786663461) (lf 7315628109) (lf 1085498367650955440) (lf 876611))) (node (node (lf 10134610055) (lf 132503030833321) (lf 16846151899) (lf 3350935)) (node (lf 12147990677) (lf 33538661785629) (lf 59380406698052) (lf 3244369)) (node (lf 319523) (lf 1630279) (lf 139104396091565) (lf 14362632278)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 1859795) (lf 139652339056726))) (node (node (lf 11342585993) (lf 1466515) (lf 53332690034775) (lf 3211559)) (node (lf 17593662603272) (lf 16980091053) (lf 495452590436827174) (lf 3342701)) (node (lf 88255274414894044026257412) (lf 13356277897) (lf 69826438291503) (lf 17046986878)) (node (lf 1433763) (lf 16174948559) (lf 8389615707) (lf 131956831289446))))) (node (node (node (node (node (lf 548871) (lf 16644923512) (lf 548871) (lf 548871)) (lf 3288703013) (lf 16174948557) (lf 16980599003)) (node (lf 95118293082253) (lf 32988906012708) (lf 6510338135) (lf 3195179)) (node (lf 6107144219) (lf 139100905906333) (lf 131407143526599) (lf 3342703)) (node (lf 125906229469349) (lf 114362498449544) (lf 132507192058063) (lf 123156577386536))) (node (node (lf 1409392645) (lf 4228259887) (lf 14161584277) (lf 139105000063164)) (node (lf 6493974569610265067656) (lf 16577257623) (lf 140202699579599) (lf 3244349)) (node (lf 4228128791) (lf 12685025441) (lf 16175145129) (lf 131951059927056)) (node (lf 11745435815) (lf 1794255) (lf 62129722499121) (lf 131953475846196))) (node (node (lf 2617319431) (lf 62125695688745) (lf 1108003719927611542) (lf 1148553160883421374)) (node (lf 1220629) (lf 8254906427) (lf 123709957996704) (lf 3227975)) (node (lf 6509830161) (lf 1613893) (lf 68727060930605) (lf 138548935098396)) (node (lf 22542538801160) (lf 15906480325) (lf 811091) (lf 16912449603))) (node (node (lf 1122313) (lf 132503030800529) (lf 53332555816989) (lf 3211535)) (node (lf 5838659603) (lf 11658900734477227884572) (lf 128108474179749) (lf 3277139)) (node (lf 1466531) (lf 12027736546106338197510) (lf 8855504637150434525356) (lf 15435874339)) (node (lf 876589) (lf 16040714439) (lf 2040055) (lf 131956428636256)))) (node (node (node (node (lf 1335429) (lf 17047576702) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 16174948497) (lf 16846119099)) (node (lf 5301739535) (lf 101716973625493) (lf 69825364451415) (lf 3326251)) (node (lf 119859250946194) (lf 1432213954964701230) (lf 9076843046387410583718) (lf 85771570872336)) (node (lf 125906229436549) (lf 127557309071496) (lf 132507191861423) (lf 15771959336))) (node (node (lf 10000343173) (lf 7449468967) (lf 14094467220) (lf 2089087)) (node (lf 1812111379) (lf 1107986675349635222) (lf 1843297) (lf 3211583)) (node (lf 4228079639) (lf 104466222612640) (lf 909419) (lf 10940022812)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 62129655382064) (lf 14362894422))) (node (node (lf 2617434119) (lf 11215841098488869093392) (lf 6376104027) (lf 3195139)) (node (lf 3557007381) (lf 12550824091) (lf 6913040483) (lf 3195211)) (node (lf 10805813393) (lf 15369609413) (lf 110016382146554406048989228) (lf 12080021539)) (node (lf 128104984289447) (lf 1695823) (lf 2056439) (lf 123159664394326))) (node (node (lf 2751537157) (lf 3959857203) (lf 68725987057693) (lf 3227925)) (node (lf 14429642899) (lf 103916399665309) (lf 1044961022799544484) (lf 3342685)) (node (lf 55528357437477) (lf 15503909063) (lf 69826572574823) (lf 1335403)) (node (lf 483363) (lf 53331750412305) (lf 16577781975) (lf 15301697636)))) (node (node (node (lf 1597575) (lf 15906250925) (lf 5839151123) (lf 68727732019261)) (node (lf 113259362508934) (lf 828761849185206420) (lf 8523604055) (lf 3260721)) (node (lf 3394471143134332141588) (lf 2089151) (lf 15638257893) (lf 98965710602256)) (node (lf 8412526037914533249156) (lf 876623) (lf 9372026984762366017710) (lf 12080144436))) (node (node (lf 13221601413) (lf 16040468655) (lf 51682885648406) (lf 69827176546366)) (node (lf 10134659219) (lf 12416622761) (lf 53332622934096) (lf 3178821)) (node (lf 423372451980984342) (lf 565315) (lf 1958123) (lf 13087506460)) (node (lf 15503515783) (lf 7315529805) (lf 1085498367919587504) (lf 15302418532))) (node (node (lf 10134560903) (lf 11879702673) (lf 6376087635) (lf 3285391)) (node (lf 12147925139) (lf 33539064504349) (lf 1876069) (lf 3342667)) (node (lf 123156108116112) (lf 15369543813) (lf 132507057823949) (lf 1335363)) (node (lf 8560118009301034123428) (lf 5436465167) (lf 2056419) (lf 15772336214))) (node (node (lf 11342520455) (lf 12550840499) (lf 12839492372788972978204) (lf 3326235)) (node (lf 1543675913) (lf 12685058205) (lf 56631493189671) (lf 3195245)) (node (lf 55528894341157) (lf 127008023044231) (lf 69826572574767) (lf 16912449571)) (node (lf 1417379) (lf 12396644407632502292496) (lf 16712122552) (lf 139653278580836)))) (node (node (node (lf 1089541) (lf 15906349229) (lf 1728659) (lf 68727664902204)) (node (lf 26940249612297) (lf 12416508055) (lf 123710025162959) (lf 3195187)) (node (lf 846764701413228684) (lf 12819341473) (lf 15638257833) (lf 123154966773776)) (node (lf 56627600613383) (lf 1679555) (lf 1974385) (lf 125356405981236))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 122609976533143) (lf 1148555360443678942)) (node (lf 10403111059) (lf 16711622837) (lf 123710025113761) (lf 3293509)) (node (lf 270365) (lf 1614019) (lf 68727060930661) (lf 126454307012636)) (node (lf 22542605918217) (lf 6241755149) (lf 1085497268139327664) (lf 1925187))) (node (node (lf 11208351879) (lf 11879686289) (lf 14967070875) (lf 3178761)) (node (lf 12147925125) (lf 68723570810925) (lf 59380406698020) (lf 3293521)) (node (lf 417827) (lf 56630687948871) (lf 132507057627309) (lf 15033172003)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 1859763) (lf 125359358771296))) (node (node (lf 756683911430455428) (lf 1482805) (lf 69825498701915) (lf 3227943)) (node (lf 2147663892) (lf 16980091037) (lf 56631426072614) (lf 3162479)) (node (lf 99517413531813) (lf 15638077639) (lf 110620845065368920025317422) (lf 98967321215016)) (node (lf 1532079) (lf 14027448465) (lf 8389615675) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205e1af84830869 0xaa615485d50561 0x18e2158c2750559 0xc6410148198bf6) (w 0x170c31c43138626 0x2261e480889037 0x11021e4c4870875 0x142a40ec5eb094e)) (q (w 0x18da40fc5d50bbe 0x24c05448218ade 0x432045c3af0116 0x43a049c1190172) (w 0x43608e81210596 0x10aa08cc5cb086d 0x208e312811d8bb2 0x1112412c6050c49))) (q (q (w 0x17ec31048278bd6 0x110c2e984489053 0x112624f83690887 0x20ae06f83550859) (w 0x3ac1e4482d8bb2 0x20be26784f88793 0x1b3a418c6050c51 0x102c26048338e1a)) (q (w 0x20de17c8830906b 0x111a41cc36f0a1d 0x170c31a483b86de 0x20fe1a68428907b) (w 0x110a420c6050c4d 0x195c335484386e2 0x17562ea82948caf 0x10c2335c25b0405)))) (q (q (q (w 0x99419a4845869a 0x21262aa862c908f 0xe6c34686f10da9 0x17942fb484b83e6) (w 0x21360d582ae8bcb 0xa522f3c5e70bed 0x722fbc0d704f2 0x994196484f81ae)) (q (w 0x214e1b8801c90a3 0x18a242ac3090559 0x1974347485785f2 0x106c215468f83e6) (w 0x216e2f682ac90b3 0x18a242ec5c909c1 0x18241014305860a 0x2186109820290bf))) (q (q (w 0x10c2431c371088d 0x219e1a6886581aa 0x214a434c1a70551 0x5940ed48538682) (w 0x14f4316486b82c6 0x21be300863890db 0x21c62e985e1055d 0xaba439c60708c5)) (q (w 0x1a340f948758bda 0x21de2b7863a8d1b 0x21e628f81af03b9 0x9762ae825d0b7d) (w 0xaba43dc81b086d 0x5940b3887d8be6 0x149c13281dc90ff 0x213e06f884e9103))))) (q (q (q (q (w 0xa1a441c41b0889 0xd4c277488582e6 0x2226063828c910f 0x10d2445c5c50c41) (w 0x20cc380488d890a 0x18fa419c57f0736 0x1c24328488f8c0a 0x224e00486891123)) (q (w 0x13ac277821d0ad1 0x85c10e81de912b 0xc0c10148978ad2 0x226e0b981c49133) (w 0x1b42178c2f11131 0x22461cd80091122 0xa5a44cc53d0c3d 0x1c24368418b8316))) (q (q (w 0x227e2e084de913b 0x80a450c275052d 0x1382179c2f3060e 0x123425d430782e6) (w 0x196e32e865a9147 0x178a32ec2790189 0x9ec10148a584f6 0x22a6188832e914f)) (q (w 0x16dc1ef855f075d 0x16d22afc3410b7a 0x16d42b585bd042e 0x22b630682029157) (w 0x40a457c0eb0205 0xfd425d48b181c6 0x194c32880089167 0x8e4119832c8ca3)))) (q (q (q (w 0x16f41e2856a8ca7 0x1c408148b58b6e 0x22e607180fe916f 0xab245dc3bb0c39) (w 0x22f60b281b3114e 0x80a45fc2750525 0x98c19541a98352 0x224e44981f29183)) (q (w 0x1372344c68903e5 0x1b441cd48c38b82 0x231617482028da3 0xbbe18082ef0405) (w 0xa52180c53f0c45 0x171431c48c78432 0x193432580089193 0x90c16a832a8c97))) (q (q (w 0x232e0a584b88c9b 0x10ea466c3170c81 0x14ec45648cf81c6 0x234623d84b8915b) (w 0x3fa469c27b05a5 0x235e07188d5818e 0x41246cc6050c81 0x31c21548db81a2)) (q (w 0x237e1ad84ee91bb 0x262470c26d0511 0xb8414448e38476 0xd6c21848e5819e) (w 0x23a6246881891cf 0x23ae14480c7085d 0x23b63c284850f29 0x23be20f827d0bc5)))))) (q (q (q (q (q (w 0x10aa478c13d0975 0x14fc30e48f3883e 0xb4416785e291eb 0x151c16f861e859f) (w 0x23de17a88c485a3 0x15dc31a48f9852a 0x13bc1e384ec91f7 0x23fe1a3843091fb)) (q (w 0x10b2480c031071d 0x172426f49038836 0x2312483c28b120b 0x3ca0c5c2950316) (w 0x13e2462c019002a 0x23da484c4390b8e 0x242e199832f04ae 0xcbc19a825f0625))) (q (q (w 0x243e2b78634921b 0xe1c1c5840b0a51 0x3400580f29223 0x8dc10a826a801b) (w 0x1102489c333065e 0x126c2204915893e 0x108c22349178842 0x246e2f980ef1233)) (q (w 0x190a48ec41b088d 0x247e2f983170942 0x248617c880b11ed 0x248e17582fb0405) (w 0x1ae2492c4cf09f5 0x249e36d86b98e1a 0x24a60318065055d 0x166a495c16b0535)))) (q (q (q (w 0x15f4425492d87ce 0xd04427492f8af6 0x24c6269850a909f 0xcca499c56f09f5) (w 0xc54491493584b2 0x22a249bc333066a 0x98412c82031246 0x101426548a9926e)) (q (w 0x24ee2fd86349273 0x144a49ec53f0c3d 0x25062b6893f86ba 0x250e3ed84971029) (w 0x25160cd80e3055d 0xcd24a3c2330665 0xc6418988f704be 0xa5218cc1551216))) (q (q (w 0x98410149498bb6 0xcbc19a8311062a 0x25360d982aa9297 0xaaa4a7c3110405) (w 0xa524a8c5ed062e 0xd1c2704953816e 0x255e2aa862692ab 0x21824acc4971031)) (q (w 0x16c2874861846a 0x25762b7893a92b7 0x224afc5ef0a25 0x17a4285465b8cb6) (w 0x258e2fd861c92c3 0xaaa4b2c25911ed 0xaba4a3c315128e 0xc5447b4967836e))))) (q (q (q (q (w 0x1caa4b4c3350666 0xa5a4b5c813049a 0x63c14b496d82d6 0x25c611e82aa92df) (w 0x181418d89738c82 0x8e415749758bda 0x80c4bbc2750562 0x25324bcc5cf0c12)) (q (w 0xdcc1c6494d8be2 0x231e463829692f7 0x25f60cd83090551 0x24aa4bfc56f0b55) (w 0x8cc154492b85aa 0x260e01a81209303 0x18aa4c2c4cf09fd 0x17b415849878bf2))) (q (q (w 0x22b43204989862e 0x10b41a981949317 0x184155498d852e 0x155c1a784ea931f) (w 0xbf417682029323 0x26562ed86409327 0x260618a89810665 0x22b24cbc5fb0c6d)) (q (w 0x266632386430b1a 0x22761cd889d0d75 0x25964b489651295 0x25a617a82610669) (w 0x191632285cf0c8d 0x191e01a821b0329 0x238a01bc0370111 0x58c323405f80be)))) (q (q (q (w 0x184629d86108113 0x16522cec5370b39 0xd041bc45958a6e 0x166629b859886f3) (w 0x13522cbc5370b2d 0x5940dc44d5868a 0x166e29b859a8373 0x15a22b3c5350acd)) (q (w 0x14d42b545698a6a 0x6560b181948ad7 0x65a0c8c1630321 0x58c0cc419782c6) (w 0x64e0b181928333 0x2182323c2b51311 0x14dc496486182c6 0x154e296855291c7))) (q (q (w 0x153a2a8c52d0aa1 0x5740d0454f8a5a 0x6960ae81a48343 0x9ca0d1c15d0345) (w 0xcec20c427382be 0xd9619c83648833 0xd9a1b1c33906c5 0x56c0bd43678672)) (q (w 0x1606297858082f7 0x160a1a5c3370695 0x14bc2bf45838a5e 0x134629884d08aff) (w 0x21e20bec15b02f9 0xafc2f3487980ee 0x22f62f888bc857f 0x225a2afc1fb0abd))))))) (q (q (q (q (q (q (w 0x11bc46548978a6a 0x62e007818a925b 0x22a497c52f125d 0x1964004408b802e) (w 0x193e32780088cb3 0x7ca004c6550011 0x1a1c0f946558d0a 0x7ce34581f28d0b)) (q (w 0x9ca343c6a104e5 0x1a8c139468b8d3e 0x9ce34e82728d3f 0xe6a34ec6cd0735) (w 0x1b4c1cd46a18d9e 0x1b3636a839a8d47 0x10621cdc6d70735 0x1b9420c46cf8dce))) (q (q (w 0x106637184188da7 0x1992268c6f309a1 0x1c2c36146658e16 0x1b5638586fe8d87) (w 0x9ca32ac70b0ca9 0x1c2c34e42738e16 0x106638584188d3b 0x193a36bc70d0ded)) (q (w 0x1c34342464f8e1a 0x1a2e386868a8d0b 0x1b4a350c70d0d41 0x1c2433746d38e1a) (w 0x19fe384867e8cdf 0x1b1a35dc7090d75 0x1c2434346c78e12 0x134638484d08d0f)))) (q (q (q (w 0x198a35ec7030d79 0x1c0c34b46638e06 0x2638180088d2f 0x1a8a0f9c70303e5) (w 0x1bc433a46a38e06 0x1afe37886be8ceb 0x1b7a364c6f10d91 0x1bc437646df8de2)) (q (w 0x196637886588dc7 0x19ea366c6f10d99 0x1ad433b467b8d6a 0x1a0e35a86828cef) (w 0x1a6a356c6b50d59 0xe9400e469b8d6a 0xd0e1a1801c874b 0x7219fc33f0039))) (q (q (w 0x1f0400e46b58eaa 0xd061a0801c8dcb 0x721a2c3450039 0xeac00e439f873e) (w 0x1b9e3c1801c8757 0x72376c7b70039 0x1f3400e46f18f92 0x1bde3e2801c8de7)) (q (w 0x7237fc7af0039 0x1ecc00e47038f76 0x1c2e3cc801c8e13 0x72386c71b0039) (w 0x6c1d7401d8e6e 0x1c6e3ac83ae8037 0xeba008c011075d 0x1dc438d4017802e))))) (q (q (q (q (w 0x13560b484d4875f 0x1b9235ac1590d69 0x5a41a246e58ede 0x13460b084d0868b) (w 0x1bb2373c74d0dcd 0x1de437846ed8eca 0x1bce3be86f28de3 0x1bfa37bc7750ded)) (q (w 0x1da438146ff8eba 0x1c263b087088e07 0x1c32385c7510e15 0x1cbc00e470d8e26) (w 0x1c4e45e82a8803b 0xa2a045c00b0115 0x5cc483471b8b92 0x1d560b984e28e6f))) (q (q (w 0x1d660b9885d050d 0x10c420f83550685 0x9bc44947718856 0xa240b8878384e2) (w 0xd4c1c74799851a 0xa1a3d7c40b0a42 0x17c428747b3920a 0x5a3ddc1ad0f6f)) (q (w 0x18a23e0c49d0946 0x1f262b387c5843e 0x10ac21883c70bb2 0x84c0cc47cd9046) (w 0x6bc28f887903b6 0x216e189885a9047 0x14b410583bb1095 0x1e8242ec4df09c2)))) (q (q (q (w 0xa5a43cc7a70ade 0x6ac1a148bd830a 0x1f24312490590e2 0x241e0d6850a8f93) (w 0x262612680710395 0xcbc12b825f129d 0xc54199425f866a 0x97c4c982571337)) (q (w 0x267e1a3842e933b 0x268649e85c51109 0xd2a4d1c0390525 0x269634e81750d6e) (w 0x18724d3c4df09ba 0x12f24d4c4df0b82 0x173c31449ab87e2 0x18a410b885e935b))) (q (q (w 0x67c449485f8c5a 0x18143214893833a 0xe410e8194935f 0x18a42ed8293052a) (w 0xc2419549b18c5a 0x26d61b785129367 0xe6a437c47f10dd 0x18d24dbc3ed07e2)) (q (w 0x15042d449b98c02 0x26dc23f89b89377 0x180c34749b98b4a 0x21bc2d289b70c6e) (w 0x26fe0668104937b 0x16aa4e0c4810971 0x7124e1c52d0a5e 0xe6a4e2c15d02b6)))))) (q (q (q (q (q (w 0x11fc25c49c787ba 0x7144a280fe9393 0x272e2f589ae928b 0x27363a4814f0e55) (w 0x18a24e7c2b5117d 0x2433849d18c12 0x275606e842a93a7 0x119c4e449d78836)) (q (w 0x276610981949393 0x138a46ec8dd01fd 0x5d41a549db868e 0x11024eec4dd09be) (w 0x31c4a249df86de 0xad445f829502d6 0x218a4a2c5f304ea 0x173c315486381c6))) (q (q (w 0x3fc0cd80e3055e 0x65406381c5043a 0x22fc14a816b0072 0xad413a81450376) (w 0x278e1b4881c93c3 0x13e24f2c0c90cb1 0x27824f3c4cf0ade 0x5c37949e185f2)) (q (w 0x2aa4f4c80f0022 0x2aa4f5c08500f2 0xc2c31c43ff87fe 0x1ac074810293db) (w 0x14b429785a893df 0x58426f876293e3 0xc2c4de49f382b6 0x169c4dc89f30d1e)))) (q (q (q (w 0x27d612582471146 0x27de15a816b117d 0xe6429887ef10ba 0x27d41cb876b03e2) (w 0x27dc270485d848e 0x217419b833d0f6a 0x18d4163868e90bb 0x12ec2d289b9137a)) (q (w 0xcfc07188429373 0x31c06b80df01fe 0x20c43be842b0852 0x210e20d84bb08f6) (w 0x11ec21588d70889 0x26e246bc41b0976 0x3c437949b9891a 0x10a40b589da937b))) (q (q (w 0x1fdc13a82b50526 0x106c42185a71062 0x20c43ee484390ba 0x1d6c3d687d51372) (w 0x92c12381451086 0x1372421c2f913c2 0x1ed43e3885d8a7e 0x24f24dcc337067a)) (q (w 0x1a9417249db8bf6 0x27d6161865513c3 0x17f4161868f136d 0xb0e311861d097a) (w 0xe6c2d683dd0975 0x269a4fbc9c3136e 0x6924d3c5c10bfa 0x20bc3ff49f9899e))))) (q (q (q (q (w 0x23724fdc35d06de 0x16944fd844701c6 0x1fd40a285f311ae 0x14cc4fa45a58836) (w 0x187246bc6230c3a 0xb0e16188dd8a66 0x277426788a30b05 0x1a7435086b70e02)) (q (w 0x12ec2d4852f07ba 0xcb24fac53f048e 0x1d2415a89fb862e 0xb0416a881913ae) (w 0x26dc4d3868f127a 0x14fc12582470486 0x275c3a049fd87da 0x14fc4f989b913fa))) (q (q (w 0x119423589f50962 0x14fc4f982c308de 0x26e4123824b0b4a 0x169c25e49f5828a) (w 0x37439e42c38586 0xb0c2d3c46f0856 0x16944fa8763028a 0x210c4dc82470496)) (q (w 0x218c37845a58836 0x31c06b80df01fe 0x106c2f981450856 0x138c037834a90c7) (w 0xb0440c49f58396 0xb924fec5830d1e 0x27d40b789fd03d6 0x1adc38089dd099e)))) (q (q (q (w 0x27dc34e86a10d5a 0x119423784b50962 0xfc44d3893d0c3a 0x14fc2d785ab07da) (w 0x1882356c9c3138a 0xe3a4d3c2db0bfe 0x1bb4294806706aa 0x3bc078836f0206)) (q (w 0x17cc222844101c6 0x12f423d83eb0836 0x5142cf81bb0972 0x26e42d288630d5a) (w 0x1ab42d3827f1086 0x9fc20d85a510c6 0x235a2d2c8431372 0x10aa161c2c30296))) (q (q (w 0x218e14c85a78bc2 0xbdc0a781210112 0xb0c237873901ba 0x934123824b0e3a) (w 0x14fc3ad81bb04fe 0x1f443ed86ad0fa2 0x210c13f89b90b4a 0x15cc0ce84fa8587)) (q (w 0x89c11586368b4b 0x89c115863a8d5b 0x27d62b685ba9087 0x79e0f381ed04a1) (w 0x412448c0e91121 0x13c0e349f7818e 0x1a4a4fec06b0206 0xedc12885510dae)))))))) (q (q (q (q (q (q (q (w 0x1bd42a849ff8416 0x82c1db8a018d3a 0x14b45004a038a5a 0x28162bf86349403) (w 0x281e12886550d21 0x1b62504c02b09c5 0x28361fc8a0b8d3a 0x2772507c8030f86)) (q (w 0x1b6c35c86a1067a 0x1a6c0f349dd87f2 0x79e1fc89dd0dc2 0x15424efc5ef13bd) (w 0x12040f34a118416 0xfe436d86d71422 0x31c43141e787a6 0x138c0b581c3020a))) (q (q (w 0xbe40f383b3076e 0xd2c32d86c083cf 0xa5236bc3370056 0x2162431c275056a) (w 0x1c40828a13818e 0x79e25e84b903ce 0x79a50ac02b0209 0x137a0f3c1450586)) (q (w 0x1a1c3444a178a62 0xbd44cc4687858a 0x286615a8317065a 0x286e2f587790486) (w 0x287607880ef0de1 0x287e20d88831056 0x20442468a1b1029 0x51425c847b03ce)))) (q (q (q (w 0x14b446e41e78586 0x15fc26785cc91bb 0x5740ad81c69437 0x152c10486229443) (w 0x18742a483f89447 0x281c34c85ff0dbe 0xf4c51188dd04a2 0x1a2c2e646df897a)) (q (w 0x14f42c285ba8d17 0x1f2c27e84dd0f72 0xce419b833d0f86 0x23742408a0c89fb) (w 0x12f41f584fd07a6 0xecc461861c944b 0x8945124a278a92 0x289c12186df0456))) (q (q (w 0x1a6236fc145097a 0x1384128834b0d7e 0x40ad816103d2 0x12f45138a230dbe) (w 0x249c1fc46df828a 0x288e26c85cc924f 0x13824e9c9d301a5 0x1a040ba81c713f2)) (q (w 0x27e651086cd1122 0x27e4512c6470f95 0x2b424080e90dae 0x4140818a2101c6) (w 0x289c36f8071048a 0x51425e83d3091a 0x79e0f388dd0586 0x79c36fc1450971))))) (q (q (q (q (w 0x27e602884fe83cf 0x28a611582251249 0xa6a515c4cf09bd 0x28b615a887f1242) (w 0x28be1ec83dd09f1 0x2852518c6c10695 0xbdc3a34a1580de 0xbe44314a3385f2)) (q (w 0x27e602789f8946b 0x284251bc3b30695 0x28dc2718a39876e 0x194432d86f90d82) (w 0x7a44ff89f28df3 0x28f62c285bc9477 0x4e251fc4cf09b9 0x5d45044a418212))) (q (q (w 0xad417c88be9413 0x28b2522c8091487 0x40c08280e3018e 0x290c3238814945b) (w 0x4ec1eb8090948f 0x1a5412881e5061e 0xc3a334c6b10cd2 0x1a44359825103ca)) (q (w 0xf5c04886650cae 0x19440578137026a 0x40c07f806f0cd2 0xad4157413793de) (w 0xef427141e584ea 0x32423b43d78772 0x1b4435186510dd6 0x114405884188caf)))) (q (q (q (w 0x19a615a82b08ccb 0x286a358c2b50555 0x18e431a868707aa 0x180c05686d50cca) (w 0x281c08181050d22 0x81c0e18a4504a2 0x1a1e421827f02d6 0x15fc38086b9146d)) (q (w 0x170450a863507aa 0x1a1c51584df09c6 0x12ec42189ff1476 0x28b415a89768d0f) (w 0x1c408180e30be6 0xa642ed86288d73 0x1be2516c2f91437 0xc2c32a46f99412))) (q (q (w 0x28e450186f510de 0x5ac4fe86f90a5a 0x28841f782490d72 0x1c40818105015a) (w 0x123442184bb0d0e 0x1a1e0a281e70586 0x1f1c26e82f910d9 0x1a1e3438337067a)) (q (w 0x14b4508868f0df9 0x14cc29786348d73 0x202441b880c8df3 0x70c4588a469087) (w 0x28cc43148b182d6 0x284c07f4a0388ce 0x191c4e683349423 0x280c519828f139b)))))) (q (q (q (q (q (w 0xad44e64a0388ce 0x280c1cd846d1466 0x71c03780710cb6 0x38c4f780e51086) (w 0x1cac20780a89087 0x19c03886471026 0x210c1e7805f038e 0x291c0f2819b0486)) (q (w 0x291c04480e30be6 0x22c40dd8a1101c6 0xb0c0f38687028a 0x1ddc41b877a80bf) (w 0x1f1c41b87ca8113 0x17e343808900be 0x27e2044c36f0a11 0x103c1c441e5899e))) (q (q (w 0x210e29e86248d0f 0x106433280b30201 0xb0430f84d90b9a 0x1be43488a07058a) (w 0x53425982511032 0x81c2fd86ad08ca 0x12c41f78a048167 0x1a5c0418251014a)) (q (w 0x19b433886d50cc6 0x274c069804b03ca 0x2cc0818105015a 0x11ac10381c302ea) (w 0x2ce2fd86ad08de 0x1a14244830b1031 0x133c0d2867d0d42 0x2824270852d0416)))) (q (q (q (w 0x41405689d3142a 0x17ec35681c70206 0x152c27142c593fa 0x1a4435b82510696) (w 0x12ec1ea86348967 0x14b450b46658912 0x152c104861e8dab 0x94403882c49163)) (q (w 0x514332869d0d22 0x11ac13f80b30daa 0x22c4356846f08ca 0x275c39a40b38bf6) (w 0x106c06e899e858b 0x56c0b0872d09c2 0x1a74323880c8e6b 0x288a4e6c0a507de))) (q (q (w 0x230c30f46158c2a 0xb941a586151187 0x273412881eb04e6 0x198c34b86a70106) (w 0x19bc02584190d7a 0x34c4e9866d0ce2 0x40c08280e3015a 0x1194235827f028a)) (q (w 0x11bc16287350166 0x20e0ba81c3040e 0x2902069c03d067d 0x122c0f582270452) (w 0x192c339839b0966 0x1cd407280090cb6 0x19fc34a42738daa 0x133c10581a504a2))))) (q (q (q (q (w 0x71c27084e3044a 0x946139806f142a 0x1a841f7808f0149 0x138426781a50cfa) (w 0x2b44e98027142a 0x1c412281c7020a 0x1b5439a827f04a2 0x122c09b84ba804f)) (q (w 0x1bc36a84b30d3a 0x4ca047c10300e2 0x2bc04782270452 0x40c07f806f13a6) (w 0x9fc0a289fd004e 0x227c45840278e6a 0x20c013408f8a96 0x11bc16287350166))) (q (q (w 0x79c02f846b08ca 0x275c39e40278586 0x20e013846f00bf 0x1bb2057c1b30565) (w 0x20ac215837101ae 0x652059c41b088e 0x28d401c862d0aba 0x6ec09bc2f91486)) (q (w 0x9c3f980830fea 0x20ac37640838586 0x79e20d80f101de 0x12e4323848d0fed) (w 0x5c37641e783ce 0x79a113c0110036 0x9e0138083028a 0x20e0ba806f0395)))) (q (q (q (w 0x25b20f3c5f3143d 0x66c07f81c5018e 0x9d433482ab01c6 0x275c3a44229856a) (w 0x8a4184831711d2 0x19a2114c46f0be6 0x37c37842458be6 0x9140718a1084a3)) (q (w 0xbe43bc892084e7 0x9cc18a8945058b 0x1442114c0270452 0x2062139c5eb0b0a) (w 0x374217441988f6 0x51411444b38836 0x185618486388453 0x138a069c16301a5))) (q (q (w 0x17cc441466382d6 0x28dc1d989268cdb 0x6fc4fa84fc8cdf 0xcf438c84e104d2) (w 0x283c36d853d0d42 0x1c433783f913ba 0x289444844fd87d6 0x13f408180e301ca)) (q (w 0x2374513848d0902 0x12e41e98083138a 0x14c426e4671897a 0x180c31b46958a5a) (w 0x5ac52181e68d2f 0x1a5427e83b709c6 0x291a0f3c0710cde 0x40c0e580e302d6))))))) (q (q (q (q (q (q (w 0x19c4246848103ce 0x12e41e9847b0106 0x8a401382c3097a 0x79e2c5888e804f) (w 0x2ca013c145004d 0xd02059ca1101c6 0x17ac05942298036 0x19be24684b889fb)) (q (w 0x153a02fc05f08de 0x1fda338c6cd0df6 0x15fa02fc4fd00be 0x173c05944fd8e0e) (w 0x17c3fa82f90c52 0xe32013c027028a 0x6cc285405f87d6 0x37443140b38b12))) (q (q (w 0x11bc39c86a785ee 0x1bee41b87db0d7b 0x266238cc0e30c8d 0x17b418b8a1904c2) (w 0x224625c847b0e6b 0x1bee3ec875d0df6 0x6c00880170dfd 0x1af433748b18fae)) (q (w 0x9c16186fb0fba 0xad418a832c8d7b 0x182410182590df7 0x1f5c31686290aba) (w 0x1af43ed82f90eba 0x51401382c30fb2 0x112c2ee8508804f 0xb0e28d836f0b0a)))) (q (q (q (w 0x1922225c5490c39 0xb0c28482a30bae 0xdbc2f7858504e6 0x35c463898c84e7) (w 0x111a161c82b04f2 0x1af62f9837101e2 0x2662474c6090c55 0xc4c4c549218626)) (q (w 0x10a2493c26104b2 0x133c27049458bb2 0x9ce28d827292db 0x18d24c5c41b13bd) (w 0xd74221498d8ada 0x119c2368a0c9333 0x275e2468814939b 0x12e24eec01701a5))) (q (q (w 0x11fc36649df88de 0x11fc36849ef8912 0x6c4f449f58912 0xfcc25e49e9901e) (w 0x98412c820293fb 0x59c0b182929407 0x282617b872e940b 0x283e06e80df0039)) (q (w 0x8a61b483710451 0x201400d80170ded 0x28561d984dc9423 0x187250bc41b1055) (w 0x35c5074a198bfa 0x135629c84d4941f 0xce1c680330709 0x16ba50fc0d70859))))) (q (q (q (q (w 0x268c14a4a2187ea 0x288e11f85989347 0x137c49281bd0b55 0x17ec2468634944b) (w 0x3c42214a338ade 0xd1c4b64a3986e2 0x37417782949477 0xbd4468892085df)) (q (w 0x15bc51248d1865a 0xafc0134a25899e 0x291606e82989483 0xd92517ca2f0975) (w 0xf4427c4a4780a6 0x28be5178a4987aa 0x292e19b833d09b9 0x12ea526c26d0b99))) (q (q (w 0x69c1554a4f8916 0x294e107817a94a3 0x1704324856d09f5 0x12e252ac6210bf2) (w 0x1bd42a74a57890e 0x29661a981948a9f 0x26252dc3fb0991 0xf941bc409980ba)) (q (w 0x297e29f85aa94bb 0x1892530c47b0869 0x280c4cd4a638aaa 0x252e4a582ed1326) (w 0x249a4b3c5f112cd 0x256a532c5e90b0a 0x155c2df495b80b2 0xcb42d9884094cf)))) (q (q (q (w 0x16ce46c858d1326 0x111a534c48d1259 0xfd425e4a6b90e2 0x25a4189832e94db) (w 0xf4273819494df 0x29661aa8a5889cf 0x652538c3eb0711 0x258a539c297118e)) (q (w 0x8fc4b84a758a7e 0x29de52c843092e3 0x25d428183e90b31 0xc5c46c85b3135e) (w 0x2542281c9510bda 0x16ce0d98591132a 0x20c253cc0610371 0x85c1964a7b85fe))) (q (q (w 0x29fe267885c94fb 0x10a2540c05d01e5 0x106c2144a83868e 0x2a1e1a98428950b) (w 0x6e2544c31110c1 0x2a2445f41b98466 0x2a2e20585be9513 0x24724cec1551339)) (q (w 0x11f425c4a8d81e2 0xfec2604a8f88ca 0x102c2644a91893e 0xcb437d894e9527) (w 0x211e15e8846929f 0x2a56214803b0855 0x52c54bc0cf01fd 0x2a6e2c686449533)))))) (q (q (q (q (q (w 0x232a54ec1471165 0xd5421848cb890e 0x36c2154a9f81b6 0x2a8e1b585089543) (w 0x2a962f485850c7d 0x2a9e19d83391119 0x22252dc49f14b5 0xce421c4aa98bde)) (q (w 0x128c3224aab8676 0x5cc4b64aad8b16 0xcf419b8306955f 0x2ac610e8190860f) (w 0x20ea559c2ff0c59 0xbfc314483b8bde 0x2ade1a9842c956b 0x189a55cca590859))) (q (q (w 0x106c55b4abb85fa 0x2afe1a984f2957b 0xf9622283e5088d 0x13e2560c09d0205) (w 0x106c2204ac38ada 0x11040318444958b 0x43e22f810e958f 0x1372564c3c70acd)) (q (w 0x18422346178c2e 0xcec19c84349597 0x2b3e23d84c0959b 0x288c3214ad187d6) (w 0xd4c275463f8c7e 0x2b4e20d883e9447 0x16fa56ac3fd071d 0x102c2654ad784ca)))) (q (q (q (w 0x2b6e1a9843095b3 0x23a256ec41b1075 0x8842b448e98aaa 0x2b8620f8ab695bf) (w 0x1912571c4d309dd 0xd02572c3e107c6 0x17643124ae7958e 0xf0c1e28ae98852)) (q (w 0x17bc1b785108787 0xcf419c84f895d7 0x2a9c3d84aed8ade 0x2bc62438acc95df) (w 0x2a12337c14b0cdd 0x10842224af386a6 0x2bde2ee84ea95eb 0x17742778ab109d5))) (q (q (w 0x2be6205838e9563 0x13fa57dc1ad03b5 0x17cc1594afd8336 0x2c063028a6295ff) (w 0xaba581c22f0b01 0x29f44204b05835a 0x79e25181e694fb 0x312583c21b0321)) (q (w 0x2282212c4250216 0x76a450c2b7030e 0xe1a584c51f00f6 0x9dc1494b0b80f2) (w 0x94c3354b0d830e 0x2c3e2f882aa8cd7 0xe3c1f3805b06f1 0x113c1cd4b11870a))))) (q (q (q (q (w 0x17c44524b13877a 0x2c5601e8190914b 0x13e427f822f0341 0x1eee26987ba962f) (w 0x2c6620f80d70cb9 0x2c6e1fd8405002d 0x189410f82c90405 0x445084b1d8c52)) (q (w 0x4fc54b4a11900a 0x1e0e3c18288963f 0x189a3ddc5190f75 0x83c3114b2185fe) (w 0x251a591c2df050e 0xf441b34b258bb6 0xa5405b86b4964f 0x2cae06b86b49653))) (q (q (w 0x2942596c0df0d69 0x24cc3b34b2f862a 0x57429085170ee6 0x10541b24b3182c2) (w 0x13ec27f857b0d3a 0x1adc28d86c30ece 0x152429f834b0ee6 0x17343b189f309c2)) (q (w 0x40af815d1662 0x1d4c0b0815b000a 0x22f2000c5fb0ed6 0x3c4426400581be) (w 0x73418982aa8d87 0x1db40ac8297118e 0x73615b85ed04ea 0x35c35a81ab12a1)))) (q (q (q (w 0x1dec13a82b7039a 0x18432341cd8002 0x22f613a884d92a2 0xa5c46384e7085d) (w 0x22f435a80d7083e 0x734000877b04ea 0x25cc0c541cd856a 0x37c46383130bda)) (q (w 0x20b43b6815904ea 0x73415a80010ef6 0x62e4d18b288003 0x290c0bf81d1129d) (w 0x1ddc3b6815905f2 0x140a0e6c2b70002 0x1ddc13a876d02b2 0x23c20e8c2b50002))) (q (q (w 0x5642cf894b13fe 0x7a63bb81e90eda 0x1dcc2d189870c69 0x14f415a82f903d2) (w 0x71c26f848500e2 0x2cc43b18027138a 0x7343a581d10ef6 0xafc0b0815b02ba)) (q (w 0x71a013c0010eee 0x1c440ad815d00e2 0x1d2c3b68159133a 0x43bb82b5039a) (w 0x1ad2000c0270ebe 0x6ac06b8027800a 0x73615b8275055e 0x7460c2802f03b5))))))))) (q (q (q (q (q (q (q (q (w 0x76c0ee82911511 0xa8c0e886b500ae 0x2dc15b80010eda 0xaac030802683d3) (w 0x9d40e680b703d2 0x24cc3b94027856e 0x1ad402b81dd04ca 0x57405b82a703a2)) (q (w 0x1dec15b800102c2 0x9c2f887670bda 0x12140a684ba839b 0x103c20587110ebe) (w 0x1dcc13285b907d6 0x13ec29e856d0ade 0x7460b0815d13e6 0x17b43bd8001030e))) (q (q (w 0x17c43b385f30eb6 0xc544344027804e 0x564013829311ee 0x73415b82750eda) (w 0x7364aa842e804f 0xb4c0d580bf01e5 0x6140eb41e98556 0xaac07782350d6a)) (q (w 0x1b0c00081a712ee 0xa4613a85f3056e 0xadc151c2750009 0x1db40ac88f8857f) (w 0x139e01382b704ea 0x1d6c3b381d10ef5 0x69c1488b0f12a2 0x9c45084e7062a)))) (q (q (q (w 0x9e0008275056e 0x174c0fa81d19572 0x21ea148c275052e 0xc2418d877b092e) (w 0x140e23d843689cf 0x14fc3b9840b0b71 0x8cc3b38a2b0a7a 0xc543bb82ab0366)) (q (w 0x25c4000815b146a 0x25bc520875f0ec6 0x1d6c07880ef0d6a 0x1d2c13a829112ee) (w 0x6cc4984233804e 0x23442d187728d6b 0x1d7c237814b0c46 0x90c3b681590632))) (q (q (w 0x74420985cc8633 0x1cb418c877b0bf6 0xb5451a82f70eee 0x7d40af8295052e) (w 0x1c438889c504ea 0x58427d815b038e 0x57414880270e96 0x139c15541d18472)) (q (w 0x6cc0e887668473 0x25dc07182750472 0xaaa0e8c2330522 0x9d42f881b3062a) (w 0xaac0d88b2c8467 0x25dc05b8275062a 0x2a04120423983a2 0x271427d82430ada))))) (q (q (q (q (w 0x5840ae82a5016e 0x1d2c119876703a2 0x8ce11c85f3004e 0x8ce11983150551) (w 0x8cc0d880df1655 0x14f426f41d183a2 0x74615a81d08467 0x3fc177813f0e59)) (q (w 0x38c13a8863018e 0x7443b688f7056a 0x20f421b423982b2 0xd4c27087628523) (w 0x5840ad838f068e 0x243c4e642ef881a 0x28bc25d84b90e5a 0x17c409e814f0ece))) (q (q (w 0x18e418482b10656 0x90c3b5875302c2 0x71c0388711138a 0x9c3a5815b02ba) (w 0x7443b688f7056a 0xac6323877b02b2 0x17e42fd862b0eed 0xbbc3af84850562)) (q (w 0x8e447b86470ef6 0x744000876d02b2 0x71c038871100ce 0x9c3a5815b02ba) (w 0x13a453884ba8633 0x10dc4e7835d01f2 0xac42e189f3111a 0x1dec177875f090a)))) (q (q (q (w 0x56447b82390c8e 0x19c0e880010eda 0x5740e380710e22 0x14f4013874b02b6) (w 0x3c40c542398632 0x63410183110cd2 0x56415a88f7139e 0x17cc0e882750eda)) (q (w 0xd1c206838e82b3 0x1d8c52084e10ebe 0x1c4411c875b02b2 0x5740e3806700e2) (w 0x1d2c000816102b6 0x1c40824001804e 0x56623d898a804f 0x16140aec5e911b1))) (q (q (w 0x22626980888317 0x18d20e8c6a30d9d 0xb0a11cc5fb090a 0xba458642b1883e) (w 0x52408242c3857a 0x23dc189893485df 0x2ada18cca6f12d2 0x23fc27044e78826)) (q (w 0x5842e684e70ec6 0x56c0af828b018e 0x295a273c0010e9e 0x11ec32144e9828a) (w 0x3ac18b85ed086e 0x17ec3bd85c30bf2 0xf1427544e789ce 0x1b3e13d82aa878b)))))) (q (q (q (q (q (w 0x159a388c2d510d9 0xa2a3a5c3cb0442 0x43a7815b02be 0x1d8e2ec842e8ea7) (w 0x264a3b5c0c711fd 0xf84265476d8b1a 0x20f624284b8905b 0x57c20a86010b99)) (q (w 0xed423b416182c2 0x1d9c598850890db 0x173c2eb83cb0ace 0x8841ae856d0ade) (w 0x10ec14886290c5a 0x33c39682ff0242 0x2b643b98753018e 0x139c3bb80010e9e))) (q (q (w 0x1cb23b3c0eb092e 0x3ac3b38153163e 0x1b7a3b3c0010e9e 0x1dce3b3875f090a) (w 0x21b445ec1450975 0x78c17386ab0dc6 0x33c24284e703de 0x22320f1c0010e9e)) (q (w 0x7be33283d10b86 0x1d4c0b081e3050d 0x43a7815b02be 0x17c435a41618ee6) (w 0x5843b3875e83c7 0x11ec1f584ba82c3 0x33c53d872c8d6b 0x57c0b0877b0516)))) (q (q (q (w 0x1d3c273877702b6 0xc5c46c40018002 0x2504148415b8bda 0xaac07185df0876) (w 0x57e24285f10552 0x43ad8a130ea5 0x58619e84d08003 0x2a3219ec3cb15bd)) (q (w 0x17cc36144d18be6 0x1b0e2968b1289cf 0x2592158c0190561 0x2c411472d856a) (w 0x112e1da844a8e9f 0x23a2d9c5f10b65 0x1744288408f840e 0x1dc3a7450d8a1a))) (q (q (w 0xc6e18d85b28a23 0x24622d9c3b5144d 0x21fc482474f816e 0x1d4e48d85f3088e) (w 0x27923adc17f1485 0x27723afc001019a 0x47418247678036 0x1d2c090430581ba)) (q (w 0x1aec1a5474b8c5a 0xa2a3bbc6d10ee7 0x1ac0e3477b82f2 0xf1c3164823833e) (w 0x234620684ca90ff 0x23c620b80e70871 0x178a113c7f1044d 0x18b247cc6050bda))))) (q (q (q (q (w 0x1b5a482c55d0606 0x40828103015a 0x24c607384369233 0x102c499c1530995) (w 0x2506427842a926b 0x252e24684870fb9 0x10da4a7c46f0c45 0x14fc51549558b8e)) (q (w 0x25a64a584b892cb 0x227e29f889f1279 0x1c3a4b9c53f09c5 0x13124bbc141028e) (w 0x8bc2d6482d905a 0x6b44a84987844a 0x150c42549c58572 0x427084df0776))) (q (q (w 0x17bc1b78916939b 0x27961aa8b0a93bb 0x27ce300848f0c69 0x27fe07584970521) (w 0x289e0758491086d 0x212a52bc6cb06cd 0x29be000848f092a 0x12e2540c5dd085d)) (q (w 0x24ba544c4bb076a 0x43cc492f8002 0x224e00088928f33 0x22325c0010c95) (w 0x432740098002 0x196e000865a8c9f 0x1962328c0010ca1 0x434646598002)))) (q (q (q (w 0x1a3e000868e8d1b 0x1952344c0010d11 0x434246558002 0x7ce00081f28d0b) (w 0x212a46bc00111ad 0x4503484b8002 0x1b5e00086d6940f 0x274a32bc0010cad)) (q (w 0x435c49d38002 0x600087828d73 0x1baa3c1c177125d 0x21b64368a8d8d46) (w 0x142a044c5170111 0x2b7e26981ad0a32 0x2c2e3e881730f09 0x197e039864b0cbd))) (q (q (w 0x2c36344867f0341 0x6c00880170e11 0x196c1cd4b138fca 0x2cae0a783309653) (w 0x108c2f980ef0889 0x2cc60b9828a965b 0x75a3b6c76d11b1 0x482599c1dd0062)) (q (w 0x6a259ac221043e 0x1ba423941a982ca 0xa243d54b378d3a 0x2ce631085c50bf6) (w 0x15d431a83d30b51 0x2cf614284e29677 0x1b4259fc2b7117d 0x229a5a0c48308fa))))))) (q (q (q (q (q (q (w 0x229e154885b034e 0xe1a582c5f11609 0x2d0e1aa8431005e 0x10da410c5fb1041) (w 0x2d1e24b8b4581d6 0x14d429b840b0b69 0x14d429d86269693 0x2b7e2f88ade9697)) (q (w 0x14e429a85171445 0x1c941348804969b 0xc5c4ac880e969f 0x10642224b518612) (w 0x178c18b82a1101e 0x2d4445885ef0836 0xeb41d483a30a76 0x2d2c40583090a72))) (q (q (w 0x195435b42a1863a 0x16ac0128a37045e 0x226c0e584e30b5e 0x14fc4d082df05b2) (w 0x17c44834b5182e6 0xc7618e8b4a920f 0x2d4e36886c706cd 0x202a5aac173044d)) (q (w 0x13b45aa4b4b9696 0xea41d1826d0516 0x2d5629c8535075a 0x1f925a7c071169d) (w 0x2084402848d1526 0xc5c407881908f6 0xa843fd83210612 0x288a150c31d1016)))) (q (q (q (w 0x40a18ec5390a6a 0x148427543218286 0xd4c29c85351447 0x2d5e0cd82aa9527) (w 0x5ac5acc35309e1 0x2d6e29c8535038a 0xfda5aec56f13fd 0x26642804a0b9416)) (q (w 0x2d7e2f686409333 0x18925b0c5370a76 0x13225b1c5350a76 0x16b423d84c987d6) (w 0x17ec40281550c6a 0x28cc5894b659016 0x15bc5b1880b16ca 0xe8c1218b61101e))) (q (q (w 0x9ac15083ad0752 0x2a4c402820103f6 0x151c4254a338fe2 0x14dc1508b5e9527) (w 0x32c36b4b5f8a76 0x2d5c2948b5516c3 0x1c439285f304d2 0x137c0e581c50776)) (q (w 0x64c55781731046 0x7ec1218a410f4a 0x133c26b84f50542 0xea41d688b10f1e) (w 0x64e51985f50746 0x14a41c6835d13cd 0x1c94134840d100a 0x1e3c27a806700e2))))) (q (q (q (q (w 0x2d7c4078a3309ae 0x17cc13a8b5696ab 0x72c0e481730f4a 0x2d562fa8b5496af) (w 0x90c0c987e516ae 0xeb4458878f0542 0x64e51983a30752 0x5cc5abc2b50f49)) (q (w 0x1e3c1218b550396 0xd745384b559466 0x14a42b789e70b5a 0x1c43928269100a) (w 0x2abc1a381cb00ce 0x2c4c52087a502e6 0x135c27a824316aa 0xeb45af880f0f1e))) (q (q (w 0x28cc2fa83a30752 0x29e415641938326 0x179445845f58556 0xaec1d183a9075a) (w 0x2d3a0c9c193100e 0x90c51581cb0a7e 0xaaa2f2c78f1466 0x201e13a866914f2)) (q (w 0x1f92538c5d31529 0x24f4237880515b2 0xbdc2fd88290e86 0xa4c40582d5064e) (w 0x201c53881951486 0xa8410081fb04ea 0x203c51984d709ea 0x105c36b4a7196be)))) (q (q (q (w 0x125c08c84370516 0x66c0cf82a901c6 0x2abc51583bb038a 0x2d7c40782a10486) (w 0x1e3c51981730326 0x2d2a0c9ca710f4a 0xc8c3c781730bca 0x64c5ab8a330326)) (q (w 0xa2406787428327 0x1fc4292831c8bcb 0x28ce5b1880a863b 0xc764bf853f0639) (w 0x14ec20d85f30bc5 0x29e613a8a718a72 0x20145af831d101d 0x28cc121819304ca))) (q (q (w 0xc760aa84ca8327 0x2d2e2fd82d51279 0xc725a7c5e90c81 0x6b41358b55881a) (w 0x7ec5a485f10a16 0x1fec29b85390402 0x226c1134b498326 0x38c3348b4d0f4a)) (q (w 0x6b41ae878f0876 0x17c428585090336 0xeb41d483a30486 0xa845a7880f090a) (w 0x14e455487d70a76 0x2c4c0c987fb0a6e 0xe8c1d483ad1692 0x295e32d8a569553)))))) (q (q (q (q (q (w 0x14e429b85ef1369 0x202a4dac1930ff6 0x290c15a88bf1696 0x71444d816b0f4a) (w 0x1e945a8880a9693 0x57c19182b50c4e 0x14ac1218b490336 0x1fec5a7880f0a6a)) (q (w 0x14ec29b82a10326 0xacc1ae88ce82bf 0x233e2f885130c4f 0x1e3c402815f044d) (w 0xe8c28f851b0a2e 0x64c3fd83ad0752 0x290444d87a482bf 0x73c3c78517044e))) (q (q (w 0x57c45889b50336 0xeb41d483a30486 0x89a0afc1930ff6 0x146c28b88051692) (w 0x90c0cd81cf0f1e 0x203c1d683a90746 0xa840c987fb169e 0x132a0e7c53b0a6e)) (q (w 0x7ec135815506fe 0x144c0af87e50402 0x1fec2f88539039e 0x1fec28d85370326) (w 0x2aa428f8aa90326 0x1fc20afc1930ff6 0x105c2e64193969a 0xec05c8340839f)))) (q (q (q (w 0x14e429b89068077 0x89e20d8a9483f7 0xaaa150c8710889 0x84426f43a384ea) (w 0x9c444943a9841a 0x19456543ad84de 0x21c634787068a73 0x28aa483c5731095)) (q (w 0x17ec30f49b582e6 0x2b2e32c86809553 0x13ea5a4c9b70b5d 0x12344874b4b837a) (w 0x150c2a0884a969b 0xa2c3b587548a87 0x179a5abc1730a7e 0xbfc2f242bb8576))) (q (q (w 0x17b446645e585aa 0x1f5a2f3c5370a76 0x38c23d84850886 0x1c40a681030976) (w 0xdfc207878f0e4a 0x16ec1f585b70a4e 0x1f940af85350a6e 0xdfe40285e7101e)) (q (w 0x1062466c16b09e1 0xe40c844198612 0x16ec205837e96bf 0x20140af85350a6e) (w 0x201615a880686ff 0x201e2708a5309b9 0x18d2529c26f050d 0x281a5b2c4890af6))))) (q (q (q (q (w 0x14ac5a84b678d5a 0x1e925a8c37f0f1e 0x1d0c5a88b698d4e 0x17ec30e893d0226) (w 0xdfc5b1880b0a7e 0xf5c015834a96d7 0xb940b987550e6e 0x1a3432a86bf0d4a)) (q (w 0x44c29588190582 0x17ec29f861d127a 0x92c1238b631016 0x1afe1bf878f16d6) (w 0x2dae3df852b166d 0x2dac1dc875516d1 0x24f408987431676 0x17ec29f861d089e))) (q (q (w 0x1afc1bf8b631016 0x6f451546bf8f1e 0x1afc0c941bd924a 0x4b441046bf8ff6) (w 0x202c2fd86bf121e 0x22235fc37f16c6 0x12543eb80898bde 0x1c41fb4b698a6e)) (q (w 0xf4c2ba85ac96d7 0xdfc29f819296db 0x1a945a882e496df 0x14ac425865508d2) (w 0x3742184b518f7e 0x138c3d28743068e 0x2d440b782df05c6 0xb041da81930f1e)))) (q (q (q (w 0x2dbc30e861f0b5e 0x18d43fd85770aea 0x202c2fd8819121e 0x1fea5a8c37f16c6) (w 0xdfc2b78b6f96de 0xa4067817c96e3 0x1b6c5b581050396 0x1b0c3508b370cf6)) (q (w 0xa63df852b089e 0x14ac0bec4931095 0x8b45ad467b8f7e 0xa441482c10cf6) (w 0x1fc45b889970b5a 0x202c29f85470a8a 0x1afc5a88b6d16c6 0x212a014c37f0f1e))) (q (q (w 0xed459b82db05c6 0x16ac2d7844f0aee 0x2db4014861d0c3e 0x17ec3df852b16a2) (w 0xa61bf8b631016 0x20a4227830b1095 0x92c12387bf0a56 0x168c31a89970a8a)) (q (w 0x2d8c40585fb0052 0x5f22a3c37f0f1e 0x1efc29585470582 0x18d42a2824b048e) (w 0xa42d189970bf6 0x1e3c1bf8b631016 0x2adc0e089f682fb 0x1f5c3fd841b0a02)))))))) (q (q (q (q (q (q (q (w 0x5f424a83d916d2 0x14fc2d187f10c6a 0xdfc5b1880b0bf6 0x5f63c786bf0052) (w 0xa0e39b828316ad 0xa0c0b08a4d14e1 0x11a41728a270fae 0x1a94344861d08a2)) (q (w 0x17ec30f82c10caa 0x1e3c1bf8b631016 0x1d540c941618a56 0x1b3423883b905ca) (w 0x1a3432a86a502c2 0x206448782c10ff6 0x92c12387bf0a56 0x17ec30f861d1676))) (q (q (w 0x1e3c1bf8b631016 0x64e20684c282c3 0x5540be816108f6 0x1e3c014824d0e4a) (w 0x1d0a014c7e506fe 0x14d429d814b1642 0x23ec0b6868e82c3 0x171413789b7051a)) (q (w 0x1d0c2f289c9019e 0xb5416282ff0f4a 0x80429d84bb0c56 0xdfc3df85350a56) (w 0xa4246880b02c2 0x243c5b741618f1e 0x5f624685fb06fe 0x2624198814f0e49)))) (q (q (q (w 0xc24160884b041a 0x1efc295881911f6 0x11ac2328b3b02be 0x11bc3a1861f05aa) (w 0x17ec1bf817d0c3a 0x8064c587fa82bf 0x12c43eb85a90ade 0x18740af847b090a)) (q (w 0xa40b085fb02fa 0x203a014c78f06fe 0xa6014815f8bce 0x5862fe844f0c39) (w 0x12e425d8465136d 0x39c076865a82fb 0x17fc16c861e8507 0x17ac18b8648858b))) (q (q (w 0x82442542e58fae 0x7ee28f81fa889f 0x7ec3fd895d02bd 0xa61bf8a330052) (w 0x3fa0afc497101d 0x130e06381fb81d6 0x57e01485e702bd 0xed42d445358fae)) (q (w 0x14d22a3c5450c3a 0x151c42545a394f2 0x14ac319830d0616 0x28cc2fd837f0f7e) (w 0x14ae01484930932 0x11ec29588210401 0xb44519837f0052 0x14d41bf8a330bf6))))) (q (q (q (q (w 0xb92100c5a30f4a 0x14ec100880f02be 0xa6014847b0a6e 0x13ca0afc0db11cd) (w 0x13ea100c38106fa 0x15bc48782e58b82 0xdfe23589fc86fb 0xe06116823109f5)) (q (w 0x14ae03580ed0201 0xf761ee83d30b59 0xa0c32d83610871 0x114e22985cc8a6b) (w 0x24ea29bc1bf1249 0x125421a853b87b6 0x179618489968b47 0x26c22f3c053038d))) (q (q (w 0x17fc30f467b85f2 0x1afe2d488028d4b 0x7ce17381f30d51 0xe1234fc6590d3d) (w 0x212a354c51b0816 0x21da0cec35f033a 0x25e2392c37d12fa 0x6dc28747438052)) (q (w 0xc540b282028f1f 0xa415682af0622 0x286c29e86628f4b 0x14c42e646638c5a) (w 0xf6c2d447bf8a66 0x180c4f647d787a2 0x180c16086388fcb 0x1fee2f682b28fe3)))) (q (q (q (w 0x202e12582470d11 0x294a407c3170ff5 0x2c043d348e785b2 0x23ee3d5879f0f52) (w 0x179a4bcc60713d1 0x1140e345e78092 0x13e2f38439009e 0x13c401ac035160d)) (q (w 0x17b418b89ae92fb 0x59c0b282aa9313 0x5b416e828c93db 0x17b418b864285bb) (w 0x286e10781ca93fb 0x642519c5d709d5 0x14f44664a538ac6 0xc4e0148312919b))) (q (q (w 0x22a101c0290405 0xa4389408b8052 0x22d601488b48e27 0x2252179c02905e5) (w 0xa447b48958052 0x248e014892291ef 0x24da455c0291155 0xa439649378052)) (q (w 0x218601488608e5b 0xbc24c9c0291325 0xa448542f18052 0x216e014885a9217) (w 0x97a008c0290021 0xa4486425f8052 0x217e014885e921b 0x6a00bc029002d)))))) (q (q (q (q (q (w 0xa43e0401b8052 0x249e01489268f83 0x280a490c0291241 0xa418c4a038052) (w 0x29960148a648633 0x8a2454c0291151 0xa44ce42298052 0x29c60148b1c933b)) (q (w 0x2c6a335c0290cd5 0xa43b34a798052 0x6a601481a88ecf 0x229a3b6c0290ed9) (w 0x237440440298052 0x160c12385ae914f 0x251c2fa45838b52 0x17d613a85ed062e))) (q (q (w 0x251e39d82f710c5 0x188a580c0110e15 0x265a495c9a91256 0x2782583c22f045a) (w 0xbfc3a549e18caa 0x6c00b87029637 0x14fc4954b1d8022 0x2c8617a83129257)) (q (w 0x2d4600d80171601 0xcbc19a825b0625 0x2d6e2f6892096af 0x1b9a040c0810781) (w 0xcca1e0c0110036 0x19aa5b1c3130cd6 0x2da619a832f0622 0xbb44c9866b1335)))) (q (q (q (w 0x9ec0f442ed96d2 0x7a62f680290406 0xa1a4cdc9f9162d 0x146457149f98b8a) (w 0x2dae4fc862095c7 0x2db60b38163052d 0x7725b7c5271515 0x2942133c2670a4e)) (q (w 0x23141574a518626 0xbec5b14b7182ca 0x40a5abcb5705d6 0xae45ab4b6380d2) (w 0x2dd60758b1e96e7 0x17b415c89ed16e5 0x4fc07f4b73862e 0x26243c94b7781d6))) (q (q (w 0x2cfe0c38b3e96f3 0xae40a982ff16d1 0x94c12d81e896f7 0x12a20f4c317065a) (w 0x2df64d788d907d2 0x16ea014c3130051 0x5c00e4b7f8b1a 0x1f7a5c0c0110036)) (q (w 0xde2450c79d1142 0xe1c1c780630a3e 0x21d25c1c4a3097e 0x116243ac16702ca) (w 0x149c2de4b858bfa 0x5c1e04b878816 0x2e2618882028783 0x2c3a5c5c5730b59))))) (q (q (q (q (w 0x2c445c34b8d835a 0x1de2588c2650a4e 0x215a5c7c1631486 0x2e224a4c2f91292) (w 0x15dc31b4b89862a 0x2e4e26685129723 0x16aa5cac20f050d 0x15545194b978aee)) (q (w 0x75a519ca630a46 0xcc25cccb330332 0x13ec3fc4b9b9406 0x14c4297819b035a) (w 0x24dc1298922973b 0x238c2854b9f96d2 0x13cc19e803e9743 0x10141a88386807f))) (q (q (w 0x9d446387a486a3 0x8c410889e09747 0x2e9e59788f6974b 0x25625d4c17f0625) (w 0x2eb61558bab8612 0x2e9a5d7cb8910d1 0x1f41334ba784ea 0x2ec62b1820284cf)) (q (w 0x2d025d9c14f0655 0x1ab45cb4bb58ca2 0x9dc0bf8202972f 0x10ea13bc2950536) (w 0x15145494bb786be 0x2ee617f87329527 0x2eee2d783d50b55 0x2e7a5dec39f0acd)))) (q (q (q (w 0x163445a4bbf82a6 0x2eda17dc92305f6 0xd5c27948b5892a 0x13ba279c5250312) (w 0x146457d45d18ba2 0x26ce16a89b295f7 0x132a536c14d14d9 0xae45df4bb78812)) (q (w 0x2d5e0a98b56977f 0x2f060b1816503ad 0x2ca61b0835f1651 0x7ca5e1c5c10c71) (w 0xcb2106c2c1041a 0xae4132855d1712 0xae430281e8978b 0x3b41b0890883d3))) (q (q (w 0x18b429e87549213 0x10dc0718724978f 0x19041f489ae9793 0x194440549af8c0a) (w 0x22de0a688b69797 0x1e625e6c14d004d 0x1c4439b4bcf85ba 0x161c2864711851a)) (q (w 0x2f4e2c385bc97a3 0x294e2758a5309dd 0x2f561ab818f09dd 0x16fa5ebc2530659) (w 0x280c1a7876707fa 0x1d9e27684eb0c0e 0x7725ecc27b161d 0x1d9a435c86b0cd6))))))) (q (q (q (q (q (q (w 0x15544ab88e90bae 0x5762c8815c8ecf 0x2b8a5edc5910a15 0x1662571c3570312) (w 0x2e842874237846e 0x1d6c5c48b0e9743 0x2f7615e8275035a 0x264c17e831302b9)) (q (w 0x1d9e290876682bb 0x2e625efc75b1711 0x25425ccc2b9034e 0x88c5e74be18572) (w 0x23a64748a0297c7 0x2f6a5e8c36b17a1 0x6a62f482030352 0x80a5e9c3fd17a5))) (q (q (w 0x2cc3168bdb8aba 0x2f9631485d70c12 0x23622c3c5871545 0x18245d84aa38b32) (w 0x2f9e2b086249763 0x6925f4c06b0205 0x2ec43164acb9596 0x2a8a5d8c2f30c52)) (q (w 0x16440f14aa3935e 0x241e2b889068b23 0x2f425f5c16d050d 0xee436b4bd18a36) (w 0x2dce0a98b7297db 0x161a059c5f10165 0x82c35c45878a36 0x289e20a8a268d73)))) (q (q (q (w 0x295a150c5f30541 0x59c5b84a578672 0x2e9e15e8ba696e3 0x22a25b4c2b916d1) (w 0xae45cf48a982a6 0xbb615c82ec973f 0x2d4a13bca0504ed 0xad42fa4b538672)) (q (w 0x2a4e2968a928beb 0x2ca22a1c52d0a85 0x14bc4834b298672 0x67619c819c920f) (w 0xbea4e6c6d51399 0x18245ed42fb85fe 0xbcc5edc6290c5a 0xff42c785bc85e7))) (q (q (w 0x2fc610885aa97df 0x2c025f9c1710515 0x128c24e87c10036 0xacc184863a8f83) (w 0x143c28685df0ada 0x223421b835d01c6 0x80a580c4850be2 0x25824e8c2f113a2)) (q (w 0x5940b4877d0b0a 0x2fd62eb862892c3 0x2c3c2ef827b0351 0x28420d4c1ad0626) (w 0x5cc3884bf7893a 0x2fe6138828a8e23 0x3fa5fdc0e701fd 0x3b421b4bfd81da))))) (q (q (q (q (w 0x300602381a497ff 0x10c2601c6070f91 0x221c5298c058072 0x294e269851706a6) (w 0x26ba479c0d511e5 0x53c49b49af862e 0x30260ae8830980f 0x7ea605c5890b79)) (q (w 0x301446f4c0d828a 0xc9c6054c0f86b6 0x2b6428d8be51326 0x217a608c5f10816) (w 0xc5442fc33104ae 0x161c2ad83ae9827 0x2fd42f8851b17ca 0x161e31486070c5a))) (q (q (w 0x1f1630287c51049 0xcec20a865b136d 0x12ec1f68a57111a 0x264a446c4850df2) (w 0x7bc25d4be397c6 0x2fd61ed8a5697cb 0x48260ac1b30405 0x295a042c08501b6)) (q (w 0x9c408c843907b2 0x145c4434c178b96 0x3842154c1989a6 0x10744778a951837) (w 0x30643ef4c1d8c0e 0x305c145816b02e6 0x14ac27a810100de 0x30343c3879d01d6)))) (q (q (q (w 0x23445298720983f 0x1bc60b828b02e6 0x13d4075810100e2 0x234438b4c178a56) (w 0x305c075810100e2 0x206c184885e91a3 0x1c54398843705fe 0x3fc0a1813f092e)) (q (w 0x1d34604879501d6 0x4f40fd48d191a2 0x234660f88d1182f 0x189a11ac2350405) (w 0xc242b6850d103e 0x2c042e1881b0c6a 0x2313c5f1090a 0xbb2580c28d02ee))) (q (q (w 0x17c415c8b71182e 0x1382468c8d10866 0x9bc1444c17804a 0x144c2ef8b0e983f) (w 0x206c1ae856d0612 0x17c421b843b0522 0x10d2611c4971843 0x18ec40d856d127e)) (q (w 0x107c55a80e09037 0xd4c54384310bb2 0x309606a870a927f 0x233a613c14501fd) (w 0x175c2ed85f9131a 0x10da30ac5f90c2a 0x176454348cf8826 0x10ac20e84ac931b)))))) (q (q (q (q (q (w 0x1eca614c83517a2 0x6c19f47b382e6 0xd6c1ac83af002e 0x30b60d982f29857) (w 0x30b2617c1ad0c4d 0x14746174c2d82ca 0x30c61db85aa985f 0xa441ed804914ad)) (q (w 0x32c06880f70876 0x3ac6114c33890a 0x1d2a611c1ad0572 0x1d2e0a98629131a) (w 0x31c6118a530f99 0x4743144a5391a2 0x1cec3978c10823b 0x308c17f85869847))) (q (q (w 0x308e46880cf14a6 0x34407680f51119 0x514081488d8196 0x13d43a28c33111a) (w 0xbfc08e488d819e 0x308c063888d023b 0x6cc4c9488d91a2 0x1cbc28d85870c4e)) (q (w 0x31c611888d023a 0x217a08ec8d1019e 0x2cd401b85879712 0x2fd201bc2ff0242) (w 0x40c21d829100d6 0x2cd60768be8911b 0xa441ed84151419 0x121421d88b7086e)))) (q (q (q (w 0x308e0a2879c97eb 0x2acc31480370ec5 0x1e7201bc2ff02a6 0x30be3a88c11185e) (w 0x2232608c7511821 0x324066814b01d6 0x13d42438c2f0efe 0x18a46168614911b)) (q (w 0x121c446873305fe 0x4745298c110f3a 0xbfc3a5411d91a2 0x1d2e3978c088c2b) (w 0x18543f5488d8e92 0x474063888d14f6 0x2e0230ac8d1019e 0x2a940f3855b093a))) (q (q (w 0x1cec30285e9104a 0x29ec3f54a538e92 0xbcc0da8c289823 0x1dc20dac77d0ee2) (w 0x156c24e8017075e 0x17a44128aa503ce 0x294c60881b50c0a 0x234406780c70866)) (q (w 0x2d4a0dac11d0c2a 0x2a24081804907da 0x3ac51383c90976 0x13d421981451296) (w 0x6d408e8813101a 0x29ec067874a83cf 0x195a0f3c1e711a2 0x12ec544804907a2))))) (q (q (q (q (w 0xf2451384e90206 0x1f2c4a580eb028a 0x62a179c433101a 0x184c1798615862e) (w 0x6d446880d1023a 0xe8425441b583ce 0x1d4460441e7873a 0x4760da811d0f56)) (q (w 0xbce2478415086d 0x1eca3a5c2d50eb1 0x298c31287df0a7a 0x2346063899e8ee3) (w 0x10c2529c7110eb2 0x1dac1464aa5818e 0x13f23b5c1730eb2 0x2e2438944fd8d1e))) (q (q (w 0x26be2f689ae8e27 0xd4c2908af7156d 0x79c3e44af78aaa 0x1b5a608c6051312) (w 0x10a2614c28d04e2 0x2dd43a24c2d883a 0x2a62619ca7b185f 0x2dd439f4c3581d6)) (q (w 0x30e62f6876c986f 0x59c0b288c5101d 0xbf41898c38901f 0x203e219880f1062) (w 0x231629e8347147d 0xaaa61cc51b12c1 0x10d261dc5d30bc2 0x22e44344c3d8b8e)))) (q (q (q (w 0x33c0768bce987f 0x772620c0cf01fe 0x310e0d3815700fa 0x29ec61a880f0e89) (w 0x88c0a58c40986b 0xb5417f89930e92 0x31063e5880d0efa 0x732468c8d10ea9)) (q (w 0x10a20e6c4130b8e 0x174c47d8825118a 0x1d443d083130eda 0x185430982f905fa) (w 0xaf419646159062 0x5fc14948c584ca 0x1d404548fb857a 0xbf4189876c80eb))) (q (q (w 0x1db613d88f88117 0x5c1a180e1085d 0x30ac1d7801b0022 0x2dd439848f98ac2) (w 0x28cc3038c2a988b 0x181c5084a3394c6 0x31264da87e0988f 0x2f3a625c7870fbe)) (q (w 0x313611180cf0a56 0x1dc652985d90ee1 0x10bc627c3470ea9 0x18a431685d90a7a) (w 0x1c44063877105aa 0x264c626873c8ee3 0x1d943f782d505fe 0x2dd439d4c518f6a)))))))))) (q (q (q (q (q (w 0x13c45af842e98a7 0x315609f84c296bf 0x4f446a4c57946a 0x198a46acad90856) (w 0x215c2ec82f9133e 0x267e4c98bda8cc7 0x10ac2ec8ab518a5 0x4fc61f4bdb8f3a)) (q (w 0x267c0fa82b91712 0x2f145594c3f8ec2 0x31c61f873b05fe 0x1c225e2c76117b6) (w 0x37c589840300ea 0x181c0ab855b01ae 0x215c423862d1292 0x2f1418282f9057a))) (q (q (w 0x9943b0899f03ea 0x9942938b9880eb 0x149c5e0440383ea 0xa4a423c2650572) (w 0x58c0b382f9057a 0x31144da8c509293 0x2dd4446873e936b 0x209429e862f136a)) (q (w 0x40a446ca7b1062 0x3ac09f856d0a6e 0x30243d08a2b02b6 0x1d443bf879f0e66) (w 0x29ec412853d111a 0x10745434537906e 0x29ec41288f9111b 0xcfc21449b5906e)))) (q (q (q (w 0x2f1662387c89783 0x33c3a281531635 0x2c6e3f98711018e 0x1eaa4bcc9790f91) (w 0xb544c98749189a 0x20343148ab510ae 0x1d125edc77d0f96 0x1e9c182866318aa)) (q (w 0x198e3c887f31636 0x1d1458dcb750f4d 0x311e17f82f9187f 0x2636623898d0c51) (w 0x23bc5c1805701e5 0xae44c485ed0052 0x1f241e387c505da 0x302426a88250c0a))) (q (q (w 0x59c0b28be08053 0xa4a014c4330052 0xaf442b81870bb6 0x166432243c785f2) (w 0x2f8605b80e09707 0xbe447d85670c59 0x13023e4c7c90bb6 0xad433d4c47880a)) (q (w 0x30ac47c8ae8989b 0x2ba61d7834291f3 0x57c2ec8be7002e 0x30ac47c842911e6) (w 0x27ee15c89fa91f3 0x2f9e2f682650116 0x201a482c90513a1 0x4743c54807868e))))) (q (q (q (w 0x316608e87ec98a7 0x1cfa62dc1370f55 0x4dc3bf4c5d8296 0x317e23684bc826f) (w 0x1e52630ca8916a5 0x1b432d4c63901e 0x2fec5fe839b141a 0x2a244e480cf020a)) (q (w 0x1e0a5fec4850976 0x28ac31a87e5144e 0x2acc55a853d0bf2 0x133c5178bfd0e62) (w 0x167c544811d0f16 0x1dfc242878d0f02 0x4da3c1c14518c6 0x2f1a09bc78304fe))) (q (q (w 0x1d2a3c1ca890dae 0x13c05687830dae 0x1c4406381cd086e 0x7360a281731512) (w 0x73423d89891295 0x185462d41cd8866 0x73609b859f039a 0x2fd230ac14b0e5d)) (q (w 0x121437c874b81d6 0x12ec5448aa70b3e 0x73409b8145090a 0x73640787f6826f) (w 0x167c544874b0975 0x51424287b50fde 0x4de09b81cd0f12 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098844208105591415719610859524),(2,828761849185247365),(4,1805979735667294212),(6,14362534021),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,22542136016913),(20,77078356133923176916000855),(25,127557309087877),(26,98967322140813),(27,1139534411655782548),(29,7342691439533838475398),(31,5111761501465224958596606862622853),(39,391858250309730311),(47,127556637491281),(58,9335137991963873902679),(64,32644391690834856225513489),(65,55528558764037),(66,846764701413154949),(68,130857387729111),(69,9408979023553701060770),(71,68726255132717),(73,102265387180181),(76,113261375840399),(87,9076838520244573429910),(89,1085495069049110703),(105,108312969494662),(134,8043501078399339872396),(135,122608030015634),(140,51682885394454),(142,139103724535895),(155,9335137994162830057559),(172,15503908959),(173,17114833134),(174,1148557008704086178),(175,15369216133),(176,68726725271643),(189,10773132750418941878276),(190,1010196855158174857030877593632),(197,1148557009375518910),(200,810742502202318980),(201,123709957603473),(202,1026915284316102788),(203,1026919682362613892),(204,1026919682631049348),(206,17614360255194815450199064448174727207),(208,1324083581899038726),(209,1324114368627277863),(210,1324114368627269638),(212,77077581330115491655917730),(218,1139537711398051893),(220,1035925232349929606),(222,4058770141607484596265),(231,549493036447842323),(232,262470492332655769768214151186),(241,1071984270167023791),(242,56631627014151),(243,123160269340877),(244,9408979005957958082722),(247,4685909891720273322016),(249,37480611392548597035008028),(253,5838733332),(256,1062975419496824969),(257,102266259734690),(262,37480611401557445557133340),(275,1761413),(276,8043748802220791185540),(281,130298906689572),(282,860289795288826018),(283,1080995317645164721),(284,572025879535558743),(290,118210252152982),(296,9297974246605583335548),(302,9335137996364538290345),(303,846777895888355473),(307,1085468676608802961),(313,1148550411634589911),(315,6936804533563708219540),(321,1842020080779714564),(328,572017632124526614),(336,999917327125627030),(337,101167217844357),(340,104465954029718),(344,101167217836179),(349,249),(351,12148088965),(353,125906632220841),(354,68726724976693),(359,1108009767241474203),(360,563017031214342189),(366,238715522013962260),(370,67627347927078),(374,139099563638944),(375,15944260919304),(376,1139514621721690274),(377,69825095983126),(381,631422266376491896438263136413),(384,563012082607030332),(386,16980025501),(387,55529833930793),(393,140200551743650),(396,9408924946269285400736),(397,140203236196527),(398,15101198481),(400,1476534280),(414,138554573168781),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(421,178125984538628),(424,1013422629388877957),(433,1468229559387799623),(434,1468220762757849094),(435,1468229558850871302),(444,1035945575865442438),(446,572019281996005414),(447,563003284902903825),(448,56631426015279),(461,15053020595190753755202),(463,923326993851793540),(465,1107989974287294630),(466,932334193106534532),(468,55531914371117),(469,986377388634980484),(470,2150190453584401461496005454520324),(471,119860593524899),(480,981897982156013608),(481,16980254925),(482,8560320698774741164228),(483,139103590326441),(484,6510272582),(491,55531578957860),(494,62128782958640),(498,1108003719927685270),(511,7637744768020833730696),(513,1085492866602885289),(524,122608365330557),(530,8080475631340185878675),(545,122060220711062),(548,123709488226454),(549,563017030409265229),(551,2150158270771006118243477641109550),(553,441403896880578610),(601,118210654806173),(609,9999933472),(612,123709957603409),(616,14430027911),(618,15436906723),(627,968375086901174407),(628,6510313559),(633,129757741392005),(638,277332120402588641210264829996),(641,122601385639958),(646,1071984270166769830),(648,8523422683936004055175),(661,47831507435527),(666,123616465476733269268643844),(667,1148557008502587479),(668,1108003719927357575),(669,572025878461669447),(673,279807395833728110513388732462),(675,563017031214809165),(679,14315177864286972772396),(680,13429788193594314162220),(681,13429788191944442740780),(687,72846562326915467196104877),(691,1080994217999302828),(692,1135039063399170220),(693,1135037413527748780),(703,13503521126143398363182),(704,13503584177088541343790),(705,906210194089666827543739220009),(707,9334899272595851706513),(712,1148545463832322223),(714,1144046262788341966),(715,1144046262788341934),(716,1080995317645164718),(717,1144046262788145326),(718,1144045712428351662),(721,572025877991931983),(722,508963389318750249),(723,1466516),(729,68726255394893),(744,1112516666678870180),(746,1112492474403037332),(754,105011884302446),(755,39035414544391),(762,1148544360964751520),(763,103366442524819),(776,1144052860663316666),(778,89620667441185),(779,4612240016713468903485),(787,8560329672983143260247),(799,77078245480486929828659406),(802,140203706269886),(803,17114243222),(805,1751936540138848260),(806,855785095008067633),(807,1769950938648330244),(808,1787965337157812228),(809,103366442475687),(810,1751958533056086060),(811,20605184100368234123130393486312914948),(812,1823994134176776196),(813,1842008532686258180),(814,7748447747163028619411),(815,19948751844240868136501252),(817,76473413554725097258745943),(818,572024229395554336),(820,135252682383510),(821,102266461036706),(822,14899929238),(823,69825498677277),(824,2271899778577775274351287710793772),(826,3318043),(827,3350811),(829,1139536062399815848),(831,3252519),(833,3350823),(834,1769972931565568044),(835,8892375587506359509128),(836,1783483730447679532),(837,118781463224089148897263634),(838,1819512527466643500),(839,1842030525603495980),(842,7181475908),(843,69826370846779),(845,3350833),(846,14352044320389790793794),(847,19949416080169151068422148),(848,14499618272979467206722),(849,14794766178158820032578),(850,68726724984891),(851,1482909),(852,1085494518890414276),(854,69827176046639),(856,1107989974085943462),(858,122609573044256),(860,37480832969660160073408558),(861,3252549),(862,14430126215),(863,1080924390957080656),(865,15053034108739421585474),(867,3252551),(868,3318087),(870,14942340130748496445506),(871,1107989974488645798),(872,14610298737421724516418),(873,1769964137351897106),(874,7181475876),(875,342311506240749574),(879,6510329948),(881,3318109),(882,80273342496875),(883,756685010740740136),(886,1026900988382969956),(888,1134987379439861884),(889,1143994578694602878),(891,1080944183911415920),(892,8523702366),(893,103366241157295),(895,963850593599782998),(897,1035908187637710950),(900,1008886589873487968),(901,810728206269186100),(902,657604719426961424),(904,1139466234619043860),(905,1040432680536391830),(908,17114243095),(909,54429382639636),(914,6789077428895793078366),(918,132503299178656),(922,1148550411030274210),(923,486444288650321940),(929,76473819184912146277613718),(935,1108003719121903763),(937,7932991765587738935428),(938,486444289657053225),(940,454900949786730537),(941,139100369035433),(943,1823994134915096582),(945,16845930644),(947,1139543212245352610),(949,55529364168745),(950,1148557008368713915),(952,76473450430130671615123497),(953,218258158952452),(955,32039854985043497856811012),(957,454892702778163205),(967,9076843046387410583687),(972,2150098844208105591415721020260358),(978,1107986675349684374),(983,132506520920200),(985,486444289120182313),(987,1044962122311188646),(989,127008962560169),(991,7181320242),(992,9408852910117267865652),(994,17114833069),(996,9335133490565619294377),(998,139104328908948),(1003,62129655373895),(1010,8523595835),(1016,69825297096763),(1021,1148522370530853014),(1026,9076834016645147377832),(1027,88258853303950413241057284),(1029,14610330271413866733609),(1035,463924093772251215),(1036,69827377741886),(1037,609136323133165828765366542398),(1038,1148536116574019782),(1039,1071984270166614182),(1040,572025879736934462),(1041,56627600588807),(1042,17114833132),(1043,1148539965200285846),(1044,69827377725500),(1045,14094344325),(1046,15101190304),(1047,60480052568134),(1048,17114833084),(1049,2271904730338006202848682145497134),(1050,16175079646),(1051,17114833077),(1052,9076843046387410722982),(1053,127008023134358),(1054,572010485164728352),(1055,1720525),(1056,140204713017532),(1057,16980590701),(1058,1679508),(1059,16174620835),(1060,139104396026044),(1061,262470492037476332793191841836),(1062,1148519072197394567),(1063,896315842521899142),(1064,1085471976418902185),(1065,968383332164452484),(1066,1107986675349504063),(1067,16980590773),(1068,1761428),(1069,9408668237791386419350),(1070,563012082607079492),(1071,9334908288591199469713),(1072,105015844151461),(1073,12617949332),(1074,13154623635),(1075,13758603411),(1076,855785096015585430),(1077,8560127020898335375496),(1078,2515281262251981717995589676318748),(1079,69825498669118),(1080,1652879341253935148),(1081,1139532766213980314),(1082,140200081907862),(1083,572019281996005438),(1084,8855473082259450224692),(1085,572008835561537558),(1086,968375086901149846),(1087,139101979844796),(1088,1085468676608802952),(1089,135254830145686),(1090,454896551270432809),(1091,127558718603428),(1092,81917643235364),(1093,68725651243059),(1094,1876187),(1095,1148557009711120606),(1096,77077913146316737397620768),(1097,2150190453584585897409895756611588),(1098,76171182117838041390874820),(1099,623994324093810174514053849224),(1100,130300517498940),(1101,454892702644117542),(1102,11990861078954968186946),(1103,563012082606768164),(1104,8264902534729476866100),(1105,69825498578976),(1106,1126026915603955899),(1107,16912310364),(1108,1085491217603772573),(1109,76171219038349435975893196),(1110,1148555905367113890),(1111,5838733320),(1112,981902380337037398),(1113,508960090515308561),(1114,572013783364001814),(1115,53329065590801),(1116,10133700628),(1117,563017029805252677),(1118,6510329936),(1119,103366442524836),(1120,7010609525905987731601),(1121,563009333827764284),(1122,1085471976418877609),(1123,828761849185280148),(1124,69825297104947),(1125,53332488675357),(1126,1031448572636012581),(1127,116004785676310),(1128,7748118955246662000661),(1129,1126004373065261210),(1130,132506252361750),(1131,37782916774036839080493084),(1132,1148557009711120574),(1133,29139205685253),(1134,8389484636),(1135,1044961022799282309),(1136,98410317651988),(1137,1144046262788087982),(1138,68723033915421),(1139,68723436593188),(1140,9335137994713928704162),(1141,945863677914292274),(1142,9371909852130196578344),(1143,137455464104083),(1144,5839044627),(1145,1286291),(1146,563017031214735452),(1147,103915996954786),(1148,1139536614437535924),(1149,846776247694762153),(1150,1044961022799618212),(1151,1212485),(1152,1044949475913932933),(1153,14430011540),(1154,1139543209024012450),(1155,279808000370424893023302664236),(1156,60480052453383),(1157,7010591509857741045905),(1158,9408686255487759679633),(1159,572024230469492830),(1160,614087781132905173920030982280),(1161,72544367576330079193792656),(1162,9076811512392852299974),(1163,1108009218089869510),(1164,342311506978865158),(1165,14430027923),(1166,135254360244374),(1167,140204511600855),(1168,9408947495606255190178),(1169,103915527094429),(1170,60480052568102),(1171,9408947495607328972962),(1172,1107994922089595015),(1173,55617266090229096805867612),(1174,68725987065885),(1175,314470321470415540720478142508),(1176,51682885648403),(1177,15101198493),(1178,16175079581),(1179,828759099332362397),(1180,15101173920),(1181,69827377872990),(1182,563017031214735420),(1183,139103590318212),(1184,945865335302799494),(1185,1144052858179518559),(1186,2056388),(1187,1008905832266203164),(1188,139100369002659),(1189,139652338819167),(1190,1040435979876712623),(1191,563009333559263261),(1192,140200082030758),(1193,6936804533563976507539),(1194,54432134520854),(1195,1139548160853319868),(1196,69827377684542),(1197,9076843046387410083975),(1198,572025879736934494),(1199,8781690634858913120422),(1200,1085495069048594558),(1201,69827377856604),(1202,563012082741321764),(1203,1040432680938946695),(1204,1144031959606591520),(1205,9372026932528314458153),(1206,56631627382820),(1207,8449437547608159715461),(1208,1108016912322150575),(1209,563012082606833700),(1210,1148557005549879471),(1211,85771571437601),(1212,76776124679019518347542654),(1213,1044962121102721159),(1214,71335072983970160288530573),(1215,572019282331623472),(1216,101166815117462),(1217,6936718953624775065733),(1218,56631627399206),(1219,62127776063527),(1220,17114833118),(1221,15503966423),(1222,1139542662488916055),(1223,9076653869361316159623),(1224,1085495068914893005),(1225,139100905914530),(1226,1148553160883159219),(1227,69827377872958),(1228,8191322725117680476198),(1229,10847149439983603220503),(1230,1139534413132218513),(1231,139104395575458),(1232,4612194980714644938793),(1233,846777897163571333),(1234,2150185509078721687470102641188901),(1235,68725651234845),(1236,563009333827960868),(1237,508960090381459488),(1238,16980566204),(1239,17114833103),(1240,9335079425378516115624),(1241,828759099197349949),(1242,140204712960206),(1243,123314603042287727034376258),(1244,138553766846531),(1245,508967237811044429),(1246,9371914346387263750270),(1247,17594132267013),(1248,53332488708128),(1249,7584178224),(1250,140203236147369),(1251,123314529255310332684501058),(1252,572010485097168925),(1253,1148557008100319422),(1254,2292162378722577750530310229311524),(1255,12617949348),(1256,1139510223205400738),(1257,19949194611137382822494212),(1258,14094344349),(1259,1144052852139499615),(1260,1026918033095172228),(1261,572025879736918076),(1262,127008694296791),(1263,563003286043754525),(1264,32038784983802034472189980),(1265,140202162667727),(1266,114362498031749),(1267,572019281996062790),(1268,1144034165945630846),(1269,7674638256169058181253),(1270,135252682408099),(1271,122408425186410819356295234),(1272,7584178256),(1273,69826371084375),(1274,119688342092277903713206338),(1275,9999482888),(1276,67623992074276),(1277,140200350449833),(1278,17114808542),(1279,8523726935),(1280,307042983687519092713074475052),(1281,132503634845858),(1282,103366442524835),(1283,33853833920188962826453008),(1284,103915996864540),(1285,262472305868950137102397882384),(1286,277330608654923736974124138512),(1287,99515802632220),(1288,1080983771162443888),(1289,1761301),(1290,486444291670548557),(1291,14429888645),(1292,68726725247067),(1293,490918750682685448),(1294,1135025313731870844),(1295,115461875736723),(1296,508966138030718993),(1297,1085497267938148548),(1298,4685981960860659916841),(1299,745559),(1300,56631627227183),(1301,59380540940324),(1302,139100368961684),(1303,463924644199129120),(1304,224305472905220),(1305,1139543212245500073),(1306,16980025492),(1307,178126320082948),(1308,14899929223),(1309,108308808376356),(1310,9408924972660920287408),(1311,59380540940356),(1312,1026920227353051177),(1313,16980025508),(1314,846776247694688413),(1315,1468220762757849127),(1316,56631426162767),(1317,7248584771),(1318,98414478770258),(1319,53331683303456),(1320,631423775762653795970396266658),(1321,9334998312748145090601),(1322,5172623582532897679568312717508646),(1323,3763487110841554223108),(1324,108313439436965),(1325,123709488226464),(1326,1035950524204638342),(1327,563012083211083824),(1328,122601385640006),(1329,139105000104165),(1330,1148550411634221218),(1331,8892375604549595537584),(1332,69827377766429),(1333,9076766467048984592534),(1334,62128917282833),(1335,2576128491667288936085707345477676),(1336,1139548157497426082),(1337,68915560935102388437680260),(1338,572025879736918108),(1339,94569275629716),(1340,123709689569415),(1341,17114833053),(1342,9408978992763818672301),(1343,563012082741321796),(1344,15235317908),(1345,1720389),(1346,1761476),(1347,1876178),(1348,53332622811168),(1349,1085497268139466928),(1350,12876304794493026664514),(1351,563003285842878496),(1352,15101255887),(1353,309519165997544756919495245870),(1354,1720453),(1355,29139205857302),(1356,53329870954518),(1357,1148550411030347951),(1358,62128917299217),(1359,1286277),(1360,14094147717),(1361,77078356160951372085706926),(1362,1605653),(1363,69825498636355),(1364,69827377856572),(1365,5839020054),(1366,1148550411231813822),(1367,463926291520200745),(1368,70126147096801536703266948),(1369,16980476061),(1370,16980590749),(1371,15369650324),(1372,945850491023433876),(1373,139105000063149),(1374,15369691284),(1375,129757943210148),(1376,364809163479588879),(1377,131398552535110),(1378,135254830145734),(1379,1108007568553951367),(1380,1080994217999245484),(1381,30830043577577798159613956),(1382,6308945987),(1383,15101198431),(1384,15100272721),(1385,1761485),(1386,1085495067438252168),(1387,1085497268139327657),(1388,16175079584),(1389,1876116),(1390,15503909014),(1391,130857387729065),(1392,15369142419),(1393,127008962322565),(1394,140201759989950),(1395,609133602644441524198700105860),(1396,65894242622850078675615876),(1397,1071984270166909094),(1398,69826572509251),(1399,123153825849411),(1400,6510272579),(1401,1876183),(1402,1108007568822427798),(1403,139104396026004),(1404,1085495068646211720),(1405,8523427187534893187208),(1406,91816133935174),(1407,968378385436033174),(1408,2150185501824502583400235148558340),(1409,13503584177088541343783),(1410,1040432680939102358),(1411,69827377356839),(1412,8523224517305122979973),(1413,8412679160296561352741),(1414,32038674249289998237229062),(1415,1040435979876712614),(1416,72846267147482892032573609),(1417,1008926177124515936),(1418,887308094182588581),(1419,10847149439983603220486),(1420,99516138307731),(1421,1080962874132324381),(1422,1035947774888738918),(1423,3557007382),(1424,1148522921024987298),(1425,563000534513369133),(1426,1130538758749675680),(1427,1468229559052197894),(1428,262474421489161483201370275844),(1429,855787295105851537),(1430,14899929235),(1431,1107986675349708969),(1432,454892702778335252),(1433,8560118009301034123397),(1434,47831507533831),(1435,262472305979671133941301526556),(1436,9371756706103030153236),(1437,572024230469533775),(1438,3984951620871116988437),(1439,125906699329705),(1440,119687567288493311217205314),(1441,13960265861),(1442,6308946002),(1443,8523538514),(1444,1010193228196248572405989523504),(1445,4058747620857078947877),(1446,572024230469492833),(1447,1148555359906750654),(1448,981897982156111924),(1449,32040297760945562395926534),(1450,1843345),(1451,9408852888674442166429),(1452,129757741858980),(1453,1148550411030200482),(1454,69826572509271),(1455,584376917884746612275324223656),(1456,342311508388257798),(1457,17593662578695),(1458,572024229798355023),(1459,314473646348532921974772826128),(1460,103365435736224),(1461,563000534983155748),(1462,101167217795220),(1463,1085497267669303465),(1464,135254293020835),(1465,140202833420445),(1466,5838905373),(1467,5838708756),(1468,1148539962045464616),(1469,1139534412125585565),(1470,77078356160942575187574974),(1471,9408924974858399776943),(1472,981897982155915292),(1473,77077876473537964384174254),(1474,4612109407376003186714),(1475,1085498367180931241),(1476,12819202210),(1477,508963388110798895),(1478,1040435979876712617),(1479,12148039804),(1480,572024230469156911),(1481,9076870067983295496291),(1482,490925348289396781),(1483,572024230469533743),(1484,70126110063690805383889065),(1485,8892186430823780860064),(1486,11342766187),(1487,92919605493917),(1488,628947897750361596845895303334),(1489,1107986675550830740),(1490,274855635860932423614562992156),(1491,1107989424330055842),(1492,9408699764637844152482),(1493,105011884302423),(1494,74355727109850821020328023),(1495,6789190043629247545494),(1496,1139536611484385437),(1497,7010609525906457469073),(1498,2150175607069896720337864199553028),(1499,132506252320928),(1500,1139514621653581852),(1501,62129655373872),(1502,594282856124284704547885072516),(1503,123706400850077),(1504,945844991988646020),(1505,69825632911422),(1506,9335133490565753700464),(1508,55615273684231053313237074),(1509,2292174748450383325177172637827076),(1510,53329065574417),(1511,2150098844208105591414070947512326),(1512,132506654990502),(1513,1085495069048955056),(1514,1044961022799421573),(1515,855787295642869929),(1516,1040435980078088358),(1517,9372085537597586858025),(1518,1139537711465832610),(1519,1139515721233277090),(1520,810733704968315012),(1521,344397161621402962691821436104030589976582),(1522,4685909895568966672416),(1523,1148557009375010978),(1524,22542136033287),(1525,270245118056177705),(1526,418872699906048006),(1527,1085495067438088367),(1528,508967235126427693),(1529,238718270792957957),(1531,77077876451020516003250288),(1532,29139474219027),(1533,47830903455763),(1535,51682885648391),(1536,1324114368627269641),(1537,1139542662422683852),(1538,13154689157),(1539,828759099332337809),(1540,140204712976546),(1541,8892375605649106927791),(1542,6510272532),(1543,127558718603397),(1544,9408979020254294048982),(1545,9334899274245119148177),(1546,1040433780048060578),(1547,454917440850173957),(1548,15504023716),(1549,945854888264482948),(1550,9335160511064878514332),(1551,32989308690452),(1552,69822255232231323395088406),(1553,123157382332449),(1554,6641535013599545688116),(1555,6509740052),(1556,22972136493605244360753158),(1557,125908712800453),(1558,1794244),(1559,1080949679992791093),(1560,508967236468842544),(1561,9408979020246508298293),(1562,9408978949876757487669),(1563,1035913683047997493),(1564,132506654630014),(1565,116011228922022),(1566,54432134520902),(1567,1080962877085319255),(1568,628950011488500571691467317289),(1569,574471884863509415665119535260),(1570,756690505144115240),(1571,15101313229),(1572,69521499255630490960830505),(1573,69521647352037471857410101),(1574,139103523217576),(1575,887268506998317097),(1576,76472970657158217849020457),(1577,9334863241595782357032),(1578,9999933469),(1579,139100368330781),(1580,9335079420974966014039),(1582,1035913683048079393),(1583,436893149487693853),(1584,2150187987075010801421955121807366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742139,get4 s2742139 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742139 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc3ef87710f0d 0xc1462b873a839b 0x4de09b81cd0f3a 0x2f4a0e6c4cf145d) (w 0xd4c5af474b8a36 0x175c2ec82fd05f2 0x1dc62aa8a631092 0x4da3c1c1410e91)) (q (w 0x119c44e41378ee2 0x11ec25c84bb146e 0x28bc26e817916f2 0x1cc43c584cf1456) (w 0x1e543bf82ff1812 0x1e043c4874d0f1a 0x159c1d8853d0c26 0x1ecc628480f843e))) (q (q (w 0x28de29e889d85aa 0x16aa5afc15b0f55 0x1e845af856d037a 0x1e7c3a887ab1812) (w 0x14f44078a370f4e 0xbfc0a08730901f 0xbfc0a0873296bf 0x203c5af8a37178f)) (q (w 0x1dfc17f8c44901f 0x72c60081c4946f 0x1a3c0b7824b1456 0xe6c34086f90fca) (w 0x1ccc11189c90d9a 0x1e7c3a882ff1326 0x7bc51b889d0f4e 0x159c1d8853d0976)))) (q (q (q (w 0x121437c8aa7043e 0x50439e4567901e 0x2f1c16a87b305fe 0x159e29e856716be) (w 0x1fdc3ca8a530f55 0x1e444878c528f67 0x227608e8878901f 0x227416a8a5318a1)) (q (w 0x1ecc2428635101e 0x209431285d90bf2 0x4dc17c82d50ace 0x1ece62087aa8acf) (w 0x474407c2b51361 0x18a42fc890f0f16 0x20c447687950f22 0x23443884a378866))) (q (q (w 0x234440787aa91a3 0x18a43fb853d0bb2 0x203e51b88310c5a 0x12143f9890f18b1) (w 0x2272529c6290bf2 0x18b429e8a5311a2 0x17e424286350bb2 0x87452c489d8c52)) (q (w 0x25da468ca2d085e 0x7ec09e861510be 0x18e418488d1018e 0x17642fc889d060a) (w 0x121451b862d0c52 0x159e09b8567101e 0x31742b7814b0e89 0x22242174615823a))))) (q (q (q (q (w 0x93c20e8207101f 0x15b42c985ab0782 0x26dc1a9869b02b6 0x12e425d846707ea) (w 0x14f4111878d0f02 0x2de234dc8250ac2 0x1cc43bf869b08f6 0x1e544c982ff05f2)) (q (w 0xb54309874d0f22 0xbe461987a68d37 0x2ada42fc1371026 0x164c5a8841d0986) (w 0x2dd43a8899302b6 0x1d022c9c8250ac2 0x29ec5c0488985fe 0x2224436844d135e))) (q (q (w 0x2a2425c86130b26 0x158456684bb07da 0x1eca2b0c2f9104a 0x2ee22b0c56105f2) (w 0x121c2b0459385f2 0x4dc2b3869b10be 0x16a425a84e88ac3 0x209429e815b0ada)) (q (w 0x1a6c17f87828d37 0x1e522b0c85f0ac2 0x1584418469b9062 0x1764261842e8f07) (w 0x1caa3d9c3530c52 0x161c409896b1442 0x1df4316853d0ac6 0x1a6c3c187b3027a)))) (q (q (q (w 0x15862b381370ac2 0x161e5ba8a2710d9 0x12e437c8aa70c26 0x121425d81ef1512) (w 0x1a6e43c89fe83df 0x7be17c81ef023a 0xa442e280f50511 0xb5424286150c6a)) (q (w 0x210a148c2f905fe 0xa445e346158bf2 0x4dc2b081ef05f2 0x243c2e18bc883df) (w 0x7bc3d985668523 0x15860db8b0e83df 0x7ba2b3c9450c51 0x17c428441ef828a))) (q (q (w 0x243c30a897e8f07 0xbe45ba879c8c2b 0x1ece0f782ff0e76 0x7bc3d988310fd5) (w 0x2dd462b879c9087 0x125c487485f83de 0x18a42fc811d0fc2 0x1ecc09b81ef0fce)) (q (w 0x217c39d83051086 0xfc462f41ef83de 0x210e54684768f67 0x5cc4428c290eb1) (w 0x2226037828290bf 0x236a44ec06f137d 0xd7c41748d180de 0x1be440649458ae2)))))) (q (q (q (q (q (w 0x14f4063873692d7 0x18d4118857e92ef 0x10dc0288b528aff 0x14d452b49bf886a) (w 0x3fc08180c900d6 0x288644e82830872 0x1432516c4af03dd 0x145c3c14a37836e)) (q (w 0x1d0a3c1c35d09a6 0x263e13a85cf131e 0x12ec25c8467136d 0x2a36186863a94a7) (w 0x2b5c2db83e31465 0x148e2aa852304ca 0x1afe296852f0d7d 0x28ce06880cb0cb5))) (q (q (w 0x10ec1e884670cad 0x2a9e25d84b91512 0x2a9c5a083f318bd 0x1944327866100e6) (w 0x2ada039c0210192 0x9745cc43f381c2 0x148c1328527133e 0x13dc52687fa8a47)) (q (w 0x294417844f78336 0x17b413a82b70606 0x105c068865e85e3 0x2b3421b80ff0206) (w 0xfd4075843b06c2 0x28b40dd84bb186a 0x3413e83f28cc3 0x30444348971083a)))) (q (q (q (w 0x2f9c46c8aa316fa 0x17b415c8a7b062e 0x12bc21986610ea2 0x21b21f9c11d145a) (w 0x2dd451383c906be 0x25ac25d84b91512 0xd7e1f98613159a 0x28b425d83eb0a45)) (q (w 0xa443d345238ea2 0xd7c3d582b90a46 0x30da1afca2d07e6 0x2f942c343f394f6) (w 0x12e454483f31002 0x1fe43d087b90976 0xd7e08e861306be 0x124039841713a5))) (q (q (w 0x3fc21b843b0042 0x305a039cacd0206 0xd7a1f9c8db02f2 0x3ac039435f890e) (w 0x28b40dd835f04fe 0x2ea445f40738c26 0x17b415b82750556 0x1cc3b78b9d05e2)) (q (w 0x2312039c35f145a 0x2e3c291c2f917be 0x28b41af85878c26 0x263c119862a8cc3) (w 0x5ac3f986f7099e 0x2f7c5218b3f01ae 0x198417c8a350eb6 0x2e3c51682bf056e))))) (q (q (q (q (w 0x197a119c35f0c26 0x10ec3fb8049182e 0x171c20b829101fa 0x2ef207ec3f5086e) (w 0x1d0c154862b0356 0x35c0b580fd01c6 0x2f7c5218b3f018e 0x6ec17c8a350eb6)) (q (w 0xafc15b859f00e6 0x8cc25d8a2d06be 0x1ce1af8613171e 0x1ca07ec525110d) (w 0x138a039caf1090e 0x7a2119c023004a 0xbc63098b8f05e2 0x3ac21d8a2718c1))) (q (q (w 0x35c381804117ca 0xafc3fc8801146a 0x28b41af807305e2 0x184c5c78bdd0866) (w 0x514243835f145a 0x241412a8c0a8083 0x956008834280e7 0xbc6435831117b1)) (q (w 0xd7e60c81870239 0x20d423d88cf11a9 0x12b209bc13701d6 0x20dc12c860717de) (w 0x26d2315c90510ae 0x2d743ca4661935e 0x1fee3c885370e87 0x1e443fd86610e85)))) (q (q (q (w 0x1a6c3d54743826e 0x1fee5bb87488d37 0x2b442d6486b860a 0x21aa30ac56f0c2a) (w 0x1c4429b869b16ba 0x198c3e680c70e86 0x1fda435c13703de 0x198c435853716ba)) (q (w 0xe1229bc13703de 0x185202dc38f00b6 0xa3414485c91696 0xed408b46638ade) (w 0x10dc301819d025e 0xdf44878877086a 0x132c23d813d12d6 0x27cc2d483eb0982))) (q (q (w 0x164c30a824b0ade 0x26343308bdb0cc6 0x159c31282d50a7a 0x2a1c20985d906a6) (w 0x7bc29b8adb018e 0x1cfa08bc1370e86 0x1c443d0830516ee 0x1fb43c587cd018e)) (q (w 0x1e82097c117026e 0x176442b8ab5186e 0x45e08b812f150e 0x1f2417c834d0acd) (w 0x10403a8116825f 0x211c5cc899e80eb 0x18aa09bc11704ca 0x20d412e81371292))))))) (q (q (q (q (q (q (w 0x45c21985270816 0x2d743f5407580ea 0x1043f384331822 0x2d744bc413780ea) (w 0x67649c882d178a 0x30fa12ec0290ff5 0x54c12e827f16ba 0x1f340638029033a)) (q (w 0x4dc014812f0d36 0x10ea014c075022e 0x24c203ac0ed06c2 0x5440c94137882e) (w 0x67657687c282a3 0x62454385dd01f9 0x45c01483c7127e 0x9762518bf68053))) (q (q (w 0x14de3b48b7b186d 0x23ec33586fb0405 0xbe442b85db0c12 0x1da408b85370f42) (w 0x45e01480410fc2 0x14de075813f0205 0x4722b3c31111a5 0x1d8408b81ef17ba)) (q (w 0x47408b40418082 0x69611781a483df 0x1ca2c9cc4d03dd 0x2524097851f0816) (w 0x164c0f78041022e 0xadc2f883a280e7 0xdcc1c2412f835a 0x30b406b834314f2)))) (q (q (q (w 0x63c0208a77150e 0x13ac1af856303de 0x30641a9851702c6 0x10608b807309a6) (w 0x1102039c6550d21 0x157c10141178942 0x182c30680b30a12 0x16145328b4f0bae)) (q (w 0xd1c1c241ef862e 0x176408b42b78d2a 0x1fba08bc5f3123e 0xdbc15b835f95e6) (w 0xade3ea86bf07d6 0x137c0b98a410f45 0x145c3f1878d0fde 0xdbc15b81170a3e))) (q (q (w 0x20343fc85310a5a 0x23dc19642b78faa 0xadc15a8a650636 0x20343fc876f062e) (w 0x1fbc0b986d48747 0x1dbc15b81ef0a2a 0x1f5440687f90be6 0x164e25088828abf)) (q (w 0x1b942ebc0df12dd 0x183613a80ef01e2 0x1dbc15b851d03dd 0x1fe43ea880d0be6) (w 0x1e8a15bc55f0f1a 0x262a15bc2b70746 0x14bc27c43a38942 0x17cc220835d0a62))))) (q (q (q (q (w 0x29aa2afc41b0942 0x13e427d835d0336 0x18562f985310a5e 0x18ae58f815f0e81) (w 0x38c315860d0f45 0x183607780f10dca 0x9d452080050f19 0x1f5407780f10dca)) (q (w 0x20bc02486d6800b 0x3fc06581030d2a 0x18343f780050f46 0x1f8c30a80e3028a) (w 0x1f5429783950abe 0x1e32002c2b7101a 0x12cc3d181730572 0x14b45158695068e))) (q (q (w 0x229c237874106be 0xadc3ea80051012 0x1b4c068868a800b 0x22dc5e680ad0c9e) (w 0x14c41cc81f10a66 0x11ec4c4435f8f7a 0x6841af83f90976 0x1b2c36386830dba)) (q (w 0x13ec02983650d8a 0xe540f6839709f2 0x203400285310a5e 0x13da002c59f056e) (w 0xc5c07180ad0da6 0x6840e081050206 0xd9436286cb0d06 0x270c27c84fb00a6)))) (q (q (q (w 0xe5c29980051006 0x14c4297839903da 0x160a282b7101a 0x1f54002855f0fc5) (w 0x18ea002c2b7101a 0xaa4150830908f6 0x4b409880fe815b 0x3bc11386e4825b)) (q (w 0x4c63ea866d01e2 0x14098847b0df1 0x29241e98c3c8263 0x118c16580928543) (w 0x18a4303841d0856 0x196a049c4c50c0e 0xade1cd80e501d2 0xae443442cb91b6))) (q (q (w 0x59c0b485e286bf 0x12ce03282b288c7 0x2be5c480af0405 0x66227bc49b0125) (w 0x13960ee81d509ca 0x9042ca8a630805 0x342728077012e 0xc9c4c981a710d2)) (q (w 0x18a431282fd063e 0x215c1d385ed0be2 0x157e0aa84f70c0e 0x9f4272807701e5) (w 0x69c43482ab001a 0xbf418f83271326 0x139642b86290c4a 0x2a1c306c4d51839)))))) (q (q (q (q (q (w 0x1e1406780268c2b 0x9e3cd87390e3a 0x13940aa813d10ae 0x1852272c60709ee) (w 0x215c272811d083a 0x10401344e58c0e 0x181c42b84e50abe 0x9e0aa813d09ee)) (q (w 0x1d72272c49d13f9 0x13dc013855f8082 0x9c1928628804f 0xb545f140278c0e) (w 0x1d74082806b0c52 0x215c3cd80cf0f5a 0x1e143038131027e 0x1ce427b875d05da))) (q (q (w 0x2ad4020802709ee 0x100c4cf40278c0e 0x33c0fd43258a46 0x1856335832c8807) (w 0x9ac32989ad0555 0x6345c4832d11d2 0x2674521827505f2 0x19ec3098b8f056a)) (q (w 0xda42204625856a 0x106c1138c1a8c57 0x21fc41683ae8ca7 0x2a1432982ff02a6) (w 0xcfa330c0190eba 0x2b4c35e82291236 0x9c20d8a85044e 0x33c01b87388cc7)))) (q (q (q (w 0x1f443888037818e 0x1984331879b0f0a 0x198e01380410c4a 0x127c5628b2d15cd) (w 0x17cc20d822711f2 0xbfc6098bb08cf7 0x4fc0a187390e3a 0x4f40824683820a)) (q (w 0x19ec3cd80370d06 0x2d5438e4037804e 0x19ec3c2803700e2 0x18943308663004e) (w 0x2a5a01bc041004e 0x264c434862581c6 0x1ce415c8663863e 0x1e6c176813d177e))) (q (q (w 0x2e2430a4683878e 0x18b431485630c12 0xf1c330867b0d06 0xdc15c8041004e) (w 0x1f4c3128b04878f 0xcb418486370ade 0x176c2fc86090cd6 0xae40f486290fba)) (q (w 0xbb409e8bbf0e72 0xdc3ae83250fb2 0x1e6c3318041078e 0x4f45df87390572) (w 0x10401b875d05da 0x2f7c5eb89d083d3 0x1d740f482f90eb6 0x7a601b82b90082))))) (q (q (q (q (w 0xbe4291887f0f91 0x6a192c613171e 0xab424f831f10fe 0x194c13e80ef165a) (w 0xc943308bbf05da 0xf1c0f485f3150a 0xdc15c8041004e 0xc7c4348992804f)) (q (w 0x127c31540378572 0x2cb4019834283d3 0xfec1b481e91472 0x3052192c49f0be6) (w 0xf1e269851302ca 0xc82291c30d1721 0x116c255432180e2 0x18ea221c443088e))) (q (q (w 0xcfa22dc4890aea 0x3fa2b1c0f101de 0x10a2010c1030042 0xb7c5f546099856) (w 0x11c02484fe8c2b 0x312312c1e50206 0x108e211827d01de 0x18ae1a083430881)) (q (w 0x154e34786fd0aa5 0x752329c3f11375 0x2dc07946618302 0xaf447b82768cc7) (w 0x5940b4850e84ef 0x19ee3ae85ef06de 0x1a0e25384a516a1 0x1a22345c0410f35)))) (q (q (q (w 0x1f5c10383650d8e 0x712348ca2b12fe 0x1a560b78a2b0416 0x1a6e0b4816512bd) (w 0x181435fc41b08c5 0x1a6e1b7869a8da7 0x255a369c5eb0da5 0x155427846dd8c0a)) (q (w 0x221a37dc16902c6 0x1bf60b481630a42 0x128c24e8939075d 0x283c14c4743898a) (w 0x58c47e475b8ea2 0x7dc276856902d2 0x29123e4c16902c6 0x1cc12747cd85ee))) (q (q (w 0x212c162875a80e7 0x187416a846f08d6 0x58c00a81670c3e 0x262a3adc76f0eae) (w 0x150a3fdc69b07d2 0x21dc3f2822d0c02 0x133c1be84dd0c6a 0x2bcc21486ed068e)) (q (w 0xf3c20d875708f6 0x643fd87030ade 0x11021bec015001e 0x106c1b4837d0be6) (w 0x10437f86d30efa 0xdf600a8019001e 0xebc30385f30d7d 0x10437f8ad306fa)))))))) (q (q (q (q (q (q (q (w 0xdf600a8019001e 0x1afe27d8a4709f1 0x188c2378a090531 0x31c369c16302ce) (w 0x215e3478a308ff7 0xdf43bc853f0ff5 0x1fec16a82988ff7 0x31c0b181670ea2)) (q (w 0x138e47f84e28ff7 0xa14435c8ff1185 0x1de429f87fb09c6 0x2862271c0c706fa) (w 0x14d41cd87fb88ca 0xec455b8413102e 0x1c0c278853d0ad2 0x2af460c83530eba))) (q (q (w 0x640fb80d10196 0x5a40b18015001e 0x31c3bc876f0eae 0x188c2378a08902f) (w 0x5a41a984f10a7a 0x59c14c82d50ef2 0x205c3a8887782c6 0x167c06384e30eca)) (q (w 0x28843ae44e386fa 0x17f457983ed136e 0x52c30e84bd0b86 0x13c4507853d08de) (w 0x1494373835310ee 0x5a40b1859f0f92 0xdf43bc876f0eae 0x1f2600a8019001e)))) (q (q (q (w 0x18662e286190511 0x16ac1f682470eb5 0x186416889070b52 0xb143ae84e908ca) (w 0x14f42b483b115e6 0xd4c38186e709e2 0x7dc2cf8c1901fa 0x1de43ab816902c6)) (q (w 0x1f2438584e306fa 0x1d9400a8019001e 0xa6416a86d281fb 0x1df21d8c16302ce) (w 0x11bc4b182b512a2 0x5940b383b1141e 0x1b9c39b8751002a 0x1de427180fd0a7e))) (q (q (w 0x5400c800f06fa 0x98c15c81d48763 0x3c0b281630e1a 0x19c1d880150032) (w 0x15a40a680fe8ad3 0x39408084e301ca 0x147c3b4461989c6 0x11c02481d9130a)) (q (w 0x19c386865f04c6 0x6407f8101029a 0x5940b18015001e 0x271a369c1bb0eae) (w 0x29b425d85a908ca 0x196c2b483f506fe 0x1dbc3ab804501f2 0x14fc1d886190da6))))) (q (q (q (q (w 0x138c07e837d0ef2 0x15a60a281048763 0x15a21d8c4e30762 0x3f429f83b10466) (w 0x3f61be877909c6 0x1d92119c49f1589 0x17e41d8c93d15e6 0x17ec1d844e38ef2)) (q (w 0x1de416a85eb0efa 0x138c23143b186fa 0xdf416a841b0762 0x1d9429e8b5886fb) (w 0x721d8c93d0c3e 0xad414b80c716ee 0xdf43ae816302ce 0x118e00c8015001e))) (q (q (w 0x59c2318c550531 0x64007801d02c6 0xad45024463802a 0x3c23186ff06fa) (w 0x1f321bec0150032 0xdf61be816302ce 0x196420a848f17fd 0x34406780cb08e6)) (q (w 0x58c1d844638dc6 0x1de43be85fb02d2 0x3cc15943b18082 0x5940b38bab0be2) (w 0x1043bc877d0866 0x138e3b480150032 0x29bc35684c90b59 0x15bc4ae854708f6)))) (q (q (q (w 0xb64397815309c6 0x17ec1d882df05c2 0x1d843b787570efa 0x1de41be870b01fa) (w 0x5400c800f0082 0xec40a987428763 0x721d8c0fd0ec2 0xdf438583b116ea)) (q (w 0xec600a8019001e 0x7a42cc83170c89 0x128420d81fd1316 0xec437f859f0bd6) (w 0x1d8400a8019001e 0x2bcc37f44c981fa 0x3c00c80150762 0xc34029869089c7))) (q (q (w 0x15bc41089e7124a 0x296c2cd869b0e06 0x14fc162876f03fa 0x24f4170872f02a6) (w 0xec437f84e30dda 0x167c264877d0bf6 0x9c3bc837d0e16 0x1d8400c8015001e)) (q (w 0x1ad41c340fd81fa 0xd0c5e041fd8882 0x1b1c35f437d81fa 0x40c03381fc8763) (w 0x1cda0fec44701c6 0x5dc4fc44c98a7e 0x212a271c2d105be 0x11a416d82e3172e)))))) (q (q (q (q (q (w 0x58421a456988e2 0x126c5634619882a 0x178c230801a8d23 0x25ba230c4d306ea) (w 0x225234dc275056a 0xb8c30f43c5878a 0xc7235ac68f1526 0x286c30f431d8822)) (q (w 0x2132124c2e30492 0x24f2208c275056a 0x17ec4b18b3b0ad2 0x32c32745698a7e) (w 0x2844008837c8da7 0x1b8e2028a790036 0x12f23a1c88b1109 0x11bc274475b88d6))) (q (q (w 0x1f364b288148f93 0x205e06782e10519 0xffa426c03d1809 0x95c49143ff829e) (w 0xf401c842c84af 0x14241f48440885b 0x3bc4de48778bde 0x2904216819690ff)) (q (w 0x65e3ca841b0866 0x10b62f783751229 0x10b456989dd13d1 0x65e20d81970fd6) (w 0x1fdc20d8a3b0851 0x65e0cb880102d6 0x240a216c96d1001 0x2bcc0cb4887807a)))) (q (q (q (w 0x233e2b58b6e832f 0x1bcc05d82b91609 0x106c2f7844706ee 0x5ac2168859007a) (w 0x2bcc0cb83470fee 0x10b621687f6832f 0x1df401e8563032d 0x65e3e68812807b)) (q (w 0x1bca01ec03d1509 0xaac3e6c5f70356 0x234e13a877d174e 0x65c08180671101) (w 0x234c40082a7027e 0x6143fb8b89025e 0x5ac3be818702fe 0x1d2415a80e30082))) (q (q (w 0x31c539412f8d4e 0x9d4006819796ee 0x4bc3538749056a 0x2ada097c03d0fba) (w 0x1bcc03082ab0ba6 0x2e245bb80c715c2 0x1df4097818d031e 0x1a9c3a482b504ea)) (q (w 0x1eda097c03d0fba 0x30437948d389a6 0x1eec5c48063171a 0x3063be81830572) (w 0x2fe05b80bf0235 0x1bcc02b805d014d 0x86c395814f017e 0x1e540c883210426))))) (q (q (q (q (w 0x38c5ba87490182 0xffc04c40bf8f56 0x7d4109821b014e 0x64415c88c08133) (w 0x50c39580991712 0x40409e8067001a 0x1d24071877d01fe 0x10440a87ab102e)) (q (w 0xf2204cc16b0fba 0x1fac395837f1652 0x2e7c09e8153029e 0x6640c880bf1002) (w 0x205c3a4880d0efa 0x289c0b58041102a 0xf4436840a78f56 0xdfc1e486510976))) (q (q (w 0x1fac39580691296 0x4f40a9814f0206 0x1f7451387cb101a 0x38c053821b0242) (w 0x10440a88170e92 0x32c063816b0fba 0x343d5809901a2 0x2dac1b08bec8133)) (q (w 0xae45c68801085a 0x9c4136828d0312 0x187a053c16b050e 0x196c05fcb6b0d86) (w 0xf640538795009e 0x172c13881190872 0x5ac3e582870b8a 0x38c3ee8041102a)))) (q (q (q (w 0x8645c482d50f56 0x7c3be812f0132 0xf6405f40a7807a 0x46406884390a6a) (w 0xa342e285cb04e2 0x30440080bf850e 0x86405381990322 0x4bc3d5809905aa)) (q (w 0x20540b587cb01c6 0x26601e87dd0082 0x3ac25d8ac10275 0x4f44a583090e56) (w 0x1f745cf832d180e 0x1df445487eb04ca 0x22cc39540a78572 0x2e7c09e814f1296))) (q (q (w 0x1faa060c8130efa 0x1df405380c1177e 0x20543d588170e92 0x29e0b587dd0082) (w 0x29c10c8baf1245 0x205c3a4877d0572 0x1f7402088150f56 0x3dc05f40a782d6)) (q (w 0x2bc0cd8801038e 0x31c21785d30566 0xa345c48b1504da 0xb5410c82eb050e) (w 0x205c3a487cb0efa 0x5ac02088150f56 0x3ac19040af8f2a 0x46e0a7872b0183))))))) (q (q (q (q (q (q (w 0xd40c880390241 0x1d2408d8120825f 0x5ac0208815102e 0x1c40a181048433) (w 0x103405542eb8f2a 0x4044a580670fd6 0xbac39580eb0232 0x84c10c80c70516)) (q (w 0xd4057811b025e 0x205c3a480a70f2a 0x10440a816b0f56 0x174c55c40358fba) (w 0x3fc0638ba3118e 0xad413a80eb027e 0xd43ee86a70e92 0xaa447b87cc814f))) (q (q (w 0x5fc0c28b8910d2 0x26401a82b5014e 0x1b5a01ac03d0efa 0x107c50f403d8776) (w 0x29e4a589de8133 0x185a057c49b15e9 0x101444b411b8b82 0x4be1ab84f3071e)) (q (w 0x84e20f80d70855 0x81e10482070519 0x86611483690021 0x244c3204229985a) (w 0xdfe300890e85d7 0x1b1436386a113ea 0x10b600580e087ff 0x1006200840916a1)))) (q (q (q (w 0x102607880ef0e15 0x3060aa80c10e2d 0x131221cc53f1449 0x1e843d3895d08f6) (w 0x2b64219868b0f52 0xa42279c77f0182 0x125c3d087a70572 0x185e2b6893a8a6b)) (q (w 0x125c29a8265170e 0x10cc34587a909e6 0x2a4c239861c89e7 0x1bac186830b0d6a) (w 0x17ec29ac39b0d46 0x16d412c859c8d87 0x1bae5488b508b6b 0x8de32082370659))) (q (q (w 0x16fa3e6c83f16a1 0x95c12f45b58b6a 0x17643214257926e 0x21a62038a6684bf) (w 0x225e12c899311d1 0x1114454c45d0bc5 0x10ac05dc0b70176 0x22ce26985ef0836)) (q (w 0x1c2a268c37709a1 0x106c45984d1152a 0x21da268c41b0c12 0x106c26883750a2e) (w 0x1a0c413437589a6 0xfec4ee8b5089a3 0x21de5618648904f 0x1e72459c0c71205))))) (q (q (q (q (w 0x1a2a27bc68b09ee 0x2b4c34148c195e6 0x23a624688bc91ab 0x134c28b823d0a1d) (w 0x16542cd85ef06de 0x106c56984d08b2b 0x1a2a47cc68b09a3 0x2b4c34548fd8836)) (q (w 0xdf41f08b4291ff 0x17cc35e891b0882 0x1a2c5a887510432 0x167c4608c0311fa) (w 0x223a1f0c68b15a6 0xec43948fd8bd6 0x106c56984290432 0x216434583710ea2))) (q (q (w 0x42409a403b8d16 0x6844cd8003011a 0x14f4559400389fe 0x444001816f09be) (w 0x1b44339867f0c1a 0x2a242be892f0d46 0x11344178a2f0fca 0x1e5c25781470956)) (q (w 0x133c1b4835d0f46 0x23043cf836f0f42 0x1a2c21e847b0e2e 0x23fc10c40038c5e) (w 0x1a2c3a8800309ee 0xc47c87aa8007 0xe01d868b087e 0x16f42ad837b0451)))) (q (q (q (w 0x103c3a882690b76 0xf843d3856d0006 0xd74460879f105e 0xe345836f0f42) (w 0x1baa01dc19b1309 0x1a2c3ce84f711fe 0x8fc3a88a70811b 0x181434588fd1396)) (q (w 0x1a2c3d588d50f56 0x12ec1f58b42828f 0x110c078870b028a 0xc34585f31236) (w 0x51c046862f095e 0x8a61348b2a8343 0x2340a3848d0341 0x1af45a1870a811b))) (q (q (w 0x1e9c1fe80031236 0x106c046868b07c2 0x15fc31c40038d16 0x18745d2893a811b) (w 0x17ec40c88290582 0x115c05881d0828f 0x9f407782ae8343 0xd4c43241d18be6)) (q (w 0xf8620d86bc86f7 0x309221ec4a10989 0x11ec36f443f81b6 0x51e0a581468887) (w 0x12e222bc48d0dbd 0xf8421f4147828e 0x51a2bfc73309ef 0x13dc42c414788de)))))) (q (q (q (q (q (w 0x10b6009842c89ef 0x19b2306c5f30889 0x31c336c0ff01c6 0x13dc399814b10b2) (w 0xe00187a88cff 0x1ccc33f847b028e 0x2d4233fc7a309ee 0x19b224fc49b093e)) (q (w 0x127c42c80c7027e 0x15fc569867f0f3a 0x248c195449f90b2 0x127c21e87aa8aff) (w 0x19b609e8c23087b 0x19fe399846f0005 0x102c5a8860b0c7d 0x13041ef8405104e))) (q (q (w 0x1eac2f584a1158a 0xd6c48143df893e 0x1e7427b867e86b7 0x8fc44744f787be) (w 0x18fe302864314e2 0x2b722cdc23f0b35 0x2aa2321c3550ac6 0x1b4a326c97f0c9a)) (q (w 0xf44150467f81a2 0xb2410a82348543 0xb264be83cc846b 0x1e6c1e6c0cf0e71) (w 0x1fc411888708d47 0x123c4f98819011a 0x941a5448f8bf6 0x39407486508da7)))) (q (q (q (w 0x11e41c9847481cb 0x17c41b9878e8727 0xa5414f865c88eb 0x8fc159429f84ea) (w 0x78e2f881b303c6 0xf9c47189910035 0x22b430787b70a16 0x134c13a841f0bc6)) (q (w 0x7e40ff80190be2 0x7e406b829e83f3 0x107c2f182cf059a 0x7e613a84d30be2) (w 0x13b410f80d70531 0x134c0d98203031a 0xa7e0fc801904ea 0x18f427685590b35))) (q (q (w 0xabc2f18203051e 0x2dc05e81e30566 0xf9c0fc801904ea 0x134c14f850b0f6e) (w 0x87c14c428f8be2 0x2502166c18d09da 0xb3410181e30186 0x7e414f87b7051e)) (q (w 0x9d426980130032 0x3f437e877483f3 0x13bc46f833e851f 0x6dc1a0818f053f) (w 0x7e4269850b0a12 0x1bda167c5f1051e 0xa7c0c7847986fa 0xb3421384ee831f))))) (q (q (q (q (w 0x18f418985e3031a 0x18c0f182b311c6 0x134c0c781b70f6e 0x17c414781f904ea) (w 0x16c41c2418f859e 0x2f541a9834109d6 0xa3c167818f08ea 0x1e3a0c7c1f909a6)) (q (w 0x1dd20f1c5f106ee 0x3cc15741f981fa 0x9d42f882b51252 0x2c3c18a88f6853f) (w 0x9d415a829f0bee 0x63c28a81f90a0a 0x11841ac842e853f 0xd6c1a080ef1632))) (q (q (w 0xa7c1bb841b109e 0x14540fc82750be2 0x25c41e3429f831e 0x218c46382e911ee) (w 0x7e413a85f1056a 0x35c14f818f0a2a 0x23dc0c689ce859b 0x7e411f82cf9712)) (q (w 0x17c40db85130a2a 0x1ac40c7829f09a6 0x8fe2f881b704ea 0x8fc23c80df0d35) (w 0x63e166818f0a2a 0x184211fc0f112cd 0x218214fc8e303fe 0x21743d442cd84f6)))) (q (q (q (w 0xbba1acc79f0f4e 0x30e43ba42ef819e 0x1484276437781fa 0x1dd40b481630aaa) (w 0x2c0c41740fd81fa 0x17ac2c94163930a 0xf1e15c8b2e82d3 0xc5c4e284a11705)) (q (w 0x21da213c5f3078e 0x24ea230c5f90b82 0x7e2276c8190462 0x1bec0fc450592c2) (w 0xa627a80288a27 0xd7a21fc0dd087d 0xbd447d435f862a 0x139630584e48aab))) (q (q (w 0x21a2210c4210d21 0xc5416745598a42 0x7be2f681ee859f 0x13f22a9c52d0aa5) (w 0x7d45cc44fd8a5e 0x166e0658bf88b27 0x4ba2d8c3b510d9 0xae45c6412f80f6)) (q (w 0xae40eb45e39712 0xc403f460b84ca 0x109613e84248c1f 0xe6a308c3130d9d) (w 0x39c141869f0f7e 0x299451e40ed81da 0x1ad423989628507 0x1ba41cd85fb1526))))))))) (q (q (q (q (q (q (q (q (w 0x2abc3f044738d3a 0x2e24155463d8fbe 0x145c41c465d856a 0x2ad2348c5ef09a6) (w 0x1a6e4168b1d0c0e 0x12fc04983fb1639 0x24e49983c30d36 0xfda1e1c3d90a75)) (q (w 0xed61da839b08ca 0xf661ea83d31275 0x1e4a014c0290e8d 0x8c428044bf8082) (w 0xa7412f422d845a 0x97e250844903d2 0x61c161866b03ad 0x99c408429d857a))) (q (q (w 0x2e343ff89430522 0x17cc3ed8951102a 0x2c9413542678556 0xccc197821505d6) (w 0x9d443e4215862e 0xb0e0d8824084d7 0xbc2175c2fd14f9 0x19ac33042f1835a)) (q (w 0x41217ec3111712 0x1d6a197c0ff1112 0x11f41cd8501936e 0x15aa0bec17d0906) (w 0x1302110c2210796 0x30456c43cb8942 0x152c1d48aa888fb 0xf8421f8abc8753)))) (q (q (q (w 0x1c140b186708907 0xe427841638d9a 0x2af41a984cd17c2 0x16843cf86bf0906) (w 0x1b44363816311ea 0x1874108853d076e 0x10cc3cb87a30c42 0xc5c2304039893e)) (q (w 0x1e841ae84810072 0xf4c4c588830882 0x13dc22184b9097a 0x127c3d585eb0836) (w 0x131201cc0030cda 0x28da0b1cbb70f82 0xf4e2b6887906e6 0x5d42fe87770235))) (q (q (w 0x14fc4d488f50c46 0x202c2bc8a5e8887 0xd2c35b86bb0caa 0x5bc0ba85ff0236) (w 0x14fc4d488f50c46 0x70c1ee411b8722 0xd6426f84351232 0x167c26b85c10b86)) (q (w 0x14fc3eb83910c26 0x274a1a5c003166a 0x5d40e18105022a 0xcbc36086d288c3) (w 0x120659a86d71232 0x171c23083dd0869 0x24f424084dd12e6 0x1e6c59a88f10696))))) (q (q (q (q (w 0xe443eb811b09ee 0xc29f87970f46 0x258c23089da8237 0xe6c2d985af0b06) (w 0x23c430c865b0e0e 0x5d429f87970f46 0x16ba1a5c003166a 0x5840e186a10b66)) (q (w 0x1b1407381370206 0x2cd41a5836714ae 0xc29f87970f46 0x1e72073c1750236) (w 0x262c01c87ab0942 0x5845a941c3893e 0xf5c24088f1026e 0x2cd407389a912e6))) (q (q (w 0x14fc3cb87a30236 0x1e840e1879b0006 0xe421e879c81cf 0x70e0a280e68237) (w 0x17f42ff80ed086d 0x1a040d240ed8b86 0x14407c86590392 0x2cdc2288619086e)) (q (w 0x110c076893d0226 0x297c2d785b307aa 0x14fc3cb87a30106 0x1e6c00181370386) (w 0x3b6073813d0236 0x2d1207cc3170661 0x3e416a893d0b86 0x15a43f889e081f3)))) (q (q (q (w 0x92c07c87ab13b6 0x1e8c0768243048e 0x4f408d879b0f2e 0x1e72076c00301ce) (w 0x93438b847b0326 0x3b40e180e7027a 0xfdc0a48b3681f3 0x16cc34e86d90886)) (q (w 0x58407c85af07ba 0x1e8c07381c301da 0x39e001853f0f2e 0x3b629f81bd14bd) (w 0x1f3207cc3b30b5d 0x190432285d90946 0x44e18b85ed09ca 0x11ac25e814b11ad))) (q (q (w 0x1fec3bb411b8766 0x1e5c3d1811b0a7e 0x44c3ce411b8a7e 0x5d42b685710236) (w 0x28ac2d280ed02de 0x14fc51f84390f56 0xe00180e7099e 0x2c22076c49f0f35)) (q (w 0x134593411b8302 0x19dc3638109026a 0x1994474839b0da2 0x3ac24281370792) (w 0x1e5c2fd84f50616 0x11bc23584650f46 0x121440c811d0f52 0x121425c811d0f52)))))) (q (q (q (q (q (w 0x27fa026c7ab028a 0x6b428e881f0ada 0x5bc15c8bac82df 0x4743d485f1035a) (w 0x11f43d3416f8f4e 0x5be0b7879d0efe 0x225441f884d1561 0x134c60c83530a2e)) (q (w 0x13d43bf80e70f3e 0x23bc38540e78b3e 0x1eec4468475053e 0x17c42698adf15c6) (w 0xf4c4ff41758a3e 0x5bc2cf80e70a3e 0x64e3d5811d009a 0x696075849712a9))) (q (q (w 0x10fc218834706b2 0x1e7c2b487330326 0x5bc2cf80e702ea 0x1e8c08e87a9009a) (w 0x1eac07687ab0f2e 0x2bec10b8200809b 0x14640d4818303ae 0x2542076c1ad0f76)) (q (w 0x6a408d870b04fa 0x1d44076851f0a22 0x3b615c81ad009a 0x17642098a610c91) (w 0x5be28d81ee8237 0x1343a880030f4e 0x7ba0bac0ed0efe 0x1a2c07341938a2a)))) (q (q (q (w 0x1d4402681930f4e 0x39e07681750f3e 0x5d610188ad1149 0xdbc34184070065) (w 0xc3d382730a36 0x1343bf83750f3e 0x1342076c0e701da 0x13407380ed0812)) (q (w 0x39e541885c809b 0x1872076c0211651 0x64e23584b7076e 0xf24075813701d9) (w 0x1194076c487028a 0x1e843d184e908d6 0x10cc34587a9009a 0x6a401c879a8353))) (q (q (w 0x6a627987aa8073 0x17cc3cd804d0bda 0x140a0dec0390f3a 0x87c30f89210b86) (w 0xb542df80eb0a7a 0x1eac27289fb0802 0x1d44132852709e6 0x6f401387a9009a)) (q (w 0x58a0dec0390f3a 0x1dfc01c879d0182 0x1e7402681a9037a 0xf7c3cd41638072) (w 0x58e01c879d02c6 0x127c43c89ff0f35 0x6f6075843a8353 0x70e5ab82570429))))) (q (q (q (q (w 0x1314251893916a1 0x106c12f86088403 0x139410080c10f36 0x1e7c01c879d0bda) (w 0x1e9c15c877f0006 0x6a43d5421582c6 0x6a60268163042a 0x45c2ed8369084d)) (q (w 0xf7c3ce4117923e 0x133c07342158072 0x9c3d4804d0f42 0xe43ce8a870f3e) (w 0xa42073c1630f4e 0x166408987ab092e 0x58c3d387a1078e 0x8543cd81a9009a))) (q (q (w 0xe43ce80e70bc2 0x80432687aa8227 0x14f42b280c11712 0x1dfc001879f0592) (w 0x9c3d487a10ea2 0x6a402681630f4e 0x10142ee82150f36 0x39c20e8b51069a)) (q (w 0x44a001c0390f3a 0xe07380030ba6 0x104c0758acf086d 0x1e6c00183fb01ce) (w 0xe01c879d042a 0x96012802d0395 0x1ca01cc56d0bc9 0x1362d485ad0416)))) (q (q (q (w 0x1952060c8491361 0x280437a886f0702 0x39e2678a2b0aa2 0x2ad2089c8f70005) (w 0x146c14141638ec6 0x102c58841a98816 0x82e17c80028403 0x94210ac3b91175)) (q (w 0x1de447b82770bee 0x20fc4674217857a 0x99414e833302ae 0x174c13386a70a4e) (w 0x9d42aa8b890cba 0x2042126c2bd0ef2 0x20544a1824d0522 0xaf4219827512a2))) (q (q (w 0x178a126c0410ffe 0x1d1a12fc2750aaa 0x1de412f426796ee 0x6ac10b425f8082) (w 0x10412f824d034e 0x97e3538266849b 0x1de447b8c5510c5 0x25b2133c6a70e8e)) (q (w 0x28ac411803d807a 0x5ac55b82738fea 0x97c06380c9052e 0xad43bc865d0ba6) (w 0x97e353874704ea 0x175c378841f085d 0xa5c0b58a5904e6 0x1a9c3a380c70192))))))) (q (q (q (q (q (q (w 0x25343ff825f0362 0x7d418a82b504ea 0x94212fc2670f26 0x97c5bb425181ae) (w 0xa5a12fc6a70e8e 0x3c450e8251110e 0x942133c7db04ea 0x99c1578ba30a72)) (q (w 0x97c3ed841b0be6 0x1dda128c2b504ea 0x190c1c5402b8056 0x12142d189be84bf) (w 0x9ce0388a0684cf 0x11e213bc2150dad 0x205a06dc0db01aa 0x5140fe428382e6))) (q (q (w 0x219c23c837103fb 0x106c54f85eb069a 0x1314202825c8523 0x1294508425d8996) (w 0xa7e0a984c4853b 0xb2630d8c4f0861 0xcce2f584a515e9 0xd2e3fe882f0fe5)) (q (w 0xe121acca1708f1 0x3245da437586da 0xc5c45682d28703 0x3bc1ac42d38406) (w 0x7e4167824501e2 0x1a9c49687448723 0x1f6402084871022 0xc9c62143918722)))) (q (q (q (w 0xede15a82f711ee 0xa1e9c2b50bed 0x1a9c3a242bf857e 0x204c0208811028e) (w 0x139c20887d91296 0xc13a82b51006 0xf7415f847887bb 0x17b405342bf8fce)) (q (w 0x2e9c40887450be6 0xafc1e982f905ee 0x1f9c09e800303f2 0x105c49689d2814f) (w 0x10dc613806b00de 0x121c07588af1022 0x29c3c88a410082 0x1f9c3e180030722))) (q (q (w 0x11bc44540a7827a 0x11e215fc8e505c2 0xf541a543d384fa 0x12ec2338a0d15e6) (w 0x11ec1ae84b91512 0x200c56e8883088e 0x22e420d85f30f86 0x44406781570136)) (q (w 0x11e204dc7e7027a 0x42c10c434b9542 0x354211891b108a 0x1af404d87450696) (w 0x26e05381f90836 0xf4402480ed14ad 0x4dc053c4bb1512 0x2a3c08180210876))))) (q (q (q (q (w 0x10424380eb1022 0x200c09e809b0fb2 0x29c1e4409b8fce 0x840818487151e) (w 0x158c19940a7828a 0x278c5088a9f0862 0x29c3ec82910836 0x7e407f80c70196)) (q (w 0xafc3a281451006 0x7e45cf410b9022 0x204415f87450136 0x129c14e434b8fce) (w 0xea2148c8830522 0x2bcc49787f3099e 0x2a2449d87e508ca 0x1ff423d88130972))) (q (q (w 0x17cc56e88830522 0x1f0c07180eb0fb2 0xed2148c811028a 0x24ec22b88e907aa) (w 0x196c40986db091a 0x42c065806b0c9e 0xc8407f81030042 0x1d141a587910522)) (q (w 0x5143e18803057e 0x2622085c7e71022 0x11e2148c9af053a 0x2a5425584d50176) (w 0x220c1f28af310b2 0xa4407f80e315ba 0x284c20d8ad30d7a 0x42c02087d90be6)))) (q (q (q (w 0xcd2085c7e7028a 0xa4c4d18b6913b2 0x7e41c8898111ee 0xa463f382b504ea) (w 0x1f6414ec7c91021 0x1d1406b80ef146a 0x10414e43358d4e 0x1f640788358853b)) (q (w 0x1a9c3a28335053a 0x26c08580030522 0xef42a7409b8fce 0xb7455481730c96) (w 0xb8440b852b1672 0x2532085c003019e 0x231c29488f71712 0x9d406f85d71346))) (q (q (w 0x204c478810b056a 0x27941c7825d06ba 0x7e4206815500f2 0x6ec01388110f86) (w 0x2a7c3a28355003e 0xa4615a80028217 0x42c39380710a6d 0x73a085ca9f0e8a)) (q (w 0xd2432841cf84e2 0x24bc3f98075155e 0x185454384fd0d12 0x46427684130786) (w 0x1f9409b84370876 0x3ac24b8a2713fe 0x1d140a9825d1026 0x1f0c40180031636)))))) (q (q (q (q (q (w 0x65a03ac0271022 0x9d415a81bb09ae 0xe1a0cbc6a70e8a 0xe1a032c06500b2) (w 0x194154805700c6 0x22341a98a7904bb 0x11e40cb87f3059e 0x6ec0fc82b50562)) (q (w 0x1fca03ac10b00ea 0xc245798aff0076 0xd7440987fd1032 0x246c0b4883b08f6) (w 0x204413e80ef165a 0xa0c3f9403b8836 0x1d1450b80031022 0x20fc508410b953e))) (q (q (w 0xec23c810b111a 0x9c20d81e90d7a 0x3bc23c403b8be6 0xec3ec410b81e2) (w 0x1064156403b80ea 0xdc423c827d165a 0x17cc08588130ea6 0xae40138811022e)) (q (w 0xc5c4ac881280eb 0x1d1208bc8110612 0x31400180d5163e 0x10aa062c41f1632) (w 0x107c07580c50172 0xaa40d5847904fa 0x1d43ec81170572 0x19e440340b9804e)))) (q (q (q (w 0x1894010875f0132 0x2dd409f8b770006 0x1fcc26788f30e8a 0x2dc5c68ab70ffa) (w 0xae43e1827d0186 0x9c03a87d9022e 0x3163c880b901c6 0x10ec2a481791651)) (q (w 0x28fc4b68a27026e 0x14441a384970ffa 0x2a1c21488130fe6 0x200c3538b730006) (w 0x30ec05c80e31022 0x1d43ec81170356 0x1d1205cc2b9004e 0x10ac06380b916ee))) (q (q (w 0x31423c81ab1876 0x1d43ec81170572 0x75203ac791004e 0xaac13d866b109a) (w 0xd744c2819b05fa 0x17cc03d82b903f2 0xd441198a108173 0x3162f9807b122e)) (q (w 0x31208bc525025d 0x45c3f987fd0172 0xbc205cc0270572 0x30ba062c2b90a3e) (w 0x1f641518003153e 0x1d403d80c50172 0x26c01d87910572 0xdbc019403b8576))))) (q (q (q (q (w 0x33c39b40758a36 0x26e3a487950fee 0x20d424d8ad30021 0x2e41b482328173) (w 0x146c57c40b98be6 0x2d0c2188379005e 0x3161aa800b0816 0x20d208bc36b0d51)) (q (w 0x31408b800b14ba 0x2e42058b4306aa 0x2dd400140b98076 0xe1c03f81550bea) (w 0x6a419f83410402 0xebc00b801b1702 0x102c18b84e5155a 0xe1c0338536818b))) (q (q (w 0x6c5c0833f0682 0x24d420583af002e 0xad413a8a72822f 0x3ac1908730825f) (w 0xc06781698e1e 0x14840fd80c7025e 0xaa20cbc13d0a4e 0x1ebc0d4c05900ae)) (q (w 0x231c09783a51712 0xad413a82b116da 0x4bc2018002825f 0x55409e81690986) (w 0xfa441a412f926a 0x4bc0b4c265170e 0x182a08bcad9022e 0x7d410e859d035a)))) (q (q (q (w 0x149c5c38b6f0ad6 0x306a097c02704ca 0xe3403f8013139e 0x141c47783aa8027) (w 0x87410f801306e6 0x107449a856b03ee 0x22ac2f8883508ba 0xe9c446812f004e)) (q (w 0x280a009c40b063a 0xc9c194856716e2 0x3142f880131516 0x117420584cb126a) (w 0x15aa009c83508be 0x4c2ce85b503ea 0x31420580271156 0x4e44683a7126a))) (q (q (w 0x8542a4844b0101 0x4a040c92f08e2 0x45c265831d032e 0x1f4a009c9350816) (w 0x15b4455851b0102 0x206418582491276 0x11ec38e878500e2 0xc743e8812f0bf6)) (q (w 0x139444687dd106a 0x1eb420583a7089a 0x9c3ed89350e72 0x11c423489a48103) (w 0x3164b18a2b147e 0x90c15480390b75 0x1c41c381cb00ae 0x1bfc38e836d00ca)))))))) (q (q (q (q (q (q (w 0xad439682b102aa 0xd1c26d88170006 0x1d7401387db0816 0x14f43c289350e72) (w 0x163c04a82c28073 0x1bfc18f88f7064e 0xad439682b1117e 0x2abc4b6800302d6)) (q (w 0x22aa032c7850eba 0xdb41f3807f0f5e 0x1943e940958816 0x1fc02c87d117a2) (w 0xe141c6834706a6 0x5a42058027012a 0x31204acad902aa 0x1f443e980650072))) (q (q (w 0x149c290851b0f0a 0x1eb409887dd012a 0x9c3ed89350e72 0xc5c5564039879e) (w 0x4c04088b10072 0xe12009c0b90076 0x3c407785630682 0x6c19f83848073)) (q (w 0xe40578219002e 0x862032c5f3064a 0x17cc077891b015e 0x108422480168103) (w 0x1fa04ac5f301e2 0x146c1a0891116aa 0x20419f85270a42 0x19604a840b00ca)))) (q (q (q (w 0x7a41d7849b1069 0x4c2f980650836 0x4e05c803b0576 0xe7a032c51b0cf5) (w 0x1044079409581de 0x211405b8be1095a 0xe841ce8935188e 0x38420f883e815f)) (q (w 0x311c42284ad0c8e 0xe8456980af126a 0xec05c8013073a 0x11a41d4884a8027) (w 0x2be45a830b08e2 0x30205cc6a70005 0x30615a858705f2 0x212a062c2b910a1))) (q (q (w 0x10aa08bc30b061a 0x4be20d86bd141e 0x10ac109884d0685 0x9d415a8a0f052e) (w 0x22040ca416988de 0xaa461d8057156e 0xa5c5c488f70362 0x9d415a88c7052a)) (q (w 0x2fec053400b8016 0x2c06380eb028a 0x1cbc097873902d2 0x115c23786a70e82) (w 0x942005c0030076 0x85a097c7db049a 0x17cc13a84e7078e 0x2c12882b5025e))))) (q (q (q (q (w 0x26cc414400b8006 0x2adc0ca41699032 0x2dc2fb8297174e 0x18415a87090186) (w 0x30e13a87610cba 0x133c45a877709c1 0x5ac3f0847108d2 0xa5c3ef894d1052)) (q (w 0x37c2eb82d511ee 0x1cec061801f1346 0x1f8c3d882b50d4e 0x9d43b08b8901c6) (w 0x3bc50b8708803f 0x1974030801f0f9e 0x254a00fc76104ea 0x1f3a061c275056a))) (q (q (w 0x1c240788061175a 0x30c4d18275056a 0x9d415a801f05ea 0x2ddc353873a803f) (w 0x1f3c15a85d5018e 0x185c12040618be6 0x2adc53940c380ba 0x5a40578818832f)) (q (w 0x149c45083b7099e 0x30c38480b7032e 0x1ec413a82b5092e 0x280c3f080e30fc6) (w 0x1d8447b822305d2 0x20ac00182f70e76 0xa9415387cf00c2 0x7c2e985f30be2)))) (q (q (q (w 0x35c384401f8006 0xaa40d8882b032e 0x1e945c4835f0ba6 0x9d415a82f511ee) (w 0x220c3e740af8ec2 0xc2440c847b092e 0x7c05780610cd2 0x4c01d800b0fd2)) (q (w 0x29940dc400b8006 0x1c2200fc32d118a 0x2a40f3807901de 0x16ec29082210ad6) (w 0x8ec0ab840f0b7a 0xbd447b83270b1a 0x10444a8801f05ee 0xc5c18c87350c8e))) (q (q (w 0x9d415a87610fd6 0x79c03c809480c3 0x1484110856b0152 0x55c20785bd0b76) (w 0xad418c87350c8e 0xba450182f505ee 0x23dc11e823b0362 0x1534342407982ca)) (q (w 0xf6c2c087010d42 0x17042fe84fb09fe 0x11bc3118621134e 0x1f2c40a87491002) (w 0x88c4a68079101a 0x66c0b288f71712 0xb540308275056a 0x1f7203cc2f505ee)))))) (q (q (q (w 0x197423785f31196 0x25443be88150e92 0xad417b82f500f2 0x273a030c06104ea) (w 0xec0098061006a 0x25444f6801e80f3 0x1e42f683170822 0x4c01d800b00c2)) (q (w 0x3040018275056a 0x18b2005c03b0006 0x7e01d8b890aba 0x2a240e686571661) (w 0xfcc43788c908ae 0x1c0c26781451046 0x1040b9848d00ca 0x211c3a687650efa))) (q (q (w 0x1d5c3b780fd0ec2 0x184c00c800f002a 0x264c00f40618612 0x4c01d831500c2) (w 0x267c01d401f8016 0x1e6544884280c3 0x1f3a04ac0410fa5 0xeec5b040a98082)) (w 0x2abc4118a2b179a 0x1e143e88b0b0e3a 0x2540548041015f 0x183))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150098844208105591415719610859524),(1,1474612),(2,8456593494),(4,1805979735667294212),(5,917556),(6,14362534021),(8,119860593524869),(9,1843312),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,139654956834928),(16,2147663877),(18,37936372719621),(19,2072801),(20,702629718503645212),(21,32039854985043497856811029),(25,127557309087877),(26,17047003262),(27,9334903774546211643542),(28,8560257638481198768260),(29,1966192),(30,32947029068661184161529862),(31,5111761501465224958596606862622853),(32,2072663),(38,279807698249605407915045617680),(39,391858250309730311),(45,127557309071495),(47,127556637491281),(48,139099899183216),(50,132506654629974),(57,32038674262801896899411984),(58,1085494518219407493),(60,20605184110272963916698429520840228892),(64,1013428127349883027),(65,55528558764037),(66,846764701413154949),(68,130857387729111),(69,9408979023553701060770),(70,110621398517234025747955790),(71,68726255132717),(73,1139537164662710374),(74,139103657705574),(76,13154820243),(77,76775202017517071911190581),(83,4612163453320041775122),(84,139103255052384),(86,7932928705296075841646),(87,564565341644237371758957215797),(89,1085495069049110703),(92,1286196),(93,74357276821027540949966995),(95,309516142871230884815804071958),(96,626467181525754481863608631349),(98,132503903371433),(105,108312969494662),(109,131951932645510),(114,218257487486980),(115,11602052044980465552739387724513060762125347422244),(118,3911173667720398561356),(124,508966136688713776),(126,16980418723),(133,131955824976004),(134,8043501078399339872396),(135,122608030015634),(137,103915527094324),(139,314468809833471633322033012780),(140,51682885394454),(141,77078097870489597529219142),(142,139103724535895),(150,6375858196),(151,138552827879548),(152,876630),(155,6308945939),(163,38388006936217796808704029),(168,123709957578897),(172,15503908959),(173,17114833134),(174,1148557008704086178),(175,15369216133),(176,68726725271643),(177,139101375537300),(183,140203907670178),(186,77077544414123639885365410),(189,10773132750418941878276),(190,1010196855158174857030407831584),(197,1148557009375518910),(199,15504023733),(200,810742502202318980),(201,563017030140936269),(202,1026915284316102788),(204,1026919682631049348),(206,131949919002691),(208,262472003489930288054682533909),(209,1324114368627277863),(210,8523636823),(212,104465953792135),(218,1139537711398051893),(222,6308945990),(225,631423777828900806355483623581),(230,463926293466570784),(231,549493036447866899),(232,118209849376915),(241,1044962122311327879),(242,56631627014151),(247,1148550411701772450),(249,37480611392548597035008028),(252,1966243),(253,5838733332),(254,9076766473646994128993),(257,102266259734690),(259,29140346839060),(261,16980090932),(262,37480611401557445557133340),(265,1482899),(266,68727664648261),(268,981902929958592674),(275,1761413),(276,1085471976418680977),(278,56629546967087),(282,105016045478050),(283,5172633493308612027640250214351032),(284,572025879535558743),(287,1040449723772059783),(290,118210252152982),(298,65894242622850079749456006),(299,828751402616725649),(302,936856487384776839),(303,8560329699925943402632),(307,2576175536713881281387383289954380),(309,968375087102476438),(313,277330607474187983474303246345),(315,4612235495516487696390),(327,1876131),(328,1515572),(335,15101313181),(336,56630687965263),(340,104465954029718),(347,32039854985043497655132164),(351,68725986730013),(354,68726724976693),(356,44734867466674400601219113),(357,2150158270771006118239077849554952),(358,105015374389413),(359,125906900656290),(360,563017031214342189),(361,77075957777940727406543002),(366,238715522013962260),(370,67627347927078),(373,1148557005952581805),(374,139099563638944),(375,29139004432392),(377,69825095983126),(381,631422266376491896438263136413),(384,563012082607030332),(386,16980025501),(387,55529833930793),(393,140200551743650),(397,140203236196527),(400,2751643665),(407,15089828501748629897236),(409,140202431144086),(414,138554573168781),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(429,125908510998661),(433,1468229559387799623),(434,1468220762757849094),(435,1468229558850871302),(442,1044949476652384391),(443,15503483006),(445,15369216147),(446,80273342496881),(447,572019281996005467),(448,17614238573116593933007789571059007492),(457,1567320846489067548),(461,15053020595190753755202),(463,923326993851793540),(465,140203236532439),(466,932334193106534532),(468,572025878931587117),(469,986377388634980484),(470,2150190453584401461496005454520324),(472,14647210247115820941390),(480,981897982156013608),(481,69827377619015),(482,76171182117838041390915780),(483,135251877028009),(484,6510272582),(485,140202833797328),(486,963856087936049173),(489,131953408917636),(491,55531578957860),(492,69827377635407),(496,1761415),(498,1108003719927685270),(505,454917441991213061),(511,6632662411320140293001569326694466),(520,17114243207),(530,986374640124461203),(534,98966516703367),(551,2150158270771006118243477641109550),(553,441403896880578610),(555,8523620444),(557,572019281593229374),(561,8214690355266556165292224770646037),(569,172884213875445636268416117091897860112430),(570,127558852821127),(572,131951194325124),(583,21104030011616605038841566175724806188),(601,9076694405056497369223),(607,92367298945064),(612,4612194980714175078420),(618,15436906723),(625,563012082606710829),(626,17114603739),(628,6510313559),(638,33854018585804027250196524),(640,8275532637455768428794750962253856),(642,127558852305022),(646,1071984270166769830),(649,139103590449315),(657,69827176570927),(661,47831507435527),(666,172884214058004656884367110241024872038463),(667,5838708744),(673,279807395833728110513388732462),(675,563017031214809165),(681,37480722248663321169739820),(684,132506520756400),(687,16980295843),(688,1040435979876712583),(689,968382232652865668),(692,38388006967747942472499229),(703,57430765626243213715308701),(712,1148545463832322223),(713,8560316169884131516585),(714,9372026984762030350542),(715,1144046262788341934),(717,3557064723),(721,572025877991931983),(722,508963389318750249),(723,1466516),(728,307041169708493862060008423452),(729,68726255394893),(744,1112516666678870180),(747,1031425481885761669),(755,39035414544391),(763,103366442524819),(774,122060220809366),(775,756695456772333702),(776,77078097640791171919036578),(778,562979093835259945),(786,463926293533294599),(787,8560329672983143260247),(789,74357129229031411410845828),(798,69521647351997886754103337),(799,1148557009710989474),(801,127008023027874),(802,140203706269886),(803,17114243222),(807,1769950938648330244),(808,1787965337157812228),(809,508967237811183693),(812,1823994134176776196),(813,1842008532686258180),(814,9076613333665732411554),(815,19948751844240868136501252),(817,117657878831238),(823,69825498677277),(826,3318043),(831,1769950940997263366),(834,1769972931565568044),(835,8892375587506359509128),(836,1783483730447679532),(838,1819512527466643500),(839,1842030525603495980),(840,127008962699430),(842,463926289976598566),(843,69826370846779),(848,14499618272979467206722),(849,963869286773473301),(850,68726724984891),(854,69827176046639),(860,37480832969660160073408558),(861,3252549),(862,14430126215),(863,12027772588649064611918),(865,21104030014092484896046889293444563007),(868,3318087),(870,14942340130748496445506),(872,14610298737421724516418),(873,178125984538633),(874,7181475876),(875,342311506240749574),(878,1148557009375502524),(881,1080987620258488526),(882,80273342496875),(883,756685010740740136),(886,1026900988382969956),(888,1134987379439861884),(889,1143994578694602878),(892,8523702366),(895,963850593599782998),(897,1035908187637710950),(900,1008886589873487968),(902,657604719426961424),(904,1139466234619043860),(905,1040432680536391830),(908,17114243095),(909,54429382639636),(914,6789077428895793078366),(923,486444288650321940),(929,4612140932571314167849),(933,132506654990512),(935,1108003719121903763),(938,486444289657053225),(940,454900949786730537),(947,1139543212245352610),(949,55529364168745),(950,1148557008368713915),(952,139104396026024),(953,218258158952452),(955,32039854985043497856811012),(957,454892702778163205),(961,130857387728967),(972,2150098844208105591415721020260358),(978,1107986675349684374),(985,508960089374457885),(994,17114833069),(1010,8523595835),(1016,69825297096763),(1021,68726725288027),(1026,9076834016645147377832),(1029,14610330271413866733609),(1031,945863677914292260),(1035,68723033800733),(1036,69827377741886),(1037,609136323133165828765366542398),(1038,1148536116574019782),(1039,1071984270166614182),(1040,572025879736934462),(1041,56627600588807),(1042,17114833132),(1045,14094344325),(1048,17114833084),(1049,2271904730338006202848682145497134),(1051,17114833077),(1053,127008023134358),(1054,572010485164728352),(1056,140204713017532),(1057,307041169708493860410606764060),(1058,1679508),(1059,16174620835),(1061,262470492037476332793191841836),(1065,968383332164452484),(1066,1107986675349504063),(1067,32039338435667140194697220),(1068,1761428),(1069,9408668237791386419350),(1070,563012082607079492),(1071,3726584609449915523078),(1075,13758603411),(1077,666601471576154172),(1079,69825498669118),(1082,140200081907862),(1085,572008835561537558),(1087,1144032512986611838),(1090,454896551270432809),(1094,1876187),(1095,1148557009711120606),(1096,77077913146316737397620768),(1097,2150190453584585897409895756611588),(1098,76171182117838041390874820),(1099,1139543212245262498),(1100,130300517498940),(1101,454892702644117542),(1102,22542136090629),(1103,563012082606768164),(1105,69825498578976),(1107,16912310364),(1108,9076816020391130185906),(1112,981902380337037398),(1113,14430011413),(1115,53329065590801),(1118,6510329936),(1119,103366442524836),(1121,563009333827764284),(1123,828761849185280148),(1124,69825297104947),(1126,1031448572636012581),(1128,29139809861637),(1129,1044962122512515238),(1132,1148557009711120574),(1133,29139205685253),(1134,8389484636),(1135,1044961022799282309),(1136,98410317651988),(1137,1144046262788087982),(1139,68723436593188),(1140,8523620432),(1141,945863677914292274),(1142,9371909852130196578344),(1143,137455464104083),(1145,1286291),(1146,563017031214735452),(1152,1044949475913932933),(1153,14430011540),(1156,60480052453383),(1157,7010591509857741045905),(1158,9408686255487759679633),(1159,572024230469492830),(1165,14430027923),(1166,135254360244374),(1167,140204511600855),(1169,103915527094429),(1170,60480052568102),(1171,9408947495607328972962),(1172,1107994922089595015),(1173,55617266090229096805867612),(1174,68725987065885),(1175,314470321470415540720478142508),(1177,15101198493),(1178,16175079581),(1180,15101173920),(1181,69827377872990),(1184,945865335302799494),(1185,1144052858179518559),(1186,508963389520404559),(1187,1008905832266203164),(1189,139652338819167),(1190,1040435979876712623),(1191,563009333559263261),(1192,140200082030758),(1196,69827377684542),(1197,9076843046387410083975),(1198,572025879736934494),(1201,69827377856604),(1204,1144031959606591520),(1206,56631627382820),(1209,563012082606833700),(1210,1148557005549879471),(1211,1067435032081506345),(1213,1044962121102721159),(1215,572019282331623472),(1217,6936718953624775065733),(1218,56631627399206),(1219,62127776063527),(1220,17114833118),(1221,15503966423),(1225,139100905914530),(1226,1148553160883159219),(1227,69827377872958),(1228,8191322725117680476198),(1232,4612194980714644938793),(1233,846777897163571333),(1236,563009333827960868),(1237,508960090381459488),(1239,17114833103),(1243,123314603042287727034376258),(1244,138553766846531),(1248,53332488708128),(1252,572010485097168925),(1254,2292162378722577750530310229311524),(1255,12617949348),(1258,14094344349),(1259,1144052852139499615),(1261,572025879736918076),(1269,7674638256169058181253),(1271,122408425186410819356295234),(1272,7584178256),(1275,9999482888),(1277,140200350449833),(1278,17114808542),(1279,8523726935),(1281,132503634845858),(1283,33853833920188962826453008),(1285,262472305868950137102397882384),(1286,277330608654923736974124138512),(1289,1761301),(1290,486444291670548557),(1291,14429888645),(1294,1135025313731870844),(1297,1085497267938148548),(1298,4685981960860659916841),(1299,745559),(1300,56631627227183),(1301,59380540940324),(1303,463924644199129120),(1304,224305472905220),(1305,1842008535035191302),(1306,16980025492),(1311,59380540940356),(1312,1026920227353051177),(1313,16980025508),(1317,7248584771),(1319,53331683303456),(1321,1010193228122421062063626649629),(1322,5172623582532897679568312717508646),(1323,3763487110841554223108),(1327,563012083211083824),(1330,1148550411634221218),(1332,69827377766429),(1334,62128917282833),(1338,572025879736918108),(1340,123709689569415),(1341,17114833053),(1343,563012082741321796),(1344,15235317908),(1346,1761476),(1347,1876178),(1348,53332622811168),(1350,69826371108911),(1353,309519165997544756919495245870),(1354,1720453),(1355,29139205857302),(1356,53329870954518),(1357,1148550411030347951),(1358,62128917299217),(1359,1286277),(1360,14094147717),(1361,77078356160951372085706926),(1362,1605653),(1364,69827377856572),(1365,5839020054),(1367,463926291520200745),(1368,70126147096801536703266948),(1369,16980476061),(1371,15369650324),(1373,139105000063149),(1374,15369691284),(1375,129757943210148),(1379,1108007568553951367),(1380,1080994217999245484),(1381,30830043577577798159613956),(1385,1761485),(1386,1085495067438252168),(1389,1876116),(1390,15503909014),(1392,15369142419),(1394,140201759989950),(1396,65894242622850078675615876),(1397,1071984270166909094),(1398,69826572509251),(1399,123153825849411),(1400,6510272579),(1401,1876183),(1403,139104396026004),(1406,91816133935174),(1407,968378385436033174),(1408,2150185501824502583400235148558340),(1411,69827377356839),(1414,32038674249289998237229062),(1415,1040435979876712614),(1417,1008926177124515936),(1419,10847149439983603220486),(1423,3557007382),(1424,1148522921024987298),(1425,563000534513369133),(1430,14899929235),(1432,454892702778335252),(1433,8560118009301034123397),(1434,47831507533831),(1435,262472305979671133941301526556),(1437,572024230469533775),(1438,3984951620871116988437),(1439,125906699329705),(1443,8523538514),(1444,1010193228196248572405989523504),(1446,572024230469492833),(1453,1148550411030200482),(1454,69826572509271),(1457,17593662578695),(1458,572024229798355023),(1459,314473646348532921974772826128),(1466,5838905373),(1467,5838708756),(1471,9408924974858399776943),(1474,4612109407376003186714),(1476,12819202210),(1477,508963388110798895),(1480,572024230469156911),(1481,9076870067983295496291),(1482,490925348289396781),(1483,572024230469533743),(1485,8892186430823780860064),(1488,628947897750361596845895303334),(1491,1107989424330055842),(1497,7010609525906457469073),(1501,62129655373872),(1505,69825632911422),(1509,2292174748450383325177172637827076),(1510,53329065574417),(1511,2150098844208105591414070947512326),(1514,1044961022799421573),(1520,810733704968315012),(1524,22542136033287),(1526,418872699906048006),(1528,508967235126427693),(1529,238718270792957957),(1539,828759099332337809),(1542,6510272532),(1543,127558718603397),(1548,15504023716),(1551,32989308690452),(1552,69822255232231323395088406),(1557,125908712800453),(1560,508967236468842544),(1565,116011228922022),(1572,69521499255630490960830505),(1573,69521647352037471857410101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742139 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc02e840f012d 0x1d2c2ef82410b7a 0x17c405985890366 0x1a8c39b405d8a36) (w 0x25e13f87850fa2 0x4c04d84571895 0x1d9c02e862d0a7a 0x7c062806104b2)) (q (w 0x1dda04dc00b0076 0x11b4233802d145e 0x1cc451584cf147e 0x1e343c0878b0f12) (w 0x28ac067873e805b 0x1bb2059c1730e22 0x2a5435e82190e9e 0x173c2ec860710b2))) (q (q (w 0x10404b80c38c52 0x2c04d802d0166 0x7fc5cd805d027a 0x7c062806104b2) (w 0x18b42ad853d0ece 0x3140098c4b0076 0x18412c805d0016 0x18b429e8767003e)) (q (w 0x1f9442b402d8076 0x1e5422b848d0772 0x28fc1f9817302ee 0x26e09884cf1456) (w 0x26c3c58a130e21 0x31243c3409b8866 0x8a406080c30136 0x18b429e855b005a)))) (q (q (q (w 0x9645cd813d00ba 0x1d9c03081ff0446 0xec0058013018a 0x1145e7402d803e) (w 0x52c0678a97020a 0x1fbc3ef87890e7a 0x208c36b40458f6a 0x33c26f873f0776)) (q (w 0x1d6414685c904e2 0x2c0202ec173110a 0x52c067862507e6 0x1e043c58731099e) (w 0x1e1a030c05d0f1a 0xb54022806100ba 0x1164c9822305fe 0x143429e836f012d))) (q (q (w 0x16240d9811d0b6e 0xbfc13f80450a36 0xb4009899304b2 0xbba022c00b0076) (w 0x17638e873900e2 0x11601d87710089 0x164c5998be115ed 0x149c1768037034e)) (q (w 0x264c12c80450572 0x2c13f802d05fe 0x32c5f6402d8076 0x208c557845701fe) (w 0x2bfc3b480e3028a 0x1040b9875d00ca 0x211c3a687650efa 0x59c0b280fd0ec2))))) (q (q (q (q (w 0x4c01d801f005a 0xeec369401f8016 0xde515896d005b 0x9a4207814f13d5) (w 0x1cfc3918703008b 0x5cc01e8a2a80c3 0x1bb40228720807b 0x1ac030803d0e7a)) (q (w 0x1b9a030c0cb116e 0x40c0308731153e 0x1860a28a9901fe 0xc8439d80450e3d) (w 0x1843c38709163e 0x11607180f101de 0x32c0b988230079 0x31c1648456807b))) (q (q (w 0x1bb2030c8851662 0x18439e8aa10d7a 0xf45984061857e 0x25e3ff87f5007b) (w 0x1843fb803d1001 0xea4497403d812e 0x119449d80618fca 0x115c24684cf08d6)) (q (w 0x1e4c3c0878b0f12 0x9da01ec03d0f2a 0x208c598863d0162 0x17ec0b984cf0b9a) (w 0x1fac3c387df0fc2 0x178413e803d0fd2 0x1ab4139403d84da 0x1a5444d81c711ce)))) (q (q (q (w 0x1f7c3f085fb02e6 0x25e3f487eb0f0e 0x239c04785fb16cd 0x1f940e680e68137) (w 0x51434a8a2b077a 0x26c3ff845713ae 0x1c444d83070262 0x281a04dc173038e)) (q (w 0x2004473808f1452 0x71c038809b102a 0x23e09881731136 0x24bc038816d038d) (w 0x119449d87e5141a 0x12344748b6508d6 0x1fdc3f685fb08ae 0x25c04787b50fea))) (q (q (w 0x1194030408f8262 0x1234267892508d6 0x1e043c5878908ae 0x25c04787950f26) (w 0xf4159819b0262 0x7c009803b008a 0xf621985f30016 0x26a439b80c70591)) (q (w 0x23cc1be404582e6 0x1144d04061953e 0x25e0a981c2811f 0x187a047c53f011d) (w 0x5f204dc2890b8a 0xc5c17540b1865e 0x30652080028167 0x253a01cc0391075)))))) (q (q (q (q (q (w 0x2c8448540c385c2 0x14fc43540c5921a 0x3f64ad897a81cf 0x10141fd8a7904a9) (w 0xdcc4ad838a823b 0x59e0088ae882af 0x1cf40a5846f1079 0x37606e800282d3)) (q (w 0x2a4a0b3c01702cd 0x2e5430f417d8aea 0x107c08e419785be 0xd4c4468a87071e) (w 0x63417a82928363 0x20741f3888e831b 0x2b220d9c5eb094e 0x10a404584a51856))) (q (q (w 0x18a4412863f0f8a 0x1e142f5841b0366 0x6ce3a686050082 0x6e63c483010f21) (w 0x70e2528ad30781 0x29e09b80eb014d 0x121c0d987930f1a 0x219c1998218839b)) (q (w 0x2a7c37380ef1236 0x1e140f3c41b0d7a 0x1e4c2378731039a 0x79a0e6c74d0366) (w 0x70c4c441e78e9a 0x22440dc41c3935e 0x1b9c4d185d705aa 0x914208827501de)))) (q (q (q (w 0x1d3415f8003056a 0x5040e18793062e 0x5060e681e70e62 0x1e120dcc9a30005) (w 0x1e540e6814109d2 0x70e20283c08283 0x7360a089330f0d 0x1e5424e84a30385)) (q (w 0x1e1a0f3c1410f0e 0x7340f38141053e 0x5042658786839b 0x131424e81c283cf) (w 0x5043c3831715ca 0x2b920e1c79503ce 0xf020f3c795062e 0x1e540f3840509ca))) (q (q (w 0x183a0f3c1410f0e 0x3064269838f02ae 0xbc218415786a6 0xe3c1c2837300fe) (w 0x3f4266885c83d3 0x7a41a3835500fe 0x79c2f481570f12 0x5043c381c302aa)) (q (w 0x1fe3ca81b30f26 0xe341b982130dcd 0x230c170800300fe 0x14fc0f4834706aa) (w 0x73439881570f12 0x5540f381b30f26 0x17a40a087870386 0x5ec4d4407f8f2a))))) (q (q (q (q (w 0x196417181150cf2 0x324066806901ce 0x2dd40fd8103018e 0x14fc1d1878501d6) (w 0x1e0403f85170f12 0x1c5409e81cd0e62 0x70c0aa81b30f26 0x1fe3ca81410f0e)) (q (w 0x39c01b82e302f5 0x1b0433c8adb0f12 0x324034865b0cb2 0x7ec29b8021018e) (w 0x4f43c080eb16ea 0xf2c3c240378e2a 0x1cc403f878b006e 0x1e1c0e18155039a))) (q (q (w 0x6cc3c981e70282 0x5043c380130f2a 0x1fe2cf8012806f 0x18bc40c801f0f25) (w 0xe20a0c0370b3e 0xfac01e851b00ea 0x1d340a088e90612 0x1e1c246859f0c5e)) (q (w 0x2bcc20d803700fe 0x1e1405384be8073 0x1e1c246878d0072 0x7f201cc03700fe) (w 0x106c3a6836f0c86 0x2d343c5403d8be6 0xdc01c8791007a 0x1e1447680a6807b)))) (q (q (q (w 0x17ec317878d007a 0x2a1c3c4403d806e 0x104c2e3821510ba 0x15d43f2843708e6) (w 0x125c0758a270aee 0x1e443c6878113fe 0xdc01e85fb0072 0x1b9c433808080eb)) (q (w 0x1e242b48731153e 0x1e1420d86bd15e6 0x1d343c6878100ea 0x1e1c01b80390f22) (w 0x17cc4774037807a 0x1b9c05b8add09aa 0x216420d8a9515e6 0x1e1456983c10c0e))) (q (q (w 0x1af401b8793097e 0xdc25f87850836 0x12fc1f087848073 0x246c373403d806e) (w 0x2a5401c8369007a 0xdc25f87850836 0xe60728b1e806f 0xa01ec487014d)) (q (w 0x151c1cd407584f2 0x15dc35685ac80ff 0x2de107897e814f 0xa0a0c17f0005) (w 0xa5c00141578526 0x5fe14a800282f7 0xa0d9c2f50005 0xa6c00141c38532))))))) (q (q (q (q (q (q (w 0x38613f80e0839b 0xa06cc0d90005 0x37c00140d781ae 0x79e15e800281bf) (w 0xa0c2c1850005 0x61c00141e984ea 0x64613f8190830f 0xa0ccc27f0331)) (q (w 0x22fc00141f58606 0x7ee323800283ef 0xa0fec8c70005 0x28d400141ff848a) (w 0x83e52180028403 0xa109c9cf0005 0x20dc00142179056 0x88613f8ab0843f))) (q (q (w 0xa119ca170005 0xc14001423b9282 0x9064028002847b 0xa121c92b0005) (w 0x1c640014245974e 0x93659f80028493 0xa128c9470005 0x9fc0da425597aa)) (q (w 0x9a613f8be0836b 0xa04cc0990005 0x104400142738bee 0x63e0c7800284eb) (w 0x10b213bc2cf0005 0x175c001427984fe 0xa0e32e800284ff 0xa135c26b0005)))) (q (q (q (w 0x314001412f825e 0xa4e4ea8002818b 0x1afa001c18d0005 0x45a0c6c4cf0ade) (w 0x2dfa08bc4990926 0x2fca14ac9230646 0x1ab4227429781a2 0x2cec2d581610582)) (q (w 0x151c49d89971552 0x126436141618bf6 0xfec37142998926 0xa7616a889e8537) (w 0xe1413c802f0681 0x6c456d841f023a 0xbe4468a8706a6 0x1af40098a9506f9))) (q (q (w 0x2b4c040411d8836 0x11e2040c11d0032 0x2a24368411d926a 0x3d606880f50ca2) (w 0x6c61a785571445 0x1b0439b802d09c1 0x11c3d682710cb6 0x226c0b98b310b92)) (q (w 0x13840e580250f0a 0x1e140b98b310b92 0xb613289fa804b 0x2ada14fca7b0fb5) (w 0x156406388b1083a 0x11ec1f588bc8547 0xa8e1518bcc854b 0xa9e3ed82bf0e71))))) (q (q (q (q (w 0xa9a156c6dd0452 0xa9e3ae89931246 0xa9c15182ad0e39 0x4140e080248547) (w 0x24940578229079a 0xcc409e82a30fa2 0x16143e98241054e 0x17b418b856d0b16)) (q (w 0xb2c45b40258f0a 0x1c741f7846500e2 0x8a40c984bb0972 0xafc1988739027a) (w 0x1eb43ea8241054e 0x5bc3c285ed062e 0x190423d87db0bf2 0x1d74012864511b2))) (q (q (w 0x12a2012c5ed062e 0x162c15382d308be 0x249c13d824116b6 0x945018a6504c2) (w 0x1f3c2f683170eba 0x31c55b80ae804b 0x2be3c2871d179a 0x301c16a88990529)) (q (w 0xc5c3ae8229054a 0x70623d892d0e72 0x1f3c0e080af0015 0x17e42ec8a9b04b2) (w 0x4c012858d0c82 0x2be2f683170fb2 0x1f6c057816f0fa5 0x1d74012858d02b6)))) (q (q (q (w 0xf1a012c0130fb2 0x914153858d132a 0x17b43e78025005a 0x1f643ae8013062e) (w 0xb62e485a4804b 0x382057c2471715 0x10c42ee841f181e 0x5be29083530852)) (q (w 0x6c403b8ad5002d 0x177420e82210686 0xa3c214815f11e6 0x57e0b7852106a6) (w 0x5be00b83fd06e9 0x26414783430851 0x16a0d8c35302be 0x85a02dc16f080e))) (q (q (w 0x6c20b7c2550bba 0x57c0b7835300b6 0x59a02dc88d0a42 0xaca0afc41f083a) (w 0x15e1c4805900ae 0x2a02cc0630965 0x943ee40638b3e 0x15e02c8056804b)) (q (w 0x11e202cc10b03fd 0x16c55e823301ae 0xcbc59a8a3282cf 0x3b651380ec82df) (w 0x6c60df83ad0515 0x2c320dfc48d0fc9 0xe4368405380a6 0x29c4c382e48383)))))) (q (q (q (q (q (w 0x89417240a78ade 0x196c51841ff8d5a 0x8861268036842f 0x67c27d856d02b5) (w 0x1f541448bcf0b92 0x264c11182d50f5a 0x57404a82ff0e72 0x20c417f83cd0eba)) (q (w 0x5760ef803682b7 0xda02cc27700b1 0x76c01b4187830e 0x76e1608696833f) (w 0x80a0efc55d1575 0x163426a815f0eda 0x1faa0afc18b0ab6 0x2abc060418b8102))) (q (q (w 0x906147833e844b 0x11e2122c37d0025 0x16fa032c33f00ca 0x34c13281d90706) (w 0xcfc23c852702ca 0x89451f80370a7a 0x1c241a380650e06 0x123a032c6ed048a)) (q (w 0x171c1bb82670b46 0x13843b482110a92 0x5cc55787590eaa 0xdf402086f10016) (w 0x1bb419f83470dca 0x19603282450e12 0xcfc069c84708f1 0x1961208065006e)))) (q (q (q (w 0x240a0b2c1e7006d 0x1042af80c101c2 0x9c38480650a26 0x58a0ecc111006e) (w 0x7411e8ab312ee 0x19428986ed03b2 0x34e37880d3006e 0x236436e815f1081)) (q (w 0x10437f85eb0116 0xe9430281df0626 0x22e378847901a6 0xe9425585f30c55) (w 0x22c01380d30756 0x22e37880410dfe 0xa6a069c527006d 0x53c12b415f8816))) (q (q (w 0x7660f4828282c7 0x68205dc0bd0175 0x14bc41940bd8676 0x77e19b87768343) (w 0x7fa015c3370055 0x15dc0be41e78456 0x51e15f814682fb 0x189208dc5d30235)) (q (w 0x1143b541ff899e 0x84643a885a808b 0xda112c25b006d 0x50401b41818302) (w 0x8ae12980368283 0xda11ec263006d 0x146401b424184ca 0x9362928036848b))))) (q (q (q (q (w 0xda129c51d006d 0xae401b42558a3e 0x1f603e803684af 0xda03bc077006d) (w 0x69c01b4185830a 0x6be0d78036834f 0xda0d6c1ad006d 0x62401b41838306)) (q (w 0x1ee03d80368313 0xda0e9c1d3006d 0x75c01b41ab8356 0x7560ea803683af) (w 0x65201bc1dd006d 0x6ec0c841958376 0x6ee23289c08323 0x6420eec15f0709))) (q (q (w 0x64627584ef043a 0x143a10ec241006d 0x27dc4814259835a 0x1f4343425b80ca) (w 0x19c12d426181a6 0x984386814d0716 0x19406981dd1626 0xeac1cf834108f2)) (q (w 0x2e242bf41dd874a 0x187c2e288ea84b7 0x203c0b584f10a7a 0x9662f8825884c3) (w 0x161428283410a11 0x98e379834508f2 0x98a132c1a71245 0x2a12131c47904a6)))) (q (q (q (w 0x2dd437f406580ca 0x7608e801d00ca 0xa1c42f85cb009d 0x22c372803c809f) (w 0x7438480650dfe 0x1bcc2f48262803b 0x741be800a8117 0x404011828a823b)) (q (w 0x744032426381a2 0x872018c03103a6 0x6045c4406584ae 0x60612b819f161e) (w 0x47c06a810f02a1 0x2e2404383110242 0x8f419581450fd2 0x95c3a3813d05aa))) (q (q (w 0x50c394410f8ef2 0x594196410f821e 0x6241ab803e823f 0x6b412b8950807f) (w 0x74e12b82aa82a3 0x2ac0d3808704b5 0x13c2043c23d03aa 0x177c40d40ab9502)) (q (w 0x38c15482af0612 0x8762f881ad1842 0x25742a381310531 0x96e2fd856f1042) (w 0x99e0d580f10551 0x1832141c0e3163d 0x2b743f0890f08f6 0xcc08e428f8836)))))))) (q (q (q (q (q (q (q (w 0x134c2ca83e301fa 0xdbc2f780890a2e 0xa3c113810a8067 0x21640638b310b8a) (w 0x118c34640fd8fce 0xb642648b9707ae 0x14fc2718a7513b6 0x1f3c05487e90bf6)) (q (w 0x5cc3f187b101fa 0x20c10b40a98fce 0x12402881008107 0x8cc04c870880a3) (w 0x9f4454821881fb 0x1114384891d09aa 0xd541a685630c86 0x106c35e85f30ec2))) (q (q (w 0x85e0b5829c8217 0x6be1b981af0a19 0x914269818911bd 0x9541b7825e8467) (w 0xa3e57987de84bf 0x266207ec10b01f9 0x1c94056847b0336 0x9ec0c040ad8ade)) (q (w 0x89411581990406 0x9540d68037033e 0x1af40b380fc8303 0xb3401b40fd8836) (w 0x226a0b3c2a9055e 0x6661238a5f045e 0x1842117c2d9183d 0x91446942478bda)))) (q (q (q (w 0x59c0cf427b835a 0xaac11a81d682cf 0x152c0bb84de833f 0x44c0d381d8846b) (w 0xc5c11441a78366 0x34c0d580648367 0x55406241d980ee 0x3cc13c85a6818b)) (q (w 0xaa42ed827d123e 0x95c0d68151012e 0x7e618b85e903f2 0x6c00b80110239) (w 0x5e0d481d48023 0x1314251849d0021 0x5040fb401b9272 0x6ac078826a8353))) (q (q (w 0x7d40d440f182ca 0x114422941a982ca 0x25e12b809683eb 0x293a0a4c1490205) (w 0x1c6c58b41f787da 0x1942011c02306ca 0x93401f422996c6 0x7fc1b28b16807f)) (q (w 0x8f45d941ff899e 0x9ac132803684d7 0xde12b823d00fa 0x8dc4ba82d511c1) (w 0x17b430289af1546 0x3941144237862e 0x32c0a681f70da2 0x2a24076422981a2))))) (q (q (q (q (w 0x9960a587b281db 0x9660a885df04b1 0x30ec2ef80b302e9 0x95c0d681510636) (w 0x1ec04540b3862e 0x260c0e1408b80ee 0x1ac32840d981b2 0x196c28086d084f3)) (q (w 0x3fc03580cb0ca2 0x6ec0fb88d10206 0xa6623589aa852b 0x7dc0dd82b70529) (w 0xa560a2829911a2 0x472027c173009d 0x3e00c800f002a 0x1ec126818902b9))) (q (q (w 0x2cdc591884a802b 0x62603381d48033 0x17ac563823b0881 0x720eac00f0836) (w 0x17ac5638b2d152a 0x3d200ec1d50836 0x41408180cb01d2 0x2b4c00840f5828a)) (q (w 0x7600e84a7094a 0x7ca0aec18302b9 0x2a3442541d583b6 0x83414541db925e) (w 0x135405d420d8512 0xf945698af30022 0x2ee20d826901c2 0x7dc07a82790da1)))) (q (q (q (w 0x24e04987e081c3 0x8ee42c86bd01b5 0x10a454a86430175 0x3c2f9841b10b2) (w 0x25e00780968177 0x9a616c82df0d11 0x80a01fc07b007d 0x3c0894203801e)) (q (w 0x86600782188227 0xbea13cc00f1711 0x3c389429b801e 0x7be00781ee853b) (w 0x9da0b1c00f02c5 0x3c44b4277801e 0x5d600781748547 0x214a017c00f005d))) (q (q (w 0x3c02c42a5801e 0xde007803680b3 0x97a043c00f010d 0x3c0c0425f801e) (w 0x77600781dc8303 0x312059c00f0165 0x3c0d340c5801e 0x67e007819e834f)) (q (w 0x572007c00f048d 0x2154464415d849a 0xb844ed424784da 0x253400a83d284db) (w 0x11d45d083150456 0x17c40d6825509a6 0xa9e2f38366802b 0xaa62ba84951275)))))) (q (q (q (q (q (w 0x962156c52b0f31 0x22c0c0425984aa 0x54413e808b84ae 0x91428541518c5e) (w 0x5d2122c4d3035a 0x5345b141758306 0x15dc04f80728307 0x5dc26d85a90b5e)) (q (w 0x12440838b8480e7 0x41e03c84b8813f 0x1de03d80770239 0x1ee4d482850c45) (w 0x18d20bbc20917e1 0x912104c5750912 0x1cfc39e82458be2 0x5ac0c48104855f))) (q (q (w 0x2543ff41898516 0x74020815a812b 0x8be552822e8517 0xa32158c0270fb5) (w 0x13ea05bc207016e 0x9bc029c4f900a6 0x81e0ea82890b92 0xace36686ab05cd)) (q (w 0x2de2b78177016d 0x206204bc5ed012d 0x41408081270252 0x78c2ef823e824f) (w 0x95c03281d70062 0xc60d682530482 0x196400801d0fa5 0x4a640a801d0fb5)))) (q (q (q (w 0x6820adc15b0fb9 0x206423283d90462 0x115c47481931276 0x1f8a0bbc5fb091a) (w 0x1faa0d0c52f0472 0x1f820ebc7cf003a 0x265a0f1c7f9007a 0x1f2a11cc57d061a)) (q (w 0x1fa211fc7ad003a 0x9f43d242538082 0x8d2077c5f301de 0x2c1c44d4235899e) (w 0x1c8215ac5fb0d5a 0x22638e87230112 0x2724157825702c5 0x26dc2b68089028a))) (q (q (w 0x2a7412785af0b56 0x1a3c346855313de 0x23a2044c6850d26 0x2260df808907e2) (w 0x1fd20b1cc310099 0x40a157c7df004e 0x28c05088db01ca 0x154c2d485ab049e)) (q (w 0x28634286930d12 0x24e3ff80930e7d 0x167c12b82af002a 0x1f82051c0890c5e) (w 0xabc12287ff004e 0x1b41278162848b 0x4fc58f810501ca 0x33c122856d0142))))) (q (q (q (q (w 0x1a1434486930146 0xc2c34b406d8112 0x22403682450ada 0x15dc2468a8c80db) (w 0xaba050c06d0113 0x9142cb88e304f6 0x167c03682230142 0x150c5a4406d8c5e)) (q (w 0x9bc16b82888143 0x1a344f78a528147 0x52c13280a30d1e 0x3a407f4163819e) (w 0x5e400081450447 0x60b181f3051a 0x292122c06d037e 0x1a40c183bf0096))) (q (q (w 0x284127814d14da 0x1a4c347884b136e 0x10c09a404b8d0a 0x115c074810308aa) (w 0x1964025847f028a 0x32c0df804b8d1a 0x1b42ba824501a2 0xa2413780008143)) (q (w 0x93c26c85aa8003 0x210c34c85cd14da 0x18d423f89ef017a 0x12c1378603050e) (w 0x406580d10ca6 0x132000c16303aa 0x116c1048a9d058e 0x284000848907da)))) (q (q (q (w 0x17243bd400180da 0x1a2409f803907e6 0xa3201cc0cf0146 0x1dec0bc826f03e6) (w 0x3fc03981008097 0x150c26e80e50766 0x232424986891096 0x7cc144828d0b92)) (q (w 0x622026c04b0aea 0x95c0d6829d044a 0x2baa039c0ff01c6 0x43c01387cf04aa) (w 0x9bc1448073035a 0x13601c856d009a 0x212c2a180f909b9 0x1cc1c9845880e7))) (q (q (w 0x88c0918143049e 0x1a2432886ef0d26 0x9bc138868f0d0a 0x18c410685c90b96) (w 0xe4025804d0c66 0x10c081404b8aea 0x1ca021c0e50266 0x154127812b1786)) (q (w 0x39402180fb0286 0x19d434480390212 0x32c068868d0cb2 0x18e2021c6850d26) (w 0x10e02186010926 0x17c41558255103d 0x10c1848257035a 0x1b2c33e83630346))))))) (q (q (q (q (q (q (w 0x12c2b6868f0d0a 0x1b42ba80390126 0xac43e740438002 0x10c0ac87e48097) (w 0x12c03680390126 0x4b431a40438002 0x75414485c50c6e 0x12c0218a130072)) (q (w 0xa22000c06d0002 0x1b342e286ab05ce 0x7ac22d8b9110de 0x150450a85a88073) (w 0x12640e082b28087 0x13603682890ef6 0x134067898b0125 0x180431d847b0086))) (q (q (w 0xc3402585c50b82 0x7ac2bb80890a46 0x1fda000c06d0002 0x2cc0d687dd0d22) (w 0x22a021c12900ca 0x6b43ee804d83a2 0x1faa02ac2570166 0x4a4025801d004e)) (q (w 0x10c26b8054804f 0x6000812900ca 0x10e3fb801d0fa1 0x156119837b0239) (w 0x1b6317801f0ffd 0x1ce000862f003d 0xec03980310fb5 0x92036c00100da)))) (q (q (q (w 0xec03680650062 0x7440940018002 0x56431a40318fb2 0x14bc3fc87d5000a) (w 0x97a000c0010a66 0x1eb41b7891b00ee 0x74403b406d8f72 0x246c01940738302)) (q (w 0x134c23a80548067 0x6036800080ab 0x18bc12b89430439 0x3062049c433012a) (w 0x30ec269859102ea 0xc5c0d6825702a2 0x24c40a80a184aa 0x40208433012a))) (q (q (w 0x15612a80548003 0x99c077822703b9 0x28e102827904ae 0x2052c27903a5) (w 0x1dc0c040a38146 0x2942cf801504fa 0x17c40d6801f04ae 0x1f7205ec2050c5e)) (q (w 0x40da80bd0166 0x80a059c0a3012a 0x95c0a8800f0b22 0x24c40a81ad04aa) (w 0x28c04a80b30fb6 0x2ea000c001040a 0x89c35e811d11e6 0x2240b1400f8836))))) (q (q (q (q (w 0x1a22051c1310127 0x2ce07286010a46 0x1a2432c80e517d1 0x2f630085230d1a) (w 0x166c037806b1595 0x78412581cb038a 0x2cc42140e982da 0x7dc07f88d11512)) (q (w 0x252c0a28457037e 0x18bc3ea87ad0146 0x2a2405e88428167 0x51422b81bf03ee) (w 0x34406780cb1296 0x3a402587d50166 0x6d43d6862f003e 0x2ce000800f012a))) (q (q (w 0x405981b502b5 0x1f6a059c00f012a 0x7dc03c40bd981a 0x1f1c0a28969144e) (w 0x11da03cc7db1012 0xbcc25c8a890dde 0x1ac07b80fb1466 0x1fd40cd8173038e)) (q (w 0x204428d805b0c4e 0x121405e80cf00f2 0x1f6c3e380950002 0x1e6059862f001e) (w 0x295a017c517005d 0x4dc08c8575052e 0x250c07589ff037a 0x4009862f0a56)))) (q (q (q (w 0x3c3ed807904a6 0x171c4e640e98166 0x5cc43d82310aea 0x3ac4ff8b470fca) (w 0x2b6c4a187f5144e 0x94c00980e9018e 0x1f6c3e3800100f2 0x1e6317800f0166)) (q (w 0x289c2438a8901c1 0x2f406880cb028a 0x1f6c40487c70002 0x7ba000c00f0166) (w 0x25400088110a36 0x2cc03c8815001e 0x54c5ba87468003 0x1f6c00082530036))) (q (q (w 0x2cc03c8815001e 0x33c05b80928003 0x2dc0448206801f 0x15bc007842b018e) (w 0x1e600081310836 0x1dc152805f11d1 0x34c05d88f3153e 0x7a02fc0790076)) (q (w 0x74000805f15da 0x1de08880ba80bf 0x1af403b80610e91 0x7420d805f003e) (w 0x15bc05b820680bf 0x8b4028836480ef 0xfc41f6803907fe 0x3c05b8077014e)))))) (q (q (q (q (q (w 0xdfc2d840398262 0x115c24688e903ee 0x7c0078077828a 0x43ea87ad0c5e) (w 0xf3411b407980be 0x1f74012829f0b3e 0x427a825700f2 0x28a02fc04100be)) (q (w 0x2ea03cc0cf05ba 0x7c20d859f0476 0x1da044c05f0516 0x1eb43ee801f00f2) (w 0x10414581310112 0x77202fc05f0002 0x106c55086bd11e6 0x2b4141873a80ef))) (q (q (w 0x20412b801f00ee 0x10402540778c5e 0xa3a03bc0770113 0x20400f859f0152) (w 0x9c03b80890c5e 0xd9200fc0890866 0x1b240298b170af6 0x9e342867d0d1a)) (q (w 0x14408080471309 0x14604087ac808f 0x7a029c01d0315 0xe200fc00100be) (w 0x16c55e803b018e 0x59a01cc4330f8e 0x19c069835d15fa 0x38c0828811088e)))) (q (q (q (w 0x33c54c814b001e 0x3e2f988090f8e 0x7d454f8a1d048d 0x28bc4eb8457020e) (w 0x17cc0078747028a 0xe43fa84cf04ae 0x431788090f8e 0x1d1a007c01f0836)) (q (w 0x2af401d80db00f2 0x1af421987c700b6 0xffc0c640398836 0x17141378b650d72) (w 0x20c36b81e71662 0x208c2cd8a2b0776 0xe43fa8173155e 0x20243e38433001e))) (q (q (w 0x3b2007c01f0002 0x121401cc809028a 0x400f800f0fb6 0x2045ba87da801f) (w 0x2d7401d405f8fd2 0x1f6c02f8747126a 0x3c00087e90102 0x121c01c400f803e)) (q (w 0x400f800f0252 0x54c5ba80288073 0x205401c87e90036 0x400f800f0252) (w 0xa640dd884a8003 0x7dc291813105a2 0x1b40bb8145037e 0xf2007c0010bf6))))) (q (q (q (q (w 0x12bc007801f8342 0x7439c400f8002 0x1a4402640298e92 0x54201cc257035a) (w 0x19401c87dd00aa 0x415f800f0052 0x20341ae82588073 0x12bc01e81e30792)) (q (w 0x3e00780390002 0x86201cc24d157d 0x2c344c2404d884a 0x76c19c80070f6a) (w 0x14f412085b8800f 0x16c00382df1552 0xfac01d856d01a6 0x6ec235895d1276))) (q (q (w 0x8e424688e9037e 0x2d94098814508ae 0x1e000800f0bf6 0x414111802301c9) (w 0xc5c01b402381fe 0x8a455e87dd0e3a 0x10c1268023018e 0x1b4434086c503fe)) (q (w 0x7dc14c86cd0d42 0x6ec15f8029047e 0x246a011c131028a 0x21fc43380d5009a) (w 0x740ec8a9f03ba 0xa401180250076 0x3c00082bf000e 0x76257801e800f)))) (q (q (q (w 0x4ea00fc11904c5 0x19fc04e86af061e 0xd8409b84bb0cbe 0x7b4081802101fe) (w 0xf24578848703e2 0x7401e80eb028a 0x1e000800f000e 0x3e3e882570029)) (q (w 0x763f080a10fd5 0x1ca010c0810fa9 0xdbc0d6825711a6 0x8e3f087cf04aa) (w 0x3e040800f0fa5 0x1ce412a81af00c1 0x5842b680810fa6 0x18bc007853f04da))) (q (q (w 0x57413c400f8b3e 0x93411e807d006e 0x95c39f87ed0e46 0x400780228053) (w 0x8a007c06d000e 0x3e003800f0026 0xb440ce8117121d 0x167c2b788210a8e)) (q (w 0x2a9402340238bf6 0x133c11a802703ca 0x16c08587df045e 0x8c01d82390f9e) (w 0x400780230026 0xe4021400f800e 0x26c0b5853d0a7e 0x1ce41e682e1102e))))))))) (q (q (q (q (q (q (q (w 0x402987dd012e 0x9e2cf800703ae 0x3c01380530049 0x843f1400f800e) (w 0xa2007c007001e 0x21740a18257043a 0x12410a808d0206 0x1c1c32c884b06c2)) (q (w 0x65c347868d0786 0xc3437c81bd003e 0xcec2e384170616 0x2d1c4ac84970b96) (w 0x289c5ba80eb0bf6 0x960a9801a8043 0x543a488f30115 0x1cfa00ac25703f2))) (q (q (w 0x5600a8801012e 0x10c407383471679 0x72013c53f018e 0x1fda00ac59f002a) (w 0x760638adb004e 0x17e42b68a3300fd 0x1c3c4fe864500d2 0x5541e784a30206)) (q (w 0x139400d8011027a 0x211400e8317012e 0x21a008c59f018e 0x1cac3a48035081a) (w 0x4f40a180670036 0x9e12b80ff0202 0x7400880970e81 0x289c5ba859f004e)))) (q (q (q (w 0x15a008c0eb1556 0x2a042f0811d078a 0xfc1a9842f06f6 0x1cec2cf8613049a) (w 0xee4015401d818e 0x251429f8a7f00f6 0x289c5ba801d0fbe 0x14fc04d401d8fc6)) (q (w 0x9ac12682d50fbe 0x3fc0a1871f006e 0x17b418b8257003a 0x5400887eb0e76) (w 0x460108b7501d6 0x95c196805b0535 0x1fac39d8241062e 0x4401d80d30026))) (q (q (w 0x40078b750042 0xbc3e94007800e 0x4c04780230fa2 0x1c04087d50222) (w 0x145c0c8400f8002 0x1f443e9835309a6 0x2a7c01d808f0046 0x1f540078739126a)) (q (w 0x3e00380010102 0x2aa008c36f0065 0x239c162816b0a7a 0x172436984e0802b) (w 0x22cc0b98b31024e 0x11413485490d76 0x1f7c08582b50ed6 0x443f0401d80b6))))) (q (q (q (q (w 0xec05480230fbe 0x4c431787cf003a 0xc1c5578176803b 0x283403880f48043) (w 0x16c01087b5004f 0x11940ef848d0076 0x115c235814511a2 0x26e2010c8e907b2)) (q (w 0xa543dc87ad0022 0x74010859f0046 0x4631786130262 0x11ac23283d9004d) (w 0x115c24688e9052a 0x3c0088006803b 0x24040c8400f8002 0x1ee460c84d30a2e))) (q (q (w 0x22343e1815f15da 0xc1c3da805b06a6 0xa9c1428aa88023 0xd84295808d02fa) (w 0xf0c36486590e0e 0x6f430a868d0d1e 0x105c185830d0df2 0x289c4ff801f0232)) (q (w 0x3ac5a38959092e 0x1c00085fb0022 0x2abc3ef4011801e 0x6402d84fd042a) (w 0xc2c18686150786 0x27fc01d81190876 0x125c5ba801d144e 0x6842fd80eb12b2)))) (q (q (q (w 0x78c3c187de8033 0x8c054843b0ada 0x3ac24b829513fe 0x2bbc0d080190b3e) (w 0x1c000800f0022 0x54c0aa805c801f 0x1c04087dd0036 0x39445b4011801e)) (q (w 0x12f424586d1141a 0x11430d85490972 0x10c46881bb0ed6 0xc411f800500b6) (w 0xee43b94019828a 0x25cc134807b01a2 0x5cc0cc853f0992 0x1414a401d9342))) (q (q (w 0x17141684005847e 0x1400c401f8c2a 0x1c000801103ae 0x233404d4005801e) (w 0x9439e4011851a 0x4f426340198fee 0x31c21b80ff08f6 0x57c5438adb0826)) (q (w 0x3ac5ba8019111a 0x140038001011e 0x13a00cc013001e 0x860b9874307ae) (w 0x1f7c01082d50365 0x1fac38f873b00b6 0x3c000803d0076 0x3ac1908b750032)))))) (q (q (q (q (q (w 0xfe2010c007000a 0x51425d816f0dc2 0xe543de87e3090e 0x3ac1908021072e) (w 0x8600c8005000e 0xe8420f80c70219 0x22541308011067a 0x184c28b84d309d6)) (q (w 0xb4156401186a6 0x151c1fb40238512 0x2bc2b985c10542 0x1b8434480258b4a) (w 0x7c59a816f0ca2 0x10bc2b6811a804f 0x202c32883611212 0x224c01380fb0392))) (q (q (w 0x8c06380cb002a 0x1f8405f8171062e 0x2aac00f859f0022 0x53c00e87df06a6) (w 0x1cec07583210e3e 0x642008c03d16ea 0xd4c28b84d3010a 0x166c5e581c4802b)) (q (w 0x1b8401282688047 0x2d2012c65b0ca2 0x9420b8137024a 0x1bc0d880230502) (w 0x7c29580ff0202 0x3ac5558321007a 0x208c012401f85b2 0x7c06880cb050a)))) (q (q (q (w 0x4416a80150fc2 0x1fac3ef871f029e 0xf41908aab0e76 0x400e80eb16ea) (w 0x8400780050032 0xc3c09c4011800e 0x1acc33381090122 0x2344004864f0ce6)) (q (w 0x12c41fa84b5166a 0x23744f880c3039e 0xe6429887bd0fc6 0x14cc1cb81f103da) (w 0x6400080110a5a 0x1c010800f000a 0x1657987da8003 0x40028433025d))) (q (q (w 0x9342e8819e800b 0x5940f4818706a6 0xcb2003c0010442 0xa8c105829104ee) (w 0x1c92004c001000a 0x52c07f80e31296 0x2e414880c70e72 0x1f640c780950402)) (q (w 0x140208af30012 0x1f72004c0010c5e 0x140208009043e 0x2bcc025800115e6) (w 0xd6a002c0050082 0x11a404f400981be 0x35c0bd400f882a 0x2043ec401180ea))))) (q (q (q (q (w 0x260008008802b 0x258a008c0010021 0x31200cc54508e2 0x405c401d8002) (w 0x2cd41c080b0803f 0x52c4968265113a 0x4740d580068043 0x7a40b2827f0022)) (q (w 0x162003c001030e 0x8e00080098012 0x14011825b0fa5 0x400a8051031e) (w 0x8e0008062802b 0x2600080090e71 0x2952012ca690009 0x3cc0cd827305aa))) (q (q (w 0x8442f6827512a2 0x9dc14880030fba 0x63c012806515e6 0x24b423d846f03d2) (w 0x8c0048001000a 0x404080fc8007 0x9d413f811c8013 0x543ee82910132)) (q (w 0x7a41a980090f9e 0x7c01180030002 0x143a0803c8007 0x2aac12487ca802b) (w 0x24b445384850042 0x1c309801508de 0x4011803b000a 0x63c5ae87e0800b)))) (q (q (q (w 0x7c00280230076 0x14d2003c0010006 0x642fd8959001e 0x9fc12e811c801f) (w 0x2640f482770522 0x22340af800106a6 0x2b82003c007002b 0x7ec13a80f30cc6)) (q (w 0x10cc00a80010fd6 0xc00f8005000e 0x1600082928007 0x5ea003c00102ad) (w 0x40bf40158002 0x8e00082908033 0x732012c0010385 0x406e40278002))) (q (q (w 0xae00080d68053 0x7a2016c00101bd 0x4105402f8002 0xce00081128063) (w 0x7f201bc00103f5 0x410740398002 0xf600082128077 0x6e201fc0010181)) (q (w 0x412140438002 0x11e0008250808b 0x9d2024c00104e5 0x4097404b8002) (w 0x2e000800a809b 0x502027c0010309 0x408f40518002 0x15e00081a880ab))))))) (q (q (q (q (q (w 0x69a02cc00101e1 0x406c405b8002 0x124021811c8003 0xac016811c8087) (w 0xb402780148057 0xc4120805480bb 0x9e027802680ab 0x17cc02c805b0085)) (q (w 0x9a027c257005e 0x9e024811d005a 0x24001803f009d 0x18bc4a581468013) (w 0xec4368402d8faa 0x19bc1f683f108ce 0x1f64267856f1146 0x9e42b080550fa6))) (q (q (w 0x1f6c0188057004e 0x7c39c814b005a 0x95c3e887d50f5a 0x1f3c001802f007e) (w 0xe40ca40098012 0xc00f8168805b 0x212c0d283a88073 0x276c3fd87f10326)) (q (w 0x206449d82310a5e 0x184c24289b91676 0x126001853f0bf6 0x2421980410099) (w 0x2402480388083 0x11a004c0410016 0x1ec42b4873b0052 0x1f7c020800b0fc6)))) (q (q (q (w 0x204004c0030012 0x4e00980088073 0x10625780890099 0x14bc4ff40478866) (w 0x11e02380088093 0x4012821b0329 0x600180290242 0x96001802d0029)) (q (w 0xb600480390561 0x95c0138255035d 0x42f08004809f 0x1f4c39c8153009e) (w 0xb542b6856f0ad2 0x1eb40048aa902c2 0xe43e8853f0faa 0x6001802d0026))) (q (q (w 0x1240004005808e 0x1cf4154800e805b 0x12bc3da87ef003e 0x1400080090026) (w 0x17c405240018006 0x6ac02880290e7e 0xbc02180070032 0x15a40b0856f04ae)) (q (w 0x292c55482d5005a 0x1400980010a7e 0x24a45c984de800f 0x17c4021816b036e) (w 0x7c39f8023007a 0x15a40b0856d005e 0x14fc51286131372 0x1c00089db05aa))))) (q (q (q (q (w 0x1e0018013000a 0x1c36a816b0079 0x4c00089db05aa 0x16c0134001800a) (w 0x8ac18a8016800b 0x4408e80330356 0x95c01a805d007a 0x39a003c001005e)) (q (w 0x260638045022a 0x3fa007c5fd11e9 0x2600d813d0012 0x3a008c2db0d49) (w 0x12c002400f88d2 0x1600382570bda 0x12c006802b0049 0x75a003c023006e))) (q (q (w 0x140018001007e 0xd40258042801b 0x8c026803b0062 0x4017800d0866) (w 0x16bc2d98a0a8027 0x52200bc53f1776 0x1cf200cc00500e2 0x5200dc003003e)) (q (w 0x560158043042e 0x8c00f87490096 0x2c00d8001005e 0x11bc45380208037) (w 0x184c00589b90036 0x5200fc003000a 0x1fac3ef804b0046 0xbc009800b003e)))) (q (q (q (w 0x360008003001a 0x14c01780070fb9 0x4002800d095e 0x3240358bca800f) (w 0xc8429b8017019a 0x26e4075800f16ee 0x1429f80110c26 0x6439040058006)) (q (w 0x8c3fb801d01d6 0x12001c0010006 0x2c00d8003101a 0x12bc0298041000e) (w 0x22002c001001a 0x6c001800501d6 0x14c02080070046 0x400684af0016))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h52 h58 h59 h64 h79 h91 h96 h100 h106 h108 h110 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742139 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4153,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),Z2045,(R u57 Z3117 57)⟩,⟨Z262,Z1293,(R u15 Z2386 15),Z3505⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1543,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3820⟩,⟨Z921,(R u100 Z1854 100),Z2830,Z4020⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1112 85),(R u121 Z2102 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z372,(R u91 Z1379 91),Z2414,Z3557⟩,⟨(R Z723 u110 110),(R u96 Z1640 96),(R u100 Z2685 100),Z3910⟩,⟨(R Z957 u27 27),(R u101 Z1891 101),Z2862,Z4043⟩⟩,⟨⟨Z88,Z1180,(R Z2217 u108 108),(R Z3259 u128 128)⟩,⟨(R u65 Z446 65),(R u21 Z1449 21),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3641⟩,⟨(R u15 Z781 15),(R u101 (R u65 Z1698 65) 101),Z2765,Z3955⟩,⟨Z995,(R Z1931 u166 166),(R u57 Z2923 57),Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1223 96),(R u101 Z2322 101),Z3352⟩,⟨(R Z506 u76 76),Z1519,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3696⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,Z2796,Z4000⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R u121 Z2944 121),Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z2051,(R u121 Z3138 121)⟩,⟨(R Z296 u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2390,Z3521⟩,⟨(R Z643 u5 5),Z1553,Z2641,Z3854⟩,⟨Z925,(R u100 Z1867 100),Z2839,Z4026⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1132 21),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z402,(R u91 Z1388 91),(R Z2430 u79 79),Z3602⟩,⟨(R u15 Z731 15),(R u96 Z1649 96),Z2695,Z3916⟩,⟨Z969,(R u101 Z1896 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4048⟩⟩,⟨⟨(R u1 Z92 1),Z1194,(R Z2221 u108 108),Z3263⟩,⟨(R u12 Z460 12),(R u85 Z1475 85),(R (R Z2486 u108 108) u128 128),Z3649⟩,⟨(R u12 Z788 12),Z1731,Z2770,Z3960⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u57 Z2927 57),Z4100⟩⟩,⟨⟨(R u12 Z146 12),(R u96 Z1228 96),Z2339,Z3385⟩,⟨(R u15 (R u12 Z517 12) 15),(R u96 Z1527 96),Z2586,Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1796 100),Z2803,Z4004⟩,⟨(R u21 Z1049 21),(R u101 Z1998 101),(R u121 Z3036 121),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4163,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),Z2057,Z3155⟩,⟨(R Z323 u5 5),Z1331,(R u15 Z2395 15),Z3545⟩,⟨Z671,(R u96 (R u91 Z1580 91) 96),Z2645,Z3898⟩,⟨Z930,(R u37 Z1873 37),Z2850,Z4030⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1144 21),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3226⟩,⟨(R u1 Z415 1),(R u91 Z1392 91),Z2437,Z3609⟩,⟨(R u15 Z743 15),(R (R u96 Z1656 96) u128 128),(R u37 (R u21 Z2719 21) 37),Z3943⟩,⟨(R u91 Z979 91),Z1905,Z2888,Z4085⟩⟩,⟨⟨(R u1 Z103 1),(R Z1206 u32 32),(R u37 Z2281 37),Z3321⟩,⟨(R u12 Z473 12),(R u85 Z1493 85),Z2511,Z3665⟩,⟨Z818,(R u100 Z1751 100),Z2777,Z3984⟩,⟨Z1028,(R u37 Z1959 37),(R u121 Z2936 121),Z4125⟩⟩,⟨⟨(R u12 Z158 12),(R u57 Z1245 57),Z2349,Z3417⟩,⟨(R u91 Z558 91),Z1533,(R Z2592 u122 122),Z3756⟩,⟨Z897,(R u100 Z1800 100),Z2812,Z4008⟩,⟨(R u21 Z1057 21),Z2025,(R u121 (R u91 Z3040 91) 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1107 85),(R Z2086 u42 42),Z3168⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1339 u122 122),(R u15 Z2402 15),Z3550⟩,⟨Z698,(R u96 Z1588 96),Z2677,Z3904⟩,⟨Z934,(R u37 Z1885 37),Z2855,Z4037⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1166 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z437 65),(R u96 (R u91 Z1425 91) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3633⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3951⟩,⟨Z985,(R u37 Z1910 37),Z2908,Z4089⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1217 96),(R Z2299 u173 173),Z3325⟩,⟨Z502,Z1507,Z2548,Z3689⟩,⟨Z830,(R u106 Z1755 106),Z2792,Z3992⟩,⟨Z1038,(R u37 Z1969 37),(R u121 Z2940 121),Z4129⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1271 121),(R Z2355 u42 42),Z3495⟩,⟨(R u12 Z570 12),(R u96 Z1539 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3813⟩,⟨Z903,Z1817,Z2816,Z4014⟩,⟨(R u85 Z1062 85),(R Z2034 u36 36),Z3105,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4154,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2047,(R u57 Z3118 57)⟩,⟨(R Z272 u5 5),Z1294,Z2387,Z3506⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1544,Z2627,Z3823⟩,⟨Z922,(R u100 Z1857 100),Z2832,Z4021⟩⟩,⟨⟨(R u1 Z38 1),Z1129,(R u121 Z2106 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z373,(R u91 Z1384 91),Z2416,Z3560⟩,⟨(R u15 Z727 15),(R u96 Z1643 96),Z2686,Z3911⟩,⟨(R Z958 u27 27),(R u101 Z1892 101),Z2863,Z4044⟩⟩,⟨⟨(R u1 Z89 1),Z1182,(R Z2218 u108 108),(R Z3260 u128 128)⟩,⟨(R u65 Z447 65),(R u21 Z1456 21),(R (R Z2483 u108 108) u110 110),Z3642⟩,⟨(R u15 (R u12 Z782 12) 15),(R u101 (R u65 Z1703 65) 101),Z2766,Z3956⟩,⟨Z1001,(R u101 Z1932 101),(R u57 Z2924 57),Z4095⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1225 96),(R Z2325 u110 110),Z3376⟩,⟨Z512,Z1520,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3697⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1786 u36 36),Z2797,Z4001⟩,⟨(R u21 Z1045 21),(R u101 Z1987 101),(R (R u121 Z2945 121) u122 122),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4159,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u100 Z2054 100),(R u121 Z3143 121)⟩,⟨(R Z298 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u15 Z2391 15),Z3522⟩,⟨Z651,(R u15 Z1569 15),Z2642,Z3866⟩,⟨Z926,(R (R u100 Z1868 100) u108 108),Z2840,Z4027⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1133 21),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩,⟨Z405,(R u91 Z1389 91),(R Z2432 u79 79),Z3603⟩,⟨(R u15 Z733 15),(R u96 Z1653 96),Z2700,Z3917⟩,⟨(R u91 Z970 91),(R u101 Z1898 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4049⟩⟩,⟨⟨(R u1 Z99 1),Z1195,Z2222,Z3317⟩,⟨(R u12 Z462 12),(R u85 Z1481 85),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3651⟩,⟨(R u12 Z790 12),(R (R Z1734 u36 36) u42 42),Z2771,Z3981⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u57 Z2928 57),Z4101⟩⟩,⟨⟨(R u12 Z149 12),Z1231,Z2343,Z3386⟩,⟨(R u15 (R u12 Z519 12) 15),(R u96 Z1529 96),(R Z2588 u122 122),Z3746⟩,⟨Z883,(R u100 Z1797 100),Z2804,Z4005⟩,⟨(R u21 Z1050 21),Z2011,(R u121 Z3037 121),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),Z2064,Z3158⟩,⟨Z333,(R Z1336 u122 122),(R u15 Z2398 15),Z3546⟩,⟨Z687,(R u96 Z1583 96),Z2646,Z3899⟩,⟨Z931,(R u37 Z1875 37),Z2852,Z4032⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1156 85),Z2170,Z3231⟩,⟨(R u1 Z421 1),(R u91 Z1393 91),Z2439,Z3610⟩,⟨(R (R u15 Z745 15) u143 143),(R (R u96 Z1657 96) u128 128),(R u37 (R u21 Z2720 21) 37),Z3944⟩,⟨(R u91 Z980 91),(R u37 Z1906 37),Z2889,Z4086⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1213 96),(R u37 Z2284 37),Z3322⟩,⟨(R Z484 u42 42),Z1496,(R u121 Z2516 121),Z3666⟩,⟨(R u96 Z819 96),(R u106 (R u100 Z1752 100) 106),Z2778,Z3989⟩,⟨Z1029,(R u37 Z1960 37),(R u121 Z2937 121),Z4126⟩⟩,⟨⟨(R Z164 u36 36),(R Z1256 u27 27),(R Z2351 u42 42),Z3446⟩,⟨(R (R Z560 u76 76) u79 79),Z1536,(R Z2593 u122 122),Z3769⟩,⟨Z898,(R u100 Z1801 100),Z2813,Z4009⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,(R u121 (R u91 Z3041 91) 121),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1108 85),(R u121 (R u106 Z2093 106) 121),Z3178⟩,⟨Z353,(R Z1340 u122 122),Z2409,Z3551⟩,⟨Z718,(R u91 Z1597 91),(R u100 Z2679 100),Z3905⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),Z2856,Z4040⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1167 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z440 65),(R u96 (R u91 Z1427 91) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩,⟨(R (R u15 Z749 15) u143 143),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z3952⟩,⟨Z989,(R u37 Z1911 37),(R Z2909 u128 128),Z4090⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1219 96),(R u101 Z2313 101),Z3327⟩,⟨(R u106 Z503 106),Z1510,Z2560,Z3690⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1758 106),Z2793,Z3997⟩,⟨Z1039,(R u37 Z1970 37),(R u121 Z2941 121),Z4131⟩⟩,⟨⟨(R u100 Z183 100),(R u121 (R u91 Z1274 91) 121),Z2382,Z3496⟩,⟨(R u12 Z576 12),(R u96 Z1540 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3816⟩,⟨Z904,(R u100 Z1847 100),Z2823,Z4015⟩,⟨(R u85 Z1064 85),(R u100 Z2042 100),(R u57 Z3106 57),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4155,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1076,(R u100 Z2048 100),(R u121 Z3132 121)⟩,⟨Z284,Z1305,Z2388,Z3517⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1545,Z2630,Z3824⟩,⟨Z923,(R (R u100 Z1865 100) u108 108),Z2837,Z4024⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1130 21),(R u121 Z2109 121),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨(R Z375 u136 136),(R u91 Z1386 91),Z2420,Z3598⟩,⟨(R u15 Z728 15),(R u96 Z1644 96),(R u100 Z2689 100),Z3913⟩,⟨(R Z962 u27 27),(R u101 Z1894 101),Z2869,Z4045⟩⟩,⟨⟨(R u1 Z90 1),Z1188,(R Z2219 u108 108),(R Z3261 u128 128)⟩,⟨Z455,(R u21 Z1458 21),(R (R (R Z2484 u108 108) u110 110) u128 128),Z3644⟩,⟨(R u15 (R u12 Z784 12) 15),(R u101 (R u65 Z1704 65) 101),Z2767,Z3957⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u57 Z2925 57),Z4096⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1226 96),Z2332,Z3382⟩,⟨(R u15 (R u12 Z513 12) 15),(R Z1521 u32 32),Z2580,Z3699⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1787 u36 36),Z2798,Z4002⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),(R u121 Z3028 121),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R u100 Z2055 100),(R u121 Z3144 121)⟩,⟨(R u15 Z305 15),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u15 Z2392 15),Z3524⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1573 15),Z2643,Z3868⟩,⟨Z927,(R (R u100 Z1869 100) u108 108),Z2841,Z4028⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1140 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u1 Z408 1),(R u91 Z1390 91),(R Z2434 u79 79),Z3604⟩,⟨(R u15 Z734 15),(R (R u96 Z1654 96) u128 128),(R u37 (R u21 Z2710 21) 37),Z3941⟩,⟨(R u91 Z971 91),(R u101 Z1901 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4083⟩⟩,⟨⟨(R u1 Z101 1),Z1201,Z2276,Z3318⟩,⟨(R u12 Z470 12),(R u85 Z1482 85),Z2488,Z3661⟩,⟨(R u12 Z795 12),(R u106 (R u100 Z1749 100) 106),Z2773,Z3982⟩,⟨Z1019,(R Z1957 u110 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4102⟩⟩,⟨⟨(R u12 Z152 12),Z1235,Z2344,Z3412⟩,⟨(R u12 Z521 12),(R u96 Z1530 96),(R Z2589 u122 122),Z3747⟩,⟨Z894,(R u100 Z1798 100),Z2806,Z4006⟩,⟨(R u21 Z1052 21),Z2019,(R u121 (R u91 Z3038 91) 121),Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R u57 Z2076 57),Z3166⟩,⟨Z345,(R Z1337 u122 122),Z2399,Z3547⟩,⟨Z690,(R u96 (R u91 Z1584 91) 96),Z2674,Z3900⟩,⟨Z932,(R u37 Z1876 37),Z2853,Z4033⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z429 u137 137),(R u96 (R u91 Z1421 91) 96),Z2450,Z3613⟩,⟨(R (R u15 Z746 15) u143 143),(R (R u96 Z1658 96) u128 128),(R u101 (R u85 Z2736 85) 101),Z3947⟩,⟨Z981,(R u37 Z1907 37),(R Z2906 u128 128),Z4087⟩⟩,⟨⟨(R Z113 u131 131),Z1215,(R u37 Z2285 37),Z3323⟩,⟨(R u106 Z492 106),Z1500,Z2537,Z3668⟩,⟨(R u96 Z823 96),(R u106 (R u100 Z1753 100) 106),Z2790,Z3990⟩,⟨Z1036,(R u37 Z1961 37),(R u121 Z2938 121),Z4127⟩⟩,⟨⟨Z173,(R u121 (R u91 Z1265 91) 121),(R Z2352 u42 42),Z3447⟩,⟨(R u12 Z566 12),(R u96 Z1537 96),Z2594,Z3810⟩,⟨Z899,Z1808,Z2814,Z4010⟩,⟨(R u85 Z1060 85),Z2031,Z3052,Z4146⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1109 85),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z360,(R u91 Z1373 91),Z2411,Z3553⟩,⟨(R Z719 u110 110),(R u96 Z1634 96),Z2680,Z3908⟩,⟨Z943,(R u101 Z1889 101),Z2858,Z4041⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1168 85),Z2213,Z3252⟩,⟨(R u65 Z441 65),(R u96 Z1431 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3637⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),Z2753,Z3953⟩,⟨Z990,(R u37 Z1913 37),(R Z2910 u128 128),Z4091⟩⟩,⟨⟨(R u65 Z125 65),Z1221,(R u101 Z2316 101),Z3328⟩,⟨(R u106 Z504 106),Z1517,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3691⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z2794,Z3998⟩,⟨Z1040,(R u37 Z1972 37),(R u121 Z2942 121),Z4132⟩⟩,⟨⟨(R u100 Z186 100),(R u121 (R u91 Z1277 91) 121),Z2383,Z3500⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u96 Z1541 96),(R (R Z2617 u52 52) u179 179),Z3817⟩,⟨Z908,(R u100 Z1848 100),Z2824,Z4016⟩,⟨(R u85 Z1065 85),(R u100 Z2043 100),(R u57 Z3111 57),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4157,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1077 21),(R u100 Z2049 100),(R u121 Z3137 121)⟩,⟨Z287,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u15 Z2389 15),Z3519⟩,⟨(R u15 Z622 15),Z1546,Z2632,Z3825⟩,⟨Z924,(R (R u100 Z1866 100) u108 108),Z2838,Z4025⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1131 21),(R u106 Z2152 106),(R (R Z3206 u122 122) u128 128)⟩,⟨Z400,(R u91 Z1387 91),Z2425,Z3601⟩,⟨(R u15 Z730 15),(R u96 Z1646 96),(R u100 Z2692 100),Z3914⟩,⟨(R u91 Z967 91),(R u101 Z1895 101),Z2875,Z4046⟩⟩,⟨⟨(R u1 Z91 1),Z1189,(R Z2220 u108 108),(R Z3262 u128 128)⟩,⟨Z459,(R u21 Z1462 21),(R (R Z2485 u110 110) u128 128),Z3645⟩,⟨(R u15 Z786 15),Z1712,Z2768,Z3959⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u57 Z2926 57),Z4099⟩⟩,⟨⟨Z141,Z1227,Z2333,Z3384⟩,⟨(R u12 Z516 12),(R Z1524 u32 32),Z2583,Z3703⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1788 u36 36),Z2802,Z4003⟩,⟨(R u21 Z1048 21),(R u101 Z1996 101),(R u121 (R u91 Z3029 91) 121),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4161,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),(R u100 Z2056 100),(R u121 Z3150 121)⟩,⟨(R u15 Z309 15),Z1328,Z2394,Z3525⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1575 u27 27) u32 32),Z2644,Z3896⟩,⟨Z929,(R (R u100 Z1870 100) u108 108),Z2842,Z4029⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1142 21),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3211⟩,⟨(R u1 Z411 1),(R u91 Z1391 91),Z2435,Z3608⟩,⟨(R u15 Z736 15),(R (R u96 Z1655 96) u128 128),(R u37 (R u21 Z2716 21) 37),Z3942⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u1 Z102 1),(R Z1203 u32 32),(R u37 Z2278 37),Z3319⟩,⟨(R u12 Z471 12),(R u85 Z1490 85),(R u57 Z2490 57),Z3663⟩,⟨(R u96 Z817 96),(R u100 Z1750 100),Z2776,Z3983⟩,⟨Z1022,Z1958,(R u121 Z2935 121),Z4124⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1242 57),Z2345,Z3415⟩,⟨(R u91 Z554 91),Z1532,(R Z2591 u122 122),Z3749⟩,⟨Z896,(R u100 Z1799 100),Z2811,Z4007⟩,⟨(R u21 Z1053 21),Z2020,(R u121 Z3039 121),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1106 85),(R u57 Z2080 57),Z3167⟩,⟨(R (R Z348 u69 69) u79 79),(R Z1338 u122 122),(R u15 Z2401 15),Z3548⟩,⟨(R Z694 u142 142),(R u96 (R u91 Z1586 91) 96),(R u100 Z2676 100),Z3901⟩,⟨Z933,(R u37 Z1880 37),Z2854,Z4036⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),(R u91 Z1422 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨(R (R u15 Z747 15) u143 143),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3948⟩,⟨(R u91 Z982 91),(R u37 Z1908 37),(R Z2907 u128 128),Z4088⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1216 96),(R u37 Z2287 37),Z3324⟩,⟨(R u106 Z495 106),Z1506,Z2541,Z3670⟩,⟨(R (R Z825 u76 76) u79 79),(R u100 Z1754 100),Z2791,Z3991⟩,⟨Z1037,(R u37 Z1962 37),(R u121 Z2939 121),Z4128⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1268 121),(R Z2354 u42 42),Z3449⟩,⟨(R u12 Z567 12),(R u96 Z1538 96),Z2610,Z3811⟩,⟨Z901,Z1811,Z2815,Z4013⟩,⟨(R u85 Z1061 85),(R Z2033 u36 36),(R (R (R Z3101 u108 108) u122 122) u128 128),Z4147⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1111 85),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z370,(R u91 Z1375 91),Z2413,Z3555⟩,⟨(R Z721 u110 110),(R u96 Z1635 96),(R u100 Z2683 100),Z3909⟩,⟨Z946,(R u101 Z1890 101),Z2859,Z4042⟩⟩,⟨⟨Z87,(R u85 Z1170 85),Z2214,(R Z3258 u128 128)⟩,⟨(R u65 Z443 65),(R u96 Z1433 96),Z2470,Z3639⟩,⟨(R u15 (R u12 Z778 12) 15),(R u101 (R u65 Z1692 65) 101),Z2764,Z3954⟩,⟨Z992,(R u37 Z1914 37),(R Z2911 u128 128),Z4092⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1222 96),(R u101 Z2317 101),Z3351⟩,⟨(R u106 Z505 106),Z1518,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3694⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2795,Z3999⟩,⟨Z1041,(R u101 Z1985 101),(R u121 Z2943 121),Z4133⟩⟩,⟨⟨(R Z188 u76 76),Z1288,Z2385,Z3501⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u96 Z1542 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3818⟩,⟨Z920,(R u100 Z1850 100),Z2829,Z4017⟩,⟨(R u85 Z1066 85),(R u100 Z2044 100),(R u57 Z3112 57),Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
