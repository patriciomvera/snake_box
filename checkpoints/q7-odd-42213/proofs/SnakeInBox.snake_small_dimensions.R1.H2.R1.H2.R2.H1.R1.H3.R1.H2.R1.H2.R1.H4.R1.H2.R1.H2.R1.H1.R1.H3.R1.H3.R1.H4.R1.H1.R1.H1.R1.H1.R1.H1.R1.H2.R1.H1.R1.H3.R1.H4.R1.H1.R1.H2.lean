import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2728679 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906250925) (lf 7583965201) (lf 141303956119745)) (node (lf 11745222791) (lf 12148170899) (lf 9298167940976811278492) (lf 3473719)) (node (lf 12550627475) (lf 68723839311931) (lf 1117024664621465768) (lf 3244399)) (node (lf 8412526040113757855906) (lf 843847) (lf 9445818464107210014928) (lf 11275165736))) (node (node (lf 9463472261) (lf 16040468655) (lf 1794259) (lf 3482023)) (node (lf 1543675923) (lf 99517749035156) (lf 1859683) (lf 3375433)) (node (lf 990878240020267148) (lf 69823350956087) (lf 62129722466349) (lf 3187075)) (node (lf 96218610196615) (lf 1794253) (lf 2023603) (lf 16644489270))) (node (node (lf 13355786375) (lf 62126769446957) (lf 16711950489) (lf 3293467)) (node (lf 99516071190661) (lf 9076653869361651925142) (lf 1062977070778040484) (lf 3424599)) (node (lf 106113677893777) (lf 1441187619047702576) (lf 9298240007368015970476) (lf 16644177936)) (node (lf 162730942472230) (lf 14027432133) (lf 1153058410315186360) (lf 16912449603))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 12839366271999406604316) (lf 3162411)) (node (lf 12282175639) (lf 136902151184537) (lf 8781695141208057757862) (lf 3309923)) (node (lf 55528088969221) (lf 1614019) (lf 1080995317913600174) (lf 11275624488)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 141304224653533) (lf 15435915366)))) (node (node (node (lf 1597573) (lf 1062946280693858444) (lf 123709085573265) (lf 1157561459784024256)) (node (lf 1187857) (lf 33538661720085) (lf 1040481) (lf 3277119)) (node (lf 1286173) (lf 35738221977629) (lf 876643) (lf 3375473)) (node (lf 1368103) (lf 127007486173319) (lf 9445818464106941382832) (lf 105565196386356))) (node (node (lf 10000375941) (lf 16040583343) (lf 1728709) (lf 3293455)) (node (lf 10403111059) (lf 34638307581975) (lf 8634112179769926238370) (lf 3490121)) (node (lf 12819062927) (lf 11732417495893935570990) (lf 110016824881924623630434348) (lf 3416479)) (node (lf 127004935774343) (lf 1925327) (lf 1859795) (lf 125357211287616))) (node (node (lf 13355901063) (lf 62126769446929) (lf 745499) (lf 3227941)) (node (lf 12147990677) (lf 106115288719541) (lf 1892455) (lf 3178845)) (node (lf 303139) (lf 141300197744817) (lf 62129856897103) (lf 123155503644696)) (node (lf 101716705222823) (lf 15906480325) (lf 8389615675) (lf 126458870415456))) (node (node (lf 112710479093893) (lf 132503030800529) (lf 16980353243) (lf 3309867)) (node (lf 1253401) (lf 9150449853405299277976) (lf 132506789404901) (lf 3457381)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 1657386792662171728) (lf 15033720928)) (node (lf 1925295) (lf 16040714383) (lf 139105000063196) (lf 16107044971)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 132505178579089) (lf 3227907)) (node (lf 97316511015053) (lf 11363464594523139899412) (lf 1576329145255411790) (lf 3440961)) (node (lf 10478164998020038606868) (lf 68723839311901) (lf 1925347) (lf 3482023)) (node (lf 56628540153895) (lf 180325276237892) (lf 1007667) (lf 131953475846196))) (node (node (lf 13221798021) (lf 35737416622121) (lf 1613973) (lf 3358995)) (node (lf 29138736029715) (lf 1396149973036613654) (lf 1603340847750594596) (lf 3244363)) (node (lf 104464343285902) (lf 12953575611) (lf 132507057823917) (lf 3539325)) (node (lf 127005875298439) (lf 1679437) (lf 16712130791) (lf 16644571200))) (node (node (lf 92918464454789) (lf 97318524493969) (lf 68725987057755) (lf 3309863)) (node (lf 30238247673875) (lf 106115288719529) (lf 1612345298024710182) (lf 3318163)) (node (lf 1368227) (lf 1153027620231119008) (lf 69826438291503) (lf 10940022812)) (node (lf 6789194545579406164104) (lf 15906480269) (lf 16846119099) (lf 16644833376))) (node (node (lf 918828892453707908) (lf 1466419) (lf 15101304989) (lf 3391797)) (node (lf 18790686742) (lf 4228341811) (lf 132506789404841) (lf 3408231)) (node (lf 125905692598437) (lf 11953940561512599404548) (lf 1657386792661942320) (lf 2031651)) (node (lf 3288703013) (lf 7583965263) (lf 141304224751857) (lf 1032299)))) (node (node (node (lf 2483134469) (lf 7449600047) (lf 1080978823360118928) (lf 3326211)) (node (lf 7674638256168252850316) (lf 101716973625493) (lf 17248821457) (lf 3547567)) (node (lf 720662262378037388) (lf 1564735) (lf 62129722662989) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 647245) (lf 1666398938913718322) (lf 123157516910646))) (node (node (lf 4764917767) (lf 35737416605737) (lf 188021991850006) (lf 3424537)) (node (lf 29139004465157) (lf 105015777091735) (lf 130307766132901) (lf 3391821)) (node (lf 15100813469) (lf 12819325111) (lf 139104127590573) (lf 3441023)) (node (lf 1384489) (lf 6241755205) (lf 16712130745) (lf 15033983072))) (node (node (lf 1155085) (lf 132503030849681) (lf 53332555702301) (lf 3424553)) (node (lf 3691192343) (lf 106115288703145) (lf 127008828350631) (lf 3473761)) (node (lf 29140078370853) (lf 565315) (lf 132507192058063) (lf 125354795368476)) (node (lf 8560118009301034123400) (lf 5436465167) (lf 1711436586065690684) (lf 15301697636))) (node (node (lf 113809185431687) (lf 3959873587) (lf 16980353229) (lf 3522869)) (node (lf 1270064576834265106) (lf 16845856923) (lf 136904835899561) (lf 3539303)) (node (lf 125906229502117) (lf 1026932878448541828) (lf 132507192107185) (lf 98967321215016)) (node (lf 7315234853) (lf 5436448785) (lf 141304224686273) (lf 16107159664))))) (node (node (node (node (lf 9518817198302440767492) (lf 11611185293) (lf 62128917192721) (lf 141303419248833)) (node (lf 13892706439) (lf 12550856883) (lf 794715) (lf 3506487)) (node (lf 14698111123) (lf 68723570860085) (lf 1117024664621449384) (lf 3285391)) (node (lf 8412490009117514285188) (lf 581639) (lf 9445818464107210014896) (lf 16644374568))) (node (node (lf 10000343173) (lf 12819226791) (lf 1728659) (lf 3514795)) (node (lf 82814444134824463330082835) (lf 101167217803412) (lf 6913040483) (lf 3408201)) (node (lf 990879889489035404) (lf 69823350956079) (lf 68726792429645) (lf 3219847)) (node (lf 127005338443943) (lf 1925325) (lf 2056419) (lf 138550679928886))) (node (node (lf 11208351879) (lf 35737416572945) (lf 16644833432) (lf 3391773)) (node (lf 12147957909) (lf 9076626847213796245654) (lf 1044961022799544484) (lf 3473751)) (node (lf 123705863938193) (lf 175926223028284) (lf 9298226494919463764140) (lf 9664708624)) (node (lf 162730942472228) (lf 15906513101) (lf 2056315) (lf 1032259))) (node (node (lf 112710479126669) (lf 132504104607917) (lf 12839492372788972978204) (lf 3195179)) (node (lf 100615582834823) (lf 7084382990303170461848) (lf 9076843046387410583718) (lf 3375461)) (node (lf 55528894341157) (lf 1630403) (lf 1076488969238724782) (lf 12080930868)) (node (lf 1433773) (lf 14027448463) (lf 1153060609606910172) (lf 16644882534)))) (node (node (node (lf 1204359) (lf 1433647) (lf 132505178595473) (lf 3162371)) (node (lf 1225005488064806924) (lf 1387141674136125476) (lf 8523620431) (lf 3350935)) (node (lf 51131384569869) (lf 68723839311925) (lf 1007723) (lf 3408241)) (node (lf 30239724216359) (lf 126457663250626) (lf 9445818463007429755056) (lf 123157382692916))) (node (node (lf 11074117765) (lf 16040452239) (lf 1728661) (lf 3440913)) (node (lf 7748434236364146507923) (lf 1396149973036711974) (lf 1876069) (lf 3539273)) (node (lf 855771900466610318) (lf 11732696719620923932718) (lf 110016824868412175078228012) (lf 3441021)) (node (lf 100617059360903) (lf 1794243) (lf 1859763) (lf 126456722931776))) (node (node (lf 13356032135) (lf 91880723694654925561987088) (lf 16846119067) (lf 3309861)) (node (lf 12147925125) (lf 101717107974313) (lf 61029808136231) (lf 3244381)) (node (lf 319523) (lf 141300197695665) (lf 62129856897071) (lf 126454038577176)) (node (lf 101716705222821) (lf 13758931085) (lf 8523833403) (lf 15033262176))) (node (node (lf 112711552966797) (lf 132504104607889) (lf 14832853149) (lf 3326251)) (node (lf 153933305790484) (lf 1531963) (lf 136904835916005) (lf 3506533)) (node (lf 88255274378863047984037892) (lf 6778626117) (lf 1657386792662171696) (lf 15302156388)) (node (lf 1532067) (lf 1071971074416623758) (lf 140754468831452) (lf 2031723)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 132506252353681) (lf 3252619)) (node (lf 6493974569610265067656) (lf 1387141674136010772) (lf 1843297) (lf 3473729)) (node (lf 10478164998020038557708) (lf 68723570810925) (lf 2056427) (lf 3506545)) (node (lf 56627600613383) (lf 22012280900) (lf 811091) (lf 16644472884))) (node (node (lf 7231862348606289805445) (lf 62125695688745) (lf 120960373522580) (lf 3277077)) (node (lf 15944596496389) (lf 11437260579116744491030) (lf 1603336999258325028) (lf 3260747)) (node (lf 104463940632718) (lf 106115691372719) (lf 139104396091597) (lf 3359103)) (node (lf 6715398561535624495238) (lf 5436448837) (lf 16712130743) (lf 138551351017536))) (node (node (lf 756688309476966532) (lf 132503030849705) (lf 53332555816989) (lf 3326247)) (node (lf 1677910035) (lf 136902151184567) (lf 1612349146650951718) (lf 3375457)) (node (lf 1466531) (lf 1153027620231053472) (lf 110620845065368920025317422) (lf 100066027552796)) (node (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 1135045110511911098) (lf 138553498501216))) (node (node (lf 1171471) (lf 3691421747) (lf 139103322218701) (lf 3424565)) (node (lf 18790686740) (lf 4228341787) (lf 136904835915945) (lf 3424615)) (node (lf 99517145063557) (lf 15369609413) (lf 1657386792527724592) (lf 2031779)) (node (lf 4094042157) (lf 62128917192783) (lf 141304224751841) (lf 1925246)))) (node (node (node (lf 2483200005) (lf 11879702695) (lf 1728595) (lf 3350935)) (node (lf 7674638256168252850312) (lf 101167217918116) (lf 15101206689) (lf 3178821)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 62129722662957) (lf 3424627)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 2056439) (lf 126456051843126))) (node (node (lf 4765048839) (lf 26941055115281) (lf 2040033) (lf 3473689)) (node (lf 10182836931262867980292) (lf 101717107859607) (lf 128108474179749) (lf 3490125)) (node (lf 12953329809) (lf 12819292335) (lf 130307497500845) (lf 3473791)) (node (lf 26940786663461) (lf 7315497029) (lf 17249018089) (lf 15301640259))) (node (node (lf 42333143965709) (lf 106114751766697) (lf 68725987057693) (lf 3457321)) (node (lf 3691175955) (lf 136902151184565) (lf 131407143297191) (lf 3490145)) (node (lf 55528357437477) (lf 581699) (lf 132507192058031) (lf 126454307012636)) (node (lf 8560118009301034107016) (lf 647239) (lf 1711436586065559612) (lf 131956697071716))) (node (node (lf 11745239183) (lf 3691405331) (lf 14832738461) (lf 3359031)) (node (lf 10537361555) (lf 1126004372998078618) (lf 136905372803241) (lf 3309933)) (node (lf 125905692565637) (lf 1630279) (lf 141303419363505) (lf 100066832859176)) (node (lf 7315365933) (lf 62128917192781) (lf 141304224555201) (lf 16913465468))))) (node (node (node (node (lf 1106053) (lf 15906218149) (lf 101553901350691461298487312) (lf 1157563659344281792)) (node (lf 13892968591) (lf 12282388627) (lf 8523620443) (lf 3522871)) (node (lf 14698373275) (lf 68723570860061) (lf 893035) (lf 3309935)) (node (lf 8412526037914533249156) (lf 6912860231) (lf 8892402629997261095088) (lf 138549740404776))) (node (node (lf 11074084997) (lf 11745419407) (lf 14698569875) (lf 3547567)) (node (lf 10134659219) (lf 1499191) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 10805797015) (lf 69823216705591) (lf 68726792429613) (lf 3375485)) (node (lf 100616656707719) (lf 1695939) (lf 2056403) (lf 12214845494))) (node (node (lf 13355835527) (lf 62126769446953) (lf 761947) (lf 3490077)) (node (lf 99516339626117) (lf 9076653869361651826838) (lf 1062975421309026468) (lf 3490135)) (node (lf 123708011454621) (lf 175926223028272) (lf 1957999) (lf 98966247473176)) (node (lf 97318121824421) (lf 14027432077) (lf 8523849851) (lf 1597566))) (node (node (lf 112711552868493) (lf 106114751733905) (lf 15101305051) (lf 3244331)) (node (lf 12282159251) (lf 9150418326558640242840) (lf 9076870068535266164902) (lf 3391845)) (node (lf 55528357404677) (lf 1728707) (lf 1974385) (lf 1597603)) (node (lf 1532077) (lf 16040714439) (lf 140754468946156) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 3288719399) (lf 132506252353741) (lf 3187075)) (node (lf 1225023082331250702) (lf 1387141674136125460) (lf 1040475) (lf 3375425)) (node (lf 10478020865789331144716) (lf 35738221912093) (lf 1941739) (lf 3441009)) (node (lf 56628003282983) (lf 113263053914246) (lf 1007715) (lf 126455917625396))) (node (node (lf 13221601413) (lf 8781505959783715618958) (lf 1810629) (lf 3457297)) (node (lf 1220629) (lf 1396149973036711958) (lf 59930162274341) (lf 3162443)) (node (lf 104464343318678) (lf 11732696719070832541742) (lf 139104396091621) (lf 3473789)) (node (lf 127005875364007) (lf 1925339) (lf 1728691) (lf 12885778496))) (node (node (lf 7305658333200028598407) (lf 91882494649641645491191824) (lf 1126020867820241050) (lf 3211559)) (node (lf 6641530511650192507012) (lf 101717107974297) (lf 1612349146651181126) (lf 3277149)) (node (lf 811043) (lf 869299194036617376) (lf 69826572574767) (lf 16644243480)) (node (lf 128104984289445) (lf 15906611405) (lf 16980599003) (lf 15772418144))) (node (node (lf 774704907479523460) (lf 8855301943827497320616) (lf 15101305037) (lf 3178801)) (node (lf 153933305790484) (lf 4228358203) (lf 128108608659625) (lf 3539301)) (node (lf 99517413531813) (lf 5167947781) (lf 13577312605488510795824) (lf 15436374118)) (node (lf 1053944579064430754) (lf 1712209) (lf 8523735103) (lf 2031851)))) (node (node (node (lf 873787397950718084) (lf 7449468967) (lf 1080987069898670284) (lf 3260675)) (node (lf 7674566190327676371080) (lf 101716973740181) (lf 6510321745) (lf 3506497)) (node (lf 86322065875085) (lf 68723570810909) (lf 1941613) (lf 3539313)) (node (lf 56628540203047) (lf 22012362822) (lf 811059) (lf 12080627764))) (node (node (lf 1105927) (lf 35737416622097) (lf 680007) (lf 3375385)) (node (lf 29139004497941) (lf 101717107957927) (lf 1603340847750348836) (lf 3293515)) (node (lf 10805813393) (lf 12953575607) (lf 139104396091565) (lf 3383707)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 16577781943) (lf 12885934144))) (node (node (lf 756688309946753158) (lf 106114751783057) (lf 68725718605853) (lf 3375401)) (node (lf 30238247673863) (lf 136901614297257) (lf 13208364209366475784230) (lf 3408225)) (node (lf 1859747) (lf 9445602264933327044768) (lf 110621361578709332567638062) (lf 13087506460)) (node (lf 8560081976655523119240) (lf 1695823) (lf 2072701) (lf 15033417824))) (node (node (lf 1216014783430647814) (lf 3959857203) (lf 123709890863261) (lf 3473717)) (node (lf 1269787) (lf 16845889723) (lf 136905372803301) (lf 3457383)) (node (lf 125906229469349) (lf 13758931077) (lf 141303419363565) (lf 1032227)) (node (lf 7315267629) (lf 6510223437) (lf 141304224751809) (lf 16644964464)))) (node (node (node (lf 4630683653) (lf 12819243183) (lf 745555) (lf 3416479)) (node (lf 7674638256168252833928) (lf 101167217918100) (lf 17248821409) (lf 3227973)) (node (lf 990879889489084564) (lf 69823350956091) (lf 68727060930637) (lf 3252619)) (node (lf 88859811120685952352403462) (lf 1695949) (lf 2023651) (lf 12214689846))) (node (node (lf 10134560903) (lf 62125695672361) (lf 1843353) (lf 3490073)) (node (lf 10537312403) (lf 7010591510958326464662) (lf 130307497435301) (lf 3178833)) (node (lf 15100813457) (lf 1581121) (lf 139104127393965) (lf 3539327)) (node (lf 1333091880732508196) (lf 7315628109) (lf 17249018041) (lf 2031683))) (node (node (lf 86321394720901) (lf 97318390276241) (lf 68725718491165) (lf 3506473)) (node (lf 3691175943) (lf 136901614280873) (lf 9076870068535266394310) (lf 3514795)) (node (lf 29139809902597) (lf 680003) (lf 132507191861423) (lf 16644276252)) (node (lf 385069) (lf 909391) (lf 14020088513050138345532) (lf 16644866148))) (node (node (lf 13892722831) (lf 12282405043) (lf 16980353181) (lf 3408183)) (node (lf 12550643867) (lf 35738222026805) (lf 1080992019110461608) (lf 3342701)) (node (lf 125906229436549) (lf 647239) (lf 132507057856721) (lf 105564391079976)) (node (lf 11879686309) (lf 7584096337) (lf 141303956250849) (lf 2031742))))) (node (node (node (node (lf 1335429) (lf 15906218125) (lf 132506252353743) (lf 1157563658807279808)) (node (lf 927837190414786694) (lf 1482805) (lf 794703) (lf 3211583)) (node (lf 981886983818403986) (lf 35738221977645) (lf 909419) (lf 3342703)) (node (lf 8412526040113556504708) (lf 6912794631) (lf 9445818464107209818288) (lf 11275321384))) (node (node (lf 13221568645) (lf 16040452263) (lf 1810643) (lf 3383707)) (node (lf 10403094675) (lf 34638307680295) (lf 15504023779) (lf 3457353)) (node (lf 12819112091) (lf 69823216672815) (lf 68726792233005) (lf 3391869)) (node (lf 127005875314855) (lf 1794255) (lf 2056371) (lf 123158187999296))) (node (node (lf 11208417415) (lf 62125695639569) (lf 745555) (lf 3178789)) (node (lf 10537312389) (lf 9076653868811560468630) (lf 1062977070777794724) (lf 3539287)) (node (lf 123708011454609) (lf 175926223011888) (lf 69826572574823) (lf 100065759117336)) (node (lf 128104447402149) (lf 14832738501) (lf 8389615707) (lf 125359358771296))) (node (node (lf 95118293049477) (lf 132504104607913) (lf 123709890977949) (lf 3260715)) (node (lf 12282159239) (lf 9150449853405433495704) (lf 9076870067985174806694) (lf 3424613)) (node (lf 55528894275589) (lf 1859779) (lf 62129856946225) (lf 15033172003)) (node (lf 1532079) (lf 13893165199) (lf 140754468946140) (lf 15436071014)))) (node (node (node (lf 1597575) (lf 4228259887) (lf 123709085556881) (lf 3195139)) (node (lf 1225023082331250700) (lf 1387137825643986964) (lf 1040463) (lf 3408193)) (node (lf 10478164980977407000588) (lf 68723839311917) (lf 1958123) (lf 3457393)) (node (lf 30239321546759) (lf 180325276237892) (lf 1007699) (lf 12080472116))) (node (node (lf 11074183301) (lf 1450033) (lf 1810581) (lf 3522833)) (node (lf 15944596496403) (lf 1396146124410372118) (lf 1603340847750594628) (lf 3195211)) (node (lf 104464343318670) (lf 106115691405495) (lf 132507057823949) (lf 3506557)) (node (lf 127005338427527) (lf 1053962173398220994) (lf 1126035161941164210) (lf 131954281152576))) (node (node (lf 92918464454791) (lf 106114751783081) (lf 1810525) (lf 3227943)) (node (lf 1237015) (lf 136901614297269) (lf 1612349146651181094) (lf 3211615)) (node (lf 1351843) (lf 1153027620231119024) (lf 69826438291535) (lf 10201579544)) (node (lf 128105521160357) (lf 14832738445) (lf 16980598971) (lf 131956428636256))) (node (node (lf 918828891648401540) (lf 8855234388183685070992) (lf 16980386013) (lf 3375413)) (node (lf 153933305790484) (lf 4094124083) (lf 136905372803303) (lf 3359079)) (node (lf 95119098552453) (lf 6778560517) (lf 13577312605488510795824) (lf 1925283)) (node (lf 1417261) (lf 6510223439) (lf 1720444884832075838) (lf 16912449643)))) (node (node (node (lf 1089541) (lf 4228243471) (lf 1008921229322190992) (lf 3293443)) (node (lf 7674638247921714299016) (lf 99517816152213) (lf 193520556802128) (lf 3522881)) (node (lf 88521223348365) (lf 68723570745373) (lf 68727060930661) (lf 3359091)) (node (lf 56628540137479) (lf 22012362820) (lf 679987) (lf 105565330604086))) (node (node (lf 2617434119) (lf 62126769446959) (lf 581655) (lf 3408153)) (node (lf 29138736029701) (lf 105015777091751) (lf 125909316706469) (lf 3342667)) (node (lf 12953329821) (lf 12953575599) (lf 139104127590605) (lf 3408255)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 16712130793) (lf 15033172035))) (node (node (lf 756688309946753156) (lf 132504104607919) (lf 68725987057741) (lf 3408169)) (node (lf 1677910023) (lf 136901614297241) (lf 128108608413863) (lf 3440993)) (node (lf 1351717) (lf 1153027619828400288) (lf 110621361574202983892762670) (lf 123155772080156)) (node (lf 8560118005452542083208) (lf 663631) (lf 1711436586065690716) (lf 126459138850916))) (node (node (lf 9731956871) (lf 3557187603) (lf 139103322218653) (lf 3506485)) (node (lf 1270064576834273307) (lf 12550824091) (lf 132506789388457) (lf 3506535)) (node (lf 125905424130181) (lf 15369543813) (lf 132507192107217) (lf 1335422)) (node (lf 4094009381) (lf 7583965261) (lf 141304224686305) (lf 138554572243056)))) (node (node (node (lf 4630814725) (lf 11879702671) (lf 679955) (lf 3449251)) (node (lf 1204243) (lf 828761849185206420) (lf 1153045214430625952) (lf 3342661)) (node (lf 990879889489084556) (lf 35738356211759) (lf 68727060930605) (lf 3449251)) (node (lf 100617059377319) (lf 1679555) (lf 2023635) (lf 131953610063926))) (node (node (lf 11208302727) (lf 35737416605713) (lf 2039961) (lf 3522841)) (node (lf 12147925139) (lf 9076653869361651925158) (lf 1062977070778040516) (lf 3359063)) (node (lf 15101075617) (lf 35738356260913) (lf 8855504637150434525356) (lf 123154966773776)) (node (lf 162730472685604) (lf 100344827939109294114897932) (lf 16712016057) (lf 2031811))) (node (node (lf 112709673787525) (lf 132503030833321) (lf 12839492374438441861196) (lf 3522857)) (node (lf 100615582834835) (lf 136902151184553) (lf 9076870068535266394278) (lf 3539297)) (node (lf 55528894308389) (lf 811075) (lf 131407143362735) (lf 10470015004)) (node (lf 876591) (lf 14027448519) (lf 1711436585126035516) (lf 15301853284))) (node (node (lf 113811198713999) (lf 12550840499) (lf 139103053652125) (lf 3424567)) (node (lf 14698127515) (lf 35738222026781) (lf 1117020816129425576) (lf 3211631)) (node (lf 6641602578041397330052) (lf 6912860231) (lf 132507057856689) (lf 123156577386536)) (node (lf 11879686285) (lf 6510223377) (lf 141303956250817) (lf 16912466044))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc242f4847d0eb9 0xaf42d082c49003 0x18e438f86d6857b 0x200e13e82c0858b) (w 0x201606281730545 0x884098804907d5 0x1ca43724807843a 0x1ba404c70b0dcb)) (q (w 0x1cd435f480b8796 0x203e39a867a901b 0x9cc07682ad0c6a 0x204e39487269023) (w 0x16ac26f48158daa 0x151c2f748178b42 0x206e13982ac9033 0x1c9440ec7350e65))) (q (q (w 0x2086409870a903f 0xa32411c5690bae 0x165c1848825816a 0x17d42f987a6904f) (w 0x1f4c30087b29053 0x166c2f1482b9052 0xcc419b81ec905b 0x20c625184cc905f)) (q (w 0x1ec2321c7290c85 0x1a3a419c7d1027e 0x17d43da48358e52 0x1c8c35748378ffe) (w 0x189c38b85989073 0x19ce38f86728e2f 0x1b0a41dc8370ff9 0x19ba41ec6f50e22)))) (q (q (q (w 0x1b7436d483f901e 0x210641a86708db7 0x1c92421c7350d19 0x203c34648458e6a) (w 0x212612d81ec908f 0xaaa425c26706ad 0x1cd4384484d8cf6 0x17aa428c6ef109f)) (q (w 0x211c1a248538a5a 0x188e311864490ab 0xe6c33486d10d69 0xa0414e464583c2) (w 0x2fc00a4857817e 0x216e0b682a290b3 0x19ae0f0861b0cd5 0x217619a81a50579))) (q (q (w 0x7b242fc5950965 0xc641a248618b9e 0x21960fe81ec90c7 0x52433c7290ce1) (w 0x17aa3dfc7730f7e 0x19da23fc47f0a66 0x3ec00a48698dba 0x69c2da84e490d7)) (q (w 0x21be13e829c90db 0xd14421c8430e65 0x21ce16e85c090e3 0x21d60a7815103ad) (w 0x1bba43bc5150bd5 0x21ee37188798e6a 0x21f62cf85ad0585 0x1cca334c66903c1))))) (q (q (q (q (w 0x213e2f78733909e 0x206243fc1a903b1 0x211c1a148819086 0x189c33d82ae9107) (w 0x19ce339872a910b 0x176a443c71f0e55 0x32c42c48898ce6 0x222e420828c90b3)) (q (w 0xd32446c5430b09 0x1c9a447c2230436 0x22461a18835906a 0x224e33887290cad) (w 0x225632c871f0d21 0x108444bc5d10b5d 0x4ce15b81329133 0x154c1cd88390dfd))) (q (q (w 0x154e38f86c0856f 0x1b5c360c71f0d49 0x1d3a41cc3950daf 0x1c7c33f489b8912) (w 0x1c74308467f8e72 0x150244ec0030cca 0x227e25f84c3040a 0x228626184310545)) (q (w 0x1c34451c71f0cb1 0x229e2278432914b 0x227a454c5150bb1 0x9cc14548ab86ee) (w 0x22be2c684b0915b 0xd12458c27d053d 0x9cc15548b38642 0x22de0af84b2916b)))) (q (q (q (w 0x2aa30cc61b0c31 0xa0c2d7461b8502 0x22ee40687249173 0x1a0c362c6dd0d89) (w 0x22f614181ec8d07 0x176a45fc3211169 0x205424b48c18b8a 0x231619783509187)) (q (w 0xd0a463c8910bb5 0x232e14688c99082 0x1602466c3fd092d 0x150c467c5890402) (w 0x7240d948d18b02 0x20d42ec48d38436 0x235e185834711ab 0x1aaa46cc683055d))) (q (q (w 0xff434283950c4a 0x1e9406c8273055e 0x1e5246dc37b0912 0x236e46d88dd8912) (w 0x162446fc4890ff1 0x236c470c38d07be 0xb4c16d81b30436 0x12c0c4815106c6)) (q (w 0x239628f85d891c7 0x3cc2ef88130c6d 0x2d422d831111cf 0x3f4167875f0f2a) (w 0x86c0f685150366 0x5442c488cf0b02 0x1b7435448e98fe6 0xe54476c65d11d7)))))) (q (q (q (q (q (w 0x23be12283fd0382 0x86c0d982bb0265 0x23bc3fc858911d2 0x1ed41c683e707be) (w 0xd8c47184890f0e 0x12c0c4815106f6 0x2382099c4d709b6 0x159c2ec48e186c6)) (q (w 0x23a631a80f091c7 0x23ce33d88f18c4e 0x36413988f5855e 0x12243d2879511ef) (w 0x4cc47cc1a705ba 0x189431f41338312 0x4ce099889a8c7f 0x3c247dc13706ad))) (q (q (w 0x4cc2e048fd819e 0xa099c4d70b62 0x2132308c6130c22 0x18dc07946138c4e) (w 0x88c10d834e909b 0x88c10d835291ff 0x112e22580aa9203 0x160c2c483c30a85)) (q (w 0x24161f685889207 0x3b2483c0fd0259 0x22f41604909819e 0xa6a485c151035a) (w 0xbd42d7490d84fa 0x5440f6890b0506 0x189432f490f835a 0x1a1631286848cbf)))) (q (q (q (w 0x7b2488c2810029 0xff41ca49138346 0x245e07e811e922b 0x782312c6250cf1) (w 0xb3c4584679913a 0x1b5e36b8496913b 0x12ba332c66503c1 0x1ac41cd49198b1a)) (q (w 0xa740b989108d63 0x20d42ef49118546 0x1c3e388870e9237 0x247624b85730db2) (w 0x247e1fe86d71229 0x24863ff85f10ff1 0x7b40d985cf1171 0x1624467821b0392))) (q (q (w 0x3fc22641c982a2 0x19c43948636919f 0x249637286a29247 0x2454355865f037d) (w 0xa72493c77d0f5e 0x1c443534929805e 0x3cc496c63b1257 0x24c613882a0925f)) (q (w 0xd12499c2cf1219 0x24bc48a49358d22 0x24de1678802925f 0xa49cc5390981) (w 0x196a305c60d0c16 0x196e31d860d8e22 0xd3246cc8d90871 0x1c7c31c493b8276))))) (q (q (q (q (w 0x3b449fc691127b 0x234a4a1c3451283 0x12243da48d382a2 0x251e1b1838c928b) (w 0x12244a4c8ef0f0d 0x25360c4837b1297 0xe341ef858911be 0xd8c10d81a3128a)) (q (w 0x253e26b84db0096 0x109e2d784270bcd 0x136c26b804b11c1 0x254e491828e92a3) (w 0x252c4a8495581e6 0x25464a2818906f6 0x1e243d4815f124d 0x7f449c894b0efa))) (q (q (w 0x6241bd856504da 0x253c0d982cf09b2 0x135c2e0804b02a2 0x109a136c9510b62) (w 0xad446f81c90b4a 0x1e1a0e4c1510366 0xf7c0e444278912 0x12c1b1838d0752)) (q (w 0x135c2e0894f09b2 0x72613685b109b6 0xd8c2c483df0719 0x62447c81c884db) (w 0x135c2d885c11136 0x1e2613982ae8393 0xb4c46988db11c1 0x16c42e081c905b6)))) (q (q (q (w 0x136c26b804b0312 0x4d409141c99136 0x62447b87a491b7 0x238644d84890f2a) (w 0x248447081a71291 0x6241bd8489106e 0x2442470c1c90baa 0x25240a888f785ba)) (q (w 0x6241bd88371242 0x54402588590baa 0x21bc0d948f986c6 0x122447c491182a2) (w 0x23da0e4c1c911c2 0xd8c0a8804b10b2 0x10e42cb82ae91c3 0x23e61bb84c291ef))) (q (q (w 0x10e23fbc94d0fed 0x1afc47b49278b2e 0x12243d248f78cf6 0x251413687f69293) (w 0x136c26b85bd0266 0x2232136c04b0392 0xa0400a860702fa 0x9b42e0829d0546)) (q (w 0x216426d84d70b62 0x124c0e488e102a2 0xf7c1ce821b03c6 0x12c0f48363071a) (w 0x10cc09b848083d3 0x16b414080150062 0xb6c1a6829d0546 0xe341ce83a703d2))))))) (q (q (q (q (q (q (w 0x12c42c82230436 0x124c0e4836302a2 0x9b649f80f083d3 0xb3c43747f7868e) (w 0x216447081e90366 0x7a6025815106c6 0x21662e28321118d 0x6fa446c0b701e5)) (q (w 0x12c4a348e182be 0x253607d811c9297 0x2624a7c6a10729 0x16442ed495180c2) (w 0x19c4393828d12af 0x256e36a89598c3a 0x21a631e88690519 0x23c606c88f111ed))) (q (q (w 0x48c08e805d10d5 0x23c2435c431085a 0x252444d818906f6 0x19c130809891e3) (w 0x39407e801503da 0x1d0c19a8131025e 0x12c0a883630ebe 0x7b4033812291ef)) (q (w 0x4bc00a80fd018e 0xcd4098495d81ca 0x145c227891c92bf 0x23dc3ef895d048e) (w 0x5441b187870ebe 0xff44af83350096 0xea40d681a70912 0xd8c1c683e707be)))) (q (q (q (w 0x190c31b48f78096 0xc5407681118222 0x237c47b80b508b6 0x2a406780151156) (w 0xcd4097895f01ea 0xe7426c84d702a2 0xd8c1c683e70752 0x24b4078438d8096)) (q (w 0x1b5a4aec91511ef 0x257e48a83fd08b6 0x4dc46f84890ebe 0x226c1bd85ff071a) (w 0xe364a288f10392 0xe344b0c489106d 0x23bc2448920871b 0x1e141c6818906f6))) (q (q (w 0x1e160e488f1034e 0x144c48781e50ba5 0x249c146490f8b4a 0x189c30e86bf0ce2) (w 0x33c07686350c6e 0x16c41bd85bd121e 0x252c1d3830b09b2 0x724478838d0f0a)) (q (w 0x12541c746279136 0xdec31d86210d4e 0x1694227843306d2 0x33c2e185db01e2) (w 0x1a9e31b80f08c43 0x33c31087270c3a 0x16f448746218616 0xe9c31380ad0c42))))) (q (q (q (q (w 0x72426c85b11296 0xe343c2889b11e2 0x189e26187de8c43 0xa2c3c3815702be) (w 0x14542ec85910b8a 0x1c941a3822f0b0a 0x243e185866f0d1a 0x90c09881350e85)) (q (w 0x258e1a183470632 0xa2c47081570c4d 0x187430f86710cb2 0x33c4b1868f0d22) (w 0x22a42c785910872 0x2d43ef875f097e 0x18e432c80f311c2 0x1a44394871f0e4e))) (q (q (w 0x5230ec30b0d1e 0x39404c809b0042 0x1d0c1178963026a 0x239a30fc3470486) (w 0x187c3af80b508b6 0xd1c11785850a2a 0x5440c487870c3a 0x243c39a86bf0616)) (q (w 0x187605a80f28b0b 0x187e14680ad0865 0xcf430384890b09 0xf9c47884930392) (w 0x136426d889b07be 0xdec1b1804b09ae 0xa142d743e78f0a 0x23b447045858846)))) (q (q (q (w 0x12243ef46278726 0xddc21386270c73 0xda43108585002a 0x5440c488f107ce) (w 0x12c1b1837b0b62 0x3ec05543e789b2 0x108c14284d9817a 0x7a41f388dc8c43)) (q (w 0xf9c1c688dc87cf 0x69c47841e983d2 0x12243ff41e983d2 0x7240f48133071b) (w 0x4ce21f804b128e 0x19ec0e4c7350ca9 0xf9e2f8858883d3 0xa2a313c0ff0239))) (q (q (w 0x145c2eb46599192 0xbe417b85ae8ce3 0x147c18985d885ef 0x1afe11280868cf7) (w 0x10e2393c243068d 0x1f3a159c2b30d06 0x10ec3e946838876 0x20fe41f828c8f0b)) (q (w 0x211e1a288470561 0x4cc454c43b0fa9 0x239e16785c09193 0xd1a478c941068d) (w 0x1654258490f8622 0x3ca4b1c28f1283 0x15aa4b2c1c10cb6 0x164c266484f909e)))))) (q (q (q (q (q (w 0x7f414d49678872 0x25a610085e50b4e 0x26a4b5c4010729 0x1c7c39c496d80f6) (w 0x13ac25384e292df 0x221c37349718b62 0x9f44948932910f 0x176442286ee9253)) (q (w 0x21162518517099e 0x79413f81830535 0x25d649680ea92e7 0x12c1614977872a) (w 0xbc3df49798092 0x9f414e890d014a 0x25f61f2856092f7 0x48a4bfc9250725))) (q (q (w 0x154432249818406 0x164c26849838a9e 0x15ac42884cc930b 0x261e25384de90a3) (w 0x21124c4c71f0e19 0x15aa422c5c50a8e 0x23140f6498b9012 0x23161ab826304ae)) (q (w 0x1b9a4c6c58d0999 0x1b7437546e78e3e 0x1bce4b786f28dd7 0xd441ab8263105d) (w 0x1bd638886f492df 0x17620e4c1c90ddd 0x1c4437446ef8a2e 0x1a964c486a48dd3)))) (q (q (q (w 0x262620083970ae6 0x20ba10dc21b06a9 0x263e1a8835704c2 0xafa4c8c07b0459) (w 0x261421c4993835a 0x265619781ec930b 0x17aa4cbc0fd05f5 0xda4259499988de)) (q (w 0x267607e811c9337 0x21924cfc52d0bc9 0x1042714865843a 0xa8c13f88649343) (w 0xe52432c357053a 0x15ca354c6dd0d52 0xa6a4d1c5d71042 0x10041cb49a58b56))) (q (q (w 0x26a62d5829e934f 0x268a30cc6190005 0x86c15f49a38b8a 0x6c4161421b8666) (w 0x26b61c084d29357 0xa7a4d7c07b0261 0x88c16149b182fa 0xe52111c27d1006)) (q (w 0x151c2b889b38d4a 0x128c26749b58802 0x26e62da8992936f 0x15aa4ddc5b51005) (w 0x1a6434b49bd8a8e 0x26fe18c82be8d2f 0xcec15e82250261 0x270e01581229383))))) (q (q (q (q (w 0x27161c084a309a1 0x18f24e3c5c30bd1 0x20bc1aa46eb8dd6 0x11c15f49c9827e) (w 0x273625384dc9397 0x13124e7c5c50bdd 0x274e2f189d18b46 0x21942d3850d0bc9)) (q (w 0x60a432c351053a 0x202a4eac02b0406 0x10c35f480b805a 0x1afe0a789d48087) (w 0x158a289c5130ba5 0xd8c1c545638a1e 0x12a61b384a88717 0x6ca1bcc36106f1))) (q (q (w 0x5440db41b382a2 0x6d60a881b4836f 0x14fa2b0c50f0ac1 0x14342a0453f8a1a) (w 0x143628685428a83 0x5fa0c1c14f0305 0x53c0c2417f829e 0x61e0a78186830b)) (q (w 0x24da0c0c14f0301 0x16cc47345438b66 0x143e287897c8ba7 0x14a2295c5050a55) (w 0x52c0cc45298a0a 0x6760a5819c8333 0xdc20a5c14b0335 0x5240b4419b86b2)))) (q (q (q (w 0xdc6283855482d3 0x12922aac5070aad 0x5240b544a58a12 0x5ae073885c8293) (w 0x242a2abc2cf1251 0x7ac4b9485d8b6a 0x239e09d898e83d7 0x260a485c2471311)) (q (w 0x87c40349298a0e 0x21ae1b0886a900f 0xa30bc6170005 0x1854001460f8c1e) (w 0x28e31880a28007 0x78230ac66103c1 0x199c0f046318cc6 0x1986356839a83c3))) (q (q (w 0xe6a331c6af0735 0x1ad41cd46678d66 0xe6e35b839a8d5b 0xefa357c6b9077d) (w 0x1b8425243bf8d76 0x1ace38c8598894b 0x28a2ccc71b0b31 0x1ca435740a38e6a)) (q (w 0x1ace39486b28d5f 0x1662316c7110c59 0x1b7431e45998e3e 0xefe36e83be8c7b) (w 0x1852317c6990c5d 0x1c8433046158e42 0x183e391860e8cc3 0x198a318c7230c61)))))))) (q (q (q (q (q (q (q (w 0x1c7432446638e46 0x193e38e864e8c93 0xa34cc71d0d39 0x1c0c0f040038e06) (w 0x199e381866683c3 0x1902314c6d10c51 0x1b4430b46418da2 0x1a7636886ac8c2f)) (q (w 0x52329c68b0ca5 0xd9400a43a5874a 0xd861b0801486cb 0x521b1c3630029) (w 0xe7c00a436786ce 0xeae1d58014873f 0x52345c7c50029 0x1d5400a46ad8f72))) (q (q (w 0x4e00983ae802b 0xeba35ac765075d 0x3c1d740098012 0xebe3b786b4801f) (w 0xd9a254c1550951 0xb440b5436782aa 0x5360a684a482d7 0x1ab2252c7770d15)) (q (w 0x1d4400a468b8ed2 0x1ab642e82bc802b 0x258a35ac13510d5 0x57c25a46b782be) (w 0x57c42f828a8d73 0x9dc13a86788d77 0x219c37286ba8da3 0x3c00987be8d77)))) (q (q (q (w 0x12c236ec7ed0012 0x250414546e18dca 0x1cc439586250dce 0x1c0e0af85170bb2) (w 0x69c388c5b509c5 0x7d41dd86448e33 0x1c6e25884b30a0a 0xdac02d83f90d5d)) (q (w 0x15ca357c52308ba 0x100c0e1871d914a 0x1ba42584403848e 0x1c0c145858d0cea) (w 0x17aa38fc51702be 0x9844ca472188fa 0x1c8e1ab835104aa 0x1c0e38185910e3d))) (q (q (w 0x170c27385450bdd 0xdec48a471f8b46 0x1cd6017829a8e53 0x7b40f5c1eb04fe) (w 0xd5c1a88969043a 0x1afc091475190ca 0x12c42c685d68eab 0xe5a3b2c6e51026)) (q (w 0x1b5c1cb476f87fa 0x1ee6102853e8daf 0x17942f3829b079a 0x21821e6c59b0b42) (w 0x1f162f585e70402 0x19e60c681930cf1 0xa7401782050305 0x17ac2f385a70536))))) (q (q (q (q (w 0x9fc0f5829c90bb 0x98412a81ec83d7 0x2196068861090c3 0xe6a435c3190699) (w 0x3ca1f9c3f307f6 0x6444db48a58166 0x258e343832c926f 0x25ce07882a90381)) (q (w 0x1c524bec245068d 0x18fc4b949838c7e 0x1bec29549738cbe 0x9ec156452b8d3a) (w 0xb02068c0d10df7 0xcd43d24989866a 0x2656164890c931f 0x179a4eac5970559))) (q (q (w 0x1dc09849d78b9e 0xe001863293b3 0xd12319c3cb00e1 0x185a4b9c69712e6) (w 0x151c26649db815e 0x164415549dd8946 0x27860c782ae93bf 0x1fcc004800f0949)) (q (w 0x2796164834c93c7 0x279e03b80610125 0x27924f4c2c90581 0x35443249e5866a) (w 0x27ae05688a690cb 0x1eec3e08517095d 0x1fba3ddc35906be 0x1f06282850b0bb2)))) (q (q (q (w 0x1a223f7c5c50ddd 0xcae176832b03c2 0xde24f6c31906a5 0x48c21983cb005a) (w 0x142c2eb43cb8192 0x27c62e485da93df 0x8442f749f3860a 0x2b407949f5841e)) (q (w 0xa8413e82e693ef 0xdc0df49f98546 0x27f6417835293f7 0x83c10689df13e9) (w 0x93430a866c93bf 0x1af633086bc849b 0xa72294c1f50a51 0x26424ffc27d0592))) (q (q (w 0x18fc07849918676 0x280e28484b09403 0x2816107820d0561 0x177a4f7c50513dd) (w 0xc044f84a0783e6 0xe00180ba93e3 0x26da01cc03909a1 0x133205dc211041a)) (q (w 0xe2504c3db07ba 0x16541564039806e 0x1d0c09d89fc9417 0x12ba4fec7770fe6) (w 0xef425a4a0d8946 0x2bc2314a0f8772 0x1ac433386110d9a 0x28462d385e688c7)))))) (q (q (q (q (q (w 0x19ac37e4a138542 0x12ba294c5050a52 0x141450146fd877a 0x285618e83429407) (w 0x27a250bc9190bb1 0xfbc1ca49e984fa 0xe05080029433 0x281a50dc03106c1)) (q (w 0x196c0e14a0783ea 0x27e250fc0f3143b 0x53c50d47558eaa 0x172e2e585ee9437) (w 0x288603e840b0131 0x2852511c2c501e1 0x8e43344a158602 0x6b426f4a258462))) (q (q (w 0x1a241964a278ab6 0xd1444a81c0865b 0x28a634b83428d13 0x6fa41cc839092d) (w 0x1a441a14a2b8312 0x24fc0794a2d927a 0x18ec4958396927f 0x28c61b78392945f)) (q (w 0x1b72519c0c913fd 0xdac1cd4a3588f2 0x28e60c881be946f 0x12ba51dc8f30561) (w 0x148c1d985d7110e 0x9ac09d8352910f 0x137411381ec947b 0x14d42d185cf09c6)))) (q (q (q (w 0x25251fc5eb0bce 0x1f42058481026a 0x22444604481874e 0x290637580f29123) (w 0x6fa521c93f0689 0xda41c94a458cb6 0x29260078a1a948f 0x1be2525c00906f1)) (q (w 0xc444634a4d8d0a 0x23541a148c788b6 0x122c242869c91ab 0x122e3098654890b) (w 0x184e3f9801313c5 0x70432dc65b01e1 0x24f447e82c293c7 0xd1434486910312))) (q (q (w 0x98c12b81ec91fb 0x54c0a7829a949f 0x1a3440782ac94a3 0x29561a1859114a7) (w 0xd1a52bc5c70bad 0x20d41a3491b9236 0x24d649e893494b3 0xa72254c5110951)) (q (w 0x22041a245118e6a 0x18fc37c47358b8a 0x296e03181229103 0x264a52ec07b0131) (w 0x32414e49938676 0x298603b809294bf 0x6fa531c1910aa9 0xf842b04a6583d2))))) (q (q (q (q (w 0xdac29184ae94cf 0x29ae1e4837894d3 0xaaa536c3710999 0xaba537c31f032a) (w 0x185c4328a71832e 0xdc2539c6690cca 0x8404c46ff8dfe 0x8fc1a34a758136)) (q (w 0x232646484de847f 0xc2c2ec4a7789ba 0x29ee25e843294f3 0x26404d802100e1) (w 0x29f606782bc8043 0x29fe2a385c51045 0x213e28b85c5109d 0x178a540c5f70bc5))) (q (q (w 0x16d44d54a838a5a 0x2a1638785709357 0x26824dac3811369 0xdfc26649a1807e) (w 0x230c2ef437f8a92 0x2a1e21084329187 0x2a2629881790981 0x1702545c5b10b81)) (q (w 0x137a546c5b109de 0x1302099c4dd0266 0x13d42e04a8f894e 0x13ac25384be9523) (w 0x2a560d889709527 0x9f42d989cb0a85 0x2a5e2f88a909397 0x4ca023c0470369)))) (q (q (q (w 0x2a662d884eb094e 0x2a6e2d884eb0b81 0x3aa54ec57f069d 0x20b454b4a9f816a) (w 0x21841ab4aa18a5a 0x20f42684aa38282 0x1cce3998568954b 0x2a9e09d88610699)) (q (w 0x259e406887912cd 0x12c2379c6f30bdd 0x20542ef4aa98946 0x205622b851d119a) (w 0x281e1878a07068d 0x212a555c0d90871 0x129c2d7484b85b2 0x2abe1858702955b))) (q (q (w 0xa8c14e82811435 0x10ec3db4ab18866 0xd0447185ee9567 0x1c5c34787370e4a) (w 0xd74139830b0d66 0xd7619085c506be 0x179a55ac5451531 0x8ac0984ab78bea)) (q (w 0x17dc209849e9573 0x90418383469577 0x2afe0428130957b 0x1f0a560c20502fd) (w 0x1ef421d87b70912 0x2b1616d829c9587 0x12ca563c6570385 0xd0a564c6750dd2))))))) (q (q (q (q (q (q (w 0x90c1a24acb94a6 0x2b3e0a2849e959b 0x15a2568c52d0981 0x1eea569c4af1012) (w 0xd641ad838f124a 0x1eee139828c86b3 0x1ce18c80730261 0x47256ac471093d)) (q (w 0x81c2a04ad7828a 0x2b6e2fd85e695b3 0xab2472c30f11c9 0x36456ec2730642) (w 0x924200857095bf 0x2b8e360869095c3 0x15ba572c2450ae1 0x16e414e456f8e1e))) (q (q (w 0xb6c2e04ae78b42 0x2bae0dc84fe95d3 0x2b062618ac1097d 0x69c0eb4aed8b52) (w 0x218e43182c683af 0x214a577c3ed093d 0x17c42e04af18bee 0x2bd60d382c295e7)) (q (w 0x2bca57bc2710519 0x193c0ce4af989de 0x2bf6101817e95f7 0x22c616581751161) (w 0x46a57fc30b0685 0x8842b04b0180c6 0x5d413f829a9607 0x21261278848960b)))) (q (q (q (w 0xe6a583c5b5057d 0x22e2584c3bd088a 0xc9c32248b98b6a 0xc40bf4b0b864a) (w 0x2c3e2f88852961b 0x133426882150331 0x2c4e25387189623 0x186a58ac5f90bd5)) (q (w 0xa3258bc423017e 0x9740ea46d18da2 0x131258cc05102de 0x13b45894b1b8a76) (w 0x3744f081489627 0x19a433286170c92 0x1dd62448774963b 0x1d9a516ca2d01d9))) (q (q (w 0xafa3b3c43b0eea 0x90c5214775866a 0x1d9e3b387709487 0x10ca3b8c5b51325) (w 0x6b44c349939336 0x266e2d6829e930f 0x11ce239853f0bc9 0x205a58fc1791271)) (q (w 0x19fc2f742218442 0x125a591c3211643 0xb645824b2588b6 0x137c1f28946960b) (w 0x2ca62a28568964f 0x1952595cb270e31 0xa0c15f4b2d910a 0xf44103853e965f))))) (q (q (q (q (w 0x2cce2168a929663 0x25b259ac5a50865 0x16d44c34b3784a2 0x2ce61418996930f) (w 0x160c2c583e10ac5 0x14cc206858a8ac7 0x5361af814c9677 0x272a1afc3d115b1)) (q (w 0x17e423f49cb859e 0x4ce2d8813288ff 0x2a8256cc5b11559 0x14145844aa18be2) (w 0x14ae282852a9613 0x1c7a443c3b5110d 0xe74240471f8b36 0x15400280568903))) (q (q (w 0x13842ce84e480ab 0x13860b6899480af 0x276a272c4a3116d 0x29ea45bc7670166) (w 0x179c2f58a130b4a 0x29224edc0c908fa 0xc45354a498026 0x284c2f585a50866)) (q (w 0x29ee23e80c90bce 0x17ac598cb310245 0x86424581bc967b 0x2ee49b81910176) (w 0x7401c80a10c2d 0x203c14784b3055e 0x195c32a88670dca 0x57c2518ac304e6)))) (q (q (q (w 0x19a40df87670322 0x57c13980bb0322 0x2ee3b389370a0e 0x141c332851b06e1) (w 0xa3a0dec7670e02 0x64c0df448b82ce 0x16cc16a85c08e03 0x2cfe2ac8132926f)) (q (w 0x1e9a5a0c3c90bd5 0x2d1621d8b43928a 0x21745a3c42f0539 0x24162a289049693) (w 0xe0420f80d30871 0x2d3627d89369697 0xaaa564cac9051d 0x230a155c2ed05de))) (q (q (w 0x13325a7c3fd0a2e 0x2d4e2518b518702 0x17aa5aac0d901dd 0x1d9436a4b578a6a) (w 0x12425acc517119a 0x10e25adc6630d9e 0x14642574b5d8702 0xaba5afc59306d6)) (q (w 0xaba5b0c9c5149a 0x1ff25b1c0db04f6 0x22bc3774b658912 0x2d9e21f87d0915f) (w 0x127a5b4c4770bd1 0x1ada23ac40d08ea 0x294c1a04b6b8dca 0x1912529c32104e6)))))) (q (q (q (q (q (w 0x2db63b3848d091e 0x2dbe20784090011 0x24a25b8c5a90865 0x1d9c33c49298ece) (w 0x1c6e3b3871a8cf3 0x183a305c7670c15 0x1d9c30c460f8ece 0x18463b386108c33)) (q (w 0x19a230bc7670c2d 0x1d9c33546698ece 0x19963b386648cd7 0x18c230ac7670c29) (w 0x1d9c0f046318ece 0x19163b3864483c3 0x932512c7671449 0x1d9c231424d8ece))) (q (q (w 0xe3b3800288c7 0xcaa294c7670a51 0x1d9c432432b8ece 0x29ce3b38a7290cb) (w 0x1b42585c7671615 0x1d9c58e46d18ece 0x19141b584ae8ecf 0x2dce2f88b4c963b)) (q (w 0x2dd630b86510295 0xb0a333c6670d99 0x13b426f46cd902e 0x1cf25bbc4a7034e) (w 0x185c3254a299452 0x193c0cc4b798292 0x16c43f34b7b8cca 0x24007868a96fb)))) (q (q (q (w 0xe6a3e6c7cd0026 0xc6c5124b7f8c32 0x22d25c0c343068e 0x6542a883271642) (w 0xf1e1e38b409643 0x74a5a0c15f051d 0x178a5c1c1d9004a 0x81c0914b858b4e)) (q (w 0x244e0a88912970f 0x11824bfc97f095d 0x2de25c4c6610d92 0x2de6145828d0036) (w 0x15a25c5c20106a5 0x7841964b8d87ae 0xcb6165890c83c3 0x2e3e24384830d61))) (q (q (w 0xaf4160819f1179 0x26c245ec2d50b66 0x2bd2060c0c1059a 0x32c2194af58b6a) (w 0x168c2d582fa9723 0x2e5624487cc9727 0x2e5e13980d90559 0x251a5ccc5b516ed)) (q (w 0x57c0e14b9b8082 0x137c02584dc973b 0x2e860c888b4973f 0x19125d1c5c51031) (w 0x16545a84ba58a3e 0xea41d18b94974f 0x7ec05d43a3875a 0x9cc5d0828b064a))))) (q (q (q (q (w 0x195443c880f10ce 0x57c32b86e50962 0x11c16040bb8946 0xe041c74047857e) (w 0x70c449828a8753 0x15aa1d6c15f04e6 0x55c2604b958a2e 0xabc2cb8aaa9753)) (q (w 0x130458684be9757 0x2ebe1bb84c4975b 0x20625d8c9d51555 0xc7c3224bb38646) (w 0x7dc0fd84b0976b 0x9d413b8678976f 0xc6406782c69773 0xe1c06e89849777))) (q (q (w 0x5a43248664930b 0x1fcc21d83a28c93 0x1fce2d0829a8747 0x29f21d1c3a30fd9) (w 0x152c32247ed8632 0x2ef6144834694fb 0x2de2441c883172d 0x2e8414682ad0142)) (q (w 0x2394377819704e6 0x1a142e2830b117e 0x1cdc409873d0c4a 0x2d72050c3211746) (w 0x185c32848bf901a 0x1aa437b48e59622 0x15ac19f88188d53 0x204c384873b0dde)))) (q (q (q (w 0x145c37888790dea 0xe3a19fc5c50a8e 0x1912492c4af124a 0x18d25bcc51b0a32) (w 0x24fc1a34ba192ce 0x2f060af828a977f 0xd1c5e1c8950385 0x29ce0588a72978b)) (q (w 0xa5e3c2750515 0x19e42684003803a 0x2f2e30b8a249793 0x2f360ad82390385) (w 0x1362202c6bd0809 0x1366211828501ca 0xfd41cb83b9092d 0xdac37e84968d7b))) (q (q (w 0xc742e546fd87ea 0x19940c78610979f 0x171c22285d697a3 0x34c06b861897a7) (w 0x172418185d897ab 0x19925ecc64517af 0xdac4924bdb8a9a 0x2f761b5838e924b)) (q (w 0x2f7e0a586310c99 0x2f86191831d0cd1 0x17aa4c6c98d1031 0x2f962fd8be388ee) (w 0x2f9e15e818909a5 0x48a5f4c1890561 0x16342674beb805a 0x2fbe1db85de97db))))))))) (q (q (q (q (q (q (q (q (w 0x26125f8c0dd0c21 0x8642674985832e 0x61c0ea4bf38426 0x2fde06b80ee97eb) (w 0x2fe61ee83d70ae1 0x2f5430c83870871 0x1d5623b875497f7 0x6725fec5250bb1)) (q (w 0x2ffe0df81c3041a 0x2172600c03b037d 0x17242ec4c038bf6 0x301e2b487e8980b) (w 0x15ca604c0fd0255 0x58c1494c0b8492 0xc3c5fe4c0d860e 0x303e13c866897fb))) (q (q (w 0x1992608c5fb06ad 0x6c0e14afb95f6 0x142c28487168037 0x304e3268bfe8a13) (w 0x8cc0e082150ad9 0x305634e814c8adb 0x305e11e82330cc9 0x6725e3c303178d)) (q (w 0xdf41c0839b0ca6 0x30660c58664833b 0x175a60dc21700e9 0x27ec21c4c1d8b22) (w 0xac57e49fb9802 0x30061c1839295fb 0x12fa60fc1f90385 0x13a425f4c218b46)))) (q (q (q (w 0x1bee06d86fa9847 0x308a612c53902fd 0xe8c0f64c23894e 0x20be1d1882e83db) (w 0x1ab2455c3a31155 0xe8c48146ad8746 0x227e1d1889e9207 0x25ba468c3a311a1)) (q (w 0xe8c473496f8746 0x27261d189c891cf 0x1d42004c3a30011 0xe8c39147518746) (w 0x1f161d187c48e47 0x3a430c3a310c1 0xe8c009400f8746 0x28fe1d18a3e8027))) (q (q (w 0x293a525c3a31495 0xe8c4624a4f8746 0x2a9e1d18aa6918b 0x2122551c3a31545) (w 0xe8c5b748498746 0x29261d18a4896df 0x244a45ec3a31179 0x9e438b43a38746)) (q (w 0x1c5e15387169227 0x15a42aa82330ae5 0x244e2e489128aab 0xd32613c21b008d) (w 0x39c15e4c29845e 0x30b612285729857 0x2d6a617c31f0cd1 0x2e1c29f4c319616))))) (q (q (q (q (w 0x1d52619c5e907a2 0x30cc09147558272 0x4dc09f87569867 0x5c429884c0986b) (w 0x21241a64c3789ee 0xeec2b44c39905e 0x2c142e784728777 0x93c4b488490f8a)) (q (w 0x2122239cc111096 0x212e1ab8351065e 0xca01cc0391621 0xc2c2ef403380ba) (w 0x2c162c8828a92d3 0x304617e83070cd1 0x10e261dcb050bb5 0x53c14f4c3d8706))) (q (q (w 0x37461e4c3f82a6 0x12d628b84b49883 0x310e129825f03d9 0x47403080fd03d9) (w 0x5d41964c458246 0xcec19c81ec865b 0x31265c385e8988f 0x24009800f0029)) (q (w 0xc1c0b1828a802b 0xcbe19781ec9897 0x52a626c99d03d9 0x2d8c37d8c4f8426) (w 0x30e607e8c3898a3 0x9940374c53823a 0x314c08c834d079e 0x11ca08ccc39105e)))) (q (q (q (w 0x27fc3cc43cf8bf6 0x27fe12d882e88e7 0xf3a197c333065d 0x14544bf43cf94a2) (w 0x394073868a92ff 0x31562a685ee9873 0x2dda62bc58d1031 0x2dde2da8b130a1e)) (q (w 0x231262cc1f90515 0x241c0f64c5b8c06 0xc645f34907988e 0x31764fa834097cf) (w 0x311a62fc54d0ad5 0x168c2d582c71892 0x143c19d8ab89893 0x1db255cc71909be))) (q (q (w 0x3082630c15315ea 0xed41c74c218a5a 0x318e5278352871f 0x319607380e50f7d) (w 0x20f65ae883d1389 0x13cc633cb2709c5 0x31ae28784de98d3 0x7b412f8b9b03b1)) (q (w 0x1c64114850f07ca 0x16ac15e84f3102e 0x31b62d982c30506 0x24e2637c4f31515) (w 0x216c08c493982e2 0x156c26f4119900a 0x102420786dc900b 0x2a965528aaa90b7)))))) (q (q (q (q (q (w 0x279a638c03f0f7d 0x14e40f649e7809e 0x246648c867098e7 0x31d626083c90a81) (w 0x1c5263bc611171d 0x9440e94c798d2e 0x27d462f4c7b8346 0x31fe0f8856a98fb)) (q (w 0x7b2640c20b03d9 0xa74151827f02da 0x1a2c01a86169907 0x279e12e89e6990b) (w 0x17d455b859b0b81 0x152c0ca84ce956f 0x152e28e8ba4899f 0x17ba5d2c52516d9))) (q (q (w 0x3fc36e4c87842a 0x322e02b87e29913 0x92449ac93501e1 0x323e11b8344991b) (w 0xe52517ca2f01e1 0x1b8431b4c919256 0x1bd45d382ac8dc3 0x2d7436386c30d0a)) (q (w 0x2e9e1918c5c8d87 0x15a62ec23718bd 0x69c6364c938a8a 0x325e1c089dc992b) (w 0x31a264cc38316fd 0x311c45e4c9b834e 0x327e2ce84c2993b 0x26da650c92301d9)))) (q (q (q (w 0x25e41b146f38de6 0x2ed618d8bb49947 0x253a652c189055d 0x253e2a3838112ce) (w 0x329e15782130655 0x2cbe4248349165d 0x2efa654c4070db9 0x32b63a08cab8492)) (q (w 0x326a657c33b058d 0x24fc1a14c9b8b66 0x32c627c8936927f 0x311a06fc0df0585) (w 0x193c5c74cb382de 0x53c0a881d2996b 0x31a62d88c68996f 0xe161c3838516fd))) (q (q (w 0x1b72649c37b1925 0x15a265cc5e90a6e 0x1c3c2b946a58d4a 0x32f603d81ec9977) (w 0x32fe12e825103d9 0x17ec660c4890fa1 0x330e2ea87b11076 0x139a662cc890259)) (q (w 0xc6c6174cc7928e 0x332612787c4985f 0x16ac141880503d9 0x332e2da8c47058e) (w 0x14d4666c32f069d 0x3252667c2d104ce 0x9244da4c9585aa 0x27fe4ff835099a3))))) (q (q (q (q (w 0xd5a669c13711f6 0x1f124ffc13f13fe 0x2a6c3e3421d843a 0xe0c46c4cd58f92) (w 0x16cc3cd4cd7831e 0x32ea66cc5c11516 0x197c51c4cdb8a2a 0x128c0af84b10dda)) (q (w 0x337e417835299bb 0x33861bd818912e1 0x2ffc0e1864f182d 0x1c8e09d872299c7) (w 0x11a50eca1d01dd 0x1ada672c2bf11fe 0x265c0f64ce790ee 0x48c092812099d3))) (q (q (w 0xd3c29a882e824b 0x30942614ceb8bca 0x21240ec4c25897e 0x31ac271487590ea) (w 0xb1c0d68ce899db 0x14fc2f44ce98b6a 0x1386270832e99df 0xd4a678c82f18c5)) (q (w 0x90c5e14cc99992 0x2cfe2d18b3e9787 0x156c2ac83af03d9 0x168c2e685cf0266) (w 0x184a679c5330a6a 0x311c6744cf58ab2 0x33de29a81ec99d3 0x168c2e78a270bd6)))) (q (q (q (w 0x9644b64cf98bce 0x1b362da86cc92db 0x162a59ccb3903d9 0x33ee5d684c103fa) (w 0x33f65d681fd0981 0x2f22649c1891925 0x7b25e4c27704ea 0x33fe2d185cf144e)) (q (w 0x2aa2547c4e9151d 0x311c356498b9316 0x340e30b8c109a03 0x2ce2639c5cf18e5) (w 0x2ce62f48539188e 0x31ce2f38c730bd5 0x251a657c1ad195d 0x158426f84dd0362))) (q (q (w 0x341e29c85ea9a0b 0x3da5b7cb6f14e9 0x25c43f340f78892 0x25941bd83810312) (w 0x3092224c245125e 0x8dc6084c2586d2 0x6c476876e9a13 0x23b623b8c728037)) (q (w 0xa2a53ec54914f9 0x16d46574d0b82b2 0x335e06e8cd6995f 0x214040822b198d) (w 0x18ce0168632998f 0x2cea060c27d0181 0xb6c55b4b3b8bee 0x289e2da8a26956f))))))) (q (q (q (q (q (q (w 0xf3a294c1f50a51 0x51462d43cf85b2 0x30fe61f8c8298b7 0x33ca425c2d11095) (w 0xb6408c4c8389de 0x2cbe1a58b2e8233 0x2de22a5c5050a95 0xd6c1c24b798a0a)) (q (w 0x333e2fc8cce870b 0x331a53ec50714f9 0x46284225844a 0x28e60af8a3898a3) (w 0x314a0cec3830339 0x16746244c53826e 0x331e2788a3e9893 0x12f4558800514d5))) (q (q (w 0x169c2f485ad0866 0x324151847d053a 0x276e4ed8a7a9563 0x4624f3c13513cd) (w 0x17ec4ff4119826e 0x6761ad819c94f7 0x2be21adc1551891 0x25e454a4af98b62)) (q (w 0x33ce1ef84dc9893 0x179c2f585cf19ed 0x173c49c81ec99ef 0x2ae249ccb390b46) (w 0xb1a55cc1a70b6a 0x3222686c59b0b4e 0x14dc098812d010a 0x67c19d8d0d16d2)))) (q (q (q (w 0x1d7423b81391272 0xd12042c7730612 0x26bc483447797c2 0x6244314939988e) (w 0x2b941fb8b6c90c7 0xc7419185ed03ee 0x1c3c34a8345068e 0x91431d863d143e)) (q (w 0x1ef43f5878301e6 0x134652684d083ef 0xa3a4d7c8850c69 0xc243ae4c8982ba) (w 0x2a942ca88d89a1f 0x157c53b4aa581b2 0x4e424f4a778c26 0x344e204849e9a23))) (q (q (w 0x3c240ccbed1031 0x8dc3354d15927a 0x157c4a34d178482 0x16742d582c09a33) (w 0x17dc2968be29a37 0x347607384a497c7 0x179a4ebc9d703d9 0x8a45bb4d1f8b46)) (q (w 0x348662382c696ef 0x2eee1a18bbb01d9 0x1adc35e82fd0a51 0x1b9449586df0526) (w 0x18ec31f823110ce 0x57c0798a1f0c6e 0x1e1c3ef87950d6f 0x348e2b285d50912))))) (q (q (q (q (w 0x1f54692c43b0ff9 0x27ec13a8afa9a4f 0x2034306828f11c2 0x18ec118823910ce) (w 0x3cc50f86370c6a 0x1dfc3e387cb02be 0x16d42378cf89a53 0x34a62648d291a57)) (q (w 0x1e4c696c43b0f15 0x2552694cd291a5f 0x1f1c3c5895582be 0x165c6958d318efe) (w 0x17dc3e84d299a52 0x348c69485f11a57 0x219c3728ce69a47 0x11bc426c84d19cf))) (q (q (w 0x1f7435b87d10bee 0x348c27787930f06 0x1da2691c5650baa 0x1dac3b1843b0d6e) (w 0x175469187730ec2 0x226c3a447638aca 0x1d34694c43b1a47 0x2be23b1c7631a67)) (q (w 0xcf43b187a105c6 0x34d6650828e8ec7 0x1b4269bc27701a6 0x1b46606829302ce) (w 0x287a5b5c86716d5 0x1f7c606c24502be 0x109c2448d398ff2 0x18ec2a28a849a77)))) (q (q (q (w 0xdec079818900ae 0x91449783fd12ca 0x1d8c69d87910ef2 0x2a1634187f48f23) (w 0x1f7469ec43b0f8d 0x34fc6068a849a7f 0x350621d877e981b 0x30346974d438f06)) (q (w 0x1e463b187911a86 0x287a606cd3b11b9 0x57c3418d3b848a 0x350c60685031a7a) (w 0x1e446068d2f181a 0x2c3a3b1cd330ec6 0x25923c8c52d1666 0x237c122892f19c2))) (q (q (w 0xdec5234c0d8f22 0x24ac4b884c31a5f 0x287c31d818902ae 0x13ac25380f312ca) (w 0x30343c88a85048a 0x7dc3fe4c0d8ec6 0x31342d6877083ef 0x31941bb80c70866)) (q (w 0x1fd2680c7731a02 0x1f442378af103ee 0x7de3b18c0d16ca 0x7dc3b1c4271a85) (w 0xb4c4a441f79a66 0x25142fa8a8b181b 0x2454241819c9a67 0x1834495851911c2)))))) (q (q (q (q (q (w 0x18dc31d823316d6 0x1ea40af80f3143e 0x113c466419d8f5a 0x18fc6738d438dbe) (w 0x14a26a2c0f30c6e 0x238435e8275041a 0x183449586df051e 0x18ec31f886716d6)) (q (w 0x57c0798a1f0c6e 0x18e2294c5d50fb6 0x14a40ce85f51a8a 0x7dc69984ef11ba) (w 0x1e6416987a6833b 0x20ac2d885c10876 0x10ec3d345298baa 0x18344fd8ce28fb7))) (q (q (w 0x9d431a863b101a 0x57c69880f30b2e 0x27ee21d87c70f96 0x1a0a699c43b0f31) (w 0x14a42778d2d13f6 0x6760fb84c9033a 0x10ec4fdc4270efd 0x13ac4a285289a5b)) (q (w 0x17d460685c09a8b 0x67427585291a8a 0x34a42d881f71a5a 0x30362498442833b) (w 0x21343ee4d2d833a 0x11bc3c1879315e2 0x339c3ee484d8bf6 0xd4c12a87c49a8b)))) (q (q (q (w 0x55c28a89d28f8b 0x269c50f857306d2 0x1f124e9c2470802 0x11bc2fd8833066a) (w 0x1d043b987b10fa2 0x18ec387892b13a6 0x1ec42fd86371a8a 0x1fd407987d108de)) (q (w 0x1f443c18793109a 0x1d343d08d2d0f62 0x7b20cec1f7033a 0x34241a241f7835a) (w 0x274e5f0884d8686 0x342602e80c70245 0x1312696c07d0261 0xd5a6a2c53706e6))) (q (q (w 0x24da10ec351043a 0x35265b28d4789e6 0x132416a8c6118d9 0x12243fe8c61834e) (w 0x23344904d4b819e 0x12246a487fd0baa 0x352c076863f0dbe 0x12438c4d49889e)) (q (w 0x61a64dc4f31936 0x61e0e98b83040a 0xafc0c38201188d 0x16ac0aa84a70bd2) (w 0xb546308c9b0b46 0x2d940d385b509e6 0x28d20c3c19d1a92 0x2c646234a3588d2))))) (q (q (q (q (w 0x323439f87691872 0x33c2d582bf0632 0xb545428c6d1936 0x1da43d384f316e6) (w 0x69c2da81870fa2 0x23743c54187833a 0x2dce64185e691bb 0x61c636c9490f31)) (q (w 0x35262f98d46830f 0x33e63b985b519f1 0x32bc2874d4b9a92 0x347c2d384df0e32) (w 0x35360d385b50bce 0x353e33b863d01e5 0x33c2378d4b1a99 0x299c1ef84e69a97))) (q (q (w 0x4f41848cac94cf 0x299c688849f0eba 0x32bc623853d0dba 0x17ac2d385cd1a1a) (w 0x1dcc2da85e71a3e 0x210c62a4a678fea 0x8dc1918591068e 0x32b66a786d1051a)) (q (w 0x352c278846f14cd 0x1ec43c981a7019e 0x209c61e4d4b9a92 0x11bc67c4c3d8da2) (w 0x11bc6a64cf99a92 0x69c2da8b2a9a9b 0x35340738d1f1657 0x2cf267cc46f19f2)))) (q (q (q (w 0x35362378139018e 0x35343ae83091879 0x1c3c62e8a6718ca 0x18d431d8867101a) (w 0x1ff43de87eb0c6e 0x17ac28a87dd0fea 0x15a2533c0ed08de 0x1c3c5bc8c3d87ee)) (q (w 0x123424785ed16da 0x18ec191831d0482 0x1fac0768a2d11e2 0x13b453348f18f7a) (w 0x69c6a58cf909e2 0x299e6a487930f62 0x14063835b1655 0x32ec31d435b834e))) (q (q (w 0x3cc124840119f3 0x33a428a89e70e82 0x1dcc2d185ab1002 0x2fd2674c3090eba) (w 0xe242878b0303c6 0x33a426f87191342 0x4e4310835b0f7e 0x16d418480850eba)) (q (w 0x1fd42378793034e 0x279c49c40859a92 0xd0c63c8c5c86b7 0x1f7428a83190da2) (w 0x16ac25385e9058e 0x4f46a78ab90b46 0x35c0428cab0e82 0x1fac0d385b5019e)))))))) (q (q (q (q (q (q (q (w 0x1fd43fe846f0f7a 0x1b466a487930bee 0x168c2538b311001 0x319409c8b2b018e) (w 0xc24042875d01ce 0x2162378d490f26 0xc6416385ab1571 0x4f40d385b5145a)) (q (w 0x17dc3fa8cab0e82 0x251c02b4bf59a92 0x12641ce8b370ac2 0x168c25385e90a7e) (w 0x31945958b1900a2 0x1d0409e8bf501ce 0x69c36880851956 0x35242fb87f508de))) (q (q (w 0x3202042cd490f62 0x48c60880fd00ce 0x5c0638617023a 0x2c66648863a8da3) (w 0x1d0259bc0f30802 0x1dcc21b8b3706b6 0x34c06b86d10f7e 0x11bc3b987bd0fd6)) (q (w 0x188409c85f70fea 0xd6e6a483090eba 0x17a40338c471a19 0x1b460638b310246) (w 0x14fc62e83b116d9 0x311c68688010a2a 0x1fd43b987bd0fd6 0x232400c2fd060e)))) (q (q (q (w 0x92464684011836 0x18a440089e70e82 0x18b4387869513a6 0x3b431d863d091e) (w 0x1d7418387f50fd6 0x1b443df80350612 0x1d7409c862106b6 0x11bc3b981a70612)) (q (w 0x352427687fd0bee 0x23c406b8cac86b7 0x1ff43de87eb06b6 0x13b43ee85f70fea) (w 0xb459a435b9a92 0x31c59881230bd2 0x23c2368c46f0272 0x3194368875d0612))) (q (q (w 0x1fd43fe835b019e 0x352427687dd0bee 0x1e4c0428d490f62 0x1e82042ca671a92) (w 0x6740c380850876 0x61e2fa8d46810b 0x61c3b98a7b0886 0x17d4637418785a2)) (q (w 0x61c3d0835b85be 0x52042c19d010a 0x2f8200ac46908f2 0x2bdc5dd41878482) (w 0xd8c38c48018612 0x5bc0eb436786ce 0x3941b382b9188e 0x2ddc5cc48f181ce))))) (q (q (q (q (w 0x347c635871e93cf 0x19a238fc3190bce 0xd1a533c2ff061a 0xefa0c3c343030e) (w 0xefe28c836b07ee 0x12341cd85191879 0x122c1b7885e94f7 0x774608485f82ce)) (q (w 0x185c0eec9d3030e 0x1a741fb8bdc93a7 0xa3257bc437091a 0x35246914b7784ea) (w 0x67404287470e9a 0x67605e894c810b 0x1ec23a3cb550109 0x203c56e894d8876))) (q (q (w 0x21406c87470c6a 0x2e6624487a68e8f 0x2d5431a880f15ba 0x1d1e04280d90e8e) (w 0x125c1c183b90721 0x191432783f50296 0x52e24184870cca 0xc1c14981f1068d)) (q (w 0x52e561814a8723 0xabc26483910fe2 0xc7c18d827301b2 0x1b7c5ddc7d5172e) (w 0x219c407892b0d2a 0x18d431d863d0c7e 0x34940dc8b550c6e 0x1d1c3da80850e8e)))) (q (q (q (w 0x2f7616f8c6e8e8f 0x2e5c18c88331991 0xcf45aa8635101e 0x2f7423787730926) (w 0xd6c3fe8cc10bf6 0x23723a3c0850e8e 0x1d1c5fac7930876 0x203c56e87fc8e8f)) (q (w 0x3643d880ed0c6a 0x203c56e87d49837 0x30f65aa80d90c6a 0x34e262ec4eb1a71) (w 0x31742e089210892 0x2be42d885d51776 0x18ec495863710ce 0x18fc36f863d0d2a))) (q (q (w 0x3b431a880f15ba 0x306c21d8c3d01b2 0x1d1c04282a505c6 0x25c45a087a88893) (w 0xabc48a818906f6 0x18ec433880f1256 0x3645aa86370c6a 0x1df43d387af04e6)) (q (w 0x306c57c843b0892 0x1d1c04282a505c6 0xcf4419821c8893 0x1dcc23785fb0926) (w 0x1ebe5b287d08f53 0x1d1c15282e50f52 0x10ec224c449010a 0xb1616288cc8f53)))))) (q (q (q (q (q (w 0x251c1c980051849 0x25c426f837b07ca 0x16c43e384a709d6 0x25c439487f89777) (w 0x2eec24487df0f22 0x24ac5a082af0312 0x18d431d8867101e 0x3644fd8b550c6e)) (q (w 0x112404282730e8e 0x1d34042cbf50f52 0x10ec24487488893 0x1d3c04284490e53) (w 0x68c67b4085810a 0x310c59d444982a2 0x15644a38a4b001a 0x173426f84e30866))) (q (q (w 0x166c2d185a50b9e 0x2cf23a3c4f108de 0x251a3d4c13908de 0x12455c4c1b801e) (w 0x13b42538b131656 0x137c1f28c1a9573 0x10cc1d1837309c6 0x166c2d285cf0b9a)) (q (w 0x1ea21d1c4ed094e 0x12ac3ae8b13815a 0x2c4c3ac4b2b816a 0xe8c2f34b13816a) (w 0x2cac589846f1a0e 0xe8a589c085015a 0x1d1c2f343a388de 0x11243ae8be308de)))) (q (q (q (w 0x2d4056846f1626 0x1d72224c7d1010a 0x78c6804747816a 0x1e843b988ed0272) (w 0x11bc05687470f52 0x23b609e8aba8f53 0x16942e68a4b0865 0x2e142be88169497)) (q (w 0x6b42ad8771093e 0x1e843b98cf70272 0x21405a87a90eba 0xd822bec46f05d2) (w 0xdcc1d7800f0026 0x6b467b47a986ee 0x11242be87d09577 0x54455d4449981a))) (q (q (w 0x2dc06b89d28afb 0xdac64c49d38162 0x2cd255dc397072a 0x48c0358b6906f2) (w 0x4e462686d11662 0xd9e07283668da3 0x2dba589c0490579 0x24e40978c6501fe)) (q (w 0x4e43b9807b04a2 0x3c2595c33b03c6 0x1aac34b863f13a6 0x2cac3a084011576) (w 0x4e455c87dd0da2 0x2c405b848d091e 0x1fd43de87eb08de 0x2b405a875d0ee6))))) (q (q (q (q (w 0x182404287a10f62 0x34642714ab98892 0x27042d5881701ce 0x2cae2da81ad0ee2) (w 0x20c0d880e70099 0x1ea41b080550712 0x674219806700c2 0x31342d285cd0246)) (q (w 0xddc1b040679672 0xa1407384331663 0x19c3b889c10b5a 0x140c59586d080cf) (w 0x11bc056813900ce 0x1e8405a875d0ee6 0x11243048ab905d2 0x30342248d2b010a))) (q (q (w 0x2cf429c83a280cf 0xe8e5f281450bce 0x2aea224c1450439 0x12342478c3515de) (w 0x1dc63078c128da3 0x2e1c405832f0f89 0x5142214ab98246 0x179c2d284331572)) (q (w 0x1dcc3ae847d0e42 0x21405a80ad0f42 0x1a6c0cd4ab980ce 0x2ae42fd84429657) (w 0x35c078406780ce 0x19e03387929573 0x11f42e68421119d 0x3644798adc9673)))) (q (q (q (w 0x34425b7c7b116d3 0x2dbc3c94b859952 0x5643b34b6f80ce 0x17ec1d1476782be) (w 0x11221d1c44308fa 0xe8c17284430bf6 0x2b43b9875d08fa 0x2d40338b6f054a)) (q (w 0x5145f54067810a 0x1694219844314d6 0x11f439088530bce 0x2d403385f90eba) (w 0x1e4c5b78085015a 0xe8e244875680cf 0x2dc4583802711e1 0x30e40738c690b56))) (q (q (w 0x1da463082d5034e 0x1224279843b0f32 0x2dbe24487988893 0x19c04280ad0891) (w 0x2f8e23e83a28893 0xf7c1bc8005128d 0x14cc29683e716e2 0x11221f3c253100a)) (q (w 0x21405a843b17c6 0x196c0e1444980ce 0x2ef65de81c297c7 0x18ec31e860d0d2a) (w 0x1f3c5f2c24501e2 0x57c5dd4c138876 0x1dfc0e081c30312 0x1a4436088a31777))))))) (q (q (q (q (q (q (w 0x1edc033808513a6 0x304c3bf82450f96 0x10ec3e787a70efe 0x274e2248067010a) (w 0x178c1bd836912fd 0x33fc02b84a116e2 0x78c2ad8a2712ff 0x11f467b8d3f0afa)) (q (w 0xb8c3ab87690f22 0x2be42f884ef0876 0x19c2d880ad13a6 0x12242248085016a) (w 0x1cfc1b4890a93a7 0x14542d281410866 0x11f439085e7043a 0x1d5c3b4877f05a6))) (q (q (w 0x10ec2fa86830f32 0x304e05680b50912 0x2dce23e8b731629 0x13bc16985290ea6) (w 0xcf42fa8c1315f2 0x21405a806713a6 0x67464244498892 0x4d43e58c111a12)) (q (w 0x4d4622820b1106 0x2dc0568c8d0e7e 0x11f43b48ac30162 0x1e9c19080b50eae) (w 0x2eea294c0d906b6 0x914340860d1256 0x202a4e9c77f15ba 0x48c5c3882f0f8a)))) (q (q (q (w 0x10cc3ab8769186a 0x20ac39085e70b4a 0x2b42ea89d30f4e 0x2d43ab847d01b2) (w 0x21403384490a52 0x1224033843b0f9e 0x331c0d183e68a53 0x156c27785b10bd6)) (q (w 0xf9e2f8847d19ee 0x28fc2c483df1495 0x1e4423f82570bce 0x33dc2ad83e705c6) (w 0x16c43ab876908fa 0x10ec27785f115f2 0x274e2f88b7288ff 0x2b4294848908fd))) (q (q (w 0xa9404280b500ce 0xc7451244498892 0x1e2a23fc3470686 0x1124033843b0912) (w 0x2b0c139876680cf 0x14a603387fc8893 0x2dc4018802703ad 0x39464d80e7094a)) (q (w 0x9e27982d518c2 0x75e34b865f1779 0x75c35584371229 0x8720ebc24517ca) (w 0x20dc3da813705a6 0x1754013878703ae 0x1d7c23e843b0faa 0x9e0568777016a))))) (q (q (q (q (w 0x156c402897f0fbd 0x33dc2be879103c6 0x9c49087f909de 0x1d7c23e85b10baa) (w 0x2b42948777016a 0x52a013c067010a 0xabc18d831f157a 0x24ac34a86df172e)) (q (w 0x18ec31e863f101e 0x1fc426480f10c6a 0x6e43fc827301b2 0x10ec1ad87b50faa) (w 0x13ac53b8c728297 0x48c59e85cd07a2 0x4dc39085e71a3e 0x16c42ea88370f6a))) (q (q (w 0x1e1c0eb847d0eee 0x10ec3ea87f90296 0x2d43af80ad0a52 0x19c01387a5010a) (w 0x274c1f382e28297 0x1d7c013814b15f2 0x2d403387d50eee 0x21405685290876)) (q (w 0x19e0338795004f 0x15cc2b8852117b5 0x2163588c1707ee 0x1d320a5c1351889) (w 0x7400d42e380ce 0x1d3c39482e28037 0x10f43e842e380ce 0x139c1f4804c86b7)))) (q (q (q (w 0x1dc04a43e78712 0x37606e89e08a53 0x17ac2e7853519e1 0xb843da457d8bce) (w 0x26bc07642e18e9e 0x36413981910e53 0x3b449187ba8ecf 0x2d443480ec8f17)) (q (w 0xafa434c27301b2 0x1d0a4bfc59f0b5a 0x1d9a4d7c98f147a 0x164c4c94767816a) (w 0xb641a749938836 0x5b414d49e184ce 0x2a742f24a3f85b2 0x1d6405d8a389497))) (q (q (w 0x2d0205dc7670ebe 0x28e605a87679942 0x1b823adc7d70eb6 0x156409980f10942) (w 0x145464185e7002a 0x2cfc00a46e189de 0x28e437085eb0bca 0x1d6c31c84ef02be)) (q (w 0x109c44d80d90176 0x33743b6401584e6 0x15f428a87610ed6 0x11f44e98137162a) (w 0x2c640794015802a 0x1b862d989488177 0x33923adcd4f0525 0xcd42e08a4b0b4e)))))) (q (q (q (q (q (w 0x1d86264894905a6 0x1d823b5c4890ebd 0x1f9a370c0150dc2 0xb4c57c87618912) (w 0x5600a86e11292 0x10b425f85a3133d 0x1b86587852d09ea 0x56370843f0029)) (q (w 0x2382370cd0d0bcd 0x1d6a3b6c9c50392 0x2d823ebc309016a 0x1e943a7827301b2) (w 0x292e23e85e693a7 0x14b4550842d097d 0x23de47b839494ef 0x2364157859309a1))) (q (q (w 0x236665284e289a3 0x134254ec43f0e9d 0x1792268caa50b2e 0x169c67547b98f72) (w 0x2174527842f158a 0x7ae16d8a5103d6 0x294654b859d14ed 0x2d1416d81eb09ea)) (q (w 0xa8c2d387b883d7 0x11e42178ac50f73 0x1ae253bc2db10ba 0x169428a843306d2) (w 0x339c05689990bce 0xe5254bc6e508de 0x60a482cb53120a 0x9f44ca82c90a22)))) (q (q (q (w 0xcf4419857c9543 0xdbc259457d8ee6 0x3643c5416182c2 0x11a423c87cc8967) (w 0x54c16c829a88d3 0x15dc24f414f829e 0x134606c84d082a7 0xe0426845778322)) (q (w 0x2a40834aa58322 0x139a054c131025e 0x2af62af81af0712 0x2d2c1bf841d16fd) (w 0x2940664b1996ba 0xd4c58184de967b 0x20fe41f8b96967f 0x33325a0c2c91805))) (q (q (w 0x33dc12b81e305a6 0x254c5aa4b458ed2 0x2dce0af87d692a7 0x2ec21d7c3af06c9) (w 0x15c407880d06f6 0x28ec07881890c6a 0x9a40ec4b7f81b2 0x78c12c80209763)) (q (w 0x2ef65338b809777 0xfd45edc459092d 0x300e118834497cb 0x2f9434e8bbd063e) (w 0x1fc43af84870906 0x304e23e875e977b 0x2c1a601c3231805 0x9046174c1b8362))))) (q (q (q (q (w 0x2f6a612c3470686 0x11f461943fb87f6 0x2eee03d8bba97b7 0xd1a619cbd50e0d) (w 0x140261ec30d0472 0x55c26284c7094e 0x15cc0e183690a2a 0x1a6a622c247072e)) (q (w 0x1164231460b8c16 0x5ee0bd84c488c7 0x3094533831f191d 0x36c5f84c5d8d3a) (w 0x141c5a987e081b7 0x14142838c068fc3 0x198c10a86fe97e3 0x8563f08b53138a))) (q (q (w 0x2362331ca671849 0x317237fc37b086e 0x36454f43fb87f6 0x2dc05886188fc3) (w 0x466064811891b3 0x2a7e2c984350999 0x138627085f913c1 0x34724f0c0bf0949)) (q (w 0xf0425f4c0781ca 0x2d44004c6b8786 0x31e61c083929003 0x291a640c61714cd) (w 0x4f424f4a478702 0x2bde57b8a669907 0x299a3aac0c90ea9 0x39c1634c85916e)))) (q (q (q (w 0x185c06d8a70991f 0x36e18d8c2f0cca 0x198a00ec01d0725 0x2392331c0ed116e) (w 0x259a472c3811696 0x134a538c0d7070e 0x324643c89670552 0x21e440e8c5716a1)) (q (w 0xdb41c94c578a8e 0x12445ad86cf0c1e 0x259c20e850707ba 0x3644c28aab1586) (w 0x20345a5838110f2 0x261645b80f287bb 0x31043084c998ca2 0x32a612381c2994b))) (q (q (w 0xc6427383e9025d 0xabc15681070312 0x9c42d5828104fe 0x99449d41078b42) (w 0x13744a584de87d3 0x14fc1e384329277 0x17ac1e3c2050b4a 0x11bc2fd8a1315b6)) (q (w 0x2af419b8b3e8a7f 0x6c464743379202 0x252e20089769203 0x19a255ec0d71309) (w 0x5f45d74985930a 0x330c244882895b7 0x1eba59fc5d51076 0x1d843e44baf887e)))))))))) (q (q (q (q (q (q (w 0x323c5528d22991f 0x1de2655cbaf13f6 0x1d163c68745154a 0x16cc2e0801509f9) (w 0x1e0c3be877b05a6 0x25123bccb3f0efe 0xb4c4a2477d802a 0x13f44a485b30b82)) (q (w 0x2cfc5d784430efa 0x123438d477d9956 0x287c31b82750dca 0xf5405a861d1a62) (w 0x2d1423e84690eae 0x17043b684fd031a 0x128c0af82d30b66 0x1e9c3ea87990e92))) (q (q (w 0x1df43db87c70fa2 0x32ac3bc8b3f175e 0xb4c27e8cd88ef3 0x1f243d5879b002a) (w 0x32ac59f87790fc6 0x274c31c401591ba 0x1d8415281910912 0x2a943a44779884e)) (q (w 0x2ebc3bc87c90efe 0x23923a2cbaf0e8a 0x24ba3bcc80d10f2 0x1854336477d83ae) (w 0x1e3606788f68cdb 0xcec35886e107ea 0x1fc46098cf70c22 0x121c24187770f86)))) (q (q (q (w 0x2dc0c481930912 0x1adc5b9876d0162 0x18e41c085650baa 0x109c3b0889b1292) (w 0x1e6e3be88de8d6f 0x27ec3b083811136 0x264c5ae46b78d6e 0x18dc31a86e5101a)) (q (w 0x33c61c80c701e2 0x1da467b833b0dc2 0x11f43b6818902be 0x70a370cb730eae) (w 0x9140e4cc970392 0x57c37087ab950a 0x1dfc3ea87990e92 0x5435b87c90f8e))) (q (q (w 0x110a35bc745175e 0x1e6c4fd46e18be2 0x541c0889b0dc2 0x1b863b086b7175e) (w 0x57c2f887ab0fa9 0x1f243e3877f0fa2 0x237400a86b70dc2 0x2a5c1218ac6802b)) (q (w 0x17dc3ee874102be 0x1b8621d874c8d6f 0x1e6e00a8745887a 0x24123d5c43b0f05) (w 0x33dc35186f104ae 0x1f7427f87b1152e 0x17dc1c0846f0ee6 0x8bc2a2899084af))))) (q (q (q (q (w 0x6240e18b5319ee 0x1db435b86570de2 0x1e8412b815f152e 0x2a9421d87730fba) (w 0x5423785f70f56 0x2c436842578f36 0x339c4758161016a 0x325c37886f70dca)) (q (w 0x1ef423784930ffa 0x1ff227fc4a30fd6 0x70c32a887913ba 0x57c27f87b1048a) (w 0x10ec1c087dd0fea 0x57c0e444ff8f56 0x1e0c3fa87fd048a 0x13fc2f98b3f0fba))) (q (q (w 0x72600a879b04ae 0x540e4843b0fc5 0x72421d87928393 0x122454e4015802a) (w 0x95e21f87490393 0x22044e244ff8f5e 0xafc067818901e2 0x2d5c67b8c470446)) (q (w 0x9f42d98b4704fa 0x1e943bb86b7859e 0x5424483810aee 0x1da435b87988da3) (w 0x27ec1c085770da2 0x13fe00a87af09fe 0x13fe27f86390f8d 0x165c54f8a4d0559)))) (q (q (q (w 0x121c24184628d6f 0x24bc0c988390036 0x1d4c12288ef07fa 0x1e5c3cc879d0f3e) (w 0x2b0c12b89fb0aee 0x13f43d78a770ba6 0x542ea89db09fe 0x17c43d7401b8702)) (q (w 0xcf430444ff8036 0x1b4627f801b167e 0x2cc41c819308c5 0x1d7c1fe892f11de) (w 0x120c3fc87c30fe2 0xe042ea8489090e 0x15dc4a482cf1562 0x2bdc07844638702))) (q (q (w 0x18fc4758c03068e 0x1be437b87570d2e 0x91464b848f1562 0x1e643e787d5059e) (w 0x118c3db87cb0f8e 0x27ec21f8d230aee 0x6c59f84ff0da2 0x6e64780150702)) (q (w 0x6c231c43d0e99 0xd142f68b5289ff 0x1aac350869710f2 0x299c5ea87f68da3) (w 0xdac1b7869d0736 0x1d0412186d118f2 0x1ec4247848d11da 0x2a943d08aa10ffa)))))) (w 0x2d5c67b820b09fe 0x1fac3de801b08de 0x544ed875d0ee6 0x13fe3f187830fba)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,20856405592772658254225414),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1139537164864225448),(13,1139537164864585896),(14,180324604747781),(16,515044718053547161499015979150),(19,9335092931777203183641),(25,59243416400319521383055493),(28,886453927976544622506294968343),(33,113260906021007),(35,609136019573626447386241253544),(42,92369178460297),(43,1071984270166769830),(51,1139537711398584345),(57,87970997067791),(66,65804250032558405567460275649184743465),(80,314474553079777614694311190581),(81,124824616366432827151122451),(84,8043636202331884978318),(93,43985162936340),(96,1031424932129742981),(104,1396149973036507155),(109,3456759802610970310562425395103963050370285572),(110,1396146124410396679),(111,74355727132375418844422291),(123,155035032059931),(131,421988520862419844761249509009698899550230),(136,10367484533577781297172),(140,869294245227544733),(146,990878239818940556),(153,9187550532977523703905),(164,10773348923201055662084),(165,8117351107838344331409),(166,222108194734179),(167,106115020169379),(169,77380144862470413355810976),(176,1603336999258103813),(180,10773132750418941878276),(181,106115154387079),(189,8707894651363544899717),(191,810742502202318980),(192,1026919682631073957),(193,1026915284316102788),(194,1026919682362613892),(195,122113314269304002955452476),(204,10846928735012546469894),(205,1459221259950268420),(206,120957017759891),(217,819750800968704134),(218,1035923583082487942),(219,1035927981531652230),(222,980486596373007170792585642030),(228,16710901784),(235,34155733365226689427349525),(238,122113314269304002955452469),(240,38085074311363111413989420),(244,2548009),(245,77380587629366374728794176),(246,102266259734690),(251,8523233532201361793186),(266,59487618077578568819992104936602697794),(269,633899656173292975843179880608),(270,77380587498735597457260704),(272,8560329680133324923046),(273,9076626847213997645974),(274,1108012517094187151),(287,1441187618913361937),(294,277330607695589446404865884176),(299,16711942168),(310,21542150166),(341,1396149423549374502),(345,24785562125523634241191958),(347,2271904730338006202848682145497134),(350,855785096552431766),(354,154488967798876),(368,1121498020497063960),(369,139103724535960),(379,1108009767241474203),(405,38085074315869460290191404),(406,125906363785385),(407,869299743725289634),(411,42540285932161151321779979080715993223),(415,108505778346419773397311553),(428,1135032458006888515),(429,16644251744),(430,38388006967726499579748405),(431,138554573168781),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,574474000446768720773330813060),(440,13503584177088541343790),(444,125358017388676),(447,1612350795918622799),(450,32040334654432609967423492),(453,15436726471),(454,16912449633),(455,1477231810236170308),(456,11807303351597028188180),(461,15053020595190753755202),(463,923326993851793540),(465,123155772334108),(466,932334193106534532),(468,180326819823684),(469,986377388634980484),(470,3726512549107098583081),(471,65894242622850078675615876),(477,13577312605486631723077),(479,15827815377532200001548),(483,5192923332063656716401427361341588),(485,8412706204990445977757),(486,77380587620358628872487093),(487,9335065917328211648672),(494,124833692506833000094687257),(499,609136323133350497794323972231),(500,869299194036560017),(505,123314603042287727034376258),(509,479170744036687511012086748975743252226077),(513,4169450602747180384273),(514,2271892347914856037619194541916176),(531,11275083816),(548,51509734915701146394773334972493348868),(549,75868175800576053846638739),(561,16644841496),(564,1139533865859792992),(569,8265010639265696841782),(570,9445818456958303469725),(571,122113314269300151913152556),(575,122113314269300151913250857),(576,623994625845600194305648066696),(578,14942434715138039316546),(581,11363649242107861958661),(594,80273342496894),(596,15436906723),(601,270246217768968212),(602,13134644792563807584292),(615,13208377720165357772847),(616,463909248217432089),(620,12282208403),(624,76473450290564168848580770),(626,13134545706772720951337),(639,77380587624862778390249640),(644,227056332455986),(646,1135037413527748780),(647,131957435981998),(648,101167217918085),(649,138555311210682),(660,7674566190327542120583),(661,307042076661112988414421516332),(671,76473413554725098937032852),(672,1135039063399170220),(673,1121500773102297238),(677,309519165997544756919495245870),(681,3449175),(682,7464832944337904382840132212473897),(683,136901480063109),(688,131957436039342),(689,77380144848956866029813934),(694,111232096386003657017385001),(695,15680241429891399680048),(699,463909248217456665),(702,77380587624862777718874208),(706,1126035161940942995),(716,1896082519909613618),(741,1720444884026376251),(745,1153058409375260853),(773,1463706163987136516),(774,3481897),(775,1769950938648330244),(776,1787965337157812228),(777,119860593524862),(778,1751958533056086060),(779,1823994134176776196),(780,1842008532686258180),(781,7748447747163028619411),(782,153935184896025),(783,93095405623582556569378866),(784,100615851262099),(785,3514653),(786,3547445),(787,990912325283455124),(788,3318031),(790,3481873),(791,3547409),(792,1769972931565568044),(793,108313439338637),(796,15301640289),(798,3514649),(799,3547417),(800,3318043),(801,3416349),(802,262470492037476332793191841836),(804,262460819671553603842240454660),(807,3252519),(809,3350823),(812,2398355985748044693540),(813,19931537430),(815,3547433),(816,14352044320389790793794),(817,3568500366793346693032449944603238202729480198),(818,1783483730447679532),(819,12876304794493026664514),(820,1819512527466643500),(821,1842030525603495980),(822,1373656164356964396),(824,14020088513050473963612),(825,3121461),(828,2150190453584585897409895756611588),(829,14020088513050473570349),(831,3137847),(833,136905304703072),(834,3547447),(836,292768063861104678),(837,1008886589873487968),(843,3547457),(844,3252549),(846,14942340130748496445506),(850,1481746407194722384),(851,27917492246),(852,24092737606),(854,8523251547150365327510),(855,15385147562957692182545),(856,14610298737421724516418),(857,1878068121400131634),(858,887298197571117190),(859,4058747612611614269462),(860,13134568224770857803817),(861,15385039458423552778281),(862,193536058990669),(863,125355601207437),(864,3449161),(865,4058747612061858455574),(866,3514711),(870,71939646596753318401589398),(872,12138529614285188374576),(875,53332488618052),(877,3514721),(878,136354073264332),(880,15100739608),(882,3416421),(883,3449189),(884,3481957),(885,2924825),(887,14020088513050473963580),(889,38387896273771052065603622),(890,3481959),(893,170428463505427),(894,13135667103081949831245),(895,767597181855171776096435101746),(896,1333122117302255623),(897,4612194980714644938793),(903,3481969),(904,8560329705973257527462),(907,124826092322162295106363431),(908,8560329705973257527465),(909,59152694578462176571797440854736879652),(910,1337631218984419376),(911,4259790824104901494761716555087875914058743935),(912,140754468831389),(913,9445602261634724937873),(915,1441187618913329169),(916,2029367048981818032148),(921,1724940787072729168),(922,38388006967746290789105712),(930,1843224),(931,1116978473051824149),(936,5192923325110599020957758645354656),(938,5132063716900431783532682330480792),(941,270245117116489748),(944,15435874401),(945,1376296),(946,15385147566807594008612),(947,30527332525343722908598292),(949,10469777436),(950,463926290513469478),(951,180327491051588),(952,6003845802398177119733184955727876),(954,9076667380160534036646),(956,8376890211577350467419360230162436),(958,34155733387751285439406105),(962,138555176222816),(964,1396146124611698710),(965,2213857015963387609108),(966,83018497179673),(968,1139547611097522405),(980,125908712800453),(983,2031840),(988,5192923328738667841960448525492372),(989,1387141674270367764),(991,136349240836228),(992,208924121587772),(994,633901772789642017668414570641),(998,1008926177124515936),(1003,292763115253375001),(1005,136902083346496),(1008,1261038135790510105),(1014,828762947890700311),(1015,14020097521898996146236),(1017,135802035544228),(1019,292766964349345814),(1024,53175367506875337320618076055888175129),(1025,9076653869361651949718),(1026,74357830281905344559308966),(1027,7674777877104563585159),(1028,3023205),(1029,108313439240333),(1030,3383639),(1031,3383607),(1032,2287643992258225815572),(1033,3416445),(1034,563012082338471996),(1035,1071984270166614182),(1036,945894393560868001294238335014),(1037,1396149973036736534),(1038,3383679),(1039,3137917),(1040,3121521),(1041,37783433377478385121067088),(1042,11363464594523139842073),(1043,11363568183911840456729),(1044,1157564209166024768),(1045,1157562001754161216),(1046,1153060609405583580),(1047,106115691282594),(1048,1612349146651205702),(1049,136350247157824),(1050,3121473),(1051,1157562001888608320),(1052,53332488618054),(1053,141295700901952),(1054,463926292459601942),(1055,18740564061042717273301012),(1056,2629941),(1057,3137857),(1058,38388006967746293205008422),(1059,2398355982998929981462),(1060,869296994543542434),(1061,9445602261084029599904),(1062,122113314206249757130080309),(1063,38388006967750141495722032),(1064,34156213174254881468891184),(1065,1153060609002873052),(1066,170978420703280),(1067,12349513875),(1068,4686035995257544867895),(1069,1117016417277452433),(1070,77380587534779237883355304),(1071,13135468944695324999685),(1072,869296994543485073),(1073,792355980832859729808786325543),(1074,14647012062339038109700),(1075,3416373),(1076,270246217769000985),(1077,869295894964731967),(1078,8781695141206178586793),(1079,101167352160404),(1080,210560839303216),(1081,9445854497302006636713),(1082,70124818818631641123307656),(1083,140754468700269),(1084,3383655),(1085,2941285),(1086,950360688727212182),(1087,70126220762169645747732615),(1088,2941209),(1089,2398355985748178935833),(1090,1860016886029533206),(1091,4612235513113841639501),(1092,1391681012522254396),(1093,1445688469291941908),(1094,153935184863237),(1095,869295894897680544),(1096,4686035995257544884284),(1097,2531625),(1098,2629929),(1099,9076816018191502762162),(1100,1108009767845454002),(1101,10201341976),(1102,1121496924677243028),(1103,76171182117838041390874820),(1104,8560320698773063245988),(1105,3449129),(1106,153933574250501),(1107,115461875466333),(1108,16711139424),(1109,76171182117838041390874757),(1110,1387141674270367780),(1111,940942028867029695485570416676),(1112,1031424932129874068),(1113,1441221704109449264),(1114,1396149973036736550),(1115,14942159953224739758086),(1116,9224412492627606724791),(1117,3121495),(1118,75262642858011976906588310),(1119,227056064020502),(1120,1711437685778513980),(1121,4612172460519632535612),(1122,77380144655275690619584672),(1123,4612235510912603635741),(1124,616568497283720817802066059390),(1125,2398355985748044693524),(1126,193521630584924),(1127,1126020867820241053),(1128,633901471333153050184327495884),(1129,833265998501306502),(1130,4612235516959917588540),(1131,4612235516959917514800),(1132,15089733919008555704326),(1133,990878239617589388),(1135,16107044961),(1136,1333121018595975206),(1137,114852565098909483380736049),(1139,1153027619828285585),(1140,27649056790),(1141,3514697),(1144,574474000741979680196495859848),(1145,20871061526),(1146,247725469846413334),(1147,43985162936342),(1148,1044961022799282309),(1149,1153027619828400285),(1150,4989928379747691525259775898361881),(1151,1153027619828392103),(1152,9076838520244908998791),(1153,633901471333153050184327233708),(1155,55314776489015142755049622),(1156,153941761531924),(1157,508966136084504593),(1158,101167352160420),(1159,1441220604597764125),(1160,55617266207346330241761414),(1161,15237573608719084118071),(1162,180327491051590),(1163,990894733097410700),(1164,940942028867029695485570678852),(1165,4612172457769041362992),(1166,4169450602750603296816),(1167,62128917282886),(1168,1157562001888608368),(1169,2531609),(1170,3984951637365066670150),(1171,188021186387990),(1172,314470321470415540720478142508),(1173,3481929),(1174,2695449),(1175,508960088904638484),(1176,99516809379891),(1177,136901480063140),(1178,292768063860973590),(1179,1153058409375260841),(1180,55314702657001751930126481),(1181,9076870068535266394318),(1182,3449113),(1183,292768064666279956),(1184,1603340847750209572),(1185,2398355979149095649300),(1186,12885696576),(1187,13826056326),(1188,12214607926),(1189,4169279426377646506001),(1190,15101067328),(1191,572019281995890710),(1192,62870636653085369849487502),(1193,2029380566378508132372),(1194,3726481021160122425364),(1195,1711436584052031539),(1196,15385147558008749203476),(1197,13023964316573926596628),(1198,508960088904638486),(1199,563012082338414621),(1200,1157562001754169408),(1201,14462814841979846180910),(1202,216195324652494868),(1203,1860047126156328982),(1204,14020088505352482988085),(1205,180327490830353),(1206,8892267488468502978696),(1207,9445818439364708155552),(1208,1121523316177813670),(1209,15975173132048042106905),(1210,180871340670996),(1211,360326454774513684),(1212,9076694401758298259591),(1213,9150413823508835655814),(1214,1441214007528095785),(1215,950363987329343654),(1216,8117346605888185802900),(1217,3023129),(1218,5679337152260212272467214726275078),(1219,8781695141208258961583),(1220,9076667380160534036630),(1221,34156213174254881670037540),(1222,945894393560868001294238400574),(1223,106115690905654),(1225,13135072653769861390372),(1226,106115154485412),(1227,1126004372998078621),(1228,140754468831457),(1229,950360688592978068),(1230,990894733097410708),(1231,1153060609606951141),(1232,9076843046387410083975),(1233,38388006967749041380261936),(1234,124806919266468),(1235,180327490813969),(1236,1022418282630906004),(1237,8523224525002509566087),(1238,196819964190758),(1239,9445818439360814956560),(1240,8449437547608159715461),(1241,24763826246),(1242,572019281995628561),(1243,1612349146651205670),(1244,8523251547150365376687),(1245,8523251547150365401238),(1246,13577375657532561612848),(1247,9076626847213796245567),(1248,828762948495474838),(1249,8117310574342186369157),(1250,196819494412326),(1251,139104060407931),(1252,77379554359465331444252834),(1253,1121500773102297223),(1254,9076870068535266418886),(1255,1720444885033402430),(1256,1130533264211607716),(1258,1396161518378606614),(1259,9445872497402972569762),(1260,855771900198133895),(1261,140754468380829),(1262,13208440776058035019846),(1263,14094708658021262041135),(1264,815233455163998334),(1265,216195324652494870),(1266,869295345544593568),(1267,8855477612801408032937),(1268,9076667383459068944534),(1269,115461875015701),(1270,1153027619291398207),(1271,208915598762076),(1272,1711436584052072507),(1273,1711436584052023325),(1274,1720444884831576111),(1275,18791702553),(1276,74960485181075215837495444),(1278,9445602257235939934224),(1279,9445746381770670284962),(1280,29058342934),(1281,195720251220004),(1282,1396146124343336982),(1283,14020966716625669070893),(1284,196819494387791),(1285,1396170314471628822),(1286,1603340847884836932),(1287,1603336998922854436),(1288,140754468700339),(1289,9445872497403442266260),(1290,1441221708136063035),(1291,114861087508179586625601596),(1292,180326417162310),(1293,108312969494662),(1294,1771072098453726347284),(1295,216195324518277140),(1296,8892262985418631422092),(1297,23689633814),(1298,14905446628855839596585),(1299,8892375605650314944687),(1300,210560839303228),(1301,162738928427044),(1302,2398355985746165415956),(1303,43985028718614),(1304,180326685523973),(1305,106115154485405),(1306,139104865722574),(1307,123314344765348847867699266),(1308,30527332525343723177058326),(1309,279253416017076246),(1310,1153054008711561361),(1311,869294245831614633),(1312,23958069268),(1313,2398355975300804935697),(1314,154484135477284),(1315,22013321319),(1316,981897982156251301),(1317,140754468946077),(1319,1085473625552068770),(1320,9335174030110970650808),(1321,38385793119740276307787798),(1322,4538191810197216223254),(1323,1711436585126035547),(1324,209461327659056),(1325,8117490718327281189009),(1326,7674638264415596716172),(1327,101167217918109),(1328,6493974569610130817159),(1329,906210194015744717419274641447),(1330,170976809893924),(1332,1603350193599430733),(1333,130307430326404),(1334,7424248318089935559899494610419758),(1335,11437445232199360462895),(1336,1860047126155960327),(1337,28317776302989068642130713966038496449290116964356),(1338,7674638256168252850309),(1339,633901773859764864018856452264),(1340,14020088513050138124341),(1341,8276134280546359805232178841370690),(1342,279808000370424893023302664236),(1343,38388006967749042118557776),(1344,9335178533710866424028),(1345,9445872513900143747292),(1347,120960977502356),(1348,8892375604550803300525),(1349,1153058409375654072),(1350,1153058409979633848),(1351,1085497268072390820),(1352,9445854497302611009720),(1353,1121526065091354820),(1354,9187519006128649724039),(1356,1121527164602982497),(1357,1153058409308528824),(1358,16711139352),(1359,196819964190803),(1361,77378373736319415701708945),(1362,56628540153881),(1363,7121298998648018059409),(1364,1603340847884836900),(1365,1540276157235519513),(1366,9224480049372071608498),(1367,4612194980714980483113),(1368,139100570427549),(1369,16710893635),(1370,1121523316177100897),(1371,9335174025162362724533),(1372,18790686727),(1373,6652892823814774119206486989225988),(1374,14943123743886230626327),(1375,932349588215693462),(1376,70126147164355531113824388),(1377,67),(1378,1121502422235496596),(1380,30528992813381748808515604),(1381,2398355985748178911254),(1382,1441187619047546897),(1383,9445746396615688069277),(1384,9335137996365948010660),(1385,34156213174253781957345348),(1386,1153045213624926365),(1387,8302025731200729170068),(1388,9224493560170953719986),(1389,1062975421308903557),(1390,11437553318590417379350),(1391,11437553318590417379353),(1392,1657386792661819409),(1393,2695489),(1394,13577312605486631624745),(1395,136905775030420),(1396,9445854497302006735029),(1397,1117020816129425449),(1398,70126147096801536703266948),(1399,1153045214430232657),(1400,1139543212245655772),(1401,9335174032860353724600),(1402,8523224525002509721750),(1404,1139547611097522360),(1405,262474118076966323544475885574),(1406,98967322140813),(1407,1441220604597878837),(1408,66498483964537087903039633),(1409,131957436039345),(1410,1387176309222187044),(1411,8523251547150365376678),(1412,1837528577592639554),(1413,2576128490155799620174094440783916),(1414,887308094182588581),(1415,1139547611097506012),(1416,886453927976544622506294968326),(1417,7342659926432953974919),(1418,1139543212715376833),(1419,99516138307731),(1420,3992298915592425017078104828669482072209932292),(1421,8449626711987856973988),(1422,484580037223544979833145699940831188074540),(1423,9335097462319832539309),(1424,4686022490505305563183),(1425,11474446838077608960055),(1426,1585335794821365789),(1427,74357498236005667568926854),(1428,1657456062096048208),(1429,1747451636101980164),(1430,1337599329254555670),(1431,636375536251859229494211821730),(1432,1031432627436011654),(1433,1121526065091354845),(1434,138003474841748),(1435,508945242477723665),(1436,16980336797),(1437,9335137996365679403184),(1438,6641530511650326749316),(1440,626466576952146184164389331112),(1441,15033958464),(1444,77380587534759446472704168),(1445,188023400767507),(1446,1153058409979240617),(1447,4612194980717128286268),(1448,196819964190818),(1449,196819964190821),(1450,153935319080980),(1451,1153060609002799277),(1452,4612194980717128286244),(1453,38085074459999492914118722),(1454,188023401234454),(1455,1603343596529541197),(1456,3800484172986457571350),(1457,170427993604115),(1458,2031713),(1459,15033639008),(1460,571992890495377433),(1461,15385071001762416369684),(1462,38387305824817962178428972),(1463,123157517164598),(1464,124809335308436),(1466,252559716987521837668862312452),(1467,1387141674538803220),(1468,279807395833728110513388732462),(1469,262460819745340580137078677510),(1470,136905774579814),(1471,8781695141197050732569),(1472,122113314174702019414515753),(1473,8560118009301034123397),(1474,633900262407274882162256085149),(1475,8744747577974843482260),(1476,262472305979671133941301526556),(1477,9445800424966601416864),(1478,1657386792662171727),(1479,1783483733065171010),(1480,990907379897245829),(1481,124807321968794),(1482,13577366650333441073200),(1483,1396149973036736537),(1484,123158188253248),(1485,13826056329),(1486,1333121018596032553),(1487,9076870068535266394247),(1488,1265571975343423510),(1489,14093884498193834369086),(1490,2576175537620723238057645366001710),(1491,115464222261428487545389103),(1492,1062977070778040357),(1493,103374594873658707395420182),(1494,71335183677961894102401192),(1495,1835161),(1496,72846340749786860317974664),(1497,115457101795693092269465647),(1498,2150158270771006118245676999958572),(1499,1603336999258267693),(1500,2150190453584401461496005454520324),(1501,72845455396146612939227281),(1502,7140200509263286613967932613910569),(1503,292766964349345812),(1504,11363649245956354228265),(1505,1445691217265590289),(1506,292766964349476900),(1507,1387177408666705956),(1508,487301963791058876397327453678848872620036),(1509,2150098845719447346883892655210500),(1510,1333121019401314345),(1511,1720444884026400827),(1512,17613609726801645310645872814238875652),(1513,208915598770267),(1514,1842008533156159492),(1515,1711436585125765173),(1516,517249969098023311461261407400700556984364),(1517,76473782543651415709163668),(1518,1153058409308233897),(1519,262474118076930293647676858374),(1520,14905541226988472623148),(1521,216195324518277142),(1522,193520556679197),(1523,886420685468218481171663208511),(1524,1396207697866973206),(1525,8117454689530262225029),(1526,1612356293946564646),(1527,14020088496555651866684),(1528,202326246514768),(1529,1612345298024652847),(1530,1474612),(1531,153933305774087),(1532,202317723459632),(1533,1012738319093416726301094592516),(1534,14020088513049668362285),(1535,89471357796394751702106118),(1536,22012264455),(1537,1441221704109383721),(1538,1711436585125773371),(1539,100615448461438),(1540,7010605009111415439502),(1541,13577312604387119996945),(1542,16644243553),(1543,14905446623357811671084),(1544,14905446628856040955950),(1546,262474119626695511910847709250),(1547,14610330271413866733609),(1548,119687567112830932631232551),(1549,8523251547150365376647),(1550,1711436585126035507),(1551,1333125416306974761),(1552,9335183037310225391812),(1553,1085497268072390852),(1554,122113314206249757130063927),(1555,42540285907390561996508960222390583456),(1556,869299194036486193),(1557,855785096552431751),(1558,13577312604387119996969),(1559,14905446628856175190060),(1560,2150173129678328833665704181293100),(1561,1652857348806598660),(1562,106113677393948),(1563,1085493419445690537),(1564,1008906931979452512),(1565,114859316620739711664037924),(1566,1441187617906696221),(1567,828761848916811924),(1568,188021991727111),(1569,1085469776657326242),(1570,500950148459655933253255014664145278935057),(1571,105015642783906),(1572,616568497025452864129841119367),(1573,11363649248705133297709),(1574,66497340320450462621081748),(1575,10847144917140509089798),(1576,11438305440069153259539),(1577,544751954745540257993922420884),(1578,14093884496544566591535),(1579,1860056472676524094),(1580,11363685274753373192237),(1581,72846082535910472508784797),(1582,53171412006152339592386521244270780445),(1583,13577375657532561162287),(1584,1121523313090568342),(1585,77380144655278989355794592),(1586,136351724003460),(1587,9076843046387410321542),(1588,9187519004477435986054),(1589,1044961022799651021),(1590,15033876534),(1591,1153058409308160169),(1592,1116984526607818884),(1593,9445872502353861918882),(1594,623994323909329235073576566948),(1595,32040113230447829554610180),(1596,22012551236),(1597,70126220762169095992148113),(1598,115465993148859566883962927),(1599,13577312605488510509093),(1600,2150098845719558013830938960642052),(1601,1153045214430625937),(1602,2150098845719558013830939430526982),(1603,14093884496541143916583),(1604,11363433067675876753413),(1605,9150657044827889516646),(1606,4169256928720676110353),(1607,15436873830),(1608,15237506057472647356471),(1609,1044962114592628775),(1610,9187518980837935956118),(1611,1612358493171146853),(1612,10884840047670129270790),(1613,9187519004478375534743),(1614,9187302802008508219542),(1615,1112516666678870180),(1616,169876224393236),(1617,609126650177158998776142250116),(1618,119998505539029819942125572),(1619,51510140682738183651674896389533696022),(1620,1333127614860394513),(1623,1040432131183337622),(1624,1153058409173934249),(1625,7047480487808664354949),(1626,1328620170700750914),(1627,1044936280432255139),(1628,76473782579680766510973134),(1629,1914091971287842864),(1630,837764099563724943),(1631,837766848812695697),(1632,16644833407),(1634,74961001793504165493973142),(1637,596757225156310956348273868950),(1639,76473450488728050145239202),(1640,572019281995767825),(1641,9445602261633785413789),(1642,77380439942792452984569952),(1643,369325409369923591),(1645,1914160141344309296),(1647,9445602257235940229280),(1648,1121523316176773159),(1649,6003873049170070558247691414175750),(1650,5192905994554511962464472683397288),(1654,74357793388417197140197542),(1655,76473782543651419736080556),(1657,74357719601440902302277839),(1658,8892407130847169839230),(1659,9445872508950931685538),(1660,1265573624946491440),(1661,5192893616968946859784893688610984),(1662,71335183677961894102442152),(1663,5132071149981424160061995609325730),(1665,2150098845719558045365482201071620),(1666,609139043437913678974645887150),(1668,990879889489010821),(1669,11363464594523139973161),(1671,1116978473857425461),(1672,1153045214430625949),(1673,9445746396615620690065),(1674,28253036566),(1675,15089945617330784911409),(1677,1022421581367271574),(1679,140754468757724),(1680,74355690216365974753656982),(1683,1032288),(1684,16711352344),(1686,932349587208978577),(1687,22013337797),(1689,136901412257846),(1690,1955580071587468197908),(1691,238710573137821715),(1693,4169256917176542240788),(1694,136904499298400),(1696,136900472733736),(1697,237509343584353),(1698,1139536614974398628),(1699,1153058409308151977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728679,get4 s2728679 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728679 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d041ca813d15dd 0x9143fe89b50da2 0x2a943d08b410f62 0x13fc21e87f50e9a) (w 0x1f743c187e30702 0x10ec00a801b08de 0x271c2f740158036 0x145428d869d17c2)) (q (w 0x15ac24683f707e2 0x1bd4384873b15ca 0x9142a38c9710f2 0x1f8c3d887f50ffa) (w 0x1ef43f587dd0f06 0x542f985fb0bee 0x33da00ac01b08de 0x1dcc2ac855b146a))) (q (q (w 0x156c2348cf68037 0x1e641908b7f0ab2 0x174c24487690e92 0x54277843f05c6) (w 0x2ef2234c7af0be2 0x18f431f86950dbe 0x13fe3d280d901e2 0x11a46938a9d0f0e)) (q (w 0xb8c4ed85d31586 0x1ebc2f884ef087e 0x12b40e14469802a 0xff4122876f185a) (w 0x18343ef87f9095b 0x12b2368c70f1256 0x12b6387892b0c1a 0x36407886d10c75)))) (q (q (q (w 0x113c42e47538f4a 0x1fe436886d9119a 0xb8c3a78753059e 0x5423487af0f0e) (w 0x1b463d7843f0faa 0x1ee23c9c43f05c5 0x21745a48479085e 0x1e5e24486d088f3)) (q (w 0x1e6e19080d91269 0x1e6c3cc82cf08f1 0x1f3c12282e30e92 0x1b443cb843f0efe) (w 0x11e623480150f5e 0x1dfc3e782450f35 0xb042ab8c388da3 0xb3c13e88fd0632))) (q (q (w 0xb8c3a486d10f32 0x1f543e78245175e 0x11a400a85b10efe 0x122425246d18f5e) (w 0x6b44888557017e 0xb3c13e89cb057e 0x1d4a3cbc2e30b62 0xc843bd47538912)) (q (w 0x16f4558477b8f0e 0x12243a9874e8f3b 0x5418c87970ef6 0x226c3a984268ef7) (w 0x1d3c12288fc8f2f 0xb3c21384891242 0xb8c3bd879704fa 0x10fc00a85b10baa))))) (q (q (q (q (w 0x1ebc23c84690da2 0x1ebc2ea896088d3 0x29dc4a2447988d2 0x1ebc23c846905c6) (w 0x11e63d7843f002a 0x7ae2f881eb0f25 0x20a43d38a770f25 0x1ebc23481eb08f2)) (q (w 0x11a621d81eb802a 0x2e2c18c8be90e3d 0xcdc407881d13ae 0x3645aa88330c6a) (w 0x1dcc3d882c90f42 0x1ff468f82e30e9a 0x341219bc5e70b36 0x6c46328caf07ce))) (q (q (w 0x268419b833d05ce 0x26642f38d1f0b36 0x2fc06582950f7e 0xb8c2378493015a) (w 0x179c1e389f8852b 0xa5429f846f1332 0x54171850303d6 0x54171885d08d2)) (q (w 0x7ac21e81eb08de 0x311c2bf822c852b 0x166c67f8225035a 0x21742f38d1f05ce) (w 0x33dc5ab801b1332 0x1dcc00a843d05c6 0xa540f5846f08d2 0x11bc24982950afa)))) (q (q (q (w 0x1e8200dc46903d6 0xa563a687b10f36 0xc644dd8c1b12f5 0xcde13e85b511fa) (w 0x55c63280cb13f1 0x3c431d860d0386 0xf1e3a68783019e 0x183434a88630381)) (q (w 0xf9e122863b0c7a 0x1c5453d85ed0689 0x70c306865f0d26 0x2b45ea89f902ae) (w 0xf9c07988a501e2 0x123c3f587bd078e 0x1d3414a827d0b6a 0xb8c3c187b1048a))) (q (q (w 0xa543aa875c852b 0x1ff42fb87f50fba 0x7ac234801b0bf6 0x7ac21e801505c6) (w 0xa560a1849e8037 0xf1e3f483fd17e1 0x1eb223cc0cb1361 0x17ba29fc78f14f2)) (q (w 0x15644e6457d9086 0x1b463018ace8aff 0x262238fc6e51405 0x21ec501475585a6) (w 0x141e283815f1062 0x2f423bdc24510a1 0x116c5a7478f8316 0x15644bc89468f2f)))))) (q (q (q (q (q (w 0xaba3cdc4df09c6 0x2c405b878f10ca 0x654379479f84e6 0x12c0d946f3864e) (w 0x265a3d5c4df09ba 0x26d23d7c59b0b42 0xb243a847b9845e 0xb8c00a47519096)) (q (w 0xcbc1a840158ea2 0x1d464ca82c902f2 0x1f141a987b90e81 0x1f8c3fe87f5065e) (w 0x17ac21d8af10a72 0x17ec3a882e308de 0x562fd884b002a 0x20ca3a8c43b0ee5))) (q (q (w 0x5419e84930876 0x8340e140158ea2 0x28323a8c15f11c2 0x80c5d647b98dca) (w 0x5440fb47e98982 0x118a0fbc4a709ce 0x5600a844101d2 0xcaa414ca2317c9)) (q (w 0x21a2195c311062e 0xe1c2684843862a 0x5942584387832e 0x8e41878bc482cb) (w 0xc3c1808b6c9097 0x129c27584dc90a3 0x79c13748638b62 0xc4c685486983ca)))) (q (q (q (w 0x5f44d488f890f7 0x23962008c4491bb 0x293a476c4eb0985 0x171c2a548ef8506) (w 0x111c10a48fd8b92 0x203443c8a6916ba 0x18dc31a83d70dca 0x128c26480f111ee)) (q (w 0x21e458844478702 0x24460678446920b 0x258607980ad10dd 0x2e0c12fc25f188d) (w 0x25ee2478b0892f3 0x262637b88eb1461 0xe042518bd50072 0x9cc41f46538ca6))) (q (q (w 0x20344138b5c907f 0x3b431b863510ce 0xb6461f4827816a 0x265e27a8ac09323) (w 0x5540a8800d18cd 0x5561dc838e82a3 0x1aa21c7c3bd1711 0xff459246a98802)) (q (w 0x2e8c3f689669353 0x1c523f6c81d0a8e 0x25ce1228ae512e6 0x1c0a4ddc4890eed) (w 0x19b412549c7862a 0x172e19285ca8497 0x122a336c45114ad 0x59c43386e51282))))) (q (q (q (q (w 0x215642a82ac9283 0x26ee4dd843b0ed1 0xd1a4e6c8211729 0x26ec3df49d38492) (w 0x1e0068011000e 0x2b2a006c2890969 0x1582144c2730616 0x89e27184dd044e)) (q (w 0x19124ddc27d1589 0x115c22889d7890e 0xc4c0b18b0493f7 0x21e458c4a0d8cf6) (w 0x10ec3e64a4d901a 0xe7c1d284a50912 0x13121cfc0070756 0x2d421d5cb871302))) (q (q (w 0x31f432249818a8e 0x299e238843294af 0x10e21cfc39f0f7d 0xc0794a778b1e) (w 0xb244fc400381e2 0x22c413e89b102fa 0x16942108cb89163 0xb8c14c8a350866)) (q (w 0x2c5c21182f69363 0x157c3d489b093f3 0x173c2e681ed03ee 0x18224d8c5b50ee6) (w 0x12e42f485e508de 0x1efc0d884e309d2 0x5f425389b10b0a 0x5d417385b502f2)))) (q (q (q (w 0x8ec60f85d88973 0x1074489423b862e 0x21cc42984688c13 0x159449087ff00ce) (w 0x19e07484ef0b62 0xc3c5128c2f0689 0x18f434a8b810602 0x1ed43d280d901e2)) (q (w 0x21cc57485d30f0e 0x30bc13888549227 0xc04187829d144a 0x3c431e86951702) (w 0x2c430749b181b2 0x28d655287a48c1f 0x2f02542c5b316fa 0x255e433881312ae))) (q (q (w 0x2a5e43388131875 0x125c107831b13f5 0x31424fdc3470686 0x57c69b4aa1996a) (w 0x35c3bc4ac18162 0xe5447b86a101b2 0x146449247798702 0x1f9c25187788a33)) (q (w 0x1d3c1fe8027016e 0x175449087c3087e 0x24963ca85f30faa 0xb0a562c45d0c89) (w 0x21e410a4ac7980e 0xfbc1fa86350906 0x132447b80f107fa 0x13ec5d842158702))))))) (q (q (q (q (q (q (w 0x128c28c8a4c959f 0x85228cc0d90702 0x1f543a787c301b2 0x3272526c7df0876) (w 0x1e94577c777180e 0x18ea526ca4d15ef 0x10bc07685e919b6 0xff461f85cf015a)) (q (w 0x94413287f90c0e 0x764567822f197e 0x10ec3ea82dd0eee 0x116c3af4acf81b2) (w 0x21fe027887e960b 0x129402781a9159d 0x1d3c0b9874310ae 0x1ff427982dd18de))) (q (q (w 0xa741108c3e959f 0x42c3fb88368443 0x1b7c047849708b6 0x1d7c31d863f0c5a) (w 0x88405680c901d6 0xb7463784f3045e 0x20dc1fd89208217 0x125c241848708b6)) (q (w 0x18f431f86950dbe 0x2b406480eb0ebe 0xffc06c87c30fe2 0x268408581d88443) (w 0x30fc25285ab0346 0x13cc16e8857053a 0x36456783ff0442 0x1f9c5be8c6f15ee)))) (q (q (q (w 0x5b421d87d5149a 0x1e5416e817502e6 0x42e3fe843f0e9e 0xfbc1fa869d1361) (w 0x8863e187f10906 0x231a10ac2150fbd 0x12a43ff85af0b86 0xcd40bc87b503d6)) (q (w 0x1d7c4e58319188e 0x215c064842b094a 0x9f41678557053a 0xe0454285770f4a) (w 0x10ec3ea87770992 0x29145aa44a98f0e 0x6240d887a50aef 0x19c19585da8c5b))) (q (q (w 0x165c24a87f9055a 0x2aac47b8a77122a 0x1c6a033c0d90fe2 0x138c250848313e6) (w 0x116c5ac87f909de 0x25c43ef81eb0ffe 0x24ac033837b06fa 0x1b94409880f101a)) (q (w 0x18dc31a863b0316 0x1e945aa8577143e 0x1f543e1862d158e 0xa5c3af84a50f0e) (w 0x2fc065842f0532 0x10ec0ab80ad0192 0xb3c27f87b480cf 0xa5e08487c305b6))))) (q (q (q (q (w 0x20a4241837d0d39 0x88406c89b111ee 0x24842ff87a50f6a 0xa5c14e8a8b04fa) (w 0x1f0c3f8856509de 0x8863c3843b0faa 0xda431f8d430865 0x1e9406c8a2f01e2)) (q (w 0xff414e85ad04fa 0x2ad43a942978ff2 0xb3c3da87a512e6 0x1fe41fe829705b6) (w 0x1e1c21d87d50442 0x12a43f38b7d00ce 0x3645f142218e9e 0x1ed43d282450657))) (q (q (w 0x1fe414b82db059e 0x125a14bc43b0faa 0x15de1fa84ff88ae 0x120c36f84870d3a) (w 0x3c4489862d8c7e 0x1e944ed80d90ffe 0x1f0c3f882cf0b7a 0x3c23a9c43b0faa)) (q (w 0x1ed406c89b10c5a 0x9f43ff85ff0f4a 0x1d4c14e8af91516 0x8843af829709de) (w 0x55c3e187f100ce 0x1f9c3c3843b0faa 0x19e3a784a916fa 0x158a110caa50fcd)))) (q (q (q (w 0xa5e0f181fd040a 0x1e5421f810b00cd 0x12ec0c240678ffa 0x6443c4410b8062) (w 0x16cc5be87a501b2 0x1ffc1858a968953 0x113c3eb875f08fa 0x18b653282ae8ac7)) (q (w 0x34ea3a9c27312a5 0xc2c3ad478983ae 0x346c2dd84be9053 0x231e169898f069e) (w 0x20a43ff892118e5 0x301c46387b5125e 0x1f9c55283810f4a 0x78c0fe82051526))) (q (q (w 0x10bc218818502fe 0x55c3bb80ad005e 0x1d3c21d87d5050e 0x13d414b48c78f0e) (w 0x1ffc41481d70ff2 0x55c3eb875f0e42 0x1a3c57f4913840a 0x2dc468d85630632)) (q (w 0x16ec3be84bf1242 0x1e9460389130b7a 0x2a4c3f38aa50702 0x24be102874f02ae) (w 0x1aac3a186970e4d 0x33d24a9cc79026a 0x1f9c099897381fe 0x1754185860712a6)))))) (q (q (q (q (q (w 0x24824a9c7b50faa 0x1d7c3ea89530f12 0x254e3a787b50fae 0x20a40eb89730ff1) (w 0x1c8448987ff0266 0xdcc091812112a6 0xda4216810b096e 0x5fc1028203125e)) (q (w 0x231c21d87d5050e 0x55c3da87d70ebe 0x1c9a085c7870e9e 0x102c04a44b79786) (w 0x12dc3a1813500fa 0x108425f852f0012 0x13d41bb843316e2 0x1c9c24087429227))) (q (q (w 0x11ac23d868f0012 0x75c3fc89130ac6 0x1f542ea88290616 0x75e3a787d70ebe) (w 0x11f458787890ff1 0x9401581d70ffe 0x231c21d87d50216 0x55c3da87d70ebe)) (q (w 0x22085c7870e9e 0x236c235847b0902 0x1fe425b874303af 0x1ffc0128aaf0616) (w 0x1f7c35f81eb030a 0x1ed43eb875f0216 0x1d3c21d828702ae 0x24a085c8c70f0e)))) (q (q (q (w 0x5040c2c09d07c6 0xa5c67a858287c7 0x23ea14bc20503fa 0x1fe42ff82970b7e) (w 0x55c235847b16b2 0x1d6a14bc1fd089e 0xa5c3af80b5062a 0x1f7c0f581810ffe)) (q (w 0x10ec3ea828702ae 0x26ba0c0c10b0e9e 0x1f9c1ff87f9154a 0x20dc1718497119a) (w 0x1b7c14983150ffe 0x3cc31b863f10ce 0xcf43a78287016a 0x12062ff8a90852f))) (q (q (w 0x1d4c3cf8c19055d 0xb4c3d2827301b2 0x12a446687f90902 0x18d431f880f0dbe) (w 0xc0c18987c30fe2 0xd442dd889e8953 0xb4c09b8d1b0902 0x3643d2898f0b66)) (q (w 0x1ffc25480f1019e 0x233454b86d48953 0x22b449180f0896f 0xb4c240456381b2) (w 0x158c3d287898b66 0x1ffc25484b70ff2 0x129c67a889e8953 0x12a225bca9909d6))))) (q (q (q (q (w 0xa5c3af847d08f6 0x55c227842d0302 0x1e1c3a7843b0faa 0x16ec45541818216) (w 0x11c60384810436 0x263c09b875505a6 0x12dc3f38aa50f4a 0x2dc42cf85ad0842)) (q (w 0x11e3a787870866 0x80c10dc1370245 0x11e3ea8047161a 0x13d4240c52f097d) (w 0x12de0a08d088953 0x12fc28a84030e86 0x1fe43ea815715da 0x4dc61348db8f0e))) (q (q (w 0x1f9c55287a5131e 0x236c2dd85bf09d6 0x2dc42cf85ad0952 0x1e1c02383730866) (w 0x116c14b40478e9e 0x11c35f821a852f 0x55c3ff82970ebe 0x10ec3ea8787050e)) (q (w 0x11e0c0810b118e 0x1c8c32f8ca90e85 0x1e9448a82d30d56 0x1f9c3fc8aa50702) (w 0x17d417181eb10a6 0x1f540858181008e 0x55c3bb874f0876 0x11e3c382870ffa)))) (q (q (q (w 0x1ffa085c30b0cb1 0x10fc0234181955e 0x10fc3fe40478ffa 0xc2c62987b483d7) (w 0x20b43ff85630eee 0x167c0ab8433097a 0x29dc2eb429782e2 0x19bc312880d0e62)) (q (w 0xc2c66987b4897b 0x1ffc28a84bd115a 0x113c216847d097e 0x16740ab8777052e) (w 0x2d43af821501b2 0x10ec3ea8d35015a 0x55c3e183810b6e 0x1e9406c827316fa))) (q (q (w 0x8563a785b90b66 0xa5e3a781570ea5 0x34d45648653146d 0x32cc15f44bd8946) (w 0x12f22dbc777158e 0x12f60dc87c30fe2 0x1b4c37186fd0d61 0x12f405b87788b73)) (q (w 0x120c24385b704e2 0x1fe43ea84a307fa 0x10ec3f387df038e 0x351c6588937169a) (w 0x55c3e187a505aa 0x120c2dc41c78372 0xe1c28c8611090e 0x10ec25187d507fa)))))))) (q (q (q (q (q (q (q (w 0x13cc3fc87df0fce 0x1f0c3f884fb09f2 0x28240de8aa8897b 0x19d443c89670dd2) (w 0x220c456831b0cde 0x65430b86111822 0x9cc2518b61070e 0x32ea0dec38101b2)) (q (w 0x9045c786930a42 0x22b228cc3fd184a 0x148606c89670cde 0x16e63ff830b0ac5) (w 0x1fe42a285830a5a 0x65e0cb88f48ca7 0x1f7c3298c110a41 0x185c1c087f1037a))) (q (q (w 0x1f0c13980d9032e 0x1bd410884d4837b 0xacc34088550b26 0x3640ca8a6f063e) (w 0x220c28c8c2e8567 0x18441598c11037a 0x1fc41c081970c2e 0x6f606c82730f86)) (q (w 0x6f43f382e30b71 0x1f5416f81cb0f6a 0x2dc25e843b0b82 0x8540e382970162) (w 0x6f63a7828702ae 0x18d44078ca71035 0x3642b180f10626 0x1ebc59787a504e6)))) (q (q (q (w 0x1ddc0e288490692 0x1ed43a781570fe2 0x113c5ac41c5837a 0x219c14780ad0246) (w 0x71c33e8b96838f 0x5c410182730fbe 0xd3418c882f131e 0xb7c3a781570eee)) (q (w 0x17fc3fc86010faa 0x1ed40e28137037a 0x5dc5ac87de838b 0x158a0e3c15715de) (w 0x71c3fc41cb862a 0x71e30087d50bfe 0x301c25282850ea9 0x16cc0b581c702de))) (q (q (w 0x1d7c22d81cb0f4a 0x1f543a78157038a 0x20ec0de87b50c02 0x1ff402381eb037a) (w 0x3b453987e682d7 0x19bc407828705c6 0x219413986770c7a 0x1f0c3a787f10cca)) (q (w 0x2aa42b38b52838b 0x21e414382e30fce 0x71e33a86e90cde 0x219c3478157068e) (w 0x124c19e85650c0e 0x7ac0de816b1152 0x72e3fe8067008e 0x223431881c512c5))))) (q (q (q (q (w 0x1f9c1a284a317e6 0xbf418382e3038e 0x1fc42b286070396 0x6f419e828702ae) (w 0x5ac45484930e9e 0x1f7c3fe804703d6 0x18f4337887900ce 0x716433868f0cee)) (q (w 0x28241b88c33088d 0x21e43e18b53111a 0x36407841c78946 0x32545c18c068397) (w 0x158c3d282d5034e 0x13ec3bb81c70fce 0x1f7c0ab830b0ff2 0x2bfc1a3820f045e))) (q (q (w 0x1a3c0e289210616 0x19bc33b88670c7a 0x7ac0b5874f037a 0x7163fe8067008e) (w 0x1d7c0d286210949 0xa4c13883090586 0x9c42db41c7851e 0xc2c252828b034a)) (q (w 0x24943af87ff0c42 0x16cc16a81c7016a 0x71e0dc828702ae 0xa3c18589250ffd) (w 0x8561438273115a 0x8543d28c07038d 0x71e3ef81b902ae 0x1ffc3af847d0249)))) (q (q (q (w 0x1f9a092c30b0612 0xafc0c481a7107a 0x49414582710b2e 0xb5462388bd019e) (w 0xbc10a87a50b66 0x7140e3802b02de 0x6e40ab87770fbe 0x7ac0b5874f037a)) (q (w 0x4963fe8067008e 0x7ac0ab85630e9d 0x5dc0b88aef0f4a 0x1ff40338047024a) (w 0x2c405b8d0282df 0xe040cb8d350566 0xb8c3f380d904e6 0x1e940b7830b0ffe))) (q (q (w 0x4940bb817115de 0x55c3e187f102d6 0x1d3c02382870ffa 0x30a2023c06703d6) (w 0xdc0784067905e 0x49632d88e0806f 0x11ec23583e30011 0x11ec235800882d7)) (q (w 0x2d418a829282df 0x716181878e837b 0x177a0e3c465150d 0x66a0f5c3170a3e) (w 0x129c47642158766 0x2df44648862852f 0x62443e4349894e 0x18cc1e884c687c7)))))) (q (q (q (q (q (w 0x295446a44a580e2 0x135619f89dc897b 0x1e3a28cc0050199 0x23bc1a7452184f2) (w 0x16de2ff8a8c8acf 0x25ba2dcc0ff025d 0x8f42b94621826e 0x137c02588d28c67)) (q (w 0x14bc611404b89ba 0x27dc21946538f52 0x19d619085ee8cb3 0xe55c8003072d) (w 0x2632097c135025d 0x1a062a38879103a 0x1c2a35fc5f919ed 0x11ac46746e98f72))) (q (q (w 0x146600585188dfb 0x218204cc0770131 0x204c50b4779922e 0x8a42b047af8dca) (w 0x151c374856a8f73 0x2f841de869c8dd3 0x17bc2ec85db091e 0x189440e8731091a)) (q (w 0x183a416c5c50cde 0x169c15f460f816e 0x21841988c08907b 0x10c0954331826a) (w 0x10e14180fd058e 0xf4a42ac3050c89 0x225a02fc37500be 0xaec30d4375884a)))) (q (q (q (w 0xb1a15dc27d053a 0x6b44c384258452 0x2c9c388461b8b6a 0x16d4253800b10c7) (w 0x21f405f82ba90fb 0x129c2da842305ee 0x21f605f82a08577 0x9f40d681ed02f2)) (q (w 0xa82008c2bb0022 0x4443142bb82f2 0x2e25385b50016 0x10843d48481001d) (w 0x12416382f50b5e 0x7b413e84db128e 0x5442538a271512 0x1efa008c5590b6a))) (q (q (w 0xd8217ac1b102fa 0xbd2240c4c311f2 0x6c424085750ba6 0x129c005801109c6) (w 0x286c25f85b502a2 0x4427181b10902 0x16d40a8800b094e 0xd8c0be84808023)) (q (w 0x129c26f84dd0362 0xbd62da81510016 0x1206240817d073d 0x1c44024861b0a1d) (w 0x9f425384810362 0xbd42da81510016 0x25f2005c2f50022 0xcd4583401184da))))) (q (q (q (q (w 0x328a17ac27d0592 0x9f406082cd01be 0xd8e072836281bf 0x5e462382c70092) (w 0x1fd226dc27d02fa 0x186e00584e909d6 0x1c26b85b509b5 0xf9c07944db8016)) (q (w 0x2b40658c6507cf 0x1d343c184db0542 0x37c27684eb04fa 0x2c00384d70b6a) (w 0x13ac17a87b10c36 0x109206fc00b09ae 0x16d40f681f7035a 0xaec06f800704fa))) (q (q (w 0x16d405f827d13f2 0x15820fbc0e5094e 0x240217ac513074e 0x5e458d44258b6a) (w 0xcbc0bc899489af 0xa8405683e689b7 0x16d419b84b90572 0x1c26d80df04fa)) (q (w 0x1e0c27487f5048a 0xae600584eb09da 0x1fec2e288710bdd 0x1fd43fe82450572) (w 0xc6426d87b10f06 0x1514274800709da 0x129c2da81b109ce 0x109400584eb01be)))) (q (q (q (w 0x2c275874d04fa 0xb3407189aa81bf 0x22c206fc27d01be 0x37c1cf80cb0182) (w 0x2e0fb800b09d6 0x30603e8409012d 0x243a06fc7a9097d 0xedc32240e38486)) (q (w 0xd1c1a185df041e 0x2a20fbca0713e2 0x2a6434826f043e 0x184210fc53d0bd5) (w 0xd2215cc8a51572 0x2784219433789d6 0xa521a4c7951722 0x313c15742958826))) (q (q (w 0x7d42ec43b7855a 0x1b721a0c30f0682 0x2721f3c46508da 0x132419b44658ef2) (w 0x12e609e8d2c866f 0x23720a7c14f09c1 0x16cc3aa44e18196 0x15fe274857e8a7b)) (q (w 0x2822f5c4210df9 0x4d449c40a186ba 0x186e301896e86bb 0x24d237ec1410ef1) (w 0x2c469b47558486 0x1e0e2da879a8ef3 0x41a0cbc0d5032d 0x27bc0fb4107874e))))))) (q (q (q (q (q (q (w 0x1e560dc88e483ef 0x127a3cdcafd0245 0x218e2498603186a 0x8fa29fc5050a7d) (w 0x241cf423f861e 0x21c607f80fb10d3 0x14262848c150d65 0x176a359c5ff15d1)) (q (w 0xafa44bc5c7088a 0x19c2452c2c9065e 0xc5441248ad8b8a 0xbbc17682ac904b) (w 0x22c6030811e85df 0x17dc4cc48bd905e 0xc845148674918f 0x231616988c49193))) (q (q (w 0x2aac5cb83db1861 0x1e3a1edc80f101a 0x9e42c882a70682 0xc8415682b104f6) (w 0x2dc426143419586 0x7b2469c377119f 0x236e2d58283186e 0x866109821909a5)) (q (w 0x8561ca82150725 0x1b0a46ec975134d 0xac235bc3210d6e 0x26aa0f4c1c103d2) (w 0x182c10a46c381ce 0x23964a382268c17 0x1132476c0cf0a79 0x1e0a233c0ff08ce)))) (q (q (q (w 0xf945cd4783834e 0xa0c40b871910ea 0x21d60d382d50b56 0x23be4a380490261) (w 0x143c1f282250452 0x36e53780da844b 0x18621f2c2430d11 0x114116490182ba)) (q (w 0x6be27481af00ae 0x8e418785251235 0xe6c1f984fe845b 0x14321f9c4870906) (w 0x2862103c20707a2 0x9e456544ff86fa 0x36413642798602 0x203449382ac8a1b))) (q (q (w 0x34bc14b4913901e 0x70c0c4815712e2 0x245e36088a30382 0x2ff248dc40111ed) (w 0x8e6187823914b2 0x18ca187c3110f2d 0x298c15546338a3e 0x191434e8c050e0a)) (q (w 0x6de01f81b68557 0x292a3cbc85310b9 0x12243e9485d966a 0x249e3ff89258876) (w 0x13a4544492f8ff6 0x26944504935894e 0x1024403809a9143 0x189e2358626900f))))) (q (q (q (q (w 0x2c1a49cc62f0d55 0x14824a9c1a713ce 0x2f41cf427b84f6 0x15e467e40bd818e) (w 0x2094491861c8a43 0x258e34289d48af3 0xe7a4b9c2c917e9 0x2fc1cf497581ca)) (q (w 0x159e2b38ce4930f 0x2fd24c6c0c71339 0x53c3cb49af9466 0xca20a7c5f90592) (w 0x267452742c98d0e 0x2fc3454329826e 0x1e5e02389948d0f 0x1582164c6310591))) (q (q (w 0x31d414b499d8bfe 0x26c60bf84eb094e 0x1e6a4eac9491a65 0x304423f49dd826a) (w 0x236c3c1447f9806 0xb54658857b196e 0x15ee25384eb144e 0x1e0e0d88b131529)) (q (w 0xa140858a1b0632 0x55c0058bf504e2 0xa162d88c488217 0xb0418c857d15fd) (w 0x42c142836101ca 0x130401880470b8a 0x16c42ba85bd097e 0x13ac25381330a8a)))) (q (q (q (w 0x1612018c00b17ea 0x292421884290896 0x162c50d83c101ca 0x14842ac85b10982) (w 0x129c099800b0af6 0xdd4009410b89d6 0x14c429781ed1662 0x156451385b10216)) (q (w 0x42e27584a70266 0xa162608489008d 0x2ab42e188d50a2a 0x12416383190852) (w 0x16c408581b1152a 0x2fd427584a70616 0x7b2018c0310016 0x12a429880091132))) (q (q (w 0x16c40188a93132e 0x4cc2bd8559144e 0xc600584eb094e 0xa0c0f685310509) (w 0x13ac2538a270062 0xe3427585b102a2 0x42e64d8c608063 0x129c2d882f50b09)) (q (w 0x2c4d881e503c6 0xe7c2878a9482a3 0x42c4d881e302a2 0x13ac25381330016) (w 0x15045d642858062 0x16c41ce88e486eb 0x1401884eb094e 0x13ac25388ab050a)))))) (q (q (q (q (q (w 0x42a018c2850062 0xb8c0184285894e 0x25144ea843f0016 0xf064ea87890063) (w 0x2a5445581510749 0x129c4ce850f073a 0x2a6c2fa800709d6 0x1e0c4a3415185a6)) (q (w 0x6b42af822912e2 0x254a0a8c2d302a2 0xe9616984eb10ea 0x5fc1ce800511c9) (w 0x2a4c14b889f040a 0x112e27584a70b62 0xf0401883a502a1 0x275427584a70266))) (q (q (w 0x79428985848063 0x251c1ba839f074e 0x13741b983770362 0x16c40a8844b09be) (w 0x1e2400584eb094e 0x4ce1698a9b0bea 0x29e20a8c2e30c0d 0x79428943a58b22)) (q (w 0xe9c214837515b2 0x129c4a3844b073a 0x181c66a82b509d6 0x4cc25584c90876) (w 0x137c0d884dd0016 0xe9e25385b109d6 0x78c5d6851511ad 0x2fd427584a70a1e)))) (q (q (q (w 0x1e9c3e7877f048a 0xf063c287d50b8a 0x79417a84290b5d 0xad41ce889f06ea) (w 0xf042718227035a 0xe9c21d860719aa 0x129c25585b10992 0xc4005813309d6)) (q (w 0x2754005879313aa 0x1f5c4ee875683cb 0x33ec2ac8157082e 0x129c67e85830982) (w 0xd8215ac7a717ea 0xa0c17b81b10156 0x2ae51381ed1996 0x48434581270f05))) (q (q (w 0x1f5c3ab84d90f36 0x1fa415a81570b7a 0x30e405585310982 0x10c4216842906ee) (w 0x129c3b485b106e6 0x13ac21f87a70e92 0x10ec0058bf50266 0x1c9c0eb873e8157)) (q (w 0x1f5c39887570d2e 0x2bf4017802514f2 0xa5c4cb851502ae 0xc2c2e280ab1526) (w 0x1dfc3d387490faa 0x2c5fa843f0876 0x1e443c284a70266 0x48609c81228157))))) (q (q (q (q (w 0xc44ea80ab03c9 0x42a018c9d5050a 0xb542d882bf0b56 0x7f467740ab834e) (w 0x54461f829b085e 0x16c4597843b0c0e 0x24dc0d382d5000e 0x16ac2d187b9073a)) (q (w 0x2ac114850f0e32 0xd9a085c4f30062 0x42c5c181d9007a 0x16ac57a81a7000e) (w 0x2ac114850f0e32 0x2bd407082d509e6 0x8a428787190b56 0x42e05584f305aa))) (q (q (w 0x8c14e843b02a1 0x2cbc07288f11946 0x38449b81a7000e 0x16c427982d50156) (w 0x3845c1836281c3 0x13cc0d382d5000e 0x21b436688170092 0x13cc16a81a70216)) (q (w 0x34240ce839e81c3 0x42e1858b4e81cb 0x2dc4a086a30edd 0x384636412786de) (w 0x1b0400140e18876 0x12b4616863b0e1a 0xa1c28b83fd061e 0x91c38e8ca88007)))) (q (q (q (w 0xc1411986448267 0x24741b5837d062e 0x1b5c48f88c30906 0x54628b83fd08b6) (w 0xa320ebc1571139 0xb3c36141d9874a 0x9145df41e584fa 0xa1619989b88453)) (q (w 0x10ec15ac8df0f9d 0x70c2ca871a85eb 0x2f0422884ff0ea2 0x255c36088a3178e) (w 0x1a3c34888670dca 0x13fc55d430f82be 0xd1c5eb8d1686c3 0x1b6c347873107e6))) (q (q (w 0xc2c33b88670c4a 0x83401d8afa86c7 0xff447b812517c6 0xc431c436782be) (w 0x280c336836086eb 0x1974372881311d6 0x185c3288bff0cae 0xd6426480d301ae)) (q (w 0x49c1fe80310baa 0xd6617a815f0a2e 0x1c0c181831306cd 0x2fc44048a0286c3) (w 0x57c264835906c2 0xe321acc2f507fa 0xd860748287004e 0xd821b3c60d11c1))))))))) (q (q (q (q (q (q (q (q (w 0x30aa1acc37506b2 0x7fc1374361866a 0x31c1a68d090246 0x109c1ac81c884df) (w 0x12243cb435981c2 0x1f0c00187fe86eb 0xdd44a284890fbe 0xe7a1bac89b0036)) (q (w 0x9f414e80bf03ca 0x109c21f8374874b 0xe7c0d8836086eb 0xdd45fa43a7817e) (w 0x2754070803106b2 0x204c457435985ea 0x1d5a1bac5170dca 0x195c1ba831114be))) (q (q (w 0x75c122827d0386 0x1dfc3e383a50196 0xdd621f874883af 0x1e9c4dd8557074d) (w 0x11a43e941d783ae 0x2ae467141d783ae 0xe960af86370cae 0xcd429e826f1871)) (q (w 0x10cc2d68285186a 0xc543ab8aaf0f4e 0x57c25a83690e06 0x2dac22780ad0efe) (w 0xc0c1d286e50eca 0x57c3e584c90e06 0x2fd43bf843f0e92 0x145c07089d503ae)))) (q (q (q (w 0xc41ac87c705ea 0xb8c3e9426f8876 0x75c21f826f074b 0xd6401882f513aa) (w 0xe920ebc0e10876 0xb4c3d38bf5155e 0x1dfc0eb82d7059e 0x10ec17a83590f8e)) (q (w 0x38601880e113aa 0x6c3c2830b0e4d 0x70c30686930372 0x75e3e3815f0486) (w 0x9d4250860f1591 0x2ffc57d87110c9a 0x13241c98c0106f6 0x57c0df81890ea2))) (q (q (w 0x2fdc069877084df 0x2dc438842f581de 0x174510894702de 0x2c43b880350d16) (w 0xda41b782f5015a 0x62409a84d904de 0x70c0df8bcd045e 0x132431b86570d46)) (q (w 0x57c3e587b70f32 0x4d402e812282df 0x332c0ff809a84df 0x6c403b89a10a52) (w 0x4d4137868b1872 0x2b45b884330846 0x1aec149844f06d2 0x16c40b78867152e))))) (q (q (q (q (w 0x75c39f815f0ed2 0xc2c277843f0e92 0x1e643e3801b0f0a 0x9be0dc803101c2) (w 0xda43e680ad150d 0x102c2088293089e 0x9bc4338a970d76 0xc2c3eb875702de)) (q (w 0x10fc00d87490f0a 0x38427781d70e7e 0xc43e3815f0372 0x1e9c16985b682df) (w 0x5be3cc80e102de 0x325405589791871 0xb540d3876909de 0x3843cc816f0efe))) (q (q (w 0x155c61c879882df 0x75e3cc816f17ea 0x21bc4d580cb0d0d 0x2fd40eb827d059e) (w 0x5be21d879902de 0x5ba0ebc5ff17b9 0xbd66a3826f9292 0xd6623f86bd0909)) (q (w 0xb5c27785d305c5 0xe9613780e1151a 0x1ffc1d3c48902dd 0xd640f043a5874a) (w 0x1b7c5e3875115fe 0x219c306892b0d2a 0x18dc31d863d0c7e 0xdc3b843599096)))) (q (q (q (w 0xb5c44d43c191c2 0x3841378a8d02de 0x195c4338bc685af 0xd1c1e0820f03c2) (w 0x212c187888d15fe 0xc3e0af8ac106b2 0x1e1c3ef87c30fe2 0xc2c17a80310992)) (q (w 0xe9427785d317ea 0x2a3416983a70f6a 0x5bc16b826f01c2 0x10bc215834885af) (w 0xa1c44e81e50862 0x7961d3804704de 0x7945fa830b061d 0x24843f887c30992))) (q (q (w 0x1d3c01887df0aca 0x17fc1d387b5087e 0xc60b780e105ae 0x11c0e9825f0155) (w 0x69c2de84ef000e 0xb5c1d380310f0e 0x1aca018c26f01c2 0x2012055c5b109de)) (q (w 0xa0443e40e18346 0x1f543b787f882df 0x97e11787f683cb 0x9be0e9818911e9) (w 0xb8c3ff830b04be 0x3643da828704e6 0xa8c5fa425f8e9e 0xc42de825f05af)))))) (q (q (q (q (q (w 0xbd6279843f008e 0x27ea187c0d911e5 0x1a5436f864507ea 0x158c31e863f03e2) (w 0xc7c18d80f10fee 0x1ffc18584831596 0x21cc5fa82e304e6 0x1d3c06c848705ea)) (q (w 0x16c43c384f3087e 0x1ed401887f11586 0xaba0f8c7d50862 0x158c3fb880f0376) (w 0x1ffc078830b0c6a 0x9cc3a782e301b2 0xc421f82f597ea 0x1bfa0f8c1f10f6a))) (q (q (w 0x203c1b483931262 0x3c431a863b1256 0x10fc3a785b101b2 0xc7e2778031008e) (w 0x11c18f85ab0541 0x3c431d892b03ca 0x7c421f874f01b2 0x7961b480310862)) (q (w 0x6e43ef801b0301 0x79621d81e48303 0x7c633587070aa9 0x28ba18fc2db0545) (w 0xff421f874f01b2 0xc41b4843b0faa 0x2a6448143498ff2 0xd6627781e30ab6)))) (q (q (q (w 0x30041cb83f518ed 0x2c405b8a010d56 0x364561815f0ea6 0x174417b844c874b) (w 0x16c41ac81ed05ef 0x14c467a85210bfe 0x129c19b84c106e6 0x10a43c383a50fbe)) (q (w 0x10ec5ee874f0faa 0x17fc21f8bf505c6 0x16c41a484ef0d66 0x11c3f887770062) (w 0x24620f2c1e506d2 0xcde28b86e51026 0x1a744328c2f1595 0x149429185c70d62))) (q (q (w 0x9cc56189690bb6 0x6c3ff43498616 0x79621681e486b3 0x195c385875103e1) (w 0x1c0c3b283130606 0x1fc416d8bf502be 0x239c3a141f18a2e 0xc7c5fa815f0266)) (q (w 0x145c1ea81f1085e 0x1f543ff861307fa 0x11c423e846b08f6 0x2f743c387770992) (w 0x11c0f282970fbe 0x5441ac41f1889e 0x1f7c3f8843b0faa 0x7c43af83598f0e))))) (q (q (q (q (w 0x79414b8bdd1586 0x21844fe41f1808e 0x48c08e806101fa 0x1d4c20180ad0e86) (w 0x4dc28b877702be 0xc7e064831e874f 0x1d7c1d383c197ea 0x10fc1ac87d50e9e)) (q (w 0x7c400d87ff0876 0xa5c3ef80311586 0x2f743c3804703ca 0xdac66b8c7683e3) (w 0x9cc56183a51326 0x1d4c05b80b1015a 0x3640af8a010dda 0xfb42418aba86b3))) (q (q (w 0x11ac23d8cf511a2 0x280435584ff06b2 0x1d4c3af80b1016e 0x9cc0af801b1472) (w 0xb845fa87d501b2 0x13bc54686b30876 0x2f743c381f10ff2 0xc456185b1067a)) (q (w 0x79414b87df0fe2 0x62c34441f1808e 0x1a743228c2f144a 0x8b424189f10d7a) (w 0x1ffc409892b0dbe 0x6c31b863b0c7e 0x1fc456181b901e2 0x8b606c84870fbe)))) (q (q (q (w 0x1b7c1a4849513f5 0x59c0b188130d2a 0x158c31b863d0c7e 0xb8c3ff830b01e2) (w 0x2b0c3c3887317ea 0x79414b87df0fe2 0x1d3c06c8487008e 0x10ec3ea8031087e)) (q (w 0x13bc0f887b50b62 0xc04512834482cf 0x2f3434e8b81185e 0x183434a848308ae) (w 0x6c31d863d0ffe 0x59c0dc80f1045a 0x1f543a780d9090e 0xc4561843b087e))) (q (q (w 0x79414b87df0fe2 0x59e0f887b5008e 0x10fc3a780031151 0x60400d8bf50ffe) (w 0x1fe43ef8ac30372 0x2e5c6258bb48007 0x121c241836308ae 0x1ffc28b810b061e)) (q (w 0x2fd417187d504e6 0x10fc439843b0e9e 0x16c4001878709e6 0x1f7c3f880311586) (w 0x1ed402381e5052e 0xe0b387f903e2 0x2c12085c3110021 0x1e1c17a822d0192))))))) (q (q (q (q (q (q (w 0x59e00d87ff0e9e 0x15b4336836b0555 0x145c3b786330ad2 0x1ed42ff87f907fa) (w 0x24ac38784ff02ce 0x18ec409880f0c1a 0x2b45aa86370c6a 0x1f5400187f11586)) (q (w 0x1d3c3c380310876 0x1f7c00d87ff087e 0x59e02381e5052e 0x2c43c78b2d11c1) (w 0x1c0c3a983130606 0x2fd4139815f024e 0x145c0a8875f063e 0x1fc456185ff0ff2))) (q (q (w 0x266c453415181b2 0x5443da82f5045a 0x1e1c00d87ff02ce 0x79414b87df0062) (w 0x1f5400185bd008e 0x54621f874f0876 0x9c413f8c4304dd 0xfea0b3c7770536)) (q (w 0x1a5436f88cd08a6 0x2b45aa863d0c7e 0x181c3ce82a30ebe 0x121c5fa81670ff2) (w 0x1fc4561833d04be 0xc2de85bb008e 0x1d3c06c843b0faa 0x59e0a88031087e)))) (q (q (q (w 0x1d7c078845b0589 0x2a8455d4181863e 0x18ec1b5880f1256 0x120c0788a2f0c6a) (w 0x49c06c8ac3090e 0x1fc4264818117ea 0x1d3c0dc803101b2 0x1f541fe8151087e)) (q (w 0x17fc3fc85170876 0xc0b3883b0f6a 0x11c0f282970fbe 0x49e18587ba8007) (w 0x9e20a8c1751141 0x122400141678636 0x10fc21d87490303 0x7c633d8bd883cb))) (q (q (w 0x12a116c81d0ce9 0xdd2025c4a70a42 0x9ec158425f8876 0x6a137cac3055a) (w 0x2edc58e427989d6 0x2b0c18981c484f7 0x97a14bc28b038b 0x30c5fa42ab8912)) (q (w 0x2600483ae8187 0x243a162c5451191 0x7fc03842e1848a 0x21a2038c09b012a) (w 0x1062009c013001e 0x14438811b00ba 0xac46708aaa812b 0x1cf439c86850aa6))))) (q (q (q (q (w 0x79406c83210cea 0x258c39e411b8062 0x36419086750236 0x46e2e2803103ca) (w 0xd040b0c59502c1 0x1a143728813055a 0x1f1c39e87370d2e 0x3643e5811b0cea)) (q (w 0xc419085c503ca 0xab40b0826e8237 0x46c2a28b7e82c3 0x1e9c3bf80030642) (w 0x1f3c277803103ca 0xc4416241ff8876 0x3243458757173e 0x38442b8c3f0196))) (q (q (w 0xc2e280310f4e 0x2fd421d84ef05ba 0xc4451640e18b62 0xa7405680c90eae) (w 0xc19080e10b56 0x1e9c5fa81ff05ba 0x1f3c01881e501b2 0x2ccc42940e18876)) (q (w 0x17c416e801b0a5a 0x1f3c070878515f2 0xa070c43b17ea 0x91448b86911166) (w 0x2fd416e877f0036 0x384018843b0f4e 0x2f8c0ab88a083ff 0x1dfc00d8279048a)))) (q (q (q (w 0x7fc070803101b2 0x79421d87a717ea 0xe7c0d48cec858b 0x30fc06580bf134a) (w 0x2b461f42f598f6 0xc0611782511286 0xc0443f8857073d 0x323439f82f502e6)) (q (w 0xb1427980030642 0x1e9c5fa85b103fe 0xc40f2843b01b2 0x21ca0ffc0e10aca) (w 0x2fd42d884f30c0e 0x7fc07085650876 0xa8c0ab8be2858b 0x91408587570192))) (q (q (w 0x1e9c5fa82c50efe 0xc40f2843b01b2 0xa8e0ff878501c2 0x9140f2832b0061) (w 0x151408d8002858b 0x196c0e0818909be 0xb140ab82a10b56 0x32412285bf0b62)) (q (w 0xb743bf810b0eae 0x36407087a70546 0x7fc3c2803103ca 0x1eaa070cbf50876) (w 0x18b208dc4df111e 0x46c11284e30312 0xa9408c81370efe 0x2ac2d880d9000e)))))) (q (q (q (q (q (w 0xc7c0ab803103ca 0x32414e85ab04e2 0x4665fa80e105b6 0x1cfc08dc4010265) (w 0x1dfc3e38aa30a2e 0x46427984eb0b76 0x1e1405587cf000e 0x9fc18f81571562)) (q (w 0x38416d80c9053a 0x91c5f1411997ea 0x91c67c80f08267 0x145c473873f0802) (w 0x1dfc13c892f0f8e 0xb6c27984eb0b76 0x38405587cf000e 0xc40f280d917ea))) (q (q (w 0xc9422e8b6c83ff 0x203c0b085d7064e 0x18dc31a86e51026 0x3c428b85c51586) (w 0x55c45087c702b6 0xc406c87cb05b6 0xcf441581190eae 0x7fc574800303ca)) (q (w 0x38405587cf0b62 0x89426f415b97ea 0x3294042416189c6 0x2d5419285970166) (w 0xac41578b63091a 0x203c406863d0e2a 0x6fc32a865d0cbe 0x36456181610312)))) (q (q (q (w 0x1bac0784161891e 0x129c3e385170962 0x1cfc09d81610942 0x1f3c3e5815b0266) (w 0x1d5c0f280d90156 0x2ba419e882b0232 0x3840ff80030b62 0x9ea099c03117ea)) (q (w 0x2f4c2b98305140a 0x204c407870f0dde 0x18dc31a863b0dca 0x1cfc20080f1091e) (w 0x128451f882f07d2 0x3643e58ac30b56 0x13720adc5170b8a 0x18ec1bd870f1652))) (q (q (w 0x58620080f111ee 0x68c4c880cb130d 0x1cfc132887f18d2 0xb6c28b815b02c2) (w 0x36405587cf000e 0x4643ab803103ca 0xcf42d88ae91056 0x2fd407081ff0006)) (q (w 0x1f1a055c1330efe 0x4cc3bf80ab02a2 0x3840ff8bf505b6 0x38622a86448157) (w 0x2ae0c0843b0155 0x2fd455885bd13b5 0x3260648bf48233 0xa004c00f0011))))) (q (q (q (q (w 0x3e2a280310b96 0x2ac013c287004d 0x122a099c1e501d2 0x54605b888d1246) (w 0x18440adc36b0d61 0x17145918adc82c3 0x7fe05b87668347 0x1a143128297055d)) (q (w 0x17fc4b7422584e6 0x19cc3dd4279826e 0xec44242978bb2 0x35407888f70c6a) (w 0x1e3c38f86368077 0x2b0407883130606 0x2b0c0af8703024a 0x356139815101b2))) (q (q (w 0x1eb430082df13fd 0x2dd2151c0ab0616 0x1a1431f82af006e 0x1f0414b87310162) (w 0x77c3e587810546 0x9cc56184c90a16 0x2ac01880d90266 0x171c1ed41df83ca)) (q (w 0x2834377836b0b1e 0x18d443388130f5e 0x3c428b8ac30c6e 0x84c5ef42c581b2) (w 0x3b431a880f055e 0x9cc00080b11022 0x2d7c1f881f08003 0xe0c620803b14ee)))) (q (q (q (w 0xabc1098bd316ea 0x204c407880d172e 0x2b0c31b86350dca 0x9cc0a8851701b2) (w 0xc0c00080f101aa 0x3540ef82c50626 0x9cc26481510302 0x1c01881e501b2)) (q (w 0x18c2000c5170156 0x20743dd800f0626 0x3b431b863510ce 0xd41db864d0c1e) (w 0x6241098c6909be 0x16c42648b97055e 0x36405582731586 0x129c279803103ca))) (q (q (w 0x79401880d911e6 0xa5a007c1811a82 0x1f2c0ef82a3016e 0x2ac01885050a16) (w 0x3c69e403b83ca 0x1c0c08d410076 0x3dc051400f8002 0x1d4c0ae8449083e)) (q (w 0x1994334879f0c82 0x203c157818b1586 0x1f2a01dc27301b2 0x3561e380a38876) (w 0x5341f9860908c1 0x184430b86190d96 0x5742ed851d0162 0x2f1c2e48bd70f16)))))))) (q (q (q (q (q (q (w 0x37406a803b0606 0x1c3c36f882510f6 0x18fc4338813101e 0x3c431b86350c76) (w 0x2b0c2648001001e 0xc40f280d904e6 0x2caa000c0ab0aca 0x3284412400f8cc2)) (q (w 0xc5414b40d5816a 0x3de0568b7081bb 0x49206ec0b501b9 0x1ac422285dd038a) (w 0x335c21c861106fa 0x12c41b5858d0b26 0x1b1c37687310d72 0x7fc0af80b1044a))) (q (q (w 0x9cc56185170ece 0x6043c2412581b2 0x60998001029b 0x1762099c1330299) (w 0xea0a6c31318b2 0xee139882510f6 0xadc53c83bd1181 0x123424782111026)) (q (w 0x294c56f81a30cfa 0x36456187a70616 0xc3c0f241518b8a 0x12c1a941818062) (w 0x71411783ac8097 0x1d9c0ff83530162 0xabc18c804b0f8e 0x35461a8181172e)))) (q (q (q (w 0x17fc0eb85c10efe 0xa94264843b02a2 0x3640558273050e 0x28c0f280010062) (w 0x16c409980030912 0xc24480010d06 0xc427786828063 0x600184890002)) (q (w 0x1fba001c2dd17e9 0x171446b4031903e 0x2ae19082888097 0x262a099c51d1615) (w 0x546120851b02c6 0x2fd20b1c2db17e9 0x2dc07741818a22 0x71609b86268347))) (q (q (w 0x75e28d8c7f0961 0x275a0efc89703ed 0x2bfc1a38275041e 0x1a54146839108a2) (w 0x18dc31e886712b2 0x150c5fa41e58616 0x79422b895883ef 0xa045fa41ff8c6e)) (q (w 0x7960f280f2844b 0xa061a189130d19 0x231a144c55717e9 0x17e45ab42978a66) (w 0xade05a83908547 0x9844a881291179 0x5b45fa4129905e 0x98614d8bf482db))))) (q (q (q (q (w 0x2fd214dc29f17e9 0xa745fa429f9006 0xb161678bf4853b 0x332150c2a117e9) (w 0x3145fa40cd850e 0x2fe05f8bf4818b 0x2fd2065c0cb17e9 0xb645fa42998532)) (q (w 0x5ce0b98bf4859f 0x2fd2165c2cb17e9 0x9f45fa42cd859a 0x9fe13f8bf484fb) (w 0x2fd20bac17517e9 0x5f45fa417982f2 0xb6614382e882fb 0x5fa16dc28705c9))) (q (q (w 0x24345fa417f850e 0xb964998bf485bb 0x2fd2174c86f17e9 0x88c5fa42f58ba6) (w 0xc064d28bf48447 0x2fd218fc3cd17e9 0x26545fa432b93d2 0xd261e58bf48683)) (q (w 0x2fd21acc9e517e9 0x297c5fa43639426 0xdf64e58bf486eb 0x2fd21d2cae917e9) (w 0x276c5fa43a795ce 0xebe5c88bf4875b 0x2fd21e5c7f317e9 0xcb45fa43cd88e6)))) (q (q (q (w 0xf3e1e78bf4865b 0x2fd21eacab717e9 0x2c7c5fa43db9562 0x41e0838bf487d3) (w 0x2fd21fdcadb17e9 0x13845fa440392c2 0xb8e14382e28817 0x2fd2208c2871679)) (q (w 0x215c5fa44179376 0x2e0058bf4884f 0x14fa216c4db17e9 0x12045fa4449850e) (w 0x114626b8bf48897 0x146215dc2bb17e9 0x11e45fa4287850e 0x11864528bf488a7))) (q (q (w 0x2fd2234c8a117e9 0x53c5fa416f82de 0x11ce49a8bf4829f 0x4a23cc1590525) (w 0x267a235c46b08f6 0x3222240c4f51842 0x1cc1a24485816e 0x204c0ec4073811a)) (q (w 0x4e423a408d90ce 0x17b4505827a83b3 0x1922177c2ef091a 0x1d9419b89f3003e) (w 0xa6a19bc5171026 0x16941a444a98b42 0x12b6064847d17b6 0x186a018c0311745)))))) (q (q (q (q (w 0x108400444b5827e 0x5e426340098846 0x64464544d78a62 0x25cc15e41918312) (w 0x2bc07944db885a 0x138649e82b98572 0x13ae0798ab911b1 0x319468d43f387e6)) (q (w 0x43400c829289df 0x296a00cc64310ce 0x1cc433d447b88f6 0x13ce2e28625105a) (w 0x90414581f90ad5 0x5e417241f9860e 0x88e162822303da 0x2fb2282c4131905))) (q (q (w 0x77a106c9f5041a 0x25da0efc3d70616 0x1f8c1c0849f07da 0x11bc21e80d9004e) (w 0x143e09f843b0bf6 0x2e1c0918d131015 0x2b43a3885d0e42 0x11bc21d813f0a1e)) (q (w 0x143e21e86e10bf6 0x6c424883319bd 0x179c29b85cf0876 0x1c19e84931332) (w 0x87e2fd846f043e 0x14464b3863501dd 0x87c00985cd0bcd 0x87e2fd846f0a1e)))) (q (w 0x6a287c3e119e5 0x4fc1e789990a72 0x2a228cc5fb043e 0x146441783530f8a) (w 0x179c2e683ad000e 0x4fc1e785fb08de 0xa9843e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,136901614182452),(3,163),(4,14161658060),(5,127008962437172),(6,881451091072472774498098520085),(7,262473514794756239832709087236),(8,4169256927622238248982),(9,14631420108),(10,139103321989303),(12,126032730542820661523546117),(13,16980410536),(14,180324604747781),(16,515044718053547161499015979150),(19,1139537709518725145),(24,38388006967746293205024828),(25,59243416400319521383055493),(27,153934245339143),(28,886453927976544622506294968343),(29,8377397775155182513279359290515481),(33,4989982851225372839189438702731408),(35,1351806),(37,4686036004053637832752),(42,92369178460297),(43,1071984270166769830),(47,8707854109071897665669),(51,7121271969352196030513),(56,515044717463179285298995593348),(57,792363838002010858235309195281),(66,65804250032558405567460275649184743465),(70,126035128867268016761905172),(74,4868323061667661521313334088073349),(76,7674638256168252833927),(80,38388006967746290789048373),(81,16710983776),(84,1139542662221144119),(85,4686035980413466746902),(93,43985162936340),(94,10537312390),(95,10000425012),(96,8301967175058919096456),(97,10268876852),(98,86321663090740),(100,10537312308),(101,10000310324),(102,5756068780064155664437),(104,1396149973036507155),(106,4611924736697375596566),(109,421967749342159461738577318738276605116420),(110,37783433354930146722947097),(111,8707908163813708087502),(112,20771337599837721755952508793843449885),(113,11806479192864413949969),(114,990879889489010822),(123,124809335308309),(131,51512270585850958307763853447292944406),(133,37783101119874337782046742),(136,10367484533577781297172),(140,139104932306996),(141,508966134272524305),(144,1013430872974721164),(146,309519165886913819427882737689),(147,11363757335096324431892),(148,544756488549490770724594622609),(151,855770251199127694),(153,172884213875453066930966378404622432133164),(164,10773348923201055662084),(165,8117351107838344331409),(166,114859316620756203868667949),(167,9335137989766461972532),(168,34156213151735781605679149),(169,77380144862470413355810976),(170,180326148710470),(173,119687567306504960343580738),(176,2150185509078721655943252760641540),(177,136902151184436),(178,13134568224772871004165),(179,562985691509088278),(180,10773132750418941878276),(181,547227834528895546174341185669),(182,95119098552372),(183,11007057972),(185,92919806599220),(186,125905424130100),(188,125905692565556),(189,8707894651363544899717),(190,125905155432500),(191,774711505958502453),(192,101167016222772),(193,1026915284316102788),(194,7637744768020833730696),(195,122113314269304002955452476),(200,74962182511230063470780455),(203,463901001544572935),(204,10846928735012546469894),(205,1459221259950268420),(206,120957017759891),(209,1261037034399776773),(215,596759038545247553771170816135),(217,819750800968704134),(218,1035923583082487942),(219,1035927981531652233),(222,11363757328497979400217),(226,120409476538516),(227,123709756571796),(228,16710901784),(229,18790932505),(235,111234309995293603084910637),(236,1153054010859167901),(238,122113314269304002955452469),(239,940931148534558573385067536437),(240,38085074311363111413989420),(242,2535563673064042631638959454887956),(244,2287643989510520619030),(245,14020088508101261893661),(246,102266259734690),(248,4237311749177297981555786200275051154778791982),(251,1121500773102043188),(252,911216960371609801127262306349),(255,5699666615676053919609188736475156),(259,138554371768461),(262,115465624213971494951591983),(266,1477358805372682244),(268,1612345296145604655),(269,990898031430893708),(270,77380587498735597457260704),(271,1139534413735321653),(272,1035897187219087385),(273,616568496951472232499860652084),(274,12013690932),(275,74357793388417197140459718),(276,4169256927622238248980),(278,15237582629114357489719),(284,4612235513111626752041),(285,940923894979775973805953097745),(287,1441220604597739537),(293,262462633281657466569179332624),(294,277330607695589446404865884176),(299,16711942168),(303,16710893592),(304,101167016476724),(310,21542150166),(311,767554863178799545422083964932),(316,9187564022332774432925),(317,484580037223544979833145699940831389499438),(318,12282388532),(319,12550823988),(320,2582836938384003751958),(322,8523265057949247488175),(323,702645114753835061),(324,136901479669812),(330,9445818456959310078097),(331,139104395993293),(332,101715899752500),(333,828760198978109492),(334,101167016345652),(335,9076653869361651695668),(336,97867541938228),(337,1139543211641413805),(341,16711147544),(345,31132422692011236290584601),(346,16107962480),(347,96725429056282854917644313),(348,1788082988123398169),(349,1031422182813761588),(350,855785096552431766),(354,136901614297140),(356,32038895686787773938122796),(357,101717107875892),(358,101717107744820),(359,106115288604724),(363,101166076821556),(364,9150449853404493840437),(365,9150418326557834805301),(366,101167352021044),(368,11806479219254303727645),(369,139103724306485),(370,136901479923764),(372,101167351889972),(375,32521868219000249801659891722364239602258874318870),(378,1153058409375260724),(379,9076816018741862744251),(384,124806919127092),(391,20871307289),(399,77380587620358628872486964),(404,72845898068465885713244308),(405,9076667383459068690484),(406,125906363686964),(407,869299743725289634),(408,58337201673477412225163406),(411,567611759503734255397161606097245829398557),(415,108505778346419773397311553),(416,106115154346036),(420,8412706204989036666932),(428,869295345208918068),(429,16644251744),(430,6752283039184582787217),(431,138554573168781),(432,869295895434543239),(433,9445872497402301284404),(434,950348591616016516),(435,1914085370526769190),(440,13503584177088541343790),(442,101167016419380),(444,125358017388676),(446,1121500773101920308),(447,1612350795918622799),(450,32040334654432609967423492),(451,56628540022791),(453,15436726471),(454,16912449633),(455,269902968640626434001976442908),(456,11807303351597028188180),(461,15053020595190753755202),(463,9798992004),(465,123155772334108),(466,9445854497302006734900),(467,136905774759988),(468,180326819823684),(469,567044850418962585529831628948),(470,140754468184116),(471,990907379896852532),(475,767611684168060962188527058950),(477,13577312605486631723077),(479,15827815377532200001548),(480,1121502421094473780),(483,202326246514785),(485,135802035404852),(486,8265010621120264978484),(487,9335065917327406268468),(490,9335174025162362724404),(493,139100570230836),(494,124833692506833000094687257),(497,950360688727080999),(498,292768063391318033),(499,136354543149262),(500,9335097462319832473652),(505,7140101464690489106736087275315225),(509,1062975421308510260),(513,1261109063014842393),(514,2271892347914856037619194541916176),(517,1044961019980455988),(520,5756068781163868618805),(523,1121502422369468468),(530,1040435979809603719),(531,12349235252),(534,8449478085502699847732),(547,311998672964313385238614188054),(548,14020390255875379257397),(549,70126147164336837134172212),(552,8449626711987856973876),(553,1031425481684066356),(560,609124836751513567388557918260),(561,16644841496),(562,4462645154196358473610754666889352),(563,1126023616599310493),(564,1044961019980709940),(565,14832746653),(569,1085494519158644788),(570,9445818456958303469725),(571,122113314269300151913152556),(572,11363464594522804396052),(573,923325895078477969),(575,122113314269300151913193513),(576,9445872513350387933380),(578,11363433067675876794373),(581,11363649242107861958661),(594,70126146921143557438939268),(596,1112490274037334068),(598,9335133490562666307636),(601,270246217768968212),(602,1085491218207932578),(603,990898031430869125),(604,1013423728363749521),(606,37782916652445147639242774),(615,13208377720165357772847),(616,463909248217432089),(618,38388006967746293205090369),(619,8892375604548789968948),(620,12282208403),(621,69218124440399974285623348),(624,1896233700610514969),(626,13134545706772720951337),(629,1842126183652040729),(631,9150607482141304873092),(633,51344007512731205387563685068057051189),(639,22012502095),(642,1153054010859290769),(643,3948067158065498464297),(644,567659611894114294978831787170373013356594),(646,21542395929),(647,9076843046387410673871),(648,4058747605462305390612),(649,138555311210682),(660,7674566190327542120583),(661,307042076661112988414421516332),(670,1121502422369714326),(672,1135039063399170220),(677,309519165997544756919495245870),(681,3449175),(688,131957436039342),(691,42540285934636425535326248180150239394),(695,15680241429891399680048),(699,193522435891277),(700,562979093835128857),(703,9076883578784258318534),(706,1126035161940942995),(716,1896082519909613618),(732,986392782737481870),(741,1720444884026351671),(757,16779010205),(773,99135606872502593243889668),(774,3481897),(775,14499438108649850052614),(776,1787965337157812228),(778,1751958533056086060),(779,1823994134176776196),(780,1842008532686258180),(782,153935184896025),(783,93095405623582556569378866),(784,9445818439364708155549),(785,3514653),(786,3547445),(787,120407261946004),(788,3318031),(791,3547409),(793,13577366650331427348521),(798,3514649),(799,3547417),(800,3318043),(801,3416349),(802,262470492037476332793191841836),(807,3252519),(809,8892371100950639263949),(812,1261128856037261337),(815,3547433),(816,14352044320389790793794),(817,3568500366793346693032449944603238202729480198),(818,1783483730447679532),(819,12876304794493026664514),(820,1819512527466643500),(821,1842030525603495980),(824,14020088513050473963612),(825,3121461),(826,14093884496544365289527),(828,2150190453584585897409895756611588),(829,14020088513050473570349),(831,3137847),(832,15237582624166085443646),(833,136905304703072),(834,3547447),(843,3547457),(844,3252549),(846,14942340130748496445506),(850,1481746407194722384),(851,27917492246),(852,197369921060881),(854,8523251547150365327510),(855,15385147562957692182545),(856,14610298737421724516418),(858,887298197571117190),(859,4685968447310448222230),(860,13134568224770857803817),(863,9335137989766461898914),(864,3449161),(866,3514711),(872,8892344074404401520797),(877,3514721),(878,136354073264332),(882,3416421),(883,3449189),(884,38387564223370526038982704),(887,14020088513050473963580),(889,38387896273771052065546287),(890,3481959),(893,170428463505427),(894,66498041319243261519470732),(896,1333122117302255623),(903,3481969),(907,124826092322162295106363431),(912,140754468831389),(913,9445602261634724937873),(915,1441187618913329169),(916,2029367048981818032148),(921,1724940787072729168),(922,38388006967746290789105712),(930,1843224),(937,247727118979637268),(938,2398355975300804952081),(941,270245117116489748),(944,15435874401),(945,1376296),(949,10469777436),(950,463926290513469478),(954,9076667380160534036646),(956,29139474259987),(957,279807698323495988993156718633),(958,34155733387751285439406105),(962,138555176222816),(964,1121528813735911607),(965,2213857015963387609108),(966,83018497179673),(970,7464738912279247243005853398540305),(980,125908712800453),(983,15385147566807593812028),(988,131957436039359),(989,1387141674270367764),(991,136349240836228),(1005,136902083346496),(1008,1261038135790510105),(1014,8377090783557078043459013709717574),(1015,14020097521898996146236),(1019,292766964349345814),(1024,53175367506875337320618076055888175129),(1027,557135586046667262227242877063),(1030,3383639),(1031,3383607),(1032,2287643992258225815572),(1033,3416445),(1034,563012082338471996),(1036,945894393560868001294238335014),(1037,1396149973036736534),(1038,3383679),(1040,3121521),(1041,37783433377478385121067088),(1042,11363757328498918924313),(1043,3800322042298951213078),(1044,4611978781542641246228),(1045,1157562001754161216),(1047,106115691282594),(1048,1612349146651205702),(1049,136350247157824),(1050,3121473),(1051,1157562001888608320),(1052,53332488618054),(1054,9261373514976482222246),(1055,2287666511357753368596),(1056,2629941),(1057,562980193548083225),(1058,38388006967746293205008422),(1059,2398355982998929981462),(1062,122113314206249757130080309),(1063,38388006967750141495722032),(1064,314474552821401600472438513710),(1066,20771337592410081520240228793716146205),(1068,4686035995257544867895),(1069,1117016417277452433),(1070,9445872497404448841876),(1071,13135468944695324999685),(1072,869296994543485073),(1073,8892344074404401520668),(1075,3416373),(1077,869295894964731967),(1083,140754468700269),(1084,3383655),(1088,2941209),(1089,2398355985748178935833),(1091,4612235513113841639501),(1092,1391681012522254396),(1093,1445688469291941908),(1094,153935184863237),(1096,4686035995257544884284),(1097,2531625),(1098,2629929),(1099,208915598630972),(1103,76171182117838041390874820),(1105,3449129),(1108,16711139424),(1110,14020097521898996146268),(1112,8117346603139205382289),(1113,1441221704109449264),(1114,1396149973036736550),(1115,14942159953224739758086),(1116,9224412492627606724791),(1117,3121495),(1119,227056064020502),(1120,1711437685778513980),(1121,4612172460519632535612),(1122,77380440019358599888519328),(1125,2398355985748044693524),(1126,193521630584924),(1127,8560320695475333529748),(1129,8560320695473185915013),(1130,4612235516959917588540),(1132,15089733919008555704326),(1134,4169270419178391765009),(1137,114852565098909483380736049),(1140,27649056790),(1141,3514697),(1142,1121502422369714199),(1143,927850937397280910),(1147,43985162936342),(1148,1044961022799282309),(1149,1153027619828400285),(1150,37783470270965980770877486),(1151,1153027619828392103),(1152,123615100264526885496700934),(1153,633901471333153050184327233708),(1154,1022627332297936452745198632966),(1155,55314776489015142755049622),(1156,153941761531924),(1157,508966136084504593),(1159,1441220604597764125),(1160,373895977639693182055819526169),(1161,1860025133172187158),(1162,180327491051590),(1165,508945242477740049),(1168,1157562001888608368),(1170,138555176247420),(1171,16913473660),(1172,314470321470415540720478142508),(1173,3481929),(1174,2695449),(1180,2695441),(1181,9076870068535266394318),(1182,3449113),(1183,292768064666279956),(1185,2398355979149095649300),(1186,12885696576),(1187,13826056326),(1189,4169279426377646506001),(1190,15101067328),(1191,572019281995890710),(1194,3726481021160122425364),(1196,15385147558008749203476),(1197,13023964316573926596628),(1198,508960088904638486),(1199,563012082338414621),(1202,216195324652494868),(1203,1860047126156328982),(1204,14020088505352482988085),(1205,180327490830353),(1206,8892267488468502978696),(1209,106115288719412),(1210,100615448477828),(1211,360326454774513684),(1213,1837538474271154242),(1214,1441214007528095785),(1215,950363987329343654),(1216,1612358493171146850),(1217,3023129),(1218,5679337152260212272467214726275078),(1220,197369115754501),(1221,34156213174254881670037540),(1222,990894733097410693),(1223,106115690905654),(1228,140754468831457),(1232,9076843046387410083975),(1233,38388006967749041380261936),(1235,180327490813969),(1236,1585335795895246877),(1238,196819964190758),(1239,106115154288692),(1241,24763826246),(1242,572019281995628561),(1243,1612349146651205670),(1246,13577375657532561612848),(1247,9076626847213796245567),(1248,828762948495474838),(1249,8117310574342186369157),(1250,196819494412326),(1251,4612194980714175078429),(1252,77379554359465331444252834),(1254,14056981996249889415216),(1255,1720444885033402430),(1256,1130533264211607716),(1257,1441214007528095761),(1258,16711598134),(1260,855771900198133895),(1263,14094708658021262041135),(1265,216195324652494870),(1269,115461875015701),(1270,1153027619291398207),(1282,1396146124343336982),(1287,1603336998922854436),(1288,140754468700339),(1290,1441221708136063035),(1294,1771072098453726347284),(1295,216195324518277140),(1296,8892262985418631422092),(1297,23689633814),(1298,14905446628855839596585),(1301,162738928427044),(1302,2398355985746165415956),(1303,43985028718614),(1304,180326685523973),(1306,819724408326529049),(1309,279253416017076246),(1310,1153054008711561361),(1312,23958069268),(1313,2398355975300804935697),(1315,22013321319),(1317,140754468946077),(1319,1085473625552068770),(1320,9335174030110970650808),(1323,34897455101275552221723189660698893114725278105644),(1326,7674638264415596716172),(1328,6493974569610130817159),(1331,1013425378033901716),(1332,1603350193599430733),(1333,130307430326404),(1334,7424248318089935559899494610419758),(1335,11437445232199360462895),(1336,1860047126155960327),(1338,7674638256168252850309),(1339,188024743313430),(1340,14020088513050138124341),(1341,8276134280546359805232178841370690),(1342,279808000370424893023302664236),(1343,38388006967749042118557776),(1344,9335178533710866424028),(1345,9445872513900143747292),(1347,120960977502356),(1351,1085497268072390820),(1355,15385147558008749203492),(1358,16711139352),(1359,196819964190803),(1362,56628540153881),(1363,7121298998648018059409),(1364,1603340847884836900),(1365,1540276157235519513),(1367,4612194980714980483113),(1369,16710893635),(1374,14943123743886230626327),(1375,932349588215693462),(1377,67),(1378,20771337599841348607198328976205774877),(1382,1441187619047546897),(1384,9335137996365948010660),(1385,34156213174253781957345348),(1386,1153045213624926365),(1387,8302025731200729170068),(1391,11437553318590417379353),(1392,1657386792661819409),(1393,2695489),(1394,13577312605486631624745),(1397,1117020816129425449),(1400,1139543212245655772),(1401,9335174032860353724600),(1407,1441220604597878837),(1408,66498483964537087903039633),(1409,131957436039345),(1412,1837528577592639554),(1413,2576128490155799620174094440783916),(1416,886453927976544622506294968326),(1418,1139543212715376833),(1424,4686022490505305563183),(1434,138003474841748),(1435,508945242477723665),(1436,16980336797),(1437,9335137996365679403184),(1441,15033958464),(1445,188023400767507),(1449,196819964190821),(1450,153935319080980),(1453,38085074459999492914118722),(1454,188023401234454),(1458,2031713),(1459,15033639008),(1460,571992890495377433),(1462,38387305824817962178428972),(1463,123157517164598),(1464,124809335308436),(1467,1387141674538803220),(1468,279807395833728110513388732462),(1469,262460819745340580137078677510),(1471,8781695141197050732569),(1474,633900262407274882162256085149),(1475,8744747577974843482260),(1476,262472305979671133941301526556),(1478,1657386792662171727),(1481,124807321968794),(1483,1396149973036736537),(1484,123158188253248),(1486,1333121018596032553),(1487,9076870068535266394247),(1488,1265571975343423510),(1489,14093884498193834369086),(1490,2576175537620723238057645366001710),(1491,115464222261428487545389103),(1492,1062977070778040357),(1493,103374594873658707395420182),(1495,1835161),(1497,115457101795693092269465647),(1500,2150190453584401461496005454520324),(1501,72845455396146612939227281),(1503,292766964349345812),(1504,11363649245956354228265),(1507,1387177408666705956),(1508,487301963791058876397327453678848872620036),(1509,2150098845719447346883892655210500),(1510,1333121019401314345),(1511,1720444884026400827),(1514,1842008533156159492),(1515,1711436585125765173),(1519,262474118076930293647676858374),(1520,14905541226988472623148),(1521,216195324518277142),(1523,886420685468218481171663208511),(1525,8117454689530262225029),(1527,14020088496555651866684),(1532,202317723459632),(1533,1012738319093416726301094592516),(1535,89471357796394751702106118),(1536,22012264455),(1537,1441221704109383721),(1539,100615448461438),(1541,13577312604387119996945),(1542,16644243553),(1543,14905446623357811671084),(1544,14905446628856040955950),(1547,14610330271413866733609),(1550,1711436585126035507),(1554,122113314206249757130063927),(1557,855785096552431751),(1558,13577312604387119996969),(1559,14905446628856175190060),(1560,2150173129678328833665704181293100),(1562,106113677393948),(1564,1008906931979452512),(1566,1441187617906696221),(1571,105015642783906),(1573,11363649248705133297709),(1574,66497340320450462621081748),(1578,14093884496544566591535),(1579,1860056472676524094),(1581,72846082535910472508784797),(1582,53171412006152339592386521244270780445),(1583,13577375657532561162287),(1585,77380144655278989355794592),(1586,136351724003460),(1589,1044961022799651021),(1590,15033876534),(1592,1116984526607818884),(1593,9445872502353861918882),(1596,22012551236),(1598,115465993148859566883962927),(1600,2150098845719558013830938960642052),(1602,2150098845719558013830939430526982),(1603,14093884496541143916583),(1606,4169256928720676110353),(1607,15436873830),(1608,15237506057472647356471),(1609,1044962114592628775),(1611,1612358493171146853),(1612,10884840047670129270790),(1615,1112516666678870180),(1616,169876224393236),(1620,1333127614860394513),(1623,1040432131183337622),(1630,837764099563724943),(1632,16644833407),(1634,74961001793504165493973142),(1639,76473450488728050145239202),(1640,572019281995767825),(1654,74357793388417197140197542),(1659,9445872508950931685538),(1668,990879889489010821),(1671,1116978473857425461),(1672,1153045214430625949),(1673,9445746396615620690065),(1674,28253036566),(1675,15089945617330784911409),(1677,1022421581367271574),(1680,74355690216365974753656982),(1684,16711352344),(1689,136901412257846),(1694,136904499298400),(1698,1139536614974398628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728679 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c0548af10035 0x6e237821f027e 0x28b401a8a051901 0xebc05687bf1286) (w 0x7c1b4836302de 0x165425884af02ae 0x169456180d1055a 0xeb43ae87eb0bce)) (q (w 0xdc4ef8c848153 0x20741a188b316aa 0x1bb437186970c7e 0x36419082b11586) (w 0x1d74190830f0152 0x1fac3d887dd0ffa 0x266428a83ad01b2 0x1d1421d801b08de))) (q (q (w 0x29ec18782ee806f 0x1b94247848d16f2 0x345433586a70e1a 0x22cc18682ff046e) (w 0xc8406c8ac30686 0x4f4256875d0a1a 0x3641908c8d0e82 0x1ec43ee87fd0fea)) (q (w 0x17cc21e874d0fd6 0xde00d80370bee 0x2a6190891311d1 0x34606c83810ffa) (w 0x10f4171874d0fc6 0x6c4a680370876 0xaa420f8b5c806f 0x1ada06dcac301b6)))) (q (q (q (w 0x22d210fc0d90a8e 0xc9c407881d190e 0x223430b847e8553 0x14402787be85df) (w 0x91404982ff8ec6 0x10141ca430d845e 0x21e440e8818861f 0xcb43b143af8a8e)) (q (w 0xf3e05b875a865b 0x18fc32f870105dd 0x1b041cb441f8d2e 0x12be39985ee895b) (w 0xdf61be897503ed 0x1d8a258c4011815 0x5d43b141db83b6 0x14660c5884682eb))) (q (q (w 0x1f2439f82471369 0x2eba290c7cf0faa 0x1e243e34531887a 0x14fe30087d48a67) (w 0x137c1bd81891755 0x159a2a1c0d909ba 0x1afc667832f050a 0x32409142858546)) (q (w 0x15561da8b888547 0x1f9a2abc47d10b9 0x3a401345638002 0x11262858448804f) (w 0x1202285c39d0ca5 0x4f468944818be2 0x15b62ff88c48acf 0x6ba230c27d08c1))))) (q (q (q (q (w 0x154437941af8ab6 0x112e003844a8aeb 0x5aa072c13501c9 0x1fc403416b80ba) (w 0x836108820c80ff 0x62046c30b0119 0x4ec23240198172 0x10e19c80428173)) (q (w 0x1d8a09dc5c5174d 0x96c3b1421189f6 0x97612e876284b7 0x1d8a0b6c16d0ec5) (w 0x9943b1424f849e 0x99e133876284cb 0x1d8a232c4f90ec5 0x13b43b144f789ee))) (q (q (w 0x13c6278876289db 0x1d8a16ac2d50ec5 0xb443b142df85be 0xb3e167876285a3) (w 0x1d8a134c2690ec5 0x9443b1425384a6 0x7360e6876284a3 0x1d8a028c0510ec5)) (q (w 0x5cc3b1404f809e 0xb2e165876282e7 0x1d8a0e7c1cf0ec5 0x6843b1419f833e) (w 0x6a60d487628343 0x1d8a0d3c1a70ec5 0x5dc3b1417182e2 0x6960d2876282ef)))) (q (q (q (w 0x1d8a001c0030ec5 0x7443b141d383a6 0x7560ea876283a3 0x6d20d9c1b90365) (w 0x6e40c141b58372 0x5fe0dc817e8307 0xb9a02ac1b900a9 0x6e428142e78372)) (q (w 0x13ee0dc850089f3 0x14a27ec1b909f9 0x6e416c40538372 0x6e60dc82da85b3) (w 0x1e520ffc30b03fd 0x10b419542db8aca 0x10b60ba84c28657 0x12fc261820502fd))) (q (q (w 0x14060d384e2897f 0x140e54b89eb0525 0x176422785910c3d 0x55c26285150bbe) (w 0x1402281c8130a06 0xb4415e45018b6a 0x99c16883548af7 0x84416f85c086ab)) (q (w 0x149c461457d8bfe 0x74a2c7c3f508ae 0x6242c18903040a 0x81c2c342058a8a) (w 0x16462118a66840f 0x103c1cf80c70129 0x24c060809d00ee 0x326401c409388e2)))))) (q (q (q (q (q (w 0x16140d2839e8073 0xb542d98d1b057a 0x1d7405a878a8183 0x4ba2c9c30b0e9a) (w 0x153c418412f80f6 0x251c02486ac8a9f 0x126280832f05a2 0x2b43a688290f61)) (q (w 0x180c27b858a8b4b 0x26043fe45af84ce 0xd5c16887a08b63 0xa3c3ae8273022e) (w 0x1be431280ad037a 0x1d342f187fb0b62 0x13ba08bc4a10b46 0x273c58587a105a2))) (q (q (w 0x204c39d882f0cf6 0x123c24686f10dea 0x1ff42e289810a8e 0x1dcc3f585fb0ff6) (w 0xa3e25087e30f7a 0x23ac277c96b0e81 0x16c408b86f704ca 0x2dc40bb8171051e)) (q (w 0xe7406f84c70942 0xe0421e83a10762 0x1fd423683730fc6 0x10ec1e883c50b5e) (w 0x16c435487408b6f 0x45c250838104ca 0x11b41b9843d16e2 0xf441e285af0fea)))) (q (q (q (w 0x5c44e441178876 0x45c26281cf039a 0xf441b987e30ee6 0xd3208bc5b70876) (w 0x73c0e68171105e 0x12742db8773098a 0x10ec08b837307a2 0x16de2008740839f)) (q (w 0xa3c475806509dd 0x2dc44c080290dee 0x45c3fe81cf0942 0xdcc3f183810762) (w 0xf142d787f508da 0x346a08bc43b07a2 0x3643d082d1066a 0x10443a0840112ee))) (q (q (w 0x2b43a6806b00ca 0x51c24f41cf8052 0x16c437b88eb09de 0x2dc401481cf051e) (w 0x45c0ab84c50942 0xf441e285af0fea 0x1f8c1c0843d0762 0x45e21d846d06e6)) (q (w 0x2943b9882f0259 0x108c21980a5814e 0x144027853b073e 0x994207809d07a6) (w 0x10ec2368373028e 0x123410681f0839f 0x1ff42e289b5091e 0xec428a85370ff6))))) (q (q (q (q (w 0x1e820f8c7bd0fd6 0x33c06c81890af6 0xe042a3894f09a6 0x83641787fd0fc6) (w 0xa3e43c84010ee6 0x5c426284a10b61 0x1a8443c828f0a76 0x1d043f1838109de)) (q (w 0x103429785ae851f 0xb3c18084c4878b 0x11b41e9811702ea 0x216c147411786e6) (w 0x10f43a683a1022e 0x10ec1e287f506e6 0x1a8443c820c822f 0x1dcc3a084ef0802))) (q (q (w 0x14ec0e787e30702 0x1fd408b853706be 0x10ec21e874d078a 0x136c03b81b4822f) (w 0x114c63289c10262 0x1e843b9827d12e6 0x1f8c21e874d154a 0xe7a0e7c1470876)) (q (w 0x262052c147014a 0x294143820d8dfa 0x51c3b984bf16e2 0x9401188ce814b) (w 0x15ac41085d88047 0x1d742a385c5062a 0x27405c822f0ffa 0x51c0e780a50046)))) (q (q (q (w 0x1dcc19780150ff6 0x10f43a68aa50f42 0x1182011c43b0fc6 0x55c0c481f1193e) (w 0x21e440e8ca90382 0x1a8c350865f1026 0x1d0427782470d56 0x14ec3fa84fb0046)) (q (w 0x145429783c306be 0x1e8400a83810ee6 0x10f43a68117154a 0x10ec23683730fc6) (w 0x197c0ab8ca88047 0x13bc27d86ab098e 0x1b2012c7410aca 0xae015817f135e))) (q (q (w 0x51408a8b9318c5 0x13145b8802900da 0xae301832f0056 0x128430e88810999) (w 0x1d7426283410a8a 0x98c03582030b0e 0x103430183d30056 0xe043b980250fea)) (q (w 0x1d3408b8aa50f42 0x11b41b987e3087a 0xd4a015c0230876 0x131c27d860304d6) (w 0x73a035c1470876 0x194197806b02fe 0xac207805f07a6 0x45c55287a10046))))))) (q (q (q (q (q (q (w 0x1d3423683730ee6 0x8e21d87e3087a 0x91406f80f7143d 0xe841ce87f509f6) (w 0xf5c187402b86e6 0x1ae089839508aa 0x1fec321892b0622 0x3cc14b86370c76)) (q (w 0x1fac24983b1015a 0x1b62b283810f7a 0x18ec321892b00d5 0x1ae1c080f30c6e) (w 0x6fc06781891a41 0x1aac31f865f01e2 0x2bc30c869f042a 0xd4188806b0166))) (q (q (w 0x167c21183650ff6 0x1b459a84331502 0x5fc13e802b0aca 0x12ac24983b102ae) (w 0xe043de87730fd6 0x2a943d080230f62 0xdcc3f1843d0e9a 0x1aa015c43b08da)) (q (w 0x159405687fb0622 0x274427d8b711502 0x1d7401584c7098a 0xf4c02c806300ca) (w 0x1fac24983b100be 0x11b41b987e30f7a 0x10f43a680230f62 0xae20780890876)))) (q (q (q (w 0x70c0c9801f0c15 0x154c4518b4b0382 0x1ff202fcc790702 0x1ae3fa87e3137a) (w 0x1aa02fc6c100bd 0x1fd4122805f0e1a 0x12ac01585150a5e 0x1d3401187b10f7a)) (q (w 0xae21d87e3087a 0xe0401285150961 0x963a087b10fc6 0x16441cf803500e9) (w 0x19a406480690c52 0x38c11f830b0eba 0xbb410b82970ff6 0x90c3f58727068a))) (q (q (w 0x164045808f07b2 0x1fd4206852f07a6 0x1a44315870d004a 0xac3a0824300be) (w 0x10f43a687bd0956 0x1ec423683730fc6 0x1fea012c43b0046 0x55c0ba8a810b4a)) (q (w 0x37c26385a316e2 0xe841ce852f09ee 0x10ec2368373087a 0x2612015c0250046) (w 0x35c120823705e6 0x3b408683470686 0x18f4311868f0eba 0x1d0433b886700c6))))) (q (q (q (q (w 0x1ef43f58b370526 0x1a602c83810e9a 0x1d042778ae313a5 0x1a405a875d00c6) (w 0x1d340ab81750616 0x2d5401c40698702 0x1a4443c893d01da 0xb0201cc3810d1a)) (q (w 0x33c06c87a10596 0x238a035c5ab0b3a 0x204c406896714ee 0x1ac07686370c6a) (w 0xe41a383430632 0x1ef405f839f006a 0xc4405684a10702 0x4ac17d8cbc8073))) (q (q (w 0x29c3d0813d188e 0xe406684110966 0x18c032875d0622 0x2b40148b370e82) (w 0x13144e885ab16e2 0x10f43a6877300d2 0x943d887e30702 0x11b41b9802b0fea)) (q (w 0xa621d87fb0046 0x33c34b862f00e5 0x13bc12488f70d56 0xfb424d885b0e82) (w 0x18dc321810e8073 0x2cc09680f501e6 0x19409e875d188e 0x2f54668874100c6)))) (q (q (q (w 0xe6c02c8773019e 0x1ef43f5848f091a 0xcb2032c74d0762 0x1944b3868d03ba) (w 0x1a7433086c908be 0x151c247848d0f42 0xa42ea87fd043e 0x1fac24983b107a6)) (q (w 0x1fd401c80250f7a 0xe0401187b10056 0xdcc21e874d0fc6 0xa61d0843b08da) (w 0xcb201cca1516d9 0x1e840f082f1104a 0x90411b803907ba 0x1894360890f0686))) (q (q (w 0x1cc4392872b0d2e 0x1d7418887bd0fd6 0x1e8201cc7fb0f62 0xc6c5eb8065865a) (w 0x15a2034c7fb0f62 0x191453e83f11366 0xd0c120823700d2 0xc443de87eb121e)) (q (w 0x1a63fd87b10eba 0x852035c5491719 0x1ac434c80f30166 0x1b0449e870f00d6) (w 0x12ac03486910d26 0x1d741c087bd0fd6 0xc4401c85df08aa 0xe63fd87b10eba)))))) (q (q (q (q (q (w 0x32421985ad0541 0x1a62e38a7902ea 0x13bc3d080cf06b9 0x20343608aab16ba) (w 0x107403487250e56 0xe0421e874d0ee6 0x7410a40698876 0x1ac358869901e6)) (q (w 0x1cb431f86c10e1e 0x761c087310e56 0x2e24036c9690545 0x13bc0a1839507e2) (w 0x4243de87eb0926 0x2e240a1806c80e7 0x124c258806b0e82 0x1ae08487bd0fd6))) (q (q (w 0x1ac38686c100e5 0x124c01c8069003a 0x1d343de87eb0956 0x1fec3d88381087a) (w 0x14dc1af853b0876 0x1f8c1d880290a2a 0x10ec01587f5004a 0x76011846d06e6)) (q (w 0x12a011cc650579 0x25c3a087fd0492 0x14044a38041008a 0x13b43fa84a7073a) (w 0x164c0568120804b 0xc2c3a680d90966 0x2c0c49d40298ff6 0xa43d085b5004a)))) (q (q (q (w 0x145429b835f0ff6 0x13b406f8c6b085a 0x142c23684a7073a 0x10ec21e801d0742) (w 0xf8c0e0402586e6 0x219c45187a10a06 0x1a3c34880cf01b2 0x1fec185897d0022)) (q (w 0xcf425382d9004e 0x1d72008c2450e9a 0xb5c3fd80c90216 0x3645f181571a8a) (w 0x4400587a105ce 0xdcc19e8025048a 0x1fd4253843d0e9a 0x10ec1d0801d0a16))) (q (q (w 0xab4430886a8023 0x2f8a012c27104fe 0x94130815700ce 0x3c431a880f0ee6) (w 0x2db2012c14701b2 0x139c2a287fd0b96 0x167c20d843906f6 0x114401240298312)) (q (w 0x1d0400887b1094e 0x142c3fa870f05b6 0x18ec495860d0742 0x2c3d080d901e2) (w 0x10f43a68373003a 0x95452e40258876 0x2641a5849e8057 0x9fc15080cb073e))))) (q (q (q (q (w 0x5bc0a3877303da 0x1144262835f0056 0x1ec40a3801b094e 0xb6c3a0840f0022) (w 0xe8428587f50e1e 0x3c431d892b0c1a 0x7400587a101b2 0x10f43a6846d06e6)) (q (w 0xa2015c0250876 0x6fc219823d0466 0xac0ab829917c6 0x1ef43f583b1004a) (w 0xe8428587f5094e 0x183431a881d101a 0x1e8406c80f10c76 0x11b41b9801d0016))) (q (q (w 0x9621d843d0e9a 0xec40d83250ff9 0x18dc31a8867101e 0x1d343f580d901e2) (w 0x144c17c812c8053 0x2c04021402b866a 0x259405a875d01fa 0xbac45c8c170856)) (q (w 0xe62da87eb073a 0xe40f6853b02f5 0x6b41cf80170c22 0x1dcc1b981890362) (w 0xe8428587f50f7a 0xe625385b50b0a 0x18c207820d01c9 0x209416d875d0e82)))) (q (q (q (w 0x219c306892b0e1e 0x2b407986370c76 0xb1c13885ad0866 0x20cc19a802b0072) (w 0x124c06780d701a6 0xa43d085b50ee6 0x9c3fd80110f62 0xdcc21e874d004a)) (q (w 0x7428587f508da 0x852014c43b0742 0x219c2428509086a 0x278a015c6b10d32) (w 0x19a462a820f0426 0x123434e802b04ea 0x204c40e892b0cf6 0x3c431b86350c76))) (q (q (w 0x1ff42e2848f0052 0x1ef43f584ab0762 0xe8428587f50992 0x10f43a680270ff6) (w 0x96012843b003a 0x2d43ae81450245 0x1243d08753015a 0x14dc1af853b02ae)) (q (w 0x13b406f842d0986 0xe7400887b1004a 0x1d3423683730ee6 0xe84285843b087a) (w 0x3192008c01d094e 0x9a40ed4025818e 0x129c0bb88f8804f 0xb34174402989da)))))))) (q (q (q (q (q (q (q (w 0xe60cf81ec8057 0x26f42b883f70a55 0x2f9c34040458a8e 0x2dda025c54710f2) (w 0x24041cd40678606 0x1a62a5851d178e 0xa7a035c2a701b5 0x5cc0b68c39188e)) (q (w 0x1b62d982e50ed2 0x772039c21115e5 0x1f5403ac04b0d1a 0x33c06b80d30c2e) (w 0x1edc0638757104e 0x1f3c5b387490f96 0x1f242d9838100e6 0x22600b806d0002))) (q (q (w 0x2f543358a771765 0x1c2439d8a7b179e 0x1bdc43c86f50d8a 0x151c1c08c9702a2) (w 0x17845b8408b891e 0x23e41bb85c1098e 0x22c3e3817708ca 0x1edc00b80890faa)) (q (w 0x1f245b387490f96 0x16cc03987cf0002 0x27040a5408980da 0x1d204bc47d026a) (w 0x1d63ab8827157a 0x1c24570873f012e 0x151c61c804b0c6a 0x1d243e587690f6e)))) (q (q (q (w 0x298204bc38116ce 0x97403080a5809e 0x4d426c835d073e 0x1cfc025863500ea) (w 0x25c0568b371872 0xe0403680890faa 0x1da43db80730f9e 0x16cc5b387490f96)) (q (w 0x9a025c0010f92 0x15444e7402780a2 0xb54025406d8646 0x1d665082928097) (w 0x14b4535802d0435 0x1d7c390847d0aae 0x1e8a016c0ad016a 0x11d2044c7e5154a))) (q (q (w 0x5141a94097828a 0x97410440a7866a 0x1302057c17100c2 0x31e29c80b982e2) (w 0x336165816d05b9 0xe6a06dc3191099 0x1e400940df9a2e 0x1e604c809b00c6)) (q (w 0x26620784090025 0x6244d6407980f2 0x2be29c80ae8137 0x61410483c30829) (w 0x1d2207bc061013a 0x270c150410d96ce 0x6c41cf40c5818a 0x13c028839e821f))))) (q (q (q (q (w 0x7bc1418038809f 0x4a01cc2c1057a 0x160c2d1855d18d6 0x1a5c0ee40518b16) (w 0x18fc31288008227 0x37c5df41158d2e 0x486445811784ea 0x2f82095c4ed0981)) (q (w 0xe600383190072 0x311c0f682830581 0xbc07b4151800e 0x29407d804f073e) (w 0x78c09a814b023e 0xbe003806104ba 0xaf4063819f02a1 0x1741cf40a59a36))) (q (q (w 0x13c0a1818500f2 0x274031801280bb 0x13c0a1885b00ba 0x2a0c296805080bb) (w 0x2c54169828480a3 0x18e00385e70b4e 0xccc2f388ff1079 0x12ba03ccc7305a6)) (q (w 0x17d403c409d8a8e 0x4dc1a84079800e 0x3de1898478818f 0x15a208fca4109c9) (w 0x7c0cd41439306 0x5060a088b08297 0x6e00d80150f41 0x5c600382d118b5)))) (q (q (q (w 0x125a0bdc8890f75 0x204c34a86df03be 0x5fe31b863d0c7e 0x24403e846b0df9) (w 0x7b2048c0070662 0x1c4174185800e 0x67e00386b48337 0x293a0d6c00710c1)) (q (w 0x1c55341bf800e 0x77e0038c46839f 0x241a0f0c0070e45 0x1c67b41ed800e) (w 0x8260038c4c83e3 0x872106c00706b9 0x1c2b6420f800e 0x85e00386208427))) (q (q (w 0x4a210dc0070651 0x1c13c4129800e 0x8de00384b4843b 0x88a11fc00709b5) (w 0x1c1954223800e 0x1e00380488483 0x4dc12d819b06a1 0x23f44b4404991f6)) (q (w 0x1bc43988a6f06fe 0x2564312858d0cfa 0xc2c139812702f6 0x74c0db81da824f) (w 0x18ec5dc836682f7 0x3cc4aa836f03e6 0x57c08f875b143e 0x6de0aa8b88823f)))))) (q (q (q (q (q (w 0x123c33786a1104a 0x151c1c08967088a 0x9cc3f587bd0fc6 0x123c58541f381b2) (w 0x117406e883f0a3e 0x3762e280b508aa 0x1ee42b0822b11dd 0x89e287893b044e)) (q (w 0x6a43ae819d0f7d 0xf841ef80570af2 0x13b4014801b0ff6 0x37618a80dc8457) (w 0x8ac2cd84670f51 0x13b4253849f044e 0x6145c380b88457 0xe2404183eb0abe))) (q (q (w 0x3f407f839f0dba 0x8ac24c811d01f6 0x4444f84310852 0x6c253802909da) (w 0x66c09781848107 0x119c07f81410ba2 0x2e668886dd0832 0x1a8c372800d0f5d)) (q (w 0x3643a089a711ba 0x12345c4400d8a2e 0x37400683b901f7 0x3624787bd0fd6) (w 0x26420784210171 0x16e205cc567093e 0x674072805d00ee 0x99405c84990252)))) (q (q (q (w 0x7cc04187dd001a 0x3743ae8273089e 0x30343e8801b0ff6 0x1fac3a687f50ffa) (w 0x1ec460688330f7a 0x13bc496861c801b 0x1fb202ec7e30702 0xe042a388790136)) (q (w 0x2e60a583928137 0x11743588699037a 0x26c33786a1036e 0x1f8c1c08445091e) (w 0x3fe3fe87eb0f7a 0x3fc01481a70045 0x1f4400d87fb066a 0x1a011c4ab05a2))) (q (q (w 0x33b426f81e30abe 0x129c27685b5034e 0x3034011874c800f 0x31f413d40238fea) (w 0x1c2439d86ef17ae 0x123c37a87250dc6 0x325c251809b088a 0x1fba07fc5170b8a)) (q (w 0x4a618a88250ce6 0x1d7405e8beb0865 0xaf41388c650252 0xcd41b082bf12fe) (w 0xb4400d87fb0fea 0x16d43ee87fd0e9a 0x1f7407f87e3034e 0x1e8416888330046))))) (q (q (q (q (w 0x1f4400d87fb001a 0x1fd43f587bd181a 0x363d8844f0ffa 0x1efa011c01b1981) (w 0x5c03b86dd0206 0x2f5409884b9025a 0xe6c28887bd019e 0x1ef405a845d00ba)) (q (w 0x5e3f183810fd6 0xef41da86a502a9 0x2e2400e801680bb 0x1743e887eb0f7a) (w 0x1e842228833066a 0x2a9424485470702 0x8c3fd848f0fc6 0xea00bc74d0f62))) (q (q (w 0x1a84312881317ae 0xed41cb86ab0d46 0x37407d83bd0772 0x24ac600401d891e) (w 0x18ec0ae814b0c22 0x354077807504ee 0x1d634c8315016a 0x5740de889317fd)) (q (w 0x193c03a80d717aa 0x115422e86b10736 0x39463289d880eb 0x1d0406ecd09066a) (w 0x113c1de83b91216 0x20cc3ae80fb0f42 0x132400e80750f62 0x1fd43fe848f0956)))) (q (q (q (w 0x5c60687bd0fd6 0x1ff43d880230ff6 0x5e3a6800d0fea 0x763a0814501b9) (w 0x1d7424487d10236 0x49428b89c70f42 0x1fec00b87dd02be 0x1d343f5800d0046)) (q (w 0x1ec422787fd0fea 0x6144c68c64801b 0xb441a6825b03da 0xed45694017866a) (w 0x19fc4e740758772 0x117a07dcb9701bb 0x174222848f0cce 0x1fac3de84890702))) (q (q (w 0xef403a405d8a8e 0xb8c02e87e280eb 0x209202ec7fd0ff6 0x3fe18580b5022e) (w 0x2e2407f884103b9 0x12b439540ff8d3a 0xef41dc83b514f2 0x1ef4222848901fe)) (q (w 0x1ff42e287f50fd6 0x1fd4006805d0e9a 0x1ec2006c7fd091e 0x8e3fe87fb0046) (w 0x1a7405a812103b9 0xddc0bb803280bb 0x13c0738c65017a 0x2bc106403389b2))))))) (q (q (q (q (q (q (w 0x1743ae80338066 0x2f3c06f89b50e82 0x8c10f87a10a8e 0x1f8c3fa874d091e) (w 0x1fac3fe87fb05c6 0x44c39e40af8f7a 0x123c34e8023015e 0x1ef43f587fd0fea)) (q (w 0x17c34881dc815f 0x1d343f587bd048a 0x2f63fd82e30fc6 0x37c62f8c570e11) (w 0xbf4608852b17c2 0x1a7405e80af060e 0x123c01187eb0f7a 0x1fec17187e30fea))) (q (q (w 0xea2057c7dd0ffa 0x21e447587090776 0x326205ec3f70dee 0x35c33b81990c7a) (w 0x1d7405a8827051a 0x232a06fc74d0f7a 0x1d7406f80b50646 0x1d0410f87a10066)) (q (w 0x1fd417187e319a2 0x17c38640df8e9a 0x37a07fc24515ca 0x165407f80331a1e) (w 0xfdc05e84d3099a 0x151c3de87dd015e 0x1d0410f87a10702 0xb8c3f1802319a2)))) (q (q (q (w 0x1d343fa87fd0ff6 0x2d4c4c4808a8067 0x1fac3de83810066 0xb8c3f185470e9a) (w 0x8c3fe87f50ff6 0x13aa011c7fd091a 0xe6c398863f0f7a 0x1ff424787eb0f7a)) (q (w 0x8c2e285db0e9a 0x3c2019c00d0ffa 0x1fd41fb8395086e 0x1cac36087310c7e) (w 0xcc3fe85c50bb6 0xce00680230e9a 0x36419380dd076d 0xe7c3d0803504e6))) (q (q (w 0x15343f18029000e 0x7a2045c7f50ffa 0x8cc06c83270316 0x70c0a58396815f) (w 0x1c54386865f0d82 0x100400e40dd8ae2 0x8cc05787a101ba 0x1a64238819d0116)) (q (w 0x1f44419854d0c9e 0x123c2448b6d0d62 0x1fd43fe87eb0f7a 0x3ea045c7dd0f62) (w 0x123c5b68b0b0a9a 0x22a06ec3130606 0xc543ae83130606 0x22e01980230e9a))))) (q (q (q (q (w 0x2074247870f14ad 0x145c33887250e5a 0x343f587bd0116 0xc0c3fe85c50fea) (w 0x22e01180330626 0x1c3d082730105 0xc543ae8471028a 0x27c08740078fc6)) (q (w 0x16d43088d0909ce 0xe0c1b687410a8a 0xb6c41187a106f6 0xec0428395072e) (w 0xc0c3f587bd000e 0x197c39283f70732 0x1cac36087310c4a 0x11c40a2872d0e1e))) (q (q (w 0x14742eb84890fa2 0x1d743fa87fd0b8a 0x1d343f184a7062a 0x92a003c023001a) (w 0x268c63e89a70d72 0x1c3c00387dd06d6 0x1cb440e86c10dce 0xfdc2eb87250e56)) (q (w 0x343f5808b0a3a 0x1ec43fe85c50fea 0x8c01983130606 0x1c24687fc800f) (w 0xa2c0dd89bc800f 0x1e8415e82d100d2 0x16540c483190432 0x26b45d180cf01b2)))) (q (q (q (w 0x259c3878b4b1302 0x203443c881d14e2 0x1cc4392872d0c4a 0x17143f587bd0bb6) (w 0x123c24683810a8e 0x152c1fb8a7e8067 0x12342e28b2101ba 0x7201dc303091e)) (q (w 0x82c00b8233136a 0x5e24487d108e2 0xb242a583f70139 0x1e8400b85c50c8a) (w 0xc0c189875d0076 0x123c4198033062a 0x1fac3de8489091a 0x3400387b10e9a))) (q (q (w 0x1e3fa87fd0046 0x1fac3de869d030d 0x23043988697091e 0x5e3fe830b0fea) (w 0x8bc1df80590125 0x89c27689a30fba 0x13c04c85eb0b46 0x4543ae84d915aa)) (q (w 0x175419e8605034e 0x1a1456f87a10b6a 0x1b6c46687d1027a 0x1a5c4e987410e5e) (w 0x1ff418588c10e62 0x30b43fa83f70a3a 0x1fd400b851d07ee 0x1ff4460872d0e1e)))))) (q (q (q (q (q (w 0x5e3fe848d0616 0x165416c81f916f5 0x26c5e78a71135a 0x5c3f185471302) (w 0x189419e87f50fd6 0x4ec396870f10f2 0x1e8434b8725103a 0x2304398868515be)) (q (w 0x1d34011830b001a 0x4aa003c0070ffa 0x2d405d400d894e 0x3b200bc38107fa) (w 0xe0447b401d83fe 0xe6c46c81e48047 0x2d72019c483090e 0xee20e88971176))) (q (q (w 0x49c04686a302a9 0x2d6c367851d0c1e 0xc2c06c803b0922 0x2a5a01dc381070e) (w 0x165c45f40598292 0x6c22140698c6a 0x1d72042c7b10107 0x1d3413987fb01aa)) (q (w 0x18d44f689128117 0x101c688408d81de 0x27e36880068127 0x103406fc1c50db9) (w 0x234056809f01f7 0x1d3455282670702 0x1c30184710126 0x352045c7e30116)))) (q (q (q (w 0x1d3405a80eb00d2 0xe541fc892880d3 0x24ac03380f7091a 0x18d431d886712ce) (w 0x27e1c080ef0c6e 0x3de3ae847110c5 0x1d0404f80ad01f6 0x1fec3f1874d0f7a)) (q (w 0x180c3ae84710126 0x104c07b409f800e 0x1a43ae8171013e 0x1f44419808b0f42) (w 0x1fec3d88007181a 0x1a63fe87e3010a 0xaa4033814d17bd 0x18dc31a88671026))) (q (q (w 0x23439480ef0706 0x1e8413986030fd6 0x1c13385c50e9a 0x21617187fb0992) (w 0x6e406a82170eb9 0x1d343d08273000e 0x24c04b80de8117 0x2d43ae860308e2)) (q (w 0x236003874d015a 0x22c04680850ff9 0x1c30182e30ff6 0x13741f38152810b) (w 0x13a4253857f151e 0x57c21c87dd06f6 0x20940de859702ae 0xb8c3fd80070e9a))))) (q (q (q (q (w 0x18d4406863710ce 0x24c01280428117 0x11c413581bf0436 0x962da8603014e) (w 0x1d7405a808b01dd 0xcd42da8355004a 0x1f444198603010a 0x1ec40038069181a)) (q (w 0x4dc1a640438e9a 0x2161ff80ba80d3 0x5740ac88791791 0x15e43ad86350b2a) (w 0x1d7418a80b50c3a 0x1fec3a687eb0f7a 0x22e3f183810036 0x24c30180971989))) (q (q (w 0x1c301808b08e2 0x113c088861c8117 0x101c096849f01ea 0x2363a680b5000e) (w 0x109465780870261 0x14143a6857904e2 0x1d7418a808d07ce 0x1fec1aa808b004a)) (q (w 0x1f44419801b0c06 0xcd40678007181a 0x1d3402180d90f42 0x12540bf40258f62) (w 0x62021c0f111ee 0xc74320861701f2 0xadc3fe8be1091a 0x18dc31e88670d2a)))) (q (q (q (w 0x187449f80d701a6 0x1ef418480b5104e 0x1d3417187e30fd6 0x7645c24019804a) (w 0x11bc00c875d1672 0x1fec00384430bee 0x4ec15b8ac4800f 0xc2c246848f1182)) (q (w 0x1a5431a881d1026 0x219c05a80670c7a 0x1ef43fe80198c6e 0x1c3a6875d0fd6) (w 0x1d7405a80f3004a 0x2ac3fe40678e9a 0x1c3a687a101b2 0x7d43354087804a))) (q (q (w 0x2854045c3471612 0x1a5446085d900da 0x18d431e8813103a 0x2afa036c5c50c6e) (w 0x2c2446a408d8676 0x7b40f78be11122 0xec431386dd011a 0x35c5ea86170736)) (q (w 0x223405680b1019e 0x1fac3de80f301e2 0x110c09c830b0e9a 0x1c01285c5010e) (w 0x22a043c48f091a 0x23042ec8a150276 0x18f4409881d0d2a 0x123c04386370c6a))))))))) (q (q (q (q (q (q (q (q (w 0xc2c3f587bd0b8a 0x19c3fe8025000e 0x23041c785d8800f 0xc745e540258b8a) (w 0x8d43828a6c80cf 0x115c1a3869d070a 0x18f40bf88790d2a 0x21e251830b0c6a)) (q (w 0x1a045c25b0309 0x1ec2003cb6506b6 0x1502049c7fb0036 0x25e0ed84c104b6) (w 0x27e3a184890e7d 0x1e62053c38112bd 0x5c3fc40d5843e 0x1dac244874f0fce))) (q (q (w 0x12a00bc0070002 0x37e3d383090452 0x3be3f080d91741 0x2ec0f08401013d) (w 0x37c00385f505a6 0x151c05a80ef0f32 0x1f2408687cf0702 0x1d5c00387d50002)) (q (w 0x29c3fc4017802e 0x1dac244838d0fce 0x29e0038001002e 0xa4413889090a79) (w 0x1174330869b0172 0x19bc35085db0fde 0xb4c04d87250c6a 0x12342e28381016a)))) (q (q (q (w 0x2c4205cc315091e 0x2f407f85951932 0x135441280d707ee 0x209c02e801909e6) (w 0x3bc3cc80b90f4e 0xe042a387cb0f6e 0x1f2418a848f091a 0x1f543ab87850002)) (q (w 0x5c053810d0f9e 0x10fc0034017800e 0x35c0194017802e 0x5741e740198046) (w 0x29e21d800680bb 0x32445d14017802e 0x1d2a05cc547103a 0x9206fc0010882))) (q (q (w 0x122077c48f091a 0x4dc10740f585be 0x12243c2882b08fa 0x3dc41b804881ef) (w 0x1c00b8b4305be 0x3de0008c8e8093 0x2a9463640f9800e 0x1e427e85c081f7)) (q (w 0x292c2cd80fb05a6 0x1e6000847d0bea 0x263c41b82d3018d 0x1e142448089154a) (w 0x4024801700f2 0x1c12b80f9000e 0x43b040499686 0x122402580d480f3))))) (q (q (q (q (w 0x36447b408981ee 0x1c07b80c78702 0x1c04487a507fa 0xff401140d58092) (w 0x1a8432689048047 0x3e659b83950c1e 0x3e404f802f0419 0x128c01180cf01ae)) (q (w 0xff41c082a5002e 0x29434b80da8047 0x33c06b86ab0c2e 0x23dc1ca80b70162) (w 0x8c3ef84650176 0x22423e87c30fe2 0xe0406a82d50b66 0x1c00b804901ee))) (q (q (w 0x12404487d507fa 0x249c0034023800e 0x72400340238046 0x8c044c10d005f) (w 0x1e41c0877c8047 0x1e60248023000e 0x68c5ce86990429 0x18d432a86a10d62)) (q (w 0x253c4b3848d07ee 0x1f541c08547091e 0x43e487cb0f6e 0x112052c007048a) (w 0x315c32a8709173a 0x39403b81310632 0x123409a820d03de 0x1edc122848f0a42)))) (q (q (q (w 0x43ea847d0f92 0x33c06c87990f0a 0x1c00b8079014a 0xad404480490046) (w 0x542011c0070876 0x4dc4e0806904b6 0x6941b04049866a 0x5aa034c4d9073e)) (q (w 0x1e613284b7009e 0x29600084890f91 0x1e403440d5800e 0xe041ca406989b2) (w 0x2e242ed40798d42 0x1c9403c83f701ba 0x12341c085c50172 0x100403c40db891e))) (q (q (w 0x1e64034809b013e 0x1f2c3d382df01b6 0x1c06a84890f6e 0x1a601180170212) (w 0x1a42b183fd018d 0x1e340244079800e 0xb7c00b87a50b66 0x1a42b18381000e)) (q (w 0xff44a28079000e 0x1e9c29f80f48093 0x1c00b80690092 0x1a62b180068093) (w 0x20841e340798912 0x2b0c00c409f8892 0xcf41fe8815013e 0x12403c80230616)))))) (q (q (q (q (q (w 0x185c3468c248033 0x152405b80b11922 0xec2598883070e 0x1f2c3db830b0142) (w 0xee00087c90702 0x123c04d87250049 0x1e6416a87d5091a 0xc2c00b81090076)) (q (w 0x1f2c3db80230092 0x1c00080190f92 0xcc2c786648033 0x59c05b80b10c22) (w 0x36425981970566 0xad201dc30b04e6 0x2b0c1f940198032 0x18fc38986d9078e))) (q (q (w 0x245435588eb1256 0x39c0da40498702 0x79c1418091057e 0xb4c19a81cf069a) (w 0x1e2048c0010b66 0x242024c0230092 0x40848521186a 0x43e48aa50f32)) (q (w 0xfdc28e8c2c80f3 0x225c5fc80ef16b6 0x2abc02f872b0e1a 0x1e43d3830b048a) (w 0x1f243e587b70212 0x8c00b80490002 0x20e200bc019000e 0xad200cc45707ea)))) (q (q (q (w 0x9200bc089002e 0x36405540239026 0x1e602f86908093 0x5e003843b002d) (w 0x2262d982d50b81 0x2e64048c2df0439 0x2d400380170746 0x17c42ff87b2813f)) (q (w 0x2ae06c88108143 0x1e8c2f285350335 0x1c00b80a10156 0xd3c2cd809f0632) (w 0x22413382df0afa 0x1c00b80a10422 0x624394409f9732 0xb40e9827301b2))) (q (q (w 0xb7c3ff80470f4a 0x1c00b821104ce 0x84405080890f6a 0x10ec0038017013e) (w 0x122461a409f800e 0x1d5a063c31506ae 0x12cc05a84890122 0xb7c00b8267018e)) (q (w 0x8440448c6d000e 0x27c5cc8007002e 0x210c048875e818f 0x1ed400380170f4a) (w 0x1c00b82110112 0x2d0a048c0c7013e 0x5c00380910bfe 0x2da4048c0070876))))) (q (q (q (q (w 0x1ac24587de813f 0x2ce41c882af00a2 0x203c406869504a6 0x18d431e81f110ce) (w 0x3b423e80ab0c6e 0x8443ff87f10ebe 0x1a44138273002e 0x146003809101b2)) (q (w 0x1ae54185a315a1 0x1f7c6258c910cdd 0xdc44418c2f00d6 0x236430b87071822) (w 0x11f41598197090e 0x1fc402387d50ebe 0x5c10885650ffe 0x209c1c08273000e))) (q (q (w 0x2c405b809101b2 0x27c0348ac300a2 0x1f541c0803a80a3 0xee56187e70fe2) (w 0x14404880070002 0x15da028cc6d013e 0x35c019845712b6 0x2bfa04fc30b003a)) (q (w 0x29c02840ab84da 0x1c00b82110112 0x24940248b6e80a3 0x5c02885f10bfa) (w 0x1e92024c091000e 0x402489210076 0x1442fe80910aca 0x249201dc017000e)))) (q (q (q (w 0x1c00b80510be2 0x123c03680f08093 0x22618587b70f96 0xc2c247806d01e5) (w 0x23544bd8890818f 0x2dc46c86170072 0x33c06980d7018e 0x12243db87cb0112)) (q (w 0x5c02885fd014a 0x1c01d82d50b66 0x1242e280910616 0x1f7c04380f08073) (w 0x30401388f90e86 0x8441608d1b0b4e 0x120c02382d50b66 0x7405880b7090e))) (q (q (w 0x2ac18c80010fce 0x1fc42b289210076 0xe43e185fd0faa 0x244003801700a2) (w 0x1f7c22788d2804f 0x1594078844702fe 0x1fc400e80ad008e 0x301c013401d8f86)) (q (w 0x1f5400087e7003a 0xec01c85651242 0x84404880510bfa 0x16200ec017000e) (w 0x1b5432585230a4e 0xfd42bb86171186 0x27c01980b708ae 0x7406980d70616))))))) (q (q (q (q (q (q (w 0x24843e187d50fe2 0x24402885fd0072 0x7600b8565000e 0x1f22013caa51a65) (w 0x424480338876 0x9c00e4039800e 0x9e2448039000e 0x9c51a403b80d2)) (q (w 0xca013c03b003a 0x17c439040338002 0xee00b852d000e 0x2d43ab847d00c5) (w 0x1f2c3db87c7023e 0x9c2d980150f12 0x5c00385f1003a 0x1d5c09b8212802b))) (q (q (w 0x1f2c00e811f016a 0x9c3c487c70f6e 0xe421d8017000e 0x12243ed80070912) (w 0xecc34e4049800e 0x24ac34a8c7908fe 0x23dc078863b0c7a 0x146247848d0702)) (q (w 0x2efc02e8067127d 0x1d5a02cc0b50612 0x34f4003803b0876 0x14406980d700b2) (w 0x7401c80490912 0x153c0ad4063800e 0x1be43088c79091a 0x107c0c980b70d56)))) (q (q (q (w 0x57c3b6811f0ef2 0xe41c0801d00c6 0x8c34740638092 0x34c06b82ef00b2) (w 0x1234247805100da 0x18c3c2830b0912 0xe40248489000e 0x2acc0034023803a)) (q (w 0xe405180228073 0x1f62011c0070912 0x1a201cc7ad0f12 0x10745fd40498046) (w 0x85434d869f0cc2 0xfbc406892b1696 0x2ec31a863b07ea 0x2d408f805d01e6))) (q (q (w 0x12043d940518702 0x31e41b487df0f12 0x47c079863b1256 0x8c0138017000e) (w 0xb43ff4059803a 0x8c05080590f6a 0xb60248007002e 0xb4c3c482170eb1)) (q (w 0xaf202cc7b50bfe 0x1594169898f1222 0x6243da8063854a 0x8c02880590eda) (w 0x1240038017004e 0x1a033c02d003a 0x8c013801700b2 0x1b9442f867880d3))))) (q (q (q (q (w 0x287432b80d310ce 0x1db40c6824d173a 0x1594042806902be 0x740248381002e) (w 0x16433c876c80d3 0xc4c03480b70162 0xb403383150606 0x1c00b80270046)) (q (w 0xe2016c01d0092 0x1241c0802d0a0e 0x9c00e8017000e 0xe601187c2805b) (w 0x1663ed843b0a65 0x5c00a80630f09 0x6240118007004e 0x1e9a00ac01d0eda))) (q (q (w 0xcc02c8015014e 0x9c00b8039005a 0xc240284015800e 0x2f5400c839a804f) (w 0xc2c241805d0086 0x9c3af803b0ffe 0x8c3f887df090e 0x1241c0801d002a)) (q (w 0x2f345dc8bc08033 0x29b2013c65f0c4a 0x9c35586f909fe 0x186430b87071822) (w 0x1de40c68193016e 0x128c3b68507023e 0x5c2b2801902be 0xe0400e80150046)))) (q (q (q (w 0x5601187c30092 0x1c00a80231151 0x5412f802f002b 0x93c0454007800e) (w 0x5e2658674802b 0x66313847b0025 0x1aa00ec43d16cd 0x1c0ba85f709ee)) (q (w 0x1f8c10f80648047 0x1c23780230fea 0x824027807e804f 0x11bc0ce819f0032) (w 0x1264294402d827a 0x5bc1b1804f0f7e 0x1c09e846f02ea 0xa40ba802d094a))) (q (q (w 0x129c27683e9085a 0x1dc186402d800e 0x2fc4a184a50f7e 0x5d401680ad0192) (w 0x129c27683e90052 0xc846468741027a 0x8c3fa800b0f42 0x1e8406c800708de)) (q (w 0x12243e880270016 0x1c3fd85310e9a 0x2bc2011c7b10ffa 0x1fec5b287d108de) (w 0x1140fd897c804f 0x1234348870d0ad6 0x2c3f1805f0a8e 0x123c12287bd0956)))))) (q (q (q (q (q (w 0x32143fb402d800e 0x7a43ae818f1286 0x36419080af07b6 0x1fac01687a105ce) (w 0x14c43a687fb0f7a 0x8c01387f5048a 0x20c3fe80070f62 0x135a011c5310ff6)) (q (w 0x249401140278862 0xc528402d8ffe 0x34a2017c00708ca 0xcb2019c0230a62) (w 0x11942344039800e 0x8c01dc1750006 0xce41114043800e 0xb142298c3903ee))) (q (q (w 0x2a943cc85b304fa 0x402184890f92 0x1c011843b0066 0xbd451a87e68087) (w 0x42f884f5005e 0x25743fc402f800e 0x1161c0802f01b2 0xb14355863f0805)) (q (w 0x1c3fc87a5122a 0x10c1c0802f008a 0x1f54011802d0066 0x1f9c01180430876) (w 0x8e01180010086 0xb624484630219 0x1ff200ec4890039 0x5f447c402f805a)))) (q (q (q (w 0x62c6074033800e 0xa6a021c2b1055a 0x1160038225017e 0x102c0ed8c7103a5) (w 0xb3c02284f704ce 0x2a2024c00702ea 0x1ff2028c7fd01b2 0x34401740598642)) (q (w 0xa842d084e280bb 0x1d743df80c90352 0x12f41bd831102de 0x145400380d900a2) (w 0x1f8c253800d0052 0x8c27b805900ba 0xa6003802f02ea 0x15ba028c05d0fc5))) (q (q (w 0x18ec20082490a8a 0x104078874100ae 0x112c0d481d5009e 0xf242a0816f0402) (w 0x13b4006842d0a2a 0x8c2ea8051094e 0x1fd401780d902ea 0x1ff2014c0070052)) (q (w 0x1f8c1c088e90172 0x268404b405181b2 0x10b422583c90796 0x175425384ed001a) (w 0x5d416780450046 0x1243fa8051000e 0xbc01180290f62 0xfac2af8184801b))))) (q (q (q (q (w 0x1f407e838900c2 0x2b5c07281230812 0x51c06484710032 0xe2402b4029800e) (w 0x303201fc053007e 0x1514116404981d2 0x3640788b7f0c6a 0x16841ba40518642)) (q (w 0x25b40d94059800e 0x24ec5cf803f09be 0xfc2ac8018807f 0x4e43a0841300b2) (w 0xcf419082e70eaa 0x32406c80e9054a 0x1ff425384e90066 0x2a943f18b650fa2))) (q (q (w 0xfe003800d005e 0x514091829500dd 0xcc01f87b10c06 0x1f8c253847309d2) (w 0x11c4006802f154a 0x3245b287d10022 0x189c42d403f800e 0x18143aa8d110e82)) (q (w 0x32406c85d50642 0x1c09c833d08e2 0x123458540598ffa 0x1aac28e8685055a) (w 0x9c41b483971216 0x10040f782bb0756 0x123c014874100de 0x1fd406c87eb1586)))) (q (q (q (w 0x11c4091835f07f6 0x4402c87b1028a 0xfc5b287d10192 0x1f8c25380230baa) (w 0x1c006802f154a 0x171402840298ffa 0x6140df81ae807f 0x113408181050f7e)) (q (w 0x13a401983e70dba 0x166c239819b094e 0x642028c0070b3e 0x40415787bf0712) (w 0x14540df8c1d05f6 0x127c2c08589089e 0x168402884070ab2 0x129c01980d90b36))) (q (q (w 0x12243e888330c06 0xfc3d884730336 0x3455287e309d2 0x18dc4098023005e) (w 0xce0038635101e 0xf9c00482f70db9 0x150c2ad8559030a 0x18d4407880d0066)) (q (w 0x12243e88473094e 0x3455287e309d2 0x3640788007005e 0x12243e88011005e) (w 0x30c402140098ffa 0x2f8a019cac30d3a 0x7bc11e85411752 0xfdc407848d0066)))))))) (q (q (q (q (w 0x3640788a2f0c6a 0x129c44f8369091e 0x2a943f187eb0baa 0x8c24487d10022) (w 0xbc00680090fea 0x2c2c0f78020807f 0x1efc15681ad00ee 0xa840b7827104fe)) (q (w 0x1fac56183770976 0x203c01f8833091e 0xfb41fb8635091a 0x1d0406c810b0f62) (w 0x1834495870f05b6 0x12243e880110c76 0x1d7400487f50046 0x1c017800d0052))) (q (q (w 0x2f8c1178020807f 0x41c150815702f2 0xfc0e3801300fa 0x28bc1c983ed06f6) (w 0x42c4198aa50fc6 0x1d7424487d10022 0x1d0431a880f0052 0x1fd4011870f05b6)) (q (w 0x18ec306892b0012 0xbc06c800d01e2 0x4cc2b44021800e 0xdec1f585450bde) (w 0x171456188f70c66 0x18ec3878635103a 0x8f450e403f81e2 0x3c059801f0066)))) (q (q (q (w 0x4c03e803f07ee 0x841b481c710b6 0x1c3c24682db0e82 0x18ec407860d1256) (w 0x2b0c25580f10c6a 0x4424780d90fd6 0x1fd401184890fa2 0x34014875d0012)) (q (w 0xdb40194013805e 0x15a2010c48d04de 0x84192854b0bda 0x2bc56183970c66) (w 0x8606c848d091e 0xc640cd81ef0085 0x1c434e803d0262 0x4401083ed07ee))) (q (q (w 0x123416d874100ee 0x203c306892b0e1e 0x2d543df86350c76 0x4c05680bf0196) (w 0x123c24487d11066 0x42c3d887eb1586 0x3401180090fea 0xbc06c80290eba)) (w 0x4c7fd000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,136901613223976),(3,53),(4,16644874295),(5,127008962437172),(7,262473514794756239832709087236),(8,15369773261),(10,106115355779112),(11,945824577910272758283002896423),(12,927829494705848465),(13,139104865755329),(14,1253503),(17,1876092),(18,63140905975320217622819762066220875804),(19,8892375604547246268468),(21,100615582810164),(22,16644038680),(23,2031640),(24,38388006967746293205024828),(25,51509735009795168403856183241455509526),(27,139103523577911),(28,15369429032),(29,136904566013992),(34,12349374611),(35,1351806),(36,16643792921),(37,76473745578080930944786472),(39,80274080735272),(41,684622468900487209),(42,83572548509737),(43,1071984270166769830),(47,127243242994115154647785497),(50,1117018605293568040),(57,9335174032860353331240),(58,4169459612149284053069),(60,97020097503749425280131097),(70,932345739924996246),(73,136354542354496),(74,4868323061667661521313334088073349),(76,123709689569425),(77,124828380101258146590105703),(78,38387896287284599861149758),(87,4685981931719843192857),(92,124826276911217267255590967),(93,43985162936340),(94,1616854396015796301),(95,10000425012),(97,10268876852),(98,8117369121137342062644),(100,10537312308),(101,10000310324),(102,100616924201000),(111,136904297988120),(112,20771337599837721755952508793843449885),(113,11806479192864413949969),(114,120956816334982),(134,15033171992),(140,139104932306996),(141,508966134272524305),(161,1265573625080938576),(167,9335137989766461972532),(176,2150185509078721655943252760641540),(177,136902151184436),(178,13134568224772871004165),(179,562985691509088278),(180,10773132750418941878276),(182,95118829191208),(185,90718635196456),(189,574473698252265859756737200168),(192,101167016222772),(193,1026915284114505769),(194,12483674284),(200,74962182511230063470780455),(205,12953575596),(208,96218475716648),(210,100616522227752),(212,127004801294376),(229,18790932505),(230,128104984256552),(232,6789194543930004275240),(233,8560118009300832780328),(235,111234309995293603084910637),(239,12819292332),(245,14020088508101261893661),(248,1153060609002799278),(251,1121500773102043188),(258,42540407629094653199503658337270300711),(259,633901471333153047983961800845),(264,136905372803112),(272,1035897187219087385),(283,132506252222648),(284,4612235513111626752041),(285,940923894979775973805953097745),(287,8449478081103512387636),(288,9076829514694921470004),(296,97318524297256),(301,106114751766568),(302,97318390079528),(304,101167016476724),(306,106114751537192),(307,132504104607784),(318,12282388532),(319,12550823988),(320,2582836938384003751958),(324,136901479669812),(333,828760198978109492),(334,101167016345652),(336,97867541938228),(341,16711147544),(348,1788082988123398169),(349,1031422182813761588),(350,855785096552431766),(354,136901614297140),(357,101717106917416),(359,106115287646248),(363,101166076821556),(368,11806479219254303727645),(370,136901479923764),(371,9150449853405433364521),(372,101167351889972),(383,1116972981668618280),(384,124806919127092),(391,54500619719529465645080196767239651344),(399,77380587620358628872486964),(411,567611759503734255397161606097245829398557),(415,108505778346419773397311553),(420,8412706204989036666932),(428,869295345208918068),(442,101167016419380),(444,125358017388676),(446,1121500773101895732),(451,56628540022791),(453,15436726471),(461,15053020595190753755202),(463,9798992004),(466,9445854497302006734900),(467,136905774759988),(470,140754468184116),(471,15237582624166085378086),(480,1121502421094473780),(485,135802035404852),(486,8265010621120264978484),(490,9335174025162362724404),(493,139100570230836),(498,292768063391318033),(499,136354543149262),(513,1261109063014842393),(514,2271892347914856037619194541916176),(523,1121502422369468468),(530,1040435979809603719),(531,12349235252),(547,311998672964313385238614188054),(553,1031425481684066356),(571,122113314269300151913152556),(596,1112490274037334068),(604,1013423728363749521),(615,13208377720165357772847),(616,463909248217432089),(620,12282208403),(624,1896233700610514969),(632,132506789404712),(636,1117024664621449257),(638,1080992019110461481),(642,1153054010859290769),(646,21542395929),(652,19647332212727235012272150),(664,153),(679,13208440770560342483014),(682,262472305979671135590703185948),(691,1153045214430617745),(698,4686022490508392587311),(702,1121531563320287272),(716,1896082519909613618),(731,136349106446417),(774,3481897),(778,1751958533056086060),(779,1823994134176776196),(780,1842008532686258180),(798,3514649),(799,3547417),(802,262470492037476332793191841836),(812,1261128856037261337),(817,3568500366793346693032449944603238202729480198),(818,1783483730447679532),(820,1819512527466643500),(821,1842030525603495980),(833,136905304703072),(843,3547457),(846,14942340130748496445506),(855,15385147562957692182545),(856,14610298737421724516418),(864,3449161),(866,3514711),(878,136354073264332),(882,3416421),(884,38387564223370526038982704),(893,170428463505427),(903,3481969),(907,124826092322162295106363431),(922,38388006967746290789105712),(938,2398355975300804952081),(954,9076667380160534036646),(957,279807698323495988993156718633),(962,138555176222816),(983,15385147566807593812028),(991,136349240836228),(1005,136902083346496),(1015,14020097521898996146236),(1030,3383639),(1031,3383607),(1033,3416445),(1038,3383679),(1041,37783433377478385121067088),(1045,1157562001754161216),(1049,136350247157824),(1050,3121473),(1051,1157562001888608320),(1058,38388006967746293205008422),(1063,38388006967750141495722032),(1064,314474552821401600472438513710),(1066,20771337592410081520240228793716146205),(1068,4686035995257544867895),(1083,140754468700269),(1084,3383655),(1091,4612235513113841639501),(1098,2629929),(1110,14020097521898996146268),(1115,14942159953224739758086),(1126,193521630584924),(1130,4612235516959917588540),(1140,27649056790),(1141,3514697),(1142,1121502422369714199),(1147,43985162936342),(1157,508966136084504593),(1161,1860025133172187158),(1165,508945242477740049),(1173,3481929),(1180,2695441),(1182,3449113),(1183,292768064666279956),(1189,4169279426377646506001),(1203,1860047126156328982),(1206,8892267488468502978696),(1209,106115288719412),(1214,1441214007528095785),(1216,1612358493171146850),(1221,34156213174254881670037540),(1235,180327490813969),(1236,1585335795895246877),(1243,1612349146651205670),(1247,9076626847213796245567),(1250,196819494412326),(1254,14056981996249889415216),(1255,1720444885033402430),(1258,16711598134),(1287,1603336998922854436),(1288,140754468700339),(1295,216195324518277140),(1296,8892262985418631422092),(1297,23689633814),(1298,14905446628855839596585),(1301,162738928427044),(1303,43985028718614),(1304,180326685523973),(1309,279253416017076246),(1310,1153054008711561361),(1313,2398355975300804935697),(1315,22013321319),(1332,1603350193599430733),(1333,130307430326404),(1338,7674638256168252850309),(1347,120960977502356),(1358,16711139352),(1359,196819964190803),(1362,56628540153881),(1364,1603340847884836900),(1377,67),(1382,1441187619047546897),(1397,1117020816129425449),(1434,138003474841748),(1437,9335137996365679403184),(1445,188023400767507),(1450,153935319080980),(1462,38387305824817962178428972),(1489,14093884498193834369086),(1490,2576175537620723238057645366001710),(1501,72845455396146612939227281),(1503,292766964349345812),(1510,1333121019401314345),(1521,216195324518277142),(1527,14020088496555651866684),(1537,1441221704109383721),(1557,855785096552431751),(1564,1008906931979452512),(1566,1441187617906696221),(1582,53171412006152339592386521244270780445),(1586,136351724003460),(1596,22012551236),(1602,2150098845719558013830939430526982),(1606,4169256928720676110353),(1609,1044962114592628775),(1611,1612358493171146853),(1623,1040432131183337622),(1632,16644833407),(1654,74357793388417197140197542),(1689,136901412257846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728679 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3600380c30055 0x132009c973046d 0x2041c5801900aa 0x3f40c2808d0356) (w 0x4e423880c9023a 0x4a00cc00701ce 0x343d04013800e 0x192006c74d0012)) (q (w 0x32010c0070012 0x3143df40298092 0x1364238827d0032 0x32415d80070272) (w 0x84074800b04fa 0x1f4400487a1001a 0x1b7200cc0070052 0x1e4071402b820a))) (q (q (w 0x12e4015403d8486 0x2fba015c13d025a 0x1234202881308ba 0x3c447b8637091e) (w 0x77c0158184807f 0x9f40088bbb0576 0x4f420980090f42 0xdb463c4011800e)) (q (w 0x185c24683d7061e 0x18ec18e8a251256 0x3cc49f8bbf0176 0x34c06b8011015a) (w 0xf43a0803f019e 0x12ac00c875d0622 0x843de87eb0046 0x2c3f18381001a)))) (q (q (q (w 0xa43e880090f42 0x463fe80070aca 0x1a4417080190eb9 0x443fa824500be) (w 0x843de80230956 0x243d0800b0fc6 0x8fa006c007001a 0xecc007801f1456)) (q (w 0x1a8463c839518ca 0x123c04d848d0caa 0x12243e880130fea 0x1ef43f580230956) (w 0x2c3f183810042 0x343d8897308a6 0x1c00487a104fa 0x1c01d80098ffa))) (q (q (w 0x3615580088017 0x122421d8aa50f91 0x2c0048001001a 0x3454e8008801b) (w 0x240008220801f 0x2754007800d0016 0x11c172400b8012 0x1c004800b0912)) (q (w 0xba401381de801b 0x13d421d8c3903ee 0x24162827d08a6 0x3e003800d0016) (w 0x1d3c39a831906f9 0x4600380010e96 0xd1400cc189137d 0x18f430686950382))))) (q (q (q (q (w 0x16cc00884030c76 0x9f42298683048a 0x10fc006800f058a 0x2c01c80230012) (w 0x2400687db000e 0x10ec61c8240801f 0x9f422985b3001e 0x24005800d058a)) (q (w 0x1c1304009800e 0x36003829a8017 0x58a007c0070539 0x1c4b94011800e) (w 0x8e00382a08043 0x322013c00705ad 0x1c05f4029800e 0xe600380ca8057))) (q (q (w 0x9f201dc00702d1 0x1c13f403d800e 0x10e00382e4807f 0xa22024c00705d1) (w 0x1c180404d800e 0x156003831e80a3 0xd6202cc0070691 0x1c1ba405d800e)) (q (w 0x186003818080bf 0xe9a031c0070749 0x1c1d64065800e 0x1a600383ca80cf) (w 0xf52035c0070799 0x1c201406d800e 0x1c6003811880df 0x109a03bc007082d)))) (q (q (q (w 0x1c1e04079800e 0x1fe003814e80fb 0xb12040c00707b5 0x1c19b4083800e) (w 0x21e00384a8810b 0xb3a001c0070005 0x1c1be4089800e 0x23600381728117)) (q (w 0x5b2048c0070595 0x1c0664097800e 0x1e00380c48137 0x1fea04fc089046d) (w 0x8cc33440a18f0a 0x15140c840a3847a 0x244c15889cf06f6 0x10a052c80f103a))) (q (q (w 0x11f402c40a782ae 0x1841cf40a98012 0xe41cf40ab80f2 0x234006402b8056) (w 0x694055400d8072 0xf404d81df057a 0x25c0e8409b8122 0x9a055c08904b6)) (q (w 0x1e41cf8039011a 0xc5c182866a811b 0x2ce0fe81828163 0x30aa05ac0090fb9) (w 0x26a05bc091034a 0x3601e800d18ca 0x10bc032409b8122 0x1962be821100da)))))) (q (q (q (q (q (w 0x18d40ca8c8516a9 0x244c2688281070e 0x43419080d90702 0x43e487cb0f6e) (w 0x17c4033806d8eae 0x2ee24487d30fa2 0x31e4518819302c1 0x2d2c24689c50a9e)) (q (w 0x18ec40688791256 0x12c1c0806f0c6a 0x1f1c05d87990106 0x1f243e587b7021a) (w 0x12243e987d10002 0x10bc03f40bb8012 0x194552879900d6 0x4343e780bb0f4e))) (q (q (w 0x1f4400087c90fa6 0x1c403640658912 0x1ae24487d10fa6 0xd140c483af0d19) (w 0x22c61c83190586 0x16cc041803d0072 0x1ac3cc804b048a 0x1f443e980010f92)) (q (w 0x20c024848900ca 0x12243e8806b0f32 0x28c45a586188073 0xd447586c50736) (w 0x123c24686f7017a 0x13f44c08381011a 0x20ac008805500c6 0x15942a380390f4e)))) (q (q (q (w 0x43e484a300ca 0x4343e387d30fa2 0x2424487cb0f6e 0x244c00b82b0806b) (w 0x43406c880f103a 0x43200bc3210912 0x5c31a84890396 0x12243d380010f92)) (q (w 0xb0a01cc0350b8a 0x21e44e281891872 0x2401e84890f8e 0x1f242d98083009a) (w 0x1ba024c4890002 0x1e6404180490c6a 0x122408687d10072 0x12622e8ba48073))) (q (q (w 0x21e44b382051389 0x3a025c0090702 0x12c31a80eb015a 0x15f413382110b42) (w 0x175408680d9154a 0x1f3c2ff8011006a 0x12243e380010f92 0x12e00480391982)) (q (w 0x21e44e281890ee9 0x2401e84890f8e 0x15601e88ec809b 0x15407580ad00ed) (w 0x1e642d9804d0c6a 0x400887c90096 0x122408680391982 0x198c2aa88ac8023))))) (q (q (q (q (w 0x1c9431a848d013a 0x5c19083870d1a 0x123c28b87cb0f6e 0x17142ba810d01b2) (w 0x1f4400087c90f8e 0x2401a80110912 0x2e8c21a8716802f 0x21e440e80b9136e)) (q (w 0x151c25180350b8a 0x1f1c3e880010f92 0xe600484890022 0x1f43ab845510a9) (w 0x2aa40eb807502ae 0x1b8c38488ad0fde 0x5c3d380390e4a 0x17143e587b70aea))) (q (q (w 0x128c01a848f0a2e 0x1f4400087c90a8e 0x2400884890f8e 0x26dc00c8ba2802f) (w 0x151c01a8879103a 0x443e380010f92 0x1e642d98083007a 0x2424487d1002e)) (q (w 0x1b8c0538aa88033 0x1f2400b87990032 0x4428b87d10002 0x2424487c7006a) (w 0x4421d80b48023 0x6621d8010802f 0x19a01ac09f0021 0xdc3d040398bee)))) (q (q (q (w 0x13600480910097 0x59c42c804911a9 0x1ef43f5875d0622 0x12600b85c50642) (w 0x1b8c0128a6910a1 0xe0424689130e4a 0x15d40248109091e 0x1fac00884930946)) (q (w 0x171419080d90f7a 0x324c4e74025802e 0x203c40e89130562 0x943f184f111d2) (w 0x1fec012c32101b2 0x2243d88011009a 0x13601680910f42 0x28401b800d0f41))) (q (q (w 0x3600480110926 0x96016804d004a 0xc4400780290eb9 0x3c056893e80ab) (w 0x15404680b70632 0x3401287a1007a 0x1ec2006c02d009a 0x162006c00d006a)) (q (w 0x80c0c140258b5a 0xa409180070046 0x2401b40078012 0x1241188518806b) (w 0x9402f40378642 0x4e4012c4710012 0xb9c01a87fb006e 0x3a40068011067a))))))) (q (q (q (q (q (q (w 0xd601687a101b2 0x11c402c85ad000d 0x59201bc009028a 0xcc30c85950a4a) (w 0x203c1cd86fb055a 0x18d40c786e50d5e 0x3640788a3b0c6e 0x28842ac82068067)) (q (w 0x104c135850507ce 0x123c24680330e82 0x1ef43f580170926 0xdc3ae801b0ff6) (w 0x4fc3018aa50fc6 0x1e8400880350f62 0xce004802d001a 0x1912024c6031479))) (q (q (w 0x204c357860d0476 0x18dc31d848f091a 0xc94024874101e2 0x1d740198319064e) (w 0x1ef43f5800d006e 0x171401687a101b2 0x1ec400b801b0ff6 0x1ac200dc011006a)) (q (w 0x1234291869109c2 0x171446a8343091e 0x10ca019c311002e 0x32bc2cf87e3148e) (w 0x2b406786c1058e 0x290c3aa86910312 0xcec01e8acd07ca 0x14c2128aea806b)))) (q (q (q (w 0x2eec4b68a751676 0x104c09e825900f6 0x2419d8039007a 0x2f3444a8c3c8093) (w 0xe5c49c808e809b 0x2db41fc836b00b6 0x90c01a831d009a 0x82c3ae80490e82)) (q (w 0x17dc23781f10072 0x1ec407487bd0fd6 0x5c00d80110026 0x1a01ac00d005a) (w 0x1e3ae813908e2 0x18dc15c4039807a 0x2db4291836b0f5e 0xcc191831d0cca))) (q (q (w 0x171411c80390622 0x3400b80350ff6 0x1ec401687bd0fd6 0x10ec00d80110026) (w 0x4421d87f50022 0x1854323803a801b 0x2cc02e4013803e 0x8401e80610016)) (q (w 0x514012401b8012 0x4421d804a803f 0xcfc64b40218012 0x840508017001a) (w 0x42012c0110926 0x96016802501be 0x103c543809506f1 0x1d042b3849f0132))))) (q (q (q (q (w 0x11c40148139191a 0xc8400685650022 0x2352014c00901b2 0xc84014875d0622) (w 0xcf42b287a10c0a 0x8405085170b8a 0x5c00680110926 0x24a00bc019004a)) (q (w 0x262a010c0110876 0x342a386e90026 0x221c07080848027 0xc645d1809d0e6e) (w 0x20cc009822f069a 0x442498305062e 0x1ec404487eb1586 0x15d4251848f0a2e))) (q (q (w 0x842e2800d0fba 0x4e00487a1002e 0xa9c43c8a9f0b31 0xc442287250e56) (w 0x151c25180130fde 0x1f743d085c5001a 0x4e00480170042 0x100407585450285)) (q (w 0xbfc05684e70e82 0x9c02880690082 0x22400680970156 0xdec4a540258352) (w 0x1d040d4800d00ae 0x2145078b6c8053 0x15ac193870b0dca 0x7340148545109e)))) (q (q (q (w 0x3c00580ad02ae 0x8bc1328015007e 0x1fac012819b069a 0x1f7428b808901b2) (w 0x1e44198009001a 0x124c1828317011a 0x1e8401780211586 0x7c3ae80130fc6)) (q (w 0x4400b87b10112 0xd34012819a801f 0x145c044808d00f2 0x56004800d0fba) (w 0x8bc13285b70ae5 0x343ee8517002a 0x1cb438788330012 0x4c3f1800f0fde))) (q (q (w 0x44249801f0eba 0x3643ee8021001a 0x1ec404487a1005e 0x4421d8009002e) (w 0x4e00b8020801f 0x5622e83f71045 0x2c405189cd0fdd 0x17b400a839b0d3a)) (q (w 0x23a4052848d064a 0x159427c80af091e 0x3428b80d90b8a 0x2b0c3ee800f0fd6) (w 0x1d74004802f0026 0x4400787b1006e 0x3e008843b002e 0x124c0078d330f41)))))) (q (q (q (q (q (w 0x4e04d800f8022 0x1a7434b851b08ed 0x123437c80bd0ef6 0x151c2518c970702) (w 0x123c3ee87bd0fd6 0x340498013048a 0x196200ac0090022 0x1a442f4893d14d6)) (q (w 0x33b41a285a30b52 0x6c42128caf0632 0x342b2800501ce 0x16d4008846f007a) (w 0x3ca002c009001e 0x18fc4be8c03190a 0x1aac06b875d0d2e 0x10a44d38a2f0152))) (q (q (w 0x24c3de87eb06d2 0x124c050801d0e9a 0x3420080130022 0x55c28a811a802f) (w 0xf400680230bd2 0x2cd4008846f001e 0x1f8c002802b002e 0x9142b284f9002a)) (q (w 0x1d3400687410126 0x124c050846f003a 0x5e00480110026 0x7e00688771215) (w 0x7c1b48b350bcd 0xac3a08017093a 0x13e400a87e3000a 0x4c00682450aca)))) (q (q (q (w 0x24c237801d0e9a 0x2400884930142 0x22dc3498476802f 0x70c50f80d70c1a) (w 0x1d740ab804d17c6 0xac00b80e50046 0x13e400a87e3000a 0x743a68013048a)) (q (w 0x124c050809308de 0xf400685650022 0x1f743de87eb001e 0x20d43f740058012) (w 0x143ee831105c2 0x160048013001a 0x124c3d888330035 0x36009800f0022))) (q (q (w 0xf40068005000d 0x640088013001e 0x111a003c7fd000b 0x3600283811236) (w 0x3172007c0d91445 0x120c22c84870a1a 0x24401e800a8023 0x14298874e8027)) (q (w 0xc0348072802b 0x4400788cc802f 0x1f54040875f0fe2 0x1fe400287ff0876) (w 0x1c00187ff002e 0x143d280151586 0x61401f800a801f 0x13c0e8825104ba))))) (q (q (q (w 0x3426887430312 0x11400780d90702 0x1e943f387df008e 0x2b0c00380030002) (w 0x360048005002a 0x1400680470025 0x204c0f58084801b 0x1400687b4801f)) (q (w 0x74c0d0802a8023 0x15f4133808702f6 0x1c00180010422 0x10bc50840138022) (w 0x20dc3ff80270016 0x11c0038003001a 0x21e42674003800a 0x26a436a86d3001e))) (q (q (w 0x4c3fc800308b6 0x1f7c25187f10f4a 0x1f43af80010fce 0x140038011008e) (w 0x1c02380430012 0x10ec00287d5000a 0x43fe4003800e 0x143d280150442)) (q (w 0x10c3fe40018006 0x140238001000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h4 h16 h28 h36 h43 h44 h47 h52 h58 h59 h64 h79 h94 h106 h108 h122 h127 h188
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u43 Z2170 43)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728679 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1106 85),(R u36 Z2030 36),Z3309⟩,⟨(R u79 Z343 79),(R u121 Z1271 121),Z2379,Z3577⟩,⟨(R u79 Z656 79),Z1504,(R Z2698 u100 100),Z3821⟩,⟨Z931,(R u43 (R u36 Z1773 36) 43),Z2906,Z4028⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1159 85),(R u121 (R u106 Z2096 106) 121),Z3335⟩,⟨(R u1 Z408 1),(R (R Z1339 u94 94) u122 122),Z2488,Z3652⟩,⟨(R Z722 u94 94),Z1560,Z2769,Z3866⟩,⟨Z968,(R u101 Z1891 101),(R u121 Z2938 121),(R Z4062 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),Z1197,(R u108 Z2268 108),Z3447⟩,⟨Z499,Z1390,(R Z2589 u122 122),Z3719⟩,⟨Z817,(R (R Z1628 u28 28) u64 64),Z2803,(R Z3915 u60 60)⟩,⟨(R (R (R Z1014 u4 4) u28 28) u52 52),(R u101 Z1932 101),(R Z3100 u122 122),Z4099⟩⟩,⟨⟨Z287,Z1222,(R Z2351 u42 42),Z3517⟩,⟨(R u79 Z544 79),Z1439,Z2643,Z3773⟩,⟨Z899,(R u101 (R u65 Z1692 65) 101),(R Z2856 u127 127),Z3982⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),Z3198,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1128 u94 94),Z2046,(R Z3315 u127 127)⟩,⟨Z353,Z1305,(R u47 (R u43 Z2388 43) 47),Z3610⟩,⟨Z671,Z1512,(R u37 (R u21 Z2719 21) 37),Z3826⟩,⟨Z936,Z1810,Z2910,Z4035⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1170 85),(R u108 (R u106 Z2145 106) 108),Z3388⟩,⟨(R u65 Z443 65),Z1358,Z2537,Z3658⟩,⟨(R u79 Z764 79),(R Z1574 u15 15),Z2777,Z3875⟩,⟨Z972,(R u101 Z1896 101),(R u121 Z2942 121),Z4071⟩⟩,⟨⟨(R u65 Z129 65),Z1202,(R u47 (R u37 Z2291 37) 47),Z3491⟩,⟨(R u106 Z504 106),Z1421,Z2594,Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),Z1641,Z2812,Z3931⟩,⟨Z1020,(R u101 Z1937 101),(R u57 Z3112 57),Z4134⟩⟩,⟨⟨Z291,Z1227,(R u106 Z2361 106),Z3524⟩,⟨Z565,Z1446,Z2674,Z3780⟩,⟨Z904,Z1712,(R (R Z2880 u52 52) u64 64),Z4000⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),(R (R Z3209 u94 94) u122 122),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1133 21),Z2053,Z3321⟩,⟨Z382,(R Z1313 u58 58),(R u47 (R Z2406 u15 15) 47),Z3616⟩,⟨(R Z694 u16 16),Z1516,(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨Z945,(R (R u36 (R Z1840 u4 4) 36) u44 44),(R u57 Z2925 57),Z4046⟩⟩,⟨⟨(R u65 Z71 65),Z1187,(R u108 (R u106 Z2158 106) 108),Z3401⟩,⟨Z462,(R (R Z1366 u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3665⟩,⟨(R (R u79 Z775 79) u111 111),(R u79 Z1582 79),Z2792,Z3879⟩,⟨Z982,Z1905,(R u121 Z3027 121),(R Z4076 u60 60)⟩⟩,⟨⟨Z179,Z1214,Z2332,Z3505⟩,⟨Z515,Z1425,(R (R Z2618 u52 52) u59 59),Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1655 u94 94),Z2824,Z3942⟩,⟨Z1036,(R u101 Z1941 101),(R u121 Z3150 121),(R Z4138 u60 60)⟩⟩,⟨⟨(R Z298 u69 69),Z1235,(R u106 Z2368 106),Z3564⟩,⟨(R (R (R (R Z590 u4 4) u16 16) u28 28) u44 44),(R u21 Z1458 21),Z2680,Z3786⟩,⟨Z922,(R Z1737 u42 42),(R (R Z2884 u52 52) u64 64),(R Z4011 u60 60)⟩,⟨(R u21 Z1077 21),(R u36 Z2017 36),Z3301,(R Z4160 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1144 21),(R Z2060 u100 100),Z3327⟩,⟨Z403,Z1328,(R u108 Z2478 108),Z3620⟩,⟨(R Z718 u94 94),Z1553,Z2765,Z3835⟩,⟨Z957,(R u37 Z1873 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4056⟩⟩,⟨⟨(R u1 Z103 1),Z1193,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3434⟩,⟨Z476,Z1373,Z2580,Z3672⟩,⟨(R u79 Z807 79),(R u79 Z1591 79),Z2797,Z3883⟩,⟨Z989,(R u37 Z1910 37),(R u108 Z3088 108),Z4086⟩⟩,⟨⟨Z247,Z1218,Z2344,Z3510⟩,⟨(R u43 Z522 43),Z1431,Z2636,Z3761⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),Z2838,Z3953⟩,⟨Z1040,(R u37 Z1962 37),(R (R Z3180 u58 58) u64 64),Z4142⟩⟩,⟨⟨Z333,(R u57 Z1248 57),(R u106 Z2372 106),Z3570⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1493 85),Z2688,Z3792⟩,⟨Z927,(R Z1761 u100 100),Z2889,Z4017⟩,⟨(R u21 Z1083 21),(R u36 Z2024 36),Z3305,(R Z4164 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1108 85),Z2031,Z3310⟩,⟨(R u79 Z344 79),(R u121 Z1274 121),(R u47 (R u43 Z2383 43) 47),Z3578⟩,⟨(R u79 Z657 79),Z1507,(R Z2699 u100 100),Z3823⟩,⟨Z932,(R u43 (R u36 Z1774 36) 43),Z2907,(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1166 85),(R u121 (R u106 Z2100 106) 121),Z3337⟩,⟨Z429,(R (R Z1340 u94 94) u122 122),(R u57 Z2490 57),Z3653⟩,⟨(R Z723 u94 94),Z1562,Z2770,Z3868⟩,⟨Z969,(R u101 Z1892 101),(R u121 Z2939 121),Z4063⟩⟩,⟨⟨(R u65 Z126 65),Z1199,(R u108 (R (R Z2274 u100 100) u107 107) 108),Z3452⟩,⟨(R u106 Z501 106),Z1391,(R Z2591 u122 122),Z3721⟩,⟨Z818,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2804,(R Z3917 u127 127)⟩,⟨(R (R (R Z1015 u4 4) u28 28) u52 52),(R u101 Z1934 101),Z3105,(R Z4101 u127 127)⟩⟩,⟨⟨Z288,Z1223,(R Z2354 u42 42),Z3519⟩,⟨Z546,Z1441,Z2644,Z3775⟩,⟨Z901,(R u101 (R u65 Z1698 65) 101),(R Z2858 u127 127),Z3984⟩,⟨(R u85 Z1060 85),(R u101 Z1988 101),(R Z3205 u122 122),(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,Z2047,Z3317⟩,⟨(R (R Z374 u4 4) u16 16),(R (R Z1310 u28 28) u58 58),(R u47 Z2390 47),Z3613⟩,⟨Z691,Z1513,(R u37 (R u21 Z2720 21) 37),Z3827⟩,⟨Z941,(R (R Z1812 u100 100) u107 107),Z2911,Z4041⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1171 85),(R u108 (R u106 Z2147 106) 108),Z3394⟩,⟨Z455,(R (R Z1363 u28 28) u59 59),Z2541,Z3660⟩,⟨(R u79 Z771 79),(R Z1577 u15 15),Z2778,Z3876⟩,⟨Z979,(R u101 Z1898 101),(R u121 Z2943 121),Z4072⟩⟩,⟨⟨(R u65 Z130 65),Z1203,(R u101 Z2322 101),Z3495⟩,⟨(R u106 Z505 106),Z1422,Z2613,Z3745⟩,⟨(R u21 (R u1 Z842 1) 21),Z1650,Z2813,Z3933⟩,⟨Z1026,(R u101 Z1938 101),(R u57 Z3118 57),Z4135⟩⟩,⟨⟨Z293,Z1228,(R u106 Z2362 106),Z3525⟩,⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z1447,Z2675,Z3782⟩,⟨Z906,(R u36 Z1724 36),(R (R Z2881 u52 52) u64 64),Z4002⟩,⟨(R u85 Z1069 85),(R Z2009 u111 111),(R (R Z3210 u94 94) u122 122),(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1140 21),Z2057,Z3322⟩,⟨Z400,(R (R Z1314 u28 28) u58 58),Z2435,Z3617⟩,⟨(R Z697 u16 16),Z1518,(R u101 (R u85 Z2746 85) 101),Z3831⟩,⟨Z946,(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),(R u57 Z2926 57),(R Z4047 u60 60)⟩⟩,⟨⟨Z87,Z1189,(R (R u106 Z2168 106) u122 122),Z3417⟩,⟨Z470,(R Z1367 u59 59),(R (R Z2565 u52 52) u58 58),Z3666⟩,⟨(R (R u79 Z776 79) u111 111),Z1584,Z2793,Z3880⟩,⟨Z983,(R u37 Z1906 37),(R u121 Z3029 121),Z4077⟩⟩,⟨⟨(R Z191 u100 100),Z1215,Z2333,Z3506⟩,⟨(R u43 Z516 43),Z1427,(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1656 u94 94),Z2829,Z3945⟩,⟨Z1037,Z1957,(R Z3155 u127 127),Z4139⟩⟩,⟨⟨Z300,(R u57 Z1239 57),Z2369,Z3566⟩,⟨(R (R (R (R Z591 u4 4) u16 16) u28 28) u44 44),(R u21 Z1461 21),Z2682,Z3787⟩,⟨Z923,(R u106 Z1755 106),(R (R Z2885 u52 52) u64 64),(R Z4012 u60 60)⟩,⟨(R u21 Z1078 21),Z2019,Z3302,(R Z4161 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1156 85),Z2064,Z3328⟩,⟨Z404,(R (R Z1336 u94 94) u122 122),(R u108 Z2479 108),Z3632⟩,⟨Z719,Z1554,Z2766,Z3837⟩,⟨Z959,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z4058⟩⟩,⟨⟨(R u1 Z104 1),Z1194,(R u108 (R u106 Z2261 106) 108),Z3436⟩,⟨(R Z484 u42 42),Z1375,Z2583,Z3677⟩,⟨(R u79 Z811 79),(R u79 Z1596 79),Z2798,Z3884⟩,⟨Z990,(R u37 Z1911 37),(R u108 Z3095 108),Z4087⟩⟩,⟨⟨Z262,Z1219,Z2345,Z3512⟩,⟨(R u43 Z528 43),Z1433,Z2639,Z3762⟩,⟨Z896,(R u37 (R u1 Z1672 1) 37),Z2839,Z3954⟩,⟨Z1041,(R u47 (R u37 Z1969 37) 47),(R (R Z3181 u58 58) u64 64),Z4144⟩⟩,⟨⟨(R u79 Z334 79),(R u57 Z1251 57),(R u106 Z2373 106),Z3572⟩,⟨(R u79 Z645 79),(R Z1496 u94 94),Z2691,Z3816⟩,⟨Z928,Z1765,Z2894,Z4018⟩,⟨(R u21 Z1085 21),Z2025,Z3306,(R Z4165 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),Z2035,(R Z3312 u127 127)⟩,⟨(R u79 Z346 79),(R u121 Z1277 121),(R u47 Z2385 47),Z3579⟩,⟨(R u79 Z660 79),Z1510,(R u37 (R u21 Z2710 21) 37),Z3824⟩,⟨Z933,(R u43 Z1782 43),Z2908,Z4032⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1167 85),(R u121 Z2109 121),Z3339⟩,⟨(R u65 Z434 65),Z1341,Z2511,Z3654⟩,⟨(R u79 Z751 79),Z1566,Z2771,Z3873⟩,⟨Z970,(R u101 Z1894 101),(R u121 Z2940 121),(R Z4064 u127 127)⟩⟩,⟨⟨(R u65 Z127 65),Z1200,(R u47 (R u37 Z2278 37) 47),Z3456⟩,⟨Z502,Z1392,(R Z2592 u122 122),Z3722⟩,⟨Z819,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2806,Z3923⟩,⟨Z1016,(R u101 Z1935 101),(R u57 Z3106 57),(R Z4102 u127 127)⟩⟩,⟨⟨Z289,Z1225,(R u106 Z2356 106),Z3521⟩,⟨(R u79 Z550 79),Z1444,Z2645,Z3776⟩,⟨Z902,(R u101 (R u65 Z1703 65) 101),Z2859,Z3992⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R (R Z3206 u94 94) u122 122),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1130 21),Z2051,Z3318⟩,⟨(R (R Z378 u4 4) u16 16),(R (R Z1311 u28 28) u58 58),(R u47 (R u43 Z2394 43) 47),Z3614⟩,⟨(R Z692 u16 16),Z1514,(R u101 (R u85 Z2736 85) 101),Z3828⟩,⟨Z943,(R (R Z1813 u100 100) u107 107),(R u57 Z2923 57),Z4043⟩⟩,⟨⟨(R u65 Z68 65),Z1180,(R u108 (R u106 Z2154 106) 108),Z3395⟩,⟨Z459,(R (R Z1364 u28 28) u59 59),Z2560,Z3661⟩,⟨(R (R u79 Z773 79) u111 111),(R Z1579 u15 15),Z2790,Z3877⟩,⟨Z980,(R u101 Z1901 101),(R u121 Z2944 121),Z4073⟩⟩,⟨⟨Z139,Z1206,(R Z2325 u111 111),Z3500⟩,⟨Z506,Z1423,(R (R Z2615 u52 52) u59 59),Z3746⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1653 u94 94),Z2815,(R Z3937 u60 60)⟩,⟨Z1028,(R u101 Z1939 101),(R u121 Z3137 121),Z4136⟩⟩,⟨⟨(R Z294 u69 69),Z1230,(R u106 Z2366 106),Z3545⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u21 Z1449 21),Z2677,Z3783⟩,⟨Z920,(R u36 Z1725 36),(R Z2882 u52 52),Z4004⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,(R u47 Z3231 47),(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1142 21),(R Z2058 u100 100),Z3323⟩,⟨Z401,Z1317,(R u47 Z2437 47),Z3618⟩,⟨Z702,Z1519,Z2753,Z3832⟩,⟨Z954,(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),(R u57 Z2927 57),(R Z4049 u127 127)⟩⟩,⟨⟨Z88,Z1190,(R u47 (R u43 Z2181 43) 47),Z3432⟩,⟨Z471,Z1369,(R (R Z2567 u52 52) u58 58),Z3668⟩,⟨(R u79 Z805 79),(R u79 Z1585 79),Z2794,Z3881⟩,⟨Z985,(R u37 Z1907 37),(R u121 Z3040 121),(R Z4078 u127 127)⟩⟩,⟨⟨(R Z192 u100 100),Z1216,Z2339,Z3508⟩,⟨Z520,Z1429,(R Z2620 u59 59),Z3759⟩,⟨(R u85 (R u65 Z875 65) 85),Z1657,Z2830,Z3948⟩,⟨Z1038,Z1958,Z3158,(R Z4140 u127 127)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u57 Z1242 57),Z2370,Z3568⟩,⟨Z618,(R u85 Z1488 85),Z2684,Z3789⟩,⟨Z924,(R u106 Z1756 106),Z2887,(R Z4015 u127 127)⟩,⟨(R u21 Z1080 21),(R u36 Z2022 36),Z3303,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1157 85),(R u57 (R u43 Z2076 43) 57),Z3331⟩,⟨Z405,(R (R Z1337 u94 94) u122 122),(R u108 Z2480 108),Z3635⟩,⟨(R Z720 u94 94),Z1557,Z2767,Z3854⟩,⟨Z962,(R u101 Z1889 101),(R u121 Z2936 121),Z4059⟩⟩,⟨⟨(R u65 Z116 65),Z1195,(R u108 (R u106 Z2262 106) 108),Z3437⟩,⟨(R u106 Z492 106),Z1388,Z2586,Z3689⟩,⟨(R u79 Z812 79),Z1606,Z2799,Z3886⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1913 37),(R u108 Z3097 108),(R Z4097 u60 60)⟩⟩,⟨⟨Z284,Z1220,Z2349,Z3514⟩,⟨(R u43 Z532 43),Z1435,Z2641,Z3763⟩,⟨Z897,(R u37 (R u1 Z1677 1) 37),Z2842,(R Z3958 u60 60)⟩,⟨(R u21 Z1044 21),(R u47 (R u37 Z1972 37) 47),(R Z3183 u58 58),(R Z4145 u60 60)⟩⟩,⟨⟨(R u79 Z335 79),(R u121 Z1265 121),(R u106 Z2374 106),Z3574⟩,⟨(R u79 Z647 79),Z1501,(R Z2696 u100 100),Z3817⟩,⟨Z929,(R u43 (R u36 Z1770 36) 43),Z2897,Z4019⟩,⟨(R u85 Z1103 85),(R u36 Z2028 36),Z3307,(R (R Z4166 u60 60) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1112 85),Z2045,(R Z3314 u127 127)⟩,⟨(R Z349 u69 69),Z1288,(R u47 (R u43 Z2387 43) 47),Z3608⟩,⟨(R Z669 u69 69),Z1511,(R u37 (R u21 Z2716 21) 37),Z3825⟩,⟨Z934,(R u43 Z1785 43),Z2909,(R Z4033 u127 127)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1168 85),(R u108 (R u106 Z2144 106) 108),Z3341⟩,⟨(R u65 Z437 65),Z1352,(R u121 Z2516 121),Z3656⟩,⟨(R u79 Z753 79),Z1571,Z2773,Z3874⟩,⟨Z971,(R u101 Z1895 101),(R u121 Z2941 121),Z4070⟩⟩,⟨⟨(R u65 Z128 65),Z1201,(R u47 (R u37 Z2287 37) 47),Z3488⟩,⟨(R u106 Z503 106),Z1393,(R Z2593 u122 122),Z3724⟩,⟨Z823,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2811,Z3924⟩,⟨Z1019,(R u101 Z1936 101),(R u57 Z3111 57),Z4133⟩⟩,⟨⟨Z290,Z1226,Z2359,Z3522⟩,⟨(R u79 Z555 79),Z1445,Z2646,Z3778⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),Z2863,Z3999⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),(R (R Z3207 u94 94) u122 122),(R Z4153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1131 21),Z2052,Z3319⟩,⟨(R (R Z379 u4 4) u16 16),(R (R Z1312 u28 28) u58 58),(R u47 (R u43 Z2399 43) 47),Z3615⟩,⟨(R Z693 u16 16),Z1515,(R u101 (R u85 Z2742 85) 101),Z3829⟩,⟨Z944,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2924 57),Z4044⟩⟩,⟨⟨(R u65 Z69 65),Z1182,(R u108 (R u106 Z2156 106) 108),Z3399⟩,⟨Z460,(R (R Z1365 u28 28) u59 59),(R (R Z2562 u52 52) u58 58),Z3663⟩,⟨(R (R u79 Z774 79) u111 111),Z1580,Z2791,Z3878⟩,⟨Z981,(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u122 122),Z4075⟩⟩,⟨⟨Z173,Z1213,Z2329,Z3501⟩,⟨Z512,Z1424,(R (R Z2616 u52 52) u59 59),Z3752⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1654 u94 94),Z2823,(R Z3939 u127 127)⟩,⟨Z1030,(R u101 Z1940 101),(R u121 Z3138 121),Z4137⟩⟩,⟨⟨(R Z296 u69 69),Z1231,(R u106 Z2367 106),Z3563⟩,⟨(R (R (R Z589 u4 4) u28 28) u44 44),(R u21 Z1452 21),Z2678,Z3784⟩,⟨Z921,(R u36 Z1728 36),(R Z2883 u64 64),Z4008⟩,⟨Z1076,(R u36 Z2016 36),(R (R Z3233 u59 59) u64 64),Z4158⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1143 21),(R Z2059 u100 100),Z3325⟩,⟨Z402,Z1322,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3619⟩,⟨Z708,Z1520,Z2764,Z3833⟩,⟨Z956,(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),(R u57 Z2928 57),Z4050⟩⟩,⟨⟨(R u1 Z102 1),Z1191,(R u47 (R u43 Z2188 43) 47),Z3433⟩,⟨Z473,Z1372,Z2577,Z3670⟩,⟨(R u79 Z806 79),(R u79 Z1587 79),Z2796,Z3882⟩,⟨Z988,(R u37 Z1908 37),(R u108 Z3086 108),Z4085⟩⟩,⟨⟨(R Z193 u100 100),Z1217,Z2343,Z3509⟩,⟨(R u43 Z521 43),Z1430,Z2630,Z3760⟩,⟨Z883,(R Z1658 u94 94),Z2832,Z3952⟩,⟨Z1039,(R u47 (R u37 Z1960 37) 47),(R (R Z3179 u58 58) u64 64),Z4141⟩⟩,⟨⟨(R u79 Z331 79),(R u57 Z1245 57),Z2371,Z3569⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1490 85),Z2686,Z3791⟩,⟨Z925,(R u106 Z1758 106),Z2888,(R Z4016 u127 127)⟩,⟨(R u21 Z1081 21),(R u36 Z2023 36),Z3304,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1158 85),(R u57 (R u43 Z2080 43) 57),Z3333⟩,⟨Z406,(R Z1338 u122 122),(R Z2485 u111 111),Z3641⟩,⟨(R Z721 u94 94),Z1558,Z2768,Z3861⟩,⟨Z967,(R u101 Z1890 101),(R u121 Z2937 121),Z4061⟩⟩,⟨⟨(R u65 Z117 65),Z1196,(R u108 (R u106 Z2265 106) 108),Z3439⟩,⟨(R u106 Z495 106),Z1389,(R Z2588 u122 122),Z3716⟩,⟨(R u79 Z813 79),Z1608,Z2802,Z3909⟩,⟨(R (R (R Z1013 u4 4) u28 28) u52 52),Z1931,(R u108 Z3098 108),(R Z4098 u60 60)⟩⟩,⟨⟨Z286,Z1221,(R Z2350 u42 42),Z3515⟩,⟨Z541,Z1438,Z2642,Z3764⟩,⟨Z898,(R u37 (R u1 Z1678 1) 37),Z2851,(R Z3960 u127 127)⟩,⟨(R u21 Z1052 21),(R u101 Z1985 101),(R (R Z3184 u58 58) u64 64),(R Z4147 u127 127)⟩⟩,⟨⟨Z336,(R u121 Z1268 121),Z2375,Z3575⟩,⟨(R u79 Z648 79),Z1503,(R Z2697 u100 100),Z3820⟩,⟨Z930,(R u36 Z1771 36),Z2898,Z4025⟩,⟨(R u85 Z1105 85),(R u36 Z2029 36),Z3308,(R Z4167 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
