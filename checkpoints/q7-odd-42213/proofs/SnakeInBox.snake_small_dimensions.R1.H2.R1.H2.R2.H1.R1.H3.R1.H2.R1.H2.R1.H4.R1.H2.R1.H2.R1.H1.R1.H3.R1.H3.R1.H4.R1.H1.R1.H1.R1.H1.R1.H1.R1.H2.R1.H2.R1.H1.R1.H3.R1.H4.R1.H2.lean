import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2675976 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033262176) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 6375989319) (lf 2056403)) (node (lf 40133852274697) (lf 16040452239) (lf 135804653068487) (lf 3326211)) (node (lf 29139004497941) (lf 12550824091) (lf 123710025113761) (lf 3309933)) (node (lf 14966513807) (lf 113812943986823) (lf 136904835670185) (lf 15302156388))) (node (node (node (lf 1409359877) (lf 16913358972) (lf 1409359877) (lf 1409359877)) (lf 128104984289447) (lf 53331750395977) (lf 140754200477880)) (node (lf 92919001391241) (lf 1466419) (lf 14698569883) (lf 3227941)) (node (lf 47830433718291) (lf 68723570745373) (lf 59380406698020) (lf 13087408144)) (node (lf 6509830161) (lf 43985364631560) (lf 13429720636300764741676) (lf 136350717116456))) (node (node (lf 13221666949) (lf 1417379) (lf 15101206729) (lf 68727664771132)) (node (lf 1187857) (lf 101716973740181) (lf 139103322218715) (lf 3309873)) (node (lf 18143619768341) (lf 811075) (lf 60480052543526) (lf 117657945423896)) (node (lf 55528357437477) (lf 1695949) (lf 16040911023) (lf 14362894422))) (node (node (lf 11208351879) (lf 11879686285) (lf 14161584277) (lf 999534)) (node (lf 3422740499) (lf 3355754518) (lf 123710025195735) (lf 3342667)) (node (lf 828750302635278472) (lf 15369609413) (lf 128108608659625) (lf 15033171996)) (node (lf 125906229502117) (lf 7315628109) (lf 1071986469257216176) (lf 123158724870216)))) (node (node (node (node (lf 9518817198302440767492) (lf 126459138850916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 14966989007) (lf 1728691)) (node (lf 79791760605864921497911300) (lf 3288703017) (lf 1108003719927611542) (lf 3293453)) (node (lf 10182836929063844724740) (lf 4094124061) (lf 1153045214564942032) (lf 3285391)) (node (lf 999903581619536014) (lf 127008023109831) (lf 909419) (lf 16644333688))) (node (node (lf 2483134469) (lf 101716168319113) (lf 12396644407632502292496) (lf 1024123)) (node (lf 6198790635083801870468) (lf 483379) (lf 68725987057755) (lf 3227943)) (node (lf 5838659603) (lf 103916332548268) (lf 128108474179749) (lf 125353990062096)) (node (lf 123705863905425) (lf 114912455614601) (lf 15906676909) (lf 109963242962996))) (node (node (lf 1543577607) (lf 1925295) (lf 8265082710607389065360) (lf 139105067180221)) (node (lf 114908697059465) (lf 103916265447589) (lf 139103322218701) (lf 3227973)) (node (lf 13745371906056) (lf 1859779) (lf 131407277777095) (lf 10201423896)) (node (lf 29140078338053) (lf 1695939) (lf 17248936173) (lf 15302418532))) (node (node (lf 13356032135) (lf 15906218149) (lf 14094467220) (lf 141304224751841)) (node (lf 12013707411) (lf 136901614280857) (lf 15101321423) (lf 3293521)) (node (lf 12550627475) (lf 1630279) (lf 136904835915977) (lf 16643981340)) (node (lf 8412526040113556504708) (lf 14832771277) (lf 1007715) (lf 15772221512)))) (node (node (node (node (lf 1597573) (lf 138553766936676) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 16040714439) (lf 16577781975)) (node (lf 92919001325703) (lf 11215841098488869093392) (lf 8255152219) (lf 3293461)) (node (lf 12147925139) (lf 4094074925) (lf 1153045214564843680) (lf 3187075)) (node (lf 2214830105) (lf 7896134315035445444742) (lf 1958123) (lf 13087604776))) (node (node (lf 9463472261) (lf 8560118009301034123428) (lf 114912858284177) (lf 1007675)) (node (lf 112161729912964) (lf 837768498751226002) (lf 53332555702301) (lf 3195179)) (node (lf 118207768879251) (lf 491568) (lf 1044961022799544484) (lf 138548129792016)) (node (lf 417827) (lf 1044945627757707400) (lf 139104127590573) (lf 126455917625396))) (node (node (lf 2617434119) (lf 3288703013) (lf 12470404365078690807826) (lf 139104127525053)) (node (lf 7674638247921714299016) (lf 846777897163571364) (lf 53332690034775) (lf 3227975)) (node (lf 101715094462601) (lf 55530236715013) (lf 9076870068535266394278) (lf 286748)) (node (lf 88253503491431971867082756) (lf 1925339) (lf 17248936113) (lf 1925187))) (node (node (lf 22541666164743) (lf 1433647) (lf 52232641470535) (lf 3162371)) (node (lf 12013756563) (lf 136351858458776) (lf 1843297) (lf 3178845)) (node (lf 51129505521691) (lf 47833655336967) (lf 15638241481) (lf 548899)) (node (lf 2751782919) (lf 13758931085) (lf 811059) (lf 125358687682646)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 26391030824968) (lf 16040714383) (lf 141303956299961)) (node (lf 110510650499205) (lf 11879686313) (lf 16846135515) (lf 3293463)) (node (lf 12147925125) (lf 8389107757) (lf 8634112179769926238370) (lf 10939924496)) (node (lf 6509830173) (lf 44535120453641) (lf 68726792429645) (lf 125355600674856))) (node (node (lf 10000375941) (lf 8560118009301034107016) (lf 123709085556937) (lf 2072701)) (node (lf 13892722831) (lf 32988906012692) (lf 12839492374438441861148) (lf 3326251)) (node (lf 14429642899) (lf 1597507) (lf 61029808365639) (lf 98966247473176)) (node (lf 1466531) (lf 745549) (lf 7449927759) (lf 138550545711156))) (node (node (lf 10134560903) (lf 7315234853) (lf 14698602707) (lf 1139548160517701820)) (node (lf 1204243) (lf 846777897163456660) (lf 6510338127) (lf 3195211)) (node (lf 6789122479188201341064) (lf 125907840344261) (lf 9076870067985174806694) (lf 548892)) (node (lf 125905692598437) (lf 6241787981) (lf 15906513073) (lf 16644595832))) (node (node (lf 22541666164741) (lf 11879702695) (lf 51682885648454) (lf 3252619)) (node (lf 15944596496403) (lf 8254890043) (lf 53332622934048) (lf 3293535)) (node (lf 51131384569877) (lf 98531217785703672605851654) (lf 128108474212521) (lf 14362001443)) (node (lf 6912532487) (lf 1695823) (lf 2023651) (lf 136353804124246))))) (node (node (node (node (node (lf 548869) (lf 15772418144) (lf 548869) (lf 548869)) (lf 783718705347707014) (lf 7449731143) (lf 2056371)) (node (lf 40134926016521) (lf 1450033) (lf 1108007568553951430) (lf 3350935)) (node (lf 29138736029701) (lf 16845856923) (lf 141302345490593) (lf 3342701)) (node (lf 999887088542466190) (lf 127008023060679) (lf 9150634525732254580904) (lf 15436374118))) (node (node (node (lf 2483101701) (lf 138555109113976) (lf 2483101701) (lf 2483101701)) (lf 101716705222821) (lf 53331750395921) (lf 136905708339384)) (node (lf 110511187435657) (lf 434227) (lf 16846119067) (lf 3309861)) (node (lf 1677910023) (lf 95509714816837451367415836) (lf 55531914428452) (lf 109960827043856)) (node (lf 10805780625) (lf 43985364615176) (lf 13429788191944845393964) (lf 138549740404776))) (node (node (lf 13221798021) (lf 1925293) (lf 123709085524113) (lf 68726725247036)) (node (lf 2951623176328392572936) (lf 103915996995749) (lf 16980353243) (lf 3277117)) (node (lf 13745439023113) (lf 1614019) (lf 56631426072614) (lf 123155503644696)) (node (lf 29139809902597) (lf 1679555) (lf 16040714415) (lf 15033172035))) (node (node (lf 13355835527) (lf 15906250925) (lf 14832672917) (lf 999518)) (node (lf 5570224147) (lf 311318) (lf 15101321435) (lf 3178833)) (node (lf 828750302635262088) (lf 13758931077) (lf 16712016103) (lf 15301640220)) (node (lf 125906229436549) (lf 6241755149) (lf 1153052362329948336) (lf 125357748158536)))) (node (node (node (node (lf 1106053) (lf 15301697636) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 16040730831) (lf 1126035161941164210)) (node (lf 84122371432583) (lf 26941055115281) (lf 1108007568553853078) (lf 3326223)) (node (lf 10182836931262867980292) (lf 8389107771) (lf 1013431976714698912) (lf 3309935)) (node (lf 999903581216882830) (lf 118211393151111) (lf 876643) (lf 16912769148))) (node (node (lf 2483200005) (lf 101716705222793) (lf 12396644407632502259728) (lf 8389615707)) (node (lf 9887797121270329483268) (lf 417811) (lf 53332555816989) (lf 3309863)) (node (lf 5838659591) (lf 138551150198956) (lf 130307497435301) (lf 126453501706256)) (node (lf 123156108083344) (lf 128106595131529) (lf 16980484301) (lf 117659824472116))) (node (node (lf 2617319431) (lf 1532067) (lf 1728595) (lf 141304224653533)) (node (lf 97317584773257) (lf 103916265447573) (lf 16980353229) (lf 3293509)) (node (lf 17593863946248) (lf 1613893) (lf 128108608413863) (lf 15771828248)) (node (lf 55528894341157) (lf 1794255) (lf 16040960209) (lf 15435874371))) (node (node (lf 7305658333200028598407) (lf 12684992653) (lf 120960373522580) (lf 17249050849)) (node (lf 14161191059) (lf 136901614182553) (lf 14967070935) (lf 3162451)) (node (lf 14698111123) (lf 47834058006599) (lf 136904835915945) (lf 16912449564)) (node (lf 1368103) (lf 15906513101) (lf 1007699) (lf 136352864600136)))) (node (node (node (node (lf 1204359) (lf 15435915366) (lf 1204359) (lf 1204359)) (lf 26391030841380) (lf 13893165199) (lf 136356019618006)) (node (lf 110511187370119) (lf 97318524493969) (lf 6376087635) (lf 3211543)) (node (lf 99516071190661) (lf 4094074909) (lf 1153045214430625952) (lf 3219847)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 1925347) (lf 109962437656616))) (node (node (lf 10000343173) (lf 8560081976655523119240) (lf 15101206735) (lf 16980599003)) (node (lf 1216014783430647814) (lf 1482805) (lf 68725987057693) (lf 3244331)) (node (lf 10268893319) (lf 491552) (lf 1062975421309026468) (lf 10200776728)) (node (lf 811043) (lf 1044949476249747592) (lf 130307497500845) (lf 12080472116))) (node (node (lf 4764917767) (lf 4094042157) (lf 1761491) (lf 1153060609606910172)) (node (lf 7674638256168252850316) (lf 846777897163571348) (lf 6510338139) (lf 3293511)) (node (lf 101715631349909) (lf 11953832472922519257092) (lf 8781695141208057757862) (lf 1335324)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 15906709681) (lf 1597547))) (node (node (lf 40133852209159) (lf 3288719399) (lf 52232641470487) (lf 3187075)) (node (lf 14161240211) (lf 136351858360472) (lf 53332690051153) (lf 3277149)) (node (lf 33537319477269) (lf 56629748359175) (lf 15638241449) (lf 1335363)) (node (lf 6912548903) (lf 15906611405) (lf 679987) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 16643981419) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 8781650092566125265038) (lf 141303956185273)) (node (lf 92919001325701) (lf 11879686289) (lf 14832853147) (lf 3326231)) (node (lf 810731505810817156) (lf 8389107741) (lf 1876069) (lf 92368640737296)) (node (lf 2214797329) (lf 43985364631620) (lf 68726792429613) (lf 126455112319016))) (node (node (lf 11074117765) (lf 483375) (lf 14027432137) (lf 68726792364093)) (node (lf 13892706439) (lf 29140413874196) (lf 12839492372788972978204) (lf 3178801)) (node (lf 14429642887) (lf 565315) (lf 61029808365607) (lf 10201096216)) (node (lf 1859747) (lf 647235) (lf 7449927727) (lf 13422362691))) (node (node (lf 11208302727) (lf 7315365933) (lf 14430134419) (lf 1153060608667254972)) (node (lf 1543675923) (lf 3422871575) (lf 6376087639) (lf 3244363)) (node (lf 720660063086346376) (lf 15369576645) (lf 15638257893) (lf 1597468)) (node (lf 99517145063557) (lf 7315529805) (lf 17248886961) (lf 16912449603))) (node (node (lf 40133852209157) (lf 16040468655) (lf 51682885648406) (lf 3260675)) (node (lf 29138736029715) (lf 549472143847866394) (lf 53332622835744) (lf 3318163)) (node (lf 51131384569869) (lf 98531217821735768159698950) (lf 16712016073) (lf 14362632278)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 2023635) (lf 138552827412566))))) (node (node (node (node (node (lf 548871) (lf 136354475212896) (lf 548871) (lf 548871)) (lf 1035923583082487970) (lf 7449862223) (lf 1859795)) (node (lf 40134926082057) (lf 3288719401) (lf 999917328870719638) (lf 3178761)) (node (lf 29139004465157) (lf 1548349) (lf 141302345474209) (lf 3211631)) (node (lf 999903581619568790) (lf 118210990497927) (lf 1925227) (lf 1335403))) (node (node (lf 4630585349) (lf 97318121808009) (lf 53331750363153) (lf 140754200363192)) (node (lf 110512261177481) (lf 3959857203) (lf 9224371956933029675162) (lf 3326245)) (node (lf 47830433718279) (lf 139100906021045) (lf 59380406452260) (lf 117657408552976)) (node (lf 15100813465) (lf 128106595147973) (lf 16980484325) (lf 12080144436))) (node (node (lf 7231862348606289805445) (lf 1433763) (lf 14027399313) (lf 141304224768221)) (node (lf 2951695242168969052168) (lf 103915996995733) (lf 15101305037) (lf 3350935)) (node (lf 18143619751945) (lf 1630403) (lf 60480052314150) (lf 125354526933016)) (node (lf 55528894308389) (lf 1794253) (lf 131407143362735) (lf 15033983072))) (node (node (lf 11208417415) (lf 12684992677) (lf 14765670596) (lf 901214)) (node (lf 10134659219) (lf 101716973658265) (lf 123710025162959) (lf 3211601)) (node (lf 1269787) (lf 15369543813) (lf 15638257865) (lf 15435874332)) (node (lf 6641602578041397330052) (lf 3984911095072614285324) (lf 1153052362061512880) (lf 126457259802696)))) (node (node (node (node (lf 1204357) (lf 15772450916) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 14027448463) (lf 16712130791)) (node (lf 92918464454791) (lf 3288702993) (lf 1794139) (lf 3178773)) (node (lf 99516071190675) (lf 68723570860085) (lf 1153045214564941984) (lf 3342703)) (node (lf 1318945) (lf 127007486173319) (lf 1007723) (lf 98967321215016))) (node (node (lf 4630683653) (lf 128105521225897) (lf 123709085573321) (lf 8389615675)) (node (lf 94567664820356) (lf 12550840499) (lf 68725718605853) (lf 3326247)) (node (lf 10256777027746147745798) (lf 12819316910) (lf 1062977070778040516) (lf 15771762704)) (node (lf 303139) (lf 1044949476249747652) (lf 16980484269) (lf 123157382692916))) (node (node (lf 4764803079) (lf 1925307) (lf 6107619411) (lf 141304224653501)) (node (lf 6493974569610265067656) (lf 101716973625493) (lf 1135030266232520908) (lf 3342661)) (node (lf 17593863929864) (lf 55530505183301) (lf 127008828350631) (lf 136349643374616)) (node (lf 55528357404677) (lf 1925327) (lf 16040960177) (lf 15436636262))) (node (node (lf 1122313) (lf 15906349229) (lf 14765555860) (lf 17249018081)) (node (lf 10403111059) (lf 101716906541208) (lf 14967038159) (lf 3277139)) (node (lf 14698373275) (lf 56630151028807) (lf 128108608430249) (lf 11275624488)) (node (lf 3154452519) (lf 14832738501) (lf 1007667) (lf 138551887888456)))) (node (node (node (node (lf 1335431) (lf 15772467302) (lf 1335431) (lf 1335431)) (lf 22542538801160) (lf 16040845519) (lf 2039929)) (node (lf 110512261111943) (lf 11879702697) (lf 14967087323) (lf 3227927)) (node (lf 10268876933) (lf 8389107765) (lf 6913040483) (lf 83572547584016)) (node (lf 2214830097) (lf 8486466157489704943750) (lf 2056427) (lf 117659019165736))) (node (node (lf 11074084997) (lf 8560118005452542083208) (lf 123709085573265) (lf 16980598971)) (node (lf 9731956871) (lf 33538661720085) (lf 68725718491165) (lf 3260715)) (node (lf 14429659287) (lf 393248) (lf 1062977070777794724) (lf 10939990040)) (node (lf 1351843) (lf 1044949476249731208) (lf 9298226494919463764140) (lf 15772057652))) (node (node (lf 4765048839) (lf 7315267629) (lf 1794259) (lf 1153060609606910140)) (node (lf 7674638256168252850312) (lf 828761849185206420) (lf 53332690001999) (lf 3342663)) (node (lf 101715094446217) (lf 11953940561512599404548) (lf 9076843046387410583718) (lf 11274616860)) (node (lf 88255274414894044026257412) (lf 1679437) (lf 17248919761) (lf 1925315))) (node (node (lf 40134925950983) (lf 7449485359) (lf 47834326425623) (lf 3195139)) (node (lf 7748434236364146507923) (lf 1531963) (lf 53332690051105) (lf 3293533)) (node (lf 51129505521685) (lf 56630687883271) (lf 136904835899593) (lf 1597603)) (node (lf 56627600613383) (lf 14832738445) (lf 67076786634802) (lf 14362173526)))) (node (node (node (node (lf 873787397950718084) (lf 16644923512) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335525) (lf 1712209) (lf 140754200477928)) (node (lf 110511187370117) (lf 11879653521) (lf 16846151899) (lf 3326235)) (node (lf 1237015) (lf 68723570810925) (lf 59930162274341) (lf 98965710602256)) (node (lf 53328528744465) (lf 360328107062231048) (lf 59930162339885) (lf 11275165736))) (node (node (lf 13221601413) (lf 10994736881380318609442) (lf 15101206733) (lf 68727664902236)) (node (lf 13892968591) (lf 32988905898004) (lf 12839492374438441746460) (lf 3211569)) (node (lf 963853893275631750) (lf 581699) (lf 61029808136231) (lf 13087473688)) (node (lf 1351717) (lf 745539) (lf 13503516619794991923246) (lf 13423370312))) (node (node (lf 13355786375) (lf 11879686309) (lf 14698569875) (lf 8255299679)) (node (lf 5570207763) (lf 409638) (lf 6376054863) (lf 3260747)) (node (lf 828750302635278484) (lf 13490495621) (lf 136904835916005) (lf 13422362652)) (node (lf 125906229469349) (lf 6241755205) (lf 1153052362330144976) (lf 16913031292))) (node (node (lf 40134925950981) (lf 16040452263) (lf 47834259308566) (lf 3293443)) (node (lf 29139004465171) (lf 12685107355) (lf 53332488618016) (lf 3178861)) (node (lf 3394345040695296950284) (lf 118211393167559) (lf 16712016041) (lf 15033720928)) (node (lf 96218610196615) (lf 6376005711) (lf 2023603) (lf 125359358771296))))) (node (node (node (node (node (lf 548883) (lf 138553498501216) (lf 548883) (lf 548883)) (lf 1035923583015338118) (lf 14027448519) (lf 1859763)) (node (lf 79790579942186610048679940) (lf 26941189333009) (lf 1108007568553951382) (lf 3326217)) (node (lf 10182728842672787832836) (lf 4094124085) (lf 141302345375905) (lf 3244399)) (node (lf 999903581619568782) (lf 127007083520135) (lf 893035) (lf 1925283))) (node (node (lf 1409392645) (lf 128104984289445) (lf 12396576851988690042896) (lf 2056315)) (node (lf 110512261243017) (lf 3557187603) (lf 1810525) (lf 3211559)) (node (lf 5838675991) (lf 139100905971885) (lf 130307766132933) (lf 123154966773776)) (node (lf 15100813457) (lf 110514274869385) (lf 15906676941) (lf 13087703092))) (node (node (lf 1105927) (lf 1532079) (lf 15101206673) (lf 141304224768189)) (node (lf 2951695242168969035784) (lf 99517816152213) (lf 16980386013) (lf 3195205)) (node (lf 17593863946260) (lf 1728707) (lf 135805726957799) (lf 126454038577176)) (node (lf 55528088969221) (lf 1925325) (lf 1076488969238724782) (lf 15301640259))) (node (node (lf 13355901063) (lf 11611185293) (lf 14765670548) (lf 17249050873)) (node (lf 10403094675) (lf 136901614280873) (lf 15101321431) (lf 3244369)) (node (lf 1270064574820999186) (lf 8412634141899923931268) (lf 15638257833) (lf 1925148)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 1153051262549885104) (lf 13422649416)))) (node (node (node (node (lf 1335429) (lf 136354743648356) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 14966972615) (lf 16712130775)) (node (lf 110510650499207) (lf 3288670225) (lf 6376104027) (lf 3277077)) (node (lf 10268876947) (lf 68723570860061) (lf 9445746397716005126304) (lf 3252619)) (node (lf 18143888220177) (lf 127008023044231) (lf 1941739) (lf 11274838056))) (node (node (lf 4630814725) (lf 6789194545579406164104) (lf 14027448521) (lf 1007707)) (node (lf 112161729937549) (lf 12148170899) (lf 68725987057741) (lf 3162411)) (node (lf 10268893331) (lf 4094042145) (lf 1062977070778040484) (lf 136349106503696)) (node (lf 319523) (lf 936859236700815496) (lf 139104127590605) (lf 125356405981236))) (node (node (lf 2617368583) (lf 1053944579064430754) (lf 5839151123) (lf 141304224522429)) (node (lf 7674566190327676371080) (lf 103915996881045) (lf 1826911) (lf 3211591)) (node (lf 88520954929289) (lf 42336097181701) (lf 9076870068535266394310) (lf 138548666662936)) (node (lf 55528894275589) (lf 1794243) (lf 17248936145) (lf 876611))) (node (node (lf 13745036271623) (lf 8707709976289488437388) (lf 1761367) (lf 141304157634784)) (node (lf 12013723795) (lf 136351858458792) (lf 1008928926708973774) (lf 3342675)) (node (lf 119859250946194) (lf 56630687899719) (lf 16712016101) (lf 12080930868)) (node (lf 56628003282983) (lf 15906480325) (lf 811091) (lf 123159664394326)))) (node (node (node (node (lf 1597575) (lf 136354877866086) (lf 1597575) (lf 1597575)) (lf 26391030841352) (lf 14966972559) (lf 141303956300009)) (node (lf 84122371432581) (lf 11879702673) (lf 14832853203) (lf 3277079)) (node (lf 12147957909) (lf 4094009373) (lf 15504023779) (lf 9663905808)) (node (lf 53328528777233) (lf 1646665) (lf 1941613) (lf 123156577386536))) (node (node (lf 13221568645) (lf 8560118009301034123400) (lf 14027448465) (lf 16846119099)) (node (lf 11745239183) (lf 32988906012708) (lf 12839366271999406604316) (lf 3309867)) (node (lf 118207768879239) (lf 4026925088) (lf 1892455) (lf 92369177608216)) (node (lf 1368227) (lf 630851) (lf 1957999) (lf 136351522422836))) (node (node (lf 9597689991) (lf 4094009381) (lf 1728659) (lf 1153060609606779068)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 6510338135) (lf 3162443)) (node (lf 101715631349897) (lf 13758963909) (lf 9076870068535266164902) (lf 12080021532)) (node (lf 99517413531813) (lf 5436448837) (lf 17248919729) (lf 16643981379))) (node (node (lf 13745036271621) (lf 7449468967) (lf 52232641372183) (lf 3227907)) (node (lf 1220629) (lf 4094124083) (lf 53332622934096) (lf 3211615)) (node (lf 51131384602653) (lf 98530627489893313900199942) (lf 136904835899561) (lf 13423108168)) (node (lf 6912598055) (lf 8707854109071898083468) (lf 2056439) (lf 15772336214)))) (node (node (node (node (lf 1089541) (lf 16912449643) (lf 1089541) (lf 1089541)) (lf 101716705222823) (lf 53331750412361) (lf 1153058410315186360)) (node (lf 110512261111941) (lf 797232803100295312) (lf 14967070875) (lf 3178789)) (node (lf 1677910035) (lf 68723570810909) (lf 59380406698052) (lf 9664225296)) (node (lf 6509830169) (lf 40136872591368) (lf 13429788191944845590572) (lf 15771959336))) (node (node (lf 11074183301) (lf 1433773) (lf 123709085556881) (lf 68727664902204)) (node (lf 927837190414786694) (lf 101716973740197) (lf 15101305051) (lf 3244337)) (node (lf 1253401) (lf 680003) (lf 60480052543558) (lf 109961363914776)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 16040911055) (lf 14362001475))) (node (node (lf 10134610055) (lf 12685025453) (lf 14832787653) (lf 8188182622)) (node (lf 1812127763) (lf 409622) (lf 12913153249393756520526) (lf 3293515)) (node (lf 828746454143238280) (lf 125907571875973) (lf 128108608659657) (lf 14362001436)) (node (lf 125905424130181) (lf 7315497029) (lf 1153052362330144944) (lf 117661166649416))) (node (node (lf 22541666230281) (lf 12819226767) (lf 51682885550102) (lf 3318163)) (node (lf 15944596496389) (lf 12819325083) (lf 141302345490641) (lf 3195245)) (node (lf 14966595727) (lf 127007486189767) (lf 15638012073) (lf 15301640227)) (node (lf 127005338443943) (lf 7449747535) (lf 2056419) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x198a412c36f08f1 0x17ac33148278c52 0x20ae1b7847e9053 0x74c11e81ed05b9) (w 0x19cc33c869f0d66 0x20b600486710cee 0xd9a140c281017d 0x119423385a50082)) (q (w 0x20be22a86330ca6 0xb7a418c0810295 0x138c1e948338bda 0x17cc23d483589d2) (w 0x194c3008466906f 0x20ee15182de9073 0x121424386110725 0x4bc099801c907b))) (q (q (w 0x12142fd848a907f 0x122e272837d090b 0x464420c35d08d1 0x211608082b89087) (w 0x16943d748478626 0x17dc32948498f72 0x21360d281609097 0x1b62427c11708cd)) (q (w 0xba43d048518e26 0x6940ad485385ca 0x215e2c0862490ab 0x14b242cc5a50a59) (w 0xe0c244485b8af2 0x217e273848690bb 0x1192430c5eb0cbd 0xbac3db486386ae)))) (q (q (q (w 0x93a429c8530f1a 0x6d40eb81dd101a 0x219e1c2848490cb 0x189242bc2e710ad) (w 0x45c3ab48698af6 0x21b6349812c90d7 0x144a437c35708d9 0xa8c15d48718882)) (q (w 0x21d608b878c90e7 0x196a43bc1170f6d 0x19fc34c48798b4a 0x1a6608b87b88cff) (w 0xefc35b86fb0dbd 0x183c310487b847a 0x44415782d290fb 0x2206088801c90ff))) (q (q (w 0x1ae611e86830d71 0x11e2441c45308cd 0x17c429148859052 0x1e5417287aa910f) (w 0x1a5638786949113 0x222e1d883e70765 0x7234dc6830d35 0x12223ecc7890fb2)) (q (w 0x135c27d488d870a 0x6d40db8234911f 0x224e2cb865a9123 0x198a44ac4e70909) (w 0x18cc25248978c5e 0x226e26485089133 0x177235bc6b70479 0xfb41e9489d87de))))) (q (q (q (q (w 0x20a423d489f892a 0x1dec3e0883e9143 0xa84170483f826a 0xfb41e984990c16) (w 0x1fa40f5846708d2 0xc4c15c48a3823a 0x1ea4453c2a3114b 0x39400e81190eba)) (q (w 0x6dc41e88a301ee 0xc7c320483d88a6 0x22a631488a38966 0x2202455c1c50579) (w 0x22a43d488818232 0x132c1f687ed08d2 0x114c3ae849507a6 0x93a456c1b70fd2))) (q (q (w 0x7fc10f821d04de 0x191c18988ab0f26 0x1f8c45487ed0c6a 0xf4c1b083ef07e2) (w 0x3a43d4860b093a 0x3dc020801d0222 0x1d74456846708ca 0x114c311861d107a)) (q (w 0x18341a287e90722 0x15342a58069036e 0x9be15182b8843b 0xb5a323c101114d) (w 0xfa419583b5006a 0x741ab846d0996 0x182422a845707a6 0x22ae24c860a907b)))) (q (q (q (w 0xd5c00e83d3055e 0x20f4234846706ba 0x80c11f82471102 0x43c00e483d85ce) (w 0x28c0ad48ad822a 0x22c60c68336915f 0x22ce20e806d0769 0x121a45ac36508d1)) (q (w 0x227c23348b788a6 0x22b6456889f88d2 0x12cc45cc6290c81 0x22f639988bb8636) (w 0x22b424348bf8e9e 0xa8c16e48ad88a6 0x230e0e282b69183 0x1916305864508cd))) (q (q (w 0x182a462c35b0a61 0x10ec1da48c78c6e 0x7ac46048c986ae 0x23362f686409197) (w 0x20f631181b71079 0xb72467c31f1171 0x11e2468c60b0542 0x214438248d389ae)) (q (w 0x235e2de88d5877e 0x198a46cc1990669 0x237616e88db8bda 0x199c45f48df89ae) (w 0x23862a5860d0c3a 0x1c52471c313066d 0x1c3c33b48e58106 0x23a600486b311cf)))))) (q (q (q (q (q (w 0x84a475c327049d 0xc9447548ed838a 0x2447386da864b 0xc5431f48e7877e) (w 0x62e0b7818a91d7 0x1482477c2a3056d 0x16bc29648f18bd2 0x23d60e2852291e7)) (q (w 0x6240c182ff0659 0x1a06341868091ef 0x1cca341c2af01e9 0x189c33148f98636) (w 0x23f6319860a91f7 0x98e2f282630bb9 0x187247fc3150665 0x16d2480c60d0a96))) (q (q (w 0x23fa131c5dd04c6 0x2141d04903833e 0x241e093847e920b 0x241a484c2a305c1) (w 0xa0c19b490789ae 0x532486c5e51217 0x183430e490f8202 0x244e08e814a9223)) (q (w 0x19de33c86770011 0xe7a33cc459118d 0xf7c31e48c7810a 0x245e1418334922b) (w 0x24663aa80850eb9 0x8f248dc1ff049d 0x109427e48e991d2 0x1ace359823c923b)))) (q (q (q (w 0x53248fc5f105b9 0x1b6c1df4921831a 0x248e036814c8db7 0x13ea492c26505a5) (w 0xa8416b4927833e 0x214040871a9253 0x24b62d8852e9257 0x19c633986710011)) (q (w 0x11f2339c19309f1 0x48c0a5492f824e 0x24ce07b81469263 0x53249ac1030299) (w 0x129c233493780f6 0xd141bf883c9273 0x15342a580690c1a 0xfb426183d2907b))) (q (q (w 0xe44229846908ce 0x67c27c493b868a 0x24fe1738622927b 0x24fa480c6671201) (w 0xb8249fc54b0c1a 0x11fa4a0c47d0be6 0x49c4a0494389ae 0x25161b487951283)) (q (w 0xfb41e9849911a1 0xe24229846708d2 0x1e7c2a681eb068a 0x23840f5860d128a) (w 0xd140db80691102 0xd94298454d927e 0x8fc480832a91a3 0x5bc0c34945848e))))) (q (q (q (q (w 0x251e2f9847c830f 0x21408e819f0295 0x114c44f821d090e 0x2204470860d0712) (w 0x15341a281b700d2 0x7210ec249107a 0x182422b82d70086 0x1a4440846708da)) (q (w 0x13344a28345036e 0xf2c1e084f11202 0x20f41a2821d0722 0x52a10ec0690492) (w 0x874101454d810a 0x87603481b7127e 0xb7241ec1c50429 0x233415c489f8bda))) (q (q (w 0x40418a82b891c3 0x251625988cd127f 0xa8c49f4949862a 0x252e0808146927f) (w 0x13ea4a6c4d709f1 0x67c487494f884a 0xd942364951810a 0x2556042814c92a7)) (q (w 0x1e524abc0851079 0x1134469495989ae 0x2576259875692b7 0x1ee24afc31b1171) (w 0x240446587571176 0xa8416a421d843a 0x258604b80ce9203 0x17924b1c6670c39)))) (q (q (q (w 0xbac31249658cce 0x25a6073818292cf 0x22b61a283891159 0xc0e18183010c15) (w 0x1bda4b5c28f066d 0x58a37bc3bf10a2 0xba43114851814e 0x1ed409a88ac92db)) (q (w 0x1a430681b712da 0x22b6465821d0a96 0x7ac17488df0f55 0x188c45688cb043a) (w 0x142a10ec54b0c1a 0x21410b454b89ce 0x232e1a5846c915b 0x1d824b7c4070a15))) (q (q (w 0x6443b049718202 0x25d6229846892e7 0x14824bbc18d0665 0x25ee15d89798be2) (w 0x25f62f283eb0bbd 0x3524bfc4830f55 0x145c2aa4981816e 0x120a4c1c60d0aba)) (q (w 0x114c244498589ca 0x26261b08464930f 0x1c8e042807f0e45 0x1b1a4c5c5150a81) (w 0x16ec43d46c78e26 0x17bc2a1498d8b72 0x22061a28880931f 0x44c0b1803505a9))))))) (q (q (q (q (q (q (w 0x264e08b82d49323 0x19524cac57b0fd1 0x18a432f49978b2e 0x1e9c3da88349333) (w 0x266e2198510906b 0x14424cec4e70a21 0x5724cfc43309ca 0x11a24d0c1610066)) (q (w 0x4540b189a3806e 0x269e01b846c934b 0x26a6306855d0c45 0x11f24d5c11705a5) (w 0xda42a1498f931e 0x26be263865a935b 0x26c6019803505b1 0x15524d9c5a50ca9))) (q (q (w 0x45c23449b580ba 0x26e630382d0936f 0x15624ddc60705a9 0x114c4db49bd8c22) (w 0x1a063408008937f 0x18f24e0c4e10909 0x18442aa49c38c52 0xcaa4e2c5170ab6)) (q (w 0x249416a49c7848e 0x27262828162924b 0xdbc4e5c5150a85 0x273e05c841a939b) (w 0xb54234835b03cd 0x11042b283b293a3 0x2756263846693a7 0x26924ebc5170a9d)))) (q (q (q (w 0x18a433049a58bf6 0x274e1c389d293b3 0x276e40c831b0ec9 0x27763f6831b0eb9) (w 0x277e32985ff0a65 0x812140c4190501 0x6e41584205836e 0x171e2c885c68563)) (q (w 0xe4a1cac3450729 0xd2428c4393868a 0xe461a283908a33 0x80a1b3c34306cd) (w 0x6dc1034203836e 0x16d62c785b4840f 0x7920f3c1b503cd 0x6d40f441e5836a))) (q (q (w 0x2786307861c83d3 0x21a24f1c60f0c45 0x161c2d149e58cda 0x16862c385a08b47) (w 0x7ea2cfc5870b3d 0xcfc22841fb835e 0xd5619d835488a3 0xdea1bbc33d06ed)) (q (w 0xcf41bc437b867a 0x7460d681d086f3 0x16f21a9c33b06a5 0x6b40e945bd8b12) (w 0x7560d681d483a7 0x2632417c3cf105d 0x6b4416498d8b12 0x19f633e8008905b))))) (q (q (q (q (w 0x2233ac6750011 0x1abc11e40098cf6 0x1abe358823c8cf7 0xefa11ec6b50479) (w 0x1b641df46b18dae 0x1b5e36e83be8d6b 0xefa36cc6df077d 0x1bb422843bf8dc2)) (q (w 0x1b7e37784508dbb 0x19ea228c6eb08a1 0x1c44358467b8e22 0x114638884508d63) (w 0x19d2370c7130dfd 0x1c4c35746758e26 0x1ad638986b48d5f 0x1aa2350c70f0d41))) (q (q (w 0x1c3c36446a98e1e 0x1b4638786d08d93 0x8f2004c7090011 0x1c2436b423d8e12) (w 0x1a2637d86888daf 0x1b2a348c6fb0d21 0x1bec36946cb8df6 0x1ba637d86e88da7)) (q (w 0x1be2375c6fb0de9 0x1bec33e46ed8df6 0x1b6637d86d88cfb 0x1a92345c6c50d15) (w 0x1b1434e46a58d8a 0x1ab636286ac8d3b 0x72343c6c50d0d 0xf2400e46c58faa)))) (q (q (q (w 0xd1e1a3801c8793 0x721a1c3430039 0xce400e46ef8fa6 0xd161a2801c8673) (w 0x721a4c3490039 0xf3c00e43c38786 0x1bd63c8801c879f 0x7237cc7c90039)) (q (w 0x1f7400e46fb8f7a 0x1c263e0801c8dff 0x72387c7cd0039 0x1f1400e47118e7a) (w 0x1cf63d3801c8e27 0x72390c7210039 0x6c1e9401d8eb6 0x1d6e3ba83d28037))) (q (q (w 0xf4a008c01107a5 0x1e1c3ad4017802e 0x1b163c386c487a7 0x1bba28cc1bb0a31) (w 0x1dcc19c46ef8f0a 0xd260dd83488673 0x1be237ac76d0de9 0x1ddc37d46f98f02)) (q (w 0x1bfe3c586fe8df7 0x1c3a384c77b0e11 0x1cd4388470f8f06 0x1c4e3be87128e23) (w 0x1c8239ec76f0e79 0x1d4c00e47198e32 0x1c861e2882e803b 0x14923adc1c512f5)))))) (q (q (q (q (q (w 0x221c15b4775838a 0xd741a34791838a 0x131c233846d08ae 0xc4c18a876a8f4f) (w 0xa9c15288e88f7b 0x15c41ad83b48f83 0xd40f347c58882 0x1f623e4c2d5124a)) (q (w 0x207400880170036 0x1f4e4bc82b68f9b 0x1f560ee82af05a9 0x1f7608781150de9) (w 0x2076220857f0765 0x11fc22783710ced 0x76c16a482f88f6 0xc5418d8756910f))) (q (q (w 0x25ee219850892f3 0x11b442784570685 0x27a61a5846a93cf 0x15644f5c5b70cc1) (w 0x12224f6c5ff0c4e 0x6f429149ef823a 0x7bc0fa88e893e3 0xfc13481e683df)) (q (w 0x195c30182d105a6 0x47c33b48e98cb6 0x225e269889693e7 0x196206fc0df02cd) (w 0x3fc0a641678c06 0x27de0f9898a93eb 0x1a024fcc13901e9 0xb7a4fdc07900e2)))) (q (q (q (w 0x1ae434082a9023e 0x71c0e081f103da 0xb7a4fec219042e 0x280608f89ff8556) (w 0x27ee50089fb13f9 0xb7a4fec4d309f1 0x18d432b4a038be6 0xc8c11e86c2940b)) (q (w 0x1b0e004868e8647 0x2c24fec4ab13f9 0x71c1a94a0787e2 0xd9a504c51f0a42) (w 0x133c3314a0b8086 0x150a506c4870c4e 0x46419c4a0f83e6 0x132c4314a118222))) (q (q (w 0x285608c84669427 0x285e27684eb0f99 0xb8250cc0f90cf9 0x14843bf4a1b83e2) (w 0x27ca0d6c1ad0366 0x27bc0a541b38246 0x219e09d886693df 0x161c2c6863f103d)) (q (w 0x28760c9876293e7 0x17d2446c13b1119 0x13b42424a1f8552 0x288e18d86409443) (w 0x1f62512c4b30ebd 0x1982513c1390276 0x9d43324a2984ea 0x28b607b814c9457))))) (q (q (q (q (w 0x168a517c2f305b1 0xf6c518c6b10dfa 0x28c2519c58704aa 0x28d612a8a318b0e) (w 0x28de139889f1451 0x149251cc67b0d75 0x1ac43714a3b805a 0x282251ec4270dc7)) (q (w 0x1b9436386b50682 0x82c16e4a3f884e 0x290628f85250be2 0x290e30883830905) (w 0xb72522c2550b45 0x148c33d820b0552 0x1dc419d83410dfa 0x291e2c38a310b46))) (q (q (w 0xb41a986810d99 0x71c47343538676 0x147c292858b0682 0x48c52381ad06a6) (w 0x2822473c4d301b6 0x1b845228a3f0b16 0x109e21386e50d8e 0x109c1eb83db1481)) (q (w 0x239c0a546c7872e 0xa2c1438423029a 0xff426986c700fe 0x83c1704287872e) (w 0xa1c27e428b8296 0x231a143c19f09f2 0x24a2363c33d0676 0xf5c52046e1837a)))) (q (q (q (w 0x1eec372c4271466 0x24a62c5852091cf 0x28bc34081bd077e 0xccc520830506a2) (w 0x3dc06d8123035a 0x1b1c0a6814b1466 0x4fc47380850842 0xa3c26983fd0412)) (q (w 0x67c27e84f9050e 0xa1e2de8660835b 0x17c42a148e78c62 0x290613982e2947f) (w 0x292633085b70bc5 0x18a431c82830cde 0x13c4314863d0b2e 0x231a525c4fd083a))) (q (q (w 0x1b0c0854a4d86f6 0x293e30888b68d87 0x6b60d6819f1495 0x262a528c0530a85) (w 0x1482529c27504e6 0x101429f4a558a2a 0x36c3404a578802 0x8440e3814d0296)) (q (w 0x29460288a5094b3 0x296e0e3802d0a45 0x28ea52ec5150a3d 0x107c36d4a3b838e) (w 0xf741f0852494bf 0x1bcc07c84ba94c3 0x298e36d86d70cee 0x299616b86030cad)))))))) (q (q (q (q (q (q (q (w 0xa1a533c3e11469 0x17a42c586b50e0a 0xa1e530852114aa 0xb7407b82f31201) (w 0x6f4108820b029a 0x136453382871203 0x6b4104813f091e 0x1c0a530c285033e)) (q (w 0x29162c38a450d72 0x29a62c685890cbd 0x2402535c3050665 0x24060cf8209027e) (w 0x198a533c89714cd 0x299e53385210bd2 0x240453383ff0cc9 0x6b4530890189f6))) (q (q (w 0x14545044a61833e 0x14c33083a10b7a 0x298c38286c90c62 0x1b2635a86db10f6) (w 0x147a504c6310cc5 0xd041db83bd148e 0xa2453083bb0676 0xf8428f43bd850a)) (q (w 0x29861c1854e948f 0x299e07b84a71105 0x197a536c51514a1 0x29be26c84fb07fe) (w 0x18fa494c5871251 0x1b0a538c59b04a6 0x52c0a680db0246 0xcca539c211038e)))) (q (q (q (w 0x29bc53982870c76 0x12cc25482b3033e 0x1d643a886291452 0x36c361463b8966) (w 0x29ce02183428ea3 0x29d60a380f71105 0x6b60d6863b0779 0x29c21dec4250745)) (q (w 0x1ada31dc59b11e2 0x1e4199867d0612 0x202c23380f7029a 0x47c22987c70efe) (w 0xa243b18a750246 0x24c2538c4a7050a 0x28745384a7580e2 0xac10a4a1d835a))) (q (q (w 0x20240a681f314e3 0x22dc33e861100f2 0x1f1c3bf811d023e 0x1e433e4a7794ea) (w 0x29dc145814b0556 0x1f1c3bf880b0d6e 0xc243b1428b94ea 0xa140cf828b0666)) (q (w 0x67c27c84cf0512 0x6c00b86f88517 0x2874145477f8022 0x1e410c41ad835a) (w 0x6b419a428b838e 0x287608c86fe835b 0x29ca0d6c19f0359 0x133c2424a73836a))))) (q (q (q (q (w 0x51c27c811d14ef 0x29de1b48a7694f3 0x198a53dc29b0bc5 0x18c43304a7d89b2) (w 0x11a41f684cc94ff 0x29ee2db8a7a9503 0x10dc2df83890835 0xd12541c4ed0172)) (q (w 0x67c19a4a858036 0x2a2638685bc950f 0x1d4434089fd077d 0x134c519475181b6) (w 0x17a433184f31496 0x71c1458a3b0a46 0x14c1fd84210ea2 0x11b41a5839f0746))) (q (q (w 0x2140a5814d01ee 0x1efc3bc82b30fbe 0xa2e0d687f10fea 0x1ada3a8c30b0665) (w 0xcd4545c2850512 0x12a453786d90ea2 0x532546c629095e 0x8440e3814b0d92)) (q (w 0xa241428a35050e 0x1b26258875e850f 0x13cc24784d9050d 0x1b2419a8a8d1202) (w 0xa1e3fa87bf0ef2 0x1b92364ca4b0669 0x134c3648335051e 0xa1c27c84fd07fa)))) (q (q (q (w 0xe5c0d687f10f7e 0x29b42de42878516 0x3fc33b870b14fe 0x1b6c36c887b01b6) (w 0x214210814b029a 0x179a145c289050a 0x159451786510c9e 0x14540a687f301ee)) (q (w 0x149428f81bd0422 0xa2c3ef842707ae 0x4fc141828f1466 0x1fd43df87790412) (w 0x134c27e841d07fa 0x1fec3af84a709f2 0xa1c25386c9066a 0x1c22108c1ad0fe2))) (q (q (w 0x1fdc00d8011002e 0x8440c9875e850f 0x2141d141ad835a 0x44449289d08423) (w 0xcca145c843055e 0x282443d44278612 0x289c50b84848d93 0x240646d82de8dcb)) (q (w 0xe7a4e8c60108c9 0x14542914a1786a2 0x28d626587cc944f 0x290a525c1f30429) (w 0xda42424a4388a6 0xe0c1d94a8d823a 0x10ec3e64a8f8aca 0xfb41b34a91885e)))))) (q (q (q (q (q (w 0x444549c46708d2 0xf2c2664a95801a 0x18e44ee88b8952f 0x18d432a4a99894e) (w 0x174c12783251537 0x10dc068829b052e 0x199c49d89e10172 0x11a401e8a990fda)) (q (w 0x2a5437d811908ce 0x114c243848300ce 0x6b43f487770c1e 0x174e042872300da) (w 0x24ee25584b11479 0x27dc49385b909f2 0x278448c85630fca 0x1fb4333807f0412))) (q (q (w 0x2143f387bb104e 0x1f8c0d685d3099e 0xd2c1cf45d3810a 0x244c243491988d2) (w 0x6b42e9860f08a6 0x2a6625384f89227 0x12cc27c4a9d88ca 0x2a860088366953f)) (q (w 0x2a8e233846907da 0x1b62511c4b31445 0x852552c4d909a6 0x27ee4fd8a7514b2) (w 0x1b6a52cc2850669 0x1b6a553c4d909a6 0x2a9c493841f112e 0xb8c1a8834d0366)))) (q (q (q (w 0x2aa621083a2924f 0x27ec1df4927924e 0x237426c84d3124e 0x27ee0d9814a924f) (w 0x1b6c555c41f09f5 0xd344fd8aa7112e 0x1b4452649fb86a2 0x7cc55484d9154e)) (q (w 0x27ee49381f113f6 0xa0c2f285b70cc9 0x114c54e4a4d866a 0x2aa626788dc953b) (w 0x199c3f688bb0eb9 0x2ab63f2856313c2 0xd2c463836913dd 0x183c2298a9d155a))) (q (q (w 0x2aa40f984cf035a 0x13ea2e9c9130ba6 0x108c27e4913899e 0x6e40da82d093df) (w 0x2ab61c78488953b 0x174a557c1190039 0xe1454245d3833e 0xc6c1994a8586fa)) (q (w 0x2ace22988429563 0x120a55ac319066d 0x2a1255bc37d09da 0x22dc244849f06ae) (w 0x44409c80f508d2 0x2ae65598453055e 0x2aba55dc08f0765 0x1d9c55c4aaf8222))))) (q (q (q (q (w 0x2acc00e4abd8032 0x240255ec60f157a 0x120c24484cf023a 0x22ec37f4abf8c1e) (w 0x127c1e384cc9583 0x3d455c8883116e 0x6415781110272 0x2af455984f11582)) (q (w 0x2af63078453111a 0xd140dc88fd07a5 0x164c32248fd8692 0x6415781111572) (w 0x2afc55e8a1311fa 0x114c5598ab7111a 0x9f410146458c1e 0xeca55bc5550a9e))) (q (q (w 0x1462047c08f088a 0xdc1d64ab98b26 0x4442344abd8766 0x174c32281ac957f) (w 0x2b060f982128c8b 0x183c561c57b0c39 0x2b1e08e82e2958b 0x174c0d686451589)) (q (w 0x191618289968ba7 0x1d7a4cbc45b068d 0x2b262e98ac59176 0x27ec27d841d1499) (w 0x2143fa87bf0ef2 0x1fec333819f0fe2 0x174c3ef81ad1592 0x2936333862093f7)))) (q (q (q (w 0x158c3f981f3124d 0x1efc3bc81ad13f6 0x1f7c042819f0fea 0x1d7a3bcc5d30fe2) (w 0x2b143fd49279446 0x119a564c5d313f7 0x17dc2fd86570596 0xb5a565c61d0c4a)) (q (w 0x79c1d68acd88c6 0x25942d686510822 0x210c2fe8acb0bce 0x10bc333861d0bf6) (w 0x132c2618287122e 0x6b433382091596 0x2b243bc85d3033e 0x6b60d687790af6))) (q (q (w 0x13ea1dec0810779 0x174e20f839b0802 0xcd23bcc4b30ea9 0x166428f4a5394a6) (w 0x124c2fa4ac9869a 0x2b3e35481fa9597 0xd9a568c31b0ec5 0xdb41cd4ad387de)) (q (w 0x295e52b84fa95ab 0xdda56bc4b30eb9 0x28e41484ad980aa 0x2b6e0fb82dc9473) (w 0x19f40d981f905c1 0x14fa56ec6b70d66 0x295c56fc3ff07f6 0xcec1a0851e94af))))))) (q (q (q (q (q (q (w 0xcec1cd87ba95c3 0xc40694ae3867a 0xa3419b4ae581aa 0x2ba6278866e95cf) (w 0x15262a484110725 0x2a7a575c35b03cd 0x4ac0fd4aed8326 0x35401880b095df)) (q (w 0x4540b1403181a6 0x9fc05f4af1813a 0x57213fc1850306 0xfd40584af3821e) (w 0x33c06a82610072 0x98620783948073 0x194a57ac50508d9 0x131c2364af78cd6))) (q (q (w 0x2bee2d2865295f3 0xdc57ec609136d 0xbf40b749919322 0x2c0609a885e95ff) (w 0x147a4dac05b1369 0x24c1a34b038b2e 0x121c2078392960b 0x183c22d8b078912)) (q (w 0x2c2e09981609613 0x219a586c08b0346 0x14a40f34b0f899e 0x1640b14b118086) (w 0xd745754b1382ba 0x2c564dd853095d7 0xb5458bc92503cd 0x16a40f0852e9633)))) (q (q (q (w 0x153c10e85509637 0x2c7e28b852e963b 0x14b2590c56f0c3d 0x11b2591c55d0a2e) (w 0x44437a4b2595d6 0x199c5904b278232 0x157428b8b1c9643 0x157430f4b298c1a)) (q (w 0x494340461f8c1a 0x1b6c1df882f0242 0x16944258b20905f 0x2c8622984649097) (w 0x1192595c9251621 0x2c9416a4b2d86b6 0x2cc622085e6965f 0x1c7a599c4410a21))) (q (q (w 0x24ba59ac14b0102 0x182a59bc33f067a 0x1042334b398a2e 0x64c27e4b3b88ca) (w 0xb4c1578a72967b 0x67c0a34b3f85b2 0x2d0e59b87be9683 0x1e3a5a2c0e70671)) (q (w 0x158c2be87cb141e 0x17d25a3c341067a 0xd0419f8b498546 0x13e25a6c6291697) (w 0x4545a24b4f8332 0x2d4646987be968b 0x46a5a9cb4508cd 0x119c23280e70082))))) (q (q (q (q (w 0x28445a2849b0942 0x2d5624d84a108ce 0xc4c5abc1990665 0x2d6e535865896b3) (w 0x165c2d2851f0f8d 0x1d625aec3410676 0x2b843e34b5f8332 0x2d865ae865295c3)) (q (w 0x2d8e24d84a30cd6 0x1d625b2c1a70a15 0x111c2874b67832a 0x18a42fa4b698cd6) (w 0x2db645d875896d7 0x56a5b7c37f0a9d 0x148c3e34b71812e 0x2ac084817c96e7))) (q (q (w 0x2a2c14786890d22 0x1c00187cf0ee2 0xcf44694b75876e 0xc6c3ac4b77867e) (w 0x2db65b687da96f3 0xc1c09686950d65 0x143e787711076 0x114c5a94b7b800e)) (q (w 0xb4a5bec4a716a7 0x2dd45a2878f05ca 0x4b416f82a116fa 0x1dc411e83230d2e) (w 0x59400380050f9e 0x2dec3d283050f7e 0xccc19a8253146e 0xbe450f4b75827e)))) (q (q (q (w 0x2df61a0833f16f7 0xccc5be8b7916e9 0x1f0c5bb87c316be 0x25be272896e96eb) (w 0x11f2530c61114c1 0x56a5bcc33f067a 0x2dfe5a2846d006e 0xcec19e806d073d)) (q (w 0x2de408e8b7e9703 0x2dd45a987bf034a 0x29c1cf87ba96ff 0x56c0ae82ef00da) (w 0x2dfc19c80e713ce 0x1dcc19e8b79023a 0x2d4c3df86150676 0x15425a9cb75034a))) (q (q (w 0x4419c4b7f8436 0x2e162198b838036 0x1f6c5c3c95f0eb1 0x2d4c25384c71713) (w 0xcf41cf4b5396ea 0x18442444b758676 0xd0419d88f49717 0x2e3e13481e4971b)) (q (w 0x21725c8c0a702bd 0xcf4507485d8c22 0x10f45c24b938682 0xd0419d8522970b) (w 0x2e5e1ad8468972b 0xec25cacb950f8d 0x132c32b4b998706 0xa8c4224b9b85fa)))))) (q (q (q (q (q (w 0x6f40ee8b94908b 0xb4c16b82f3172b 0x64430a8333060a 0x2d4c5cec7590e76) (w 0x1d62078c0f101ce 0x211e3d282a3108e 0x3c65a9873b01e2 0xb4c16b81db05e5)) (q (w 0x191c3d24b9f9422 0x5bc18082fd173e 0xce439d861516aa 0x3c63ac8b5301e2) (w 0x11a45a9c0f71681 0x4741c4851906ca 0xc0c27684870906 0x2cec265816f0022))) (q (q (w 0x2ddc3df860f08a6 0x195a181c3390fa2 0x131c59d860115fe 0xcca28cc3390cd2) (w 0xb5c3d28aff8626 0x2e8619c811514e6 0x2e84234845316a1 0x1d640b7819905fa)) (q (w 0x1f0c181873b022a 0xce419f833d0a32 0xc0e07887d716aa 0x2d54181830102dd) (w 0x121c20784888603 0x121a28cc60f0607 0x131c3e14b518c1e 0x3b407985189743)))) (q (q (q (w 0x220a076c7d10036 0x3b607684cb01ce 0xb4a28cc1a3115d 0x2ddc5d048af85d2) (w 0x1efc07380f308ce 0x2840ac40ed81da 0x2ddc3e14ba18346 0x2e962b489109747)) (q (w 0x1f5c5aa80ed0601 0xfb423440ed81e2 0x114c54088828603 0xc061808466974f) (w 0x2d0a540ca8108cd 0x24fc3d28a11174e 0x178249fc7db0eb2 0x2d343d24ba78b82))) (q (q (w 0x5bc17e88af1753 0x2d14540860901e6 0x3ce3ed893f0e76 0x22be3e58b930f1d) (w 0x3c43eb8b5501e5 0xa3c19a40f381da 0x1f2c2db853e927f 0x2e163e88b84968b)) (q (w 0x209a580c4531601 0x2e4c3e54bab899e 0x18342b1861c975b 0x2e1e2538b86975f) (w 0x2e145d5866d0a12 0x2ece2ae89109763 0x3ca5dac3830f7d 0x3b43ed8b551762))))) (q (q (q (q (w 0x1efa076c0f10fae 0x131423640f189ce 0x2d56229848281e7 0x2ec62418067090d) (w 0x4ec5dbc38b0909 0x13245ddc0171773 0x183c2298bb0977b 0x2f0617589e2977f)) (q (w 0x8ca5e1cbab177d 0x258a5e2c06d053a 0x2f0c3ed8bc78c1e 0x5a5e1cb4701da) (w 0x1224242840908b2 0x19430783b31116 0x19b430e4bc980b6 0x14ba5e6c60f1797))) (q (q (w 0x1942444bcf8b4a 0x16ce2d981e497a3 0x2f4e19f833d08f1 0x14225eac2c90a5d) (w 0x13a42844bd7899e 0x16942d5836697b3 0x102421e801697b7 0x2f762868513093e)) (q (w 0x2f7e0d281330311 0x2cd60c681a71669 0x2f7c5f0cb370e75 0x5bc27480bb05fe) (w 0x1f4424d84c5002e 0x2f725efc7c30026 0x1f4459b873b034a 0x1efc3e1866d17be)))) (q (q (q (w 0x14b25eec0ed1786 0x7cc4604bdf86b6 0x2f96093814a97c7 0x2f0c5f3cb770f7d) (w 0x135c4134bc397ba 0x182432782d297bb 0x2fa608b89b708da 0x119c2538b0f09f1)) (q (w 0x3b40cf8b0f88a6 0x2d0407b8b770f7e 0xaa451c4beb8e76 0xccc16f8a4104a6) (w 0x1eec3638081066a 0x1f3c3b8814b17d6 0x284a5f5c73b033e 0x150c3e54bed88a6))) (q (q (w 0x18d4251816e97df 0x132c5db80168947 0x1f442d28b5b0936 0x19bc0cf84a3023a) (w 0x1efc39d8beb09e2 0x3b40098bc316ee 0x2df4522851e97d7 0xcd41998a37062e)) (q (w 0x18e43ac8beb0f8e 0xd0419d87710cde 0x2f0c0cf84f1076e 0x128c5ad4a458e76) (w 0x19bc2d580130996 0x291424f84ed002e 0x3b43e8873b033e 0x2ddc3df84f11786))))))))) (q (q (q (q (q (q (q (q (w 0x5f421280aa948b 0x2c3c25387bb09fa 0x1e940848117109e 0x1adc34786890626) (w 0x28dc5be8253047a 0x1f3c3b883350666 0x5941db80070006 0x1efc3ac8453027e)) (q (w 0x2ddc52280ab96be 0x11bc055410981da 0x59630086568157 0x5a055c0ab01d9) (w 0x126c233417d9736 0x2ac5f3423d8942 0x1a2659b81ac8157 0x129c59b8b210f7d))) (q (q (w 0x4c251468f89f2 0x5bc276817c948b 0x5f600987d1093e 0x195424d83f31775) (w 0x2d82587c7d10cae 0x2c3c17e816f0936 0x2db4522817d0026 0x1cec5a180ed0212)) (q (w 0x213c5f040ab8156 0x9b40b783290942 0x128c32b865305fa 0x65419a4109898e) (w 0x12861c383b082fb 0x3b4009866b0211 0x2ef2084c0ab0f86 0x2b82522c4e70936)))) (q (q (q (w 0xe2c2cb80170b5e 0x4ec17e84850cb2 0x4c27384a302de 0xbf65b187d1148a) (w 0x128e2fb86011761 0x1f0c08482fd0f7d 0x229a084c0ed0156 0x2d9c19942fd81ee)) (q (w 0x142c18d84470e3e 0x127c3ed81a50eb2 0x644199449f8936 0x1d64522c31b0b5f) (w 0x127e3ed849f0e76 0x142a570c4e710cd 0x131420e82db166a 0x5c2fa8ae30a86))) (q (q (w 0x1eec1c586290f96 0x2ec443384850c22 0xcfc3e8833d08a6 0x2c3e09d84e70682) (w 0x1efa59ac41d15c5 0x9ba587cb37161e 0x3dc08b87a512f2 0x2d86587873b16bf)) (q (w 0x24c5b0813302b5 0x1f6c587873b034a 0x2ac3e18109093e 0x2de43df4b6181da) (w 0x2d9e08e813716c7 0x2d9c5c08b5f02b5 0x1eec587873b034a 0x4243ed849f16c2))))) (q (q (q (q (w 0x2ae05587c301da 0xeb422b805d068d 0xd6c59688c5006a 0x1b1c3dd84410f8a) (w 0x28b423340ed8ee6 0x2cdc3df810988a6 0x6340d3871f0102 0x774462849f8f76)) (q (w 0x69439d80ed0f1e 0x19ac41387da81db 0x28b62858513099e 0x2cd2587c0171709) (w 0x2cde5168b358882 0x2d7e08b835b08d9 0x213a076c0ed166d 0x127a5b0c0ed0c0a))) (q (q (w 0x2d8439d8b37165a 0x28b2076c0ed0c0a 0x107439d871f0352 0x2dd457180850106) (w 0x15cc457449f8f76 0x3b60768b378ab6 0x3d25b0c1a51459 0x4c408682af08b6)) (q (w 0x2de60d2873a96db 0x28b419f833d125e 0xbd41274b7d8882 0x1a7c14c82950cf6) (w 0x16dc13b81d10bc2 0x14fc2a1859704b2 0x1e3c2bf85230a3e 0x1efc54787cb1726)))) (q (q (q (w 0x1f443b9833d16fa 0xcec00187cf0ee2 0xbd622082b30682 0xce4508845708cd) (w 0xbd401b8095151f 0x21725bec0ed0f8e 0x4743df8b8188a6 0x1f2c39d814b125e)) (q (w 0x2df43c78b9316c2 0xcfc19e82f500da 0x28b40c680ed0f8e 0x24bc5da42f58882) (w 0x15940d283ad0e76 0xcf43c78b930f96 0x2a3a5b0c441067e 0x15fc1da8095013e))) (q (q (w 0x110451682f516c2 0x10a40408b7885eb 0xedc1dd86a30dd2 0x127c0e843bb89e2) (w 0x96420e8a2d0776 0x148c28f8ae3073e 0x3b43e382f50f76 0xd0419d8003067a)) (q (w 0x63455840ed8566 0x3b426387db0eb2 0xeee00b8b8285eb 0x2a6a24fc195066d) (w 0x1f445874a2d8b4a 0x2e22547c3e90866 0x1f6a54dc4a70cd6 0x2a6c28884c71756)))))) (q (q (q (q (q (w 0x3b417a84bf151e 0xbd63e883ba81db 0x2e5a1ddc137176d 0x13a42854a8f88ae) (w 0x4d408e8b629537 0x133c23c80f0961f 0x9fa078c33f067a 0x56c02b840d0192)) (q (w 0x3c42858b0f0306 0x3dc080873b034a 0xa8c05583130572 0x32607687a50eb2) (w 0x32426386290fb5 0x32607687a51696 0x3b61a0833f16d5 0xfac23286010ca5))) (q (q (w 0x158c5d640f187ce 0x1036093883a84ff 0x188a587c4591761 0xfa4078456b8ad6) (w 0x2d2e174887c81e3 0x2d225b0c9e10f7d 0x15525a4c7a50c52 0xe0c3078ab71792)) (q (w 0x22345084b638ad2 0x1e3c0d68453172e 0x25b4311873b05ce 0x11bc2bd80c90f86) (w 0x2d343ed4b6b8c1e 0x2dac3d289e10cce 0x29c3e44b4d8af6 0x2dae0648ba28f93)))) (q (q (q (w 0x2d365a68b798f7e 0x2d1c307896d1751 0x1f0c5f386670fb6 0x2d1c30e8b7d8192) (w 0x2e160f988de9707 0x1f0c5c1860d0f96 0x1894175878f0192 0x2df45b08b4716fa)) (q (w 0x2df65f08b47968e 0xbb44f14b6196c2 0x2e0e5be87bf168e 0xc6c54586910215) (w 0x1d441998335029a 0x1c00187cf0ee2 0x1f6c0cf8b830566 0x3243e18b610cce))) (q (q (w 0x2d343dd80850412 0x1e13f8b470e76 0x199c1738b490fb5 0xd0419f89e113c6) (w 0x1e3c2be8b7d0f7e 0x29ac5cf4007800e 0x1f0c0cf813f0542 0x2e72085c0070192)) (q (w 0x1c3eb8a11027e 0x1f3c3b88a3884ff 0x94c3ac8309146e 0x1f0c0cf8333066a) (w 0x2d6c253891d0192 0x1f0c363819f16ba 0x1f6a348c6030192 0x42c13f869101da))))) (q (q (q (q (w 0x27e2076cab30f76 0x28440768339055e 0x2dca076c4530156 0x2e5c3dd410b83ba) (w 0x2e543c786890d8e 0x9fe22980c90f86 0x1eec57583850761 0x1a243638b3703c2)) (q (w 0x3b406487c30f1e 0x3dc0a6806d0216 0xd0419d81bd04fe 0x42e06487c3033e) (w 0x129c26784a30949 0x10bc27e84fb05ea 0x25444583b3083a 0x1f0c05583850afe))) (q (q (w 0x2d1213fc4530192 0x2ba42f385e30ace 0x1a9438185a30c72 0x1c7c12c81d1053a) (w 0xef42918597083a 0xcf43e3851f15c6 0xedc1a0833b0006 0xacc00380c90f86)) (q (w 0x2fba003c7bb0412 0xa7411981eb0402 0x2dd41de806d0e3e 0x9fc3dd8007166e) (w 0x67c1a0833b067a 0x42c07680c90f86 0x17e42678bb0800f 0x1eec1ad88c50d1e)))) (q (q (q (w 0x1e3c34486c7166e 0x1f0c0cf810b000e 0x2d0c07684530192 0x3b65ac8758800f) (w 0x211a085c0f704dd 0x22cc27e4007800e 0xd6c1d641d1829a 0xdf4217857104ff)) (q (w 0x2cdc0de85348d13 0x11a43d280f710e6 0x114c003873b137e 0x1a462e185de8d1f) (w 0x1a960648b590f85 0x2d9c24284cf169d 0x1a943d28b6d0792 0x3243e180ab0ee6))) (q (q (w 0x238a352c0070e76 0x2db414187a50332 0x104420383390bc2 0xd9459b86a50716) (w 0x1f0c05585a50d1e 0x1cec3ac84a70192 0x132c26182f5000e 0x178414188d88717)) (q (w 0x1f0c208840716ba 0x2a0c3e5468f8192 0x1c0c34380871726 0x96421285a30e3e) (w 0x147c5ba852315c6 0xcec0028003072e 0x3243e183b70682 0x2db419c4003800e))))))) (q (q (q (q (q (q (w 0x1e3c5c687a5157a 0x10bc1d98093014e 0x2ac34780030f76 0x1631c80070e76) (w 0x21e2bf8565115d 0x1eea055c2090b05 0x1f1c00280870006 0x130c17a86390716)) (q (w 0xeca001c7590996 0xc5bc400586fe 0x21e08a88b48007 0xe0018b870fb5) (w 0x154217ac3930905 0x3b43e1433b8406 0x45c44140c98192 0x1cec06487a501db))) (q (q (w 0x2dac3df8003000e 0x1e1ad8b208007 0x14b2064c459090d 0x2e3c29643418c0a) (w 0xed21c5c6050a62 0x43c54743b78882 0x1a1e33588788a3f 0x1e42347c5630c45)) (q (w 0x131c23246a5862a 0xdc020815e8d8f 0x1cee267850a8e3f 0x1dc60ee810d05a9) (w 0xeba3e4c7c902bd 0x20dc17047cb8132 0x121c1c789968f9f 0xb4241bc611090a)))) (q (q (q (w 0x8da423c1dd055a 0xe52457c1ff052a 0xeb41da841100ba 0x154c30883909167) (w 0x10c0f248b58aa2 0x996296826511b3 0x194c2ff89978a5e 0x27e633385a510f2)) (q (w 0x1c424e7c431139d 0x1d2c00880170036 0x115c08886829423 0x25a607289689473) (w 0x5a17fc2ff02dd 0x2282571c42d0872 0xb041584aeb824e 0x1f0415c42b181d2))) (q (q (w 0xbfe17f81828583 0x190a3e0c4c510c5 0x190e18e82b704b2 0x22e2431c4d71141) (w 0x4644434b37894e 0x2d0e0cc8a9e910f 0x1c1a5a2c5970a41 0x6a406a4b478da2)) (q (w 0x218423d4b49888e 0x2d3626380ec90c3 0xb525a7c4c70ca5 0x6c416e4b5d8c12) (w 0x78449641af835e 0x2d862298b968363 0x1b725b3c3df0735 0xba43104b6b8dae))))) (q (q (q (q (w 0x188c2fe899296db 0x2dd626b866296e7 0xa2a5bcc2e51741 0x63c0a6428b88ae) (w 0x2e0e208839096fb 0xe1c2aa4b878aa2 0x18343474b898402 0x2e3609387ce8d1f)) (q (w 0x232a449c3051125 0xa4c4c048cb81ee 0x131c0b289d49303 0x2e3e204851282cb) (w 0x12ea5c9c313056d 0x135c49e4b9587b2 0xfec2f588d2927b 0x114c4ea4b9b94de))) (q (q (w 0x2e7e03683a2973b 0x2d425d0c0f710e5 0x183458e4b5188a6 0x217e307885e963b) (w 0x212a5d1c60d1671 0x159c457484b8cce 0x1dc61728770915f 0x1c825b9c2e916e5)) (q (w 0x6414547218986 0x2c260098b088517 0x27b24f3c11713cd 0x94431d49ed8bee) (w 0x2a5e1e08a968c77 0x155a597c925165d 0x1dc22a9c5530bf2 0x115c54a4557855e)))) (q (q (q (w 0x27e62b789f88ee3 0x23d254ac1c510e5 0x3fc50c48f58a2a 0x239439f4a19835e) (w 0x73c15d47238e46 0x2ea61f7865a91cb 0x27325d6c41d0741 0x2cac4c94bb583e6)) (q (w 0x18842fd85fd136e 0x11f2595c2e9022e 0xdbc5dbc44f0242 0x2ef617b82dc9777) (w 0x247e13a891f0a81 0x2f0e021852906cd 0x14545e4c36f0a7d 0x2f9e093814897c3))) (q (q (w 0x196a3bfc80d0efd 0x1422193c5ad064e 0x48423d4beb8882 0x2fc61b7847c97df) (w 0xb825f9c88108cd 0x7525fac1290556 0x2c5c4c941d584a2 0x4cc0ac4b17822e)) (q (w 0x4cc097871297ef 0x2e3e5c7850c97f3 0x2b9a5fdc4930db9 0x1440964ae78336) (w 0x1dc25fec2df05ba 0x12123eac1110faa 0x12125ffc06500d2 0x1f2a600c05900ba)))))) (q (q (q (q (q (w 0x20cc33047cb86ba 0x301636a83789807 0x6bc26d84dd10f5 0x10fc21a8010980f) (w 0x13ec1ec84f89813 0x26360d7898c9817 0x19c20f7c1af03dd 0x6bc0044671835e)) (q (w 0x19d60d786748013 0x19da340c1af0d01 0x6bc33e4677835e 0x1ade0d786b68cfb) (w 0x1aca35cc1af0d71 0x6bc33d46b3835e 0x1abe0d786ae8cf7 0x21ea364c1af0d91))) (q (q (w 0x6bc545487b835e 0xc8e0d783229517 0x298a1a9c1af06a5 0x6bc3614a63835e) (w 0x6ce0d781b28d87 0x20ba56ec1af15b9 0x6bc160482f835e 0xb063078a4c835f)) (q (w 0x1aae33e86ab03f5 0x2e54379c6d70de5 0x303633e86b6972b 0x303e2de86770e0d) (w 0x2094469840306e2 0xa36146887a9823 0x304e3f684250e61 0x99c2f0841901a1)))) (q (q (q (w 0x9742f04c158b5a 0x19c43424c1784d2 0x19f435140898112 0x135c332468583a6) (w 0x4400b87128d47 0xe6a60cc8030036 0x230260dc41f06d6 0xfb45d44c1d83ee)) (q (w 0x246e0db891a9753 0x30040ad4c1f8aa6 0x1bc425b4c21826e 0xe4c24244b78d62) (w 0xac34246b1906e 0x11e2342c2b70572 0xca2611c4dd06d6 0xada194c23f048e))) (q (q (w 0xe3c2aa4c258396 0x1b6a613c6110402 0x16f2268c4d509a2 0x45423644d584ea) (w 0xcc1d74c2986ba 0x11aa615c35d08da 0x71410c4c2d8232 0x163c2ca8654985f)) (q (w 0x30ce25987669863 0x2bf261ac05d0721 0x45c58982d3167e 0x16441138b7e95fb) (w 0x2145f34b3f8b26 0x1b6c368837896ff 0x30e6297880c986f 0x2f7a61dc98d0cc1))))) (q (q (q (q (w 0x85a5efc5930b1e 0x114c17a4c3d83e6 0x242217ac60f177e 0x163c5a7490983e6) (w 0x43c3624b4f8b2a 0x23b60f988ec987f 0x2c5a595cb2b0c49 0x15e45ef4c419086)) (q (w 0x31160ce84fc9887 0x2e32623c3690aa5 0x7ac30887f709ae 0x164c2c885530a9e) (w 0x30163408c04971b 0x24ba624c1c50f69 0x3062625c2e10be6 0x16543294c4d963a))) (q (q (w 0x23642964c4f8b1e 0xd9429948d98a5e 0x314e094847a98a3 0x315608681130d89) (w 0x62a62bc38710a2 0x3166009806700c6 0x4c03280610315 0x62e086816e80c3)) (q (w 0x316e098810f02bd 0xcc462ec31b0ecd 0x177433588210506 0xa7c2c8858f088e) (w 0x23da62fc2490486 0x182630c06700c6 0x1844196820309de 0x9342c8854f0aa6)))) (q (q (q (w 0x317c2c983d1079a 0xf4462c40618492 0x318e124824d065a 0x68c48081270e95) (w 0x104073834498cb 0x31a626b8aea98cf 0x4740c28c670a31 0x1d2c05183b51286)) (q (w 0x22d42228c6518d2 0x135c27781eb18c6 0x1e1c2c8846f11be 0x200c2c983d1079a) (w 0xda4121829f18be 0x924126832d00c2 0x18441c7833a91bf 0x9242c888df0fee))) (q (q (w 0xcc2030c0610b26 0x3174410433b8506 0x176c19d83051862 0x1d9a030c0610bb7) (w 0x219429748df8332 0x163c1268249101a 0xa8416848658b26 0x86c19882dd060a)) (q (w 0x18414181eb043e 0x49c501892e8437 0x1d2c1728c56843f 0x63463088b5043e) (w 0x18441b487f7066a 0x164410d85510aa6 0xa0c2c983cd0492 0xc4c3b3421b80c2)))))))) (q (q (q (q (q (q (q (w 0x315e14183311863 0xd1210dc21b0f6a 0x1d2c089810d18c6 0x1ed416c87670322) (w 0x164459f85591862 0x8b411085930f0e 0x86c1988305066a 0x1ed2110c28300c2)) (q (w 0x89c2fe82d11862 0x8b419883050442 0x86e03082830436 0x2cea110c4530d8d) (w 0x182113c4c708a6 0x22143fb40618ace 0x86c267838f045b 0x2aa410d4b3f86d2))) (q (q (w 0x16442c9855103d6 0x2cfc1c880610c22 0x1842a94b3f879a 0x7ac46e40618b22) (w 0x18610d84cf00c2 0x8b261fc115187d 0x1841b48b3f0706 0x3092030c21b099e)) (q (w 0x6543b3421b8622 0xa0c19a829d0e5a 0x2cfe14e872c845b 0x26aa612c1910ecd) (w 0x2cfa62fc30505ca 0x11dc1714b3f8336 0x1d2c59f833498c7 0x8d259fc28318be)))) (q (q (q (w 0x1d2c1728159058e 0xb7c0c6811d024e 0x2cfc1508283066a 0x315c3da87f70676) (w 0x2445f3874a858f 0x26c416c86c501ee 0xb1c036822b044a 0xcec1828b3f055e)) (q (w 0xb1e62b87b50fee 0x6443a582e502c1 0x4d43a549b1831a 0x1ed43b381911362) (w 0xb1c62b8283066a 0x1cb4050874a858f 0xcd43b381950322 0x1ae2163c283058e))) (q (q (w 0x20924d8c3070622 0xcac1684b3f9052 0x317e22987f698af 0x2a9a632c0a30765) (w 0x145456f4c6b8cee 0x14d4373880d0852 0xbc1a583d70cee 0x8641cf81f5037a)) (q (w 0x2145dd8905042e 0xdbc14187d10b1e 0x30f20fac061102a 0x205414186e7810a) (w 0x3122636c7e900c2 0xd2c29a880d137e 0x163c10c839f037a 0x20541418ac09893))))) (q (q (q (q (w 0x272c61c4ac180c2 0x312456081bd041a 0x205414185930b1e 0x2252106c7e900c2) (w 0x1d2c09a820d06d2 0x317445c420d98da 0x209c267850b094e 0xa7c3a581a3088e)) (q (w 0x1fdc0fa82490486 0x19ac41087e9041a 0x16442c784470bba 0x90c14f80c11006) (w 0x7d6163879f0492 0x8360f98a3f05b9 0x100c1bb86810da9 0x12401182ab08ee))) (q (q (w 0x83410982e30cc2 0x7cc4138c3d05ba 0x20840fa83970c52 0xa7c22385dd0cd6) (w 0x92412185910b1e 0x2054163879f1006 0x7d63e8828300c2 0x18440a820d0f3d)) (q (w 0x2a1c3a54a3f858e 0x111451f836918ca 0x924121829f0506 0x21b20fac1f5058e) (w 0x1d403e82ab0cea 0x7cc61e82e305ba 0x1fa43e8846f0dce 0x18440a879f03ea)))) (q (q (q (w 0x832436c283058e 0x21b43fb8a3f86de 0x18440a81f50fd2 0x263a0fac2c70f3e) (w 0x1212163c3750256 0x17f4168486d826a 0x2b060f982e2931f 0x23720fac5db03e9)) (q (w 0x176e0f9820d18c6 0x8125e8c06917a1 0x1840fa8249045a 0x7d635c870c80c3) (w 0x8162c9858f0a5d 0x2952116c8df09f1 0x1842ef4c39838a 0x18fa624c58f0b22))) (q (q (w 0x199c6244c5d8c52 0x318c413882098c7 0x278c3fb8c6589ae 0x1e7c5f187b498db) (w 0x205463682eb05d2 0x31b62c98591163a 0x31b4637c66d1005 0x2dd46374c6d9892)) (q (w 0x18a4311860f0fee 0x31c663188211892 0x1ed4639c31511dd 0x1e7c5ba81ac98eb) (w 0x31c4636874b05ce 0x31b663188210c52 0xac449cc9391171 0x1fdc229860b049a)))))) (q (q (q (q (q (w 0x31b43da831518ca 0x31c430c85950a36 0x312463185931042 0x182c5ba8c5e8563) (w 0x31c430c8595057e 0x318c41086291892 0xac440682050b26 0x203410281bd18ea)) (q (w 0x31bc63188210562 0x6f415e42059892 0x20942f78bc88563 0x312648982f48c33) (w 0x1e7a62fc4cd08c9 0x1fda631c2050afa 0x20544ca8c63176a 0x8142b7880d0ac6))) (q (q (w 0xd44291499590fa 0x30cc4104c65838e 0x265433688030cce 0x19b440184d7045a) (w 0xa8415b4c6d932a 0xc540e284530c16 0x164c2ca81ad0f6a 0x19b4401861718c6)) (q (w 0x20344ca86671042 0x31b43fb82050ade 0x31661968c588c2f 0x133c09a84850726) (w 0xf441e6824d0492 0x1fdc30b874b0cc6 0x199c410862918da 0x8142b1857b132a)))) (q (q (q (w 0x223c62487f68c2f 0x10742bd83cd033e 0x185c30d85910bc6 0x158c3a580610b1e) (w 0x66c19a4995840a 0x111c3968c49851e 0x1e7c4ca880318c7 0x163c2c8857d0bc6)) (q (w 0x81430b861b00c2 0x18c1c9461b8e96 0x158c5f18814932b 0x1ed410282eb0f3e) (w 0x81630b861b05d2 0x1fda30bcc3309f9 0x186e08e8127112a 0x51a619c4850fed))) (q (q (w 0x16e432f4c6d823e 0x67c30b4c6f89b2 0x31d609387f698e3 0x2ba6102863915d1) (w 0xe841b4836f1865 0x309c05f88f69867 0x30cc40a81270fee 0x2040cd814b023a)) (q (w 0x13fc28384470e5a 0x9242c885e1083a 0x1842c9858f079a 0xe841b4861a89ff) (w 0x18ec60645078296 0x276419a8a010b76 0x186e3a887d10b0a 0x141c31dc07b00e6))))) (q (q (q (q (w 0xd9c00f861a8a0f 0x29b41e3845308d2 0x53407b880d0296 0x18ec0a58c75072e) (w 0x136c23c463b901a 0x18ea619c36f089a 0x159c2b98815184a 0x1bf227fc80309fe)) (q (w 0x1684514863b8cf6 0x18fc19b83e104aa 0x1d4431485851172 0x276429e839e98eb) (w 0x6f410a81ef005a 0xc5418c87b5145e 0x36c07b8c75060a 0x16143a8814b029a))) (q (q (w 0x1e7c04282050fa2 0x160c612851b0e96 0x178410283970a6e 0x1d2c401879f18c6) (w 0x8162c7859100c2 0xcdc028867d1515 0x161418a883d126a 0x5340a580db0fa2)) (q (w 0x2a2c19b4a2f810a 0x31d6361867d0636 0x24141d1805306a2 0x36c04287d10b0a) (w 0x7ac54588ac98ef 0x18441bd85590da6 0x164c2c2859108de 0x8622acc369102a)))) (q (q (q (w 0x1fda0e0c1c10512 0xfec2ac866308ee 0x49463a455980a6 0xd2c1a889750fee) (w 0x28bc63b8559118e 0x52c0a680db01ee 0x18a43e885850ea2 0x178440a855b101a)) (q (w 0x163c2c8806118c6 0x1b8c2144559810a 0x81461285588da7 0x2ba440184ff0f3e) (w 0x31c440142058e96 0x178420e84ff8882 0x1842c785910afe 0x2a2c10b45598fd2))) (q (q (w 0x1f442c2867d03de 0x70453680db14b6 0x7be28a814b029a 0x7bc03880790c35) (w 0x1d2c40a879f0ea2 0x1594406874b184a 0x200c22085e10ae2 0x8143f4855915d2)) (q (w 0x1d2c030858f0b22 0x200c223872c840b 0x1fa22acc19f0336 0x16442f1841d09fe) (w 0x178a27fc0610b1e 0x1842c7859118c6 0x12bc20086da8c37 0x200c27e84fb0952))))))) (q (q (q (q (q (q (w 0x36c01686770c36 0xe8c0a5814d00a6 0x161427f8905010a 0x178c2ac841d0fa2) (w 0x13fe030858f0b22 0x1fa42ac841d0a0d 0x20342b388150afe 0x178c27f879f0ae6)) (q (w 0x163c2c880610bbe 0x13fc30b880289ff 0x8142f1841d0ab2 0x1d2c030858f0b22) (w 0x1fc49d8766840b 0x24f450484fb03de 0x295c3e8858509ae 0x20542b8880d0a2a))) (q (q (w 0x164403085e10aca 0x7be0cf87e90b1e 0x13fe3da8c310665 0x17842b881ef035a) (w 0x1e7c030858f0b22 0x19ac40187e9033e 0x7be3a582051042 0x13c01383e314c5)) (q (w 0x3140638217029a 0x123c26c828f00fe 0x111427e84fb0e5a 0x1f442c281ef083a) (w 0x19ac401819f0f3e 0x1fa43a582051042 0xccc1848766809f 0xe8c1ee84fc818b)))) (q (q (q (w 0x2a2c37341ef8842 0xf8e3e88585154a 0xf8c27c84a716b5 0x7bc2c78595018a) (w 0x67c027879f010a 0x208433588030e96 0x14441e40c5840a 0x6b451d87b50cee)) (q (w 0x136426b8aa71462 0x2143e8858509a6 0xcd21f1c80d01b6 0x18bc283c6d91516) (w 0x282427d841f0cc6 0x156c40681c107c6 0x1f442c280c5102a 0x2140f7814d0296))) (q (q (w 0x1d2c0cf804f0f3e 0x814410866b1006 0x14c0168c6a818b 0x107448283a309f6) (w 0x36c0f780c50bc2 0x13c042814b029a 0x16443358803033e 0x1843e8858f0b0a)) (q (w 0x1e7c10288210e96 0x111c49f872c809f 0x13c2f185590f3e 0x1d2c030858f0b22) (w 0x13f42538c4e818b 0x10742ac80c51006 0x163c2c8804f0bc6 0x814410874b00c2))))) (q (q (q (q (w 0x3162538108809f 0x4265318c6d0ced 0x123c3e88585154e 0x297440643e389b2) (w 0xf8c1ee83e117be 0x2054062807700de 0x1cb426b87f714c2 0x107422284fd09f6)) (q (w 0x16443f4857f0bc2 0x1be03085930b1e 0x19dc1a8802b0a45 0x52c0a68a6d01b6) (w 0x6ca062c5150fa2 0x3e43b343e38fa2 0x1cc33b83e3028e 0x161455380c500f6))) (q (q (w 0x291c27e43e38fa2 0x198a2c9c421069a 0x186e27c86178922 0x31403d80730211) (w 0xf8c27c861b0db6 0x161428a8a570b26 0x13fa062c19f0fa2 0x426406857310ca)) (q (w 0x1ec03986750d79 0x94c1d083e38522 0xccc5008369146e 0x11245c680c1066a) (w 0x20542b385e1083a 0x1bc1cb8109018a 0x163c1e683c70b22 0x67c10480610fa2)))) (q (q (q (w 0x1be410866b1006 0xd2c1b782210fed 0x1cb404083a30742 0x194a060c41d088e) (w 0x30440184fd094e 0x10742ac87e9102a 0x177c2f1857f0ace 0x814410804f00de)) (q (w 0x1842c785910b2a 0x123c31e404f8e96 0x494340406f8c56 0x12c62540c18242) (w 0x1a9a062c127009a 0xcca084c1fb0d5e 0x19ac5a74205832a 0x19da224c821078f))) (q (q (w 0x84c10b812b0046 0x135413b82e317ea 0x1b6c35a87050b7a 0x1dc227fc7d10b0a) (w 0x25c2f086c50ab6 0x15c05f84470146 0x9242c8811702b6 0x13c030858f079a)) (q (w 0x13c0d2824911ee 0x7c400f8c0e8ab3 0xb8c36282ab03da 0x474097813305be) (w 0x1f442ed88150ab2 0x18a43308405099e 0x7e2248827009e 0x2de40ac8091017d)))))) (q (q (q (q (q (w 0x13c17283cd0492 0xf4447b81850316 0x924126832d009e 0x26c0ed822e8317) (w 0x4cc17186c503d6 0xb940c5811d025e 0x1840d2801f0f3e 0x112441384cf009e)) (q (w 0x56c04b8836803f 0x83462a80bf102a 0x12143cf836918c2 0x4d40d288f70316) (w 0x133c1e682490f0e 0x7c3fb8449104e 0xf1c401401f809e 0xdc0b140bf9042))) (q (q (w 0x123c0ba84b6878f 0x9bc3308333080a 0x18fc45c83e1104e 0x161405f8629062a) (w 0x200c00f87b50fa2 0x2fe0f582e2803f 0x100c27f88df1815 0x20a4332889711a6)) (q (w 0x1e7c00f84d70bb6 0xcd4146872c8893 0x6340d184031816 0x225c0c5827711a6) (w 0x47446e88290cca 0x1f442c28a091202 0xf3427884ef009e 0x7c26b846f07a2)))) (q (q (q (w 0x237c00f418b8892 0xc440e482b6851b 0x7ec35386af0cea 0x199446982770a7a) (w 0x2304094812b1052 0x1f442c282a31202 0x82400f84d71412 0x62e0c587b50892)) (q (w 0x84a224c19909f9 0x159c10344ff8dc2 0x27ba2acc239045e 0x1a3408344af895e) (w 0x7e416345858ce2 0xa361468332858f 0x23042c7c20b056d 0x1a5a2c8c2a30662))) (q (q (w 0x8b2004cbfd0012 0x1fdc02780ed094e 0x30c43da801f0316 0x30fc027401f851a) (w 0xa360d0893e845b 0x20542cac3690419 0x1a5e03181828c37 0x121424386110c35)) (q (w 0x62c3fb879f08a6 0x8ca30dc01f099e 0xd741d282e503d2 0x11a40538b911886) (w 0x90c1168393040e 0x114c03083cd0492 0x121c3088c59009e 0x92430d8453090a))))) (q (q (q (q (w 0x62c3fb83d1049a 0x1fdc09a801f099e 0x52200fc04f0316 0xcc2027c071024a) (w 0x11f2030c33502e6 0x100c4cc417386ea 0x8b62cd863e8317 0x18fa121c0550429)) (q (w 0x75410b42498c5a 0x14f417141d5842a 0xaf21d2cc03049b 0x8b21e6c3110396) (w 0x24c37f422d8632 0x186e0108a7087a3 0x71415181bf1059 0x1ae05a806a837f))) (q (q (w 0x1b162d285710a69 0x277a370cb490e39 0x169443c83050562 0x90e02682428563) (w 0x11f402880490429 0x4a423e42438486 0xdc403a839e8dc7 0x1cb633587ac8dcf)) (q (w 0x14b23a5c5ff0a59 0x4a44ff47678ab6 0x16c62d881e48f0f 0xcca3cfc1f306f1) (w 0x1d9a0bcc17902ea 0x1ec442487678a2e 0x7c12747b58f5e 0x98e00f8262849f)))) (q (q (q (w 0x42192c01f0649 0x7c00b4011803e 0x6e00f801a802f 0x2a823e8c01f1545) (w 0x7c54247e9803e 0x200e00f8b628fef 0x3022406c01f15c5 0x7c60f4815803e)) (q (w 0x7e00f891a9043 0x287a416c12f0dfd 0x4439e462d8c5a 0x237e00d86fe90cb) (w 0x10e4216880d0022 0x6c00b870e920b 0xda423e491b8022 0x7742b98b149277))) (q (q (w 0x6c00b886493df 0x12602483a090cb 0x27fe008801b0de9 0x2ec17fc2ff0311) (w 0x5c46f40bb8266 0x94419848df8022 0x1ada342c2b70d0a 0x1d5250fc3070622)) (q (w 0x66c38b4a2f8636 0x291e1b8847c9477 0x296e0dc81b505a9 0x1d82523c12b148d) (w 0x68c38b4a61834a 0x29c62bf8b3094c7 0x2a1614a8299049d 0x4400d80170039)))))))))) (w 0x1543 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,8560329696078257004680),(3,125908847091913),(4,25994340317125433633062916),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(15,1040433780048076967),(24,62871669684270893737582734),(28,66800826099900788803485832),(36,360328107061862407),(39,391835709247488007),(48,3221463061),(53,7305658333200229924999),(55,68726725271643),(67,125908175495301),(68,178283314408939000453610389508),(71,1044945627757289607),(85,9150634525732254580777),(93,67103426701361150625464455),(95,1368086),(96,15089828501747556081668),(98,47830433603591),(100,1108007568822427798),(111,1270064574820999191),(118,120960708944025),(120,140754468610253),(121,123708817047700),(132,262474118076930293647676858374),(133,9999712309),(178,1153060607928795284),(179,1139540462862303411),(185,463918595878076423),(188,6241361941),(190,3221463057),(195,67103426624814251081089166),(197,68725785616455),(214,8412530502476195242009),(215,2150098844208105591415719610859524),(216,9335097462319832539309),(217,1787965337627713540),(223,2150098843603642659086558461739012),(224,55528357437448),(232,574464933982412659306904363028),(233,10773348923201055662084),(234,88255274414892394825711620),(242,810742502202318980),(243,1026915284316102788),(244,1026919682631049348),(247,436891499951816712),(250,1652879341253935148),(253,10847144907794660253702),(257,95668787273862),(258,4026769425),(259,126455515504774),(262,6912786473),(264,360328106927792153),(269,55528894382125),(270,1121523314164293729),(271,5839044633),(272,139103322169540),(275,139103322169477),(278,68727664844845),(286,14698111124),(289,391858250309730311),(292,68726724984891),(294,61029808136214),(295,102266259734690),(304,1035950524204638342),(305,77380550686333686760734924),(306,584377824689863841435209760933),(311,4026966036),(319,1044961021591625926),(320,131401304367238),(323,981902380337037398),(325,905324692319305875),(326,6509895697),(344,77380587539282838314983444),(352,139104932782264),(355,6912925703),(378,9187514498681872695496),(382,9999654941),(383,8191336241416805433486),(384,14094540948),(385,1108003719927685270),(401,307041168527758110209454997532),(402,1139514621721690274),(403,1153060607593193645),(404,12685050031),(412,80273342496835),(413,1450044),(416,1062977070777917636),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(425,2804229396311583113222),(426,1459221259950268420),(435,1026932878649892996),(443,12027664488512367419398),(444,12027736546106405347334),(445,12027736550504854511622),(453,70126147096801536703266948),(456,963883583378350214),(457,1035941177416278150),(458,1035945575865442438),(466,6912794646),(475,1044958822098567304),(477,999917328669024391),(478,436889300592959505),(479,15053020595190753755202),(481,923326993851793540),(483,7268845915344198598789),(484,932334193106534532),(486,55528894341140),(487,986377388634980484),(488,76169742915970285777748092),(489,119860593524899),(497,12130544221903226470881691335905116169),(518,5838905369),(531,3959685149),(548,53332488618013),(552,1751949738842415122),(578,122060220711062),(581,1013428127551529110),(591,32988570296337),(592,8560329692229227577479),(593,138003609215111),(599,563003284902903825),(603,262472305979671133941301526556),(616,119687567288493311217205314),(618,1648378493358686257),(639,56826191909803039687778342),(643,262470492037476332793191800864),(652,905307647808536721),(655,125907571515539),(676,1076488417469587590),(677,1013430876867526816),(678,328785314934104086),(681,1071984270166769830),(683,1031423831812808851),(684,55617081739906142700634246),(693,1121531562649125033),(706,19948309149407446254534660),(711,2213848007116476194855),(712,4026966057),(713,3726683708984293662752),(714,13355507753),(719,1639378441399468076),(720,1639370194458083372),(721,1639378441399271468),(727,4026769433),(728,76473302878739515617616004),(729,71637304344289428509073540),(730,1135037413527748780),(734,1648378493358686254),(739,131407076245678),(745,436892599463739424),(749,6912925737),(779,6308995163),(780,495452590168531017),(781,22542538678277),(783,1153058409308528824),(790,68726054076475),(797,1643872141999194156),(801,563000534513369133),(802,1153060609605869629),(803,3557007385),(824,1751936540138848260),(825,436900847075696665),(826,1769950938648330244),(827,1787965337157812228),(828,9076816018191838306482),(829,1751958533056086060),(830,1823994134176776196),(831,3318039),(832,1842008532686258180),(833,7748447747163028619411),(834,247607957346947703477079523334),(835,1139536614907412668),(836,125908511482057),(837,3350799),(839,16711999672),(840,9445795942808591663279),(842,3252503),(843,8191250673024153862279),(844,1134991228737126452),(845,3350807),(846,3350811),(848,3252517),(849,7382769751),(850,563005483322351657),(852,3252519),(853,252559716987521837668862312452),(854,3350823),(855,1769972931565568044),(856,549710364806472495737670254724),(857,1783483730447679532),(858,14499618272979467206722),(859,1819512527466643500),(860,1842030525603495980),(865,19949194611137382822494212),(866,1139536613296603300),(867,139103322128580),(868,262471701406026817888745537580),(869,3318085),(872,3252551),(873,262472305868950137102397882384),(875,14794766178158820032578),(876,14942340130748496445506),(877,14610298737421724516418),(878,1801489334743490578),(879,1837518131762454546),(880,557127425834246824780670337040),(881,47834259308563),(882,9150553446643296927864),(883,391853304319385607),(884,3318097),(885,3318109),(886,3318111),(887,80273342496875),(889,12876304794493026664514),(890,756685010740740136),(891,12950091770787864870978),(892,1026900988382969956),(893,900800198816596040),(895,1134987379439861884),(900,963850593599782998),(903,1035908187637710950),(904,684627416702812184),(905,1008886589873487968),(908,657604719426961424),(911,887310291930628229),(912,140754468692168),(913,900803498021822473),(918,1157564204535513140),(925,1013430876397371487),(926,810728206269186100),(933,1130533264413204676),(936,8389091360),(941,486444288650321940),(947,129757876101316),(952,125357748822163),(954,486444289657053225),(956,756673463385301032),(959,1026940575633997924),(963,712723),(968,454900949786730537),(975,98530332314965985013850118),(979,9335065921724982919302),(986,7231934393003637768244),(990,16911933493),(992,123709152665801),(994,125909182521480),(996,564561413225786108994502443156),(997,936859236700397701),(998,1117012568181407864),(999,51682885287958),(1000,8412697197792869286036),(1001,486444289120182308),(1002,900821092691943571),(1004,1116972980930379896),(1006,756688860038086696),(1012,8412697195593711812805),(1019,65894390187793823386845316),(1025,9187519004480523280552),(1030,1013429776953188487),(1034,1013429776952729733),(1038,1013420430365892744),(1040,71939646596761015184359593),(1042,463922444504809545),(1043,1024094),(1044,770131),(1045,463922444504735766),(1046,9297848146914723266684),(1047,17614177713508382658974751463701684228),(1048,328780366661992465),(1049,1007638),(1050,1013432525396541492),(1051,8523395679379461947524),(1052,1153060608667254932),(1053,434198),(1054,454892702174330888),(1055,84122774044758),(1056,115462211010693),(1057,115462211281029),(1058,32988905840665),(1059,8449455565305607004329),(1060,1067452076055625780),(1061,1139547610292125880),(1062,1013411081497002120),(1063,120960373399705),(1064,7416419872882147139732),(1065,833250051756556328),(1066,1013394038865428616),(1067,1153058407294869673),(1068,1139538264443338948),(1069,8707894651363880632489),(1070,1040449725517078678),(1071,1121520016703504534),(1072,60479448473622),(1073,6510272534),(1074,981897982156111924),(1075,122060220735623),(1076,140754200109240),(1077,84122639171612),(1078,122060220711065),(1079,120960038019220),(1080,1153045214430568608),(1081,3557064724),(1082,756688860037414952),(1083,1116976830227611700),(1084,1153060608197492924),(1085,262470492037476332793191841836),(1086,140754200223928),(1087,103366442524819),(1088,896315842521899142),(1089,14765711508),(1090,6308945990),(1091,828761849185247365),(1092,7896039713597162946600),(1093,1044947826982305928),(1094,1108003719927636103),(1095,53332153073696),(1096,1044936279962443912),(1097,1153060607592603709),(1098,123709488152726),(1099,794715),(1100,9335052421375286984858),(1101,9445872500154973159629),(1102,9445804950007913750725),(1103,1007654),(1104,6308945942),(1105,563017030140600349),(1106,29140413816852),(1107,3557007380),(1108,68725986730013),(1109,9076816019291618558130),(1110,328789163828887577),(1111,1040432680737775752),(1112,10805018672),(1113,72241878047169870420320452),(1114,589329584920792348176835461254),(1115,135254830145686),(1116,8389361724),(1117,8389402653),(1118,83571273113624),(1119,138548666441752),(1120,434214),(1121,454896551270432809),(1122,1044961022799585444),(1123,328801260268757017),(1124,127557107785864),(1125,14764515349),(1126,68725651243059),(1127,68725651185693),(1128,1044961022799282309),(1129,53332153090118),(1130,13540387581146570522690),(1131,274854729019115366590001463342),(1132,71335183677961894102401192),(1133,770099),(1134,770086),(1135,1135026966690889852),(1136,563000534983155732),(1137,29140279623709),(1138,454892702778163205),(1139,1648373543945592878),(1140,633901773084911518939671339176),(1141,68727664902197),(1142,463926290513526825),(1143,4026966052),(1144,67627213692964),(1145,9335097462319832735940),(1146,463926291520200745),(1147,999894785526513806),(1148,83571272818712),(1149,2056286),(1150,5132058759699407531524040141357188),(1151,8389042208),(1152,770070),(1153,68725986730009),(1154,9298172442926567202940),(1155,53332152991769),(1156,56628405936150),(1157,11878760480),(1158,9445804950007912562720),(1159,238708374383042568),(1160,140754200363239),(1161,122602056712224),(1162,563017029805252677),(1163,1450016),(1164,945837290507780104),(1165,1035947774888738918),(1166,436899746289025041),(1167,56628137549862),(1168,88512363921416),(1169,75318694191124),(1170,828761849185280148),(1171,963839047922098262),(1172,7181475876),(1173,756683907134595081),(1174,9335097462319832473764),(1175,47834259308569),(1176,17593863831559),(1177,81915763957782),(1178,238708374114467845),(1179,328780366661976069),(1180,115458654052412),(1181,109407246106646),(1182,53332488675353),(1183,2751725585),(1184,47833453740057),(1185,53332152991766),(1186,4612122900580148682777),(1187,47833453846550),(1188,563003283292266521),(1189,238708374383042582),(1190,53332488675360),(1191,436900845800652817),(1192,3578997142212260896793),(1193,125908846542981),(1194,328785314934104084),(1195,3726571094801937383449),(1196,963862685744357416),(1197,53332421566534),(1198,810716658913746996),(1199,8389361693),(1200,62870046267194771252543621),(1201,139104933036264),(1202,9335174028461703037104),(1203,1153058409375146137),(1204,999887088206897294),(1205,32988100558865),(1206,1121531562716209305),(1207,8302025743298712887456),(1208,1008859096646098965),(1209,123151745032217),(1210,14430011540),(1211,1318972),(1212,12080619581),(1213,1153045214564942031),(1214,1153052362061488304),(1215,74357129206533206764601396),(1216,7674633757517434462344),(1217,1121523316177813670),(1218,9076811512392852299974),(1219,135254360244374),(1220,125908847050957),(1221,60480052568102),(1222,33551491928950896100589612),(1223,1112492474403037348),(1224,6789217058628868055173),(1225,828761849185206425),(1226,1035941177416278159),(1227,71335183677961894706446504),(1228,8389509214),(1229,1153045214564835488),(1230,1153045214095081632),(1231,1153045214095073440),(1232,828750302635278469),(1233,115458654150789),(1234,1112490273768939653),(1235,120956212289669),(1236,136904701681848),(1237,846777897163571353),(1238,109408319979558),(1239,1153060608667295932),(1240,1842030525804879918),(1241,1153060609606852796),(1242,9076843046387410083975),(1243,115461875736729),(1244,1022420481855627428),(1245,1022418282630906004),(1246,8781690634858913120422),(1247,118210654806169),(1248,1013430327111630998),(1249,8389492828),(1250,1040457422433992870),(1251,138551150108844),(1252,77681785940469776760602760),(1253,56631627399206),(1254,463926292795432998),(1255,8781650092015966797969),(1256,16846127300),(1257,1040455222470705287),(1258,139103322128532),(1259,9076870068535266418886),(1260,1024110),(1261,138553900974141),(1262,138551887462461),(1263,77380587570812985120686244),(1264,140754200363223),(1265,136904768676024),(1266,136904298799288),(1267,8117382633035467374724),(1268,120960373129285),(1269,1958010),(1270,138004213055654),(1271,8449491592453157101716),(1272,90716488089668),(1273,16912310332),(1274,144131132672245765),(1275,60480052568105),(1276,9335174023513095176360),(1277,138552827191382),(1278,53332421115933),(1279,8043708269822064246824),(1280,204819),(1281,679958),(1282,1153060607593251003),(1283,108313439215748),(1284,770107),(1285,1026932878649893029),(1286,1130538760830337174),(1287,56631426072617),(1288,981897982155882520),(1289,139102315454665),(1290,120960373399685),(1291,454903699236519941),(1292,14942159953224739758086),(1293,27490542338055),(1294,9297974246605583335548),(1295,1819512527668027438),(1296,118211393142934),(1297,68727664812061),(1298,963839046244343894),(1299,56631627382820),(1300,8187682863),(1301,6308634671),(1302,1153060608197230779),(1303,92367365840936),(1304,37480722203628425615786028),(1305,37480722203630075017445425),(1306,9335169515515287289976),(1307,401455),(1308,99516138307731),(1309,79167052021785),(1310,262470492148165809933201719312),(1311,56630687899689),(1312,3288719382),(1313,127008492937417),(1314,8388845593),(1315,47834259333127),(1316,1153051260939010170),(1317,56627600588808),(1318,139104933036216),(1319,127008492937366),(1320,56631425687559),(1321,56631627210784),(1322,59380540940324),(1323,463924644199129120),(1324,3154452512),(1325,101167217795220),(1326,59380540940356),(1327,980480551227314684194674253890),(1328,88520954478620),(1329,88520953921552),(1330,77380587498732848476881044),(1331,14429167637),(1332,876638),(1333,1548320),(1334,56631627014151),(1335,67076719501344),(1336,9445795938959898312873),(1337,108312969494662),(1338,22542136057863),(1339,118207567093831),(1340,64987068151839250660401172),(1341,9445795929612170174575),(1342,8188076111),(1343,901179),(1344,1135030266031128724),(1345,127008023109777),(1346,102266461036706),(1347,6509953049),(1348,1837529677708247086),(1349,1819512527466668073),(1350,122060219670551),(1351,125907571474579),(1352,1117012568382709880),(1353,1026936177184374916),(1354,55528894308372),(1355,138553499295951),(1356,121502545199136),(1357,1013430876397756576),(1358,103366442524835),(1359,563003286043754525),(1360,119860593524764),(1362,14942340134597927993410),(1363,14610298741271156064322),(1364,1826854),(1365,436900846203641888),(1366,9076838533990616055943),(1367,99515802632220),(1368,8388870173),(1369,118210990350469),(1370,68722698330144),(1371,74357498236005667501834374),(1372,15436906723),(1373,8560226109437932347527),(1374,1044949476249747589),(1375,115461875736723),(1376,6912548886),(1377,140754200477897),(1378,117656133574742),(1379,1237030),(1380,563005485335814217),(1381,549493036985049138),(1382,8154348193072454975652),(1383,14647174186978827886598),(1384,125352714993725),(1385,1067478469435760772),(1386,463914747386470468),(1387,900788651461156936),(1388,12027664488512367419431),(1389,6912622639),(1390,17614360195764927892965315670062546948),(1391,56631426162767),(1392,123709488177287),(1394,7674638256168252850309),(1395,32988368936977),(1397,6308945945),(1398,563003286043729945),(1399,88859811269304740122779671),(1400,905324690909896837),(1401,828750302635278483),(1402,1157548812446998676),(1403,1139548160517742812),(1404,139103322013844),(1405,1153060609606852828),(1406,846777897163423897),(1407,3557031965),(1408,135255031472281),(1409,130298906689604),(1410,63778253305456582278062212),(1411,74357424376962982666748038),(1412,9187514494832574906515),(1413,828750302635163783),(1414,101165338599559),(1415,1108007568822427783),(1416,1049447026616762533),(1417,828750302635262087),(1419,68915560935102388437721220),(1420,68915560935102388437680260),(1421,1044961022799421613),(1422,9187550532977523703905),(1423,1062977070912282788),(1424,14765711556),(1425,1121526065091354820),(1426,8117472710526579810452),(1427,815243901531111464),(1428,1121527164602982497),(1429,9445854463213723517081),(1430,125908847050953),(1431,66498336498684085033828500),(1432,9445795942809799827632),(1433,1153045214564786336),(1434,15101206595),(1435,14832083004),(1436,9224480049372071608498),(1437,14765670533),(1438,436899746758762521),(1439,56631157776457),(1440,53327991848980),(1441,68725987065885),(1442,130298906689572),(1443,3006791),(1444,8301827550826086908040),(1445,1153058408234393753),(1446,1139534415212748953),(1448,136904097587350),(1449,81920126033942),(1450,135254830145734),(1451,6510051357),(1452,6509994013),(1454,950360688592978068),(1455,1031445274437263513),(1456,125908511432852),(1458,1013431976714698897),(1459,490936345016475718),(1460,9335065933273747423377),(1461,262470492332655769768214151186),(1462,1153058410314768537),(1463,74357719601440902302261449),(1464,5903647236803349586053),(1465,1121523862712123545),(1466,8188076119),(1467,6510272579),(1468,6678482547142590365841),(1469,53881573187643),(1470,130618134431408136),(1471,391853302507315220),(1472,127008023060630),(1473,1076477972109123718),(1474,56631359103017),(1475,4990047236500344315685013342699654),(1476,74357498236005667703169159),(1477,1040449725517054102),(1479,1153045214430617760),(1480,7416419872881677353108),(1481,29140413874205),(1482,2515281262251981717995589676318748),(1483,125908175888532),(1484,8560329699926145007752),(1485,436896998047211552),(1486,139103322169492),(1487,75321915809860),(1488,9999654948),(1489,9224493560170953719986),(1490,140754200355017),(1491,8707908164912011411631),(1492,1153060606586691772),(1493,1826941),(1494,114903864623112),(1495,17181909223),(1496,1108007568553951367),(1497,140754200355045),(1498,463926292795433001),(1499,47833453633555),(1500,122060220784775),(1501,463918595274121235),(1502,4094124070),(1503,136904097587335),(1504,1121523864993865881),(1505,1049450876786745509),(1506,8560050449808729710601),(1507,139104932921559),(1508,495452590436966473),(1509,136905708339425),(1510,136904768757975),(1511,1139538264443338916),(1512,1108003719927357575),(1513,6308945987),(1514,71335183677961894706487477),(1515,1153045214430625887),(1516,1153045214430625999),(1517,1139541011276013700),(1518,8389402711),(1520,495452590638293065),(1521,6912647209),(1522,47830903496712),(1523,47830433693704),(1524,9482765972356923302041),(1525,1153045214564942025),(1526,139102650998985),(1527,423386199231766547),(1528,463918595878494230),(1529,8117513257767505510534),(1530,5838782483),(1531,6789122479188067025031),(1532,1008890439305035872),(1533,1801492083522560018),(1534,1252047978764632082),(1535,122060220457095),(1536,122060220211335),(1537,901142),(1538,252563344724350999821138575364),(1539,262472003526792244406432153644),(1541,53332622811168),(1542,262463237744553761983627837444),(1544,18445006068006286496394382858485121028),(1545,9298059812248247607377),(1546,5132024096773881398442093855252616),(1547,1071984268623061157),(1548,1008926177124515936),(1549,436896997912944708),(1550,6912647215),(1552,8191322730618124664967),(1553,47834259382345),(1555,8560329705974398263431),(1556,120959769190533),(1557,990906280721301637),(1558,990907379897245829),(1559,454892702644117512),(1561,56630956449865),(1562,963883583378350217),(1563,2150187984958800258232302042628102),(1564,486445391383273513),(1565,36876037932891126331031596),(1566,56628070391816),(1568,564564133936083052866097709209),(1570,436899746758729745),(1571,1071984270166507591),(1572,2751668241),(1574,5050909320894186727920939218616524),(1576,1062975421308764293),(1577,51682885648403),(1579,76169189653278907144962212),(1581,968375085223272584),(1582,8389492796),(1583,9298167939327006965956),(1586,454917443333464069),(1587,7342691439533838475398),(1588,6510272537),(1590,17593863929875),(1591,67077122302031),(1593,8389042212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675976,get4 s2675976 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675976 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a8e220857f0bc9 0x1cf24ffc01713fd 0x2445fb4ae381ca 0x2c562cb852495d3) (w 0xcc25a7c259056d 0x143a5adc66109aa 0xcc25b1c66b0866 0x16943a54b8d9452)) (q (w 0xe6a3a5cafb0ae6 0x2e1c2aa43d987b2 0x7660ec892c970f 0x24725efc5c10aa1) (w 0xa5411c4bf78342 0x7f411b4c098afe 0x49c0a341fd852a 0x307e2238512981f))) (q (q (w 0x2d8a612c4e90f99 0xf6c1cd4c3189d2 0x310e3358afa987f 0x312e2d285730a5d) (w 0x211c4dc892d049d 0x8d411c8279064a 0x244099884c908f 0x26e63368624925b)) (q (w 0x24437f4c4f8afa 0x6543934c558136 0x19842db855098b3 0x774448884698c3) (w 0x318e3338624908f 0x18342b54c6b8afa 0x31c60c881468ad7 0xb6415681d7049d)))) (q (q (q (w 0x19c34b4c7585a6 0x15429e8c0480cf 0xd2234bc92f0cc2 0x211c625809b0122) (w 0x211e0ee85570ae6 0x31de2d383590a69 0x219263cc5171895 0x20b263dc4c10992)) (q (w 0x101c1ca482d8266 0x154a63ec3b1076a 0x17e42984c7f8b6e 0x320e13c82069903) (w 0x1682642c5770c45 0x10f4289463b8c76 0x32261758c4e990f 0x35263fc36918fd))) (q (q (w 0xc440e94c8b8172 0x1f320e9c2b90576 0x3d2646c4c10992 0x6d46254c8f8bfa) (w 0x6fe0e181be9923 0x15520b9c12b02e5 0x106447b4c9386fe 0x2ada20cc5c5082a)) (q (w 0x125443245c59706 0xaf4449875a9707 0x224e2ba861c8eb7 0x179264ac5bf0aa5) (w 0x16c42984c978b7e 0x78c29845b18a5a 0x1942aa4c9986be 0x1ddc05388909937))))) (q (q (q (q (w 0x31e60ee8c789123 0x325264ec07f16f9 0xd644794c9586fe 0x325e2178c9691e7) (w 0x177a5b7c5bf16dd 0x170c2ee4c9f84f2 0x9f613e8c9e9943 0x17dc2fc89971365)) (q (w 0x265e2b786670b4a 0x327e46c825d0a5d 0x2c7a63fc1eb18fd 0x10b45ec4b1f8ab6) (w 0x329633e8a1e9947 0x329e1fc827110f5 0x52a654c1ed1181 0x67c4aa407180e2))) (q (q (w 0x281e01e8a069957 0x325263bc57118ed 0x6ec6484c958aca 0x32b63368b329923) (w 0x1ed25b7c56516dd 0xcf460247b58c72 0x211e1728846980b 0x30da54eca9d18e9)) (q (w 0x4c05d433d867a 0x247e0fb891e8177 0xd9a60ac29b1829 0x18942938b3b10d2) (w 0x194c2fd846507de 0x19a431085f7098e 0x2ee1e580ba986f 0x142260ac4371829)))) (q (q (q (w 0x1ff263ac4e30982 0x170c2f24caf970a 0x2040a64cb1885e 0x138c6124cb38336) (w 0x32d62b88858984b 0xaea5a3cb470b79 0x9e410141c38386 0x80e2b28c95192e)) (q (w 0x9e60cc819f0e65 0x80e00582030021 0x325603f819b0295 0x6340cd8b690e2d) (w 0x3234612899a996f 0x10f461244c98992 0x69426485130a1a 0x32e63338bae8993))) (q (q (w 0x199254ec3251539 0x135c46988dd18fe 0x2a6e2168a9a9977 0x2c7a65ec5f717bd) (w 0x1292132c51704ca 0x2814127416d82da 0x30d44104a05864a 0x208612385c1115e)) (q (w 0x5c00d80110691 0x32fe2ff8656915f 0x20ea602c4dd1809 0x258c3c44cc1823a) (w 0x32ac3f549638aca 0x1d6e0e2875a9957 0x51a15dc2a70575 0x73c0d741218242)))))) (q (q (q (q (q (w 0x18720d7c3cd057a 0x6443b443cd8cd2 0x331618987329987 0x9a4325803f1649) (w 0x231430e852d0b62 0x10d42854b2586b6 0x130c26589fe998f 0x1c540cb87329993)) (q (w 0x33362e085e49997 0x2344667c03f08d9 0x256c4174cd186ca 0x256e03d841f0732) (w 0x622669cb9b09f5 0x23120c4c4e90172 0x28d266ac5170abe 0x1ec49a4a358986))) (q (q (w 0x130c2658aa099af 0x145c0ef88d099b3 0x2346223871c83bf 0x336e18483170d6d) (w 0x16ac509860115ed 0x2da40ca871499bb 0x338615282b899bf 0x300c2db8c47043d)) (q (w 0x2fe09380bf024e 0x31fc4304c478ace 0x24023e7c9070f9e 0x131c39dc4430e76) (w 0x51c0c68b410f5a 0x1fc3d4871d024e 0x2f9c206878d16fe 0x94419b407f988e)))) (q (q (q (w 0x2f9e18882bd10c3 0x1f3e26b81270f9d 0x1ce463fccc504dd 0x20a465d407f80fe) (w 0x189c6304ce389ae 0xcca630c5f70bfe 0x7143e94cb7996e 0x339614782188fa7)) (q (w 0xf4c00b801b0685 0x11aa673c36506c2 0x443f4801b068e 0xd0a3f4c3d3002e) (w 0x67c1994ce986ba 0x33b6225847a99d7 0x1aba038c12500e1 0x16f404287050382))) (q (q (w 0xaa40f687a90f5e 0x300c26e85650ab6 0x240405f82df05c6 0x10343d98c470f1a) (w 0x1aaa623c1270a6e 0xb8c26e8697148e 0x49c10f8aeb08e2 0xf4c1a244718006)) (q (w 0xd741ab845708aa 0xed4233837f070e 0xd1a34bc5690766 0x115c2aa89b5036e) (w 0x11b401b83a70c0a 0x18342b4869708ce 0x1a5e182890c874f 0x2192486c45519cd))))) (q (q (q (q (w 0x11ea523c4c30996 0x337a677c4db089a 0x82c0fd4cdf831a 0xc4c03082b7146e) (w 0x19d434686a7020e 0x230415180030ce2 0x184082873280c3 0x14dc41d812b0252)) (q (w 0x1fe623873900fe 0xada083c0030b09 0x314a105c1070056 0x27f452f4585889e) (w 0x21ea346cc0b09f6 0x105c2854a5f8962 0xd9440a87e912c2 0x11542368363007a))) (q (q (w 0x454389441788ce 0x229c00e4815821e 0x314e05a80ce92c3 0x33c61f3840b002d) (w 0x9bc679c3130ec1 0x286a67bc0f719eb 0xd0c3634a1b8256 0x4400d83d3068e)) (q (w 0x2e3c390843d002e 0x19ac26388710a26 0x1fc67cc1a5171f 0x1ff42cb87d299f7) (w 0x27a23e9cafb0ca6 0x27a63ad879101ee 0x7143c888cb0579 0x2a2635c8a889197)))) (q (q (q (w 0x9bc15b802b00c1 0x1e1c0958cf30546 0x1fc09f85371076 0x33f62d28b1e80c3) (w 0x1eb2030ccfb00c1 0x1b1a030c06119f6 0xa8c4614cff86ce 0x17ec2fe8c409a03)) (q (w 0x15c41a08b969883 0xd4a1a0c5a506b6 0x1192681c2bd054e 0x341e2618d0588aa) (w 0x9962d2855b04c9 0x303a684c5ef08f1 0x2b342994d0b8326 0xf4c22a860a959b))) (q (q (w 0x178a686c1b90376 0x1192687c5ad04be 0x34463298b3b15a6 0xa8c61c86451185) (w 0x265e4cb861c8c8b 0x3442689c2eb18d5 0x339a688c5f70bf6 0x1d2e57d874b0c66)) (q (w 0x7cc17085f317e1 0x2cae1748b2a9a2b 0x1f4e4f486010fa5 0x165c235834b0ee9) (w 0x195c32d87758c02 0x1d6c07b87d3060a 0x17c45a28af68fa7 0x131c4f488c30c02))))))) (q (q (q (q (q (q (w 0x1dd432b49e9838a 0x3dc4f48305135e 0xac23adc4c70eb6 0x178a158c46b01ee) (w 0x1dd62198b63082a 0x1c9a4f4c1a9171d 0xa3c2f18b45886e 0x6344994b638506)) (q (w 0x24ce263887113aa 0x16ac5978a0b05a9 0x275441c8af90c12 0x49c6384a0b898e) (w 0x130c2658c18965f 0x2a14348824e9a2f 0x16942ff863503b2 0x63c41841d98ae6))) (q (q (w 0x20e42d587e88d23 0x131c08b87e98e42 0x1c1e35487069063 0xd9a68cc36f043d) (w 0xb9457c8609110e 0x346e263884f022e 0x33fe2638b3b19fd 0x250268ec1d90e95)) (q (w 0xdbc4a04d1f83e6 0x10b4284494183e6 0x348e072811a9a43 0x252a692c9410fd5) (w 0x644487494b8322 0x349e0428be4921f 0x21e44fc85ff17a9 0x15bc2d28afb1096)))) (q (q (q (w 0x27e63008cfe9097 0x195c56986010d8d 0x2b4e1658119135e 0x1fa45eac43317b1) (w 0x131c56947e9898e 0x2bec2fb83cc95a7 0xd1a5ecc4c70ade 0xc9c5024d2987a6)) (q (w 0x230c18987649a57 0x19f2697c79b1a5b 0xa9c0168a8b0486 0x1e4415e85f3054a) (w 0xa960e289291186 0x1e4c153c959167d 0x34c65f1879708de 0x234c20182771511))) (q (q (w 0x230450488290cca 0x34c410d84d714d2 0x1b645454d318546 0x9dc43d4d33883e) (w 0xc4c15283309a6b 0x34c43e187970ec2 0x302c4fe8d32854b 0x1d8c0cc88e309f6)) (q (w 0x1f8c3cc84d71412 0xa943fe880b0f8e 0x238e14b8030854b 0x64c3a34d31847e) (w 0x31946084d338eca 0x199446e85e904ee 0x135c33185851052 0x209413b8ace9823))))) (q (q (q (q (w 0x20a433288dd0d1a 0x1d5448081990256 0x2b3e237879d12b2 0x13f2632ccdb0665) (w 0x319269bc4210962 0x30445674c6594b2 0x302c19e4c118006 0x19940cc88d30806)) (q (w 0x1d7409588971052 0x1e4c2ed84d71202 0x141a19ecc110fce 0x141e27d8b9b13fa) (w 0x19d4357807d0381 0x308c13b85bd0e0a 0x4ac414866511ba 0x28245da89010b0a))) (q (q (w 0x30460418ce48383 0x1e5c40087c30381 0x11dc03e839e99cb 0x16f43738c030cfa) (w 0x1abc6038705069a 0xc5c1848a371516 0x2ed426e8333066a 0x13fc16e44778f0e)) (q (w 0xcc41828cdb03da 0x28cc10c44ff9516 0x71c03e85250746 0x1b641a686e70cfa) (w 0x13fc11d88e6838f 0x1d0c08b81c70e16 0x2ed43c384770322 0x136c26e88010f86)))) (q (q (q (w 0x1eb43b081c799ca 0x18e419e87970fc2 0x336c19b423b854a 0x34ac5458271067b) (w 0x27f420f84a70db2 0x282460584fb09f2 0x1ebc26b87630332 0x1e043e387e30f32)) (q (w 0xa9411d87fd1016 0x56c22b8b048477 0xc2152cc2908ce 0x4bc1a1434d8172) (w 0x30a4152846d0266 0x1cd40c98752854b 0x13fe0c9875688ef 0x45c152470b8e72))) (q (q (w 0x100c5a3837891cf 0xb74469853d04ee 0x4ac414866511b6 0x1d521bcc4d710c6) (w 0x28ce27c88d38332 0x28f443d831715cd 0xe5c1bc4a3d9736 0x27f451e4b478476)) (q (w 0x135c50484fb1816 0x25f43198c18947b 0x15942e08657192e 0xcd43ff83050506) (w 0xcf24bec5db0666 0x25f4695433d9516 0x1df411d87d30f5a 0x25f65a387fd0f2e)))))) (q (q (q (q (q (w 0x1ffc1418565192d 0x25f468b85db066a 0x25f65a387970476 0x1d840c888e70e85) (w 0x6343be87d30f5a 0x239e2ed87fe8fa7 0x35414d80b10406 0x1c9c05c80a3019e)) (q (w 0x10bc0c881950e86 0x130c2658d170ec2 0x1ff44be818d0fa6 0x2c611d8b470f2e) (w 0xadc50d8a09037d 0x6fe53482a30b0a 0xc6069826b0061 0x189c1278a7b0cbd))) (q (q (w 0x2dd2069c9b3145a 0x8ee57d82038c4e 0x9ae4ef82cf08d5 0x34c40698305037d) (w 0x1d4c66c87170172 0x6340cc81a10eaa 0x2ddc27b84f9083a 0x132c25385a509ae)) (q (w 0xa5c01840d38476 0x1c5c19280bd086e 0x6843ab875319b2 0x129c4a6818d0332) (w 0x34c412740318996 0x2b3421b80b903c2 0x1d5c3a98cd90e2e 0x25340c681990342)))) (q (q (q (w 0x26cc51685ff0c06 0x129c26580d30062 0xc605885a50476 0x35412f8297049d) (w 0x1d0c39380b90346 0x107403680850106 0x1f841b7839b073e 0xac41a5835b19ce)) (q (w 0x1df415982650ffe 0x18d430080310f2e 0x34e0588afb0c66 0x339c2e18b630661) (w 0x34c3d6832504d6 0x169457d86010c66 0xc43cb877d0162 0x99447340d3860a))) (q (q (w 0x10dc69841bf8f2e 0xcdc0c681950e4e 0xc942e18b63017a 0x132c68b8761037e) (w 0x2c42d2830501a6 0x34e01887970efa 0x2f242a285f10b1d 0x179c2b887e106de)) (q (w 0x16dc2df840b0ffe 0x6fe19b828316c6 0x34c4127829b1491 0x65439384370172) (w 0x169418981bf031a 0x238a0dfc7610efa 0x6340ca8727086e 0x170c5b180bd066a))))) (q (q (q (q (w 0x1eb456681e1049e 0x132c68b8761037e 0x21e42ff86030c4e 0x1e5c06989b3145a) (w 0x2c42d280310efa 0x2c64e886568063 0xde205ec11708d5 0x20ba069c78f159e)) (q (w 0x2a1a0dfc95b13ea 0x2e6c0df8a3d1456 0x25644fe8c0b09f6 0x6643ce878f08de) (w 0x1bcc25d41bf8e6e 0x230c68187908477 0x22c0ac4265838a 0xa5e03c89f482b3))) (q (q (w 0x141a14dc0791269 0xc0e042cf9412 0x135c53480d306f2 0x141e05b8d308817) (w 0xb3e0cc84d7059d 0x102c3e3880b01a6 0x302a2c2c40b0ec6 0x16143b184d70332)) (q (w 0x157c1da440b8816 0x163e0de8b1e8b0b 0x1b646328003159d 0x13ec255841f14d2) (w 0x135c69b800309f2 0x1f9c60582ce8c07 0xc301879309ae 0x2d7c2b8838a8c07)))) (q (q (q (w 0x13e42538c29165a 0x180c379c4d706b6 0x185c5ca46038816 0x180c0018639083e) (w 0x13ec27c8a691816 0x1bcc26b86030eba 0xb3c0df46038816 0x180c5e98c0b14d2)) (q (w 0x334c11d41bf89ae 0x29a45e98c0b0c72 0xb3c2488b74859f 0x6fe26b81bf09f2) (w 0x9422780750ce1 0x306c37884790742 0x1d611d84bb06d6 0x22842ad84751975))) (q (q (w 0xe6c167c36f0eca 0x18e427b807507ba 0x34c0df80030332 0x86203aca690816) (w 0xdbc1cc87650b1e 0x29a45048a8b110a 0x1d420f84210db2 0x34c0df80030332)) (q (w 0x1d6534840b0b4a 0x113423c8199059d 0x1d740df840b00ea 0x5a03ac1bf0332) (w 0x1c5c5098093182a 0x454302834903ca 0xd04683852d022e 0xd6c28f85710d8a)))))))) (q (q (q (q (q (q (q (w 0x66420585a500ea 0x67c39981bf0342 0x1d626b81bf0332 0x34e0bb817504dd) (w 0x16f20bbc20b04dd 0x209461181fb0e0e 0x1994414812b04ee 0x1d4104890111ba)) (q (w 0x113c371407586f2 0x6fe1b782c7020e 0x1203ac4d700e9 0x10c464540058862) (w 0x5de15181768417 0x1d1a167cd07002d 0xa54666437980fe 0x441a343999a56))) (q (q (w 0x1e5c5f187ac8817 0x2ed43d444318ffe 0x11d63c687b10f5e 0x19ac39b875b0e89) (w 0x11d467c840d0923 0x1f8223ac0750862 0x1d43ff8797147e 0x5940c686968977)) (q (w 0x45c5c784330b86 0x1d120b2c66b1062 0x1cfc39b8747176a 0x1e6c68c87928b1f) (w 0x176c2d787648c07 0x23a42c783050c06 0x131c30a816505e6 0x34ac23a84bb0cd6)))) (q (q (q (w 0x11d425d84c70cd6 0x133c676893282cb 0x21c225dc4c717d6 0x163e263866b034a) (w 0x12ee33581270975 0x163c25d84910e71 0x1e5a218c0750862 0x124603a87ff0bb6)) (q (w 0x22cc30984610c15 0x19ac59885e50c92 0xc14162890b0882 0x163c17988e91416) (w 0x131c3358871031a 0x11bc0b284310922 0x2c5a0b2cab90c2a 0x12ec1d9873502ae))) (q (q (w 0xda43bb844110e2 0x1d6c3b78543176a 0x131c335851503e6 0x1df43b687810f06) (w 0x1d40b281b9001e 0xbcc53588e882af 0x131c438818d034a 0x18540ab85830862)) (q (w 0x21920abc4910cd6 0x143c673843d0562 0x198c14184cf0eea 0xc14199818d0662) (w 0x18cc313866b135e 0x131c2d28af70c02 0x1dd20b2c49102ae 0xcc41998283031a))))) (q (q (q (q (w 0xdbc46342b18cd6 0x9ac1588ce6858b 0xc14300863302ca 0x131c33589af15ee) (w 0x55e0ab85a50922 0x33720b2c67d19b5 0x31d44ff42b1898e 0x2842218c66b17aa)) (q (w 0xc14458446198ea 0x12ee08a838a8923 0xeb2287ca1919b5 0x17d22c7c3b500ba) (w 0x2f8459f865d08e6 0x63457f46038a2a 0x1f84053815b0ec2 0x33dc151811d0c06))) (q (q (w 0x2fc2309c0751076 0xb6c30146179406 0x279a301c9cd0c2e 0x7f46048d1703b6) (w 0x1f842bf80a71962 0xb9408b8a9d052a 0x184c3d686030efa 0x192603a87fd00ea)) (q (w 0x2fa40fe812f19d1 0x15fc0538a9d02be 0x1eb43f0811705ca 0x1d43be86130c06) (w 0x1d0c03a86490ffa 0x33e40fec07502ae 0x110465184608c27 0x180c39f84618562)))) (q (q (q (w 0x184c3a284c70cd6 0x46438841fd83fa 0x19ac26384608c07 0x49c1d2821e88c3) (w 0x10bc21d8010874b 0x2cd45eb8bd28c27 0x1a5e03d8a168c93 0x11fa0fec3a503f9)) (q (w 0x2fba092c12506ea 0x34746214375889e 0x1a12371cc91098e 0xa8c3c382c719e6) (w 0x55c03a851b0412 0x1b8a378c00303fa 0x55c37886e38cd6 0x211c3d646f183fa))) (q (q (w 0x55c0fe86f10e86 0x7f40ab86e300ea 0x8a611483b483fb 0x1ffa0fec3a503f9) (w 0x7f43a3807519f2 0x1bc63238764874b 0x2602379c1fd074a 0x1cac0368447034e)) (q (w 0x1d940c886910296 0x131c3c1866b1a56 0x11f4602847a8d23 0x1e9c4ea80470896) (w 0x52c07b802101f2 0x1f943b2819118e2 0x1bcc3d881270d22 0x7f43ff878302ae)))))) (q (q (q (q (q (w 0x28620abc3a500ea 0x6446388c6514ea 0x20043e181270ec2 0x55a1d2c0750f2e) (w 0x1ff2030c07500c2 0x120e3c797038e 0xa943938d170146 0x15943be818d032a)) (q (w 0xa9405c8d168d23 0x28c0d1844501aa 0xcd4141828f0e4e 0x18e40e387e10d22) (w 0x18408b877d02ae 0x1d43b080750f2e 0x19345d38324838f 0x71c1d28742854b))) (q (q (w 0x2bbc16f41c780ea 0x1acc15086a905ba 0xcd4182825305a6 0x1c4a1d2c4270666) (w 0xa4c117812f03b6 0x2ba439380a116f2 0x7fc1d2818d032a 0x45c1728a9d04e2)) (q (w 0x1df440081570a6e 0x11c2138c20900ea 0xcd441980ff146e 0x1d0c0c88127181e) (w 0x14dc03a878704e2 0x1840e3820902ae 0x55a0e3c0750ec2 0xa4e0e3827199f6)))) (q (q (q (w 0x18142fd856d1711 0x109e67c81c6874b 0x337a238c18d0a15 0x1cfc39981c1099e) (w 0x70639b87450e92 0x2bac0c884cf196d 0x23a418283330382 0x109c263861505e6)) (q (w 0x70614981c70cd6 0x193650c89370cf9 0x702348c1910eb9 0x71c263866b0c92) (w 0x71c21384608383 0xbcc50544618382 0xcf455746498cd6 0x1b403c89d30cfa))) (q (q (w 0x192407b814d009e 0x29641ba8a691412 0x63426784610862 0x21c45f584410562) (w 0x131c0ab86150cd6 0x71c0e084270526 0x66c39d8716809f 0x49c6078c71031a)) (q (w 0xc027407981ee 0x92c1238d2a809f 0x19ac22083988383 0xb2411942478ada) (w 0x10cc2a98821186a 0x34ac1cc8a850b82 0x195c2d58d1b0e6a 0x70400f856715ee))))) (q (q (q (q (w 0xb2633584c7064e 0x2f7c42787351409 0xb242fb85ff0c02 0xc9c0e0801f0ace) (w 0x159c05f866b098e 0xa4c0e3815708de 0xc144bb401f809e 0x1c441728a5a8383)) (q (w 0x115c1d2835d0f4e 0x91a164c9d515f2 0x131c16481170e6a 0x6dc6498d0c848f) (w 0x18141d283570f4e 0x275457c85fb0c02 0x7c12380790ada 0x131c0ab8293009e))) (q (q (w 0x36c083401f838e 0x10745cf80cc809f 0x1e619282a5016e 0x1e432c8601109d) (w 0xa0c14787270346 0x59203cc7970efa 0x86419881ed00fa 0x1b9c03c807d8426)) (q (w 0x1e1c0de834b140e 0x16940d8852f0a5a 0x55c00f85170ab6 0x18401888010f86) (w 0x1d43f080750f2e 0x178203cc0750ec2 0x1f4141828f168a 0x6f43c3834b0dce)))) (q (q (q (w 0x156c2df8b1f0a5a 0x1d8440087c30a2e 0x7c03c8d170c96 0x1f843cb803102ae) (w 0x25cc0a5403180ea 0x1d43a18079824e 0x1e5c0188743010a 0x182018c0750fc2)) (q (w 0x55c00f803118f2 0x213c3008c428063 0x9f465e4061898e 0x145c621855b0b4a) (w 0x55c03ac3250cd6 0xc413884c7003e 0x2de0f18c5080fb 0x7c263807d0d0d))) (q (q (w 0x6445f2407d8062 0x1db439a80850ea6 0xc4138806100fa 0x1ddc03a4061803e) (w 0x9c403084c70d0e 0x1b8c018801f02ae 0x2162018c01f0062 0xc428b855f06b6)) (q (w 0x1eda00fc01f02ae 0x1e8440788171872 0x1e845da88168063 0x25645194061901e) (w 0x32ba03ec79700eb 0x34b440440cd9872 0x11bc151807d019a 0x1eb45c2878c819b))))))) (q (q (q (q (q (q (w 0x129c06681578f62 0x7c018861d1a22 0x18603087ea8063 0x2ed465740cd803e) (w 0x594461880882cb 0x55c23782a300fa 0x1e4c32287a880fb 0x1f40d8c7e50fc6)) (q (w 0x344432a84a7060a 0x165c066861d0bee 0x199c03040318062 0x1e6a018c01f0062) (w 0x1862378797054e 0x59440482a31a5d 0x6c2030c15700c2 0x199c03087e10406))) (q (q (w 0x1aea018c0310b06 0x1872030c2910cf6 0x2cac39b407d9a22 0x2e1440240cd8f42) (w 0x55e00f8475019a 0x55c5958b850e85 0x33623a801f019a 0x25041b789070f2d)) (q (w 0x2e143d040cd819a 0x7c0668667100a 0x34cc6938746819b 0x7c40b84751656) (w 0x199c066879b0ffe 0x33600f80cd102e 0x11d45958c690e7d 0x3343f0801f0fd6)))) (q (q (q (w 0x7c06687eb0cce 0x334264874c819b 0x205c3d08d25003e 0x2b4c3f44157803e) (w 0x33423a8157186e 0x13ea066c0cd0cd6 0x31920abc425032e 0x107c21089fd0db2)) (q (w 0x1f5c3b48199111e 0x7c3d087eb1036 0x3320b2c01f100a 0x5940d8c667175e) (w 0x6640d0871682cb 0x1e60428078838f 0x282a101c01f0991 0x1d341798b2f01ee))) (q (q (w 0x80c03f801f0ed2 0x19ac0b281b1019a 0x26d44f340cd82ca 0x213c30285fb006e) (w 0x1abc18382b682cb 0x7ec35586a7039e 0x1e1c16f812b0436 0x2cfa095c2a31182)) (q (w 0x71449441b189ae 0x162429f42039016 0x16fc4eb421b8b16 0x10ec2e38c16848f) (w 0x84a138c23f0782 0x19b43d6427d8046 0xba43ab87b91176 0xa962cb88ea8527))))) (q (q (q (q (w 0x19dc36d84ad020d 0x19b43b041078006 0xb263368806854f 0x5e615c81791171) (w 0xa8c3de82a70592 0x12fc23342938526 0x138c25f850a854f 0x4d42738b50864f)) (q (w 0x11b425d8464867b 0xe662748cc686eb 0x201c40887c50fd9 0x2b7c1fe8d08874b) (w 0x7de0fb898a884b 0x130428484410e41 0x6e40dd860a884f 0x118600f877a8863))) (q (q (w 0x120a23ac4e3084d 0x4043af44bb86fa 0x20f413982188983 0x3482264c1c5010a) (w 0x99c46c456d89ca 0x139425d458b8a5e 0x101c00b83928977 0x109e27084268c8b)) (q (w 0x860a58021028d 0x2ad20e6c1cd0a41 0xc2c60346498512 0x15742a746a78632) (w 0x1192354c60d0a2e 0x2832373cce7098a 0xc02379c5f70c02 0x5a419547078c12)))) (q (q (q (w 0x150a39dc12f1472 0x29b40a5804b009a 0x1d6e5208334809b 0x52c154804b1819) (w 0x1d6c16f82e30042 0x182424147759402 0x2eb428547a78bfa 0x190419884a7041e)) (q (w 0xbec0b884b6841f 0x301c5ee84db09ba 0x19bc2f347d3904e 0xf4c27681848fd3) (w 0xcac261832d02de 0xd0c12582450482 0x1c620b7c13507da 0x5bc0c681a312d6))) (q (q (w 0x1bd438480ed060a 0xc6c43582d282df 0x14c20c2c2b3060a 0x66c4b543ed8aba) (w 0x17b415285349043 0xc5415e82b9037a 0x20a60d68794854b 0xe0c0db81bb0aa9)) (q (w 0x1eaa417c77b0c22 0x19b45d74831803e 0xa8c18a88c29067 0xddc36886b2907b) (w 0x6ec0db89bc908f 0x6e41208c5690b3 0x1c3a442c24b036a 0x114c21848b197c6)))))) (q (q (q (q (q (w 0x238e31489ea8863 0x6dc3c188e78aa2 0x1db2474c60f0376 0x23a446081f31782) (w 0x3c00c896d0e7a 0x1bd2474c60f002a 0x642be890197c6 0x1e0a494c015001e)) (q (w 0x2212494c9290ac6 0x23a4494876f05d2 0xba44c948858c72 0x22c2474c1b50372) (w 0xb0417586f51972 0x22143c588e90e7a 0x221600a800f0032 0x1db464481b10ef9))) (q (q (w 0x20f43c541b197c6 0x21a444886670dea 0x15ec00a800f0032 0xbac480483d8eee) (w 0x3c00c81b1107a 0x1cf4442877b002a 0x64007801511d2 0x258c471878a8363)) (q (w 0x1e2430685630aa2 0xe443c181b70376 0x158c2aa85510b7e 0x6dc0d887830c1a) (w 0x543c488850376 0x1e2c18a8c5c8363 0x15bc29785970b4a 0x6ec0da81b10f02)))) (q (q (q (w 0x543c488e90e7a 0x6c639a8019001e 0x6dc3088c610861 0x3c00c801f0e12) (w 0x239a41ec78b002a 0x20f40dd81b70c22 0x545c348858f06 0x61a448c1bb036e)) (q (w 0x22d42a983cb0826 0x16dc267877d034a 0x6dc4ec882719c6 0x6400a824b0376) (w 0x20f4442877b065a 0x61e3c1824b048a 0x129c122c9791171 0x20f618d801c8497))) (q (q (w 0xc6c3b7886b05ad 0x6d40dc8305062a 0x11342478478910b 0xf661ee83d89163) (w 0x1b6454585670ed9 0x1f4a45ac7850ee6 0x9541f088b50552 0x137426d8333146e)) (q (w 0x22e433183310c7e 0x7c3c588850c52 0x1e0c3c287730ef6 0xf8425b47d3830e) (w 0x133c41f8486916b 0x3c229846f104e 0x3dc453873c91cf 0x74265830101da))))) (q (q (q (q (w 0x114c473878b11fa 0x239e00a8019001e 0x239a37bc6f709bd 0x1f4c30888590712) (w 0x27b421847d38f06 0x15243c18547036e 0x61e00a87d3030e 0x7c2a3c9d90f15)) (q (w 0x1f4c2db81870ef6 0x15262b2882e830f 0x16dc4ec878b003e 0x21623e9c1870f06) (w 0x166446a482f8706 0x1be4198863f09aa 0x221426e84db19aa 0x1e143b981b5104e))) (q (q (w 0x1e2c314878313b2 0x3c00c8015003e 0x1f4c3c1882f0ef6 0x176c37a4187830e) (w 0x6400a857f0f07 0x543c147d3801e 0x8ca3c1c00f0032 0x22143c180a70676)) (q (w 0x7c3c581b7036a 0x14ba19dc1870fa6 0xa423c1c1bb036a 0xcc40c68195041e) (w 0x1d44360877d096e 0x263436c84cf09ae 0x166c2dd85b90d92 0x1e0c37c8be1139a)))) (q (q (q (w 0x18fc45883e10b2e 0x1e143b986291172 0x7c3c5888506de 0x83e0078019002a) (w 0x1b0600f8c5d0f15 0x83c2b981f30de9 0xcec37d81870f02 0x5400787350362)) (q (w 0x13cc36947d38032 0x190423c80831162 0x15cc2f485ef0dea 0xf6c21287d30a86) (w 0x14cc1a5839b073e 0x6d43c086c10b2e 0xdbc3c287730376 0x83c00f878b110a))) (q (q (w 0x6c40c3833b0df6 0x1cd400a800f0032 0x263423887508107 0x22c4279859b0efa) (w 0x1dcc320863f094e 0x14545648be1110a 0xdbc00f878b083a 0x166c3644471899e)) (q (w 0x190431f84711162 0x1e143b984250c52 0x1454564888506de 0x1e2c5f089cd04ee) (w 0xb944c94425803e 0x1ada238c1b50372 0x14740e5867d0492 0x940df88ef01fa))))))))) (q (q (q (q (q (q (q (q (w 0x11c439e81af0736 0x10941d0804b0b06 0x83c29b86150a36 0x1dcc442878506de) (w 0x20c5f089cd04ee 0x1cd40c3833b0df6 0x3c00c801f0f16 0x2b52012c1b1002a)) (q (w 0xc041b3404b95be 0x9bc07b89388107 0x6be2298885030f 0x3dc4ea8b570ef9) (w 0x1e2c00e89610626 0x640078453035e 0x3c00c8709002a 0x5bc16b41af802a))) (q (q (w 0x1dbc08b89b708e2 0x6d40dc8453035e 0x5400780190e12 0x83453b88dc82df) (w 0x169429941af83e6 0x1bda0d8c1bb036a 0x940b741bf8b72 0x15c446240258e6a)) (q (w 0xe4a0b7c1bb036a 0x2b6429f41bb880e 0xfa4286420f8a82 0xcee18d87528493) (w 0xf4a212c4bf0a19 0x184458044718732 0x110e221854a89e7 0x2ada28ec1351129)))) (q (q (q (w 0x15aa2a0c60d0ad2 0x69405d454385ce 0x13945d840bb89d2 0x17be2708bb08b07) (w 0x11a2360c5eb08f9 0x21c1a44735822a 0x17e42438bb10262 0x22c38440878c0a)) (q (w 0x26c3844773812e 0x2f0c23447818122 0x233446147858602 0x20be0d0896a8fa7) (w 0x26da090c0f90241 0x4742a640838106 0x22161c4824690b3 0x2256080831f0579))) (q (q (w 0xe2a458c043199d 0x169c29648cd86b6 0x23345cb48dd8ade 0x239e27580c8919b) (w 0x45401a89c91161 0x240609c88e691d3 0x339a494c4c71885 0x20dc2448495081e)) (q (w 0x120a41bc61108a6 0x120e308854f082a 0x24ce20884150909 0x2ada49bc0851495) (w 0xe244c249399936 0x114c153494d8c22 0x3440bf80d6854f 0x256e2628c8682ff))))) (q (q (q (q (w 0x258e12d8255066d 0x2afa498c0731261 0xf5c1aa496b88ae 0x25de18d849e86ab) (w 0x25f6336856f0c49 0x14224c0c4e10191 0xfb24c2c4330cda 0x13ac67343ed8a2e)) (q (w 0x1cd61ae87349317 0x265e2b78667132d 0x26ce22b811108cd 0x138407385f70949) (w 0x26f622982a71302 0xe524e4c57b178d 0x1616005809d0b0a 0xf1a4e6c4e70d61))) (q (q (w 0xf1e59d84690a0a 0x1dac3de828f093d 0x315404587a30e62 0x268408786990dfe) (w 0x30dc0d2816102ba 0x26863de810a893f 0x1e8a34ccc370d32 0x2ebc627881917c6)) (q (w 0x274661b84f10592 0x4bc0d28c5502c5 0x127e61b8699093e 0x2caa34cc1a502c5) (w 0x13c44e887b90592 0x264a24fcc37093e 0xd0c1d580ef0f0a 0x14140ae8b1302c6)))) (q (q (q (w 0x2bd21d5c467136e 0x24944c98b131622 0xeac3048457068e 0x23a45ae83c68757) (w 0x26f408d43ab8756 0x12fc2338b3b1a46 0x4c424443c788b2 0x264e259844891d3)) (q (w 0x4213fc57504fd 0x119a2bac7f706fa 0x1fde25384b310d6 0x2192079c36101e5) (w 0x14442868433097e 0x19b40d2895b106a 0x10fc21a8864937b 0x10fe2bb8966886b))) (q (q (w 0x2d524b3c1bb0909 0x131443249d18c1e 0x6a460f49d389ca 0x4dc098873c8353) (w 0x10bc48b896493af 0xc1432b84c310ca 0x1d5c2db81990666 0x17dc2fd8a1313ee)) (q (w 0x1eb4333857b1586 0x14dc4de82eb0062 0x185442987b90a36 0x25963338ac28063) (w 0x265c3d580310f5d 0x1ea43dc87b11392 0x32e43dc403185da 0x27243dc40318062)))))) (q (q (q (q (q (w 0x199c43449df8f52 0x1ea43dc803113d7 0x284c41a8bea8063 0x19a4263861d0bf6) (w 0x1ea401885810f72 0x27b66348738906b 0x277c3d589f59a26 0x20d43d680310f72)) (q (w 0x185442989ec8063 0x27d43dc48358412 0x2e144d487b093bf 0xe5c4ef878d019a) (w 0x1d5a4efc7b90062 0x19ce25387390ce6 0xe5c3dc89970199 0x20d64ef88350062))) (q (q (w 0x20d43d5857d178d 0x2c08d49df8f72 0x2c241c987d113db 0x114c30784890606) (w 0x32e44cb872110b2 0x1ee409f81930cce 0x20d43d58031072e 0xe4e3ab89df0f1a)) (q (w 0x1eac1c981350e71 0x29ac5d44393906a 0x119427588650cce 0xe4c5a88303148e) (w 0x183c3dc819908a6 0xe4e3ab88350f56 0x219241ac13505d9 0x109c4cf8c7b190e)))) (q (q (q (w 0x10cc21e8864932f 0x27d6147821693bf 0x26f410482ed186d 0x27de3dc83930f5a) (w 0x131c688857d0799 0xe5c28d89f70f1a 0x1eb43dc86690062 0x19a45ec40318726)) (q (w 0xe4c3d687b9079b 0x2f32018c0310f5e 0xe4e4de82ed0afa 0x15b6263856d10c9) (w 0x25fe26784d712fd 0x2ec418185a71705 0x79439e8c810a6a 0xdd408a810f13ae))) (q (q (w 0x21924dec45308d2 0x127430546e78dce 0x3a607280e9090e 0x126441b80ef0c15) (w 0x114c074846708d2 0x221224cc5170c22 0x169c3b3449d8c22 0x20de61489d68c17)) (q (w 0x165c314895d0c79 0x18f63da852d0f72 0x17bc2338b3b15c5 0x253437384bf1302) (w 0x1262373c61108a6 0x275c2444885801a 0x184439e811b071e 0x1eb4673863c929b))))) (q (q (q (q (w 0x14dc28d86e70932 0x309c0ef873d093a 0x77e3b785170ab6 0x43c24c8ce708d1) (w 0x2214432463d88a6 0x145c3b788d90b4e 0x1b9e0ef855b093a 0x16a4296888519cd)) (q (w 0x127428b876f0dce 0xfc23546e78ab6 0x16a44e181e5094e 0x1d9c29887b90b2e) (w 0x145c29b851b0f6a 0x28dc359446b8ab6 0x85453f86d104a2 0x7ac2db837b042e))) (q (q (w 0x8444e2854f07f6 0x11c1c78085073e 0xd941ad873d0f52 0x11bc3d9846b0696) (w 0x145c308853708a6 0x77c3c686e70ab6 0x18f455683ce808f 0x1dbc1b28ce713ae)) (q (w 0x26f21bdc61108a6 0xdec2ad87670b52 0x12740ef80470e72 0xc6c43540478ab6) (w 0x18fc4e184a708ce 0x2124314859708a6 0x165424241df8a36 0x275c3c680470f62)))) (q (q (q (w 0xdee67384eb06ca 0x5240f9861b03a9 0x1b6c24286a1023a 0xe7c1fd842106d2) (w 0x146c3d987a50422 0x2141a580470f62 0x142a108c35b0f52 0x25540c6819b11a2)) (q (w 0x1eb425f846701ee 0x1e3422984eb0422 0xdec39c8ce7091a 0x1cf2108c35b0f52) (w 0xaac361437b8272 0x64c0f982e10c36 0x1e9408e81490296 0xe7c1b48373090a))) (q (q (w 0x2b021fdc0850696 0xe7c1b48485023a 0x11c3d8808509da 0x1e341ad87a90696) (w 0x1914242446b8422 0x14bc46c8c170812 0x77c18189330bf2 0xf2c235873913ae)) (q (w 0xd9402384530422 0x316a0efc35b06c2 0x14bc2f082250446 0x165c4e188488423) (w 0x43c23384a70422 0x24cc1dd84070e7a 0x21c0ef84530a36 0x8461b289d7090a))))))) (q (q (q (q (q (q (w 0xa7438e817d0ead 0x5f629582330506 0x88c0af846302d9 0x29aa0b6c76f150a) (w 0x1eb432c82238332 0x1b8c52386330eae 0x14ae18d820488d7 0xa9c5a4886b0e3a)) (q (w 0x18c0b685df0cde 0x114c30a80910946 0x133c24289d90b6e 0x14bc35887b9104e) (w 0x1ee441384cf010e 0x275c1ad876f08d6 0x21e67381df06ca 0x1ac45ff809102f9))) (q (q (w 0x1dbc673808709d6 0x77c1b289d706b6 0x21c2768210810f 0x5b614185e0810f) (w 0x16dc601811d1265 0x1c7414e84370bc2 0xd2c37187ad077a 0x21c1ad87a90e72)) (q (w 0x1cc33b40878ae6 0x21b439c407380f6 0x11243ab417d833a 0x77e25f89de833b) (w 0x322108c19f09f9 0x10740ce42a7826a 0x6760ef87ad094e 0x1dc06180270299)))) (q (q (q (w 0x30e30782a6804f 0xbd20efcbdd0061 0x21b2153c3cb09c2 0x13ac4324449899e) (w 0x1214204846506ae 0x1656229819d106e 0x1edc41881a5132d 0x21922efc7b90062)) (q (w 0x109a31ec4eb09da 0x1edc41887ad0e5a 0x291a322c6390062 0x1edc41880070d12) (w 0x2c12361c6390062 0x2fb441846e7813a 0x1ed631c80310f6e 0x20de09a863d0909))) (q (q (w 0x1cb42208c7b0a11 0x319c44c486d8f5a 0x114c5f684650aea 0x1edc41883850ede) (w 0x20c444186390062 0x226631c80310f6e 0x20c41be84cf148e 0x234631c80310f6e)) (q (w 0x65c27c84a71131 0x1edc418837d10da 0x18f2436c6390062 0x1d5c468886d17da) (w 0x18e401887b71062 0x27c4119486d8e3a 0x2266052829d0afe 0x145444c81eb1395))))) (q (q (q (q (w 0x15fc05283b50696 0x1ec41b486c30f5e 0x20c443684450706 0x21b631c80310f6e) (w 0x1ec428a8369141d 0xc43db88310706 0x1e3436187af0c72 0x1ed42b646c390da)) (q (w 0x20c43d6872d0c8a 0x15b631c80310f6e 0x1916242886706f5 0x13ac322486d899e) (w 0xc43db88310d86 0x20c422c8b3b0c72 0x291c31c80310f6e 0x1e323dac7b510ca))) (q (q (w 0x4742bf87b11582 0x25fc2428abd0c22 0x1b0c41884cf10da 0x1edc2b687b5085e) (w 0x1912436c6390062 0x5f427c84a71856 0x10bc36189cf0e3a 0xc43db88310f6a)) (q (w 0x302a0bec56d0c72 0x83c36786b509fe 0x197c3d885e90c5e 0x1e940be85b70b7e) (w 0xfe41cb846f0f66 0xc43db88310f6a 0x1ce20bec56d0c72 0x1edc418817d106e)))) (q (q (q (w 0xf0436186390062 0x20c4276886d0f6a 0x1ed431c80310f6e 0xc43db883108a6) (w 0x156c24e417d8c72 0x197c201839a893b 0x314a201c4d9083e 0x65c38e856d8116)) (q (w 0x96451889fd031a 0x145452e804b0a46 0xf541f383f10f62 0xd2c1b3894d0e7a) (w 0x119459d810f10d6 0x1e942298a4708ce 0x20c43d7817d0f52 0x12e31c80310f6e))) (q (q (w 0x12c3d6872d0bbd 0x107c27b404b8c72 0x95c430419789b2 0x107e0cf89630a4a) (w 0x13de288819d0a19 0x37624980dd16d5 0x21a291c38f1715 0x46c18040879092)) (q (w 0x2c00984850c7a 0x1ea409d8453070a 0xebc1ab863c8a4b 0x24c09b8595090a) (w 0x14963d483850a4a 0x1ee22cac1151345 0x275423385df8496 0x114c2ca873d021e)))))) (q (q (q (q (q (w 0x1b0e08a89a68cbf 0x148c3c681af0f61 0x114c32f81370122 0x1cf40878918835f) (w 0x13b441b8c0106d2 0x291c26587a90b2a 0x177c036845302fa 0x1cf408788830bbf)) (q (w 0x197e3d48525013a 0x55a396c913090d 0x2c3402e871d0892 0x21ac08781550e7a) (w 0x197c2ef86c31106 0x12a0aac1af0f5a 0x1ee20abc4cb1312 0x18f42768157104e))) (q (q (w 0x1b820d7c453099e 0xccc19881950506 0x1d5c511831b0f5a 0x694266444980c6) (w 0x56c1808467047a 0x3d62fe810f01ea 0x1cf411ec24b1675 0x18e4314844901ea)) (q (w 0x1eb448e871c81eb 0x27540c681a3094e 0x5f43d4815b08ce 0x21942d2846a8893) (w 0x1cf41dd81570096 0x1ee42248115021e 0x554106878d01ea 0x18443d8848506d2)))) (q (q (q (w 0x4d422981af090e 0x3d61c9887c8097 0x27845a8857d1069 0x12543e8415590fa) (w 0x47407b830308ce 0x1e34042854d029a 0x2b0c2be856f0f52 0x67c4f0860f08a6)) (q (w 0x12c39c80f50f5a 0x2d0c3ab40f582aa 0x1eb4267803102ab 0xd1207ac0f50cda) (w 0x27445df8b5101ca 0x6be54b82f482af 0xe4e229813b0a45 0x1dbc07a823d02ad))) (q (q (w 0xc207ac03108a6 0x3d423384a7048a 0x12c33940f588a6 0x274c3d6423d899e) (w 0xdea11ec495047a 0x8f4441437b8276 0x1ee40438a46847b 0x15cc3f440878a36)) (q (w 0x270c2cb8639053a 0xef43c6871d010e 0xd6c3d887a907f6 0x1edc0258739008e) (w 0x674253834b01ea 0x126c64740478f5a 0x19141bd8575090e 0x1ea4292835d0e7a))))) (q (q (q (q (w 0x21e11e84530ede 0x1ec452e841f1461 0x64c4fe84211506 0x1ee45238757167a) (w 0xef40cb871d048a 0x129c02387af010e 0x12c39c87ad0f4a 0x114c233834b047a)) (q (w 0xb8c1548d34808f 0x209c26989d905be 0x114c0238468810f 0x275412287b8808f) (w 0x119c02384a708a6 0x11e229830108a6 0x1ecc3d2811d010d 0x184461d87b081eb))) (q (q (w 0x27f426780f5090e 0xc3c19084f914de 0x1d5c31481931172 0x131426587ad0f72) (w 0x1ce422987a5094e 0x18b207ac3d50096 0x1ec44c685a10a2a 0x47c30889d90dba)) (q (w 0x21c24386d70e02 0x96c26784d3154a 0x1ecc3d289c3104e 0x12c39c845308de) (w 0xf54043c95d1172 0x13fc53741978f5a 0x12c39c8629032e 0x248c0bf41978f5a)))) (q (q (q (w 0x2554358878d053a 0x1d5c08d81930026 0xf9c1f883bd0e3a 0x1ea42328b3b0696) (w 0x1eb40cb87b902fa 0x12c39c84530ede 0x3d41e0804701ee 0x46c00989cc82fb)) (q (w 0xe5c1e0876f0082 0x3d4023804b08ca 0x5f2020c45302fa 0x1ea20bec4530f82) (w 0x152a020c17d0082 0x51a07ac0f5087a 0x12c39c80f5031a 0x11c020811d01ee))) (q (q (w 0x51c025870a81eb 0x10408e80f50f5a 0x11c07b804b0e72 0x3d600989ec8083) (w 0x34dc03d81b30db5 0x21942ba83f90f52 0x64c3b787b30f4a 0x270c1ed808682fb)) (q (w 0x13e459e87b909b2 0x5f41e584a7148e 0x51c0a6811d090a 0x64c4fe804701ee) (w 0x12c39c80410eae 0x119463384a4810f 0x17dc0be8087032f 0x114c3b78485090e)))))))) (q (q (q (q (q (q (q (w 0x4740a689fd0082 0x1ce43ab8193028e 0x12c02380f501ee 0x2192043c0410c7a) (w 0x152a0bec4e109ca 0x1c7421a80b90072 0x5240c6818f00da 0x3dc0258739028e)) (q (w 0x69c01c896e833b 0x101c03680810e3a 0x25a417f40398826 0x1ea401c814d031a) (w 0x474242848b0826 0x3dc0258739033a 0x1eb40be804710ca 0xf1a01cc041010e))) (q (q (w 0x21c3d680390096 0x94c19a40398eae 0x67c3ba8ceb0083 0x12e553868c808f) (w 0x220a043c2530ee9 0x5f62298b3b02ae 0x6763d182eb0e9d 0x24d4081802310e5)) (q (w 0x8f626087408047 0x91633d86fd0b3d 0x17ec1c08881172d 0x27d212dc89304fe) (w 0xee425c42ff83e6 0x7c3ed430f897a 0xdee22e88aa8643 0x33f21ddc11105ad)))) (q (q (q (w 0x31c20dac78b036a 0x132c32c43c781ee 0xfee673852c87cf 0x107e22a80f508d1) (w 0x339c1fd85b307d9 0x235a210c55d0a2e 0x198413a8405091e 0x18e44f983310cc6)) (q (w 0x22e431488eb07c2 0x13144ff4435862a 0x4443014449897e 0x11ae147897688bb) (w 0x19da252c10116f9 0x235225cc29700e2 0x22e431f8b5b07c2 0x18a4320848f0c52))) (q (q (w 0x12f64ec8827080a 0x720acc13302b1 0x50419944c18322 0x135451b81f489ff) (w 0x1ecc4bc84bc83eb 0x149641887b90f4a 0x19f44e1834f187d 0x16ec4c686b707b2)) (q (w 0xcc412a863e869f 0x14ec16e42558632 0xd3c23982a90c5a 0x209c3c3861709b6) (w 0xb1c1b780030b12 0x16841a8839a869f 0xd462c486d907fe 0xf644e183db16cd))))) (q (q (q (q (w 0xffc024867688e7 0x1134227887b06a2 0x1c0c4cc847f08f2 0x1adc35c86b3180e) (w 0x12fc26287cc8093 0x113618d833086a3 0x7f223cc4c71a2d 0x183c4b641fd8a6e)) (q (w 0x30e27580c288ff 0x62222ec11708b9 0x156c1234189834e 0x152e22c85ee848f) (w 0x23a2221c1a70885 0x32440ec459f88b6 0x120e1c4848283b3 0x2a22122c5870489))) (q (q (w 0x45c04145b38b12 0xaee07d82ba8107 0x196a20bcc29082d 0xd64305426b84d6) (w 0x17be2cb8c5c8bbf 0x98a301c31915cd 0x10cc20d460b913a 0x185e11f89c68837)) (q (w 0x18ae315848f0c81 0x91a17bc2f705bd 0x145c46e8017071a 0x221c04142478c1a) (w 0x18842fe85fb087e 0x19b459587a905d2 0x19ac4d740838f52 0x18862b78bcc887f)))) (q (q (q (w 0x2672316c195127d 0x62a124c4e70492 0xff44cc418b8802 0x7f43b543fd87fe) (w 0xffe00f87a283fb 0xd561d08355073d 0x171a212c4e30849 0x29c420a85b5047e)) (q (w 0x207413f822b04c6 0x17ec3e08441175e 0x2f3231ec57d0c3a 0x21143b546458af6) (w 0xfa4288465f8f7a 0x313c3d146738a1a 0xb9c32f87b88d87 0x1b0e3d186c3033a))) (q (q (w 0x1daa36ec2a31186 0x1d3c3618d270322 0x1c065f188188dc3 0xa4c36e88111766) (w 0x1ee436184f10f7a 0x1b8236ec6e105d2 0x237a36ec6dd093e 0x101c46f46e1898a)) (q (w 0x14740618249133a 0x1b743f64703834a 0x109438187fb120a 0x13a43704703834a) (w 0x1c0c289851109c6 0x300435844e3834a 0x138c149849e8d63 0x2b0440c429389e2)))))) (q (q (q (q (q (w 0x138e08e885e893f 0x267c32282a711bd 0x13c41648baf12b6 0x96c20a82628dc3) (w 0x21c465684bf11be 0x1b743f6857b0882 0xb244ad86e10ff6 0xa4c17684f10f16)) (q (w 0x1fea12dc6c30412 0x27943f686dd0dc2 0x14140be425b84b6 0x2ebc24f45038a06) (w 0x114c2718503093f 0x96c3c586dd0ff6 0xb2424f425b8d86 0xa4c3a784f1024e))) (q (q (w 0x19143fd42938d86 0x96e12d87ed0526 0x23d2149c90f0ed5 0xd944ba42c98696) (w 0x115425f8b2c893f 0x140e3ea8c5489c7 0xf421c8c391156d 0x2a142ac43d1813a)) (q (w 0x221c16c82ad0c2e 0x20b4099809b03b6 0x223a2acc2e50f16 0x2e4434c88071826) (w 0x2de4398819505ca 0x1cea2acc76b0ab2 0x3154157887f124a 0x20b22acc2e50ab2)))) (q (q (q (w 0x5740b186c39322 0x25c04586fe8dbb 0x141c19681888117 0x1a0c07988df02d2) (w 0x22c3b8832708ae 0x6940ad8519088e 0x18b43b54097822e 0x1e8c04b873102d3)) (q (w 0x5a43d1409785ca 0x17cc49d416985ca 0x13a416f85b70836 0x131446f8c030172) (w 0x1cc42238417064e 0x20b409a87fb02d2 0x69408b8097023a 0x115425f884e812f))) (q (q (w 0x25e04b880682d3 0x69434c86c302b9 0x25e04b8807022e 0xb94428850302c5) (w 0x45c36e4189822e 0x4d443187fa865b 0x2a0220bc097023a 0x5ae22b868302d6)) (q (w 0x1004247817b0475 0xe8427e80c703de 0x684147882f09f6 0x5ac04587311826) (w 0x1fb420b815b00da 0x13c408b87db103e 0x22e0c480970f46 0x45c0ad816b07a1))))) (q (q (q (q (w 0x31e045809709e2 0x11f41b48613075d 0x210c3fd844b08aa 0x544416813506ba) (w 0x22c19680c7023a 0x2e4414583d08117 0x25a063c11702be 0x45c2ac87a3051a)) (q (w 0x22e04581a30e62 0x57c063871f0d61 0x2a5c4df84170f16 0x13c42298a81092a) (w 0x1fec0768117012e 0x8343d140c78116 0xda440c80c705ca 0x125447384850c22))) (q (q (w 0x1fec07684531502 0x13c408b84170116 0x68c0ac408b812e 0x19f450c8c6c812f) (w 0x31e0c8829718ca 0x1de0a680770521 0x19ec33e8a190d76 0x47c19a8a3719b6)) (q (w 0x11c18483170246 0x32920acc19f19d6 0x5620b5c0030046 0xc0238123018e) (w 0x1ab438684d482b3 0x29fc53e817b83f6 0x94c19182f9177a 0xc023812302d6)))) (q (q (q (w 0x33ac5008335146e 0x11e29b8159033e 0x27641858a7d03e9 0x94c29b80470c52) (w 0x11e675819f066a 0x11e02381590ec9 0x2aea0b5c9790665 0x251c16f4189870e)) (q (w 0x7ee1b1846c83eb 0x133c27b818d02d5 0xc63368031104e 0x2312145c03312e9) (w 0xa5e302838b006a 0x1eac01881df0f59 0x25e42d740318072 0x5543dc41df8eae))) (q (q (w 0x5563d5883109ae 0x142a022c35d0089 0x77c39c42f98496 0x209c26782f9034a) (w 0xc43db88310f72 0xe40aa41df8072 0x15120aac0310f6e 0x1eb217cc27304ea)) (q (w 0x11040ef415582aa 0xd3c292415582aa 0x95433081550f52 0x1eac41887b90c52) (w 0xc601887b70072 0x7cc1068a8d05c5 0x55602d82068073 0x26520efc12705c5))))))) (q (q (q (q (w 0x100429f432d8826 0xf461ee891486c7 0xf760f9889f0cc1 0x2b7220bc1111439) (w 0x160c00b44d5823e 0x7bc02544f78a96 0x18c415482fa89f7 0x145c2ad8b1a85f7)) (q (w 0x3fc0d9854c8a07 0x2140c984fb12aa 0x13ee335889a81ff 0x56c0ae80a105dd) (w 0x149600f87de8a0f 0x148a0fdc4c503f5 0x53c4c8453f826e 0x15165958030829f))) (q (q (w 0x327a2a5c0931615 0xc7c39945598b9a 0x45c262886e8b07 0x184e09c848a8b9b) (w 0x31721c0c3810759 0x1ab62cb8683863e 0xaf2358cad71171 0xaf618e8c5d04b2)) (q (w 0xf22361c08b0e9d 0x302c11d46dd8066 0x1c0e00f87f28dc3 0x1fc2385c01f0fdd) (w 0xf7c1a9470d803e 0xe3c49c852286a7 0x296450f833287bf 0x13ac50845238cfa)))) (q (q (w 0x126624c8a728e3b 0x2e8a39cc25b100d 0x1ae224bc637092e 0x216439643198632) (w 0x1ae60d680308c6f 0x1d8a396c3130ebd 0x181442e473b9326 0x214487875e8e7b)) (w 0x1261b580488eaf 0x1b5c8210e49 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,8560329695528098078856),(3,125908847091913),(4,25994340317125433633062916),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(15,16979533911),(16,17593863946245),(17,29139205824517),(18,1335320),(19,2951623180726640427013),(24,1474612),(28,122060219932713),(32,4094009376),(34,7416329789343385321605),(35,477437642104176665),(36,170159296342062644643457510480512136101932),(37,980480551227251629401173131293),(38,3800484196624749502471),(39,1033125767164584837124),(48,32038674262801896899411984),(51,999908529421893767),(53,7305658333200229924999),(55,68726725271643),(56,391835709717291015),(57,14647043593583743614985),(58,963862685744332840),(59,6165973851538228195355205413535749),(60,8264573738419761782809),(62,77380587629361430081011912),(63,1139537711398584407),(65,9187491968584946090036),(67,32038969464751920242696214),(68,178283314408939000453610389508),(69,138550613057660),(71,1044945627757289607),(75,828746454008995975),(85,9150634525732254580777),(88,1153060607593316540),(91,1062975421308903557),(93,123708950913159),(94,990907379897245849),(95,127558851682329),(96,15089828501747556081668),(97,136903896260761),(98,47830433603591),(99,3911007003743766126598),(100,1108007568822427798),(102,1139536063473451095),(105,51130847731741),(110,262472003489930288054682533909),(111,1270064574820999191),(116,74357276821027540949966995),(118,120960708944025),(120,140754468610253),(121,125909182554260),(122,98966248267911),(127,32040113216937032216191001),(131,20771337599837721755763337266649415684),(132,262474118076930293647676858374),(133,9999712309),(144,391830761713639443),(146,463922444504342535),(149,262474119663534943666920865832),(167,6789217054780443140229),(170,126455515504777),(171,9187478466033005797508),(172,58280626069529),(178,574474001811953893463502823561),(179,1139540462862303411),(180,123709756448921),(181,12080619552),(182,1071986469257216049),(183,15369576611),(185,56630687973383),(187,2213847995020170379270),(188,562982942327324701),(189,274853519207667371243443904518),(190,1121518367771648162),(191,8228184702363708260488),(194,6789217068524472606781),(195,115457110016053),(196,8560329696077853892743),(197,8389255239),(203,5071152112789361013403091452731526),(206,9298280511169976664088),(212,1153045214430175377),(214,8412530502476195242009),(215,623997043918613871498832306376),(216,139103590449315),(217,1787965337627713540),(218,127008962273404),(221,1035942826683719814),(223,2251609940427045975506725385109570),(224,1548449),(225,238718270792957957),(227,9664471073),(230,486444291670253573),(232,574464933982412659306904363028),(233,88255274419400942389723140),(234,88255274414892394825711620),(236,9445872514449094074537),(239,5838782489),(242,810742502202318980),(243,1026915284316102788),(244,1026919682631049348),(247,436891499951816712),(250,5839044630),(251,60480052568111),(253,123708816654469),(254,558512881160347676),(257,125351506649129),(258,4026769425),(259,126455515504774),(261,7637857366808617689224),(262,6912786473),(263,98531513046213137300832328),(264,53332488618009),(269,7181492294),(270,1121523314164293729),(271,5839044633),(272,139103322169540),(273,12684369949),(275,139103322169477),(276,70125372288514444963946661),(278,68727664844845),(285,307041169708493860410606764060),(286,963853888912793621),(289,391858250309730311),(290,4575283477618826264620),(291,9187519006129992007815),(292,1153045214095057056),(293,14832533629),(294,61029808136214),(295,102266259734690),(298,8389607469),(301,138555177050236),(304,1035950524204638342),(305,77380550686333686760734924),(306,30528181174660752589791238),(309,633901773380099974109601497269),(311,4026966036),(312,8560325190828959309989),(316,10201341985),(318,216195324652363781),(319,1121522215256924358),(320,131401304367238),(323,981902380337037398),(325,118210654445701),(326,6509895697),(329,1134975279375261704),(331,574473397017020715468198314121),(333,238713322386694149),(338,8560320682276428357652),(339,9187514500331408646344),(344,139103322087625),(349,29139474259987),(350,68723033874452),(352,139104932782264),(354,3800421132488487018521),(355,6912925703),(356,887265758219247657),(359,1139523969114210439),(378,9187514498681872695496),(379,4094124054),(380,56629546852399),(381,4027015194),(382,9999654941),(383,56627600433160),(384,14094540948),(385,1108003719927685270),(391,1567320846489067548),(396,15089999660526044921902),(400,68177841807427),(401,307041168527758110209454997532),(402,1139514621721690274),(403,123709756670112),(404,12685050031),(406,126457260597391),(412,80273342496835),(413,10939768893),(414,136904298913945),(416,139103590490260),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(422,62871780490838325389951121),(423,4612185974616713928748),(424,1117016417478754424),(425,4021714505176413519878),(426,11953940559863398596612),(433,495452590437032015),(435,1026932878649892996),(437,7895855029177056305177),(442,70126147137333933349601433),(443,12027664488512367419398),(444,9334863232799689334808),(445,9076816019291618295955),(448,8560226112736668975239),(453,70126147096801536703266948),(456,4990047236500344315688311944708230),(457,15503908999),(458,1035945575865442438),(460,1013430876330262673),(466,9297771570875368996936),(467,9187519001181518635156),(469,5213156216205652856548465168294036),(475,1044958822098567304),(477,846776247694688403),(478,436889300592959505),(479,15053020595190753755202),(481,923326993851793540),(483,81915562631190),(484,932334193106534532),(486,139104932896993),(487,986377388634980484),(488,68727664648261),(489,119860593524899),(492,51132458672198),(494,7382818857),(495,609136625549358437523694878855),(497,12130544221903226470881691335905116169),(499,1139548160517578940),(502,1121523316177797284),(509,8707908163813708087502),(510,8389271631),(511,756672915240050728),(513,549492486155345988),(517,65894242622850079749456006),(518,5838905369),(523,1135006621899997308),(524,1076487318427402390),(525,8781663611061588770958),(527,986396082614501511),(528,5050891988826462662457761843183748),(530,140752589643936),(531,1153060607929049303),(536,137455464013987),(538,68726322380853),(543,139104060448956),(545,1013430876867469457),(548,1013431426019033128),(550,8389001245),(552,1751949738842415122),(558,99515802632216),(560,139102583545977),(565,68722228437009),(568,68010194902612203172790417),(569,68724644716614),(570,140754468741339),(571,89620399005729),(572,139103053660256),(575,1121523864993964185),(577,8560329705974398599375),(578,122060220711062),(581,1013428127551529110),(584,12684894256),(587,75264155698218545339392178),(588,4685803661178150183250208442335364),(590,127008962699471),(591,125908510998661),(592,8560329692229227577479),(593,138003609215111),(594,238706724847099912),(599,563003284902903825),(603,262472305979671133941301526556),(604,982950687764323439362969903122),(605,9076811512392852299977),(606,563008234383228988),(608,657599221733793817),(612,3726571094802340061209),(616,119687567288493311217205314),(618,17614360195764927892965315670062587908),(625,125909182669001),(633,127008694263961),(635,9076811512392852275335),(637,1139534415682732237),(639,32987026743317),(641,127008962420909),(643,74960042364633607356711057),(647,262463237855234218180017823750),(652,905307647808536721),(654,123709488152729),(655,125907571515539),(657,262463237560063796651325702148),(658,1139528366891671624),(661,8388845585),(671,1040449725516685447),(672,75264155684696749931561094),(673,136904701288617),(674,1153058405080047668),(675,16912769134),(676,127007083225174),(677,905324690909896839),(678,328785314934104086),(681,1071984270166769830),(683,1031423831812808851),(684,72241878042672865983471784),(693,136904701313193),(694,7674566194725924208775),(698,8043748802220925706402),(705,684615866931126296),(706,4645201700444790253693602452676741),(709,71335183677961894102368397),(711,1044949476249731207),(712,4026966057),(713,3726683708984293662752),(714,115458989695109),(719,1108003719121936531),(720,1639370194458083372),(721,1639378441399271468),(727,4026769433),(728,626467786025566774630070681732),(729,4095636594410358423596),(730,1135037413527748780),(734,1648378493358686254),(738,4990064567963310287404148496597126),(739,131407076245678),(742,1013422629590573209),(745,436892599463739424),(749,6912925737),(751,127008962617545),(759,15905824828),(769,68722496839697),(773,77380550686333686760734917),(777,1013428127551529107),(779,16912982191),(780,495452590168531017),(781,22542538678277),(783,1153058409308528824),(784,136904567431383),(789,68725852823612),(790,2751701009),(795,4990005140187388196255666880643097),(797,32947139744644019507281964),(798,5192920855578561770446112022798505),(801,563000534513369133),(802,136904298913993),(803,3557007385),(804,68722496970784),(806,1002753497152480338513062150150),(815,138546787033113),(824,1751936540138848260),(825,1153045214564819104),(826,1769950938648330244),(827,1787965337157812228),(828,9076816018191838306482),(829,1751958533056086060),(830,1823994134176776196),(831,3318039),(832,1842008532686258180),(833,68726724927517),(834,247607957346947703477079523334),(835,1139536614907412668),(836,125908511482057),(837,3350799),(838,980480551227332694194465800221),(839,16711999672),(840,109955994886169),(842,3252503),(843,454903699236659205),(844,1013411081496985736),(845,3350807),(846,3350811),(848,3252517),(849,7382769751),(850,563005483322351657),(851,309517049860838085356178350126),(852,1121527164602982598),(853,252559716987521837668862312452),(854,130300516933661),(855,1769972931565568044),(856,900788651460984892),(857,1783483730447679532),(858,14499618272979467206722),(859,1819512527466643500),(860,8412152194057900466201),(864,67625804152854),(865,138550612819992),(866,1139536613296603300),(867,139103322128580),(868,262471701406026817888745537580),(869,3318085),(872,3252551),(873,262472305868950137102397882384),(875,14794766178158820032578),(876,14942340130748496445506),(877,14610298737421724516418),(878,7637681711578803675270),(879,1837518131762454546),(880,20605184110272963916698429520840228892),(881,139103590686889),(882,9150553446643296927864),(883,7785431311701242953865),(884,3318097),(885,3318109),(886,3318111),(887,80273342496875),(888,126450682732569),(889,16846086294),(890,756685010740740136),(891,262472306053458114634320543810),(892,1026900988382969956),(893,900800198816596040),(895,1134987379439861884),(896,1135033558256492585),(897,1139537163924217958),(899,13758783636),(900,963850593599782998),(901,1139533865389334624),(902,1139536064412590180),(903,1035908187637710950),(904,684627416702812184),(905,1008886589873487968),(908,657604719426961424),(910,8228216244057733791768),(911,887310291930628229),(912,140754468692168),(913,900803498021822473),(918,117653516034101),(922,115462211051653),(924,138555176222816),(925,1026889441228890192),(926,1040456322922389654),(933,9445872502353862181033),(936,8389091360),(939,7895593813251373473817),(941,3154378774),(947,129757876101316),(952,125357748822163),(953,7895895594564756512854),(954,3911007005393234894870),(956,756673463385301032),(959,1026940575633997924),(960,7895967656007152246870),(961,129757943210147),(962,1049454175321366676),(963,712723),(968,454900949786730537),(975,98530332314965985013850118),(979,122060220711091),(990,16911933493),(992,123709152665801),(994,125909182521480),(996,564561413225786108994502443156),(997,936859236700397701),(998,1117012568181407864),(999,1044962113653235737),(1000,8412697197792869286036),(1001,4612140932571314167849),(1004,1116972980930379896),(1006,756688860038086696),(1019,7748321630426986422324),(1025,9187519004480523280552),(1030,1013429776953188487),(1034,1008890439170834528),(1038,1013420430365892744),(1040,32988100501521),(1042,463922444504809545),(1043,1024094),(1044,68916667739741308687400985),(1045,463922444504735766),(1047,53330340814865),(1049,16711999713),(1052,1153060608667254932),(1053,434198),(1054,657599221734547517),(1055,84122774044758),(1056,115462211010693),(1057,115462211281029),(1059,2150148367250544283765036835766278),(1061,9445872513349582553256),(1062,1013411081497002120),(1063,120960373399705),(1065,833250051756556328),(1066,1013394038865428616),(1067,1153058407294869673),(1069,8707894651363880632489),(1070,1040449725517078678),(1075,122060220735623),(1076,140754200109240),(1080,1153045214430568608),(1081,3557064724),(1082,756688860037414952),(1083,1116976830227611700),(1084,1153060608197492924),(1085,262470492037476332793191841836),(1086,140754200223928),(1087,103366442524819),(1089,14765711508),(1090,8523427206779433664659),(1092,7896039713597162946600),(1093,1044947826982305928),(1094,1108003719927636103),(1096,9076843046386605293731),(1098,562979092895604761),(1099,794715),(1104,6308945942),(1105,563017030140600349),(1106,29140413816852),(1107,3557007380),(1108,68725986730013),(1110,328789163828887577),(1111,124809201172684),(1112,14765301893),(1113,72241878047169870420320452),(1114,269902968640626434001976442908),(1115,135254830145686),(1116,8389361724),(1117,8389402653),(1118,83571273113624),(1119,138548666441752),(1120,434214),(1121,454896551270432809),(1122,1044961022799585444),(1123,328801260268757017),(1124,127557107785864),(1125,990847447385677865),(1126,70126147051756743531069572),(1127,68725651185693),(1129,92365486620705),(1131,274854729019115366590001463342),(1133,770099),(1135,1135026966690889852),(1136,563000534983155732),(1137,1958013),(1138,454892702778163205),(1139,135254628819094),(1141,68727664902197),(1142,463926290513526825),(1143,4026966052),(1144,67627213692964),(1145,9335097462319832735945),(1146,463926291520200745),(1147,999894785526513806),(1148,83571272818712),(1149,2056286),(1150,5132058759699407531524040141357188),(1151,8389042208),(1152,135254628819091),(1153,68725986730009),(1155,53332152991769),(1156,56628405936150),(1157,11878760480),(1158,125908243038405),(1159,29139004497928),(1160,140754200363239),(1163,1450016),(1165,1035947774888738918),(1166,436899746289025041),(1167,6912614447),(1168,88512363921416),(1171,963839047922098262),(1172,139105000005857),(1173,756683907134595081),(1174,1013411082570768519),(1175,47834259308569),(1176,40134322102279),(1177,131406069620886),(1179,463910896545333273),(1182,53332488675353),(1183,2751725585),(1184,463918595274252313),(1185,53332152991766),(1186,4612122900580148682777),(1188,563003283292266521),(1189,29139004497942),(1191,436900845800652817),(1192,3578997142212260896793),(1193,125908846542981),(1194,328785314934104084),(1195,3726571094801937383449),(1196,963862685744357416),(1197,140752589529248),(1199,8389361693),(1200,657599221733957652),(1201,7315234848),(1202,139104933036233),(1203,69521425950598736859283590),(1205,13154820243),(1206,1121531562716209305),(1208,1008859096646098965),(1209,123151745032217),(1210,14430011540),(1213,1153045214564942031),(1214,136904567431352),(1217,1121523316177813670),(1218,1121520017173348559),(1219,135254360244374),(1221,1031446924644434117),(1222,33551491928950896100589612),(1223,1112492474403037348),(1229,1153045214564835488),(1231,1153045214095073440),(1232,16912654389),(1234,1112490273768939653),(1236,136904701681848),(1237,846777897163571353),(1238,109408319979558),(1239,1153060608667295932),(1240,1842030525804879918),(1241,14765432979),(1242,9076843046387410083975),(1243,115461875736729),(1244,136904768757944),(1245,1022418282630906004),(1247,118210654806169),(1248,1013430327111630998),(1249,8389492828),(1250,1040457422433992870),(1252,139104932782281),(1255,8781650092015966797969),(1256,136904097587398),(1258,139103322128532),(1260,1024110),(1261,138553900974141),(1262,138551887462461),(1264,140754200363223),(1265,136904768676024),(1266,136904298799288),(1267,8117382633035467374724),(1268,139103321661585),(1269,139104932667576),(1271,8449491592453157101716),(1274,22542538645512),(1276,9335183030162929844424),(1277,138552827191382),(1278,53332421115933),(1279,981897982156013608),(1280,204819),(1284,770107),(1289,139102315454665),(1290,120960373399685),(1295,1819512527668027438),(1296,118211393142934),(1297,68727664812061),(1298,963839046244343894),(1299,56631627382820),(1300,8187682863),(1303,92367365840936),(1304,37480722203628425615786028),(1306,1139547059999326328),(1307,401455),(1308,99516138307731),(1309,79167052021785),(1313,127008492937417),(1314,8388845593),(1318,139104933036216),(1319,127008492937366),(1320,56631425687559),(1321,56631627210784),(1322,59380540940324),(1323,463924644199129120),(1324,3154452512),(1326,59380540940356),(1327,17614238568165740544017971682778382365),(1328,88520954478620),(1329,88520953921552),(1330,77380587498732848476881044),(1331,14429167637),(1333,1548320),(1335,67076719501344),(1337,108312969494662),(1338,22542136057863),(1340,64987068151839250660401172),(1342,8188076111),(1343,901179),(1347,6509953049),(1351,125907571474579),(1352,1117012568382709880),(1353,1026936177184374916),(1354,55528894308372),(1355,138553499295951),(1356,121502545199136),(1357,1013430876330598560),(1359,563003286043754525),(1360,119860593524764),(1361,9445804946159153053865),(1362,14942340134597927993410),(1364,1826854),(1365,436900846203641888),(1367,99515802632220),(1368,8388870173),(1369,118210990350469),(1371,74357498236005667501834374),(1372,15436906723),(1377,140754200477897),(1378,117656133574742),(1379,1237030),(1381,549493036985049138),(1384,125352714993725),(1389,6912622639),(1390,17614360195764927892965315670062546948),(1392,123709488177287),(1394,7674638256168252850309),(1398,563003286043729945),(1400,905324690909896837),(1401,828750302635278483),(1403,1139548160517742812),(1404,139103322013844),(1405,1153060609606852828),(1406,846777897163423897),(1407,3557031965),(1409,130298906689604),(1411,74357424376962982666748038),(1415,1108007568822427783),(1417,828750302635262087),(1418,130298906443812),(1420,68915560935102388437680260),(1422,9187550532977523703905),(1423,129757876101284),(1424,14765711556),(1425,1121526065091354820),(1426,5132066198220934963634022787743912),(1427,815243901531111464),(1428,1121527164602982497),(1430,125908847050953),(1432,9445795942809799827632),(1433,1153045214564786336),(1435,14832083004),(1436,9224480049372071608498),(1437,14765670533),(1439,56631157776457),(1440,53327991848980),(1444,8301827550826086908040),(1445,1153058408234393753),(1446,1139534415212748953),(1447,490925348289396781),(1448,136904097587350),(1449,81920126033942),(1450,135254830145734),(1451,6510051357),(1452,6509994013),(1454,950360688592978068),(1455,1031445274437263513),(1456,125908511432852),(1458,1013431976714698897),(1460,9335065933273747423377),(1462,1153058410314768537),(1463,1108012517094449353),(1464,5903647236803349586053),(1465,1121523862712123545),(1469,53881573187643),(1471,391853302507315220),(1472,127008023060630),(1474,56631359103017),(1478,8187772975),(1479,16980385952),(1481,29140413874205),(1483,125908175888532),(1484,8560329699926145007752),(1486,139103322169492),(1488,9999654948),(1490,140754200355017),(1492,1153060606586691772),(1493,1826941),(1495,17181909223),(1496,1108007568553951367),(1497,140754200355045),(1498,463926292795433001),(1499,47833453633555),(1500,122060220784775),(1501,463918595274121235),(1502,4094124070),(1503,136904097587335),(1506,8560050449808729710601),(1507,139104932921559),(1508,495452590436966473),(1509,136905708339425),(1511,1139538264443338916),(1512,1108003719927357575),(1514,140752589652175),(1517,1139541011276013700),(1518,8389402711),(1519,9076843046387410395302),(1521,6912647209),(1523,29140078297108),(1525,1153045214564942025),(1526,139102650998985),(1528,463918595878494230),(1529,8117513257767505510534),(1530,5838782483),(1531,53332488560657),(1532,1008890439305035872),(1533,1801492083522560018),(1534,1252047978764632082),(1535,122060220457095),(1536,122060220211335),(1537,901142),(1539,262472003526792244406432153644),(1541,53332622811168),(1542,262463237744553761983627837444),(1544,40134926172177),(1545,9298059812248247607377),(1547,1071984268623061157),(1548,1008926177124515936),(1550,6912647215),(1552,8191322730618124664967),(1554,1117016417612955768),(1556,120959769190533),(1558,990907379897245829),(1559,454892702644117512),(1560,1139534415548506272),(1561,56630956449865),(1563,139104932864184),(1564,486445391383273513),(1565,36876037932891126331031596),(1566,56628070391816),(1568,74659581981825655412949145),(1569,1139548160047980764),(1570,436899746758729745),(1571,127005673316377),(1572,2751668241),(1573,1139536614974103716),(1574,5050909320894186727920939218616524),(1575,136904298660009),(1580,1008885487810912285),(1582,8389492796),(1583,9298167939327006965956),(1585,139104932921528),(1586,1819512526325678109),(1588,6510272537),(1589,139104932528297),(1591,67077122302031),(1592,15944596504596),(1593,8389042212),(1595,125907840344228),(1598,70126184003803232857030790),(1599,83566440677396),(1600,1112516666678870180),(1601,126455716831366),(1602,1121531562514907305),(1604,136904298537113),(1606,9335169517714511872120),(1610,22541666271249),(1612,8560320698774204096645),(1614,184663529318678545),(1616,9445795942808659026095),(1618,262463237855265752722788368388),(1619,512560070679870683213390626860),(1620,3557154857),(1621,74960780054221777002504212),(1625,40133852299281),(1626,1139536614974365892),(1628,16980582631),(1631,1153060608063275196),(1632,1237045),(1633,136347495178265),(1634,83566977785880),(1636,1139532215585407016),(1637,684626314707345432),(1640,1044961022799741061),(1642,127008962584740),(1643,328791912003870725),(1644,139103053660188),(1645,1819512527667970077),(1648,32989308690452),(1651,125908712800453),(1653,6510051353),(1655,6107619350),(1656,1076480171736342663),(1657,123151745261621),(1658,123151745196052),(1659,123155302318133),(1660,16980385945),(1662,139103724937380),(1663,9335079445721226248392),(1664,55529364168745),(1666,14765744324),(1667,16980336836),(1669,436896994557108244),(1671,9445872507300859060397),(1673,139104932405401),(1674,463918595274252310),(1676,56630687899673),(1679,463918595072925721),(1681,810731505945059460),(1683,391853302507372569),(1684,65894242622850078675615876),(1685,9445872497403442348194),(1689,1035911484024823841),(1691,436891499951816733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675976 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150402d85cf0765 0xeea3b7c5171306 0x46417643bb855e 0x14ba3c6cc2908da) (w 0x1ea65d987a58b92 0x242a3d5c31504dd 0x33c41d947ad862a 0x1ec61d885530f5f)) (q (w 0x6723d9c2730255 0x1ed610488bd1972 0x1ede66282790665 0x1d0a3dac2eb0f69) (w 0xbac3da87b99066 0x1644018456b8ad6 0x1e5c3dc860d12da 0x1a3a3dac5630ad6))) (q (q (w 0x1ed418a803105d2 0x32e439c47b58f72 0xc542c847b58f6a 0x1ed641987b48f73) (w 0x2cec087853f0685 0x1f5622988831642 0xe243f4c1351441 0x339c0748342905b)) (q (w 0x220c66883df0906 0x15ac30684531642 0x1ed2241c55d0a2e 0x20d63a0883197ba) (w 0x35a2b6c1a30ad9 0x17145d280a30ba2 0x15ac30685171652 0xc206bc5630f6a)))) (q (q (q (w 0x1e642b1896d0f72 0x35c41bc56b0c1a 0x35e41a81a30ada 0x2e944b685c90b15) (w 0x15b62ae85170c1a 0x17442ac82e90c3d 0x17144da80b501aa 0x145c2ae8b290ada)) (q (w 0x68c3da856b0c1a 0x35641a80d7106e 0x2ca42ae85170f51 0x31cc01840d78f6a) (w 0x7920f0c1bd03c2 0x183406b81e112da 0x35e41a855d0ad6 0x17141bf835f0b09))) (q (q (w 0x2ca406b800b156e 0x15ac30685170aba 0x20ba0f0c8350f6a 0x7843cc872915a2) (w 0x3563da856b01aa 0x35420e873b0f69 0x14bc02180d683c3 0x157428b85cb1646)) (q (w 0x3540f087b51652 0xa8c2b587951186 0x25b401840d5862a 0x20d4306856301aa) (w 0x35e08b803081ab 0x3520f0c8f111d5 0x1cf440140d59062 0x1ed423f88bc86bf))))) (q (q (q (q (w 0x1d5206ac56301aa 0xc543da8b570f72 0x3562b580d50062 0x115459c82c30cb1) (w 0x2eca161c6330986 0x3543a2874f0cce 0x33441687f08ab3 0x15ac2df8b291022)) (q (w 0x15b62ac87b501aa 0x3343f884cb0fa9 0x942b588110efe 0x16162b6855901aa) (w 0x114c32583f318bd 0x13c42418ce707f6 0x157428b80250f6a 0xfce2c2856d1766))) (q (q (w 0x2c00b896d0841 0x15ac30683f30722 0x157428b856d0ab2 0x2c9446f43918b0a) (w 0x2ecc3b784110bbe 0x15ac30685171652 0xfce2b480d50f6a 0x108606a8cb91021)) (q (w 0x18342b4896d07e6 0x1fea1c8c3910ab2 0x16dc06a8cb90d46 0xfce21087b51652) (w 0x14bc59180430931 0x11645d983df0b92 0x145c2ae8b2907e6 0x15ac30683910842)))) (q (q (q (w 0x1daa1c8c0250f6a 0xc40e282a31726 0x15ac3d183910116 0x1d3a1c8ccb901aa) (w 0x3561c880d51972 0xe462b4876f0d51 0x10e4216880d0815 0xe1c4da83b087bf)) (q (w 0x10ec2e78c4c87e7 0x44694440b8ad2 0x6ac14088f68843 0x26606a813f0132) (w 0x26437f8bdd0e11 0x4f42b48b1d0b82 0x1d8204cc0d5027e 0x26409ec73912be))) (q (q (w 0x32e4277840b076a 0x117c1f9854106fe 0x181422a845308ae 0x18342b48ba50a86) (w 0x241c3844099894e 0xda44b582818e26 0xa061b4828087e7 0x150c414811d1285)) (q (w 0x126c51c813d01aa 0xd6c140801b0986 0xe0c1c383f306ae 0x129c06a836906fe) (w 0x4f21bfc0991086 0x2a5a1f9c4a70986 0x18341f9801b12ca 0xd7a205c96b06ae)))))) (q (q (q (q (q (w 0x3540d687950272 0x10b64b5835b0a86 0x24f221cca2f0f45 0x102c21680d5094e) (w 0x15a43e780d48817 0x154c3d78b98885b 0x290c5e88059092a 0x6b43ca86f506be)) (q (w 0x2e942a180d50722 0x10b42b4860d1086 0x20cc205837f0132 0x10bc00b43918062) (w 0x106222cc3e9085b 0x5c2a981ab8356 0xecc1ab805900b6 0x4fc22c83ad0312))) (q (q (w 0x1c4c1f9856901aa 0x210c1bf840b0722 0x26641980310132 0x23c06a8c490e4d) (w 0xd0c1c387970ad2 0x26cc22a8d051086 0x1ec21bfc5430efa 0x6aa1c8c05900ca)) (q (w 0xd5c67880170312 0x15542a9860508ca 0xe4430680d5027e 0x10b20c4c56906fe) (w 0x62402d83b31116 0x210a0c4c37f0ad2 0x6242a087130c0a 0x1e320c4c9b30a86)))) (q (q (q (w 0xe1c0c441ab86ba 0x188c0d589b30e26 0x6262a1860d0ad2 0xdfe06a812716a5) (w 0x181422a8cf10a9d 0x6b21c8c46708da 0x3521bfc0d506fe 0x114c44643f39a16)) (q (w 0xdfc3aa83f30f2a 0xe4407b82cd19aa 0x15a430686230a86 0x1d541f9879486ff) (w 0xe4435181ac8723 0x154c2db854301aa 0x16402d80f706be 0xdfc13f83b3074e))) (q (q (w 0x16e0c485690a86 0x26cc02d83490a81 0x18342b486230356 0xe1c140405b8a86) (w 0x26cc0d5805b0706 0x15a431188330132 0xc42a180d50c1a 0x17243c181ac80b7)) (q (w 0x2ebc448855108de 0xd241a2821d0ac6 0x35430687130dea 0x231c3f040998a86) (w 0x241c41441898f2e 0x11b41a583650312 0x26450a811908a6 0x26cc2a180d506d2))))) (q (q (q (q (w 0x6ae2b18ab68133 0x150c3068a150c0a 0xd240d5421d8132 0x150c3068099043a) (w 0x182458c40999366 0x2dfc3f741ab9526 0x1fba10ec7970fc2 0x3543cb87e100f2)) (q (w 0x1f3c41440798a86 0x1e413fc0d50a86 0x1e604c83930ac6 0x244423382cd0f49) (w 0xa0628b860d0c46 0x91e2df8ce7048d 0xd7e23682cd07d9 0x1aa41408455048d))) (q (q (w 0x91e04c856300f2 0xd7e4d48ce706bd 0xd2c0c4892f1051 0xe3c1b4854301aa) (w 0xe3422a835f0896 0x8720c4c099048e 0x11b407b856304fe 0x35422a835f0312)) (q (w 0x91c1c7838d0a86 0xa042a841898132 0x62403c85170aba 0x183404c824700d2) (w 0x4644588b5c80f3 0xc6c3af4099942a 0xc441980788313 0xafc24b405b80b6)))) (q (q (q (w 0x1e0c58f83fb049e 0x145c2b185c10b92 0x2ca409e40798a06 0x1e654b84a700f2) (w 0x1e8c10ec4391171 0x4f43e781ad048f 0x158c65c8baf00f2 0x16c41984a70d1e)) (q (w 0x16e018854301aa 0x1d7a03cc0170841 0x22943af413d8c8e 0x354323805a835b) (w 0xa06522876084ff 0x35215fccb90ed5 0x16c13f82bf1206 0x16c419876080b7))) (q (q (w 0x2d3c31f405b84fe 0xb9c01840d5863a 0xc6c151817884ff 0xafe27387f082f3) (w 0x8ac55184e90b8d 0x3d41948261103a 0x17ec26384670cae 0x16c5e3861d0bee)) (q (w 0x215c4f2857d1912 0x16d4598435f8cda 0xeda13dc27b047e 0x11042f2860b0456) (w 0x8ac13d85c68457 0x103c3e080950f8a 0x278431e85fb04c2 0x16c4f2835f0c3a))))))) (q (q (q (q (q (q (w 0xc2115c66d0afa 0x1f7c17381271076 0x19b42be89e1189e 0x8ac13dcc890e7e) (w 0x116c09c84868457 0xd7e18a88b885cf 0x92a1bfc1911475 0x9ec3368beb10ae)) (q (w 0x131c5f5424b8456 0x13c412587390cd2 0x31da115c27b0456 0x8a621d83590452) (w 0x1e8a125c35d18f9 0x4d439b427b8cce 0xe36495814a870f 0xe521c8cb3b0de9))) (q (q (w 0x2bf4018406780ce 0xe9e6738b208727 0x3dc43a8d0b0e6d 0xede3bc87a28767) (w 0x1d521f6c37d0fd1 0x4e424243f395da 0xcd417c8cda8817 0x258c60342f996ae)) (q (w 0x137425b81950ea2 0x124364441987c2 0x28243aa819512c6 0x2e3445c83e10832) (w 0x18a4018831511d6 0x1e4c38d848d02d2 0x10f4220844713fe 0x11243ce878f0a16)))) (q (q (q (w 0x1e5c0d28b8f0f46 0x6945c787a31756 0xd6c1ba40498f2e 0x1cdc323875486eb) (w 0x106659387dd0062 0x220c10ec4a70439 0x1f7422989d50f46 0x10b621e84fa8843)) (q (w 0x11262d28ce70ecd 0xc0407b87ab0f45 0x45c3e8445988a6 0x15bc1e283c108a6) (w 0x1d5208bc47f0af6 0xf0417a84cf153e 0x45c39b819f00b6 0x25ac37a41178062))) (q (q (w 0x114c1ab8ab3111a 0x1164018860f022e 0xecc3aa41178f46 0x25641f942f58f2a) (w 0x1d521d9c7a3022e 0x214c383818516ae 0xc430a83b30e6e 0xece3d1811705ea)) (q (w 0xf0618a84b311c1 0x5cc33b43c58eaa 0x1e743c784f909a2 0x3f4082805b0f36) (w 0xc0422587550966 0x1e541e283d501ee 0x45c3d183b311a6 0x1e8c1e28874822f))))) (q (q (q (q (w 0x13ac4ff417381ee 0x114c3078b510606 0x4ec593816a8767 0x45c39b819f0766) (w 0xbd20b5c7a302e6 0x5ac5178755128a 0x5ae3d181730e6e 0x27fa0b9c1a316e1)) (q (w 0xece24a82f589da 0x45c278805b035e 0xdea0d7c16b1106 0x274437a857501de) (w 0x183c3b68b51177e 0x2d841ae8ab90766 0x16c4ba8883035e 0xc2077c16b022e))) (q (q (w 0x14a458c4117855e 0x11b404c8b5d0c46 0x5ae23386090bf6 0x1d20d7c4a909f1) (w 0x10fa03ac0ef076e 0x4540fd42af8b56 0xdee00f881e83f7 0xece550831b11bd)) (q (w 0xb3611982cd046d 0xc20ebc1d70061 0xb4401842e985d2 0xb5616a803085a3) (w 0xc2169c2d30061 0xb6401842d785ae 0x46e159811a85b3 0xc2086c10d0061)))) (q (q (q (w 0x44c01841118222 0xb2e16580308227 0xc208cc1190061 0x76c01842e585ca) (w 0xab6156803083b7 0xc20eec1dd0061 0xacc17641e383c6 0xbc615982f085db)) (q (w 0x792177c2b305dd 0xacc0f441e58566 0xede427803083d3 0xc21e2c9b70061) (w 0xc9401843f3937e 0x112e4dd8030864b 0xc222cc9e70061 0x210c018445b8ee2))) (q (q (w 0x120e532803088bf 0xc2246caaf0061 0x2d2c018449796be 0x12a65a680308933) (w 0xe2a268c7c90061 0x2acc018438b8566 0x3b6076803089df 0xc227dc5570061)) (q (w 0x2dcc018452997e6 0x150e61680308a83 0xca22a7c98f0061 0x27bc01843298566) (w 0x154e15985b08aa3 0x311a2abcc990061 0x310401845598566 0xde615983788abb)))))) (q (q (q (q (q (w 0xc2135c26b0061 0x34ac01840b7816e 0x6160c280308ac7 0x348a03fc2b300fd) (w 0x59401845698566 0x11fe23f803082cb 0xc22b5c9ab0061 0x2f4018456d9366)) (q (w 0x16164b58030817b 0xc22c5c87f0061 0xacc20f43ab8756 0x117622e8030883f) (w 0xc207ac2b301e9 0x22c018416982d2 0xa5e15982968117 0xc22d8cb5d0061))) (q (q (w 0xacc28345bf8d86 0xeee1dd80308a0f 0xc20a7c14f0061 0xacc4664417882e) (w 0x17162e680308b83 0xc2281c5030061 0xb0c01845c996da 0x6ae0d580308587)) (q (w 0xdd204cc0990061 0x5ac01842b38566 0xc6166803082d7 0xcd451b8cdb0b5d) (w 0x101437b42cd8322 0xdd63148661104e 0xff61fe818b0741 0xae20e1c1030385)))) (q (q (q (w 0xc2c18c45cb847a 0x173608a89528633 0x48609087d70971 0x15a225cc4530f81) (w 0x174645b85cf9676 0x121400c81970035 0x2cec2b4811b0916 0x65e25c84530bee)) (q (w 0x2b8426784530ba2 0x19ac55884168ba3 0x117438c818f17d6 0x1744277856d091a) (w 0x17462678ae10886 0xe1424589c1002d 0x13840cb80c88c17 0x15b4072848b0036))) (q (q (w 0x105a009c4b90026 0x65c5f5866b104e 0x3262738ae10ba2 0x63e0c7833b0665) (w 0x14a447e8719082e 0x12e4277848d08ba 0x114c25d844315c2 0x46a0cbc4e716aa)) (q (w 0x4c06481971676 0x4dc305401388a6 0x43c01284650686 0x12e4229813f1852) (w 0x4e22984670026 0x6a064c31f11c1 0x4c26284bf0c26 0xebc60086dc832f))))) (q (q (q (q (w 0x21041e4431f88c6 0xc7e1be8453063e 0x2b8418f84c70a8d 0x4c0cb844109ca) (w 0x1e2c0c78718875f 0x273c00780250ea6 0x16dc20d805f063e 0x65c00984c7075e)) (q (w 0xdf4272848b0882 0x18a41d9864080bf 0x12fc262805f11be 0x4e00984a7098e) (w 0x1bf433e86970b41 0x263433d86b700de 0x14f40fc82a908e6 0x27642dd82e305be))) (q (q (w 0x6fa02fc8271402 0x22e44ec8827095a 0x63c25a88b8831f 0x18ac45a418f8636) (w 0x77a0cbc8b918ba 0x2f6c11041bf83e6 0x77e009843f044e 0x50433b8c0b0db5)) (q (w 0x17f416a431f8206 0x52407b82d486fb 0x12143d3811d1212 0x267c6468512875f) (w 0x169c2b8852c8767 0x108c013435986b2 0x792013c2910166 0x14b4234803f04d2)))) (q (q (q (w 0x2ce2fc85fb1902 0x105e2bc81dd0a69 0x106e174837d0b91 0x1b402d82ff0fe5) (w 0x26c3b987250f2a 0x45434c42ff801a 0x1cb4680442385d6 0xb8408e88548887)) (q (w 0xba434c42e18546 0x1fcc0f982e08917 0x122c211879500b6 0x1e5217fc2ff022a) (w 0x1fe464487f10886 0x6ac2ae86228847 0xba42a280d70756 0x108c17f877b1912))) (q (q (w 0x230417441ab8ff2 0x1fcc0f9897d05ff 0x1fe40d5879500b6 0x1fba0d5c7f91912) (w 0xeae31c81ab13f6 0x106e20d85fb0f09 0x1fea211c4571525 0x110e3fc83ab1a26)) (q (w 0x1c940d5828d0fdd 0x122e22187950346 0x1fe402d8be30fe5 0x5aa25cc4430f2a) (w 0x151406b83930c9e 0x12e417483ab0ff6 0x5ae24584430ff2 0x25c3ef8c110e49)))))))) (q (q (q (q (q (q (q (w 0x78c3048709172e 0xb64169858b037a 0x20bc39242d381ae 0x5740d281a30fde) (w 0x20fc169830501ae 0x24743f741e383c6 0x119c0c681a5094e 0x1c2404b872502ba)) (q (w 0xcaa04bc7df107e 0x2dc2a1826d0ca2 0xab408b809706ca 0x112c2d882d5172e) (w 0x25e06b82d303c6 0x57a0f1c3650aa1 0x13ec3c081e3107e 0x25e06b80970f2a))) (q (q (w 0xb8c02982ab0259 0x1a540f9820d05ba 0xed2029c6b30b66 0x147c0b786e70ae2) (w 0x2ac43aa41e386b6 0xb4e1f484cc84db 0xb4a1c9c4070021 0x11540b781e307be)) (q (w 0x12ac52f43ab8a3e 0xeac2b882b287bf 0xfac20380788567 0xd6c2bc885b0762) (w 0x5bc37384550c0a 0xe4a1d5c1e30a3e 0x18141d8838b11e6 0x1b9c1ad82b30ae2)))) (q (q (q (w 0x147c22a816f03c6 0x10bc03c42b38756 0x78c159849707d2 0x12820f1c51f08aa) (w 0x3dc1e042b38abe 0xeb404983448717 0x6340334393876a 0x3243b0406789fa)) (q (w 0x130c1c28067074a 0xacc1d884950936 0xe5c28d8093002e 0x10742538b9701ee) (w 0x10bc2208b2d07d2 0x147c39a85710726 0xd6c0f183c502de 0x133405385528193))) (q (q (w 0xd141e783490762 0xe4c1f484410192 0xf1459687350ae2 0xd6c0b7851f03c6) (w 0x22bc2d283fa8193 0x311438b41e3899a 0x12943a742b38e66 0x12943a143858e62)) (q (w 0x13f21c9c7610e4e 0x3244a483a59996 0xacc03680c9070a 0x10bc0f184c30726) (w 0x10741f48441088a 0xd6c1d883ad00da 0xace25385710192 0x133422a8ba1172d))))) (q (q (q (q (w 0xe5466a85df037a 0xacc237801f152e 0xa943b5438589e2 0x1a242b8835b19b2) (w 0x78a1c9cb6101ee 0x15c41ad8bed1a0e 0x64c0e843ab8d12 0xe2c1d5874f03a3)) (q (w 0xd6c5b080f70726 0x13c425385710192 0x1d7c0e887408717 0xd6c1c2838b047a) (w 0x74625385710192 0x22521c2c4c70e15 0xe5466a838b837a 0x201c3b08743152e))) (q (q (w 0x7441c282b30192 0xf0628281828727 0x103c20984110bca 0x794073801b044a) (w 0xd4134811b0ad2 0x17ec640852d172e 0x15c4064835b0bf2 0x1f1426284e30882)) (q (w 0xd400d834484d3 0x5bc28b8cd516de 0xf04490851087d3 0x17921f5c06d0882) (w 0xfaa065c5110196 0x2a3c07380e501ee 0x104c130816f068a 0x131413483e9072a)))) (q (q (q (w 0xacc1c987c509c6 0xcc14b8b9684d3 0xa9204fc35b013e 0x9a4547874f01ee) (w 0xe4c3e2809f068a 0x3241ad816f070a 0x9a60e882b30ae2 0x22dc2fc86ad0a59)) (q (w 0x8940f2429786b6 0x13341c58c76844b 0x15a414b82a5892a 0x201c5b08571013e) (w 0x3243a187610756 0xe160e882690026 0x3965b080e5052d 0xf3c01f86ad0a69))) (q (q (w 0xed4169849501ca 0xeac4038761070a 0x7441348b610026 0x3962b8835b02de) (w 0x278441186830ed1 0xed429a85970baa 0x15c41ad8033007e 0x22a43b4403396c2)) (q (w 0xcc0ab8823100a 0xce0098b6102de 0x55e00983ab0549 0x188c138822903c9) (w 0x1da20e8cc770ae2 0x7443a6882302ae 0xb4c63b83b5006a 0xcc24a8481099a)))))) (q (q (q (q (q (w 0xd6c00983830756 0x39415985710192 0x32444a874c8067 0x39441181bd0ed2) (w 0x305c11285e0806b 0x2a4401f841118fa 0xd042d28a350ab2 0x15c41ad80351a0e)) (q (w 0x1fe4064874d0566 0x179201ac03301ca 0x39c0c883c10f5a 0x10445cb83450ad2) (w 0xea404f8413152e 0x9841ca88230c0a 0x335436288c518fa 0x5bc3a68769006a))) (q (q (w 0xacc2b880c906b6 0x2b0a01ac03301ca 0xe5c115866d0166 0x177201fc57106b6) (w 0xfc54b85a50cce 0x31f41ca83a90822 0xacc019803500b6 0x1332019c57106b6)) (q (w 0x181404a83590f8a 0x107c5cb83410b82 0xd6c019800b01ea 0x46a019c5710192) (w 0x11b4302845719a2 0x3241ad803308ca 0x10bc1c040338ae2 0x11040f14035802e)))) (q (q (q (w 0xf241a383ad08ca 0x15c40b783450786 0xfe1ad80330b0a 0xd601a843b0b1d) (w 0x2562ab860508bd 0x2541ad8035007d 0x1d0a01fc5710066 0x32743cb409f874a)) (q (w 0x19c059c7610e4e 0xf2c064841d013e 0x129c5cb80f709c6 0x145c2c784450936) (w 0x2541e785f91762 0x12542c2816f0ae2 0x11541ad803308ca 0x17640184067807e))) (q (q (w 0x1740348067082e 0x5bc04a83cf0b1e 0xfc22a8b970b0a 0xc61ad85710066) (w 0x27c0a6818d0305 0x1b402c8057083a 0x138c06480310762 0x12542538b9701ee)) (q (w 0x111422a84650936 0x25401f83cf0b1e 0x15c4019858502de 0x844059403186b6) (w 0xc446281dd013e 0x129c2c7841d088a 0xf3c5cb846501ee 0x25401f84e308aa))))) (q (q (q (q (w 0xd6c0b780330b0a 0x1e2018c5710192 0x1d82019c45708aa 0x28944e1403f8636) (w 0x166063875e80af 0x1da2033c5b702d9 0x328419240798966 0x330c3a640958c9e)) (q (w 0x2ce4a58768813f 0x664063c26d0f45 0xbbc06b40e58eaa 0x10846008c21109a) (w 0x18540d284e7026a 0x55e638875481cf 0x1e8c0738a450e6d 0x1d5422980f713aa))) (q (q (w 0x39c39b811d02ae 0x24ac20e8b6482af 0x11941a5839f0736 0x131c123416d8f26) (w 0x12141b4816d094e 0x4c073873708a6 0xe62073c4e702ae 0xffc00f81a7043a)) (q (w 0x8120abc0e70f2a 0x1e5400f87550872 0x55e0ab871b01ce 0x39c3ca801f018d) (w 0x6440248736818f 0x1e543aa815709e2 0x392024c0c701ce 0x31e0248797003e)))) (q (q (q (w 0xbd2072c4d3035d 0x22ec3aa40e789d6 0x5620abc0490f2e 0x1d5402487970f3a) (w 0xda417c879a82db 0xc0c3f486d90c22 0x3b41a58cc90ba6 0x55c3d1845307e6)) (q (w 0x1d540cc89fd1a6e 0x1e5c3c9879d026a 0x5b439b878f0092 0x66457f80c70f2a) (w 0x5b602487970eaa 0x1e741f681590e6d 0x33243aa80490f2e 0x1e540b681570f46))) (q (q (w 0x219c20c4049818e 0x284c024888301ce 0x114c0ab87a302da 0x1e82024c0c70f2a) (w 0xe42063c0491392 0x13b409d81391992 0x183c22989d10912 0x194a0abc0490f42)) (q (w 0x11941f7866711f6 0x133c27680e71992 0x39e02487a108a6 0xdc1c6891701a1) (w 0x9e408c8975007a 0x21f437a82ed0f2e 0x9ec1c38139098e 0x5f40dd811d026a))))))) (q (q (q (q (q (q (w 0xcb40738bb1090e 0x1db4063879302ae 0x1e84307845300b6 0x1e8a01ec6390092) (w 0x5f421c84a71172 0xf402487a10eda 0xf4077879709ce 0xe7201ec0490f42)) (q (w 0xcc1b784650696 0x10f43c987371256 0x2fac0d281a7083a 0x1e6c4c2850d0a12) (w 0x19b401e879500b6 0x2cdc019c0490f42 0xca063c6390872 0x1e84063825b098e))) (q (q (w 0x15bc06640338092 0x31e33389650c3a 0x39e01e8c690f29 0x1cdc3338aff0a89) (w 0x1e5c03a819901ce 0x1d5402487a10066 0x195c16589d48067 0xbb42fb85fb00eb)) (q (w 0x1e5c61b84c7018e 0x199c01e879501ce 0x31e39b80490f42 0x332420484150bb9) (w 0xcc2b785a51096 0x39e02487a10cce 0x1e5c5c7815313a9 0x31c3aa854516b2)))) (q (q (q (w 0x3344b288690bf6 0xf43ca866701ce 0xca01ec0490f42 0xce01e87a31756) (w 0x212a01ec30719c1 0x94447740498cce 0x64432682cc818f 0x106020833281cf)) (q (w 0x1abc2f486cf041d 0x1982077ca7f0cc2 0x14ba033c33500ce 0x16c153413994e6) (w 0x5b62dd89d882af 0x14646080511075 0x19620c1ca3719b5 0x74631385e91606))) (q (q (w 0x78e3e6805b1235 0x30da102c4e10f99 0x7c3a6420f84fe 0x195c30083b70e82) (w 0x120a108c20f098e 0x17c429081bd078e 0x49c407876905be 0x2804073421d803e)) (q (w 0x1d7c073c1911262 0x26bc2cb821d0fea 0x8441078003098e 0x83c3a642118cd6) (w 0x89618285ae843b 0x872107c20f0ed1 0x84400f820f044a 0x1d7c2d78740841f))))) (q (q (q (q (w 0x83e1088305041e 0x2642b6892d068d 0x9417284c7076e 0x1f204cc20f027e) (w 0x131c1cb86690afa 0x1d3409380b280fb 0x1d0203ec07d19f2 0x1f422180b3827a)) (q (w 0x3dc0d6407d8132 0x20e2107c34b15f2 0x6b407b84c70cd6 0xa8c1078a5d0b2e) (w 0x84603e870d0132 0xc1415a8b150cb1 0x8960288108843b 0xcc413980510d55))) (q (q (w 0x36c41d42298006 0x91c0e78228848f 0x1e04170821d11de 0x131c4ea860108ae) (w 0x1d04107820901ee 0x26415181ad0546 0x6b6108807d0e1a 0x6b409f872d0b95)) (q (w 0xa4204cc0990546 0x2620d6c6bf032a 0x27e203ec07d003e 0x131c05886571752) (w 0xfbc5ea82868133 0xb2c3908af91072 0x19a461b809905da 0xe5c26380cd0ff2)))) (q (q (q (w 0x3340d541cf80fa 0x6ae03e8397039e 0x73e14789e90e49 0x19ac5c784910131) (w 0xcc1cb801f039e 0x1620e7c1ab00fa 0x1fd400188ad03e2 0x16dc2d585e280b3)) (q (w 0x30c42678665050e 0x69c2238b6908ea 0xa0c14787250cd6 0xcc3a084c700b2) (w 0x1f4066807d039e 0x28c0664059872e 0xa6c29141cf8142 0x18a447c8640841f))) (q (q (w 0x87647c84bc8423 0x8a608f81230ce1 0x15bc2bd81ab0fbd 0xb2c32b42478c2a) (w 0x17dc2fd89d5098e 0x1f7c5f189e50c3a 0x199c02d87f30356 0x122123c615048e)) (q (w 0x1261048247098e 0xcc11586e300f9 0x1d5c3ef40498092 0x1fbc2b7857b0d72) (w 0x18540b587410092 0x91e176862480fb 0x1f430a816b0cce 0x17e430e42698412)))))) (q (q (q (q (q (w 0x1d0435c85a50a5e 0x1243f7861502d6 0x1f603e866704d2 0x5ac3a080310d71) (w 0x9a402487ef0c2a 0x12449b87de8093 0x16c3f9807d037a 0x12630a816b0e82)) (q (w 0x34dc03d81b30095 0x1d2a025c14d028e 0x9fa03ecafb03b2 0x18540b58c6b0166) (w 0x1d02024c0490066 0xc1467c81a706d6 0x2ce33584c710f2 0xa1c52e8b6f0e05))) (q (q (w 0x165c2fb86330696 0x10fc65f86570162 0x21c4158818d14d6 0x131c3f880590fbe) (w 0x2cc5c740b18cd6 0x131c058807d0066 0x2cc019407d8cd6 0xcd2058cb8f0dc6)) (q (w 0xefc19983191452 0x18a40d084af01ca 0x39611c80328167 0xca0ecc1bd05a1) (w 0x45c16a41dd83ba 0x4dc3ec4239821a 0x321401941318262 0x9b606487fc84d3)))) (q (q (q (w 0xca138c0310fc1 0x118c01a40918122 0x8d401940358986 0x132c2618016846b) (w 0x9ee3d988c084e7 0x30620f0c1c503c1 0x16ca143c4ed09d6 0x236c14bc661080a)) (q (w 0xac027429b8bda 0x1d0a152c051009f 0x1c9a153c27912e6 0x1d0a159c715033e) (w 0x1d7a0d0c19b0342 0xee426f42b5803e 0x16641e88a5c859b 0x16e4353819685a3))) (q (q (w 0x18a433088270b76 0x47c091835285a7 0x30e448488f510e6 0x1c4a170c6b9038a) (w 0x11bc38782e10026 0xcc37c8711072e 0x18441c18ab685c3 0xb861a482e10aca)) (q (w 0x16942b881391969 0xf4a09cc34905c2 0x1ae2170c4e109ca 0xbcc1d742f591ea) (w 0x29cc019836105c2 0xcec62e42e1827e 0xd0c3c182f98b2e 0xd2418ccbcf0dfe))))) (q (q (q (q (w 0xda4170434194e6 0x214387834b118e 0x156c01285730066 0x1bec31083430682) (w 0x16bc00e42e18026 0xd061a180250676 0x19ac04c81c112b5 0xb841b383410f16)) (q (w 0x6aa170c3430026 0x6443a84353803e 0x209c26e8197180e 0x13c419d822d171a) (w 0xca0cbc0250c52 0xb16012870f058a 0xf5419c86ef032d 0x1bec1a986ff0df2))) (q (q (w 0xb84384835706c2 0x156c16241978686 0xb161a1834b0ae6 0x1c640d3832708e1) (w 0xcc45c84a71042 0x11041a180250676 0xf4a1a9c19706ce 0x19a1acc3271536)) (q (w 0x22e42538359031a 0x110431483530afe 0x18e42da833b06ce 0x19e0cb83430482) (w 0x17dc2fd824700e9 0x25944f2857b0456 0x19ac00f84c70f12 0xd9c1cb80670f16)))) (q (q (q (w 0x4fc0cb82e10e12 0x1bfa033c343004a 0x15bc5e7878305f2 0x19c1a18a730692) (w 0xb142f7878280eb 0x1bec00f86ff0676 0x1e220cbc34302de 0xb84384819700ea)) (q (w 0x19ea033c0670686 0x28c437e84d31412 0xf8427e40758b46 0x294c52b807507b6) (w 0x29745138259033e 0xce4377870f0a2a 0x19c38986f90696 0x225c51488d680eb))) (q (q (w 0x100c1ea8a870cc2 0x10c437d83670c4e 0x1d429b86110a92 0x1c241a583390dde) (w 0x1d61a180670e26 0x231c0198bc5073d 0x15541de83690e32 0x6dc539834b0692)) (q (w 0x65e03387130686 0x159c01986a50d71 0x18442a486fb032e 0x1d437c87090696) (w 0x65e1a180670e26 0x1af435a862b035d 0x294c19d83370522 0x67c52b80b3033e))))))))) (q (q (q (q (q (q (q (q (w 0xbd452e82590b32 0x65c3878515144e 0xd2c19c86ef00ea 0x1be403387130686) (w 0xd0a03ac343004a 0x19c3898c69004a 0x15bc18c407580ea 0x65e1a48a7300ea)) (q (w 0x4fc03384770e25 0xb52033c343004a 0x3dc06d820f05e6 0xdcc03389550a9a) (w 0x1c3c019813f118e 0x1e2c0da8c4b004a 0xce41a486ef0682 0x1bec0dc8a730696))) (q (q (w 0x65c03a834302de 0x214487875280cf 0x11bc11087130d72 0x1d603381b1004a) (w 0x4fc03a81390eed 0x1c4a03ac033004a 0x119436384a7127a 0x3343c489650bf6)) (q (w 0x19c0d8870908c2 0x1d637f8075004a 0x1d4a066c0670441 0x1bbc066871302b2) (w 0x8aa066c6ff004a 0x1e2463487130356 0x1d4066870908c2 0x1bfc03381b1004a)))) (q (q (q (w 0x25d417e801c80eb 0x2f8c01940cd80ce 0x7c3e681e31a26 0xf3c1e480cd0e12) (w 0xf1437f80750786 0x33603a834700ce 0x1194253893d08f1 0x334388834700ce)) (q (w 0x4e603a83c90dfe 0x119407b84a714f1 0x1c440cf834512ea 0x1c4c03a8347019a) (w 0x1c2437f80670442 0x15fc01940758272 0x4e656d8a1e819b 0xa1a0b7c4ed1771))) (q (q (w 0x684159419789ce 0x53e0a8814e8343 0x6120a8c5870c75 0x16ec0fb4185862a) (w 0x3a607580e88357 0x235a06ec33f01b9 0x18a45c640eb8b12 0x32e22380ca835f)) (q (w 0x13204ac6510129 0xbac019404d8a2a 0xca0dac6250363 0xa6401941b78afa) (w 0x75e0eb80328373 0xca0f1c5770065 0x15cc01941f78b02 0x8ae2b08032841f))))) (q (q (q (q (w 0xca120c5670065 0xa540194247853a 0x286050803284b3 0xca052c0a50065) (w 0x26c01940a7814e 0x23604680328137 0xca0edc1db0065 0x80401941ff83fe)) (q (w 0xa1e17280328403 0xca13fc27f0065 0x8bc01942318462 0x8de11b8032845f) (w 0x79a019c2330065 0x8240f241e78412 0x8ce104829e83cb 0x2a2148c20905e5))) (q (q (w 0x82417640a98412 0x82610482ee852b 0xcca090c19f0241 0x14a043c335010e) (w 0x77429842998552 0x740bc8074853b 0x941a38468803b 0x4fc033801d01ae)) (q (w 0xa76107829c804b 0xa7e0d881b71371 0x90a159c31511c1 0x90e15b82650be6) (w 0xeb405482610195 0x110413f83b51166 0x94033857b13ca 0x2a6336805b003a)))) (q (q (q (w 0x32e0128c690e21 0x25040db827f0c49 0x1c4c33680a90df6 0x7401287110196) (w 0x1f64237805b0e1e 0x1234253895e8153 0x19c03a89751642 0x19e00e80a90e12)) (q (w 0x1d603a883d0665 0xa6a030ca2900c1 0xb7c17182a904ee 0x1c4426080748153) (w 0x8b40544075804a 0x204a054c6290cc2 0x93a065c81b00b6 0x29a130c1b904b2))) (q (q (w 0x9960ae815b0412 0x812125c00b0495 0x44033420589ca 0x2ccc0ab801b002e) (w 0x19b430a8673133e 0x169c1b085348537 0xb863668354858b 0xfdc133803b03c9)) (q (w 0xee21e85a70a66 0x1d20f2c01f0e9d 0x188a097c133025e 0xfca172c1b103ee) (w 0x82408942eb86ca 0x422089c15b02c2 0x2aa401c410984ee 0x35c20d862485db)))))) (q (q (q (q (q (w 0x6d2177c2e90b92 0x15020dac667036e 0x7a2179c1e303ba 0x1a401980d104ce) (w 0x1114047824700c6 0xa540db40638016 0x2c1a034cbc70582 0x1744c340d188a6)) (q (w 0x183c02d8453160e 0xde01b828a84cf 0x116c08b81dd05a9 0x9bc06b428b850e) (w 0x23fc1be42c181ee 0x2c4d28a73031a 0xb045498469001a 0x201c2fd85fd030a))) (q (q (w 0x6c40db81b50c46 0x201a006c51b0017 0x5745308ab1036a 0x17ec234836517f2) (w 0x3dc00581e30c46 0x20520c2c1b119ea 0xb060ae81610122 0x78c31189a517f1)) (q (w 0x6c4160800d0ffa 0x340c68184801b 0x34179800a801b 0x39464182348017) (w 0x6160dc80e4801b 0x29c02d846f0495 0x1502125c00b03ee 0x57c07b81f719ea)))) (q (q (q (w 0x16c11a800d00ca 0x360fb80a70362 0x57a11ac0c90015 0x57a160c0d717f2) (w 0x8dc103813319ee 0xb040f4823f04ba 0x29c0d8805b046a 0x2c125800d03ee)) (q (w 0x68c31687268017 0x2b1c0b0800d94c2 0x2c02d87ff03e6 0x43408b84d08267) (w 0x2fe4136851b11da 0x2743938067051e 0x185409980930146 0x24e005805b0ffe))) (q (q (w 0x2c04981f305fd 0x572049c05b0ffe 0x47468a400d801a 0x2c17480d7001a) (w 0x16c3ff80930fc2 0x16c5f187fe801b 0x2761eb86d28127 0x2e00580930019)) (q (w 0xb4c2228c591561 0x1ff446482d104c6 0x1f8413880a7019a 0x198412a85b7069e) (w 0x20043e1866f0bb6 0x11bc38588070c52 0x12f2006c00b100a 0x3440087c3007e))))) (q (q (q (q (w 0x2014237870b100e 0x9ec342400b8016 0x144198878715b6 0x21ca006c2a30b22) (w 0x3382016c02f005a 0x100423d402f861a 0xf840a8409388fa 0x45e3148c3a821b)) (q (w 0x4ce2cd81cb0a41 0xfea092c4d70249 0x145c2ad849d0586 0x54630885a519fa) (w 0x58612081ff17bd 0x178a0e5c4e512f5 0x7a62e38d0f0466 0x17742f180ab04c1))) (q (q (w 0x16a40dc85e68157 0x77429a41b9841e 0xec0dc41f7841e 0xfdc06b8605015a) (w 0x339c07985a708ca 0xee21e81fb0352 0x1d2056c9411031 0x4600d80170022)) (q (w 0x267c008401b8866 0x420d4c249084a 0x720dcc42509d2 0x1fba00ec0910136) (w 0x2f9c26a41fb8016 0x8ce32f874e840f 0x16204bc287012d 0x75c0c242358162)))) (q (q (q (w 0x75e0fd8742830b 0x90412c81ff046d 0x23409d806a83ff 0x19e2035c38f0402) (w 0x4d40b9408d855a 0x50c34f81d48277 0x85a0b9c61b0452 0x71412141d584fa)) (q (w 0x9bc18283e68403 0xc0423280f707de 0x81c5a042178996 0x81e0cf82a315b6) (w 0x336a040c08107c5 0x130c0084229923e 0x9bc1838206846f 0x1d2103c19f0046))) (q (q (w 0x3e00c800f002a 0x153453a811f0a45 0x5615181c3033e 0x9200cc8a30e65) (w 0x35c1804025822a 0x2fb439f423f88a6 0x29c46442438e9e 0x2cc0304249819a)) (q (w 0x36c0e940618ea2 0x162433040b38cee 0x14465241d38b1a 0x1992125cca90b22) (w 0x1cba12cc4d90b72 0x16ca12ec7eb129e 0x6dc4f0426184ea 0x2d643b4426d8cce))))))) (q (q (q (q (q (q (w 0x43c29f806684eb 0x2ae4074406788a6 0x9b413a40e98022 0x8ae115852e84f7) (w 0x1e613d80791045 0x129c18a810b1105 0x13ac1ea801084fb 0x96444b823b09da)) (q (w 0x5f444180f7114e 0x206440f87db094e 0x1daa11dc00f00b6 0x9f411d42c1914e) (w 0x4203cc27b00f2 0x13b44c5423b89d6 0x9f60808caa84f7 0x9f444185cf1701))) (q (q (w 0x119213ec453027e 0x32ac018880f0592 0x1da4080827d102e 0x9f603c84a708a6) (w 0x2cec0338be3102d 0x1e4253845308ce 0x202213ec27d0e9a 0x1d94189879104f6)) (q (w 0x16c0be8b210696 0x9f403c84a7001e 0xb0e2b78bc684fb 0x1e613e8be300f1) (w 0x1ffc47a827b0ff9 0x1c1ab80e884fb 0x15a408d80d10606 0x2c844418b3b01ea)))) (q (q (q (w 0x129c307805b08a6 0xd2c02d827c800f 0x6c40db862281d3 0x2c8407480f58c1e) (w 0x1c19e800f02fa 0x812003c079094e 0x19ac1d9850d087a 0x109c0e5801081d3)) (q (w 0x1d3208dc66b085a 0x1c0bec7690c8e 0x18d42e380aa8363 0x89c01d8af700ce) (w 0x13943358013173a 0x16ac074850109c2 0xca4007811b040a 0xee08d8205055e))) (q (q (w 0x1c40281b1094e 0x139c402406780f2 0x1cba055c00700f2 0x6340ca850b088e) (w 0x201425380ab1562 0x1da4033882300f2 0x13941d34007800e 0x239c008406789c2)) (q (w 0x2ae007824e80f3 0xf22074c00f0649 0x3c2ba41b1801e 0x81600785628397) (w 0x22120b2c00f02c9 0x3c22c424f801e 0x3e007809484fb 0x25626380670235))))) (q (q (q (q (w 0xa8c07e81050011 0x5f4263803a8013 0xec46788228077 0x9d44028769000e) (w 0x16c5f187468077 0x19c262801081fb 0xa54311410589ca 0x6c409b8302855f)) (q (w 0x16c5ac8764826f 0xb2617387108363 0xb92169c35f0e71 0x55407242e58c1e) (w 0xd7c40c40e58462 0x33ac33e813882ab 0x51c0a6811f00f6 0xa8c0cf8931103e))) (q (q (w 0xd7c3f6407b8566 0x9b41af819c8273 0x307450f419d93c6 0x335c07d8ceb0cfa) (w 0x67c40f893100f6 0xd7c02d81550006 0xb4a03dc26d0272 0x1ee03d815584da)) (q (w 0x1ee03d81b70339 0xa4a034c0690075 0x4e4003808506be 0x1c01d807b00d2) (w 0x1a407e807a80d3 0x197a034c03b000e 0x1d203dc2b31392 0xc041ae84cd1202)))) (q (q (q (w 0x1ec07b89751106 0x13c44e4860f111a 0xaba03dc15508a6 0x1c03d860f0af6) (w 0x1d3a03dc03b00d2 0x1c03d89c906be 0x7a2034c03b00d2 0x196c1f88329019e)) (q (w 0x16ac078815308ca 0x16c3338a4d04e6 0x2384160407b8602 0xc0407b807b0f7a) (w 0x99c181832d002e 0x16c229898701a2 0x30c09a80f50c1e 0x1ee3dc8818802f))) (q (q (w 0x1c02061c2e5002d 0x5c4e4805b0f72 0x1c01d80690186 0x5e0f688ac800f) (w 0x2faa01dc5170455 0x3092034c4c70cd6 0x92034c0690562 0x2d605a8025821e)) (q (w 0x141a061c4370699 0x91c0508b49016a 0xd4428540b5834a 0x2d2405a81810172) (w 0x1cbc22382470142 0x33e44118ab1032a 0x5f413a8805034a 0x6940be40a18ed2)))))) (q (q (q (q (q (w 0x57205ac275100a 0x82418980b50216 0x33040be80a10ed2 0x2d60b587408143) (w 0x13e2067c0490ff5 0x1eac06740d18dc2 0x4fc11e80070142 0x2f3a078c40d000e)) (q (w 0x4207acafb0bfe 0x256c21281b91336 0x30dc43487e081fb 0x2552087c7390cce) (w 0x23c03a413992e2 0x3f2047c4450f96 0x2f2c3f04153834e 0x2b0a0aac0310ade))) (q (q (w 0x5543f187fd0cda 0x30606082e082ab 0x282047c369011d 0x2d643b5417d8362) (w 0x6765c287468303 0x1c0788b850169 0x6e621180748363 0x1c07884d70169)) (q (w 0x1cfc018874483d3 0x2840da87b68457 0x7a4413818101e2 0x1ea0bec17d0362) (w 0x16203dc0a100b6 0x1ccc55887391252 0x18742fb80fd031a 0x75c336829f036e)))) (q (q (q (w 0x6c6050800701e2 0xc1407888cb0e89 0x19b426383cd0132 0x1ce467c80a1072e) (w 0x1c07881d70142 0xa544be87448133 0x3f20dac0f10142 0x2ed40da81e9834a)) (q (w 0x1c07880b500f6 0x1ee31c80a10cda 0x2620dac66d03d1 0x5f40eb81b100f6) (w 0x275203dc00701e2 0x2660788cc50216 0x26439c8315030d 0xa7c0db861d0bf6))) (q (q (w 0x28407881d70cda 0xa544f24099800e 0x6d405080f10e7e 0x5f40eb80a10132) (w 0x1e03d800701e2 0xae2025c1930095 0x404025407b89fe 0x1c0c40c404b8006)) (q (w 0x28615a876a8133 0x231c08e8369130d 0x88407b834b0292 0x3c63088085173a) (w 0x47e41d811f0495 0x3020a4c01f0465 0xaf408b40c18286 0xbc1b78c3308e6))))) (q (q (q (q (w 0x5f600184348287 0x1d920c3c3790e9e 0x1c9a025c7ff0096 0x7ac16e4193808e) (w 0x32cc0c982470462 0x9041518873037a 0x40402387608327 0x185402582f10326)) (q (w 0x77c32f404b800e 0x6c611a87fa8327 0x64c41d830500f5 0x12e02581b10546) (w 0x12a0c9c6470141 0x12e003814903a6 0x231c0f583691389 0x1d9c0de834b042a))) (q (q (w 0x6c604285a519fa 0x5610180030029 0x50417b82531819 0x30bc0f882bb0206) (w 0x71454a84c91a02 0x5409c87fd12ae 0x12c10180850006 0x56378804b0362)) (q (w 0x5438589510ebd 0x4f200ac04b000e 0x12c378801501e2 0xa8c0e1811e802b) (w 0x12c0018015103e 0x560be80070292 0x139c025c4c70235 0x6e21e801a81e3)))) (q (q (q (w 0x14f421482cd0cc9 0xb41d1839f06da 0x2b7437486ed00e6 0xc1c50f82070d66) (w 0x23040018a0104ae 0xa8c56d887304de 0x46e00a8cb303a6 0x1cc1b9804d06a9)) (q (w 0x13635986cb0cfa 0xb7c0288ca500f5 0x3ec08182a315b6 0x13602686b680e7) (w 0xc1c026891f0669 0x46c0e98072809b 0x46c0808759002a 0xa8c56d84d480f7))) (q (q (w 0x46e00f880681f7 0x186441585b9063d 0x86c5dd84d7024a 0x7f208fcc3306de) (w 0x49600386470286 0x2fc2026c04d0665 0xadc52a85f30182 0xc444b1833704a2)) (q (w 0x86c0818bbb009a 0x137404e404d86de 0x514415839f0742 0x47c026819b0282) (w 0xdbc10d8c33024a 0x5600a807b0006 0x27f45528aab0db1 0x95c439404d9a6e)))))))) (q (q (q (q (q (q (w 0x5463f407b84de 0x1360cc804c813b 0x1d045ce87b70e85 0x27604e80f7002a) (w 0xc04e84350e9d 0x31c19840c1802a 0x540c340c78622 0x1bcc10b40c18182)) (q (w 0x3de229809519fe 0x27600a809d0e9d 0x5e43d582a511dd 0x274081c3151076) (w 0x1014412409d802a 0x17a42f581071792 0x190c06a81c907b2 0xb1c03d88ef0252))) (q (q (w 0x1ee18e836f0546 0xcc40bb86770359 0x31cc015878711fe 0xa8c1638adb0f56) (w 0x792015c3150006 0xac0f24107917a 0x1c060809d002a 0x1ec36080d48057)) (q (w 0x794015836f0546 0x1d2400380c1013a 0x1274224402b802a 0x306265823680f7) (w 0x27400a87b903c9 0x202200ac0070056 0xae3f2809916c2 0x65a04ec2251181)))) (q (q (q (w 0x13e206aca4317da 0x474267814714ce 0x1d7c3ae8b811486 0x47e323819f0de2) (w 0x1d7406a8013100d 0x47c3b2875f0c8e 0x64a06ac0150c8e 0x35600380d508de)) (q (w 0x31c199830701f5 0x8c00181d31076 0x1fd207dc0d5033e 0x2b2c331411f86f6) (w 0x10ac1f283bf0c5e 0x230415185b90a76 0x19942f48362824b 0x3be0e9866101de))) (q (q (w 0x914092819b0045 0x2394014830f01de 0x19f437486eb005a 0x14401e8a1f1362) (w 0x21cc1378adb1402 0x74c15180c700e6 0x35407d864708de 0x7c09e4023802a)) (q (w 0x1efa011c023000e 0xc843dd87c30026 0x5407d8023000e 0x13b411d40238cbe) (w 0xb648180228053 0x1d7420680130479 0x4043b080150202 0x8e01187ab005a))))) (q (q (q (q (w 0x7843e983e10401 0x8c009873e805b 0x102c03a403d802a 0xd740e584ed02de) (w 0x220c23484c30182 0x90c085807388a6 0xf43a188a90e9e 0x1ccc3a080150e7e)) (q (w 0x8c39983130046 0x35606380ee807b 0x29400288c90021 0x14ac0c68715064e) (w 0x1cfc22080cd1562 0xf403f874f002a 0x8c3a187330046 0x1fc3a786290032))) (q (q (w 0x1d42002c023007a 0x12b408b802f02ea 0x23ac2cc87330006 0x145409983151172) (w 0x1c01181e50c52 0xf401180150456 0x1601180050e8e 0x5400285830059)) (q (w 0x8c003803d03ca 0x1601180150456 0x1fea00acbed00e5 0x5f400cc1fb19f2) (w 0x13cc0024023800a 0xc00488a4805b 0x1441518005027e 0x8e01680228013)))) (q (q (q (w 0x8c016c0090ec9 0x8c00487608047 0x4ac3de800c8047 0xc0be881106f6) (w 0x360118007003e 0x1443c387bd0d09 0x7c28d80030546 0x36003800d0046)) (q (w 0x4fc15b804f0571 0x2840034023800a 0x9dc33284cf149e 0x74c0118307013a) (w 0x2d6406382dd00a2 0x14dc006883b023a 0x14dc00184350546 0x4d41f68078801b))) (q (q (w 0x6542838730805f 0xb7c199811d009e 0xae4002813f0c2a 0xf600388ef0546) (w 0x137426d80d3096d 0x209c199858707c2 0xc540018c5d1172 0x1ef401e404f97ba)) (q (w 0x135c0fc81fb034a 0x1fb44d08b3f1182 0x34002804f0132 0x99201ec007003e) (w 0x60408e81fb034a 0x1430a89a11076 0xf40278007003e 0x123c27a8374807b)))))) (q (q (q (q (q (w 0x317445c882707c2 0xc543fa80030666 0x24050404f807a 0xf6003803d009e) (w 0x13e002813f0205 0xf423780090ed5 0x129c5fb8a6280e7 0x1e6002846702b6)) (q (w 0x941b3816f059d 0x114c1cb8079022a 0x18c0e34079800a 0x1cd406680d112c2) (w 0x3543ae85b90cba 0x146c28a85f500f2 0x36c071801d0166 0x1a845fe80d90002))) (q (q (w 0x2b6c50f86b30cfe 0xc1c03982170eca 0x225c08e80230de6 0x24063883b00a2) (w 0x4fc00184530546 0x11bc00681d3000a 0x3da000c04f007a 0x1ef4009883b023a)) (q (w 0x20ec028802319e6 0xf423782a30012 0x2f8c01640018002 0x298a006c46f0002) (w 0x4002828d0012 0x14fc012815d08de 0x1409a800508a6 0x1c00086150412)))) (q (q (q (w 0x33cc2c84009801a 0x92004c0090002 0x824426815d00ba 0x69409a851d0c2a) (w 0x1c00080050012 0x164418980a0800b 0x13c0028001000e 0x2be448689d48003)) (q (w 0xa1c2258bce800b 0x1e00081dd041e 0xbb2004c4cf0071 0x763b2800d83e6) (w 0xac10683690fd1 0x22c07680c101ae 0x336c5ab40238002 0x8c52c81d3009a))) (q (q (w 0x1c001801d0332 0x130c06b851b00f6 0x76000808b01da 0xa1c145837d026d) (w 0x114c06480d703ba 0x1ffa011c00105d6 0x12a403d801d001a 0x3b406080230986)) (q (w 0x1d2006c0010116 0x184429f83890b3e 0x43338498803b 0x1e1448b85e0804b) (w 0x2d5c000830505ae 0x664372816f0376 0xc0c49985fd08a6 0x169401287690262))))) (q (q (q (q (w 0x7411f80c901ae 0x114c17580ed0182 0x9425488050002 0x4045800d0002) (w 0xa240ea8674801b 0x38409680530d26 0xb7417183730552 0x16e40f9820d0b76)) (q (w 0x30a015c00307ba 0x59410c80c10506 0x68c06b815b00da 0x6f41b0883f0002) (w 0x140c67e8767016e 0xac04c855b0a2e 0x47c09f828d0e4a 0x32429285a50032))) (q (q (w 0x34045801f012e 0x2ec00240198002 0x1a002c5cd04fa 0xbba003c00101ae) (w 0x66454c402d8cce 0xc5c1848ca6807b 0x1f3405584b10956 0x18cc31a84f90666)) (q (w 0x66401e82230cb2 0x140c3b383610ed2 0x169426b8003102e 0x40038b850196) (w 0xb6000802c800f 0x1e0b580c9000e 0x1c0fd84c70009 0x3400c800101ae)))) (q (q (q (w 0x1daa002c0010116 0x143a7800782b2 0x4046400d903e 0x58414e8ce70156) (w 0x184428b8503093a 0x39c3f640198002 0x1fec009804f8ed6 0x1440f87db0e9e)) (q (w 0x262006c00d100e 0x83c3f68d19017e 0x1d3c006846f0062 0x156c05f4051800a) (w 0xc43f680ad00a7 0x144002874f001a 0x2d5c1148334801b 0xb5a028c2a7009a))) (q (q (w 0x5643ae405d88c6 0x402e865880c7 0x254153833280bb 0x17fc303805d060a) (w 0x16940fb820f179e 0x34002800103ba 0x1b4018852480db 0x1443af4073801a)) (q (w 0x1f467e87ef0132 0x1efc08f81dd000a 0x1cc006801f00da 0x5bc06040518002) (w 0x14018873e80db 0x1e6000815080e7 0xc413887e700c5 0x18e0068073012a)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,67),(2,15369183356),(3,1134975282932621337),(4,118204412977193),(5,123155570753623),(6,138553834045561),(7,76473118375285377283366964),(8,14631420108),(9,15101255881),(10,139102650966164),(11,328789164231565337),(12,127008962699304),(13,15101280465),(14,8523364151436311208068),(15,16979533911),(16,17593863946245),(17,1031442526060617768),(18,139104932782233),(19,27771541841931476980144017406425353823809196572677),(20,14967038156),(21,3911173661671943381016),(22,139104932659353),(23,1108003719524982937),(24,1876169),(25,8560081975006121230376),(26,9335097457920108044423),(27,14429528197),(28,122060219932713),(29,1062976521021718568),(30,121502545199133),(31,123153691705405),(32,368672),(34,7416329789343385321605),(35,477437642104176665),(36,139104932773974),(37,139103322226903),(38,14942340134596451516445),(39,9298059801251923116057),(40,125902403870760),(41,127008961650713),(43,963839046982574166),(44,1139536065151549513),(45,2040039),(46,76473782525619976648671396),(47,309517050155922934641713160214),(48,20771662150583563675529319932722741280),(49,1031442520490319944),(51,1031448024693047511),(52,1139547060267720824),(53,1040449721154461736),(54,139103053734023),(55,68726725271643),(56,391835709717291015),(58,9798992004),(59,6165973851538228195355205413535749),(60,139103724937431),(62,1139534415145148502),(64,1480779323962796200058800211902473),(65,9187491968584946090036),(67,477417846532677654),(68,178283314408939000453610389508),(69,138548733771828),(71,1044945624267628615),(72,84121834545192),(73,47834259382294),(74,139103590686935),(75,8449572640197643239464),(76,1035945570361876582),(77,84121834528808),(79,136349643374625),(83,110511187370024),(84,68726322667542),(85,12483674284),(88,1139536614907363414),(90,117655797940248),(93,123708950913159),(94,990907379897016372),(95,127558851682329),(96,16980353230),(98,47830433603591),(100,15369576601),(102,15638011944),(103,136903559970902),(107,10268876852),(110,32040039488516880866050069),(111,1270064574820999191),(114,70126183868681498664402984),(115,477421697105109017),(116,139100905914420),(117,33551455035463848864268334),(118,120960708714548),(120,16980386007),(121,125909182554260),(122,9445872504003733717156),(126,17181712544),(127,32040113216937032216191001),(130,1031448024693031127),(131,684613670324068376),(132,274854729018971232707811794950),(134,4021840619162602684460),(135,1121497470607294536),(136,10000425012),(137,74959304463343811375964201),(139,37782732297602098212061228),(140,10000310324),(141,1008874494372872279),(143,117656066662507),(144,982999349021063519964391251993),(151,10268893316),(157,968358042457481349),(167,689133765310586932),(169,17181712529),(170,1121531553857142856),(171,1121520016971981000),(172,58280626069529),(179,1139540462862303411),(180,123709756219444),(181,117658012811350),(182,8389451823),(183,14430101639),(185,247607957051745748504121892885),(189,274853519207667371243443904518),(191,8228184702363708260488),(193,1819512527667994653),(194,8560118007649551155240),(196,117656133484605),(197,8389255239),(199,37782843036624332083707933),(203,122609976574048),(206,8486186874381906812952),(208,123155504037921),(212,140752589611168),(213,6913040431),(215,8389099567),(216,76473081517829866180124697),(217,1787965337627713540),(219,16712015912),(220,1026930676136460420),(223,56630687637529),(224,1548449),(227,9664471073),(230,486444291670253573),(231,9335079406134445023319),(232,9335043396577402855492),(233,107),(235,123159664394264),(236,846777896961212453),(237,90718635196456),(238,125905154768936),(239,139103322169532),(241,136904835899432),(242,684615321202122776),(243,1026915284114505769),(247,436891499951816712),(250,5839044630),(251,1062975419294580776),(255,1040432680737505320),(258,1153060607593136180),(261,7637857366808617689224),(262,6912786473),(263,15638241320),(264,83571273072664),(270,5608373206642086920216),(271,5839044633),(272,139103322169540),(273,12684369949),(275,139103322169477),(277,83569595187224),(278,68727664844845),(279,6789194543930004275240),(284,828752501658509364),(287,118211258556468),(288,15638257704),(292,112713431982120),(294,61029808136214),(295,1040457422702567571),(298,8389607469),(300,6913007695),(301,138555177050236),(302,74960780162320816201777184),(304,4095636594410358448172),(305,77380550686333686760734924),(307,1121514518138241161),(308,1121531562514907176),(309,633901773380099974109601497140),(312,125909114552392),(316,10201341985),(317,125909048418501),(319,136901613223976),(320,123153691705369),(323,101715093651496),(326,6509895697),(328,136351858229289),(331,4501464973377817395244),(332,2251609935288446961175322169778200),(333,1121520017173307552),(339,15033630753),(342,12550823988),(351,1026944425064693846),(353,139104932896983),(354,127558718431396),(356,74357129229025913047384088),(357,103916265185332),(360,563017030543646797),(362,828760198978109492),(363,846774597487591476),(364,846777896022474804),(371,135254830145683),(372,136901614051380),(373,1031442522436575284),(375,1153058407227531316),(381,4027015194),(385,1108003719927685270),(400,68177841807427),(401,307041168527758110209454997532),(414,136904298913945),(423,4612185974616713928748),(424,1117016417478754424),(435,1026932878649892996),(442,37782843005095836157313090),(443,12027664488512367419398),(446,1112490274037334068),(447,9663946777),(477,103365100068916),(479,15053020595190753755202),(482,115461875507252),(486,139104932896993),(494,7382818857),(495,2150175606465101724096830399414301),(505,118210654576692),(510,68724778934280),(550,8389001245),(552,1751949738842415122),(558,81922609283096),(559,115462210887732),(565,68722228437009),(569,68724644716614),(575,1121523864993734708),(578,122060220711062),(582,81922609283100),(591,125908510998661),(593,138003609215111),(606,563008234383228988),(616,564561413225772584451523641396),(631,118210989957172),(633,127008694263961),(635,9076811512392852275335),(647,262463237855234218180017823750),(652,905307647808536721),(658,1139528366891671624),(671,1040449725516685447),(677,905324690909896839),(678,328785314934104086),(679,1112492474402897972),(693,846777896962039860),(713,3726683708984293662752),(714,115458989695109),(727,4026769433),(728,950360687451996212),(729,4095636594410358423596),(734,1648378493358686254),(735,138546787024920),(738,1013422629590343732),(749,6912925737),(769,68722496839697),(779,16912982191),(795,4990005140187388196255666880643097),(802,136904298913993),(804,68722496970784),(826,1769950938648330244),(827,1787965337157812228),(829,1751958533056086060),(830,1823994134176776196),(832,1842008532686258180),(835,1139536614907412668),(837,3350799),(838,980480551227332694194465800221),(840,109955994886169),(845,3350807),(846,3350811),(856,900788651460984892),(857,1783483730447679532),(859,1819512527466643500),(860,8412152194057900466201),(872,3252551),(875,14794766178158820032578),(879,1837518131762454546),(902,1139536064412590180),(910,8228216244057733791768),(911,887310291930628229),(912,140754468692168),(913,900803498021822473),(924,138555176222816),(936,8389091360),(941,3154378774),(954,3911007005393234894870),(962,1049454175321366676),(975,98530332314965985013850118),(992,123709152665801),(1000,8412697197792869286036),(1004,1116972980930379896),(1019,7748321630426986422324),(1043,1024094),(1059,2150148367250544283765036835766278),(1070,1040449725517078678),(1075,122060220735623),(1076,140754200109240),(1083,1116976830227611700),(1085,262470492037476332793191841836),(1086,140754200223928),(1092,7896039713597162946600),(1099,794715),(1104,6308945942),(1115,135254830145686),(1116,8389361724),(1117,8389402653),(1118,83571273113624),(1119,138548666441752),(1137,1958013),(1139,135254628819094),(1148,83571272818712),(1157,11878760480),(1163,1450016),(1171,963839047922098262),(1179,463910896545333273),(1183,2751725585),(1184,463918595274252313),(1194,328785314934104084),(1202,139104933036233),(1203,69521425950598736859283590),(1238,109408319979558),(1249,8389492828),(1252,139104932782281),(1258,139103322128532),(1260,1024110),(1261,138553900974141),(1262,138551887462461),(1265,136904768676024),(1269,139104932667576),(1274,22542538645512),(1280,204819),(1284,770107),(1297,68727664812061),(1307,401455),(1314,8388845593),(1318,139104933036216),(1319,127008492937366),(1320,56631425687559),(1323,463924644199129120),(1324,3154452512),(1329,88520953921552),(1333,1548320),(1335,67076719501344),(1338,22542136057863),(1342,8188076111),(1343,901179),(1347,6509953049),(1353,1026936177184374916),(1368,8388870173),(1377,140754200477897),(1378,117656133574742),(1379,1237030),(1394,7674638256168252850309),(1400,905324690909896837),(1401,828750302635278483),(1415,1108007568822427783),(1417,828750302635262087),(1424,14765711556),(1437,14765670533),(1439,56631157776457),(1448,136904097587350),(1451,6510051357),(1469,53881573187643),(1474,56631359103017),(1486,139103322169492),(1492,1153060606586691772),(1498,463926292795433001),(1499,47833453633555),(1502,4094124070),(1503,136904097587335),(1511,1139538264443338916),(1518,8389402711),(1526,139102650998985),(1530,5838782483),(1533,1801492083522560018),(1535,122060220457095),(1536,122060220211335),(1537,901142),(1539,262472003526792244406432153644),(1545,9298059812248247607377),(1552,8191322730618124664967),(1563,139104932864184),(1566,56628070391816),(1569,1139548160047980764),(1582,8389492796),(1585,139104932921528),(1586,1819512526325678109),(1588,6510272537),(1591,67077122302031),(1592,15944596504596),(1610,22541666271249),(1645,1819512527667970077),(1651,125908712800453),(1653,6510051353),(1655,6107619350),(1660,16980385945),(1676,56630687899673),(1679,463918595072925721),(1683,391853302507372569),(1689,1035911484024823841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675976 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x44408c806d00e9 0xac3a3406d8002 0x343a4801f00f2 0x1ce002805100c6) (w 0x3fc0b981f30ec9 0x67c0e989550a9a 0x1ee28d80010006 0xc0268cdb19d5)) (q (w 0x1ea03fc19f14b2 0x18c039800d0362 0x39c3b0407b80a2 0x74c04a808d8006) (w 0x34031807300f6 0x7c03f875e80c7 0x47c00f874100a2 0x18c018800d0a4a))) (q (q (w 0x2c43f74051800a 0x18c006801f00a2 0x413f8268801b 0x441fa8b2080a3) (w 0x99c181827b02fe 0xa0c08e88e716a2 0x2a1c171841d1826 0x7cc22987ed0c6e)) (q (w 0x16c40c860f00a2 0x1ce4002874f033e 0x18e018800d1046 0x1d34039c60f00a1) (w 0x1da203dc00d000a 0x17fc303805d0446 0x169410781f7179e 0x1fe039800103ba)))) (q (q (q (w 0x18a04ec119093d 0xca03fc00d00fe 0x40ee8527122e 0xcc535805c8067) (w 0x13dc25181910bfa 0x1da46008bff06c2 0x88408887d900ce 0x20145ce8227098e)) (q (w 0x77403d807300fe 0x40318453001a 0x14161874c8067 0x24da02ec063001a) (w 0x19e00082d9037a 0x1b449b816703b1 0x1da4111800100ce 0x169402e80050522))) (q (q (w 0x1fac0318079102e 0xce019800d0062 0x3401980951009 0xce03182c300c6) (w 0x774335820f01e9 0x31a440284c70002 0xcc3fc80050e9a 0x1a3202ec00d1046)) (q (w 0x1f5c40d84d70242 0xc43f58769033e 0xcc3fc80050e9a 0x178a02ec05d001a) (w 0x339c21985c31216 0xc14300863304d6 0x1a1c6218205013e 0x131c00285a50cd6))))) (q (q (q (q (w 0x34411805d100a 0x31a439c400d8002 0x143a78033019e 0x9fc631405d801a) (w 0x75a031c00103c6 0x16c3a383cd170a 0x3400280cf00c6 0x1f82033c03300ba)) (q (w 0x18c006406d98d2 0x349c036406380ba 0x18c1e68031054e 0xcc0678067000a) (w 0x2c3a002c05d001a 0x8e40088075092a 0x3b4006c2eb06fa 0xce06b82870046))) (q (q (w 0x3202ec8bd0009 0xa1c01180ed047e 0x40ee805d01ae 0x404b8740801b) (w 0x40ee80328047 0x1d1c0c787328067 0x83c16280330e92 0x8c0ee80050032)) (q (w 0x8c001800d0002 0x8e5ee8004801b 0x244117806502bd 0xcac1b2825f00ea) (w 0xb5411c83c5055a 0x35c14382d90b62 0x40ee80050c72 0x165c47c8c5c8067)))) (q (q (q (w 0x9541a787470076 0x18a428d822b13b2 0xcc000800503ba 0xeec03a400d801a) (w 0x133c1828a631842 0x35c41388b9051a 0x18a451184530fee 0x293c4b340338002)) (q (w 0x1e1461081350bba 0x133c2db859714c6 0x27644e1828d0066 0x35c3148a23104e) (w 0x114c3fb82eb0192 0x18a44938001000a 0x18e4278866f001a 0xe44ed4033800a))) (q (q (w 0x18e441388b9099e 0x93c00e8ce680bb 0xfcc229853f00ea 0x129c02e800105d6) (w 0x76000800501da 0x16ec02ec29905b9 0xfe44ec87f503e6 0x12f2031c62904aa)) (q (w 0x3cc00880630312 0x743fa87ef02d2 0x35c0068003000a 0xb5a00ec0010066) (w 0xb7410982a1037a 0xc2c13085b303da 0x176c25e8255060a 0x18a400189d90b12)))))) (q (q (q (q (q (w 0x441fc80338002 0x1406b80f302d2 0x74011800b0002 0xc6c25e401d801a) (w 0x209c26787330072 0x1d0400287490006 0xe62ed821c8047 0x8c3a48003000a)) (q (w 0x182006c00d003a 0x76543819f04aa 0x72011c6290006 0x6431487e518de) (w 0xc43ef87e70fc2 0x1200ec0050006 0x8e00681d30046 0x18e002862918de))) (q (q (w 0x18c400808d0019 0x29ba00ec00d003a 0x4fc00c80231a66 0x740028629001a) (w 0x8c00c87fe8047 0x165c02b4019803a 0x643f787f30076 0x400281dd003a)) (q (w 0x29f40308a868033 0x18a4001819f04aa 0x346405f87fe803b 0x145ee820f04e2) (w 0xee018875c8047 0x6600c80230019 0xc43ae89dd0b5d 0xdd2011c0050c72)))) (q (q (q (w 0x14bc239859700de 0x22dc24285f906d2 0x133c02f811d0ebe 0x18a40e9882704aa) (w 0x8c27881dd0006 0x8e000820f000a 0x1d7c3b2806b06fd 0xb7415082d7091a)) (q (w 0x16cc1308277066a 0x8c25e83050616 0x95400181d303ba 0x209c3148661080a) (w 0x145228001000a 0x27200cc00d0032 0x180c04440238002 0x3e4062867d0d6e))) (q (q (w 0x52c01087510eb6 0x1f9c3ae819118e2 0x1409380030062 0xaa41b8810880af) (w 0x7d412a82e30b12 0x18a468c866105be 0x640028057024e 0xc6c3b44019801a)) (q (w 0x211a02bc09f0666 0x83452c87510316 0x16ca030c7e70fca 0x7b44ec875107fa) (w 0x25540a5817303e6 0x29d43248061010a 0x209a030c0010006 0x18a452c8751052e))))) (q (q (q (q (w 0xc403085370c92 0x18fa030c0050a36 0x17b41548641021a 0x944142832f05ba) (w 0x2140f98937187a 0x18e0c886910eca 0xc2c19780170b65 0x12f433083fd04aa)) (q (w 0x1a44042862903a6 0x146c01880630a6e 0x6403080050006 0x24c3cf4017801a) (w 0x19dc2278bf5176e 0x18609380030da2 0x18435980310fcd 0x840388649010a))) (q (q (w 0x49c0a5875b0ea2 0x64401d4021800a 0x25043b2403b8042 0xec010819100a6) (w 0x3600c800d002e 0x7cc17181730299 0x40cf80850006 0x133c5df82c8802f)) (q (w 0x423f860f104e 0x3401180050ade 0x2efc17380748033 0x2d2010c157020a) (w 0x6600686150032 0x18e43f089dd0d61 0x5c51187648077 0x146c01d82810c52)))) (q (q (q (w 0x34039803100b6 0xc43078021000a 0x39200bc00d0046 0x17e429786170bae) (w 0x78c028854f0c4a 0x1431c81dd04fe 0x86000800d00b6 0x14011ca450ebd)) (q (w 0x1c5200bc019002e 0x3f40c681a7127e 0x2f740eb866d05de 0x98200cc00108de) (w 0x209c3a884050512 0x276c0c88661066e 0x18e400c81bf0eca 0x18a4010805b002e))) (q (q (w 0x160068031000a 0x1b52004c009104d 0x29441bb812d0d36 0xb8c2dc85390556) (w 0xf74015820d05ba 0x3192006c1d303e6 0xb5a00bc199009a 0x408840198002)) (q (w 0xae00082ca8043 0xab2018c0010231 0x443b403b8002 0x14e000888880a3) (w 0x3a2030c00107e5 0x419140638002 0x19e000845e80cb 0x1342035c0010d71))))))) (q (q (q (q (q (q (w 0x4277406d8002 0x1c600080ec80df 0x2f2039c0010ad5 0x422e40798002) (w 0x1fe000808280f7 0x16fa041c0010115 0x40a740858002 0x22e00085c48113)) (q (w 0x35a048c00102d1 0x417440938002 0x3e000800e812b 0xa1a04bc00104fd) (w 0x40ed409d8002 0x28600082ee813f 0x8fa052c0010309 0x2bcc03a40018002))) (q (q (w 0x2b62a58af1025e 0xb7a058c1bd0031 0xc2c17d869d01be 0x2ce43d83bf0552) (w 0x1fe39f807f0fd5 0x1d205bc7391045 0x1cca037c06f10ce 0x2143148a23013a)) (q (w 0x114c42e8764817b 0x298c08940c3826a 0x30c1b3828d006e 0x18400081350012) (w 0x18a451180bd0522 0x6201bc005010a 0x4ec2fe81c714d6 0x3041b383030086)))) (q (q (q (w 0x1840008135002a 0x14229809300e2 0x1bc0b7871c8087 0x545f6802100f6) (w 0x2d5c0c1833480e3 0x1ccc13c804d809a 0x1c6038873f0e92 0xde00180370086)) (q (w 0x2a4c01785fd00d9 0x18400081350e3e 0xbe00284530126 0xdc01788bf00e2) (w 0x66402640378006 0xed41ae812e8087 0x28c2b284450a32 0x5c3af404d8126))) (q (q (w 0xa34392804d0fbe 0x14c006c00d0fe6 0x11200bc7410fea 0x68c09780af013e) (w 0x924056815f014a 0x11604980a7019a 0x1143ef80430ebd 0x1fd400b800d0fea)) (q (w 0x3600180370e82 0x1ac0e9801d000d 0xa40374007800a 0x5600a8bed0042) (w 0x3745bd4007800e 0x7bc28a8a571412 0x2040238065029a 0x7440887ed01ce))))) (q (q (q (q (w 0x280451b81d304a6 0x67c0358a870666 0x1b5c5fd4017800a 0x164c12c8a0916f6) (w 0x1d8c3ae80650a2a 0x74c44b804702b2 0xcd40208a01146e 0x140cf806b19d6)) (q (w 0x1aec28780768053 0x1acc33d81230366 0x74c12983090eea 0xde19a8333146e) (w 0x1c00b86390051 0x1b5a003c00d0006 0x1aec3458681004e 0x1ac22886df17f6))) (q (q (w 0x5ea00bc005033e 0x29bc00b8b7b0a2a 0x18c45de8a7f1412 0x225c091825300ca) (w 0x21c1998a01146e 0x1fd400e8a87006e 0x1ac0cf80070fe2 0x1e002800d0006)) (q (w 0x293c1b4820d0ffd 0xbc0cb8485013a 0x1f82000c001026a 0x20044038015011a) (w 0xccc01f80010e86 0x1c3f78001054e 0x8401880748003 0x3604e802e800f)))) (q (q (q (w 0x560db809713c5 0x2b1406740178002 0x1fba00bc001002e 0x5600b8001002a) (w 0x22fa00bc57b13c5 0x1404a801d80d6 0x400a8017004f 0x5e000860f12ca)) (q (w 0x1cfc01288bb0105 0x400b875d00d6 0x7200bc005002a 0x400a8027005e) (w 0x2ea41b3401d800a 0x119c5908b3b0056 0xc0a013c00508a6 0x7cc01380c1158e))) (q (q (w 0x16c03587470cce 0x941cb84530c1e 0x5400e8a4d000a 0x5e00b80010c1e) (w 0x7639381a1127d 0x960008095005d 0x1f442d5802b0cb5 0x2d4418181970182)) (q (w 0x272430784530e42 0x47443e80050cce 0x2ac4403866705c6 0x402d87ff03e6) (w 0x5c01282a70ec2 0x1ac3a04017802a 0x1fbc00a861502d6 0x60028001002e)))))) (q (q (q (q (q (w 0x5604e81070e99 0x7c0228b3f0fd5 0x1d34000801509ae 0x5e0008085003e) (w 0x5c012cbdd0001 0x1ca00bc00118d2 0x29403180ab0076 0x972013c24103fe)) (q (w 0x66401381cf014e 0x135c00f8769102e 0x140008015002e 0x4042801f0e9a) (w 0x560008c69004a 0x318a00bc01f0109 0x540428097036e 0x56012800118d2))) (q (q (w 0x13e2013c5ad03cd 0x16ec2dc831707be 0x6641ee8a090666 0x148430480b08053) (w 0x19641a5859700f2 0x29ac31385e903a2 0x1da401e86630332 0x7c028880f09ae)) (q (w 0x7c3a680050002 0x46348001010a 0x254434401f804a 0xde39980318cce) (w 0x17dc01580350cad 0x199c2bd896513d6 0xa43a34007800e 0x135c01b80310e92)))) (q (q (q (w 0x672014c00300b6 0x40428029005a 0x5600f805b002a 0x3c32a80270031) (w 0x19c23380c1085e 0x31a400a400f800a 0x204200ac0250002 0x66002880f0e1a)) (q (w 0x347c00e8021011d 0x17dc2fd85fd001e 0x43c561857b012e 0x11bc0eb8d190fc2) (w 0x199c005805b0ffe 0x201c000811b100a 0x934054400b802a 0x3e0938c0303ea))) (q (q (w 0x5423781d70ffa 0x600580050002 0x1fc400082bf0095 0x2e0028811000a) (w 0x17ec32b802b13a9 0x1d144a081550bee 0x131c4048095012e 0x11bc00c805b186e)) (q (w 0x13c4408866b0016 0x32005c0050002 0x1fc43a2800b0012 0x13cc4044009800a) (w 0x1fc400087450012 0x39c3b14009800a 0x1f1c00080130fc6 0x243f880051016))))) (q (q (q (q (w 0x4c0004009800a 0x58c04d812e802b 0x2740d2801982ba 0x1d1400ec0930002) (w 0x1374413401f800a 0x1d1404980218066 0x140058009003e 0x14f415485b2803f)) (q (w 0xb8c16f84dd04ee 0x209c10f866104aa 0x2400f8629024e 0x6dc31240098016) (w 0x7040d4400b812e 0x7e335807d03be 0x63c3af800d0e65 0x427889d90b12))) (q (q (w 0x13cc3af400d8006 0x12f2012c7330eca 0x9e04e802f0fea 0xc6c00187490979) (w 0x7c042800d004a 0x9418d80270002 0x7c0428003001a 0x6ac02e400d8002)) (q (w 0x2764202858903e6 0x24314822d104e 0x12f418d8024804f 0x344ec8589004e) (w 0xc000801f010a 0x56c2ca8a92801b 0x1402884530026 0x419e81a5026a)))) (q (q (q (w 0x1c5439189f4803f 0x1914273829b034e 0x2c02d874703e6 0x2d400f874d0cda) (w 0x13a006c001001a 0x5400080f10006 0x26b200ac00d03a6 0x4742fa848505b6)) (q (w 0x1d74059805f0926 0x14540c7816d05a2 0x209c20284cf09e2 0x95400189d90b12) (w 0x3400980090c52 0x47452740138002 0x4c25e80a913b6 0x27644138589099e))) (q (q (w 0x5431c80030012 0x403e87fa8027 0x8c00640158026 0x1fe200ac013002a) (w 0x13c405b80130092 0x2a00ac0150002 0x8c00a400b8cda 0xbea006c013001a)) (q (w 0x12f408b801382e2 0x84418d84b50666 0x209c26d82550e66 0x79431487490006) (w 0x6200ac00d013a 0x5400081a50126 0xccc0098c06802b 0xc6c0d784b5104e)))))))) (q (q (q (q (w 0x18a411687330422 0xc00a81e50e92 0x1d32009c00d0012 0x2fa009c013003a) (w 0x87c29e80990482 0x11bc0938c0305c6 0x24007800c802b 0x4c0068015001f)) (q (w 0x16403487ea802b 0x4fc02b4019800a 0x3423780191046 0x4e00980150002) (w 0x19d200ac0170019 0x16cc382859d039a 0x17c415480eb0b7a 0xb8c200805504ee))) (q (q (w 0x300c45082df19de 0x49c2ed8a01043e 0x340048321002a 0x24c010800c802b) (w 0x5e00980150522 0x2b40ae80890371 0x24c0d281631626 0xe4006401d800a)) (q (w 0x5c00e87490006 0x3c00980150002 0x2001c013002a 0x28c105400f99f2) (w 0x113423582830e5e 0x24404580110ed2 0x2b92008c001034a 0xa3c0dc872f0172)))) (q (q (q (w 0xd4422680bb0506 0x6c41384cf0a16 0x2440d280110ed2 0x3c04280010126) (w 0x14001874d0026 0x6402b8822801f 0xc09f846f0002 0x2c001c00d001e)) (q (w 0x1c4ea400b8002 0x96c4718262800f 0x2b0c2fd87c1000e 0xc33684410af6) (w 0x1d1a002c0050002 0x1403f80a1176a 0x185402d800d0012 0x2c00080030cda))) (q (w 0x16c0df87e4800f 0x32540a9872a8013 0x16c09380091282 0x3400280010cda) (w 0x3800b0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h79 h96 h106 h108 h120 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2675976 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4135,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨Z159,(R u85 Z1171 85),Z2213,Z3327⟩,⟨Z471,(R u85 Z1490 85),Z2470,Z3816⟩,⟨(R u79 Z768 79),Z1798,Z2693,Z4002⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4159,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1022,Z2022,(R (R Z3101 u108 108) u122 122)⟩,⟨Z184,Z1235,(R u101 Z2320 101),Z3491⟩,⟨Z516,Z1520,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3905⟩,⟨(R u32 Z797 32),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2776 u56 56),Z4031⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1061 85),(R u120 Z2054 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z353,Z1317,Z2358,Z3550⟩,⟨Z566,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3930⟩,⟨Z896,(R u101 Z1889 101),(R u120 Z2839 120),Z4084⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1105 85),(R u106 Z2152 106),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z420 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2409,Z3670⟩,⟨(R Z616 u108 108),(R u106 Z1755 106),Z2677,(R Z3952 u78 78)⟩,⟨Z927,(R u37 Z1913 37),(R u120 Z2908 120),Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4141,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨Z164,(R u32 Z1193 32),(R Z2220 u108 108),Z3378⟩,⟨(R Z483 u42 42),(R u32 Z1503 32),(R Z2482 u108 108),Z3823⟩,⟨(R u79 Z775 79),Z1808,(R u37 (R u21 Z2716 21) 37),Z4012⟩⟩,⟨⟨(R u1 Z41 1),Z1029,(R Z2035 u56 56),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z188,(R u57 (R u27 Z1248 27) 57),Z2332,Z3501⟩,⟨(R u27 Z528 27),(R (R Z1547 u78 78) u96 96),Z2583,Z3910⟩,⟨Z821,Z1851,(R u120 Z2792 120),Z4038⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1068 85),Z2059,Z3193⟩,⟨Z386,Z1325,Z2369,Z3635⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z2626,Z3934⟩,⟨Z900,(R u101 Z1894 101),(R u120 Z2887 120),Z4088⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1109 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3302⟩,⟨(R u65 Z440 65),Z1436,(R u79 Z2417 79),Z3694⟩,⟨(R u79 Z656 79),Z1765,Z2681,(R Z3958 u78 78)⟩,⟨Z934,(R u101 Z1933 101),(R u57 Z2923 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨Z175,(R Z1205 u56 56),(R u37 Z2284 37),Z3418⟩,⟨(R u106 Z495 106),(R u32 Z1511 32),(R Z2486 u108 108),Z3866⟩,⟨(R u32 Z789 32),Z1813,(R u101 (R u85 Z2742 85) 101),Z4021⟩⟩,⟨⟨(R u65 Z62 65),Z1037,Z2044,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1282 u91 91),Z2344,Z3519⟩,⟨Z542,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R Z2591 u122 122),Z3916⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1868 u108 108),Z2797,Z4043⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1077 21),(R Z2086 u42 42),Z3204⟩,⟨Z402,(R Z1336 u122 122),Z2383,Z3645⟩,⟨Z599,Z1728,Z2642,(R Z3941 u78 78)⟩,⟨Z904,(R u101 Z1901 101),(R u120 Z2894 120),Z4092⟩⟩,⟨⟨Z149,Z1129,Z2181,Z3317⟩,⟨(R u65 Z449 65),(R (R Z1443 u91 91) u96 96),Z2435,Z3742⟩,⟨Z675,Z1774,(R u120 Z2685 120),Z3989⟩,⟨(R u27 Z944 27),(R u101 Z1938 101),(R u57 Z2927 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z2000 101),Z3085⟩,⟨Z180,(R u120 Z1221 120),(R u101 Z2310 101),Z3428⟩,⟨(R u106 Z505 106),(R u32 Z1515 32),Z2537,Z3899⟩,⟨(R u32 Z793 32),Z1825,Z2770,Z4026⟩⟩,⟨⟨(R u65 Z66 65),Z1041,Z2048,Z3158⟩,⟨(R u79 Z335 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2352 u42 42),Z3525⟩,⟨(R u79 Z551 79),Z1659,Z2606,Z3923⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1875 37),(R u63 Z2823 63),Z4048⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1083 21),(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨Z406,(R Z1340 u122 122),(R u63 Z2390 63),Z3663⟩,⟨Z612,Z1750,Z2646,(R Z3947 u78 78)⟩,⟨Z922,(R u37 Z1907 37),(R u120 Z2901 120),Z4098⟩⟩,⟨⟨Z155,(R u85 Z1156 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨Z460,(R u21 Z1456 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3755⟩,⟨Z690,Z1788,Z2689,Z3997⟩,⟨(R u27 Z956 27),Z1958,(R u121 Z2936 121),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4136,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z983 u91 91),(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨Z160,Z1182,(R Z2217 u108 108),Z3328⟩,⟨Z473,(R u85 Z1493 85),Z2471,Z3817⟩,⟨(R u79 Z772 79),Z1799,Z2697,Z4004⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4165,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1026,Z2026,(R (R Z3102 u108 108) u122 122)⟩,⟨Z185,(R u57 (R u27 Z1239 27) 57),(R u101 Z2322 101),Z3495⟩,⟨(R u27 Z520 27),Z1525,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3906⟩,⟨(R u79 Z808 79),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2777 u56 56),Z4032⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1064 85),Z2055,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z375 u136 136),Z1319,(R u106 Z2361 106),Z3602⟩,⟨Z567,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3931⟩,⟨Z897,(R u101 Z1890 101),(R u120 Z2842 120),Z4085⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1106 85),(R u106 Z2161 106),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z421 1),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u79 Z2412 79),Z3689⟩,⟨(R Z617 u108 108),(R u106 Z1756 106),(R u120 Z2678 120),(R Z3953 u78 78)⟩,⟨Z929,(R u37 Z1914 37),(R u120 Z2909 120),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R u101 Z1987 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z172,Z1194,(R Z2221 u108 108),Z3390⟩,⟨(R Z484 u42 42),(R u32 Z1504 32),(R Z2483 u108 108),Z3824⟩,⟨(R u79 Z776 79),Z1809,(R u37 (R u21 Z2719 21) 37),Z4014⟩⟩,⟨⟨(R u1 Z43 1),Z1032,(R Z2036 u56 56),(R u57 Z3111 57)⟩,⟨(R Z270 u5 5),(R u57 (R u27 Z1251 27) 57),Z2333,Z3505⟩,⟨(R u27 Z532 27),(R (R Z1550 u78 78) u96 96),Z2586,Z3911⟩,⟨(R (R Z829 u78 78) u96 96),Z1860,(R u120 Z2793 120),Z4040⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1069 85),Z2064,Z3198⟩,⟨Z396,Z1326,(R u106 Z2372 106),Z3639⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1712,Z2630,Z3935⟩,⟨Z901,(R u101 Z1895 101),(R u120 Z2888 120),Z4089⟩⟩,⟨⟨Z139,(R u85 Z1110 85),(R (R u106 Z2168 106) u122 122),(R u120 Z3304 120)⟩,⟨(R u65 Z441 65),Z1440,(R u79 Z2421 79),Z3697⟩,⟨(R u79 Z657 79),Z1770,Z2682,(R Z3959 u78 78)⟩,⟨Z936,(R u101 Z1934 101),(R u57 Z2924 57),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1997 101),(R (R Z3050 u91 91) u127 127)⟩,⟨Z176,Z1214,(R u37 Z2287 37),Z3424⟩,⟨Z499,(R u32 Z1512 32),(R Z2487 u108 108),Z3868⟩,⟨Z790,Z1814,(R u101 (R u85 Z2745 85) 101),Z4022⟩⟩,⟨⟨(R u65 Z63 65),Z1038,(R u120 Z2045 120),(R u121 Z3137 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1288,Z2345,Z3521⟩,⟨(R u79 Z543 79),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R Z2592 u122 122),(R Z3918 u78 78)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1869 u108 108),Z2798,Z4044⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1078 21),(R u121 (R u106 Z2093 106) 121),(R Z3205 u122 122)⟩,⟨Z403,(R Z1337 u122 122),(R u63 Z2385 63),Z3649⟩,⟨Z603,(R Z1734 u42 42),Z2643,(R Z3942 u78 78)⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),(R u120 Z2898 120),Z4093⟩⟩,⟨⟨Z150,(R u21 Z1130 21),Z2183,Z3318⟩,⟨(R u65 Z450 65),(R (R Z1445 u91 91) u96 96),Z2437,Z3746⟩,⟨Z683,Z1775,(R u120 Z2686 120),Z3991⟩,⟨(R u27 Z945 27),(R u101 Z1939 101),(R u57 Z2928 57),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1016,Z2009,Z3096⟩,⟨Z181,(R u120 Z1224 120),(R u101 Z2311 101),Z3430⟩,⟨(R Z506 u78 78),(R u32 Z1516 32),Z2541,Z3900⟩,⟨(R u32 Z794 32),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2771,Z4027⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1050 21),(R u120 Z2049 120),Z3178⟩,⟨(R u79 Z344 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2354 u42 42),Z3545⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1666 1) 37),Z2607,Z3926⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1878 37),(R u63 Z2824 63),Z4079⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1085 21),(R u121 Z2106 121),(R Z3210 u122 122)⟩,⟨(R u1 Z408 1),(R u27 Z1355 27),(R u63 Z2394 63),Z3665⟩,⟨(R Z613 u108 108),(R u106 Z1752 106),(R u120 Z2674 120),(R Z3948 u78 78)⟩,⟨Z923,(R u37 Z1908 37),(R u120 Z2903 120),Z4099⟩⟩,⟨⟨Z156,(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨Z462,(R (R Z1470 u31 31) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨Z691,Z1791,(R u120 Z2690 120),Z3998⟩,⟨Z959,(R u37 Z1959 37),(R u121 Z2937 121),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4138,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z984 u91 91),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨Z161,(R u32 Z1187 32),(R Z2218 u108 108),Z3351⟩,⟨Z476,Z1500,Z2477,Z3820⟩,⟨(R u79 Z773 79),Z1800,Z2700,Z4007⟩⟩,⟨⟨(R u1 Z39 1),Z1027,Z2029,(R (R Z3104 u108 108) u122 122)⟩,⟨Z186,(R u57 Z1242 57),Z2325,Z3496⟩,⟨Z521,Z1533,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩,⟨(R u79 Z810 79),Z1847,(R u120 Z2790 120),Z4036⟩⟩,⟨⟨Z87,(R u85 Z1065 85),(R u120 Z2056 120),Z3187⟩,⟨(R Z378 u136 136),Z1320,(R u106 Z2366 106),Z3613⟩,⟨Z576,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3932⟩,⟨Z898,(R u101 Z1891 101),Z2851,Z4086⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1107 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z434 65),Z1434,Z2413,Z3690⟩,⟨Z618,(R u106 Z1758 106),(R u120 Z2679 120),(R Z3954 u78 78)⟩,⟨Z930,(R Z1931 u166 166),(R u120 Z2910 120),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4143,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R u101 Z1988 101),(R u121 Z3027 121)⟩,⟨Z173,(R u32 Z1196 32),Z2276,Z3412⟩,⟨Z488,Z1507,(R Z2484 u108 108),Z3825⟩,⟨Z777,Z1810,(R u37 (R u21 Z2720 21) 37),Z4017⟩⟩,⟨⟨(R u1 Z44 1),Z1033,Z2042,(R u57 Z3112 57)⟩,⟨(R (R Z294 u69 69) u78 78),(R u121 Z1268 121),Z2339,Z3506⟩,⟨(R Z534 u15 15),(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2588 u122 122),Z3913⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1865 u108 108),(R u120 Z2794 120),Z4041⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1073 85),(R u57 Z2076 57),Z3199⟩,⟨Z400,Z1328,(R Z2379 u78 78),Z3641⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1724,Z2636,Z3937⟩,⟨Z902,(R u101 Z1896 101),(R u120 Z2889 120),Z4090⟩⟩,⟨⟨Z141,(R u85 Z1111 85),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u120 Z3307 120)⟩,⟨(R u65 Z443 65),(R (R Z1441 u91 91) u96 96),(R u79 Z2426 79),Z3703⟩,⟨(R u79 Z660 79),Z1771,Z2683,Z3982⟩,⟨(R u27 Z941 27),(R u101 Z1936 101),(R u57 Z2925 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z3052⟩,⟨Z177,(R u120 Z1215 120),(R u101 Z2304 101),Z3425⟩,⟨(R u106 Z500 106),(R u32 Z1513 32),(R u57 Z2490 57),Z3895⟩,⟨(R u32 Z791 32),Z1817,(R u101 (R u85 Z2746 85) 101),Z4024⟩⟩,⟨⟨(R u65 Z64 65),Z1039,Z2046,(R u121 Z3138 121)⟩,⟨(R u79 Z331 79),Z1305,Z2349,Z3522⟩,⟨(R u79 Z545 79),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R Z2593 u122 122),Z3921⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1870 u108 108),Z2804,Z4045⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1080 21),(R u121 (R u106 Z2096 106) 121),(R Z3206 u122 122)⟩,⟨Z404,(R Z1338 u122 122),Z2387,Z3651⟩,⟨Z605,(R Z1737 u42 42),Z2644,(R Z3943 u78 78)⟩,⟨Z908,Z1905,(R u120 Z2899 120),Z4094⟩⟩,⟨⟨Z151,(R u21 Z1133 21),Z2185,Z3319⟩,⟨Z455,Z1447,Z2439,Z3747⟩,⟨Z684,Z1785,Z2687,Z3992⟩,⟨Z946,(R u101 Z1940 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4157,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1017,Z2011,(R (R Z3099 u108 108) u122 122)⟩,⟨Z182,(R u120 Z1227 120),(R u101 Z2316 101),Z3449⟩,⟨Z512,Z1518,Z2560,Z3901⟩,⟨Z795,(R (R Z1840 u44 44) u164 164),Z2772,Z4028⟩⟩,⟨⟨(R u65 Z68 65),(R u21 (R Z1059 u5 5) 21),(R u120 Z2051 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z346 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2355 u42 42),Z3546⟩,⟨(R Z562 u91 91),(R u37 (R u1 Z1672 1) 37),Z2613,Z3927⟩,⟨Z883,(R u37 Z1882 37),(R Z2829 u56 56),Z4080⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1103 85),(R u121 Z2109 121),(R u63 Z3225 63)⟩,⟨(R u1 Z415 1),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R u63 Z2399 63),Z3666⟩,⟨(R Z614 u108 108),(R u106 Z1753 106),Z2675,(R Z3949 u78 78)⟩,⟨Z924,(R u37 Z1910 37),(R u120 Z2906 120),Z4100⟩⟩,⟨⟨Z157,(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨Z465,(R u85 Z1481 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩,⟨(R Z693 u142 142),Z1796,(R u120 Z2691 120),Z4000⟩,⟨Z968,(R u37 Z1960 37),(R u121 Z2938 121),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4139,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z988 u91 91),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨Z162,Z1188,(R Z2219 u108 108),Z3359⟩,⟨(R Z481 u42 42),(R u32 Z1501 32),Z2481,Z3821⟩,⟨(R u79 Z774 79),Z1801,(R u37 (R u21 Z2710 21) 37),Z4008⟩⟩,⟨⟨(R u1 Z40 1),Z1028,(R Z2034 u56 56),Z3105⟩,⟨Z187,(R u57 Z1245 57),Z2329,Z3500⟩,⟨(R u27 Z522 27),Z1544,Z2579,Z3909⟩,⟨(R u79 Z812 79),Z1848,(R u120 Z2791 120),Z4037⟩⟩,⟨⟨Z88,(R u85 Z1066 85),(R u120 Z2057 120),Z3188⟩,⟨(R Z379 u136 136),Z1322,(R u106 Z2367 106),Z3633⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),Z2625,Z3933⟩,⟨Z899,(R u101 Z1892 101),(R Z2858 u127 127),Z4087⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1108 85),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u120 Z3301 120)⟩,⟨(R u65 Z437 65),Z1435,(R u79 Z2415 79),Z3691⟩,⟨(R (R Z640 u5 5) u15 15),Z1761,(R u120 Z2680 120),(R Z3956 u78 78)⟩,⟨Z932,(R u101 Z1932 101),(R u120 Z2911 120),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4145,(R u65 Z22 65),(R u65 Z22 65)⟩,Z995,(R u101 Z1995 101),(R u121 Z3028 121)⟩,⟨Z174,(R u32 Z1199 32),(R u37 Z2278 37),Z3417⟩,⟨(R u106 Z489 106),Z1510,Z2485,Z3854⟩,⟨Z788,Z1811,(R u101 (R u85 Z2736 85) 101),Z4020⟩⟩,⟨⟨(R u1 Z45 1),Z1036,(R u120 Z2043 120),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R Z297 u69 69) u78 78),(R u121 Z1271 121),Z2343,Z3517⟩,⟨(R u79 Z539 79),(R u32 Z1620 32),(R Z2589 u122 122),Z3915⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1866 u108 108),Z2796,Z4042⟩⟩,⟨⟨(R u1 Z100 1),(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),Z3200⟩,⟨Z401,Z1331,Z2382,Z3644⟩,⟨Z596,Z1725,Z2641,Z3938⟩,⟨Z903,(R u101 Z1898 101),(R u120 Z2893 120),Z4091⟩⟩,⟨⟨Z146,Z1128,Z2170,(R (R Z3313 u96 96) u127 127)⟩,⟨(R u65 Z446 65),(R (R Z1442 u91 91) u96 96),(R Z2429 u127 127),Z3706⟩,⟨(R (R Z669 u69 69) u78 78),Z1773,(R u120 Z2684 120),Z3984⟩,⟨Z943,(R u101 Z1937 101),(R u57 Z2926 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4151,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1999 101),Z3083⟩,⟨Z178,(R u120 Z1218 120),(R u101 Z2307 101),Z3427⟩,⟨(R u106 Z501 106),(R u32 Z1514 32),(R u121 Z2516 121),(R Z3896 u78 78)⟩,⟨Z792,Z1818,Z2753,Z4025⟩⟩,⟨⟨(R u65 Z65 65),Z1040,(R u120 Z2047 120),(R u121 Z3150 121)⟩,⟨(R u79 Z334 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2351 u42 42),Z3524⟩,⟨Z547,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2594,Z3922⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1874 37),Z2806,Z4047⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1081 21),(R u121 (R u106 Z2100 106) 121),(R Z3207 u122 122)⟩,⟨Z405,(R Z1339 u122 122),(R u63 Z2388 63),Z3661⟩,⟨Z608,(R u106 Z1749 106),Z2645,(R Z3944 u78 78)⟩,⟨Z920,(R u37 Z1906 37),(R u120 Z2900 120),Z4097⟩⟩,⟨⟨Z152,(R u21 Z1142 21),Z2188,Z3321⟩,⟨Z459,(R u21 Z1452 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩,⟨Z687,Z1787,Z2688,Z3994⟩,⟨(R u27 Z954 27),Z1957,(R u121 Z2935 121),Z4128⟩⟩⟩,⟨⟨⟨⟨Z35,Z4158,Z35,Z35⟩,Z1020,Z2016,(R Z3100 u122 122)⟩,⟨Z183,(R Z1229 u96 96),(R u101 Z2317 101),Z3488⟩,⟨(R u27 Z515 27),Z1519,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3904⟩,⟨(R u32 Z796 32),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2775 u56 56),Z4029⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1060 85),Z2052,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z349 u69 69),Z1316,(R u106 Z2356 106),Z3547⟩,⟨Z565,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3928⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),(R u120 Z2838 120),Z4083⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1104 85),(R u106 Z2148 106),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R Z2404 u15 15),Z3668⟩,⟨(R Z615 u108 108),Z1754,Z2676,(R Z3951 u78 78)⟩,⟨Z925,(R u37 Z1911 37),(R u120 Z2907 120),Z4104⟩⟩,⟨⟨Z158,(R u85 Z1169 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3326⟩,⟨Z470,(R u85 Z1487 85),Z2469,Z3811⟩,⟨(R u79 Z759 79),Z1797,(R u120 Z2692 120),Z4001⟩,⟨Z969,(R u37 Z1961 37),(R u121 Z2939 121),Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
