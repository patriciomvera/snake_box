import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2727046 : Store4 := (node (node (node (node (node (lf 155655) (lf 106114751783057) (lf 53332555702301) (lf 3318163)) (node (lf 44533509398537) (lf 68723839311917) (lf 68726792429645) (lf 983064)) (node (lf 157234323775514) (lf 140200551768223) (lf 16980599003) (lf 12080472116)) (node (lf 127005875364007) (lf 7315529805) (lf 3359007) (lf 127005875364007))) (node (node (lf 11074117765) (lf 3691405331) (lf 122610177917086) (lf 3342703)) (node (lf 7748434236364146507923) (lf 139101174472877) (lf 13503516619794991923246) (lf 138548935098396)) (node (lf 8191210140627843072142) (lf 9445602264933595480224) (lf 1153060609606910140) (lf 12885688384)) (node (lf 483373) (lf 12322920481182758518798) (lf 3309867) (lf 483373))) (node (node (lf 13356032135) (lf 99517749035156) (lf 130307497435301) (lf 3441021)) (node (lf 100615985488019) (lf 35738356211759) (lf 140753462198448) (lf 12214255651)) (node (lf 55528894341157) (lf 1630279) (lf 9408965512754617893054) (lf 983107)) (node (lf 11879686309) (lf 14027448465) (lf 3277119) (lf 11879686309))) (node (node (lf 86321394720901) (lf 4228358203) (lf 1108012517094375590) (lf 138548129792016)) (node (lf 51129237069845) (lf 96114251522628260181950494) (lf 2056371) (lf 13087604776)) (node (lf 1026915284316102788) (lf 745549) (lf 3449251) (lf 15301804132)) (node (lf 12819243183) (lf 2801746) (lf 3260747) (lf 12819243183)))) (node (node (node (lf 1597573) (lf 97318390276241) (lf 12839492372788972978204) (lf 3490145)) (node (lf 114908697043081) (lf 68723570810909) (lf 15906676941) (lf 10469269532)) (node (lf 122606352326807) (lf 35738356260913) (lf 16846119099) (lf 105565330604086)) (node (lf 1035927981531652230) (lf 15906513101) (lf 3195173) (lf 1035927981531652230))) (node (node (lf 2617319431) (lf 12550856883) (lf 193520556802128) (lf 3252619)) (node (lf 15944596496389) (lf 139100905971869) (lf 17114718415) (lf 98966650126366)) (node (lf 106113677910161) (lf 680003) (lf 2089087) (lf 15772155968)) (node (lf 1433773) (lf 14027448463) (lf 3326257) (lf 1433773))) (node (node (lf 22541129293831) (lf 1396149973036711974) (lf 1062975421309026468) (lf 3383707)) (node (lf 18790686740) (lf 69823350956079) (lf 140753327751344) (lf 786467)) (node (lf 99517413531813) (lf 15503843527) (lf 17249050817) (lf 17046683715)) (node (lf 11611185293) (lf 1712273) (lf 3375425) (lf 11611185293))) (node (node (lf 918828891648401540) (lf 16845873339) (lf 6913040425) (lf 286744)) (node (lf 121506572230797) (lf 106115691372719) (lf 1126035161941164210) (lf 11275165736)) (node (lf 30239321546759) (lf 12175328519692063703106) (lf 3178761) (lf 15772467302)) (node (lf 16040583343) (lf 6241869907) (lf 3178833) (lf 16040583343)))) (node (node (node (lf 106662426886276) (lf 11879686289) (lf 16980353229) (lf 3424613)) (node (lf 7674638256168252850316) (lf 139101174472891) (lf 15906480301) (lf 105563585773596)) (node (lf 122608365592731) (lf 175926223011888) (lf 1711436586065690716) (lf 126456051843126)) (node (lf 97318121824421) (lf 15906480269) (lf 3227943) (lf 97318121824421))) (node (node (lf 9597689991) (lf 1387141674136125460) (lf 1859683) (lf 3449251)) (node (lf 10182836931262867980292) (lf 9298023808194401697948) (lf 140203773255855) (lf 125354929586206)) (node (lf 105563922071696) (lf 1859779) (lf 210015244632126) (lf 786499)) (node (lf 128655344124076) (lf 16040845519) (lf 3506485) (lf 128655344124076))) (node (node (lf 22541666230281) (lf 105015642742935) (lf 6912794663) (lf 3539327)) (node (lf 10404224882845128286226) (lf 69823216705567) (lf 679987) (lf 1925155)) (node (lf 125906229469349) (lf 1630405) (lf 3195139) (lf 876640)) (node (lf 1433647) (lf 1794259) (lf 3522881) (lf 1433647))) (node (node (lf 113809185431687) (lf 35738222026781) (lf 909419) (lf 12885426200)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 3080313) (lf 139649252048936)) (node (lf 88859811084653856798556166) (lf 1695939) (lf 3277077) (lf 983147)) (node (lf 35737416622097) (lf 14832853147) (lf 3424599) (lf 35737416622097)))) (node (node (node (lf 2483200005) (lf 3691421747) (lf 1135028616763637916) (lf 3309933)) (node (lf 10134659219) (lf 106115557138605) (lf 9298226494919463764140) (lf 125354795368476)) (node (lf 7010483411371519295630) (lf 106115557105825) (lf 141304224653501) (lf 138550679928886)) (node (lf 792726454291169416) (lf 5436465167) (lf 3162411) (lf 792726454291169416))) (node (node (lf 10134610055) (lf 99517816152213) (lf 1876069) (lf 3219847)) (node (lf 10537312389) (lf 1564735) (lf 17248936113) (lf 138549069316126)) (node (lf 811043) (lf 1613957) (lf 9445881521099734106302) (lf 15435874371)) (node (lf 7315267629) (lf 53331750412305) (lf 3424567) (lf 7315267629))) (node (node (lf 11342520455) (lf 1107989974220161174) (lf 135805189808295) (lf 9664462864)) (node (lf 120409073885339) (lf 69823216607263) (lf 2023635) (lf 98967321215016)) (node (lf 125905692565637) (lf 1712325) (lf 3293443) (lf 17046683744)) (node (lf 4228243495) (lf 1810581) (lf 3342663) (lf 4228243495))) (node (node (lf 113810124955783) (lf 35738221977645) (lf 1958123) (lf 15301640216)) (node (lf 8117414155484147122316) (lf 140200551866527) (lf 8389615675) (lf 13087703092)) (node (lf 100616656707719) (lf 1925339) (lf 3473689) (lf 17047576702)) (node (lf 11215841098488869093392) (lf 68725987057755) (lf 3359067) (lf 11215841098488869093392))))) (node (node (node (node (lf 9518817198302440767492) (lf 12953460911) (lf 68725987057693) (lf 3375457)) (node (lf 10035389090457605750796) (lf 68723839311901) (lf 68726792429613) (lf 16912449560)) (node (lf 157234323775502) (lf 9371810785588751483038) (lf 16980598971) (lf 12080578612)) (node (lf 127005338427527) (lf 5167947789) (lf 3490079) (lf 127005338427527))) (node (node (lf 11074183301) (lf 12282405043) (lf 139652943790238) (lf 3482023)) (node (lf 1220629) (lf 139101174472861) (lf 17114718439) (lf 139648446742556)) (node (lf 8191210140077751713934) (lf 1153027620231053472) (lf 1153060609606779068) (lf 125357211287616)) (node (lf 876591) (lf 14027448519) (lf 3326251) (lf 876591))) (node (node (lf 7305658333200028598407) (lf 846776247694688404) (lf 129757741859012) (lf 3506557)) (node (lf 100615985488007) (lf 35738356211743) (lf 130857723101360) (lf 12885426211)) (node (lf 55528894275589) (lf 6912860231) (lf 17249067261) (lf 1597560)) (node (lf 12685025453) (lf 1712333) (lf 3309887) (lf 12685025453))) (node (node (lf 95118293082253) (lf 12819341499) (lf 1108016365720617126) (lf 139647641436176)) (node (lf 51131384569877) (lf 106115691405495) (lf 1859795) (lf 11275075624)) (node (lf 1026919682631049348) (lf 876621) (lf 3514795) (lf 138553766936676)) (node (lf 12819226791) (lf 22951903302) (lf 3293515) (lf 12819226791)))) (node (node (node (lf 1204359) (lf 11879686313) (lf 16980353243) (lf 3514795)) (node (lf 114910844559501) (lf 68723570745373) (lf 15906676909) (lf 92369446043676)) (node (lf 122606352326799) (lf 1441187619047702576) (lf 9372081034554964132026) (lf 13087719478)) (node (lf 1384489) (lf 14832738501) (lf 3227941) (lf 1384489))) (node (node (lf 4764803079) (lf 12282388627) (lf 23623114844) (lf 3375481)) (node (lf 29139004497941) (lf 139100905906333) (lf 17114718383) (lf 100066161770526)) (node (lf 106113677893777) (lf 1614019) (lf 210015244730478) (lf 12885884992)) (node (lf 1532077) (lf 14966972615) (lf 3375413) (lf 1532077))) (node (node (lf 22541666164743) (lf 170428463505458) (lf 129757741613220) (lf 3408255)) (node (lf 153933305774088) (lf 69823350956063) (lf 1007715) (lf 15301640227)) (node (lf 95119098552453) (lf 13893165191) (lf 141304291885248) (lf 17047249022)) (node (lf 15906218149) (lf 1728595) (lf 3408193) (lf 15906218149))) (node (node (lf 918828892453707908) (lf 9224227824150620029082) (lf 8121016361) (lf 11274616856)) (node (lf 103914654638229) (lf 106115691372703) (lf 17114783975) (lf 15771959336)) (node (lf 56628540153895) (lf 1695949) (lf 3293455) (lf 15436021862)) (node (lf 8781505959783715618958) (lf 12765696388745191374874) (lf 3342673) (lf 8781505959783715618958)))) (node (node (node (lf 1089541) (lf 12953460905) (lf 14832738461) (lf 3457383)) (node (lf 7674638256168252850312) (lf 103916399665309) (lf 139104127590605) (lf 10469531676)) (node (lf 105014031999119) (lf 141300197744829) (lf 1711436586065690684) (lf 12214689846)) (node (lf 92919941079177) (lf 1695823) (lf 3309863) (lf 92919941079177))) (node (node (lf 10134560903) (lf 1387137825643986964) (lf 6913040483) (lf 3506553)) (node (lf 99516339626131) (lf 9298023808194401632412) (lf 9372022478413690945710) (lf 126454441230366)) (node (lf 303139) (lf 1679557) (lf 141304358887615) (lf 1597536)) (node (lf 1417261) (lf 14966972559) (lf 3522869) (lf 1417261))) (node (node (lf 9740061023700435124228) (lf 135801968320663) (lf 61029808136231) (lf 9663873040)) (node (lf 87421711769747) (lf 34638307647519) (lf 1666398938913718322) (lf 983075)) (node (lf 125905424130181) (lf 1712327) (lf 3227907) (lf 1925216)) (node (lf 3288719399) (lf 1728659) (lf 3547567) (lf 3288719399))) (node (node (lf 96217938927759) (lf 68723839311931) (lf 876643) (lf 548888)) (node (lf 8117288054694580748428) (lf 140200686117023) (lf 2056315) (lf 100067638165556)) (node (lf 100617059377319) (lf 1794255) (lf 3375385) (lf 1925240)) (node (lf 35737416605737) (lf 14967070875) (lf 3473751) (lf 35737416605737)))) (node (node (node (lf 10000343173) (lf 3959857203) (lf 140202699612319) (lf 3211631)) (node (lf 10403094675) (lf 106115557138589) (lf 1957999) (lf 126454307012636)) (node (lf 8191075032088930599054) (lf 869299194305052832) (lf 141304224522429) (lf 139650191573046)) (node (lf 92919873962120) (lf 7449731143) (lf 3195179) (lf 92919873962120))) (node (node (lf 13355835527) (lf 103915996881045) (lf 7315693637) (lf 3375485)) (node (lf 12147990677) (lf 35738356244535) (lf 17248919729) (lf 139648580960286)) (node (lf 1351717) (lf 15369543813) (lf 9445881521099733975230) (lf 15436636262)) (node (lf 4094009381) (lf 53331750395921) (lf 3506487) (lf 4094009381))) (node (node (lf 9731907717) (lf 1107986125593821334) (lf 1108016365720846534) (lf 125353990062096)) (node (lf 120409073901723) (lf 96111964126363120197550110) (lf 2023603) (lf 100066832859176)) (node (lf 125906229436549) (lf 1613961) (lf 3326211) (lf 126459138850916)) (node (lf 4228243471) (lf 1613973) (lf 3162443) (lf 4228243471))) (node (node (lf 113811198828687) (lf 35738221977629) (lf 1925347) (lf 15435874328)) (node (lf 8117414157133615890572) (lf 105015642808479) (lf 8523833435) (lf 12080382004)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 3490073) (lf 16912449656)) (node (lf 106114751783081) (lf 53332555816989) (lf 3178845) (lf 106114751783081))))) (node (node (node (node (lf 1106053) (lf 11879702673) (lf 68725718491165) (lf 3408225)) (node (lf 10035389090457605734408) (lf 33538661785629) (lf 13429720636300764741676) (lf 17046683672)) (node (lf 88521357615255) (lf 9371806279240076607646) (lf 17114816731) (lf 138550545711156)) (node (lf 127005875298439) (lf 7315628109) (lf 3522847) (lf 127005875298439))) (node (node (lf 13221798021) (lf 12550840499) (lf 139652943691934) (lf 3359091)) (node (lf 15944596496403) (lf 103915996946589) (lf 16040911055) (lf 10603487262)) (node (lf 88521357631633) (lf 1153027620096835744) (lf 1139548160517701820) (lf 126456722931776)) (node (lf 876603) (lf 14966989007) (lf 3178801) (lf 876603))) (node (node (lf 1122313) (lf 103366241058964) (lf 129757741858980) (lf 3539325)) (node (lf 86871553228934) (lf 69823350956087) (lf 1153052362329948336) (lf 548899)) (node (lf 88253503491431971867082756) (lf 6912794631) (lf 141304359002305) (lf 16912449603)) (node (lf 15906250925) (lf 14027432081) (lf 3326271) (lf 15906250925))) (node (node (lf 112710479126669) (lf 12685107379) (lf 9076870067985174806694) (lf 10469212184)) (node (lf 86322065875085) (lf 106115691405471) (lf 1859763) (lf 125355600674856)) (node (lf 1368103) (lf 745551) (lf 3547567) (lf 139653278580836)) (node (lf 11745419407) (lf 2801734) (lf 3342667) (lf 11745419407)))) (node (node (node (lf 1597575) (lf 106114751766673) (lf 14832853149) (lf 3539297)) (node (lf 6493974569610265067656) (lf 106115557187765) (lf 16980484301) (lf 98966515908636)) (node (lf 105014032031895) (lf 175926223028284) (lf 2072701) (lf 12214599734)) (node (lf 3288670217) (lf 15906480325) (lf 3309861) (lf 3288670217))) (node (node (lf 4764852231) (lf 1482805) (lf 23623114832) (lf 3408249)) (node (lf 29138736029701) (lf 7084401006900703232156) (lf 16040714415) (lf 105563719991326)) (node (lf 88521290514576) (lf 1630403) (lf 1720444884832075838) (lf 138551351017536)) (node (lf 1925293) (lf 16040714439) (lf 3391797) (lf 1925293))) (node (node (lf 13745036271621) (lf 170427993702438) (lf 1892455) (lf 3441023)) (node (lf 18790686728) (lf 34638576148511) (lf 1007699) (lf 15435874339)) (node (lf 125905692598437) (lf 15503777927) (lf 3162371) (lf 15301640288)) (node (lf 15906349229) (lf 745555) (lf 3440961) (lf 15906349229))) (node (node (lf 9961593105864873598982) (lf 1548349) (lf 8120999977) (lf 12080021528)) (node (lf 121506840682645) (lf 140200686117047) (lf 17114783927) (lf 11275272232)) (node (lf 56628540203047) (lf 1679555) (lf 3522833) (lf 138553901154406)) (node (lf 1450033) (lf 14967087323) (lf 3359063) (lf 1450033)))) (node (node (node (lf 1409359877) (lf 11879653521) (lf 16980353181) (lf 3178861)) (node (lf 7674638256168252833928) (lf 139100906021045) (lf 139104127590573) (lf 13087506460)) (node (lf 122606218043535) (lf 141300197744817) (lf 1711436586065559612) (lf 15772074038)) (node (lf 792726454291169416) (lf 5436465223) (lf 3457321) (lf 792726454291169416))) (node (node (lf 11208302727) (lf 11363464594523139899412) (lf 15504023779) (lf 3539321)) (node (lf 10537312403) (lf 9298010295745849426076) (lf 17248936173) (lf 10604077086)) (node (lf 319523) (lf 15369609413) (lf 141304358756543) (lf 15301640259)) (node (lf 3288703013) (lf 8781650092566125265038) (lf 3359031) (lf 3288703013))) (node (node (lf 92918464454791) (lf 855784546461073558) (lf 13208364209366475784230) (lf 85771570872336)) (node (lf 102815008792731) (lf 69823216672815) (lf 2056439) (lf 16912449571)) (node (lf 99517413499013) (lf 14027382921) (lf 3252619) (lf 983136)) (node (lf 4228259887) (lf 1728661) (lf 3227975) (lf 4228259887))) (node (node (lf 113810124972175) (lf 33539064504349) (lf 1007723) (lf 1597464)) (node (lf 8117414157133615939732) (lf 105015911309471) (lf 8523849851) (lf 105565196386356)) (node (lf 96218610196615) (lf 1925327) (lf 3408153) (lf 16912449643)) (node (lf 35737416605713) (lf 9224371956933029675162) (lf 3490135) (lf 35737416605713)))) (node (node (node (lf 11074084997) (lf 3557187603) (lf 140202699514015) (lf 3285391)) (node (lf 10403111059) (lf 139101174472885) (lf 69826438291535) (lf 10469859356)) (node (lf 8191210140627843104918) (lf 1153027620231151792) (lf 139104127525053) (lf 12885450816)) (node (lf 96768366002312) (lf 5302181903) (lf 3244331) (lf 96768366002312))) (node (node (lf 11208417415) (lf 103366241173668) (lf 7315693605) (lf 3391869)) (node (lf 12147925125) (lf 35738356244511) (lf 15906513073) (lf 11274616867)) (node (lf 29140078370853) (lf 15369609413) (lf 9445881521099197104318) (lf 876611)) (node (lf 7315234853) (lf 1513254010252525584) (lf 3522871) (lf 7315234853))) (node (node (lf 11342520453) (lf 1107989974220062870) (lf 1108016365720846502) (lf 126453501706256)) (node (lf 981886983952621714) (lf 96114251527134608856891438) (lf 2056419) (lf 105564391079976)) (node (lf 810742502202318980) (lf 1712265) (lf 3350935) (lf 15301697636)) (node (lf 7449600047) (lf 120960373522580) (lf 3195211) (lf 7449600047))) (node (node (lf 927837191354310790) (lf 68723839311925) (lf 2056427) (lf 876568)) (node (lf 1302559) (lf 140200551833775) (lf 8523833403) (lf 125356405981236)) (node (lf 127004935774343) (lf 5436448837) (lf 3522841) (lf 17046683768)) (node (lf 97318524493969) (lf 68725718605853) (lf 3277149) (lf 97318524493969))))) (node (node (node (node (lf 1204357) (lf 106114751766697) (lf 12839366271999406604316) (lf 3440993)) (node (lf 97316510998665) (lf 68723570810925) (lf 16980484325) (lf 86871887822876)) (node (lf 105014166282395) (lf 1581121) (lf 17114816699) (lf 139650057355316)) (node (lf 1035923583082487942) (lf 14832771277) (lf 3178789) (lf 1035923583082487942))) (node (node (lf 1006706695) (lf 12148170899) (lf 193520556802128) (lf 3391859)) (node (lf 29138736029715) (lf 139100905971885) (lf 16040911023) (lf 92369580261406)) (node (lf 106113677910173) (lf 581699) (lf 1153060608667254972) (lf 12885778496)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 3211569) (lf 10994736881380318609442))) (node (node (lf 13745036271623) (lf 1499191) (lf 125909249589412) (lf 3359103)) (node (lf 153933305774088) (lf 35738356146207) (lf 140753461969072) (lf 1597475)) (node (lf 88255274378863047984037892) (lf 12027736546106338197510) (lf 17249067201) (lf 16913031292)) (node (lf 12684992677) (lf 14027432081) (lf 3350935) (lf 12684992677))) (node (node (lf 112711552966797) (lf 12685107355) (lf 8121016421) (lf 10603446296)) (node (lf 103914386186381) (lf 140200686117051) (lf 1728691) (lf 126455112319016)) (node (lf 30239724216359) (lf 876623) (lf 3383707) (lf 15435915366)) (node (lf 16040452263) (lf 1794139) (lf 3359055) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 12953460909) (lf 139103053766813) (lf 3391845)) (node (lf 7674638247921714299016) (lf 106115557187741) (lf 16980484269) (lf 100066027552796)) (node (lf 122606218076311) (lf 175926223028272) (lf 68727731888189) (lf 125356540198966)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 3211559) (lf 10920688686960707141640))) (node (node (lf 4765048839) (lf 1387141674136125476) (lf 193520556802128) (lf 3424633)) (node (lf 10182728842672787832836) (lf 9298023808194401697964) (lf 140203773452463) (lf 10603986974)) (node (lf 105563922088080) (lf 1728707) (lf 210015244730430) (lf 139650862661696)) (node (lf 1532079) (lf 13893165199) (lf 3424565) (lf 1532079))) (node (node (lf 22541666164741) (lf 170428463505446) (lf 7449927751) (lf 3506559)) (node (lf 153933305774088) (lf 69823216705591) (lf 1007667) (lf 876579)) (node (lf 99517145063557) (lf 1035941177349128326) (lf 3187075) (lf 15435874400)) (node (lf 15906218125) (lf 679955) (lf 3506497) (lf 15906218125))) (node (node (lf 87420906365063) (lf 35738222026805) (lf 893035) (lf 12214255640)) (node (lf 103914386137229) (lf 106115691307167) (lf 16577781943) (lf 138549740404776)) (node (lf 56628540137479) (lf 1925325) (lf 3178773) (lf 139653412798566)) (node (lf 35737416622121) (lf 16846135515) (lf 3408215) (lf 35737416622121)))) (node (node (node (lf 2483101701) (lf 12953460881) (lf 139103053652125) (lf 3244397)) (node (lf 1812111379) (lf 139100906021021) (lf 139104127393965) (lf 10469769244)) (node (lf 122608365592727) (lf 141300197744801) (lf 1711436585126035516) (lf 12214796342)) (node (lf 96768366002340) (lf 7449747535) (lf 3522857) (lf 96768366002340))) (node (node (lf 13355786375) (lf 1387141674136010772) (lf 1053968771944571074) (lf 3187075)) (node (lf 12147925139) (lf 9298023808193998979228) (lf 16040960177) (lf 10604183582)) (node (lf 417827) (lf 1876165) (lf 9445881521099734106334) (lf 15302418532)) (node (lf 4094042157) (lf 1712209) (lf 3408183) (lf 4094042157))) (node (node (lf 9731907719) (lf 1107989974220161190) (lf 131407143297191) (lf 105562780467216)) (node (lf 120407194837147) (lf 69823216672799) (lf 2023651) (lf 17046683683)) (node (lf 125906229502117) (lf 1630345) (lf 3260675) (lf 16912449632)) (node (lf 7449485359) (lf 14832787605) (lf 3293511) (lf 7449485359))) (node (node (lf 96217938911367) (lf 68723570860085) (lf 1941739) (lf 786456)) (node (lf 8117414157133615939724) (lf 140200551866551) (lf 8389615707) (lf 12080144436)) (node (lf 127005338443943) (lf 1794243) (lf 3424537) (lf 17046683755)) (node (lf 35737416572945) (lf 1810525) (lf 3539287) (lf 35737416572945)))) (node (node (node (lf 10000375941) (lf 3959873587) (lf 139652943790286) (lf 3309935)) (node (lf 14161207443) (lf 106115557073053) (lf 69826438291503) (lf 10469965852)) (node (lf 8191210140627843104910) (lf 1153027620231151776) (lf 1153060609606910172) (lf 13087801408)) (node (lf 96768365985928) (lf 7449731087) (lf 3260715) (lf 96768365985928))) (node (node (lf 13355901063) (lf 103366241173652) (lf 13134568224772871192612) (lf 3416479)) (node (lf 810733704834072708) (lf 69823350956091) (lf 140753462198480) (lf 12080021539)) (node (lf 55528894308389) (lf 15369543813) (lf 9445881518900173848766) (lf 1597547)) (node (lf 7315365933) (lf 1712335) (lf 3211583) (lf 7315365933))) (node (node (lf 11342585993) (lf 9076653868811560468630) (lf 1071983720075411622) (lf 9664659472)) (node (lf 1286173) (lf 96114251527134608856825886) (lf 2056403) (lf 11274838056)) (node (lf 1026919682631073957) (lf 114362498449544) (lf 3416479) (lf 15772450916)) (node (lf 11879702695) (lf 22951903302) (lf 3244363) (lf 11879702695))) (node (node (lf 44531361898505) (lf 35738221912093) (lf 1941613) (lf 1925144)) (node (lf 157232243359758) (lf 140200551833759) (lf 17114833147) (lf 126455917625396)) (node (lf 100617059360903) (lf 6241787981) (lf 3293467) (lf 139654889193596)) (node (lf 11879702697) (lf 68725987057741) (lf 3293533) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf7a3c0c2c30619 0x105434f47838686 0x1e16136827b0a4a 0x95612a84db04b9) (w 0x9762bb86310c0d 0x88c12c46078856 0x1e2627a852e8f0f 0xbc40d8478b85ae)) (q (w 0x133429742e785ce 0x183e31f860e8f1b 0x15cc2b385ed07c9 0x17b23c8c0cd0f1f) (w 0x19242da47938c92 0x92c3cbc5730f2b 0x18f23ccc2190192 0x1e76302879b8c7e))) (q (q (w 0xffc3cfc42b0a22 0x139422e47a18902 0x1c404747a389b6 0x372035c37b00d6) (w 0x1c607980fb04ce 0x92a06ec7930ae5 0x16ec3d2c52f099e 0x17d42b085630c9a)) (q (w 0x13441f045618be2 0x1ea610c824a8f4f 0x191a3d5c4ff0a3d 0x14bc31d87ad8c92) (w 0x8c23d7c4f50a2a 0x134413d87b18156 0x1c1424386fc8f67 0xb9417781b08f6b)))) (q (q (q (w 0x191c324862a85cb 0x151429147b789e2 0x18fc2e547b989fe 0x1ef624387aa8f77) (w 0x1ef437247bf8e46 0x17723dec6f10dde 0x13fc29145dd8c72 0x1f0e14e87b88f83)) (q (w 0x191c3e2c6490c05 0x159c31284d28f8f 0x16be31885ae8c4b 0x9623e4c7950b55) (w 0x110a3e5c4ed05fe 0x17b23e6c337090e 0x1f3e1ef87c58f8a 0x173c3e8c60b0c11))) (q (q (w 0x1f563dd85ac8fa7 0x1f5e2af85ad0465 0xf7c3ecc4cd0a55 0x1f7627f85208fb7) (w 0x17223efc2c50a5d 0x119c3a647e18c92 0x1f963ca85c88fc7 0x6c23f3c1490361)) (q (w 0x84c19247e9840e 0x1fb610c82328fd7 0x133c10d852b05c1 0x1fc624385268fdf) (w 0x182427885630c65 0x168430085e28ac7 0x6c2304c1a706d2 0x1fd623c87f38956))))) (q (q (q (q (w 0x8fa3fbc2910542 0x1fee05b87f9844e 0x1f6a3fec0b70021 0xc721cec39d073e) (w 0x12ac260439f8426 0x1ffe14e85228fb7 0x168e0d3855d0b45 0x20062d6863f0c59)) (q (w 0x20163f6880389e2 0xf7a403c4ed04b1 0x5e412a48098f1a 0xaa4291480b85d6) (w 0x203e28181b0901b 0x16b2408c1c10361 0x1d0c00848138c7e 0x105c24685268e87))) (q (q (w 0x205630585b0882f 0x95240bc22b0021 0xbdc0d8481982e6 0x1f863f0864685ef) (w 0x67a40dc7d50621 0x18ba40ec1510426 0x20862e6881f8c62 0x96a411c4fb0a5d)) (q (w 0x1302412c4d909ce 0x16840d34827890e 0x20a60be819c8b43 0x13bc1a6881704b5) (w 0x5240cf481782f6 0x1e341f0482b840e 0x159c2f68647105b 0x84c0ce45ed8c06)))) (q (q (q (w 0x1f963f2830c8c8f 0x159e2b385b50499 0x19022d7c5af0c81 0x2f43fe45b58c62) (w 0x20be20185148ffb 0xc343ddc7bb0c79 0x107e1f9841e9063 0x20ce09081190756)) (q (w 0x8c241ac337088d 0x177430d483789a2 0xb242eec4a106d2 0x17c631885f08c37) (w 0x16e241cc4ff0a6d 0x9242dcc64d0c62 0xa9c0d8483b8a5e 0xfe4215483d852a))) (q (q (w 0x21063ce8514907f 0x8ba3f3c7e70481 0x88c12048438432 0x124e2498442908b) (w 0x6c2423c2190491 0x14ba14bc2970556 0xb2c21688498f8e 0x156e2ae855a9097)) (q (w 0x6c22aec2270141 0x90411f82f5038e 0x13a2426c2230f0e 0x182c2fa484f8452) (w 0x1fe2428c5bb0beb 0x8a40d840b38166 0x214e27a85148ff3 0x10aa3cec79d085d)))))) (q (q (q (q (q (w 0x20c428a47cf8f9e 0x8c43ea830c9063 0xe8c248837a8fab 0x215619684c70982) (w 0x10aa420c8410855 0x141c0d848578f8a 0x216e05180f890b3 0xb922bec5650af9)) (q (w 0x49c1928323053e 0x217e1db842e90bb 0x154e2aa85530005 0x130426383890931) (w 0x21861db84c68aab 0x1882431c0510199 0x11fc26148658b46 0x6043fc825890cf))) (q (q (w 0x21ae111823c90d3 0x16f22cbc5650b2d 0x5dc0d845bd8aca 0x21be15c852c90db) (w 0x14422b2c5650b65 0x16740d345b388fe 0x177e2ef83688b3b 0x6c2438c28d0361)) (q (w 0x145a439c2a50526 0x9a43f348758f76 0xfd23f3c47d09c2 0x141420d887781ae) (w 0x16b431f857490f3 0x21f60e3823e90f7 0x111243fc4cf0fbd 0x133c2974495892a)))) (q (q (q (w 0x1e5e3cb80cc9103 0x15362a7854d0005 0x16522a7c09f09d1 0x11f442c45958c46) (w 0x220e20d854090b3 0x17342bbc6310aed 0x221e114826a910b 0x14e2444c2c3049d)) (q (w 0xafc432488b89fe 0x14ac29781dd0942 0x33c43d823290cb 0x223e10c824c911b) (w 0x10aa06ec0dd0199 0xfdc42b48918c06 0x1344126485787ca 0xcfc223489387c6))) (q (q (w 0x225e26883e2912b 0x145244cc0d301e9 0x16b431e8231099e 0x2054118455f8abe) (w 0x1f1421645ad8af6 0x634188463d87ca 0x205626683e2831b 0x13a244dc0a307b9)) (q (w 0x28244ec3d30456 0x8ac44fc0b501a6 0xbe42a048a187a6 0x1c240bd86dc9147) (w 0x229e06b80f4914b 0x2102454c09b0235 0x99c15748ab8512 0x228e28388a2855f))))) (q (q (q (q (w 0x21c2456c1f70621 0x71c15948718532 0xac40d582b6915f 0xade3e482308563) (w 0x14ba3e4c2830621 0xe2426048b18596 0x1ec08f4389898e 0x22d603980929167)) (q (w 0x22de0d481ab0605 0x1e00380050189 0x22e6147829f0361 0x6ac11281610479) (w 0x127424f86089177 0x1ff619687fc917b 0x61a45fc43508b9 0x139c412825903c6))) (q (q (w 0x23061018322904b 0xc8c19282e91171 0x184631886109187 0xc7c192820f05c9) (w 0x184e31186128c63 0x90411f8263115d 0x22be03981ea8c47 0x6c2462c4e1047d)) (q (w 0xc9417182e9041e 0x60412b48c7863e 0x232e1e583e29193 0x14542dac5b50c5d) (w 0x23363c9862a8c5f 0x95a467c0d504d5 0x8fa468c4ed05da 0x35407a48d38132)))) (q (q (q (w 0x235e243852091ab 0x894408c1e11021 0x2366192823f048a 0x90246dc4e50479) (w 0x156c00148dd89ca 0x237e03780928ab7 0xbda181c2630605 0x56c12042f785fa)) (q (w 0x238e0f3825691c3 0x13b427f82fd0a72 0x1e1c0f1825a91cb 0x1f8429848e78446) (w 0x140c47381b091d3 0x13bc46448eb89aa 0x23be277878691db 0xc0e3c388e70605))) (q (q (w 0x174243ec87d0481 0x79409045d18ba6 0xc0a0f2c2fb04aa 0x88c11f88e7109a) (w 0xbb427687868607 0x88c472883c909b 0x239e42c853891cb 0x23c624483350885)) (q (w 0x23ce15082910361 0x6be0d481af0569 0x22c215ac5d30b09 0x2084187458589ea) (w 0x12ac42c48f589e2 0xc9247bc53f0a76 0x112247cc299041e 0x14ea47dc51f09ba))))))) (q (q (q (q (q (q (w 0x23f642c81b105f2 0x236427084770a41 0x236614e831f047e 0x14f629e84d50a7d) (w 0x14fe01081c902c1 0x12ca23ec47d0a15 0xcb41a744b388f2 0x10de1988436869f)) (q (w 0x121224cc4770931 0x4d40b8448588de 0xd1e193834682e3 0x12820a2c1330289) (w 0x4cc0a344a188e2 0x142e061880a828f 0x21a2405c0591051 0x6b442a482989de))) (q (q (w 0x209626c8824835b 0x22aa40bc32d102d 0x11c445e48558806 0x1ae006806a90d3) (w 0xa3f7c2190fdd 0x154400145598ab2 0xe2ab80028aa3 0x69a2abc599034d)) (q (w 0x167c0d345998b36 0x166e2ed8368834f 0xda22cfc5e106d1 0x17941b445db8bc6) (w 0xe862f383a086d3 0x134a1f5c5f907d5 0x19242c044d38c4e 0xe8632483a08b03)))) (q (q (q (w 0x134a1f5c64907d5 0x182c2bd44d38c7e 0x160e30585828af7 0x155a2b6c5d30ad9) (w 0x18dc2cd45578c6e 0x162631c85888b37 0x16622a8c6390aa1 0x18a42c545998c72)) (q (w 0x164631485908b17 0xa2e9c6290ba9 0x18740d340038c3a 0x167e30e859e834f) (w 0x15fa2b5c6010ad5 0x18042eb457f8c02 0x175e30085fe8bab 0x176a2acc6010ab1))) (q (q (w 0x171c2e245db8c02 0x16a62e385a88b8b 0x421b8c3710021 0xcac008432f865e) (w 0x171e36380108657 0x422f0c73f0021 0xcc4008432d865a 0xdb61b680108663)) (q (w 0x421bbc3770021 0x1cdc00845e38dc2 0x179e38f80108bcb 0x422fcc7470021) (w 0x1c2c00845ff8e96 0x182e39d80108c03 0x4230ec6750021 0x1be400846278e66))))) (q (q (q (q (w 0x4634a80108c53 0xdea007c00f06f5 0x341bd40098012 0xdee4148254801b) (w 0x1d0a035c00500d5 0x1dcc004800d001e 0x18e6161824a8c6f 0x5ec31fc4ef08c1)) (q (w 0x19442de824a8c93 0x1a560e685228ceb 0x202c0cd81c102c5 0xb5c3d446c782fa) (w 0x21f4159823e8dc3 0x90237cc4e10a0e 0x201a385c151044e 0x2084186471f85ee))) (q (q (w 0x9ec165873389e2 0x1cee10c86388e6f 0x13c239fc14f0481 0x5ec22e47479042) (w 0x10d4410c4a30e97 0x206c117482989da 0x22ae17483229037 0x8f245ec4150a45)) (q (w 0x22ec11288ff8046 0x240629f80fa9177 0x149c29181c5101d 0x203e27f853a838b) (w 0x8fc01181cb02c1 0x149c29184e1047a 0x89445d823e9207 0x83410081b09177)))) (q (q (q (w 0x241605480ce841b 0x10aa483c225119d 0x88412549098f8e 0x1c6c17986aa9217) (w 0xbac17686ba8d57 0x134412546ab8d56 0x243e2818522921b 0x10aa001c0030ae1)) (q (w 0x494348457187f6 0x2942ac46578cae 0x3400785e69223 0x342ff45e78012) (w 0x252489c7790012 0x237a48ac06100b6 0xbcc19048df80ae 0x2466175831a922f))) (q (q (w 0x15ca48dc2d10a5d 0x1eb43d2491d8f5a 0x1e9630686030b7a 0x11bc23a85130ee9) (w 0xb7c0d385c0923f 0x11d428842df84c2 0x245446f87429243 0x7540eb852c9247)) (q (w 0x7540eb8530924b 0x24a62a287dc924f 0x17a248bc547122d 0x8fa495c3bd0b36) (w 0xbec457492d8446 0x24be17f880e915f 0xbb418e829911ed 0x16a41b449318a8e)))))) (q (q (q (q (q (w 0x7540e9824e8b53 0x2486237892083a7 0x2c248bc129122d 0xa7449640038006) (w 0x24ce2be86348163 0xef249ac29d10d5 0x1c221b0c36506c2 0x10221b2c7190a92)) (q (w 0x167c2a985fd014a 0x123c17249378bbe 0x11d4238852a9273 0xafc27e852e9277) (w 0x150c2a4872e927b 0x1cb42a3877e927f 0x9b4186493f927e 0x10b41cb852a9283))) (q (q (w 0x251615f830c9287 0xc324a3c0250655 0x17924a4c273057a 0x342f2494b816e) (w 0x17e24a6c009001e 0x2404122494f817a 0x179e39485e69203 0x1f72343c4150d0d)) (q (w 0x254e1538951891e 0x1f02437c49b10dd 0x186424247c18a86 0x188425046198bb6) (w 0xc8449c84c892ab 0x255e251845c9273 0x16824a2c2731289 0xc3a4acc1ef03e6)))) (q (q (q (w 0x60422e495b8592 0x150c4a9495d894e 0x24c410788f692bf 0x24c62a384ed05da) (w 0xc724b0c2e90639 0x17444a2496385d6 0x17243d6852e92cb 0x248e092892292cf)) (q (w 0x1502170c5c105c1 0x174418645c189ba 0x259e4b3830c92d3 0x24f4304427184e2) (w 0x25b644280ce92d7 0xc3a4b7c7ad0a61 0x140c29248e991d2 0x1eb443f824a92e3))) (q (q (w 0xb9c47b487f8f2a 0xb9c47349738a8e 0x239e2a3820f0406 0xa6c4bac0bb1259) (w 0x25e6208863692ef 0x93a4bdc61f0941 0x11a43b547978f2e 0xf24094893892fb)) (q (w 0xe2249cc549042e 0x151c25188e70946 0x116c0f381b092ff 0x123c26e850308c2) (w 0x14824c0c5270a46 0xf0c31b44b7896e 0x16e43c54983877e 0x261628185208b73))))) (q (q (q (q (w 0x1e224c3c3971255 0x129c23149099212 0x25b64b6830e9313 0x6c441e848f0a41) (w 0x263627a88409317 0x20c24c7c00d128d 0x244a418c4030506 0x180a489c779001e)) (q (w 0x1f4c215496f92de 0x26461fb842a8fa7 0x10aa4c9c3bb085d 0x80c0d849958806) (w 0x254c1734997841e 0x33c12e842c92a7 0x2ec05e80109333 0x267610b83249337))) (q (q (w 0x267e2e487950495 0xa0c418830d099e 0xc424d1c2c31343 0x2dc4cd47bb8f76) (w 0x21fe162887e9337 0xc3a21bc47b086d 0x2696162887f0b92 0x10aa47fc8ff047d)) (q (w 0xfbc23e49a78fa2 0x10ac3e3852a88fb 0x26a627a852a8f8f 0x26ae24684110f55) (w 0x26b625583010a71 0x8fa464c2fb1191 0x40a4d7c0bb10e6 0x1140cc49b18586)))) (q (q (q (w 0xb040b682489367 0x15640b7824c936b 0x158c21549b78b42 0x26ee23386e69373) (w 0x95a4dec1ed0339 0xc424dfc17305fa 0x5cc12b49c183ea 0x271613e85129387)) (q (w 0x5824e3c7d10c65 0xe403e49c9866e 0xeac1a740398766 0xece276888a80fb) (w 0x22aa4e5c4870a3d 0x231c14888f3132e 0x13ac25188e6918f 0x273623f844a91cf))) (q (q (w 0xf824e7c4890991 0x1f141f049d1899a 0x271c21649d38856 0x275627a8854938f) (w 0x1eba4ebc04104a9 0x61a4ecc4030512 0x115e02081e708ae 0x231a4edc5451115)) (q (w 0xb9c18f48c78a92 0x13344e949dd91f2 0x27224f0c84113bf 0x237422349c98672) (w 0x1e763ce851693c7 0xf724f2c0630129 0x10d422249e787a2 0x27ae3c983e093d3)))))))) (q (q (q (q (q (q (q (w 0x238a4f6c4350885 0x13344f548e383d2 0x212e216884b0c06 0xe40628033011d) (w 0x61a01cc109025a 0x10543dc408f807a 0x212421549ef8546 0xe761ce83a09093)) (q (w 0x61a1d0c2e31021 0xe84435481183be 0x27c61e689d28743 0x1edc29649f387f2) (w 0x233427849f589ea 0xc9c4fbc3e3119b 0x1e5431549f98652 0x92c4fec4f113f7))) (q (q (w 0x13a2500c21913ff 0x89c4a34a03886a 0x3224a3c245047e 0x251c1ee4a058156) (w 0x281e1628560928f 0x13c2504c4ab0a79 0x27e43a04a0b8c56 0x283e40f84f0941b)) (q (w 0x148a508c34908b5 0x11b439a4a138a86 0x13ac2518536942b 0x286613e830c942f) (w 0xf8a50dc63509e1 0x13c250ec329064e 0x72c0ae4a1f8c66 0x288e3c98a1c9443)))) (q (q (q (w 0x14f2512c2a30a45 0x1492513c4a9083a 0x18b42784a29882a 0x28b621a88349457) (w 0x3324cfc99f0619 0x7dc1874a2f80fe 0x1e062e487809463 0x16ea519c4f50fbd)) (q (w 0xb0c08085838b06 0x121c2224a358c72 0x28e619b8442946f 0x27fa51dc2190461) (w 0x15ec50f49ff899e 0x132251ec0cd143f 0x1edc3ef4a3f8426 0x1d1c1884a4189ea))) (q (q (w 0x261624389848e8f 0xe9e1d283a70a79 0x290e10c82c50495 0x252522c27d045d) (w 0x29261e38a4780ca 0x12b4525c3bf098d 0x293e19b89ec949b 0x1312528c4ad0981)) (q (w 0x28842214a53874e 0x147a510c4e3088e 0x295627f84870a86 0x57252bc17b04b5) (w 0x122c2224a598392 0x297621a87cc94b7 0x111a422c1511089 0x1740cd43db87b6))))) (q (q (q (q (w 0x29863d3824c94bf 0x21cc483c2f9120d 0x84410281b110b2 0x544112823c94c7) (w 0x1fa60fd87e894cb 0xa5c25381ff0981 0x7fc0ce4a678a4e 0x13bc12b4a6982ee)) (q (w 0x29b6275845a94d7 0x118a537c4ef109d 0x1822538c4a309d6 0x572539c2cf05aa) (w 0x110c0e38a75804a 0x6c414b897094ef 0x34007861c92e3 0x157253cc67f0012))) (q (q (w 0x22a22aec3d3016e 0xbdc1d948a98132 0x1e543d3824a8767 0x98c0d84a7b8f26) (w 0x147e291851f039a 0x20be27a8289105d 0x20b253ec395068d 0x4dc5224a7f858a)) (q (w 0x1edc3c64a458266 0x233616588cd07c2 0x2a0620182831081 0x153a541c1c30329) (w 0xba44e1454f886e 0x1440fb896c950b 0x1cfe05e873e92db 0x171a543c933019d)))) (q (q (q (w 0x5e405b8a898e7e 0x66a545c22304b6 0x1b5a546c14f0036 0xe8417b86c3119a) (w 0x674352823b0292 0x171c01980c30336 0x1b4c3688251151a 0xf454443a18132)) (q (w 0x2a2c04c83a104ae 0x119c36543a18446 0x66c547c1511517 0x94c54685c70066) (w 0xe8427786cd0132 0x2a3c36942538da6 0x2a361d084ef0d9a 0x21c4548c2e91031))) (q (q (w 0x88c3688a8d047a 0x1140cf425384a6 0x15f418880cf03da 0x28c27886350ba2) (w 0x1b4c12986c30cd2 0x94e111823d04da 0x94a546c1e1032d 0xe8427786cd151e)) (q (w 0x100c36442538da6 0x21cc36a868910a6 0x9b43cd86d1107a 0x30406185c68743) (w 0xe840b982fb04aa 0x18b411f8241029e 0x1b4c129822309e2 0x3040618a888743)))))) (q (q (q (q (q (w 0x88c1d086d70f96 0x5ec2a780c48743 0xae44038257007a 0x13c431a85d1061a) (w 0x2114111826d0fce 0x233436b84ed04a6 0x153e36983a10d4a 0x1f2e0bc809d0189)) (q (w 0x94c111854f047d 0x233436b84ed137e 0x1b4c11183a10d4a 0x153e111873e8743) (w 0x88c3688871047d 0x1a961d086c304a6 0x5cc5358a8b0d99 0xe8436186a505d2))) (q (q (w 0x1b4c1118253108a 0xe860c088be84a7 0x94c35e846b0da5 0x1b2c25383a08d4b) (w 0x1a9436684ef08da 0x1a9612986bd0da6 0x16ca3e6c7cd0da9 0x1b5a2d9c44307ee)) (q (w 0x126c25187e79352 0x6c4284800e900f 0x56c0ab84890b8e 0x1b4419b88350886) (w 0xd2422e81850d4a 0x11b4365843508b6 0x1b4c23586cd09de 0x13a2352c2530d7a)))) (q (q (q (w 0x116c1a086a51196 0x1b3421a84ef100e 0x1af423686cb08d6 0x1f3411186d304a6) (w 0x13c431587930f5a 0x1b3423686cb086a 0x1b4c12986bd08d6 0x1a963ec83e084a7)) (q (w 0x171a3e6c051019d 0x171e004800d001e 0x93224ac1570929 0x13ac44547d993fa) (w 0x5240cb48078946 0x16ec2fa8a7e917f 0x1b4a4dfc5bd0ca2 0x94c360c6c10fb2))) (q (q (w 0x2622129c137026a 0x128c2aa47d982ee 0xa3453249898a8e 0x21c417388c093fb) (w 0x1afa460c9dd11f2 0x171a47cc253148a 0x171e3688413081a 0x1af40bd835b0c8d)) (q (w 0x1b2c233846d0d9a 0x118a368c3dd066e 0x1af40bd8349094a 0x2776233846d0d9a) (w 0x130c2a3849b0fcd 0x11ac35e82130992 0xcdc22184350d9a 0x11fc3d689dd0d96))))) (q (q (q (q (w 0xefc27885110c56 0x1e6c36883f70b8e 0x1b0c09c84d30796 0x2ac34480a311f2) (w 0x4cc09b88130466 0x19a436982530d7e 0x1af619b83dc8b8f 0x1b2c36883370b65)) (q (w 0x135c27786cd08ce 0x1b4c11980a30b8e 0x134c1e5879b0266 0x4dc09c82530d7e) (w 0x1b0440988f90d86 0x269a09ac137026a 0x13c411786330a1e 0x1afc09981370d92))) (q (q (w 0x12a4525450f84a6 0x143e28786d28b67 0x4d22e3c14b033d 0x1b4c51588130a1e) (w 0x143e1148256826b 0x4dc27888010465 0x1b0612986bf0266 0x8ba2dbc7d70b6d)) (q (w 0x12ac47946c39006 0x1b36165830c8d97 0x4dc1e684fb09a5 0xdfc20441398272) (w 0x1f4421586c88da3 0x1f5e36984f10c66 0x1f9e4a183951029 0x1b441bf85fb0b36)))) (q (q (q (w 0x1e4c3d687d1085a 0x18b431586330272 0x1b1436084f10156 0x94c35f81350d9e) (w 0x4e63eb86d30cd2 0x1b221d0c4ef0741 0x200c36941398272 0x1a2420a8a128d83)) (q (w 0x8cc11780ab04da 0x4e436b84ff0d82 0x1b5409981370cd2 0x4ce12986bf026a) (w 0x201a09ac2a3082d 0x152409a41378a86 0x4e610b8916826b 0x2322129c4eb1041))) (q (q (w 0x13fc37c441789de 0x1a2600286c68cd3 0x230235fc4eb12fd 0x151c4a946c18a8e) (w 0x108c1b984248d8b 0x117c26b84628847 0x117e02c8688884b 0x1d6a231c36f0d7d)) (q (w 0x197a344c46b08da 0x1d0a35fc6ed00be 0x2012363c6ed00b2 0x52449a46c9827e) (w 0x4cc05489108d9f 0x1b56007898e8da7 0x2ec15488c51019 0x50c11946d7882a))))))) (q (q (q (q (q (q (w 0x123c10884c88df3 0xe361c685268faf 0x200e3ca879314c1 0x24ba403c3cf07c5) (w 0x1d7c4a6480d89da 0x13fc27684e89043 0x123c15385269183 0x23e623686f09193)) (q (w 0xf72488c1750339 0x24be3fe891786a2 0xf924a6c2210499 0x126c0f547c58f8a) (w 0x25fe175825492a7 0x22ca317c62f09e1 0x13ec29548b38602 0x14b64ff852c89f7))) (q (q (w 0xf724c7c5d9068d 0xdfc21549dd89c6 0x4cc4324a13885a 0x21a6099886890cb) (w 0x15422a6c1330a99 0x4cc2ad45518266 0x154e09985528ab7 0x16822acc1330ab1)) (q (w 0x4cc2d145a18266 0x1676099859c8b47 0x16622abc1330aad 0x4cc0d345998266) (w 0x25ae099896a834f 0x2562304c1330c11 0x4cc49b49598266 0xe0998002926f)))) (q (q (q (w 0x26da16fc13305bd 0x4cc53949b78266 0x7b41db84c88267 0x292e0bc819c948b) (w 0x1f5616588810fa9 0x5c2532ca1306d1 0x1c422c9c5590b26 0x17f2539c70f08ce)) (q (w 0x17f6368859f8b3e 0x17ec36880e10201 0x10b450983970b36 0x17242c084710856) (w 0x16822c0c5cf0fa2 0x7d4304459b8ab2 0x288c2c041f59256 0x208c3ea830d0b92))) (q (q (w 0x160616585310f12 0xb2c2c089690ca1 0x72c0e084c28b03 0x14c2a685688fab) (w 0x51c2ac858c80a7 0x2400686268ad3 0xda22c6c753001e 0xe7c33549698ab6)) (q (w 0x288c234867a9447 0x151433f86c5026e 0x151446b8679053a 0x29e233fc29d09fe) (w 0x1ea43374a238816 0xe32544c2b905da 0x1b2c4ed438b8716 0x67402e861c871b))))) (q (q (q (q (w 0x740cb46cb9016 0x21b42124a8b833a 0x8c400c8568951f 0x5cc3fc4569845e) (w 0x15023fcc2550e3e 0x13bc52b4a9385ee 0x2a5605e83dc94af 0x2a5e26e84e504d5)) (q (w 0x1baa54cc17b08c9 0x28e254dc46d0426 0x1d2a51cc47b08ee 0xd04212474b89de) (w 0x177c2e98346953b 0x174e0b58846868f 0x211e12b808f04b1 0x88c3c3808f04ad))) (q (q (w 0x2a7e2bd8a04811f 0x14e2550ca390ebd 0x156c4c74aa389d6 0x2a9627a8510931f) (w 0x2082553c34107c9 0xde43b98a391536 0x224a1b7c36f06ea 0x18d431585bd0f26)) (q (w 0x5ec1a0871509e2 0x11ec22e845b02ca 0x29d4221437588f2 0xf3c2694379888a) (w 0x276e27589da89a7 0x1bac51c846d0ebd 0x281c1f246eb8ee6 0x11ec23c874a8ebf)))) (q (q (q (w 0x1eb444082488e97 0x92631a862b0b7a 0x24341f1488189e2 0x1e4c31a85bd121b) (w 0x1eb44044a398c56 0xb14278862b0f26 0x202627587790ee6 0x2a62440c2c51101)) (q (w 0x2a6623d847909de 0x1dca54dc4790849 0x59453687791102 0x11e454c87151536) (w 0x1bac1b7872908f6 0x11641ba87728ef3 0x11721bac6eb0ef2 0x1d2c38a83751012))) (q (q (w 0x11e437587790682 0xdbe1b7872908f6 0x5121bac22304ad 0x119c55041458032) (w 0x11ee0ee860888b3 0x7e07b801f01e9 0x167207bc2810c11 0x136c11e46eb8b16)) (q (w 0xdbc22c87688e2b 0x1f943d4436f8ee6 0x1ca627a851288b3 0x281c3d386750a61) (w 0x114c41d474b858a 0x1d2c503875f0f4e 0xfe4434475f858a 0x1de609d82368ed3)))))) (q (q (q (q (q (w 0x19d23e9c7d30621 0x1f962b086758f4e 0x8ba404c2c51466 0x29c4db483b827e) (w 0x1f442164881815a 0x271e4e384f09467 0xdbc26183b70ee6 0x8ba1b7c47708f2)) (q (w 0x127429544778436 0x18562ab861488f3 0x227a3b9c3b7138d 0x227e1e9822b0182) (w 0x154a1b7c36f0ea5 0x144a3a9c59d02d2 0x224a4e3c4f904ee 0x163a449c02b0052))) (q (q (w 0xae41864a998b32 0x2a6654c81709537 0x2a8616482bf0b41 0x8ba554c165049d) (w 0x1e222b4c569036a 0x13c4555c62b0f5a 0x2abe3d38638955b 0x662558c3ff1325)) (q (w 0x5944014ab382c6 0x26a255bc62b156b 0x2aee1ef8ab98736 0x144a55ec4830a25) (w 0x13b43b74abf89f2 0x8da560c25b09de 0xa0455e4ac384f6 0x2b1e1398abe958b)))) (q (q (q (w 0x19b4341867f0d09 0x23ae1b788ea8cff 0x6c2564c18508c1 0xdbc12c82e305d2) (w 0x11d423986249597 0x4f413c823688e7 0x246e27e891a959b 0x14ba567c06f0085)) (q (w 0x29b2568c4fd04c2 0x97a569c4a3086a 0xdbc17b4ad589da 0x112a56acad505ef) (w 0x9dc23b4ad7890e 0xaf4163859c88ef 0x112628e8448857b 0x1cb2036c1db00d9))) (q (q (w 0x295438241db8f7e 0x23ea3dfc7070dfa 0x121c3f8826d0ef2 0x20e413187f28ef3) (w 0x110c0e384d711ee 0x13fc46b848715ae 0x140448947f386de 0x2b662a4872091ef)) (q (w 0x2a8a010c02114b1 0x10d44ab4a598946 0xbb429d495789d6 0x13742214adb89da) (w 0x2b7e071830c95bb 0x6c2173c36f05cd 0xdbc03541b186de 0xb961b782e480d7))))) (q (q (q (q (w 0x21721bdc36f06f5 0xdbc2aa485d86de 0xa5e1b782968aab 0x21c2439c36f10e5) (w 0xdbc45c487186de 0x230e1b788c29173 0x23ca318c36f0c61 0xdbc41e48f386de)) (q (w 0x23f61b788fc907b 0x2392181c36f0605 0xdbc38f48e586de 0x261b780088e3f) (w 0x8320e2c36f0389 0xdbc006420d86de 0x3e1b7800e801b 0x260249cc36f1271))) (q (q (w 0xdbc4c5498186de 0x25ce1b789729317 0x265a4d7c36f135d 0xdbc360499786de) (w 0x1b161b786c48d83 0x231a473c36f11cd 0xdbc28f48c786de 0xece1b783b28a3f)) (q (w 0x299a3f4c36f0fd1 0xdbc5314a6786de 0x25c61b7897094c7 0x262236ac36f0da9) (w 0xdbc549498986de 0x2a3e1b78a8e9527 0xe32436c36f10d9 0xdbc3fc438d86de)))) (q (q (q (w 0x1fe60df813286df 0x952570c0090c51 0xb042d04ae38186 0x2b9e2518a6c95cb) (w 0x1806004800f0c01 0x60410284a7115d 0x2bae00785f895d3 0x24007800d0c15)) (q (w 0x4a409386548c17 0xd041f146558cae 0x195e0a889e287c7 0x2b824f1c17310e1) (w 0x296a570c00f001a 0x122c2254a5b829a 0x1b141cf4aed829a 0x2400785e28d8b))) (q (q (w 0xa742a286c48bc7 0xc7c17187e88d8b 0x1fa44554aef864a 0x22ae577829111e6) (w 0x2822578c9ad11f9 0x2bd641e8af38602 0x24b257bc3010361 0x4143e548e591ca)) (q (w 0x6c4114826b04ae 0x145a3e5c4ed06de 0x133c1174af984fa 0x240068aea95f7) (w 0x9bc13c85a095d7 0x30c06085e495fb 0x2c0657d851495ff 0x1f023f9c5430fe5))))))))) (q (q (q (q (q (q (q (q (w 0x67257ac54315ea 0xbdc4e14b03842a 0x2c1602380cc9387 0x2c1e0ff820b0361) (w 0x3540d84b098332 0x3ec07a80631617 0x5444354b0d852e 0xbec17a81b0961f)) (q (w 0x19fe33f867085eb 0xc740fd82070f95 0xeb429b47cb85da 0x1082588c34f0756) (w 0x2c4e407888b0762 0x179a1b7c2f706dd 0x4258ac41b083a 0x2c5e004800f001a))) (q (q (w 0x8ba58cc8f30639 0x130258dc2790282 0x178a58ec4a30416 0x3430045e3801a) (w 0x2c7e17181b08c03 0x1922590c22314ad 0x5c252bca5709ca 0x25344858b2383b2)) (q (w 0x2c9e0bd8a6a964b 0x191a594c17915c5 0x23143ff4b2b80b2 0x81c17248c5853a) (w 0x2cbe0bc8646965b 0x189a58fc2e9163d 0x652598c0c10186 0x8ba599c83d03c2)))) (q (q (q (w 0x24941854b35837a 0x272c2438adc8617 0x2cde341867915bb 0x2ce65458163032d) (w 0xc8240bc81714ad 0x3043a14a57932e 0xbf428f4b3b8186 0x21f45658302967b)) (q (w 0x2a1443843038446 0x5245418714950b 0x2a0e11d8b328e2b 0x2a12599cb1f1031) (w 0x4c2ac4a858446 0x2c0e02f8b02967f 0x241a5a0c4a708b9 0x2442483c1b110b2))) (q (q (w 0x64411e491183fe 0x7fc25684c48323 0x18da5a1c83d0a3a 0xd5c3ec4b458836) (w 0x5240d84b4794d2 0x2d2611f8245044a 0x18da5a5c3430c79 0x5e43a14b4d8952)) (q (w 0x122419a844a969f 0x2d1620e8b4496a3 0x22e414f84ab0aa9 0xc2e164830a96a7) (w 0x112a5aac49b0849 0x111a5abc1530676 0x21ec0644b5989ae 0x30406185f896b7))))) (q (q (q (q (w 0xb7e0ec82de96bb 0x97a30ac6150909 0xf0c2644b5f85f6 0xd141a1896896c3) (w 0x2d561a08b5492d3 0x2a82375c6eb028d 0x23a25b1c04d0ab2 0xaec57248e983e2)) (q (w 0x12bc180888a95cb 0x2d040d84b6589d6 0xbd412f84e50452 0x2c7c18e4b6789de) (w 0x1f2a5b4c213091e 0x26025b5c8ab09fe 0x3224c0c7d9052e 0x10743004b6d8ae6))) (q (q (w 0xa5c2914b6f8836 0x2174596831e96e3 0x7840e24b2d824e 0x14e41d8880e96e7) (w 0xfdc0e2480f89fe 0x2dd61368236838b 0x10925bbc565046d 0x123c1734b79894a)) (q (w 0xc7424782e496f7 0x71c0ae4b7d8a42 0x2e0625284c696ff 0x128c09b8b7b0981) (w 0x56c2234b8391ce 0x129436a433b8676 0x83c46b84c10a02 0x110c19a8a750542)))) (q (q (q (w 0x19e421a8487088a 0x13225c2c66b08da 0x265c19a86d5077e 0x1b5622284430a02) (w 0x1b8c5c3c46d0e99 0x2e2e3f4819c9713 0x235c4c284dd0da9 0x23e43b246d5890e)) (q (w 0x276e25789da91f3 0x1f6a5c6c4af08b9 0x235c14888f3132e 0x1f6e27f8689090e) (w 0x1b625c7c46d0cf1 0x11b43b24b9188da 0x2e5636a86789727 0x1c5a5cbc6d50d61))) (q (q (w 0xb9c4ed4b99963e 0x2c7a4edc8f30542 0x1b5438746cf8d9e 0x295e1728a569737) (w 0x2dac5cec6d50ec9 0x2ddc31a4b9b9736 0x2ce60b98b3896ef 0x26144cb4b9f8e1e)) (q (w 0x140425285e69743 0x7041c588d70982 0x11141bc8443038e 0x1c8c3928487086a) (w 0xde60c5846d08d6 0x2c725bcc34916f1 0x21b45c64b1d891e 0x124a5c6c4eb0362)))))) (q (q (q (q (q (w 0xefc5c04493866a 0x2e8e25381b09703 0x2e9625184a51225 0x149c5d3c48f0361) (w 0x148c26e850312ba 0x2eae17c81b09753 0x2eb624781c30981 0x18da5d7c2051169)) (q (w 0x3d407d80d700ce 0x28462528a1080cf 0xa5c15584ab0765 0x2ece25684be9763) (w 0x103e280840f0a49 0x2bda5aac16516a9 0x25740d84af785f2 0x1e425dac4dd0a06))) (q (q (w 0x12bc1d94bb78682 0x2eee17a837a9773 0x178a5dec3b90859 0x176c5504bbf8836) (w 0x1fbe3f7822e9783 0x182a5e1c04b0199 0x98c1564bc58836 0x2d7e0c08b5e978f)) (q (w 0xe825e4ca7b0ae5 0x4f411744af895e 0x2d7e2778b5e9797 0x2572459c41d1165) (w 0xf341f0495d89de 0x2a4e2768a92979b 0x241a4c7c327131d 0x151c5c1487390e6)))) (q (q (q (w 0x2ec62a18bb0920f 0x25a21a3c327068d 0x15245b44327864e 0x2c960008b2492d3) (w 0x2e7a5b4c54516d5 0x151c5a94b6b8352 0x219649d886496a7 0x24423e5c7cb15dd)) (q (w 0x58411281b106b6 0x11044a380050396 0x138429284e707ba 0x2ec1228415047e) (w 0x7ec5b544418552 0x2bbe1518b52928f 0x14925a9c2f91315 0x140c5d34b6b907a))) (q (q (w 0xa5c5cfc5230a4e 0x2f3e1a5835e974f 0x2cea51bc151146d 0x138412f4bd180c2) (w 0x2bcc5d34bd389aa 0x2d945a9813697ab 0x9aa5ebc54309fe 0x159c2b9426b81b6)) (q (w 0x2f6601a835e8acf 0x2f6e066804506bd 0x2f7609b81e312ad 0xc3c5efca7b0b91) (w 0x2f8e44980cc97c3 0x20f458381730339 0x2d225f2c92d052a 0x26ec3724be7907a))))) (q (q (q (q (w 0x11ac3a749bb8d12 0x19ea5f5c6e317d3 0x19aa5f6c66b08d6 0xbdc09b4bef971e) (w 0x11ac3b74bf192be 0x2eb42904bf38de2 0x4dc25182f7091e 0x14c2290c4ff0a86)) (q (w 0x1e4c1ef824916aa 0x1c3a124c62b0f5a 0x2fd636d8bad88da 0x9625fbc2c50491) (w 0x27a25fcc4d709ca 0xbda4f4c43514ee 0x29de2a18137163a 0x2c763b284670edd))) (q (q (w 0x2fee37e84670dfd 0x18aa5fec7e30e9d 0x113c1ef4bff93d6 0x1dbc5d8869a889f) (w 0x300e06185fe9803 0x24ce27889330191 0x301633c84670cf5 0x6c2603c4670d31)) (q (w 0xcc2487c83d121e 0x3026006800f0012 0x2e32605c4dd0a45 0xbdc53584e50452) (w 0x2a3412b4b8d82f6 0x146428e890f02e6 0x88c0a8844b16b2 0x2ea2546cb0f054e)))) (q (q (q (w 0x322606c4ef082a 0x303e1f085f70afa 0x1f34509892b0859 0x1eb42bd87d11286) (w 0x4fc11985ab0b62 0x1dc438186ed0ec2 0x13442668329079a 0xe6c1a34c11981e)) (q (w 0x1484608877c868f 0xe5449545218eaa 0x148629086809823 0x186a609c0510cbd) (w 0x24ec3c6852b1286 0x133430686511426 0x2ba45d3461b8652 0x1abc32c8697082a))) (q (q (w 0x223609f888c95d3 0x8ca290c5210e2d 0x305610e8b5b96b6 0x303a60bc94310c9) (w 0x1e3c0644c19879e 0xf7a60dc02b0f1f 0x17542ed8a7d07d2 0x176c1f483e08bab)) (q (w 0x3076550830c87d3 0x307e06180c10c51 0x178a290ca5d0a41 0x2b3a610c40b0822) (w 0xd340618c2380ae 0xbb44074c25830a 0x97612e80c8984f 0x4ac4614c29885a))))))) (q (q (q (q (q (q (w 0x276e4ed87b89187 0x2ea2615c4a7098d 0x1a543d54ba989de 0x24cc290469589fe) (w 0x30b63e889908f57 0x10b2617c4f10c66 0xd346114c318fce 0x152436e4c23830a)) (q (w 0xbdc4c886949867 0x22f43324c35826e 0x30d62a18c34917b 0x1e3461bc39b08f5) (w 0xf841f286a5079a 0x1a1261cc93d1426 0x19f43398c39186a 0x15943368671159a))) (q (q (w 0x18ac3d687930c6a 0x19ac27886330fa2 0x102c2088a78959b 0x1e34568847a9877) (w 0xe544ed86850d4a 0x10ac509842d07ee 0xf841e6867d0ce6 0x1e9c1198231027a)) (q (w 0x1eb43e88acd07ca 0x18ac31985650f26 0x19ac33784f10c6a 0x4f629087ab0cda) (w 0xa5a23dc5430eb1 0xf7407d84e7082e 0x105419c80610172 0x1abc32c86971662)))) (q (q (q (w 0x18405c80fa882f 0x24a290c8a10c4e 0x228603a8121074a 0xc9618f8b730649) (w 0x19da458c9d11161 0x58a09ec7ab027a 0x72e0cb8a8b0396 0x1df41f083cd0c35)) (q (w 0x69c170461b8e56 0x1e4c53b861a834f 0x113406485730afa 0x102c4bc42e1827a) (w 0x8c42688c0e8f57 0x2b360f081b092f3 0x1a92170c2e10ea9 0x1e4c3d68b738936))) (q (q (w 0x10b41a08603084a 0xb8438b4c3d8c7a 0x15d4409897885c3 0x30fe13689798192) (w 0x2cec11487e91515 0x13bc175897f04ae 0x25a4264497f82f6 0x1df461e83b70426)) (q (w 0x2e2a4b4c17b16d2 0xa8c148812d00be 0x1d540bd88ab12d2 0xb8438b854912fe) (w 0x104458b42e1827a 0x10ac34b48ab8816 0x26ca4b4c3f7082a 0x4ec18880cf03da))))) (q (q (q (q (w 0x20dc4f5497f846e 0x2f4c437845c906f 0x123c29284dd09e6 0x2252437c4ef16ce) (w 0x24cc17049b382a6 0x126c553842485c3 0x27ac266852b16d3 0x2e2e3d6879313d7)) (q (w 0x2f4e198832d0c91 0x282a5b4cb690d49 0x7c41874c419716 0x311653b86849887) (w 0x8c2623c17b1715 0x311c6224c498436 0x3116278862b0cde 0x312e2788c470c55))) (q (q (w 0x4f61708c450279 0xae423284e514d5 0x1a943c683410936 0x1e4c3d683e107ca) (w 0x4f4340446589de 0x2a7451c413d85c2 0x1eb429684f10936 0x282c170c7951552)) (q (w 0x28e637a852d858a 0x166254ec3cf0b25 0x164c2c783cf08e6 0x224c0dd826102e2) (w 0x32c51d81d9002e 0x15943c987a9049a 0x18d431585bd0afa 0x283410c880509e2)))) (q (q (q (w 0x200c5aa86a482e3 0x2d444c41bb87ca 0xf8416a8a9c88e7 0x28343c98a7b1006) (w 0x9340b28b689133 0x15cc3ca87930f5a 0x2a7609e82190192 0x1ea415c81370ef9)) (q (w 0x2a7406485730f2a 0xc4254ec13d1266 0x2aa613c8237036a 0x6ee3c987ad0375) (w 0xb0c22c4b558ae6 0x24cc54e870288b3 0x13fc3ef8684953b 0x1e345fb47df89e6))) (q (q (w 0x2da631587ad058a 0x148c5b485430d09 0x13c431587ad0fbe 0x9ec33284150d02) (w 0x159451d826d0ce2 0x4f434084f10c6a 0x29e23efca9d0cda 0x11741a4886d092e)) (q (w 0x1404295849b08b6 0x302c26a84f30a06 0x19dc4c885230a4e 0x2da65168678892f) (w 0x4ec24b866b0d92 0x1f4431587ad100a 0x159451d826d0c66 0x19b434084f10c6a)))))) (q (q (q (q (q (w 0x30ea09ec13d153a 0x1b2654489db101e 0x1f7c09e868509d6 0x1a0427886350b7a) (w 0x92209eca9d0cda 0x92631587ad0f1a 0x9343c6c02f07c9 0x1f7c2a4813c953b)) (q (w 0x9b413d88bc827b 0x22f620a8b708fbf 0x5ec0bb8ba70d1d 0x137c48b864896e3) (w 0xf8c324491789ba 0xd444ee43e38796 0x26045d3895d0c93 0x1a5c4c0c41509de))) (q (q (w 0x4f405580a30e1a 0x34007832a97ef 0x2e9a19ec33f067a 0x30ee232833f8302) (w 0x18d42be886315d1 0x1b8c39084f1119a 0x2ac5fb870d0eaa 0x7fc0e54ae9827a)) (q (w 0x299c5d38b71090e 0x1a7a533c68f082a 0x311c31584f11302 0x4f405580a314ce) (w 0x1d1c0f98c389303 0x1a4c4b48ba904da 0x1e4c347868b0d22 0x1eb449d86330fa2)))) (q (q (q (w 0x2fd2349c4f10c56 0x129c1db84bf090e 0x105461d8ba7085a 0x18ac31987d10d26) (w 0x784263469389e2 0x10b41db87a314d6 0x2e9c25384650c06 0x1c5c34f8415067e)) (q (w 0x4f405589810d26 0x3045e9446595d2 0x21bc1558b668d27 0x27741f1486f82f6) (w 0x21bc598833907ba 0xaac29043e3882a 0x49420b8bbb1846 0x1abc34b84150cb2))) (q (q (w 0x1eb41f186e310c6 0x18ac357857d0f26 0x1a5c27888cd0c6a 0x28c56c870d0eaa) (w 0xf8e232813d0156 0x105e14b84b50a49 0x137c2718b4108ba 0x1f6420b84248a43)) (q (w 0x14841ee891706a2 0x18ac278869f082a 0x105e2778c4702f6 0x1a941cd802b131d) (w 0x33405380ad07ca 0x18ac2be87930f5a 0x1c5c290c4f10c6a 0x2ac051844d082e))))) (q (q (q (q (w 0x14862268520882f 0xe6c066804b131d 0x186c1f286a50afa 0x186e29487930f5a) (w 0x17a42fd83610da1 0x10ac216804b0a9a 0x15cc30180cd10c6 0x1bb43a0850d0c36)) (q (w 0x2b4055844d0a42 0x11941f18417014e 0xa8c6064361827a 0x4f405583610d2e) (w 0xd4422d43e38e1a 0x13cc1ee852b0936 0x302c29184d509be 0x6044794417882a))) (q (q (w 0x1a3c4c88ba91716 0x13c431586330fa2 0x1194151841688cb 0x4f405580a307c6) (w 0x13c431587ad06c2 0x105e508863687c7 0x137c28083dd0716 0xa8c20a8c0b0a46)) (q (w 0xf8c38b869f09de 0xd8409e80ab0146 0x24aa1b0c3610a92 0xf84352839b079a) (w 0x284c1c5c3e510c6 0x1eb43e883e3885a 0x18ac319857d0f26 0x312c36c84f10c6a)))) (q (q (q (w 0x1bcc37b87010df6 0x21da1b0c3610e06 0x119620a850107a2 0x13ce27881bb0c55) (w 0x1cac290c9bf1485 0x28e4381454d89e6 0x3322a6c3610a9a 0x62c2f4c5930052)) (q (w 0x864126857d141a 0x18d42de87a905aa 0x186e27983608bf7 0x148c26a8501082d) (w 0xa8c20a81351816 0x2ac2a4861b0d3e 0x226220bc54d027a 0x15363c988030f1a))) (q (q (w 0xd8420b84f30e05 0x13fc5b288bc86c3 0x1a545dc88bc882f 0x1cea30dc4ff082a) (w 0x1c3435787210b7a 0x186c20b89ef0c6a 0x1a5c3aa875909e2 0xd8423d813d0156)) (q (w 0x1b46449859288f7 0xf7239dc3411195 0xe5449b478d8666 0x3342168a130056) (w 0x1d241f28bcd0856 0x264428f47d98eee 0x30d43ec486f85fa 0x4f405683610a1a)))))))) (q (q (q (q (q (q (q (w 0x1e4c31a857d08f6 0x13c431987d10c56 0x148c4a087089133 0x1ea4347841513de) (w 0x13fc2a181370572 0x1e4c3e888990fb2 0x18cc2e885bd0afa 0x143427886350c56)) (q (w 0x4f405680ab06c2 0x9b43c0447b88f6 0x1cac38b86b714f6 0x186c20b82b90a46) (w 0x150c09b841513de 0x11ec3be869f09fe 0x11ee09e80ab06c2 0x106c20e841115c1))) (q (q (w 0x4dc50b89ad0a3e 0x1c1c27584ff0a86 0xc3230dc47b06c2 0xecc13686f317be) (w 0x276c34a85230dea 0xae4251854309fe 0xd8423d8707026e 0xf94016898e8fb3)) (q (w 0xe4c15a87930206 0x183430183cf0152 0x10ac4e9868d0842 0x1f641fb84150816) (w 0x150c09b8a170572 0x113430d86a90df6 0x11ec38384ff027a 0xd8633b802d86c2)))) (q (q (q (w 0x186e09d813f16d1 0x2c323ecc3cf07c1 0x1242ea4899824a 0x1d1c0c783b915fa) (w 0x10ac509842d0592 0x22643298a3103ee 0x105419f85490ce2 0x174433e8673089a)) (q (w 0x1f443c986350b2e 0x311c335861b0c66 0x18ac5c5818102ca 0x1344117404989e2) (w 0x18d42b2827b17fe 0x165e2a48b84867f 0x28c024833f0cc9 0x18ac623866b0c36))) (q (q (w 0x208c4c3404989e2 0x10b45098a310a62 0x19c402486670596 0x311c3e8866b0b2e) (w 0x18ac31985d10f5a 0x19cc09e84f10c6a 0xb433686810cfa 0x10941aa8b088093)) (q (w 0x21b4253813b098e 0xa8414888f3045e 0x1524109849704da 0x80c0e2842a827b) (w 0x186c117826d063a 0x19c42a4813d0cd6 0x1f4412482b9058a 0x18ac31985650f5a))))) (q (q (q (q (w 0x19bc10c84f10c6a 0x1a0434283610092 0x1b22024c02d0cda 0x2a6a09ec4eb0a8a) (w 0x19c42a181370fbe 0x18d42e885bd027a 0xb4336868109e2 0x1c8a09ec04909fe)) (q (w 0x21fc50541c588da 0xcfe1bc86dc8493 0xdea1aac5a312a9 0x123c52b4361963e) (w 0xdee29185270a06 0x200a24bc27b1075 0x159c064459782d6 0xb7a2eac21902d6))) (q (q (w 0x28ec3d4824d050a 0x15d42b988130f2a 0xb7e05582190192 0x303c2ba88130f65) (w 0xf9230dc0ab140a 0x1e4c126865388a2 0x2ac06485730f2a 0x21ec51d46c98432)) (q (w 0x12a426047b38192 0x301c52a84871156 0x1f7e10989ef0d92 0x9d454e82d31531) (w 0x1e4c53d8803050a 0x2ac2b987b30f2a 0x1d9c359869b140a 0x1f7c34542758432)))) (q (q (q (w 0x1f6c4f782750d92 0x1e4c3298802850b 0x1d723edc5ab0d93 0x9b43b388d708ce) (w 0x1f7e05587b305be 0x22664948b7b0639 0x65a48bc46b0d15 0x1fdc29e49418426)) (q (w 0x178c610841b0f72 0x1fde1798a271356 0x1ee446b840b1041 0xab24aac9ab09fe) (w 0xfd434a852301b6 0x14ec2f384d90816 0x2c5457988bd144e 0x251a4c0c4ff1356))) (q (q (w 0x2e6c47984ab104e 0x8b4109852908ce 0x13b46138c20904f 0x11ac23386db0f7a) (w 0x1ef6294850d104e 0x102c28e8a530841 0x11ac36d44218a7a 0x2bcc2768b6e8a3b)) (q (w 0x14f617988f3071a 0x2ac2d6c5ad0191 0x204c41b48278432 0x2ac50285750ae6) (w 0x251e2348760906f 0xdea4c3c48713d1 0x95a1bdc415024e 0x2e72273c4d909ce)))))) (q (q (q (q (q (w 0x2e9443049ad88ce 0xfdc20584110852 0x30454585fe90c3 0x1c6c28581731032) (w 0x23cc35182e505be 0x1ddc18382a30542 0x1aac18e49bf81fa 0x26fc1bd86a305be)) (q (w 0x1ddc18382130d0a 0x2a7c2dd42df81fa 0x2ac2ea49bf8f52 0x28ec3ed867a8bab) (w 0x1ef43884285850a 0xd641ee80a3050a 0x10841d984c709b2 0x23cc17384ab071a))) (q (q (w 0xa444cb82a104da 0xc7c10b812c850b 0x24a424782e71132 0xa165c189ef050a) (w 0x182c58b85d514f1 0x23cc29e8af30836 0x182a18fc2f3144e 0xc7c3dc840b08d6)) (q (w 0x289c4d589ef0fee 0x1f7c53c431f85e6 0x2bcc20d8b17071b 0x14a418388f30a7a) (w 0xbcc51380fd09fe 0x22ac1c686008a7b 0x14f43dc87cb0816 0x27bc27f8529060e)))) (q (q (q (w 0xbcc51389ab01fa 0x293447b431f863e 0xa8c09a8ba70a46 0x9b441b4135882a) (w 0x4d435189ad071b 0x1dbc5f982130d0a 0x46420f8120826b 0xcfa20fc0731142)) (q (w 0xd644f3433f845a 0x12ac52684c70bce 0x28c20a8ba703fe 0x19c441b89790d22) (w 0xcfe4d5826d067e 0x119c15c813704e9 0x1c2433889bf06f2 0x1a442f384a90766))) (q (q (w 0x123c20a840b0e46 0xcfc3ee852311ae 0x9d64d584ff045a 0x2fea19fc359098d) (w 0x6c4255842114aa 0xa8414882e7132e 0x2fea1accb83053a 0xd6427f88d71706)) (q (w 0xde436289ba86f3 0xd6427f88d71706 0xde614e89ac86b3 0x32443080a31189) (w 0xae453d85730c06 0xa74109839f0d0a 0x130424a8ba28843 0x121c21a8ba1130a))))) (q (q (q (q (w 0x1084378846d0eca 0x1c1c14e83790ede 0x12ac1d384be86f3 0x26ac20585e7090e) (w 0xe9c0f084c0874f 0x119c39181db090e 0x1bd441e84ab0a1a 0x384064867e83b7)) (q (w 0xad430181010852 0xf942fb87930afa 0x2a3c2638341076e 0x784391846d0dba) (w 0x1c9409b8bdd0572 0xa5441e84ab03b6 0x1b5c348895f0a1a 0x1c8a070c6ad0dea))) (q (q (w 0x13fc46b810188ce 0x131c272819083b7 0x11b436e8a6d084a 0x1c9450b83ab074a) (w 0x1c8c2f384a903b6 0x3843e088d70816 0x38637a89ab09fe 0x2b840d8841b15e5)) (q (w 0x289c14e82a10522 0x119c305419185e6 0x6443dc89550816 0xbcc4d58b83144e) (w 0x76e0a4823c8323 0xe7c5be82e509c2 0x289a148c29d0426 0x262c2f382a185f2)))) (q (q (q (w 0x1e543c98aae85f3 0xcfe19f83dc874f 0xc1202ac05500d5 0x13a2035c1a90356) (w 0x99427441ab87a2 0x295434a8437055a 0x4dc589840b07a2 0x70c26242ad89fe)) (q (w 0x22f41564305891e 0x222c20584ab0a46 0xc12156c4ff1626 0x25c51a4305874a) (w 0xc0428f43ab8442 0x1054512430189fe 0x12564018b6c8843 0x272c56e85010679))) (q (q (w 0x14f615c8a7a898b 0x1de22eac98717d5 0x20e2300c3dd0146 0x12a427683b3060a) (w 0x24d447f8160860b 0x2bca33fc29d0446 0x23cc5cf46c5883a 0x79c19c8ab28ef3)) (q (w 0x6a41ee833f06b6 0x148c1c68696867f 0x84c19f84df0842 0xcfe33b86fb0ef2) (w 0x12342808a4d0b19 0x1ecc13685270a46 0x1c321c6c7790426 0x6a4109838d1672))))))) (q (q (q (q (q (q (w 0xcfc05186fb0ef2 0x154313433f8cee 0x2dc05e858d0782 0x2314280812d091a) (w 0xa443ff87eb0a4e 0x6a419f86d7053a 0x2ff202ac2130ef2 0xbcc513433f9702)) (q (w 0x102c208858c871b 0x84c52888f28843 0x1ef604c80be8a4f 0x23ca15bc2b70f51) (w 0x2f2406447cb82e6 0xd0448647db8586 0x15cc21287950f26 0x1e5e3cb80cd02ca))) (q (q (w 0xd623efc8c9121d 0x1b145d541918322 0x106c41047eb944e 0x1a6a41bc41d0fff) (w 0x9b413d8523082a 0x148a373c6e71076 0x20ec136827b0d0e 0x125c2f146878d4e)) (q (w 0x107420d83011156 0x285c09b8687082e 0xc064d584ff0dce 0x1d6c3588837142d) (w 0x13fc10c86390602 0x10745e243019356 0x262c150860a882f 0x105c57a8af30816)))) (q (q (q (w 0xa864d584ff0dfe 0xdea20bc41b15e9 0x30b4464437b8546 0x1b74278867f0c66) (w 0xc3a24bc6d90db6 0xa141ac41ef83de 0xd6636e86f10fee 0xda4495804d0ab5)) (q (w 0x33c60c8c1b0c17 0x10b450985710156 0x14a402489ba8c73 0x164a33fc3590093) (w 0xbc16a80a908a6 0x29ec0648a610d4a 0x1a2c3ec866b07ca 0x19fc11686d7092e))) (q (q (w 0x15f43c987ad06b2 0x13c431a862b0b7a 0xc7c14240a98dbe 0x2a623680a8850b) (w 0x1f0c0708b1515e9 0xbe218fc9ab045a 0x3842058b1515e6 0x6444d584ff063e)) (q (w 0x24ec1c540e1845a 0x6445c1828485f3 0xd663918765063f 0x15f439a82f90cf1) (w 0x18ac3d687930c6a 0x18cc3e8842d1426 0xbe61ac86e509e2 0xb5c2b086751059))))) (q (q (q (q (w 0x2e2405482f886b3 0x23e423383008153 0x13c431a85650b7a 0xc1c43782ac85f3) (w 0x2efa156c4ed09fe 0xab417f880d144e 0xab637886db1356 0x1f4411682f908da)) (q (w 0xbe605484f10c66 0x13fc51386c516a5 0x178c61084168717 0x1b6435389ab0716) (w 0xe9c23684178de2 0x2c4a24bc4f10c56 0x3f417b84370356 0x257c276822317e2))) (q (q (w 0x1b6c156841709fe 0xbe424b846d0de2 0x2a427886330fa2 0x12611680488357) (w 0x2702156cc3b1375 0xbe6495860904fe 0x1f7c0e884178fce 0x10b42158a1307ee)) (q (w 0x1b6436b868b0ae2 0x11b449e893b143a 0x1eb431987d10092 0x18d42e8862b0f26) (w 0x12605481ab09e2 0xc3415c81371375 0x13c431a85d104f6 0x11ac18041ab8152)))) (q (q (q (w 0x10542918bb10e1e 0x12437281ab0d32 0x18d42b285bd09fe 0x2bd20d5c0a909e2) (w 0x1e02180c38b0ffe 0x1c3c18086b1074e 0x1f7c13684ab0766 0x2242180c95f0f82)) (q (w 0xecc358870f074e 0x102c41084a90716 0x1bf44af830107ee 0x2a402489ab0356) (w 0x1d1c0fb892a8357 0x18cc3e8827b0ae2 0xab434c43b389e2 0x1c3c1fb87e70766))) (q (q (w 0x29fc215842d1426 0x18cc3c987ad0fa2 0x1cd43ae84f10c56 0x15c420b42ad8dca) (w 0x17443e8842d1426 0x24f43c986350c66 0x24bc21243b38f5a 0x129c0c084e30186)) (q (w 0x1ac44dd895d16be 0x1c3c11187df119a 0x30bc15686fd0492 0x2a402481ab0eca) (w 0x2a619c8a948093 0x2e220d5c2c903dd 0xcdc30040498092 0x137c27886350aca)))))) (q (q (q (q (q (w 0x8ec1ee41ef9396 0x1b64156c33711f6 0x1fc44e584df090e 0x11ac37f441783de) (w 0x105c0f787f1130e 0x272c3f884df055a 0x291421741ef890e 0x7ba20bc26d0622)) (q (w 0xcc422141ef985e 0xcf40068009001e 0x7bc0244497890e 0x7bc11685d483df) (w 0xab437d45e38092 0x121c4e584df0bc6 0x12fa156c1ef0092 0x20f425685e3877e))) (q (q (w 0x121c15684210baa 0x178a156c1ef0092 0x1fc42108beb094a 0x12424381ef055a) (w 0x3c19884488093 0x102c0068009067a 0x11fc22141ef8822 0xcf60c28a6a855b)) (q (w 0xc3a224cc330091 0x1bc41d982c9124e 0x174437486df0a86 0xece31587ad0c6a) (w 0x12b622484f10092 0x10b43f38bcd0bf9 0x150c378842b1426 0x1ba436f80490a1a)))) (q (q (q (w 0x1f4431587ad0f26 0x12b625684f10c66 0x712204c59f0811 0x71625680490a92) (w 0x30c22cfc04f1209 0x18ac2eac7ad0f26 0x1dda2f1c6330fa2 0xfa44bd46019276)) (q (w 0x2ec154890087d3 0x11b42564675882a 0x1eb42bb83e28cff 0xbe42e485cd0f26) (w 0x7dc47a82bf0592 0x158c2b8842d1256 0xf8e2f184f085f3 0x5542f242f985f2))) (q (q (w 0x97c5af81b1030a 0x41c08280d501a6 0x13bc111853f01f2 0xaa433a870f048a) (w 0x26ec09e82490176 0x1ac417c8699082a 0x7142568679119a 0x150c3b287350eba)) (q (w 0xc42082c67f0092 0x284a083c27f03e6 0x41608281558ac6 0x71629581dd0941) (w 0x15242438a4f0e49 0x414024844908d6 0x1a2c1d984f08893 0xbe21d9c0490892))))) (q (q (q (q (w 0x19ec34d876702aa 0x110c21a8bf30e72 0x11241d9846b066e 0x41424380490a86) (w 0x2ec155815c8093 0x13744ee8a290172 0x105419b8ad70886 0x12608284870092)) (q (w 0x41627482390d79 0x1de20aaca4f17e5 0xedc1fb84c7094e 0x8e62a4842d0856) (w 0x6462a4819106f1 0x28fa155c2d90a61 0xaec2cc42f98a92 0x1ea415c898086f3))) (q (q (w 0x143449f828504ea 0x9d6116813d0a52 0xa1605680a70ab5 0xf941ca83fb126d) (w 0x54216842b1426 0x11262a18bd48767 0xb7a148c5490521 0x5c216fc72f127e)) (q (w 0xe6c229898f015a 0xb7c35d44a1805e 0x62c28684a10d4a 0xb7e1f287d90092) (w 0x20f2250c33706bd 0x13b411182a71386 0xecc1e78002895b 0xf841f280150056)))) (q (q (q (w 0xece50e80cd0192 0xa743678549073d 0x14c60608c028a57 0x149c59b83c31445) (w 0x2e54243833705f2 0x11342868549180a 0x14fe338804908ce 0x19ea18fc545063d)) (q (w 0x14fe29f8545827a 0x4d62a481350e0d 0x1e4c3d682df1005 0x2b8216fc4f10c56) (w 0x149c1e184c50816 0x2fec3da86d505f2 0xbe62a484670a1a 0x1024263849b09f5))) (q (q (w 0x10ac5098639076e 0x15f42f18601085a 0x1f4431587ad0c6a 0xbe4262c4f10c66) (w 0x14341098549026a 0x14fc506802d0092 0x29c2fd4135863e 0x5c43b784f1015a)) (q (w 0xc7c09a87110dfe 0x14fc01680490316 0xb7c16b872e826b 0x18d42de82750f52) (w 0x4d437a870909e2 0x15a418841358a7e 0x9b410c87d9153a 0xfdc52a87c114e6)))))))))) (q (q (q (q (q (w 0x119c2268a0d0856 0x18d42b285bd0ba2 0x18cc3e8862b0f26 0xfdc20b427589e2) (w 0x13fc2438a5511ae 0x1f4431a85d10a86 0x4d460284f10c66 0x29ca16bc545089a)) (q (w 0xb7e2268b1d10fe 0x4d433782490d09 0x21fc3b742d785ae 0x9d217cc62b0e22) (w 0x9d609a80490316 0x2b845e384d7101d 0x10542058aed0886 0x1ed43df88d7066e))) (q (q (w 0x150c4d5827517f6 0x124286852909fe 0xb5c0168135060e 0x2774221427588ce) (w 0x3244b483370146 0x1f4431a857d140a 0x13ea20bc4f10c66 0x1024227c3cd089e)) (q (w 0xb7c24384168a4f 0xb5c09a84f10c56 0x27fc3af441784ea 0x105c3798707058a) (w 0x33213ac13504ea 0x1e4c12684178da2 0x18ac16085bd0afa 0x280405680a70c6a)))) (q (q (q (w 0x14fe10c817109e2 0x9d450687110dfe 0x62c09a82d7005a 0x150c070402d8092) (w 0xcdc56b40e18a52 0x12433c813582a2 0xd645cb427588ce 0x1d9414e82910a92)) (q (w 0xb5e02481350e46 0x29cc1b2829d0da9 0x143407082d70e12 0x2f8216bc467089a) (w 0x16cc35881ed0586 0xc0420588210716 0x20e2180c5431356 0x135c5a184a9074a))) (q (q (w 0x28dc52a88d703de 0x7be2a184ff02a2 0x1240f783010e1d 0xeca0f7c2d708ce) (w 0x1d942b98603140e 0x4d4233875d05be 0xb5c11680490a1a 0x7be01681ef04ea)) (q (w 0x11340f7813514e5 0x1aca09ac02d0092 0x1c943b7829106b2 0x13cc0c8872e83df) (w 0x646116804903de 0xe7c11c82b90bd9 0x1c6c388829d0426 0x3840c8870906ca))))) (q (q (q (w 0x4d401680490a1a 0x1acc1d3862a81c3 0x6462a182a109e2 0x10ac13683f70a45) (w 0x7be2e48603061a 0x2f5c0f783a70ccd 0x150c0c881370572 0x13c211cc22d09fe)) (q (w 0x14b4342427585f2 0x4d4016823904ea 0x64211cc66f01c2 0x15cc1d94191845a) (w 0xb1443f87a50ac2 0x14343b381910ede 0x29ec0f74191845a 0x13fc2a181370572))) (q (q (w 0x15cc23883b283df 0x6ec3a587a50ac2 0x1f441d94275858a 0x18ac319857d0f26) (w 0x1ddc148c4f10c6a 0x14340c881ef04ea 0x1c4c1484191845a 0x4d407082390322)) (q (w 0xb6016822d0a1a 0x1312070c1010e49 0xc7c5fd8b1d13f2 0x301429582130a92) (w 0xb4024850d01c2 0x26b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,10604437637),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(15,8117414157133615939717),(16,98967322140813),(22,139100435718241),(28,4523492377869821477881241731743884),(36,139099496194145),(41,19948751844240868136501252),(42,77380587534779238487236704),(51,4462640200925449885942090529144952),(53,1144019320927789214),(54,9961593115210722435078),(56,544759509646406076895413289100),(62,126458804101254),(71,74357424264358147300638888),(84,120960373399685),(88,1139516820879220884),(89,103366241001619),(110,23018545160),(112,1035953271506673728),(123,20771337592410081520240230993746149422),(128,1026926276277755968),(130,619044377030223157378940313765),(131,1441187617906696221),(153,2576128490155799620174094440783916),(154,9335088454563774865472),(155,140204712976574),(156,1148524020469325969),(158,16980435124),(162,10773132750418941878293),(163,10773348923201055662084),(170,9372008964861868359801),(184,36573769426860688531464212),(198,1441187618913329161),(211,311992928758686608703401328670),(213,1441221704109383721),(214,9445804942310728138925),(215,1135011022027219100),(216,12483674284),(221,227064654323767),(226,115465919361883271307313215),(229,8744783610621226983590),(233,170427993694255),(237,846776247694762153),(242,8191178623676855869590),(250,17614096561584327188230061121174118446),(262,106115355779217),(292,69827109068855),(297,1148544913740587177),(298,104465886920854),(302,23689633812),(309,75565944255605904046964895),(312,4686022469615054446621),(322,15089733919008555704326),(328,4575337524115506888729),(331,139100905914525),(341,1720444884026253343),(342,125909249589357),(343,9298023808193998979227),(344,1135012671898681500),(346,3547423),(347,2287666511357753573396),(350,14610298723676822274079),(368,15238051006225121263671),(370,106115691282591),(371,140200686117036),(378,105015642783903),(379,140200551833772),(385,9372053975570247237780),(386,9445881522746383900855),(389,115464222261428487545389103),(402,9445872497404247769248),(403,32040334654432609967423492),(405,108311694327940),(406,109411205955716),(407,116008275722372),(408,124804368744580),(413,125909249466501),(414,1040435979809603719),(415,9445759900265596526688),(419,33551602663466231138934790),(423,126457663250566),(426,33551602663459632861003820),(428,8523276319),(432,1040437629076996246),(436,15053020595190753755202),(438,112709740839044),(439,1148518521837527190),(440,113809252466820),(442,1107989974220185766),(443,120406322233476),(444,118780872779649556926545964),(445,1153060605781074077),(452,140753461944496),(454,1153061706232504479),(462,1022653937483642268201379291206),(463,1153027620231151785),(464,1071983720276615343),(467,227053513662495),(469,292764214429392915),(493,125909249327253),(497,69827109331023),(500,6936858939177890413867348823392302),(501,15237560094622271291418),(516,307041169708493860410606764060),(519,1139540462795194525),(523,3813849425608767342573640044123092585912877060),(527,5152202509741645876319907145195656),(528,139103053660256),(529,17047478430),(530,130857387475110),(539,15436906723),(544,16980025501),(548,9408979010358151995549),(551,1720563082667548763),(555,131404995559591),(556,292766964819337247),(559,1040456870329131143),(561,140203236368577),(562,1139532766213562525),(569,8117414157133750182035),(571,1387177408666705956),(572,1720444884832018511),(573,1139537711397773337),(574,1144052860663341242),(578,1639370194458083372),(585,139103590695117),(586,30239120105492),(587,1139536614437535948),(588,1135037413527748780),(592,125908041646216),(598,9408978992213727289513),(599,1148544913941913775),(601,1144045712428351662),(603,9445872513900009193649),(617,1878068121399869459),(627,116011228913830),(633,127002116825143),(637,210015244632155),(645,869295344739147911),(647,1107989974488637606),(654,819747499279179830),(655,9445872513898734149806),(656,69823350890549),(659,520008283728186838159442624001553405067292),(661,1139516820879220905),(664,9371770235597569949822),(670,27717525559),(671,299612319550725181515109826585),(678,15237582618115550019588),(679,100617462030469),(680,1769950938648330244),(681,1787965337157812228),(682,9445868003702573760684),(683,1751958533056086060),(684,1823994134176776196),(685,1842008532686258180),(686,99516138307731),(687,15385147558008749203476),(688,188574767497271),(689,2891897),(690,3547445),(691,154485075099686),(693,3318031),(694,3547409),(696,193520556793885),(699,3449113),(701,3514649),(702,3547417),(703,3318043),(704,4685909879624235917343),(705,2547999),(706,1720444885033033759),(708,3219749),(709,3252517),(710,119860593524832),(712,3252519),(713,252559716987521837668862312452),(714,3481897),(715,227056063799337),(716,1769972931565568044),(717,262463237744553761983627837444),(718,1783483730447679532),(719,1261030437598470149),(720,1819512527466643500),(721,1842030525603495980),(724,11252991316006586122306),(726,270245118056013844),(727,3121461),(729,140754602811568),(730,3121529),(731,1400648624526098452),(732,1400689311489646623),(734,3547447),(736,9408947493957323702462),(738,3350847),(739,792728653515522181),(744,3547457),(745,11437445230550093045801),(746,1860180168674123855),(747,3318109),(749,14942340130748496445506),(750,274854729019115366590001463342),(751,14610298737421724516418),(752,80273342496875),(753,207266465456207),(754,1026900988382969956),(755,981897982156210240),(756,5679327248739455240542899692257284),(760,3449175),(762,3514711),(764,1134987379439861884),(766,2515281262251981717995589676318748),(767,1143994578694602878),(771,18858385500),(772,262470492037476332793191841836),(773,17614096561584327188230039128256880646),(775,3416421),(776,3449189),(777,3481959),(778,32947139744644019507281964),(780,269902968788186869195566759980),(781,35737684910105),(782,80273342496792),(785,76169411045732989051043988),(786,1860053722890649650),(787,80273342496864),(788,810728206269186100),(791,563017031751532604),(792,1153027620096704671),(795,119860593524856),(796,7140101458947501041638407120592921),(798,6510215238),(799,1040455772025577638),(803,106114214838408),(804,124809335333012),(809,22952075303),(810,725166955476254736),(811,1031432078955454612),(820,9408969986663605567636),(836,126459139006505),(841,69822218352271570869731460),(842,1153061709319733421),(850,210029673177198),(853,869299739899117598),(862,125908847050900),(863,75324599894032),(864,140200686035104),(865,544968543817842724),(867,657600871001948200),(868,27716804663),(869,8523188488508103868440),(870,1441221704109490207),(873,14942159953224739758086),(874,1153060608197271740),(875,140754468380829),(880,1396185707164639263),(885,262473513614020486333089488900),(892,11363649242107861958661),(901,1031423831812767891),(906,9113506819064171118728),(911,1148518522240204950),(916,1711437685778645052),(921,66524816064572),(923,4686017966014822866973),(925,22952960199),(927,99517749076101),(929,80273342496888),(931,66524816048176),(933,69826370871351),(937,17613609726801645310645872814238875652),(943,572024229798092855),(948,21104030009139818081447655068085469228),(953,14026743905),(961,188023401234511),(962,76473782525577637195653173),(963,1107989974220185750),(964,210015244755006),(965,1720444885032951839),(966,120960373596308),(967,4697825300),(968,4697825288),(969,3383639),(970,3383607),(971,8781690544688220807176),(972,279253417023709204),(973,3416445),(974,4612172460519632535612),(975,563017030879158364),(976,563017030409396301),(977,130857387319462),(978,194072325636151),(979,2801715),(980,170428463505461),(981,139103053660280),(982,3383679),(983,572025878327312444),(984,11363464594523139842073),(985,270246217768968212),(987,3137657),(988,1148557007965921468),(989,209461327659056),(990,810733704968315012),(992,140204712886460),(993,1148557007965921461),(994,2891846),(995,572024230268117084),(996,1441220604597764125),(997,9334921799941246754983),(998,1261030437329993745),(999,53332488634438),(1000,3514721),(1001,436899745752383536),(1002,130855843766437),(1003,1153060606787821713),(1004,2801683),(1005,292764214429425684),(1006,1153061709319864508),(1007,1153060607593193646),(1008,3137857),(1009,125352446582880),(1010,210565000052791),(1012,106115355779241),(1013,1153061706232332447),(1014,1387138925356941332),(1015,63477087367588006146745252399651520542),(1016,1153060608197492924),(1017,1148557008570138820),(1018,140203773083820),(1020,21103705478202829551900480125868154935),(1021,12617949331),(1022,109413554888838),(1024,3088693),(1025,27716411430),(1026,544965795038658580),(1027,22951804947),(1028,69827377504311),(1029,127005405552775),(1031,9445881522749001294014),(1032,1035925232349929606),(1033,3416373),(1034,22952239174),(1035,1040432130579153028),(1036,855784546259771542),(1037,2398346974700297912356),(1038,1031430429688012936),(1039,3449209),(1040,1026940575633997924),(1041,210015244476478),(1042,8486452634044358377606),(1043,270246217769000985),(1044,1148544913941913769),(1045,869294245496037512),(1046,210029673177150),(1047,14020097521897922011165),(1048,4612235510912603635741),(1049,76774132205442189797539982),(1050,15369781412),(1052,9445881522749001547998),(1053,11363649245956354228265),(1054,139100905971886),(1055,193522435891291),(1056,563017030140919868),(1057,1387141674270367780),(1058,1031424932129874068),(1059,74357424264358147099312296),(1060,572024229395660862),(1061,572010484359241759),(1062,1148524020133961878),(1063,9224480046622017282231),(1064,2810167),(1065,1711437685778513980),(1066,563017030140600349),(1067,14831853638),(1068,140204578291884),(1069,8117414155484147056661),(1070,1153027619291390109),(1071,193528073035868),(1073,153934379556881),(1074,115457101795687043277791276),(1075,130855843790957),(1076,314470321470415540720478142508),(1077,103366375415972),(1078,1040433780048076967),(1080,106115557138606),(1081,9408654724793481027741),(1082,1445724207111176252),(1083,75566055071195379098968221),(1084,9408830389920510238877),(1085,2531609),(1086,99517749108884),(1087,227057674494007),(1088,3456759802610970293228846919682433648594984981),(1089,77078245480485829578571935),(1090,2629913),(1091,9224227824150620070042),(1092,1396151622304055327),(1093,9445881522749001547966),(1094,30527332525343722908581896),(1095,170427993727014),(1096,27649646684),(1097,1540401500554076167),(1098,125909249327237),(1099,22951804979),(1101,120960373522453),(1102,1126035161940942995),(1103,100615985537171),(1105,9408947493956987871391),(1106,8523260544995784310824),(1107,66499000599473590939918484),(1108,8191075032088595030158),(1110,1441187618913329169),(1111,71937838568131166416920721),(1112,1720563082667237407),(1113,9408771818932743168154),(1114,62870636662092569238446216),(1115,1144019871287582878),(1116,106115557081245),(1117,1026924081684324520),(1119,815248301188522150),(1120,9408979012556504359090),(1121,9445602261084499320977),(1123,139101174423712),(1125,22952960070),(1126,69827109068831),(1127,75564874335441879278280861),(1128,1148524020133937318),(1129,846776247694581907),(1130,66497856896837421320347796),(1131,1153060609606852796),(1132,9445872482560035258516),(1133,124807187701924),(1134,124806717800596),(1135,7674638256169192398983),(1136,1031423832416747653),(1137,1108016912255041711),(1138,9445881522744773222548),(1139,140203236270257),(1140,4685968426419525902353),(1141,9335183005420965167254),(1142,1040435979809603759),(1143,1040435979809628310),(1144,15369781453),(1145,139101174472878),(1146,66524816064560),(1148,1144039660952993913),(1150,77380661402821424854696095),(1151,103366241173637),(1153,77380587534779238151790760),(1155,140204712976577),(1156,572025878663102526),(1157,170428463505427),(1159,9445872497403442348204),(1160,96218609942663),(1161,1144034165945630846),(1162,7674638256169058181253),(1163,756690507426226204),(1164,7121289989798958989471),(1165,210015244214303),(1166,3137817),(1167,208924121587772),(1168,208915598762076),(1169,62870636590033325060661368),(1170,1720444884831576111),(1171,210015244132399),(1173,32039854998555396720312336),(1174,103366375415956),(1175,990907380098572422),(1176,1148539963723669685),(1177,8120377364),(1178,1139516820879220900),(1180,1139516821214584977),(1181,25636626539),(1184,106114214838436),(1185,14094897809210108289103),(1186,1441221708136063035),(1187,125352379473961),(1188,1441220604597854239),(1189,8412530531066719535204),(1190,170427993604115),(1191,9297974246605583335548),(1192,1153061709319471277),(1193,7010555477762455486575),(1195,140203236565158),(1196,14905446628855839596585),(1197,1441221704109391919),(1198,127008761110703),(1199,140204712566957),(1200,9445602263833748308143),(1201,9445602263833748308127),(1202,1950128466028929083),(1203,572024227247931452),(1204,193531026841628),(1205,63473212927219888730776961222961381420),(1206,2398355975300804935697),(1207,194072326029374),(1208,9335115471767049961629),(1209,1148553159809441964),(1210,103366375415965),(1211,106115154485405),(1212,32988905807892),(1214,126451891085353),(1215,53175367506852064870946329627006803988),(1217,14631444600),(1220,77078319199902630703136940),(1222,572025878663102524),(1223,3763487110841554223108),(1224,23624130657),(1225,1585320401323008017),(1226,193522435891229),(1227,12953534641),(1228,436893145997934600),(1229,99515802632220),(1230,1153027620096704657),(1231,292768064666525746),(1232,4612122903329531944989),(1233,4612122903329061986333),(1234,69823350890544),(1235,28790497372),(1236,210015244755054),(1237,140754603188429),(1239,99517749117085),(1240,1288065231247106062),(1241,125909249368197),(1242,11437445232199360462895),(1243,421967749342159459622661963987299036446724),(1244,8120967260),(1246,92919873732657),(1248,1441187618913361937),(1250,14020088513050138124341),(1251,1711436585125765173),(1252,108313439436965),(1254,125907236061293),(1255,1153047412648550576),(1256,2801787),(1257,6510313554),(1258,572025878662783005),(1259,896320791733518471),(1260,4686035998006122553373),(1262,124809335308436),(1263,8255184988),(1264,68725987049532),(1265,7121294493398921978023),(1266,62870636653085369849487496),(1267,120960977502356),(1269,15238731167973737021567),(1270,129757876101316),(1271,140204712665245),(1272,6510313563),(1273,8389402715),(1274,572025880273862718),(1275,8120844358),(1276,991299),(1277,3088695),(1278,1031430430090764457),(1280,66524614680629),(1281,9224480049372071608498),(1282,153935184896025),(1283,188574767521847),(1284,1153061707239112879),(1285,3375225),(1286,67),(1287,3448953),(1288,135255434215631),(1289,23623114829),(1290,125352446287913),(1291,1153061709118496990),(1292,1441220604597878837),(1293,3539065),(1294,2801731),(1295,2302073),(1296,8449559153044570308740),(1300,1139548160517439645),(1301,3407993),(1302,15504023716),(1303,1261052427562524687),(1304,1441187619047546897),(1305,28790497360),(1309,1387141674270367764),(1310,8120377352),(1312,572025880273494071),(1313,1396185707835744309),(1315,62871706577752443885592712),(1316,7563957791726800871560),(1317,824255500174557319),(1322,140204712960220),(1324,1153061709118496958),(1325,125909249401001),(1326,16980435173),(1327,92919873962117),(1328,188037292548134),(1329,9408654726441876037777),(1330,123323420585954960200024130),(1332,127005338443912),(1333,1040435979809603750),(1335,9224412492627606724791),(1336,140203236311206),(1337,1035953270835585078),(1338,887308094182588581),(1339,1148557008704037033),(1340,119860593524760),(1341,27716468791),(1342,1468229559052197894),(1343,1720563082667237431),(1344,563017030140698653),(1345,626455393059973521956687487112),(1346,9076667382909313130665),(1347,207259619721224),(1348,11438129849720591786008),(1350,9335083933376122888361),(1352,869295345141883030),(1353,9408965508355497320620),(1354,990907379897245829),(1355,1022421581635739802),(1360,14905541226988472623148),(1361,9445881521099197178046),(1362,1711437685778645084),(1363,2801863),(1364,11807303351597028188180),(1365,207266465685566),(1366,69827377963070),(1368,1585335794821341201),(1370,27717328951),(1371,25301409847),(1372,1720444885033148487),(1373,14094852773214035787855),(1374,14020088513049668321325),(1375,1711436585125773371),(1376,6752310062980900307046),(1377,11363487112520337170452),(1378,14020088513049668362285),(1379,1711436585125814331),(1380,9076838540037124972679),(1381,9076667379610442629270),(1382,105015844151468),(1383,59847953106111429574983815),(1384,210015244230715),(1385,140203236565190),(1386,9408663734191759081622),(1387,139103590449316),(1388,141304223498304),(1389,9445881521098123124919),(1390,1153060608197492932),(1391,11806335077677747380245),(1393,855784545655709831),(1394,14905446628856175190060),(1395,140203236540614),(1397,1135026966690889852),(1398,125907236135081),(1399,9408866404422468894877),(1400,77380661420849020724936863),(1402,9408979010358152175775),(1403,140200551743647),(1404,14020088505352482988085),(1405,1387176309222187044),(1407,8412539543764673265764),(1408,114859316620739711664037924),(1409,11342758033),(1410,153933305749511),(1411,12483698857),(1413,783720903834050715),(1415,1031427681043259561),(1416,77380661420849021262028934),(1420,9445872482560639369390),(1421,11363649248705133297709),(1422,1144040764491153529),(1423,106115691372716),(1424,1040432131384615062),(1425,10847144917140509089798),(1426,11438305440069153259539),(1427,1040435979809603753),(1428,855784545857036423),(1429,106114214838407),(1430,9445602263832808644765),(1431,869295344738959495),(1432,824246153117728864),(1433,7121267467402507264150),(1434,11363685274753373192237),(1437,824246153117728888),(1438,77380661434362018496241847),(1439,1824030971037630470),(1440,1108012517094187174),(1442,1148540514217484408),(1443,135255433797801),(1444,846776247426293908),(1445,56631359045711),(1446,1148549311250399352),(1447,6752269531133741400184),(1448,15369609380),(1450,154496886890551),(1451,129757741392005),(1452,135805055565988),(1453,238718270457454612),(1454,9297983259302731743356),(1456,140753327726768),(1457,172881056005580874663032708443925809012742),(1459,8523220015354763010198),(1461,9335178530961013252270),(1465,210029674094719),(1466,1387212592636002324),(1467,1697890048424574996),(1468,15503843494),(1471,851279296895164548),(1475,125352446525481),(1476,125355600846944),(1477,227064654643327),(1478,1148544910854815913),(1479,125352446074904),(1480,810740300024422452),(1481,1144039658134380585),(1484,869299742986666038),(1488,9445872502352050094257),(1491,1153060607593136285),(1494,1026920778719215657),(1495,7674633752569565028488),(1496,1148557005885464733),(1497,1153051260939264175),(1498,9335183040058936975532),(1499,13354868744),(1502,193520556695569),(1503,77077249176143169047486504),(1504,2576128490155799620174094575067180),(1505,153934379556871),(1509,11363464594523139973161),(1510,2801755),(1511,936862535100989575),(1512,55314223019132888737226872),(1513,8523220013704153186436),(1516,936857587298918535),(1517,1261122258162188313),(1519,21542453303),(1521,12618969216237137240071),(1522,9334876759545986842760),(1523,1139510223205376148),(1524,126451958153257),(1525,126455112474720),(1526,126455112474648),(1527,125355600846872),(1529,1144040760464621689),(1532,124807321936022),(1533,1035953270701367348),(1534,126459139006560),(1536,76473044444180145037426716),(1538,126459139006488),(1539,1026906485068455964),(1540,124809201172684),(1544,32039854998554296873140240),(1545,648584319790686217),(1546,238710573137821715),(1547,945892580172179107348673470508),(1548,1677885459),(1550,122113314269300151913250860),(1551,6752319066331931508788),(1554,1040432129908023431),(1556,53331682861076),(1557,1153048512159940783),(1558,28791513185),(1563,2251609936497299083896645445173292),(1566,1040422781911310416),(1567,103907405799444),(1568,127004734120057),(1569,1441187619047596049),(1571,1860113651979329663),(1572,1387141674538803220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727046,get4 s2727046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c7c12b87cb0da9 0x264452a41918a92 0x284c31c840883df 0x18d42be85e30856) (w 0x8e627886330fa2 0x1f440f7872f089e 0x18ac31987930f5a 0x1c9437a867109e2)) (q (w 0x13940c8871d0e4e 0x2bb4546844309ae 0x143409a8487066e 0x30aa09ac02d0092) (w 0x27720c8c7df03fe 0x31405b889d06b6 0x5ec277880b033a 0x12ec5b541ef9642))) (q (q (w 0x22dc5da81ef03fe 0x88c12b852b14ee 0x1a4a0f7c4ef02f6 0xfdc0c881ef0186) (w 0x30f430183b70856 0x14ac590872f188e 0x29dc0bd813d0a9e 0x4d6024802d026a)) (q (w 0x30020c8c009065d 0x7be2948bb1180e 0xb40f789910a45 0x13fc27886330fa2) (w 0x15f45fd8a050a86 0x7be60284f10c6a 0x13ec22782c907d1 0x10ac50982391046)))) (q (q (q (w 0x2c741f1893b143a 0x1e4c3d687d103de 0x2fec278862b0c66 0x7be09a8c050a1a) (w 0x230447283d70a45 0x88c27f8543095a 0x206408881e48473 0x2dc06080a117ce)) (q (w 0x1c5417a41e58446 0x7942f28b2900b2 0x11042a78b030262 0x252c5f3413189b2) (w 0x7962a7817302f2 0x7940988aff04b5 0x4c6111854f0d62 0x4c423387670521))) (q (q (w 0x8b411c8b1d119a 0x143421b8c0503de 0x4d4183802d0092 0x6d424d87ee8263) (w 0x249c55085c50986 0xda42ed83b703da 0x10b45098747061a 0x9ec39b857107c6)) (q (w 0x1f4431a85650ba2 0x24ec3c98a1d0c66 0x796278862b0f5a 0xc14007800d0661) (w 0x29543ee89ab0816 0x2dda0f7c4870a86 0x1c1c05584f104f6 0x307c5fc42398d0a))))) (q (q (q (q (w 0x79446686a905ea 0x25fa0f2c13b0472 0x17442be85650146 0x18d44ee817304da) (w 0x13c420a89711452 0x137434287070d46 0x14940518b748473 0x25a413ac4dd13ba)) (q (w 0x18d431985650fa2 0x30c198427b89e2 0xbd405a8bf90523 0x233420a86a913ba) (w 0x79411c827b0d1a 0x2b5c221813b03de 0xb419b8b5715da 0x1240988487026a))) (q (q (w 0x2c1c0b9819683cb 0x5445878295107a 0xb4024813103ca 0x12da0f2c13d0263) (w 0x2f945418bb50972 0xcc45b8425033a 0x13bc5e980c3007e 0x88c5358b2114ee)) (q (w 0x2d1c5f341ef82f6 0x153c27781ef016e 0x4d418381e503df 0xb6024802d0262) (w 0x13c431a857d1409 0x4c60168bea8093 0x2ff209ac3d110f1 0x2f430e41e5805a)))) (q (q (q (w 0x9ee1a283e48473 0x9d214ac02d0ced 0x1a5c31a84150aca 0x54437d804909e2) (w 0xcdc2218ad70276 0x79414a802d090e 0xb8c44341318262 0x15419f842083cb)) (q (w 0x2e243908ad90426 0x14f409b4055805a 0xb1417042958eb2 0x1c34278862b052a) (w 0x4f402a830703de 0xb6098802d1712 0x1560bd84ef06e9 0xb4098ca5d0261))) (q (q (w 0x7be4be8760805b 0x169214ac5490e55 0x2742150c1f90aae 0x2ed216bc75f140e) (w 0x6b40d842df89aa 0x1414283895d08b6 0x128c4738aa309ba 0x23820d6c2ed0a8e)) (q (w 0x1742e342e1817a 0xc062da89c485f3 0xc7e38089c50e4d 0x27120b3c1670ea5) (w 0x1e6c28b433f88fe 0x135426d88ce86cb 0xe2e020825e86eb 0x209a09ac40d0269)))))) (q (q (q (q (q (w 0x5406443b38512 0x160c4444015819a 0xf5e01380291362 0x180c06680810859) (w 0x2f7c1878a7b0ae6 0xf24108809487c7 0x2b4c020895687d3 0x113e1438bca8843)) (q (w 0x12b60ad88dd1129 0x3042133c2670565 0x2f341f2842d1426 0x18cc3e8862b0f26) (w 0x13161fc8368896f 0x24aa26ac42b1426 0x27ec0e944db83e2 0x166a0e9c8f509e2))) (q (q (w 0x54066821f0052 0x15f40e9824b049e 0x13c431a85bd1216 0x141e05180c889f7) (w 0x112a296c0990189 0x8c409d84cf067e 0xada19fc27d046e 0x9f436142b78432)) (q (w 0x15164388b488a7b 0x145a2a7c7c50855 0x16bc417456987ee 0x2ac5e684068b07) (w 0xfdc31744078bae 0x100c4cd83dc8b37 0x133c31745a587ee 0x16d61ac877c8b5f)))) (q (q (q (w 0x98c0d482f10565 0x213401e88d08567 0x29c2a845c58446 0x204c3cd8b008aa3) (w 0x2541d4808c8b8f 0x175e2e386048753 0x178e421887b0199 0x164a2f6c21916b5)) (q (w 0x8a40d845fb814e 0x103400446019596 0x6e43a346398826 0x5e42ff41bf837e) (w 0x15458e46758ff6 0x5440a48b1f0cff 0x21c43fd85fe8d0f 0x10d458f895d067a))) (q (q (w 0x23e45f9815702b6 0xcf63be82230d0e 0x1af41fb89b90eb1 0x17fc04c868787a6) (w 0x1a4e21a863e8d1b 0xfc349864717e5 0x9aa349c03d0066 0x6c448982290a12)) (q (w 0x27b44ae8a110912 0x2fcc58f843509de 0x940a98159000e 0x28f2135c6930d1a) (w 0x5ec323868d808a 0x9ae13588f9163a 0x1a4e04c809d01e1 0x1aa60558289046d))))) (q (q (q (q (w 0x15943c987a7045d 0x4ec27886350c56 0xcf4135826d0e0e 0x28bc081426b8efa) (w 0x1aec15c8663085a 0x84c596831d1186 0xc9c3b7433d8eb2 0x1f64509817b002a)) (q (w 0xc5c12a8bcd07ca 0x1fc49546c38eee 0x10b45098103072a 0x1aac5e683e5019a) (w 0xcf4361831b0572 0x1d243bb82130eb2 0x1e4c15a857d048e 0x1a8c31987d10c56))) (q (q (w 0x13c431a85650d52 0x4ec016877f0e0e 0x71c59988b8867b 0x159435486a3067a) (w 0x1dfc38384f10c6a 0x144a19ec13b005a 0x28c4ee82ad855a 0x57c53a83f7099e)) (q (w 0x71c2e3822f046e 0x1594316879b04da 0x1dfc38384f10c6a 0x198a0afc13b005a) (w 0x1b0e09581c790c6 0x3ec1fb842b0eb1 0x1a8c36186330fa2 0xb43bf85650d52)))) (q (q (q (w 0x13c431a857d0276 0x1b163d382328d87 0x840af86c30146 0x15943c9833d0de2) (w 0x1c1c27886350c56 0x13bc5f940218276 0x287c06480a30606 0x21c433a415f8042)) (q (w 0x53c58f881904aa 0x9ac010815f0292 0x5f458e40218efa 0x17fc3be8b2b02a2) (w 0x10920afc14f0ff6 0x29a4135c4a706ae 0x21c41468b1d10da 0x1df40a8814902be))) (q (q (w 0xcf60ec841682bf 0x15f43c987a9049a 0x18d431580a70b7a 0x8643a484f1100a) (w 0xa1c13b89b70316 0x210c0ec80a7015a 0x15943d4824d0fda 0x1dfc3a487770b7a)) (q (w 0x4ec50d8219005a 0x8438d815f0e0e 0x9dc0b3415f8efa 0x210c22780a7015a) (w 0x16f42b2824d0fda 0x1ddc3838a1b0432 0xb43bf813b0e92 0x15c1af44178de2))))))) (q (q (q (q (q (q (w 0x141c343444f869a 0x198c1e4844f0bfe 0x23e40ad833710c6 0x18d42be86f117e6) (w 0x113a331c41709e2 0x71e0e3844f8792 0x8438d815f0cc5 0x9b42b440218efa)) (q (w 0x2dc3fd815f8d7a 0x71c23f85ff07a6 0x23e40ad833713da 0x1e6c31a857d17e6) (w 0xb43bf84f10c5a 0x71e3be818b082e 0x144a20bc2190a79 0x18b43cd843b13a2))) (q (q (w 0x10fa21dc62b0f26 0x2c8a265c5130996 0x9342cc858f17c6 0x15a612582c10576) (w 0xa04241843b0995 0x18d42be85bd0ad2 0x1e4c316879b0c1e 0x10ee23384f10c56)) (q (w 0x10ea0e9c2c103a5 0x18ac3c987770f4e 0x1c1c0a8876509e2 0x1dfc010872f082e) (w 0x1bc409d877d005a 0x2c140fc41c7838e 0x16842cc85590b4e 0x10ee188830d03aa)))) (q (q (q (w 0x552265c237015a 0x1e4c3d341558316 0x1df4278862b0ad3 0xa0c4ba86a28cc7) (w 0x1c1c0e3871b04da 0x1dfc09d86630a7a 0x1df4010872f005a 0x1df4010872f0e8e)) (q (w 0x1bc40aa88f88ceb 0x54433f415588fe 0x7dc25b87588cff 0x13c43a487770de2) (w 0x19d43be80210e5e 0x1dbc0228a68896f 0x1d944d78467019a 0x18d42be84b702a2))) (q (q (w 0x14f4383822309e2 0xb43bf813b0cc6 0x1c6c3be80210e5e 0xae433f44b7838e) (w 0x13c431a85d1061a 0x12c36989588cff 0x2524064867f0de2 0x17443a48777019a)) (q (w 0xa0c27886350afa 0x55455f404b8efe 0x1ddc37881f3034e 0xc340ea862d0f36) (w 0x13c431a85d10506 0x4ec29e87070096 0x556016871b0efe 0x17fc49682670ab9))))) (q (q (q (q (w 0x53c59485070a62 0x12c35d81550292 0x1a8c141830d0572 0x14f43838675096e) (w 0x15f40e3871b0cc6 0x1cbc27886350ba2 0xb43bf813b0042 0x1e0c30440218efa)) (q (w 0x18cc3e889948097 0x1a120e3c4f102ab 0xabc07d40218042 0x1e6c19f426781e6) (w 0xabe31a862d0aca 0x20cc20f81df159d 0x12445b0441f80de 0xdac1b984188923))) (q (q (w 0xdce53d889086d7 0x267225bc005017d 0x87c0b345078256 0x14c6136898c82cf) (w 0x1e222aec4a70aa9 0x80c45c46638fca 0x18c642e81270c62 0x2e8233ac3c3139d)) (q (w 0x27b233fc20311e6 0x97421746878912 0x10be54384f084bb 0x285a35dc4ed12e5) (w 0x122c4f646c38a8e 0x19fe2a4867e8d9f 0x26aa0e2c1c50a5d 0x151c25946d18a86)))) (q (q (q (w 0x1282259c4c30992 0xf72250c0590696 0x1b6619b83d3016a 0x2b44304828105b5) (w 0x13d429789a903ba 0x21da2e1c5db0b86 0x2c25b46db881a 0x1b7645c831a896f)) (q (w 0x3da27dc1b709f5 0x25241878311058e 0x147c0f4883881ef 0xb1e2a184ff0a76) (w 0x154228fc7f51525 0x70c5664551815a 0xb43a241c384c6 0x13bc1a68ac884c7))) (q (q (w 0xfbc5088aea8dbf 0x227422183dd071e 0x13bc19b83d3016e 0x10d436f833b0bf2) (w 0xe840f4825e871f 0x24b21d0c4ef0302 0xf4c2748269016e 0x1b96111843509de)) (q (w 0x734373c0b70485 0x6040d88157088a 0x1c563728223086a 0x1c54111809904b5) (w 0x734121471d89de 0x3a0e6c157088a 0x24ba222c4930a02 0x27c274844508fa)))))) (q (q (q (q (q (w 0x7340d884af0742 0x18fc22e83ad0e3a 0x13bc00586e50e2a 0xcaa005c223086a) (w 0xcb40ad8447112a 0x10d422e845b030a 0x26a20c2c4ef0016 0x121c1c787430f6e)) (q (w 0xcdc51680210886 0x126c25186df0676 0x2e0058435030a 0x2c7c438815710d5) (w 0x73605b8238830b 0x1a6211cc3370d9d 0x16f4449438f88da 0xe8631587930c6a))) (q (q (w 0x167c1d6cbc30aa5 0x92c591824c888b 0x1e240ee89a888fb 0xe362a3838c8927) (w 0x12b20edc29903b5 0x150c4a844ad817a 0x18fe1e886da8a03 0x1b520c2c2e90309)) (q (w 0x150c18246cf8a92 0xdee2a4837a860b 0xd520d6c4ed0359 0x29c60a435588e2) (w 0xdfe1bf85fc8dab 0x7d60fa81a309b5 0x1d8a26dc93b0b85 0x22fa2e1c76d08ce)))) (q (q (q (w 0x1541718b1f0fd2 0x3640f2405582f6 0xc7a06cc5091172 0xcd434341e588de) (w 0xcd6235876c863f 0x29e2287c2f70a1d 0x27022fec6850b66 0x11b437746878502)) (q (w 0x6f442146db8ec6 0x18d42b282870e52 0x1b3236fc62d0f36 0x95a2c2c5850fc2) (w 0xa243d846cd963e 0x1c561cb89a88dcb 0x6c236fc6df09e1 0x2fe440c871d94b6))) (q (q (w 0x1cd613e87328e4f 0x1c7627282290e39 0x1c9e12c82290e4d 0x34c07881c3023d) (w 0x1fa40cb47379152 0x1a9239cc15113fa 0x18342ea474588a6 0x67a3a4c5730afa)) (q (w 0x106c29d475382a6 0x2f640c3475b8a0a 0x13cc3bf445788ae 0x2c1ab871915a6) (w 0x8e4516805b02ba 0x1bbc235876d0db6 0x1ff442b89e686af 0x1e3a279c341066e))))) (q (q (q (q (w 0x1af420686a10156 0x13cc382815d0046 0xd041a48aeb07a2 0x113c1ab875706be) (w 0x28b419b8239063e 0xf24235876d0db6 0x2b4a1abc6830dde 0xd5c3308051176e)) (q (w 0x1bbc235876d0d06 0x2d54431444f8db6 0x14241e88a0289e7 0x28440d88aeb0452) (w 0x8e421a84ef12ba 0x13cc3bf475d863e 0x1a0c1ab8661089e 0x11ac3b6875d0e32))) (q (q (w 0x1af21abc6db0dde 0xe4424c444f881a 0x87c4cf4499839e 0x2594328421f84e6) (w 0x2b12279c96b0c12 0x1b6e14081f30f76 0x1d760d587e10925 0x17242e787d10ba9)) (q (w 0x1de60a58a5e8ebf 0x7123c0c1bf0e51 0x13c4381478389ea 0x176c30f87828f1f) (w 0x18cc3d687d11286 0x1bdc380878f0c56 0xffc1fc84f5089a 0x1c0c4dc813d0e0a)))) (q (q (q (w 0x26f230fc6fb0e0e 0xae451e88f5008a 0x8ac4688b270dea 0x2e343bc86290cda) (w 0x187c381882908be 0x117e3818b9102f6 0x18a60d8885914dd 0x12bc1a088cb0472)) (q (w 0x1bf421a861f15a6 0x13c4315879308be 0x226c064445f8e06 0xc9a30fc33707ee) (w 0xe0428846f5802a 0x1bd21c0c3ff084e 0x19b4213c3e50fb2 0x1e4c21583ff07f2))) (q (q (w 0x13c431a862b0afa 0x1c1422f86ff0e02 0x1c0c2b18703005a 0x85c1e488de88bf) (w 0x2a4438e82588ac7 0x1bf602e87528deb 0x155a22fc45f0df5 0x2ae42ee45578582)) (q (w 0x1c0c4dc86fa8dff 0xe843ec80028e03 0x100c51e80c9002a 0x18ac2be87930e02) (w 0x1bdc33684f10c6a 0xb4382845f0de6 0x62222fc6fb0e06 0xf3437f466d806a)))))))) (q (q (q (q (q (q (q (w 0x19fc45d89968de7 0x240a33fc213053a 0x1b0422f46f78fe2 0x1bfe438845e8df7) (w 0x1c2a380c29d08bd 0x67c01a85f9016e 0x27f43f484ad0e72 0x253a256c02d02a2)) (q (w 0x1c0e43885450ff6 0x1c0c534817704d5 0x12b42e182131016 0x2dc4a7426b805a) (w 0x236c1ed8244895b 0x23641ec832487b7 0x9940504325853a 0x20840d885e507a2))) (q (q (w 0x46403a807300de 0x18fc13481b08143 0x1d408a80731042 0x179208ac06500c6) (w 0x7aa132c89f0186 0x22e4147820d156a 0x8363c98a7f0e46 0x9a640f84f10ec1)) (q (w 0x26a441081350ec9 0x2082147c49b0762 0x1c0e09a863f883a 0x13c4147820d0c55) (w 0x1c0c3b2802d0ec6 0x1c3c134864d0ec2 0x28408a811f04ca 0x494031806101de)))) (q (q (q (w 0x267a050c06501ce 0x9b4073ca070f4e 0x2bdc38787650e46 0x28415c82e505ea) (w 0x2241da40a180c6 0x3be404870e8113 0x46c45982650eca 0x103407487631042)) (q (w 0x7b44a940e9882a 0xed208ac9a50e96 0x1d9425881eb0116 0xfc01e870f022a) (w 0x1794006810d04ca 0x49403980e908e6 0x35c03280610142 0xde01b80888117))) (q (q (w 0xdc02183a30125 0x4840f181e903c2 0x179406b800d0116 0x494074847301ea) (w 0x1cc050806100ca 0x99408a870e806f 0x4940f081df083e 0x2263b2807300c2)) (q (w 0x7aa045c40d114d 0x43c20f8087006a 0x3ba06bc0730222 0x21e0438035115e) (w 0x1d8c04380890125 0x1cc06b80f5082a 0xe941d887030eca 0x494050808b1042))))) (q (q (q (q (w 0x1d8a043c03700ca 0x11cc38784151012 0x1d9404385e5113e 0x19409280370e06) (w 0x47a01bc0a100c2 0x3ba043caf7083a 0x994077408985ea 0x21c3b280890232)) (q (w 0x35407a84150ec6 0x18403180370362 0x284045882100ea 0xc6a01bc065024a) (w 0x2840928087842e 0xdc39182e50113 0x224391403780c6 0x9943b2870f0a42))) (q (q (w 0x49408f81190e06 0x2ec22f80e500ca 0xdc05a85e500de 0x14843b2406180c2) (w 0xbd457b87230e1e 0x2ec22f806105ca 0x1eba01bc063006e 0x4d441040618572)) (q (w 0x1843b2841300cb 0x9b414b83f70ec6 0x1cc05a80f101e6 0x34c01b812500ea) (w 0xe1c1d2882080c3 0x3cc0e183ed0122 0x18408d80b501e2 0x1860698037024a)))) (q (q (q (w 0x117a037c2ef1171 0x15cc15287950f52 0x39c3b280cd15ee 0x234022806f0e46) (w 0x19e439b870f04da 0x44c08b80c10d26 0xdc09282b900c2 0x1be1f6863e80c3)) (q (w 0x1bc08f807500c9 0x1963b28413024a 0x192037c26d01ce 0x1c3c079806f058a) (w 0xdc09280c10132 0x2082032c06101a6 0x1d408e83ed0826 0x1be09280d30232))) (q (q (w 0x19403780b501e5 0x1840698037024a 0xfb41c3882080cb 0x24404c83a501e6) (w 0x1cc100811f0232 0x49403287231172 0x18603080d3006e 0x34c03080b501e1)) (q (w 0x117a01bc037024a 0x8840b340618cd2 0x1be22983e480cb 0x1b82039c1e30311) (w 0x133442440898b72 0x5ac24a408d93a6 0x2862c186a88123 0x16ba069c9e30e71)))))) (q (q (q (q (q (w 0x35e37282890806 0xe540158427131d 0x27cc1f2842d1426 0x18cc3e8862b0f26) (w 0x18d42be8015019a 0x13c440080d68057 0x39610e84d281af 0x117a074c20f0921)) (q (w 0x1bcc1f040ef9262 0x124c4d483e50702 0x3ce27a862e81e3 0x1bda086c97708bd) (w 0x43e2a4852b053a 0x8da088c9430c11 0xa1c3948113837a 0x265c45c88d4822b))) (q (q (w 0x2c3a08bc1270406 0x49c48c40d381a6 0xdd404741198536 0xa6c08c8203132e) (w 0x245c34d408f85d6 0x1a2a047c00b011e 0x25dc4dc8403071e 0x304548411b88be)) (q (w 0x1cfc4cd80110a8a 0x88c109850b0232 0x44047811a8023 0x4622f89b90806) (w 0x13641e980c50605 0x27240b98646811f 0x21c404785a506b6 0x266c43e823f0482)))) (q (q (q (w 0x582047c4030446 0x139c01986bd0c8e 0x2c7c438817f04aa 0x88c43e823f0482) (w 0x306401540c5800a 0x164597411989e2 0x31405181188237 0x444bb869d011e)) (q (w 0x117c4dc83f70806 0x9ac1ab40118a52 0x4622f8011011f 0x1565f780551809) (w 0x117c00580d317d9 0x46008845f00aa 0x2a140b0859b0d79 0x2643fd824104da))) (q (q (w 0x1b3401e8627013e 0xb845c440558446 0x88c27a80550e7e 0x91404c862680ab) (w 0x20ac0a482f900b2 0x234a04fc299041e 0x6145c440c58446 0x88c313803d04ae)) (q (w 0xa6404f80c511fe 0x1af202ac22300aa 0x34c5fe409f87ee 0x154277845f17d6) (w 0x2a445f5405588be 0x31614c887106c2 0x1fec313811b17d5 0x76c56540d389de))))) (q (q (q (q (w 0x1e1c0c28b890446 0x31447f80c501a6 0x88c008875700aa 0x239c408401188be) (w 0x131a02ac31d073e 0x12ac062c12d0792 0x15414d88710632 0x21342e288d10212)) (q (w 0xbb42a386c11262 0x312069c2230eb2 0x1b04498884d0212 0xa344cb829b0a8e) (w 0x5cc5f9887103ce 0x88c4388b1f11da 0x100c4f040c58532 0x314468877f0d46))) (q (q (w 0x34c111826d0536 0x314010886a818b 0x171402a88d081a7 0x31406982ed0a8e) (w 0x4622f82230022 0x58409683c90fad 0x23fc367896301da 0x2c4192867f021e)) (q (w 0x1524295829d126a 0x4622f82230022 0x1da202aca130811 0x16fc16d40c587fe) (w 0x175c21540d38b32 0x466257862881db 0x111208dc4cf1389 0xa042d1411d8fb2)))) (q (q (q (w 0x46e08d8230823f 0x48620189df1501 0x2b8a0b3c2e911d9 0x7741aa417f85d6) (w 0x28643f08788830b 0x6f611386e68313 0x28ea0efc8790d59 0xaec10f41e184fa)) (q (w 0x92c032824e83cf 0xb140464065941a 0x2ee05d845e8403 0x27c20c8c00d0321) (w 0x2b7c064420d87f6 0x87e4b7842a843b 0xada110c22d08f5 0x144a125c0ab0512))) (q (q (w 0x155a127c287166a 0xa6c22f42658576 0x4ac10b8a4684d3 0xa362d2845e84d7) (w 0x13c2147c02d0dd9 0x18ac3c987d90056 0x1bb4374802b89e2 0xa3e14786ef0cd6)) (q (w 0x117a14dc41d177d 0xa3c371429d91fe 0x1e2409984da851f 0xa9624d88668267) (w 0x12a15bc7811541 0xc44268821b03aa 0x8c455483f91432 0x204c2af87930b9e))))))) (q (q (q (q (q (q (w 0x9f42ba85730af6 0x12c1ff855e8097 0x89c22f404b8aea 0x13dc1fc8840844f) (w 0x12041dd879c85b7 0xba6016877485c3 0xc444e281b515f5 0x117a0dfc279037e)) (q (w 0x8f422f41498292 0x906120845e847b 0x117a11fc23f08bd 0x90c22f42998532) (w 0x916122845e8487 0x117a05fc22d017d 0x2f422f40b7816e 0x53e0a7845e817b))) (q (q (w 0x117a111c22308bd 0xa4c22f4225844a 0x5460a8845e8527 0x117a0abc15708bd) (w 0x8b40ae415b82b6 0x58e116816282bb 0x117a158c22d0561 0xaa422f423b8476)) (q (w 0xa9e153845e8553 0x117a181c86b08bd 0x21f422f4319909a 0xd86311845e86af) (w 0x117a1bac83d08bd 0x237422f439f91b6 0x6be11681ae8747 0x117a058c0b108bd)))) (q (q (q (w 0x1f0c22f43a592be 0x11ee4d7845e883f 0x117a248c22d1441 0x298c22f4495908a) (w 0x134e497845e8963 0x117a26dc6d708bd 0x23ac22f4521952a 0x1516477845e8a57)) (q (w 0x117a2abcaf508bd 0x195c22f4583903a 0x1696439845e8b37 0x117a059c0b308bd) (w 0xcec22f44418882 0x16be487845e8677 0x72a0edc1db08bd 0x41422f41cb845a))) (q (q (w 0x16e63ef845e820b 0x1ef209ec22d0279 0x8b413345d7845a 0x17961168b7e84cf) (w 0x117a311c7fb08bd 0x2c22f45c58b8a 0x79611681e48017 0x12da0e6c1cd08bd)) (q (w 0xc9422f422d845a 0x23e047845e864b 0x117a1edc3db08bd 0x2a422f41bd837a) (w 0x12b6256845e8153 0x90a087c10f08bd 0xa4c121445f84da 0xe8c2234293844a))))) (q (q (q (q (w 0x47e139811e8747 0x8cc0b680170dd5 0x8642de8565049a 0xfb41c3863682db) (w 0x25b43a48bc0870f 0xfec13f80e30f9a 0x15dc08e40e38802 0x4762e485cd0f26)) (q (w 0x47418681071541 0x10041fd85db0bbe 0x154c3698c1887f7 0xafc550859d1786) (w 0xc3408381ab0b3e 0xfee1fd875f0e92 0x18342b88a1312d5 0x15cc2be87490f5a))) (q (q (w 0x3062200c1ab020e 0x4dc3b54447814a 0x9b418682b908d2 0xfdc52a87c10ec2) (w 0x1df44ca877b0856 0x11142be84010c1a 0x111c3a08771023a 0x10062668a80823b)) (q (w 0x1e4c59d88b10d6d 0x1e6c08d44b78f5a 0x284c2ef411b9026 0xe14242459f8aa6) (w 0x121613e8515138a 0xc7228ac1510895 0x131a101c5470406 0x133c289462f8a8e)))) (q (q (q (w 0xa24201855e8c7f 0x106624b84188abf 0x125e5528a0f0c81 0x1bd22afc55f1455) (w 0x2bb458f86fd0bae 0x128232bc213066e 0x644248832f077e 0x1c42250c33707a6)) (q (w 0x2ec227451d8a3a 0x171c051809e889f 0xcdc13e833f013f 0x27e04f8236867f) (w 0x77e2f381df0d21 0x106620a840b0831 0x171e1e983d10321 0x189c40281790e19))) (q (q (w 0x191c0cf86fd0276 0x179e15787210426 0x2ac35e840d0d2d 0x179c334c6770146) (w 0x13c42c6835d066e 0x171c3b9802d0eae 0x67a335c3c3077e 0x19ac0a88515097a)) (q (w 0x218a25ec35d066e 0x19ae27886350afa 0x1962227c44f0d2d 0x19dc37183c90cd6) (w 0x2d435e46598ee6 0x4ec0cf466b881a 0xabc39082130d52 0x159433b83370cd2)))))) (q (q (q (q (q (w 0x11fc0af467f8c6a 0x54428a80b7037a 0x13c4316879b0cfe 0xd740168757066e) (w 0x196425e866b0d2e 0xefc2e387730b1a 0x1642f3415f8786 0x19ac35e80b90c4e)) (q (w 0x1d5c2788669081a 0x144a0dec337005a 0x1aa4267813b139a 0x6f434b82890dca) (w 0x18d431685650f36 0x1d5c33b833709e2 0x7b43e441bd805a 0x160c0208721033a))) (q (q (w 0x2dc313805906be 0x10619b86bd0a42 0xfdc1ec845f0a2d 0x18b42e8879b0082) (w 0x1d5c0af84f10c6a 0xcdc28a847f005a 0x6f40a8883509ca 0x166a020c1bd089e)) (q (w 0x2f3a0dec3370176 0x2dc1b8835d80b2 0x6f41b586bd0a42 0xcdc0a88b510b1a) (w 0x6f6020802d02be 0xdae33b80490d2d 0xdac05c80b506e1 0xdae19b815f06ba)))) (q (q (q (w 0x113e39082130c5d 0x13c4316879b15f2 0xfdc24b87590952 0x163423f836b0d7a) (w 0x57c19b8b510896 0x6f4020802d0eae 0x1e6c19f844e86d7 0x13c431a862d0aca)) (q (w 0xb43ab815f0952 0x113e1b5813b037a 0x125c23f8b730985 0x84c05a86bd07ee) (w 0x1eb435487210d2e 0x15943cd833f0f26 0x13c431a862d0c56 0x6f401687570eb2))) (q (q (w 0xd741b8813b0cee 0xdac0a9833702be 0x151c33a433f889e 0x159404f444f8426) (w 0x9f427886350c5a 0x1e4c3d686a488bf 0x126c278862b097b 0x84c22784c30eb2)) (q (w 0x1634244845f0e42 0x6f41b5813b067e 0xb43ab815f0082 0x26cc25081508083) (w 0x138c1e8883511e2 0x28445f540418082 0xf4c1e888f10322 0x6f602084d909c6))))) (q (q (q (q (w 0xd7c19fc34917d1 0xcdc245815d003a 0xd2602086e302be 0xcdc1a489ed17d5) (w 0xc7c5f443498082 0x2faa1b5c0410dc6 0x1b0c3ac444f8082 0xfdc1f683ef092e)) (q (w 0x11fc0ae80230d7a 0x163422789ed0472 0x117c390834906d6 0xb43ab83370276) (w 0x220a0dec1bd0082 0x2fa21a4c75b096a 0x10437181bd145a 0xd4019825e837b))) (q (q (w 0x1ec0d8403586be 0x12a420e83b51146 0x1414478858c80f7 0xfc1c5436b89ba) (w 0xcfc346835e807f 0x104371815f066e 0x89c274433f8cee 0x2b4c19d85c7065a)) (q (w 0x2fac21a831f0842 0x6f4020833f06d6 0x122c0ab844a867f 0xcfc2758bea82af) (w 0x187c24b433f8082 0x135c26c844308fe 0x13c431a857d066e 0xb43ab833f0eb2)))) (q (q (q (w 0x60c5a0436b8cee 0x142405b81b10c4e 0x125c1fb81050d7a 0xcec23f858d0b8e) (w 0x28b418f89ed1422 0x1d641b58beb086a 0x1040de8157067e 0x10619b802d0eae)) (q (w 0x1a9455c84530bb9 0x1eb440183e51276 0xb541ff83f90f26 0x13c433184970c56) (w 0x416020847f141a 0xf9435284530ed9 0x1e4c3d681bb1006 0x121c08284f10c56))) (q (q (w 0xf943a2854c820b 0x60e3d687931006 0xb434181bd815a 0xc7e278862b0316) (w 0xf3423c83810265 0x248431281bd0cf6 0xc7c27a86df0f16 0x1f4435e822f07ee)) (q (w 0x28c2b2879b0f5a 0x18d4316862b0c66 0x145410c84f1100a 0x27b40208a0d0316) (w 0x4ec221843109c6 0x4ce19b81050896 0x2f343528169068d 0x200c3e8838107ca))))))))) (q (q (q (q (q (q (q (q (w 0x18cc3cd87930f5a 0x13d4278862d0c56 0xa3c23587670eda 0x4144f68133005a) (w 0xd7a082c041066e 0x18ac3c98045154e 0x2bc425a85408267 0x1bc4353829b15ee)) (q (w 0x13c40998a3c82d3 0x4ce0af833717da 0x842788ab712ad 0x4ce0828133145a) (w 0x295425f83b10831 0x121c36887f30a86 0x135c2e0429b866e 0xcfe51e8666863f))) (q (q (w 0x200c1f284510e49 0xd1e5058793074e 0x151c1af8045067e 0xc7c29c841d00fa) (w 0xd7421a84dd09ae 0x12a419b815f0266 0x2bb4173834686d7 0x11419f83370266)) (q (w 0xcdc0998aed15ee 0x66425d8b10867f 0xdac039833f06be 0x4cc123815f06ba) (w 0x112c21a84dd09ae 0xfdc4ee4073866e 0x1641bb433f8146 0x27741a080b906be)))) (q (q (q (w 0x1e4c206866b07ca 0x13c40e3862b0cca 0x4cc0af83370d06 0x71e02084e3005a) (w 0x71c4dc833f1265 0x2d440398c09066e 0x30b44ee40738082 0x201427880a30c66)) (q (w 0x104039813b02a2 0x1442039c133066e 0x84225847f13a2 0x1e4c316879b066e) (w 0x4143bf84f10c56 0xa1c0b641c7805a 0x2ec0658a3b138e 0x100c4ee86a30146))) (q (q (w 0x15943cd81c707ee 0x11fc31a862d0afa 0x1dbc342844b09e2 0x1cc010877f0eee) (w 0x10419b8439086a 0xb4099818b020a 0x4161e884a080e7 0x28c3e889910d79)) (q (w 0x10427888050c66 0x20d40a881050276 0x1cc47881331366 0x147c158888680e7) (w 0x10341f683f10d76 0x1e7a099c2f70a0a 0x5b627a87c7054a 0x71e1fb89b90081))))) (q (q (q (q (w 0x1a3a152c533108d 0x18cc3e880bb132a 0xac6016871909e2 0x171c0a88a110a39) (w 0x1af441a88f109b2 0x71c19b82b113ba 0xd7a158c04100e6 0x23c4082801d0e76)) (q (w 0xcdc4ee86bd106a 0x18ac3c981c702be 0x24ca158c2b109e2 0x19bc158833f8146) (w 0x142c0ef407380e6 0x48a0efc0fd0696 0x1f41d780c10136 0x20a40ef834f065a))) (q (q (w 0x1954454409b85fe 0x1f34196807d075e 0xd240b4803f1812 0x20d422584dd09ca) (w 0x15f404d815d145a 0x35c2788635055e 0x28c0e38041066e 0x3f4276852907aa)) (q (w 0x20d204dc07305fe 0xbfc0ae812397f2 0x57c14d807316ba 0x2d7417f84ed0e4e) (w 0x26c0af829b00e6 0x18741c6800c8137 0xabc44f81350ce2 0x1a0c2af84f10cca)))) (q (q (q (w 0x1cc02083370136 0x26e0af829b0146 0x29e42af81350cc9 0x11421741698d06) (w 0x1ec0b4833706be 0xa6c03984ed0136 0x1ee02080a302be 0x106c1fa80db0a3d)) (q (w 0x264148409b8a0a 0xbfc03d88f117f2 0x12a418f407b80e6 0xd7c00480db80fa) (w 0x6c5168b51106a 0x26c03d80050046 0xf540e3815f066e 0x132203dc07305fe))) (q (q (w 0x13940e087d5054a 0x8e424584430896 0x57c19b81a915da 0x1ec04dc07309da) (w 0xd601f803480f7 0x1640f5803b06bd 0x57425581ff02e6 0x139411488350362)) (q (w 0x13b40af8337006a 0xee039809b05ee 0xbdc276872702b9 0xec29680730136) (w 0x36c1a7403f80f6 0x14b401f812281b7 0x26c17b807b0076 0x36c1af403b80e6)))))) (q (q (q (q (q (w 0x14011801b106a 0xbdc0af83370076 0x46201dc0730136 0x1cc04d803b086a) (w 0x10bc30e403b87aa 0x1a0c4ea8664807f 0x1e4c44b823280f7 0x13c431a862b0aca)) (q (w 0x10bc03d409b8682 0x2d404d835f008a 0x121c09d80a302be 0x110c020803b0042) (w 0xfa03dc835066e 0x1ec196835f008a 0x8c19b80a302be 0x26c1af403f906a))) (q (q (w 0x122c0ae803f00b2 0x20d4221813b0046 0xfe051815f066e 0x18ac2b287930d89) (w 0x4ec05184f10c6a 0xcc415c803480f7 0x19943d680b50a5e 0x28c278855f0c56)) (q (w 0x57c27a84e509ae 0x2b5c341803f00e6 0x1a14020833700f6 0x157c332409b8076) (w 0x104341809b0172 0xcdc03d8ad70146 0x45406289a88137 0x271c351869b092e)))) (q (q (q (w 0x1e6c31a856501ae 0x13c431587ad0c5a 0x15c413d859e81b7 0x36c3ba876d0d42) (w 0xd041a788070726 0x4c00d80b906be 0x18ac3c980a3000a 0x46627886330fa2)) (q (w 0x1754509860b0859 0x18cc3e88571085e 0x13c431587930fb2 0xd415c882c8247) (w 0x48c35080b50662 0x1dd43bf876d04f6 0x1e4c27284d70146 0x48e278862b0f5a))) (q (q (w 0xae458f87890e5d 0xcc405a80da82d3 0x48c1578169006a 0x13c431587ad0232) (w 0x11fc2458a0d0136 0x10d403d8ad70896 0xec01f84d709ca 0x1040af83370146)) (q (w 0xd044fb403b80e6 0xf2c082801d06be 0x277435e883511e2 0x71c0af83370076) (w 0x1a8407183fa8077 0x1dd4377872d0cc2 0x126c4fa821f0d06 0x1a409783b500e2))))) (q (q (q (q (w 0x8421180570062 0xae417b82f506be 0xcbc01a834b141a 0x13641e985c7090e) (w 0x20d422188f10676 0x277435e89e7092a 0x55c0e3804102be 0xec1118011066e)) (q (w 0x275c1af403180e6 0xbd4061842f008a 0x28c19b815702be 0xfe01d803100e6) (w 0x1dfc27682f70069 0x1cb401f86b9119a 0x55c0af8683095a 0xec1118011066e))) (q (q (w 0x8201fc03100e6 0x1a615c82f70f12 0x124c23c828109e5 0xffc34e869b0d22) (w 0x125c39483f90806 0x110c010847f09ea 0x18b43cd84d709da 0x1c6278862b0f5a)) (q (w 0x1c401a89330399 0x13c431587ad00d2 0x88c19b815702be 0xc405d80a30016) (w 0xec0088041141a 0x1a6098803f00e6 0x1f443c489950d45 0x13c431586330f5a)))) (q (q (q (w 0xcc401a82b905ee 0xfc0348b59106a 0x2ec05b80bd0262 0xec0ab82230062) (w 0xcdc0af804100e6 0xee331877c8063 0x1a7c2ba840306c9 0x28c05d826d0192)) (q (w 0x112c23f83a307b6 0xcdc01887550d02 0x1064d38642807f 0x2f6a034c4f50f3d) (w 0x18341a080718afa 0x100c039c42b0a9e 0x17dc1a5807080f7 0x23c41f087430322))) (q (q (w 0x27744f383cb07a6 0x2ec03983f70d7a 0xcdc0ad807b0d3e 0xc43408755007e) (w 0x15f4306885e80e3 0x1c41e4865f10c6 0x1d5401f81510dda 0x1a7a01fc0310d02)) (q (w 0xfdc20186bd0176 0xf0c1df85c7007e 0xfe018875500e2 0x1c635e823b0a49) (w 0x1ee28d8bb306e9 0x167415f8ad10619 0xa54083811d0356 0x17443d6807b11ae))))))) (q (q (q (q (q (q (w 0x1df4215860d0c06 0x10541df869f0536 0x1bb403883f70f56 0x110c28a84dd09c6) (w 0xfc3bd848715ae 0x1d543b88681066e 0x2b0c14a403f8062 0x15945ba80ab11ae)) (q (w 0x1374055842b0c1a 0x1054221813b0d3e 0x1a0419b848715ae 0xfdc01f80310eaa) (w 0x11fc0208af880e3 0x14e41f68b4c8083 0x1ee173854712e6 0x1cac03d80690ef9))) (q (q (w 0x137423f848b0082 0x2d645a888350896 0x1dec1fb8755066e 0x10601f803100e2) (w 0x1e4c13d86d5167d 0x7741aa85a102ba 0x9dc14382130c06 0x5b421588490f8e)) (q (w 0x4ec3b88741131a 0x18dc1c9898309ea 0x1a40e0816c80d3 0x1a7c20684131306) (w 0xfdc3be84f510aa 0xae4125871680f7 0x103429d8adb0d3e 0x135c26e8983070e)))) (q (q (q (w 0x70422184c90b66 0x1ec2a383370916 0xfc038877b0082 0x26e01886810eaa) (w 0x4cc34f83b30e2d 0x1ca061c77b081a 0x1ec04d80c31306 0xfc3aa8681066e)) (q (w 0xc4038877b07ee 0x9f407640738082 0x4ec039872b00f7 0xfdc038877b0082) (w 0x10601f80310eaa 0x10b456383b90c31 0x16c42b287d10c8a 0xc42038c1a108ee))) (q (q (w 0x1f442e5842d03ea 0x372039c5b11026 0x2b42ad83e1008e 0x1cc117823709a2) (w 0x1ce36a827d06d2 0x159445689c10995 0x10b430685d10afa 0x9f403880730772)) (q (w 0x23c42e340718daa 0x10419b86bd13ba 0x26e051897880e7 0x144d980071049) (w 0x23c45088923020a 0x277403984d907a6 0x1c432f809b0d7a 0x10e403d83f907fe))))) (q (q (q (q (w 0x1043b88741066e 0xfc13e87550d02 0x16c2038c0310e56 0x1cc05182371466) (w 0x1cac13e83b7077e 0x1ee01f80310eaa 0x1af41af87930e75 0x210c05180450b56)) (q (w 0xcdc38b87b30bc6 0xfc13e86810082 0x26e03d80310e56 0x27c26784e30559) (w 0xcdc409879b045e 0x265434f409f807e 0xc440f680710187 0x26c04f85cb0c0a))) (q (q (w 0x1cac01f827d00f6 0x2fe2038c0310eaa 0x1c5c25b830d0572 0xb5c3c280230b96) (w 0x13744ee85ab1026 0x110c13a876b0efa 0x1dec243822114aa 0x1a0419b872b00e2)) (q (w 0x4ec020803f0062 0x1ee2a48adc80e3 0x175c050836f0ef9 0xc7419180eb0d3e) (w 0x17b438b409b963e 0x41435e80a30136 0x4ec3aa86810cea 0xc4020807b0ef6)))) (q (q (q (w 0x54c19b8aed007e 0x292a04dc0710426 0x27e0c587430d8e 0x49c10989110db9) (w 0x198c1ac82b90d6e 0x1d0c363809f0e2e 0x13d442a869f0db2 0x84c04d85470efa)) (q (w 0xfc3aa818b02a6 0x104038807b0ef6 0x32204dc031066e 0xbb43be8789123a) (w 0x16dc2e9409f8572 0xae404f87170432 0x1df41ac86b6813f 0xc6c2a38717024e))) (q (q (w 0x6a42f2831d108e 0x110c27284d70382 0x8e43b5809f0916 0x124435e80a302ba) (w 0x1ec3bd809b0dda 0x4ec03883370082 0x2860188681007e 0x61c3d9825f0e2d)) (q (w 0x1a7c11685d70512 0x135c272809f0142 0x122c051876b0886 0x57435e81a90472) (w 0x1dec09d86810922 0xcdc020807100f6 0xc404d86ed007e 0x15f436a83ac813f)))))) (q (q (q (q (q (w 0xfe41ff85f70bbe 0x25cc3be806907be 0x28441af834100fa 0xf444788393077e) (w 0x277403984d90796 0x8c0ac801d0d7a 0x1bb404f80050026 0x1c403d877b0136)) (q (w 0x1d0434083370276 0xfc01887550ee2 0x304c4cc40058082 0xd400ec3b70792) (w 0x115a01ac0910e2e 0xb9c29c8ad50956 0x1ecc3be87170a8e 0x1a7c2018289131a))) (q (q (w 0x1a605180b50132 0xd7c3be85471621 0x100c144801b131a 0x6e34f822d017e) (w 0x1d0c01a80911731 0x1dac034801b0172 0x1a0400e86ed0146 0x1dec5168b590eaa)) (q (w 0x122c27284dd15ae 0x20d44ee80a30896 0xfc0208337000a 0x32200dc0310dda) (w 0x76395827d0096 0x1dc43a086810036 0x28b43b5803f0eaa 0x28c0188ad70ef6)))) (q (q (q (w 0xcdc002883513ba 0x74340401b8082 0xfc3aa87710e82 0x2b5c3bd8a2d0ed6) (w 0x20d44ee80a30062 0x760208337000a 0x95c37e86d9169d 0xfc0188b1f0cae)) (q (w 0x20d44ee84e516b2 0x14225848b0082 0xd600d8213066e 0x66406481650acd) (w 0x1a7c36c80b90d8e 0x1c5c10c87b30512 0x1a0400e8213006a 0xc456b877b007e))) (q (q (w 0x1441a89dd0146 0x6c0c58041066e 0x3245e18284800b 0x765e684268037) (w 0xd627f85351679 0xc34316879b056d 0xfe27886350ba2 0xf92020cbcd0bb9)) (q (w 0x2514088404b872a 0x1d1c1ff83f90372 0x9f442989c50616 0x1eb431a85d109ea) (w 0x13c431987d10c56 0x1c60fa80f680d3 0xc42039c0790085 0xb041bc40798102))))) (q (q (q (q (w 0x423e87a90b1e 0xb343d440018432 0xc60188c0480f7 0x1e4c38a849d0739) (w 0xb4340407d8f5a 0x26e11181da8123 0xedc0bd81cb0991 0x193c3e8842d180a)) (q (w 0xb8c3f4809b0f12 0x1a0c15c8677163e 0x2fbc17686850122 0x724349409b8d02) (w 0x276436589410cca 0x440bd8677102e 0x1a045f78c0505f2 0xc5418b86830d0a))) (q (q (w 0x2c7c15c809b0626 0x26e002809105da 0x2ab204fc44d0061 0x9b41cf40a18572) (w 0x2fbc39982530292 0xae401887350016 0x1a1417b809b0ce2 0xf6429140318142)) (q (w 0x47c492895a8137 0x20fc2ed8369007e 0x18d42e884f51562 0x18cc3e8862b0f5a) (w 0x67c147403f89e2 0x2fe13482448143 0x169206dc5490649 0x3765d784b113ca)))) (q (q (q (w 0xa3a071c19b051d 0xd0453840eb8c8e 0x200c1f2816501ef 0x151c1738320820b) (w 0x250c41f896a820f 0xddc01686368223 0x4662fc836d06e2 0x792091c00f0321)) (q (w 0x4a42b1412f88ea 0x4ce1e3826a8263 0x1b320a8c2f10405 0x11bc30a41578446) (w 0x56e23885dc82b3 0x46a073c2c501cd 0x13d4185411b84fa 0x1f61a1807c82bb))) (q (q (w 0xa3a0afc207051d 0x82c14741698412 0x52e0a5828e82db 0xa3a0a4c149051d) (w 0x84c147419183f6 0x66e10a828e8333 0xa3a0cfc1ff051d 0x17c14741a183fa)) (q (w 0x16602c828e80bf 0xa3a0a7c14f051d 0x5d4147417382e6 0x5de0bb828e82eb) (w 0xa3a0bec17d051d 0x534147417b82f6 0x54e0a9828e829b 0xa3a02ec05d051d)))))))) (q (q (q (q (q (q (w 0x5e414741938326 0x65e0cb828e82f3 0xa3a0cac195051d 0x62c0c3419d833a) (w 0x5860c58160830f 0x62e47a84fb0619 0xc020d4c17b08c1 0x6e629e84f1099e)) (q (w 0x116a0d4c4ef0351 0x17fc19884a3065a 0x71e0bd82548383 0x30720e5c1990645) (w 0x178401541db8d0e 0x1d0c31381190c3a 0x17fc27581c08233 0x3c627a80f08383))) (q (q (w 0x1a6435880370cb5 0x7760cc80a0806f 0x140efc46d0ec5 0x32c00b823283cb) (w 0x2e2c3bf4017815a 0x1a82065c34d14e2 0x32c31541eb940a 0x170c236817b09e2)) (q (w 0x1dfa065c0050ec6 0x2d7417b86b9119a 0x44396825b14d6 0x13bc08c81630456) (w 0x18e44ee845c83eb 0x1243bf86a10946 0xce45bc84ef1882 0x8e0a780230d06)))) (q (q (q (w 0x18d444f857d03d5 0x1dfc46684f10d72 0xd4c3ea41eb8e5a 0x3aa0fdc4a314e2) (w 0x5240fd81eb0d1a 0x8c08c81f50d06 0x143b1846d0b86 0x1d8c23681968047)) (q (w 0x9120fac023000a 0x70c17b809903d6 0x6642778a6b04b6 0x5b40cf81b10452) (w 0x17e402e80e28133 0x8c0fa86830132 0x143b1846d0b86 0x29ac0a58b1e8047))) (q (q (w 0x32c011409981c6 0x67c0d8402382f6 0x5ec0ce40cb82da 0x7ae0bd88d08297) (w 0x1a0a05fc0bb017d 0x5ec4f541f5805a 0x51a0fdc7ad0f26 0x86c23b82310032)) (q (w 0x7f62c4859904ee 0x2e605c80b50231 0x7fe1a6817d0849 0x54e21a81531129) (w 0x58c0d882290131 0x674071815f0322 0x5cc0d8409982f6 0x1c7c17b822904aa))))) (q (q (q (q (w 0x5b60b680a081c7 0x143a101c2771891 0x145fe420789da 0x180401e81868413) (w 0x6644cb820f040e 0xf6176831d02a2 0xa6437f817302ad 0x1640bc80ea82a3)) (q (w 0x61e25181fe82af 0x26a0ffc0050b85 0x1c04122823d09c2 0x81e0af81b08137) (w 0x3c00680090231 0xa9c0a483028013 0x2834161818a801b 0x51c2c58616801f))) (q (q (w 0x1d4004418b890a 0x1d9c00786b280eb 0x80c0ac811a801f 0x162c0a381b88237) (w 0x6fc4a482bd02b2 0x1744316879b0aca 0x11da0a3c4f10c6a 0x51c0d384f90316)) (q (w 0x7e4558811b015a 0xc340ea81fd0b4e 0x6fc31987d10e8e 0x1744316879b0aca) (w 0x46e13e84f10c6a 0x6520a3c14902d9 0x6520acc2510386 0x4b20b6c94d02ca)))) (q (q (q (w 0x131c00483c90836 0xacc2558a090712 0x151c2d986fb0dfe 0x6a20c5c2690e02) (w 0x7020cac1eb09ca 0x2520d4c05900ba 0x5a6092806302d2 0x5de0cf81770339)) (q (w 0x2bc50082650add 0x154a000c0010032 0x167200cc591164a 0x19603282cd05a6) (w 0x11b43a7800b0e99 0xbb4396400b88d6 0xa043a340af8e32 0x102c00441b983e6))) (q (q (w 0x55400081e0837f 0x15942de8671082e 0x55433240018c6a 0x70e0028b8e8383) (w 0x24a0eac17b14e1 0x1d60928a4900ea 0xf0400440938336 0x66c524807503fb)) (q (w 0x83e0b988f28417 0x84e43482ab0c11 0x40a105c1250415 0x24c32f4215856a) (w 0x962049c9830d7e 0x86e17a81b10452 0x2582110c005128d 0x83c18e422d8322)))))) (q (q (q (q (q (w 0x2c7c58c420f84aa 0x17c07587d702e6 0x22117c1990792 0x282119c413081a) (w 0x2f3211bc1970cda 0x6a404c42398f26 0x26629481eb0456 0x9b430689910f71)) (q (w 0x2ac06485ad0afa 0x1dec4f7869f0eaa 0x18a20f5c2190e56 0xa54107414d829a) (w 0x49c36e420f8332 0x36606c81b08477 0x1df440986f90305 0x3240f585750ae6))) (q (q (w 0x1c5c10c80ab0766 0x5c12789b68497 0x15cc2d585bd01ca 0x12f4328864b0c76) (w 0x13d433182cf1352 0x7442aa877d0936 0xc8445c829f15de 0x1c5c10c87710e82)) (q (w 0x1dec3b084330d02 0xa1c3a4860881cb 0x1ecc06489f30f42 0x198c16782d509ea) (w 0x16ec2fa827a83a3 0x93c2d089b70ab2 0x29c0c1863b0b56 0xb5427a8219015a)))) (q (q (q (w 0x1df40e88663059e 0x1c5c3b887410a8e 0x143b0876b0d02 0xea0c1c37b0ef6) (w 0x60c07282b905e6 0x1a7c1bd81270ef6 0x1c5c00287610496 0x1cac0cc876b0d02)) (q (w 0x1d543b58005128e 0x3961e489228077 0x1d843b8874103a1 0x60e38b8681000a) (w 0xf240458baf1171 0x2c1432f80930d7e 0x60c05180a70ab2 0x16ac00b824f0b42))) (q (q (w 0xb3c0dd863b0ae6 0x1df427a866305aa 0x1dc43a086310a8e 0xecc34f81270432) (w 0x1a0409e877b0e2e 0x197c13680868307 0x15cc2d588631076 0x1df433181bb0572)) (q (w 0x1d840c186310a8e 0xecc34f8005024e 0x1dec34087170432 0x1cac01d8755027a) (w 0x5cc02e80ea8077 0x83c4798b3b010f 0xe20c1c72b05d6 0xe4407188fd0182))))) (q (q (w 0x260c31b84b301d2 0x1df41c684ed0eb6 0x1dec0d78403131a 0x72c18e826d0306) (w 0x1a7c395819905d6 0x1df44ea877a8073 0x1a7c01c85470a92 0x46201cc03b0e56)) (w 0xe444f823b010e 0x1cac0ab819905d6 0x398076 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4203951827552459611094894648152875417888686104),(1,19949194611137382822494212),(2,229),(3,10604437637),(4,14631420108),(5,824225258705158185),(6,1139511322648936488),(7,792351144206987336039570792473),(8,106115153993780),(10,18790686725),(11,11364455386441161318405),(12,983018086707045130882353512452),(13,15090697696477517783065),(14,12618834012594026151961),(15,8117414157133615939717),(16,17047003262),(17,9298199445277173030952),(21,563016480989126681),(22,2072697),(24,860288142531305496),(26,9408979010907908071607),(27,8412377381734373883920),(28,69519101232941903076827176),(29,819742551409426485),(30,77380661402825824176406711),(31,2576175541247500678888233892323345),(32,846784538473863567665070096430),(36,66524010487833),(37,22951895119),(41,19948751844240868136501252),(42,7139715221655244070559828821950492),(44,9195020328),(46,9195003944),(47,9731907624),(48,9408969986661927780404),(50,980542206775998777279083962372),(51,4462640200925449885942090529144952),(52,7707630123941009700147670532235317),(53,1144019320927789214),(54,9961593115210722435078),(55,188023938277415),(56,435582200996393644221407934467470074003487),(57,62569216823395208158838919),(58,65894131807252909323853960),(60,11806281034482084618249),(61,1396148323769294879),(62,1860056473481830479),(68,572025875844210719),(69,8080520668986331078804),(70,69825498677310),(71,1135013217291935796),(72,2072600),(73,8043496574797832585232),(76,77077544423121493894275112),(77,1153060605781114932),(79,8121016344),(80,96768030212136),(84,120960373006388),(87,9408974489709651165238),(88,1139516820878950452),(89,103364630306868),(91,10000425012),(92,10537312390),(93,10537312308),(94,10000310324),(95,106113879220276),(97,1585352839130972257),(98,2576175538225075449395465035399212),(101,12483698728),(105,262462633466165444101101944862),(107,4612231007312170688537),(108,8080543199629858406557),(109,139101174235188),(110,631412290081838163164841181236),(112,1035953271506673728),(114,6493970072607975940216),(115,69823350931511),(117,106114013265960),(118,4612122918172804685860),(119,1148539963723669556),(120,63478344985992276066438654363905564738),(121,572025880273715260),(123,140203236048967),(128,1026926276277755968),(130,1860174679707017271),(131,9408708775685859410080),(134,106115154288692),(135,1139531664957300788),(136,4259921471596003737765284261537266373740576812),(137,11363685274753373151252),(138,114859316629765052390809620),(139,8117436684477735870612),(140,9798992004),(141,171523084570021160452959997526519249698841),(142,119990315252214536616517657),(143,15089999660526313381934),(144,68725986828317),(145,119860929085644),(151,1711473419906539573),(152,106113543577735),(153,923344037020311688),(154,140202430685341),(155,140204712976574),(156,1148524020469325969),(158,16980434997),(162,10773132750418941878293),(163,95116883034152),(164,95118829191208),(165,1040432131048800296),(166,5172586446448667850908928182624296),(167,90718635196456),(168,9076667382909312073768),(169,127008962027560),(170,207266331238429),(171,106115154108456),(172,57733181580107307199561768),(173,33551455035463848864268334),(174,115464222261430136812830767),(175,106114751766568),(176,1026915284114505769),(177,1026915284114505781),(179,1040437629077045423),(180,62870525909568882736169000),(182,93698245012712816172662803),(184,36573769426860688531464212),(185,100617059360808),(186,96218475716648),(187,127005338173480),(188,100616522227752),(189,127005875298344),(190,127004801294376),(191,869295344537821319),(194,4095636594410694066220),(195,140203235794984),(196,572025876515373109),(197,1148524020536574004),(198,1441187618913329161),(200,106114751782952),(201,91820295004200),(202,9408879917970398568488),(203,96768164659240),(204,12953460776),(205,11879456808),(206,96768164429864),(207,11879702568),(208,97318524297256),(211,311992928758686608703401328670),(212,1040411787466358824),(213,1441221704109383721),(214,140203236270263),(216,12483674284),(220,563016478237237289),(221,227064654323767),(222,124826276595932303762595861),(223,139103053660364),(224,1697942829815046168),(225,8120508440),(226,14094960859604891517006),(227,1040435979809374248),(230,81922609283096),(233,66524816007215),(234,1148544911861538856),(237,1000352270494192435406595129361),(238,106113879048232),(239,1135032458745421865),(240,11363757335096324431892),(242,138546787590185),(243,68723839295543),(245,77073596333430033204289561),(247,126459138998313),(250,8322490392),(253,1860113651978985512),(254,119860794851473),(255,138553901154425),(256,572010485164548151),(257,1387177408666705940),(259,869296994543583272),(260,15436030048),(261,8043496574799511093288),(262,6510305309),(265,519972560299817518550397577082376210972703),(266,238048428417038),(269,9076622338665963839638),(270,96724396164722114959745049),(271,572017632325894206),(272,8053907497),(273,12282388532),(274,12550823988),(275,12013690932),(278,9445602263833748299816),(279,9445872482560169353256),(281,14832746653),(283,8486322025807276703784),(284,3383387),(285,7121298993149788807325),(286,103366039732276),(287,103366039601204),(288,97867541938228),(289,846774597487591476),(290,103365100077108),(292,69827109068855),(295,114859316620756203868667949),(298,104465886920854),(302,436899746758729748),(305,8322490435),(306,14352044306644888641580),(307,5111711971772292256281481385705525),(308,106115556941876),(312,4686022469615054446621),(317,22952075271),(322,15089733919008555704326),(326,63475837256996001871011892),(329,842263300809064500),(330,141304223694912),(331,139100905914525),(334,103366039478324),(336,32038674262801896899411984),(340,139100905775156),(346,3547423),(355,1148557009710989532),(363,69825901109303),(365,68725987041340),(367,1139548709937668268),(368,37782658542159797596684305),(370,106115691282591),(371,140200686117036),(372,8322490475),(378,105015642783903),(379,140200551833772),(385,103366375276596),(386,1148557007093473463),(396,1148524020133707828),(403,32040334654432609967423492),(405,108311694327940),(410,1135033558257049641),(414,3813849425608767342576058227803715171034218500),(415,10000211993),(427,97868145918004),(428,8523276319),(432,76169411045731338307141684),(436,15053020595190753755202),(441,53332488470583),(442,139100905914420),(447,307041169708493862060008423452),(448,14021110831815758454861),(455,1026906485067948060),(464,207261632897031),(466,140204712501300),(467,227053513662495),(468,7637744768020833730696),(469,292764214429392915),(473,562980193548083225),(491,292764214429294599),(497,3578961118363983749137),(500,779210706197250184),(501,15237560094622271291418),(509,21103644608692004141345673642869235737),(512,563003285305827357),(515,1002834798520928812165306195989),(516,307041169708493860410606764060),(519,1139540462795194525),(527,1148557007965921332),(539,15436906723),(541,3568500365629460897859111363821633588982595588),(544,16979828788),(546,119996218070693340279676946),(547,1946361875),(548,9408979010358151995549),(556,292766964819337247),(561,140203236368577),(562,1139532766213562525),(569,8117414157133750182035),(571,1387177408666705956),(573,97868213100596),(585,210015244754991),(588,138554371768461),(599,1148544913941913775),(600,9408636702147627589684),(603,124828343063657560008491073),(606,27717001326),(610,1010196854899879905402200621122),(617,990907380098187316),(618,123323420671528301392150594),(621,140754468184116),(627,116011228913830),(637,2454434025279855001543575337312281),(640,140204712624301),(643,1153027620096680081),(659,520008283728186838159442624001553405067292),(661,9335183005420361007156),(664,851250156950790236),(671,299612319550725181515109826585),(674,1040435979809374260),(679,6510313542),(680,14499438108649850052614),(681,1787965337157812228),(682,9445868003702573760684),(683,9408979010358151995444),(684,1823994134176776196),(685,1842008532686258180),(686,77380550654806286855954604),(688,188574767497271),(690,3547445),(692,3383347),(693,3318031),(694,3547409),(699,3449113),(701,3514649),(702,3547417),(703,3318043),(704,4685909879624235917343),(706,572025876515356703),(713,252559716987521837668862312452),(714,3481897),(715,227056063799337),(718,1783483730447679532),(720,1819512527466643500),(721,1842030525603495980),(722,9408623198495705374772),(724,11252991316006586122306),(727,9445872497402972569652),(729,140754602811568),(730,139646030241823),(732,1153060607593136180),(734,3547447),(738,1148524020133584948),(739,14161658060),(744,3547457),(746,1860180168674123855),(749,14942340130748496445506),(751,14610298737421724516418),(753,2213857015964125831176),(756,5679327248739455240542899692257284),(760,3449175),(762,3514711),(765,16948995716527066676862577939511820292),(766,9445714862620055420952),(771,18858385500),(772,262470492037476332793191841836),(775,3416421),(776,3449189),(777,3481959),(781,35737684910105),(785,12617670708),(792,140750441668765),(795,119860593524856),(798,6510215238),(799,1711436585125773363),(804,124809335333012),(809,22952075303),(817,69827377479735),(835,1441220604597739537),(836,126459139006505),(842,1153061709319733421),(853,869299739899117598),(863,75324599894032),(865,1148555359436914881),(867,657600871001948200),(868,27716804663),(872,17114833101),(877,4612235513111626752041),(893,140200685862964),(895,106115557081140),(896,139101174472756),(931,66524816048176),(932,154489907322959),(933,69826370871351),(942,572025876515250217),(943,176480139878479),(964,210015244755006),(966,120960373596308),(968,4697825288),(969,3383639),(971,8781690544688220807176),(972,279253417023709204),(973,3416445),(974,4612172460519632535612),(975,563017030879158364),(976,563017030409396301),(977,130857387319462),(978,194072325636151),(979,2801715),(980,170428463505461),(981,139103053660280),(982,3383679),(992,140204712886460),(995,572024230268117084),(998,1261030437329993745),(999,53332488634438),(1000,3514721),(1001,436899745752383536),(1004,2801683),(1005,292764214429425684),(1009,125352446582880),(1013,1153061706232332447),(1020,21103705478202829551900480125868154935),(1025,27716411430),(1028,69827377504311),(1031,9445881522749001294014),(1033,3416373),(1034,22952239174),(1037,2398346974700297912356),(1041,210015244476478),(1048,4612235510912603635741),(1053,11363649245956354228265),(1055,193522435891291),(1057,1387141674270367780),(1061,572010484359241759),(1063,9224480046622017282231),(1064,2810167),(1066,563017030140600349),(1069,8117414155484147056661),(1073,153934379556881),(1074,115457101795687043277791276),(1076,314470321470415540720478142508),(1082,1445724207111176252),(1087,227057674494007),(1088,3456759802610970293228846919682433648594984981),(1090,2629913),(1092,1396151622304055327),(1093,9445881522749001547966),(1094,30527332525343722908581896),(1095,170427993727014),(1097,1540401500554076167),(1102,1126035161940942995),(1103,100615985537171),(1106,8523260544995784310824),(1110,1441187618913329169),(1114,62870636662092569238446216),(1116,106115557081245),(1123,139101174423712),(1126,69827109068831),(1137,1108016912255041711),(1139,140203236270257),(1140,4685968426419525902353),(1146,66524816064560),(1155,140204712976577),(1156,572025878663102526),(1162,7674638256169058181253),(1165,210015244214303),(1167,208924121587772),(1168,208915598762076),(1169,62870636590033325060661368),(1173,32039854998555396720312336),(1177,8120377364),(1180,1139516821214584977),(1181,25636626539),(1185,14094897809210108289103),(1186,1441221708136063035),(1187,125352379473961),(1188,1441220604597854239),(1203,572024227247931452),(1212,32988905807892),(1214,126451891085353),(1217,14631444600),(1220,77078319199902630703136940),(1222,572025878663102524),(1225,1585320401323008017),(1226,193522435891229),(1227,12953534641),(1228,436893145997934600),(1232,4612122903329531944989),(1233,4612122903329061986333),(1234,69823350890544),(1236,210015244755054),(1242,11437445232199360462895),(1243,421967749342159459622661963987299036446724),(1248,1441187618913361937),(1250,14020088513050138124341),(1257,6510313554),(1258,572025878662783005),(1262,124809335308436),(1264,68725987049532),(1267,120960977502356),(1273,8389402715),(1276,991299),(1282,153935184896025),(1285,3375225),(1286,67),(1288,135255434215631),(1289,23623114829),(1290,125352446287913),(1292,1441220604597878837),(1294,2801731),(1300,1139548160517439645),(1302,15504023716),(1304,1441187619047546897),(1310,8120377352),(1312,572025880273494071),(1313,1396185707835744309),(1322,140204712960220),(1324,1153061709118496958),(1328,188037292548134),(1330,123323420585954960200024130),(1333,1040435979809603750),(1336,140203236311206),(1337,1035953270835585078),(1342,1468229559052197894),(1344,563017030140698653),(1348,11438129849720591786008),(1355,1022421581635739802),(1360,14905541226988472623148),(1365,207266465685566),(1368,1585335794821341201),(1372,1720444885033148487),(1373,14094852773214035787855),(1374,14020088513049668321325),(1376,6752310062980900307046),(1378,14020088513049668362285),(1391,11806335077677747380245),(1394,14905446628856175190060),(1395,140203236540614),(1399,9408866404422468894877),(1410,153933305749511),(1413,783720903834050715),(1421,11363649248705133297709),(1422,1144040764491153529),(1423,106115691372716),(1432,824246153117728864),(1437,824246153117728888),(1442,1148540514217484408),(1445,56631359045711),(1457,172881056005580874663032708443925809012742),(1459,8523220015354763010198),(1468,15503843494),(1475,125352446525481),(1477,227064654643327),(1479,125352446074904),(1481,1144039658134380585),(1491,1153060607593136285),(1494,1026920778719215657),(1495,7674633752569565028488),(1496,1148557005885464733),(1499,13354868744),(1502,193520556695569),(1505,153934379556871),(1510,2801755),(1512,55314223019132888737226872),(1521,12618969216237137240071),(1547,945892580172179107348673470508),(1548,1677885459),(1554,1040432129908023431),(1556,53331682861076),(1563,2251609936497299083896645445173292),(1567,103907405799444),(1569,1441187619047596049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1daa043c0e50cbd 0xe601c80c18442 0x71c0a5805d1675 0x15ca071c2eb0332) (w 0x1443e6888d0ad2 0x129c03381b081cb 0x35424c84c3094a 0x22c07a80fb1306)) (q (w 0x1e8c0b34067800a 0x3a645c84a70302 0xe4c13b82870309 0x8cc4c689090f8e) (w 0x394051806707ee 0x1d840718127089a 0x215434f80e9000a 0x1dec0d6877d09ea))) (q (q (w 0xec01c8681027a 0x1a7c44f80870e56 0x6b43be84f510aa 0x4f43bd872b0076) (w 0x1445db40878072 0x197c06a8a9708b6 0x21c10b89970972 0x13bc175863101d2)) (q (w 0x1df427a88550d3e 0x1a0409e877b035a 0x1cac01d803901c6 0x8b45d340398eaa) (w 0xee14a82a3082a 0x15ca043c1eb0b69 0x264c02940d58d92 0x33400e827b07fe)))) (q (q (q (w 0x504421401d802a 0x1ea416989b7050e 0x742fb85bd00f6 0x29c36485ab0c06) (w 0x21c06a80c9002a 0x1d0410c80050ec2 0xe435b86810ee2 0x8bc096401d8ed6)) (q (w 0x1dec14a803b118e 0xbb43be403b8e56 0x8d44d4826d063a 0xc9c26381430936) (w 0x1dc42168a13076e 0x246c143821280f7 0x1ec2a3877d046a 0xc9c0a183430e82))) (q (q (w 0xc9c05687711426 0x1e9c5e687d91426 0x1e4c3d6860d07ca 0x15d42b9857d1026) (w 0x66435b86810ee2 0x1c5c01d872b0ed6 0x1ee3b08039003a 0xe401d88550d3d)) (q (w 0x4ac0e483e8810f 0x134050865f02c6 0x4c05680c7008a 0x133404387a1064e) (w 0xf945e687d907c2 0x1dac0cc86810ee2 0x7438b803b0e56 0x1403d87610072))))) (q (q (q (q (w 0xe4061803a80f7 0x21a41438abc810f 0x28627a89a91236 0x151c2768aef0079) (w 0x27cc50980a10efa 0x1e6c301864f010e 0x1ec2f787930bea 0x1adc3a080050ec2)) (q (w 0xec395876b0332 0x7601c801d0e2e 0xae41f9885b0f31 0x73c2828a590d86) (w 0x2bbc31b84c10466 0x118c25185b31312 0x1df434f80050a8e 0x1a0438b80890766))) (q (q (w 0x1cac0cc80390d6e 0xee00e813d0ef6 0x2c7c04e81c901f1 0x96c05a82331172) (w 0x8ac34f816714d6 0x1df402e86c713aa 0x6b40a58b79032e 0x1dec01d84ef02f6)) (q (w 0x1cac0cc801d027a 0x1e5a01dc0c1003b 0xc7432f82b900a2 0x239c2518aef0a0e) (w 0x1df434f80050a8e 0x1cac38b80890766 0x7401c86b70d02 0xe601d813d0ef6)))) (q (q (q (w 0x1eb425e849302b5 0x36201ec5730e92 0x18c24c84c3094e 0x4cc1c980950c6e) (w 0xda41e482170256 0x218c00d80450cbe 0x1d843d0803d019a 0x27544f9869f000a)) (q (w 0xe40d6877d09ea 0xec226813d0ef6 0x1cac3b88741003a 0x112200ec7550d02) (w 0x10f423b4039968a 0x2b9440a81a7138a 0x27042ed832703e2 0x173c1ff8a190622))) (q (q (w 0x181c409879b0f26 0x9f42ba85730af6 0xda41ff82e08077 0x1a7a03dc047050a) (w 0x21e340801d0c36 0x10aa044c9790d01 0x1e4c3d6860d0a4e 0xee41dd85730afa)) (q (w 0xdfa04ac999019e 0x2342b987490472 0x27661482cb0192 0x197c050c19b1245) (w 0x227c4cc8095076e 0x1dc406f809d0d6e 0xb5c38b80870e82 0x743bd813d0ed6)))))) (q (q (q (q (q (w 0x2d8c04940958d02 0x10ac20483e71046 0x1eb4306827b1426 0x15cc2be87490f26) (w 0x2d606f87710e82 0x1674550849f11d1 0x13602685530ab2 0x322050c3c90141)) (q (w 0x9e460c8095016a 0x37c04e86b70112 0x1dac04387410ee2 0x1a0400e877b027a) (w 0x143b0876b08d2 0x1f0204ac77b027a 0x1a0404a877d187e 0x1d54043877b082a))) (q (q (w 0x25413e8088812b 0x2f345324089803a 0xd143c9860d050a 0x1e442b9857d0e92) (w 0x174403c4095819a 0xd041f0863d0bee 0x1141ee835f0796 0x1ce1a5807280f3)) (q (w 0x42c03b82970115 0x18dc23283510086 0xcac59d817900e6 0x10e44f83330672) (w 0xf444c180790125 0x254022804307ba 0x105405187710e82 0xb5c38b80870112)))) (q (q (q (w 0x743be813d0ed6 0x11c02640738d02 0xf741e88093009b 0x1dc43a080450086) (w 0x9e41378095082a 0x28c3b8874100e6 0x1c5c0438089014e 0x1df409e876b05ae)) (q (w 0x17da021c681003a 0x14c13d8027042a 0x25413c826f009a 0x10c35b82cb0b02) (w 0x1d0409e876b08d2 0x1d8405380ad0ee2 0x1a043be8089000a 0x17240ed4027803a))) (q (q (w 0x5ec5828b8b0ab2 0x1dc43a0876b007a 0x1ea01ec8090e2e 0x254021c63d0772) (w 0x1dc43a0803d064e 0x9f416d80a7015a 0x743be84f50f42 0x1a0404480050ec2)) (q (w 0x28432f80270ef6 0x9f42c286b7113e 0x1dec4048717010e 0xf600e877d004e) (w 0x18242ac87491785 0xafc01e86db1542 0x62416d87a10592 0x9c3bd827d09ea))))) (q (q (q (q (w 0x2b400e87710e82 0x2240028761014e 0x9e3aa877d0d02 0x1c5c22c80390d6d) (w 0x1b443e0826d1762 0x9c043801d082a 0x2774573876a8073 0x18f419983410686)) (q (w 0xf61c983b90c6e 0x29c4401817b0e2d 0xec1a0802f0ed6 0x3343c882850ae6) (w 0xffc01e807b06d2 0x1dc43a089e107ee 0x14a405380ad0146 0x9f4002876105b6))) (q (q (w 0x3f400e80390ef6 0x1a0404481350126 0x218a017c087004e 0x1d201dc8ad110a) (w 0x178c40d804503da 0x2f44133403d8432 0x248c10282110436 0xf438b84ed113e)) (q (w 0x4d44c180a3024a 0xfdc1838027010e 0x1d84017813f01da 0x1dec13e8089000a) (w 0xf6340801d0072 0xbc01e803b0cbd 0xe43bd868104fa 0x192422e402f803a)))) (q (q (q (w 0x13b4251817b14e2 0xb6c02187908077 0xc9c1ff89e0807b 0x1dc41a081d50ed6) (w 0x10cc22a404385b6 0xa4309803b0ed6 0xfdc1ff892b072e 0x18f401e80530be6)) (q (w 0x10c3c883e50a9e 0x2b405187710e82 0x1d8416d8027014e 0x116438b8089000a) (w 0x9f4340802f0d6e 0x9e00e80390ef6 0x204c3c987a71075 0x632014c5750ae6))) (q (q (w 0xf6306802f8ba2 0x10b4025802f0bed 0x33400d8369007a 0x4fc07683ff0052) (w 0x1dc43a082db004e 0x9f434080050ec2 0x1d5400e80390ef6 0x100c20087ce803b)) (q (w 0x14dc25487aa804f 0xa62a184ff058e 0x1a5421b884f0361 0x1eac2e384ab14aa) (w 0x13b409b880f1116 0xbe368854309fe 0x182457284f91061 0xc143d540398bb6))))))) (q (q (q (q (q (q (w 0xbc17b80350a02 0x10aa014c4ed0052 0x5e40bf402f80aa 0x46201ac89f0232) (w 0x200a01ec05d00b2 0x10e3c984bd00de 0x5c2025c0050cf1 0x74278862b037a)) (q (w 0x156016876c809b 0x81a02ec17304ad 0x95c18d82290322 0x18fc118406f85d6) (w 0x126024801c80e7 0x1c62011c0230e31 0x18ac02a804d03f6 0x1e22026c01d09e2))) (q (q (w 0x159408a820301a6 0x1eb4316879b0c6a 0x1d600e84f10c56 0x91c39288a51715) (w 0x1e623889a880ef 0x4bc50680690e19 0x13c4316879b060e 0x54c598407b803a)) (q (w 0x6cc5628b670e9a 0x1d3c3578aa102f6 0x1e4c5558069080e 0xe14183812f0c56) (w 0x13d44e2827d01e6 0x290c03d862d0f36 0x7427886350b7a 0x1d9c015874e80d3)))) (q (q (q (w 0x21e10c888080f7 0x1c62044c02d0ead 0xb4396408b805a 0xa1c08980728127) (w 0x25620881be80e7 0x28f204ec05f0415 0x223c0ec85931126 0x5c43d480ad014e)) (q (w 0x1e4c31a85bd04c6 0x28600e84f10c56 0x10d4257814d1459 0x2bc0bd809909ce) (w 0x1dfc39680a10116 0x740168055009a 0x74131853e809b 0x8e011801c8143))) (q (q (w 0x61c11980b90075 0x8a01dc17b16f2 0xb402a804d0142 0xf140fe4023803a) (w 0x7409e8054809b 0x8c0f2801c8143 0xb400e40238142 0x9e413780868143)) (q (w 0x28e10c89b5141a 0x210c0da82bb010d 0x3240518747061a 0x28342b2857d0ba2) (w 0x18d42de8219136a 0x22d2043c01d09e2 0x11340ff40a38342 0x8e050801d0046))))) (q (q (q (q (w 0x8ec01e81730339 0x462050c2eb113e 0x4a410b8131122a 0x2860cc80a0815f) (w 0x26a41c085d50081 0x13d450e80790926 0x1eb43c9862d0f36 0x13c431987d10c56)) (q (w 0x262020c01d0046 0xcf44474099800a 0x27e43d480ad014e 0x18d42be85bd02e2) (w 0x74278862b0f26 0x1ddc1a08194816b 0x1ec1f2812f0e26 0x1e4c3cd80b50056))) (q (q (w 0x8c278862d0c56 0x10ea020c01d0082 0xf24057407b814e 0x196c3588699015f) (w 0xde0028723006e 0xaa05ac4670235 0x13c431587ad00f2 0x194c44740b9803a)) (q (w 0x18ac3c986350b7a 0x1312060c01d09e2 0x1f6406840c387fe 0x1e4c1e684f707d6) (w 0x33e499801c818f 0x1e6c31a856500e5 0x1e9c00b40738c5a 0x1354582828481a3)))) (q (q (q (w 0x18d42be80d7006e 0x33c27886330fa2 0xda067c01d08ce 0x119c067842d0772) (w 0x13c431987d101ae 0x1040118a0d003a 0x7c0af8b0a806f 0x1bc01a831b02e6)) (q (w 0xfdc13684ed024e 0x1ddc35a869d0d56 0x4bc490891f0e26 0x1e6c06b850d006e) (w 0x74278862d0172 0x7e01180410182 0x1fc2df82dd0205 0x1f6421680530aa2))) (q (q (w 0x33400a8933068a 0xf9450e81a50346 0x15f4060801f0056 0x18ac3c98635056a) (w 0x7427886330fa2 0x7e01180410172 0xc1c09780870169 0x74278862d0f36)) (q (w 0x8c02080b9003e 0x1d6404c870c803f 0x124a01ac74f0e42 0x74278862b0f5a) (w 0xd400e817100ea 0x1c3201ac01d02e2 0x1c8435786970142 0x223c0ec85e8806f)))))) (q (q (q (q (q (w 0x29c01b89f90f52 0x8c01a80ad0156 0x18d42be85bd003e 0x7201ac01d09e2) (w 0x7c01a844d0412 0x71201ac01f0ea2 0x2ae43108559068a 0x34412785a30b42)) (q (w 0xb4416c893b07ca 0x1e242688329079e 0x1e6c2b284f507c2 0x18d42be87ad0c5a) (w 0x74278862b0f26 0x27e42fd8170806f 0x145774041803a 0x6641768547063a))) (q (q (w 0x1c843ac86970e1a 0x1d6226820880df 0x5c1698be30082 0x1bc10c87a9049a) (w 0x15943c98a05006e 0x18d431585bd0afa 0x8c00e803509e2 0x16140344035803e)) (q (w 0x2aec432403784fa 0xdc039823109a2 0x13d43c985650e62 0x13c431a862b0f5a) (w 0x1ea01bc01d04fa 0x78415d80171636 0xec38682190f52 0x12400286970e9a)))) (q (q (q (w 0xdc3a787310eb2 0x15f42de85d104fa 0x1e6c09786350aca 0x7418384f10c5a) (w 0x1d4011801f006a 0x2e1a00bc01f003a 0x8c015801d000a 0xef200fc017003a)) (q (w 0x1d44216801b0bd6 0x7c1b383630e7a 0x18d42be801710c6 0x7427886330fa2) (w 0x7ec0dd866e802f 0x5c00e84f10c56 0x1a0c01d81c08037 0x7e00b813d0cee))) (q (q (w 0x19f43388b1b0001 0x13c431a8565002e 0x17f2000c219003a 0x2a242318a590a0a) (w 0x19bc00085470332 0x13c431a85bd003e 0x6c342804b0cee 0x74226813d0d06)) (q (w 0x5c04f4001802e 0x5c000867b003a 0x600b801d0386 0x84407d83a90465) (w 0xaa4514401780c6 0x13ec073401b8002 0x26a00ec9a5058a 0x19c200fc0010a92))))) (q (q (q (q (w 0x902011c6811482 0x2fa015c227016e 0x10c07840358002 0x1e4c316879b141a) (w 0x18cc3e8862b0f5a 0x1a1c029403789e2 0xaa01dc5590b42 0x1e401b402b8002)) (q (w 0xde278862b0f5a 0x10621588030c05 0x126000812501b9 0x14e02b805b0231) (w 0x90202bc0010479 0x411f405b8002 0x1a6000824280c7 0x2ea037c0010489))) (q (q (w 0x405b40738002 0x1ee00080bc80eb 0x88a03fc001044d 0x411240878002) (w 0x26e00087008133 0xc0a04fc0010551 0x437f40a18002 0x2ae0008318814f)) (q (w 0xd82056c00106ad 0x41ba40b58002 0x1860008060816f 0xe92058c0010161) (w 0x407740b98002 0x2f6000841e8177 0x11ea001c0010005 0x437d40bf8002)))) (q (q (q (w 0x33e000829c8183 0x134a068c0010961 0x426d40d38002 0x35e000852a81ab) (w 0x155a06cc0010a89 0x42d240dd8002 0x2ce00080b281c7 0x16e2072c0010b5d)) (q (w 0x414640e98002 0x3be000862281db 0x732078c0010b89 0x406d40f58002) (w 0x23e000808e81b7 0x2a2008c0010021 0x408740a98002 0x3ee000810c81f3))) (q (q (w 0x9a2081c0010881 0x4149410b8002 0x43e000814e821b 0x62a089c0010291) (w 0x400641158002 0x46e0008146801b 0x542097c0010289 0x400541318002)) (q (w 0x2e04c81b08003 0x33e07780cf0231 0x1d603a807b0231 0x4ce03d810f00b5) (w 0x5cc0bc80b7019d 0x21c00682f504aa 0x20c023806c819f 0x2040664047810a)))))))) (q (q (q (q (q (q (q (w 0x17242b9842d061e 0x1b6162887f0f4a 0x26c0cc85490639 0x20408982e48103) (w 0x43c037401f803e 0x1640ba80ea80df 0xb9408982368107 0x1ec037408585de)) (q (w 0x20c0d8406f8232 0x1cc03180990226 0x2cc01a810f0232 0x3bc03740358216) (w 0x1640be80ea80df 0x664042808080f7 0x3941fb821e8107 0x67426381e30936))) (q (q (w 0x8bc02f83c900d6 0x7c2a481990a52 0x1a0a02fc0810572 0x2c05f406b8122) (w 0x1aa005c1770236 0x7404940238046 0x16a200eca0d05d2 0x7e45098bcd072e)) (q (w 0x75c3d28561085a 0xb14073806d036e 0x1dc439589a50e96 0xdc00e406d941a) (w 0x952011c02300da 0x7fa036c17305f6 0x282a040c44d005a 0x22c040805503f6)))) (q (q (q (w 0x16425d819c810b 0x2dc074806f0a4a 0x16428c806e8123 0x7a40ce84c3098e) (w 0x35c12a8091033e 0x2dc0374099801a 0x262059c17302f2 0x212c04683b707ee)) (q (w 0x33c12a86b70572 0x242046c0b30e56 0xf72048c1b10a06 0xf403a83d306b6) (w 0x2440cf819d00b2 0x12dc301842b07ee 0x4cc006872b011a 0x1dec38b80b3010e))) (q (q (w 0x305a006c023010a 0x1e6c3d687d1158a 0x13c4316862b0c66 0x13d4384870f08ce) (w 0xfe44954085800a 0x250c215842d007e 0x1f441c08a1d00f2 0x18cc3cd87930f5a)) (q (w 0x13d4278862d0c56 0x2360028100807f 0x2fc056819f0ab9 0x180c4ca869100e6) (w 0x1434046872500ee 0x21401f8005010e 0x34286854b0046 0xd6c076403f8a52))))) (q (q (q (q (w 0x674471805909b2 0x21c056850d0aaa 0x2634002819f02e6 0x1cc05f806304da) (w 0x1c5c540869f010e 0x13d42a5803f0e56 0x14a4011800d0a1a 0x15cc10e869e801b)) (q (w 0x40c10082c50b92 0x74395877b10fe 0xbc22285de803b 0x77c3bd40239426) (w 0xb44a3402f800a 0xfec3e9403f800a 0x1672031c1f304fe 0x48a03bc2c9057e))) (q (q (w 0x27744f3848d1422 0xb7c01280a90036 0x1a420a84ef02c2 0x960028087013e) (w 0x137c508878d0011 0x123c207801b09ba 0x13bc04f8415004a 0x9627e82708037)) (q (w 0x15dc3e888230045 0x17342e7875f0f5a 0x942ce81ab0b92 0x18c03b8063088e) (w 0x8e3b88741023a 0x1cc01f801b0ed5 0x1c5c01680230d3e 0x1caa00dc02f005a)))) (q (q (q (w 0x1ac00e801b0126 0x6e4088401b801a 0xe0431587ad0926 0x1e6c27a86330fa2) (w 0x7603c84f10c5a 0x19cc278862b0f5a 0x11b439540238d02 0x3401180258e46)) (q (w 0x72011c0050036 0x18ac3c987ad143a 0x13c066401d89e2 0x16745e187d90aa6) (w 0x1934139857d0be2 0x1b6c3c489670ca2 0x31c301402f89ea 0xfe43480c50856))) (q (q (w 0x21941cd83970c79 0x1e843a089a9007e 0x13d43b08a810db6 0x30943b5403f800a) (w 0x4c234865f0232 0x10b42ac80c30772 0x1f445e187d90856 0x1934327857d0be2)) (q (w 0x15fc44f803f0ca2 0xafc55086b70b46 0x1dc43a0802f0596 0x1a7c40487170db6) (w 0x1427a87611502 0x8c012801d0eba 0x36002801b001a 0x4b2009c0ad02c1)))))) (q (q (q (q (q (w 0x6e04180db00be 0x6a00ec08f0ef5 0x1bc096807b045e 0x26c2a480db003e) (w 0x1dea00dc035003a 0xb40f7401d866a 0x1dea00ec005003a 0x24e432f401f89e2)) (q (w 0x7c04d802d0d6e 0x6ec2b9862b10c6 0x760358359003a 0x2c200fc08b0e2d) (w 0x443bd80f907b2 0x3400d801d003e 0x9841458c368037 0x1e8448487c70a9e))) (q (q (w 0x13d4201820d13c2 0x7401a869e803b 0x283401b87710ec2 0x8e002800d0036) (w 0x29cc136807b00dd 0x443478403131a 0x1ba012c005006a 0x1a7c0ab84030a62)) (q (w 0x8c01a80250e2e 0x1a02011c01b001a 0x960028023171e 0x27cc4c687f90f3d) (w 0xbe50684f50f42 0x1dac43180430ae5 0x45c05780670cbe 0x1cc085812708e6)))) (q (q (q (w 0x8cc1c9802e806b 0x198c286803507ee 0x7434f83590d6e 0x1450687710ec2) (w 0x6c0068025006e 0x445d640258046 0x340128023000a 0x3ec00e869e8047)) (q (w 0x1d043b887610e2e 0x3400d80250046 0xb43b1400d800a 0x1d5200dc0050ec2) (w 0x1c8200ec00d0112 0x1d3a011c00d0492 0xae430480d900fa 0xc340ae840507fa))) (q (q (w 0x2fc34b828301e6 0x1cc40998b3100da 0x1eb446686af0ea2 0x18b43cd8ac50c56) (w 0x2514043874d09ea 0x7427886350ba2 0x4002800d0e42 0x1d5400680230e1a)) (q (w 0x343f1401d801a 0x6ec3a74023800a 0x1d54278862b0046 0x443864023801a) (w 0x7400687550046 0x1140f6814a801b 0x95c15c8a3d11ea 0x4604384ef02f6))))) (q (q (q (q (w 0x4e002801300b5 0xa00ec13100dd 0x5444980238fb2 0x16f40aa80c9019a) (w 0x18ac3c986350afa 0x12c002874d09e2 0x28343b0870f0036 0xbe2338025800a)) (q (w 0x254004841b01b9 0x1b442a180b90fd6 0x1f6c2e48ade8013 0xd61618373074e) (w 0x35435b869f0eaa 0x343be85430012 0xeac00a8002806f 0xd41d387db0ae6))) (q (q (w 0x1c5c01b877a806b 0xc3201bc06b005e 0x310a01fc2730576 0xd0c01340438582) (w 0x13e0178680804f 0x5bc13d88511111 0xee45a5405b806a 0x11c1c1843e80bf)) (q (w 0x9742b6860f025e 0x2ac41dd860d0c0a 0x30c2b585870902 0x47c57282650c12) (w 0x11e16082810612 0x182434386c90b91 0x17c1f182c107fe 0x120c43a868680c7)))) (q (q (q (w 0x11c03182e10c12 0x10cc1f182c100be 0x5a405180e2808f 0x197c35f8125009a) (w 0x16c35b8135008e 0x28343aa89f303ce 0x1df43b88037004a 0x340178717009e)) (q (w 0x1adc4d18754809b 0x24ac241879c80b7 0xe620182830072 0xc4421f81b50541) (w 0x191432085d10c22 0x12043ce851706fa 0xb0420182830072 0x27cc0f380471342))) (q (q (w 0x3f43aa8433004e 0x2834026869f00b6 0x13c3b88037004a 0x2272012c02f0e2e) (w 0x3d4013c11900c2 0x95c0b98179017e 0x4cc018868509da 0x7d4017c00d010e)) (q (w 0x942268437060e 0xbf402e4037800a 0x9a01cc4ed010e 0x3458e402780ea) (w 0x13b40134047800a 0x95c19f80b4804f 0xe405f802702f2 0x204286804709da))))))) (q (q (q (q (q (q (w 0x113421b83070266 0x1401b8025010e 0x44c0ac80a0806f 0x96c12b803305ee) (w 0x4cc05f802702f2 0x9e01c84ed010e 0x10dc01280370efa 0x140068307089a)) (q (w 0xde0068684804b 0xe84065816d0005 0x3240668015008a 0x843518073021a) (w 0x3431a857d0b7a 0x11e343859c8073 0x5405283a10075 0x32401f80cd03a6))) (q (q (w 0xb43bf87770072 0x3431a857d0ba2 0x283438d803709e2 0x8cc0694037801a) (w 0x19ea01cca7116f2 0x64c01c403b804a 0x61c0d483d30056 0xec005c00d0016)) (q (w 0x55433b40398cca 0xb4341803909e2 0x11c32e402d806e 0x5404e83a10032) (w 0x4d406681e703a6 0x1543b3869b001e 0x18d42be85bd0ba2 0x1e4c082400f89e2)))) (q (q (q (w 0x283400780198c56 0x164c530400f89e2 0x74c00a80a50742 0x283400780c9019a) (w 0x1e4c31a857d0b7a 0x1c32007c4f10c56 0x7c005868f02aa 0x13c4012800f0e22)) (q (w 0x1a04007c02d006e 0xd41eb8796803f 0x48434f402d8586 0x243bd800b006f) (w 0x7c251802d0d6e 0x283438b80250ed6 0x2e006800f0efa 0xe9c2b983d70199))) (q (q (w 0x2c3aa401f806a 0x10dc017400b801e 0xc4535400f800a 0x21c0fa800f02f6) (w 0x10dc013876e801f 0x3c0088005001a 0x3e0058307004a 0x15c08c803302b1)) (q (w 0x1c008c0870056 0x29ac17b82ff0226 0x1df43b5817b1582 0x940058087001e) (w 0xf40ee400b801a 0x2c39780210056 0x64070400f801a 0x3c005870909e2))))) (q (q (q (q (w 0x46c1734021800a 0x454037831d00b2 0x84012c1990a8e 0x943954021801e) (w 0x2e007800b0042 0x96c17b81130021 0x4cc276817b14d6 0x3c400e4011810e)) (q (w 0x13b40088437004e 0x2e002800f0016 0x14005800d1725 0x1a04236800a801f) (w 0x1fc00940118096 0xf240298048803b 0x34007877c8043 0x13c400c8688801f))) (q (q (w 0x2c5d680050016 0x2ebc0534019800a 0x2a012c1390252 0x640074027871e) (w 0x197c02280488033 0xae0058863019a 0x10c3438bbd0c11 0x173c4f981e71562)) (q (w 0xb62be860d0af6 0x49449189150039 0xac016865f01a2 0x1dc403981351306) (w 0xdc00580090ef6 0x7c35b80090ef6 0x26008800f141a 0x4ac10b8017020d)))) (q (q (q (w 0x218c066865f008a 0x5e005810b00e6 0xf940b280f70ed5 0x763c988030b2e) (w 0x5e00580170ae6 0xfdc3b5816b0081 0x1cac3bd80bd120e 0x144c4401f8016)) (q (w 0x1d8428681b312fa 0x29f2015c0050016 0x1f441f2842908d2 0xac03285bb0bea) (w 0x1d8432f82170ee2 0x1ada015c0050016 0x7c201802b004a 0xf24222855b0bb2))) (q (q (w 0x33432f80a5008a 0x218c5e180150192 0x3c39580170d3e 0x2a00bc00b0022) (w 0x2400b8573003a 0x6438b800f141a 0x8a004c0190eaa 0x2c5e180c9002a)) (q (w 0x2c236801a802f 0x18ac3c980168033 0x4427886350afa 0x140058a1501be) (w 0x640aa8026802f 0x4002801709e2 0x1dea000c00b0012 0xe6449540058052)))))) (q (q (q (w 0xad430180ff085a 0x274c2fb879307fe 0xf3c04b89f307c2 0x218c06480150006) (w 0x1d043b880051786 0xe0058011001e 0x20fc509839500e1 0x18341f28949085a)) (q (w 0x15ec2be87930b9e 0x1dc400280030ae6 0x197a001c00f0e82 0x2c44f802110c6) (w 0x4ec0ec818e802b 0x9b41398069034e 0x173c51888ad0d0e 0x542bc857b0b2a))) (q (q (w 0x8432f805103ee 0x1cc00186b7113e 0x44043824701be 0x2c00780050ee2) (w 0x3c0028037001a 0x4a001c0090002 0x30403a8109000e 0x1cac05580f10176)) (q (w 0x1d52002c00b010e 0x2400080050006 0x1e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h28 h43 h44 h47 h52 h58 h59 h64 h81 h92 h100 h106 h107 h108 h120 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2727046 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1216,Z2344,Z3756⟩,⟨Z372,Z1515,Z2770,(R (R Z3937 u76 76) u124 124)⟩,⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z1599,(R u121 Z3137 121),Z4044⟩,⟨Z980,(R u37 Z1908 37),Z3460,Z980⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1251 57),(R (R Z2430 u107 107) u112 112),Z3825⟩,⟨Z455,Z1541,(R Z2829 u56 56),Z3959⟩,⟨Z775,Z1656,(R Z3206 u122 122),(R Z4070 u112 112)⟩,⟨(R u21 Z1046 21),(R Z1983 u47 47),Z3524,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1338 u92 92) u122 122),Z2586,Z3876⟩,⟨Z550,Z1558,(R u120 (R Z2907 u116 116) 120),Z3985⟩,⟨Z901,Z1765,Z3263,(R Z4097 u124 124)⟩,⟨(R u85 Z1103 85),(R u120 Z2047 120),Z3610,(R u85 Z1103 85)⟩⟩,⟨⟨Z284,(R u21 Z1449 21),(R Z2644 u116 116),Z3916⟩,⟨Z678,Z1579,(R u121 Z2941 121),Z4021⟩,⟨(R Z932 u81 81),(R u37 Z1875 37),Z3333,(R Z4145 u124 124)⟩,⟨(R u85 Z1157 85),(R (R (R (R u43 (R Z2193 u11 11) 43) u44 44) u47 47) u59 59),Z3666,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1220,(R Z2354 u42 42),Z3762⟩,⟨Z392,Z1519,(R u120 Z2791 120),Z3941⟩,⟨Z757,Z1608,(R u121 Z3150 121),Z4050⟩,⟨(R Z988 u81 81),(R u101 Z1934 101),Z3489,(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1274 121),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3854⟩,⟨Z470,Z1545,(R u120 Z2840 120),Z3964⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),Z3211,Z4074⟩,⟨(R u85 Z1060 85),(R u101 Z1988 101),Z3551,(R u85 Z1060 85)⟩⟩,⟨⟨Z147,(R (R Z1363 u28 28) u59 59),(R Z2592 u122 122),Z3881⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),Z1562,(R u120 (R Z2911 u116 116) 120),(R Z3999 u112 112)⟩,⟨Z920,(R u100 Z1797 100),(R u120 Z3305 120),Z4101⟩,⟨(R u85 Z1108 85),(R u120 (R u100 Z2056 100) 120),Z3614,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1482 85),(R u52 Z2651 52),(R Z3920 u76 76)⟩,⟨Z706,Z1584,(R (R u121 Z2945 121) u122 122),Z4028⟩,⟨Z944,(R u37 (R Z1888 u5 5) 37),Z3351,Z4149⟩,⟨(R u85 Z1170 85),(R u37 Z2281 37),Z3689,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1224 120),(R u106 Z2372 106),Z3778⟩,⟨Z403,Z1530,(R u120 Z2795 120),Z3946⟩,⟨Z766,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z3179 u58 58) u64 64),Z4058⟩,⟨Z1016,(R u101 Z1941 101),Z3501,Z1016⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1311 u28 28) u58 58),Z2488,Z3861⟩,⟨(R Z484 u42 42),Z1549,Z2852,Z3973⟩,⟨(R (R Z829 u76 76) u112 112),(R u101 (R u65 Z1704 65) 101),(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4085 u112 112)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1998 101),Z3569,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z158,Z1384,(R u52 Z2604 52),Z3886⟩,⟨(R Z639 u5 5),Z1569,(R u57 Z2928 57),Z4006⟩,⟨Z924,(R u108 (R u100 Z1846 100) 108),Z3319,(R Z4135 u112 112)⟩,⟨Z1129,(R u121 (R u106 Z2096 106) 121),Z3619,Z1129⟩⟩,⟨⟨Z333,Z1503,(R u37 (R u21 Z2716 21) 37),(R Z3925 u76 76)⟩,⟨Z718,Z1588,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4033⟩,⟨Z959,(R u101 Z1894 101),Z3417,(R Z4156 u124 124)⟩,⟨Z1190,(R u101 Z2311 101),Z3719,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1239 57),(R Z2379 u112 112),Z3816⟩,⟨(R u65 Z434 65),Z1537,Z2804,Z3953⟩,⟨Z771,Z1646,Z3199,Z4063⟩,⟨(R Z1038 u116 116),(R u37 Z1962 37),Z3517,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z125 65),Z1322,Z2541,Z3868⟩,⟨(R u106 Z503 106),Z1553,(R u120 Z2894 120),Z3979⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 (R u100 Z1753 100) 106),Z3259,Z4089⟩,⟨(R u21 Z1080 21),Z2020,Z3575,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1390 u92 92),Z2640,(R Z3909 u112 112)⟩,⟨Z654,Z1573,(R u121 Z2937 121),Z4017⟩,⟨Z928,(R u108 (R u100 Z1855 100) 108),Z3325,(R Z4140 u112 112)⟩,⟨(R u21 Z1140 21),(R u108 (R u106 Z2156 106) 108),Z3651,(R u21 Z1140 21)⟩⟩,⟨⟨Z344,Z1511,(R u101 (R u85 Z2742 85) 101),(R Z3932 u76 76)⟩,⟨Z722,Z1595,(R u57 Z3112 57),Z4037⟩,⟨Z970,(R u101 Z1901 101),Z3436,Z4161⟩,⟨(R Z1205 u56 56),Z2332,Z3733,(R Z1205 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1217 120),Z2345,Z3758⟩,⟨(R Z377 u16 16),Z1516,Z2771,(R Z3938 u76 76)⟩,⟨(R (R (R Z749 u11 11) u16 16) u47 47),Z1603,(R u121 Z3138 121),(R Z4047 u124 124)⟩,⟨Z981,(R u37 Z1912 37),Z3465,Z981⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),(R (R Z2431 u107 107) u112 112),Z3830⟩,⟨Z459,Z1542,(R u120 Z2837 120),Z3960⟩,⟨Z776,(R Z1657 u92 92),(R Z3207 u122 122),Z4071⟩,⟨(R u21 Z1052 21),(R u101 Z1985 101),Z3525,(R u21 Z1052 21)⟩⟩,⟨⟨Z139,(R Z1339 u122 122),(R (R Z2588 u116 116) u122 122),Z3878⟩,⟨Z555,Z1559,(R u120 (R Z2908 u116 116) 120),Z3987⟩,⟨Z903,(R u43 Z1782 43),(R u120 Z3292 120),(R Z4098 u124 124)⟩,⟨(R u85 Z1104 85),(R u120 (R u100 Z2049 100) 120),Z3611,(R u85 Z1104 85)⟩⟩,⟨⟨Z287,(R u85 Z1475 85),(R Z2645 u116 116),Z3917⟩,⟨Z690,Z1580,(R u121 Z2942 121),(R Z4025 u112 112)⟩,⟨(R Z934 u81 81),(R u37 Z1876 37),Z3337,Z4146⟩,⟨(R u85 Z1166 85),(R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59),Z3668,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1221 120),(R u106 Z2361 106),Z3763⟩,⟨Z395,Z1520,(R u120 Z2792 120),Z3943⟩,⟨Z759,(R (R Z1628 u28 28) u64 64),Z3155,Z4052⟩,⟨Z989,(R u101 Z1936 101),Z3491,Z989⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1277 121),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3858⟩,⟨Z471,Z1546,(R u120 Z2841 120),Z3965⟩,⟨Z817,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4076 u124 124)⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),Z3563,(R u85 Z1062 85)⟩⟩,⟨⟨Z149,(R (R (R Z1364 u11 11) u28 28) u59 59),(R (R Z2593 u116 116) u122 122),Z3882⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1563,(R u57 Z2923 57),Z4001⟩,⟨Z921,(R u100 Z1798 100),(R (R Z3313 u112 112) u124 124),Z4102⟩,⟨(R u85 Z1109 85),Z2064,Z3615,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1496,(R u52 Z2656 52),(R Z3922 u76 76)⟩,⟨Z709,Z1585,(R u121 Z3036 121),Z4029⟩,⟨Z945,(R u101 Z1889 101),Z3388,(R Z4151 u124 124)⟩,⟨Z1180,(R Z2299 u47 47),Z3696,Z1180⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1226 120),(R u106 Z2373 106),Z3789⟩,⟨Z404,Z1532,Z2796,Z3947⟩,⟨Z767,Z1636,(R (R Z3180 u58 58) u64 64),Z4059⟩,⟨Z1018,Z1958,Z3505,Z1018⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1312 u28 28) u58 58),(R u57 Z2490 57),Z3863⟩,⟨Z491,Z1550,Z2858,Z3974⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 (R u100 Z1749 100) 106),Z3246,(R Z4086 u112 112)⟩,⟨Z1076,(R u101 Z1999 101),Z3570,Z1076⟩⟩,⟨⟨(R Z164 u36 36),Z1387,Z2613,(R Z3895 u76 76)⟩,⟨Z645,Z1570,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4011 u124 124)⟩,⟨Z925,(R u108 (R u100 Z1849 100) 108),Z3321,(R Z4136 u112 112)⟩,⟨(R u21 Z1130 21),(R u121 (R u106 Z2100 106) 121),Z3620,(R u21 Z1130 21)⟩⟩,⟨⟨Z334,Z1504,(R u37 (R u21 Z2719 21) 37),(R Z3926 u76 76)⟩,⟨Z719,Z1589,Z3105,Z4034⟩,⟨Z967,(R u101 Z1895 101),Z3432,(R Z4157 u124 124)⟩,⟨Z1193,(R u101 Z2317 101),Z3721,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1242 57),Z2424,Z3820⟩,⟨(R u65 Z437 65),Z1538,Z2806,Z3954⟩,⟨Z772,(R Z1653 u92 92),Z3200,Z4064⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1970 37),Z3519,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z127 65),Z1331,(R u52 Z2553 52),Z3873⟩,⟨(R u106 Z504 106),Z1554,(R u120 Z2900 120),Z3980⟩,⟨Z883,(R u100 Z1754 100),Z3260,Z4090⟩,⟨(R u21 Z1081 21),Z2026,Z3578,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1391 u92 92),(R Z2641 u116 116),Z3910⟩,⟨Z660,Z1574,(R u121 Z2938 121),Z4018⟩,⟨Z929,(R u108 (R u100 Z1859 100) 108),Z3327,Z4141⟩,⟨(R u21 Z1143 21),(R u108 (R u106 Z2158 106) 108),Z3661,(R u21 Z1143 21)⟩⟩,⟨⟨Z346,Z1512,(R u101 (R u85 Z2745 85) 101),(R Z3933 u76 76)⟩,⟨Z723,Z1596,(R u57 Z3117 57),(R Z4041 u112 112)⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),Z3437,(R Z4165 u124 124)⟩,⟨Z1213,Z2333,Z3742,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1218 120),Z2349,Z3759⟩,⟨(R Z379 u16 16),Z1517,(R Z2776 u56 56),(R Z3939 u76 76)⟩,⟨Z751,Z1605,(R u121 Z3143 121),Z4048⟩,⟨Z982,(R u37 Z1913 37),Z3467,Z982⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),(R (R Z2433 u107 107) u112 112),Z3833⟩,⟨Z460,Z1543,(R u120 Z2838 120),Z3961⟩,⟨Z805,(R Z1658 u92 92),(R Z3209 u122 122),Z4072⟩,⟨(R u21 Z1057 21),(R u101 Z1986 101),Z3545,(R u21 Z1057 21)⟩⟩,⟨⟨Z141,(R (R Z1340 u92 92) u122 122),(R (R Z2589 u116 116) u122 122),Z3879⟩,⟨(R (R Z560 u76 76) u107 107),Z1560,(R u120 Z2909 120),Z3989⟩,⟨Z904,(R u43 Z1785 43),Z3294,Z4099⟩,⟨(R u85 Z1106 85),(R u100 Z2050 100),Z3612,(R u85 Z1106 85)⟩⟩,⟨⟨Z288,(R u85 Z1478 85),Z2646,(R Z3918 u76 76)⟩,⟨Z702,Z1582,(R u121 Z2943 121),Z4026⟩,⟨Z936,(R u37 Z1879 37),Z3339,Z4147⟩,⟨(R u85 Z1167 85),(R (R (R (R u43 (R Z2195 u11 11) 43) u44 44) u47 47) u59 59),Z3670,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1222,(R u106 Z2362 106),Z3764⟩,⟨Z400,Z1527,(R u120 Z2793 120),Z3944⟩,⟨Z762,(R (R (R Z1629 u16 16) u28 28) u64 64),Z3158,(R Z4056 u112 112)⟩,⟨(R u52 Z1008 52),(R u101 Z1937 101),Z3495,(R u52 Z1008 52)⟩⟩,⟨⟨(R u1 Z101 1),Z1288,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3859⟩,⟨Z473,Z1547,(R u120 Z2842 120),Z3966⟩,⟨(R (R Z825 u76 76) u112 112),(R u101 (R u65 Z1698 65) 101),(R (R Z3233 u59 59) u64 64),Z4077⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),Z3564,(R u85 Z1064 85)⟩⟩,⟨⟨Z152,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2594,Z3883⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z1565,(R u57 Z2924 57),Z4003⟩,⟨Z922,(R u100 Z1801 100),Z3317,(R Z4133 u112 112)⟩,⟨(R u85 Z1111 85),(R u57 (R u43 Z2076 43) 57),Z3616,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z326 u5 5),Z1500,(R u52 Z2662 52),(R Z3923 u76 76)⟩,⟨Z710,Z1586,(R u121 Z3038 121),(R Z4031 u124 124)⟩,⟨Z954,(R u101 Z1890 101),Z3399,Z4152⟩,⟨Z1182,(R u101 Z2304 101),Z3716,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1227 120),(R u106 Z2374 106),Z3810⟩,⟨Z405,Z1533,Z2797,Z3948⟩,⟨Z768,Z1641,(R (R Z3181 u58 58) u64 64),Z4060⟩,⟨(R Z1036 u92 92),(R u37 Z1959 37),Z3512,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1313 u58 58),(R u121 Z2516 121),Z3864⟩,⟨(R u106 Z492 106),Z1551,(R u120 Z2887 120),Z3975⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1750 100),Z3247,Z4087⟩,⟨(R u21 Z1077 21),Z2009,Z3572,(R u21 Z1077 21)⟩⟩,⟨⟨Z173,(R Z1388 u92 92),(R Z2620 u59 59),Z3896⟩,⟨Z647,Z1571,(R u121 Z2935 121),Z4013⟩,⟨Z926,(R u100 Z1851 100),Z3322,(R (R Z4138 u112 112) u124 124)⟩,⟨(R u21 Z1131 21),(R u108 (R u106 Z2147 106) 108),Z3645,(R u21 Z1131 21)⟩⟩,⟨⟨Z335,Z1506,(R u37 (R u21 Z2720 21) 37),(R Z3927 u76 76)⟩,⟨Z720,Z1591,(R u57 Z3106 57),Z4035⟩,⟨Z968,(R u101 Z1896 101),Z3433,Z4158⟩,⟨Z1196,Z2325,Z3722,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1245 57),Z2428,Z3823⟩,⟨(R u65 Z443 65),Z1539,Z2823,Z3955⟩,⟨Z773,(R Z1654 u92 92),Z3204,Z4065⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1971 37),Z3521,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1336 u92 92) u122 122),(R u52 Z2554 52),Z3874⟩,⟨(R u106 Z505 106),Z1556,(R u120 Z2901 120),Z3981⟩,⟨Z894,(R u106 Z1755 106),Z3261,Z4091⟩,⟨(R u21 Z1083 21),(R (R Z2034 u36 36) u56 56),Z3579,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1392 u92 92),(R Z2642 u116 116),Z3911⟩,⟨(R Z670 u69 69),Z1575,(R u121 Z2939 121),Z4019⟩,⟨(R Z930 u81 81),(R u108 (R u100 Z1862 100) 108),Z3328,Z4142⟩,⟨(R u21 Z1144 21),(R (R u106 Z2168 106) u122 122),Z3663,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z352 u69 69),Z1513,(R u101 (R u85 Z2746 85) 101),(R Z3934 u76 76)⟩,⟨Z724,Z1597,(R u57 Z3118 57),Z4042⟩,⟨Z972,(R u37 Z1906 37),Z3439,(R Z4166 u124 124)⟩,⟨Z1214,Z2339,Z3746,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1219,(R Z2351 u42 42),Z3760⟩,⟨Z391,Z1518,(R u120 Z2790 120),Z3940⟩,⟨Z753,Z1606,(R u121 Z3144 121),Z4049⟩,⟨(R Z985 u81 81),(R u101 Z1933 101),Z3488,(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z89 1),(R u121 Z1271 121),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3835⟩,⟨Z462,Z1544,(R u120 Z2839 120),Z3963⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),(R Z3210 u122 122),Z4073⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),Z3546,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z146,Z1341,(R (R Z2591 u116 116) u122 122),Z3880⟩,⟨(R (R (R Z587 u11 11) u16 16) u44 44),Z1561,(R u120 (R Z2910 u116 116) 120),Z3990⟩,⟨Z906,(R Z1788 u36 36),(R u120 Z3299 120),Z4100⟩,⟨(R u85 Z1107 85),(R u120 Z2053 120),Z3613,(R u85 Z1107 85)⟩⟩,⟨⟨Z293,(R u85 Z1481 85),(R u52 Z2649 52),(R Z3919 u76 76)⟩,⟨Z705,Z1583,(R u121 Z2944 121),Z4027⟩,⟨Z941,(R u37 Z1880 37),Z3341,Z4148⟩,⟨(R u85 Z1168 85),Z2276,Z3680,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1223 120),Z2365,Z3776⟩,⟨Z402,Z1529,(R u120 Z2794 120),Z3945⟩,⟨Z763,(R (R (R Z1631 u16 16) u28 28) u64 64),Z3168,Z4057⟩,⟨(R Z1010 u28 28),(R u101 Z1939 101),Z3500,(R Z1010 u28 28)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1310 u28 28) u58 58),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3860⟩,⟨(R Z481 u42 42),Z1548,Z2850,(R Z3972 u112 112)⟩,⟨(R (R Z828 u76 76) u112 112),(R u101 (R u65 Z1703 65) 101),(R (R (R Z3234 u47 47) u59 59) u64 64),Z4078⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),Z3566,(R u85 Z1066 85)⟩⟩,⟨⟨Z155,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u52 Z2600 52),Z3885⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1566,(R u57 Z2925 57),Z4005⟩,⟨Z923,(R Z1817 u107 107),Z3318,(R Z4134 u112 112)⟩,⟨(R u85 Z1112 85),(R u57 (R u43 Z2080 43) 57),Z3618,(R u85 Z1112 85)⟩⟩,⟨⟨Z331,Z1501,(R u37 (R u21 Z2710 21) 37),(R Z3924 u76 76)⟩,⟨Z714,Z1587,(R u121 Z3040 121),Z4032⟩,⟨Z956,(R u101 Z1892 101),Z3412,Z4153⟩,⟨Z1187,(R u101 Z2310 101),Z3718,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1228 120),Z2375,Z3813⟩,⟨(R u1 Z411 1),Z1536,Z2799,(R Z3952 u112 112)⟩,⟨Z769,Z1642,(R (R Z3184 u58 58) u64 64),(R Z4062 u124 124)⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1961 37),Z3515,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1314 u28 28) u58 58),(R Z2537 u81 81),Z3866⟩,⟨(R u106 Z495 106),Z1552,(R u120 Z2889 120),(R Z3978 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 (R u100 Z1752 100) 106),Z3258,Z4088⟩,⟨(R u21 Z1078 21),Z2011,Z3574,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z174 100),(R Z1389 u92 92),Z2639,Z3903⟩,⟨Z648,Z1572,(R u121 Z2936 121),Z4015⟩,⟨Z927,(R u108 (R u100 Z1853 100) 108),Z3323,(R Z4139 u112 112)⟩,⟨(R u21 Z1133 21),(R u106 Z2150 106),Z3649,(R u21 Z1133 21)⟩⟩,⟨⟨Z343,Z1507,(R u101 (R u85 Z2736 85) 101),(R (R Z3931 u76 76) u112 112)⟩,⟨Z721,Z1592,(R u57 Z3111 57),Z4036⟩,⟨Z969,(R u101 Z1898 101),Z3434,Z4160⟩,⟨Z1199,Z2329,Z3724,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1248 57),(R (R Z2429 u107 107) u112 112),Z3824⟩,⟨(R u65 Z447 65),Z1540,Z2824,(R Z3958 u124 124)⟩,⟨Z774,(R Z1655 u92 92),(R Z3205 u122 122),Z4066⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1974 37),Z3522,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1337 u92 92) u122 122),(R Z2566 u58 58),Z3875⟩,⟨(R Z506 u76 76),Z1557,(R u120 (R Z2906 u116 116) 120),Z3983⟩,⟨Z898,(R u106 Z1758 106),Z3262,Z4093⟩,⟨(R u21 Z1085 21),(R u120 (R u100 Z2043 100) 120),Z3608,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1393,(R Z2643 u116 116),(R Z3915 u124 124)⟩,⟨Z671,Z1577,(R u121 Z2940 121),Z4020⟩,⟨(R Z931 u81 81),(R (R u100 Z1867 100) u116 116),Z3331,Z4143⟩,⟨(R u85 Z1156 85),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3665,(R u85 Z1156 85)⟩⟩,⟨⟨Z360,Z1514,Z2753,(R Z3935 u76 76)⟩,⟨(R (R (R Z746 u11 11) u16 16) u47 47),Z1598,(R u121 Z3132 121),Z4043⟩,⟨Z979,(R u37 Z1907 37),Z3447,Z4167⟩,⟨(R u120 Z1215 120),Z2343,Z3747,(R u120 Z1215 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
