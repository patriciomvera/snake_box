import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (lf 127005875298439) (lf 12953460897) (lf 15906676941)) (node (node (lf 110511187435657) (lf 13087506460) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 5436448837) (lf 2040055)) (node (node (lf 10537312389) (lf 136351522422836) (lf 10537312389) (lf 10537312389)) (lf 12282405033) (lf 2801746) (lf 3195139)) (node (node (lf 8191075032088930599054) (lf 15772467302) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557073053) (lf 193520556802128) (lf 3408183))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (lf 792726454291169416) (lf 15369609413) (lf 17114718415)) (node (node (lf 96217938927759) (lf 13087522846) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766697) (lf 7449747535) (lf 68727731888189)) (node (node (lf 18790686728) (lf 13087801408) (lf 18790686728) (lf 18790686728)) (lf 16711688361) (lf 16846135515) (lf 3522833)) (node (lf 123705863938201) (lf 35738356211759) (lf 7315693605) (lf 3522881))) (node (node (node (lf 10134560903) (lf 123154966773776) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 927851487757353094) (lf 140753462198480)) (node (node (lf 7674566190327676371080) (lf 15033172003) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282405043) (lf 53331750412305) (lf 210015244730478)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 12819325107) (lf 139103322218715) (lf 3408159)) (node (lf 55528894275589) (lf 96114251522628260181950494) (lf 127008828350631) (lf 3342673))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (lf 15906218125) (lf 647245) (lf 2056419)) (node (node (lf 29139004465171) (lf 126455112319016) (lf 29139004465171) (lf 29139004465171)) (lf 12685058213) (lf 15101206673) (lf 17249067257)) (node (node (lf 157232243359758) (lf 138551887888456) (lf 157232243359758) (lf 157232243359758)) (lf 68723839311917) (lf 140202833862875) (lf 3162411)) (node (lf 1026919682631049348) (lf 140200551768223) (lf 6778593321) (lf 3440993)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 680003) (lf 15906480301)) (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622121) (lf 7315628109) (lf 8389615707)) (node (node (lf 87421443301523) (lf 12214362166) (lf 87421443301523) (lf 87421443301523)) (lf 12953510041) (lf 2040033) (lf 3293443)) (node (node (lf 8191210140077751713934) (lf 16643981419) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100905971885) (lf 15101321425) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 1630279) (lf 140203773452463)) (node (node (lf 113810124955783) (lf 126454441230366) (lf 113810124955783) (lf 113810124955783)) (lf 12953460909) (lf 14966989007) (lf 14020088513050138345532)) (node (node (lf 10404224882845128286226) (lf 126456722931776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116998272919437480) (lf 14698569883) (lf 3293461)) (node (lf 123708011454617) (lf 69823350956079) (lf 129757741859012) (lf 3293511))) (node (node (node (lf 11208351879) (lf 136349106503696) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 44535120453641) (lf 140753461969072)) (node (node (lf 7674638256168252833928) (lf 1925155) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 12396576851988690042896) (lf 1720444884832075838)) (node (node (lf 86322065875085) (lf 16643981379) (lf 86322065875085) (lf 86322065875085)) (lf 16845856923) (lf 139103053766813) (lf 3178789)) (node (lf 125905692598437) (lf 106115691372719) (lf 1071983720075411622) (lf 3473751))) (node (node (node (lf 40134926016521) (lf 10201423896) (lf 40134926016521) (lf 40134926016521)) (lf 3288719375) (lf 12175328519692063703106) (lf 1859763)) (node (node (lf 29139004465157) (lf 138549740404776) (lf 29139004465157) (lf 29139004465157)) (lf 846776247694688404) (lf 679955) (lf 141304358772929)) (node (node (lf 88521357615255) (lf 15033262176) (lf 88521357615255) (lf 88521357615255)) (lf 68723570810909) (lf 140202833862815) (lf 3309867)) (node (lf 56628540153895) (lf 35738356260913) (lf 876643) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 3288670217) (lf 1728707) (lf 9298226494919463764140)) (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (lf 35737416572945) (lf 14832738501) (lf 17114833147)) (node (node (lf 100615582834823) (lf 125356540198966) (lf 100615582834823) (lf 100615582834823)) (lf 16711606425) (lf 2039961) (lf 3449251)) (node (node (lf 123705863954589) (lf 17046683755) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808194401697964) (lf 15101206689) (lf 3309887))) (node (node (node (lf 7231862348606289805445) (lf 83572547584016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318609442) (lf 6912860231) (lf 17248936173)) (node (node (lf 44533509398537) (lf 139648580960286) (lf 44533509398537) (lf 44533509398537)) (lf 12953460881) (lf 16040714439) (lf 141304224522429)) (node (node (lf 120407194837147) (lf 138551351017536) (lf 120407194837147) (lf 120407194837147)) (lf 1116998272785121432) (lf 68725987057755) (lf 3424537)) (node (lf 319523) (lf 69823216705567) (lf 129757741613220) (lf 3162443))) (node (node (node (lf 13356032135) (lf 86871619387416) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 13490512069) (lf 1007667)) (node (node (lf 12013707411) (lf 98967321215016) (lf 12013707411) (lf 12013707411)) (lf 33538661720085) (lf 123709085573265) (lf 9445881521099733975230)) (node (node (lf 121508719730829) (lf 17046683715) (lf 121508719730829) (lf 121508719730829)) (lf 35738222026781) (lf 139103322218701) (lf 3326245)) (node (lf 99517413499013) (lf 140200686117039) (lf 8121016421) (lf 3440987))) (node (node (node (lf 92918464454791) (lf 139648178307096) (lf 92918464454791) (lf 92918464454791)) (lf 4228243471) (lf 1925325) (lf 16712130791)) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (lf 170427993702438) (lf 1810643) (lf 17249050817)) (node (node (lf 122606352326799) (lf 139653010145376) (lf 122606352326799) (lf 122606352326799)) (lf 106115557187741) (lf 1008928926708908190) (lf 3244337)) (node (lf 88859811120685952352403462) (lf 175926223028272) (lf 1925347) (lf 3244397)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 11879653543) (lf 125907840344261) (lf 13503516619794991923246)) (node (node (lf 918828892453707908) (lf 98966650126366) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 15906480269) (lf 17114816699)) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (lf 12148088985) (lf 6241869907) (lf 3178761)) (node (node (lf 106113677910161) (lf 139654889193596) (lf 106113677910161) (lf 106113677910161)) (lf 1564735) (lf 15504023779) (lf 3408193))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 127007486189767) (lf 17248936113)) (node (node (lf 97316510998665) (lf 12885426211) (lf 97316510998665) (lf 97316510998665)) (lf 3959857203) (lf 16040714383) (lf 1153060609606779068)) (node (node (lf 102815008776339) (lf 15033172035) (lf 102815008776339) (lf 102815008776339)) (lf 12819341499) (lf 68725987057693) (lf 3244315)) (node (lf 29140078370853) (lf 69823216607263) (lf 61029808365607) (lf 3293515))) (node (node (node (lf 22541129293831) (lf 100065759117336) (lf 22541129293831) (lf 22541129293831)) (lf 11611185293) (lf 14027399365) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 15101206733) (lf 141304359002361)) (node (node (lf 8117414157133615939724) (lf 126457259802696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221977645) (lf 14832738461) (lf 3309863)) (node (lf 810742502202318980) (lf 140200551866527) (lf 8121016361) (lf 3342685))) (node (node (node (lf 92918464454789) (lf 98966515908636) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 1794243) (lf 16577781943)) (node (node (lf 10537345173) (lf 125356405981236) (lf 10537345173) (lf 10537345173)) (lf 12819292327) (lf 1810581) (lf 17248821441)) (node (node (lf 105014031999119) (lf 136354743648356) (lf 105014031999119) (lf 105014031999119)) (lf 139100906021021) (lf 1843297) (lf 3424565)) (node (lf 127005875314855) (lf 12953575585) (lf 68726792429613) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (lf 819750800968704134) (lf 9445602264933595480224) (lf 15906676909)) (node (node (lf 110512261177481) (lf 109961632350236) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 6241787981) (lf 2105593)) (node (node (lf 12147990677) (lf 138550545711156) (lf 12147990677) (lf 12147990677)) (lf 12282405017) (lf 22951903302) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 136354877866086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 23623114832) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 13758931077) (lf 17114718383)) (node (node (lf 113810124972175) (lf 109961766567966) (lf 113810124972175) (lf 113810124972175)) (lf 97318390276241) (lf 5436465167) (lf 1711436586065690716)) (node (node (lf 153933305774088) (lf 109964048269376) (lf 153933305774088) (lf 153933305774088)) (lf 16711688345) (lf 14832853147) (lf 3178773)) (node (lf 106113677893777) (lf 35738356211743) (lf 13134568224772871192612) (lf 3547567))) (node (node (node (lf 11208302727) (lf 125353990062096) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 1035941177349128326) (lf 140753462198448)) (node (node (lf 7674638247921714299016) (lf 15301640227) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 53331750395977) (lf 1720444884832075838)) (node (node (lf 33537051025429) (lf 15436636262) (lf 33537051025429) (lf 33537051025429)) (lf 12819325083) (lf 123709890977949) (lf 3440927)) (node (lf 88253503491431971867082756) (lf 106115691405495) (lf 131407143297191) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 876621) (lf 2056403)) (node (node (lf 15944596496389) (lf 11275165736) (lf 15944596496389) (lf 15944596496389)) (lf 12685058197) (lf 8265082710607389065360) (lf 141304358969537)) (node (node (lf 157234323775514) (lf 139651399532616) (lf 157234323775514) (lf 157234323775514)) (lf 68723839311901) (lf 123710025195679) (lf 3195179)) (node (lf 1368103) (lf 7084410014100092207262) (lf 8120770601) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 811075) (lf 139104127590605)) (node (node (lf 112709673787525) (lf 10469859356) (lf 112709673787525) (lf 112709673787525)) (lf 35737416622097) (lf 14027432133) (lf 8389615675)) (node (node (lf 100615582834835) (lf 13087719478) (lf 100615582834835) (lf 100615582834835)) (lf 16711688375) (lf 1843353) (lf 3326211)) (node (node (lf 88521357631641) (lf 16644923512) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971869) (lf 17248821471) (lf 3244349))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 876591) (lf 5302198343) (lf 131407143362735)) (node (node (lf 113811198828687) (lf 10604077086) (lf 113811198828687) (lf 113811198828687)) (lf 11879686289) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 10404369013426366930962) (lf 12885778496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1116998272919437464) (lf 16846119067) (lf 3326229)) (node (lf 123708011454609) (lf 69823350956063) (lf 129757741858980) (lf 3342663))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 4899528713) (lf 140753327751344)) (node (node (lf 1812111379) (lf 16643981347) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 14027448521) (lf 141304358756543)) (node (node (lf 103914386186381) (lf 16644595832) (lf 103914386186381) (lf 103914386186381)) (lf 9224227824150620029082) (lf 15101305037) (lf 3195173)) (node (lf 99517145063557) (lf 106115691372703) (lf 1108012517094375590) (lf 3490135))) (node (node (node (lf 40134926082057) (lf 15771828248) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 1695949) (lf 1728691)) (node (node (lf 10182728842672787832836) (lf 139649252048936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1499191) (lf 1794259) (lf 17249050873)) (node (node (lf 105014166282395) (lf 15772418144) (lf 105014166282395) (lf 105014166282395)) (lf 68723570745373) (lf 140202699612319) (lf 3326251)) (node (lf 56628540203047) (lf 1441187619047702576) (lf 1007723) (lf 3424613)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (lf 10920688686960707141640) (lf 1859779) (lf 1957999)) (node (node (lf 112710479093893) (lf 139648446742556) (lf 112710479093893) (lf 112710479093893)) (lf 11215841098488869093392) (lf 15906480325) (lf 16980599003)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 12953493673) (lf 16711950537) (lf 3514795)) (node (node (lf 88521357598865) (lf 17047576702) (lf 88521357598865) (lf 88521357598865)) (lf 9298023808194401697948) (lf 9445746397716005126304) (lf 3326271))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 1433773) (lf 5302181895) (lf 16040960209)) (node (node (lf 10035244958226898321416) (lf 11274616867) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 7084346957107568115856) (lf 13893165199) (lf 139104127525053)) (node (node (lf 102814874558611) (lf 139650862661696) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 53332555816989) (lf 3473689)) (node (lf 417827) (lf 34638307647519) (lf 1892455) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 10200834072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 14027399367) (lf 811091)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125476) (lf 14027448465) (lf 9445881521099197104318)) (node (node (lf 6936696433977169445004) (lf 17047249022) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311931) (lf 123709890863261) (lf 3211559)) (node (lf 125906229502117) (lf 140200686117023) (lf 6913040457) (lf 3178845))) (node (node (node (lf 110510650499207) (lf 86871887822876) (lf 110510650499207) (lf 110510650499207)) (lf 7449600047) (lf 1695939) (lf 16712130743)) (node (node (lf 10537312403) (lf 13087703092) (lf 10537312403) (lf 10537312403)) (lf 170428463505446) (lf 1728709) (lf 141304224555201)) (node (node (lf 105014032031895) (lf 126459138850916) (lf 105014032031895) (lf 105014032031895)) (lf 139101174472891) (lf 1144037465621479582) (lf 3326257)) (node (lf 100617059377319) (lf 175926223011888) (lf 2056427) (lf 3309933)))) (node (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (lf 11342766217) (lf 15369576645) (lf 17114718439)) (node (node (lf 1171471) (lf 100066161770526) (lf 1171471) (lf 1171471)) (lf 106114751783057) (lf 8707854109071898083468) (lf 16846119099)) (node (node (lf 153933305774088) (lf 138550679928886) (lf 153933305774088) (lf 153933305774088)) (lf 16711590057) (lf 8255152219) (lf 3211535)) (node (lf 123705863954577) (lf 35738356244535) (lf 1053968771944571074) (lf 3440961))) (node (node (node (lf 4764852231) (lf 100065222246416) (lf 4764852231) (lf 4764852231)) (lf 1925295) (lf 113812943986823) (lf 17248919761)) (node (node (lf 114908697043081) (lf 548899) (lf 114908697043081) (lf 114908697043081)) (lf 3557187603) (lf 8781650092566125265038) (lf 1139548160517701820)) (node (node (lf 120407194820755) (lf 15033983072) (lf 120407194820755) (lf 120407194820755)) (lf 12685107379) (lf 12839366271999406604316) (lf 3277083)) (node (lf 29139809902597) (lf 96111964126363120197550110) (lf 56631493189671) (lf 3342667))) (node (node (node (lf 22541666164743) (lf 105563317338136) (lf 22541666164743) (lf 22541666164743)) (lf 15906218149) (lf 13490495625) (lf 2023651)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 12148170917) (lf 14027432081) (lf 17249067261)) (node (node (lf 8117414155484147122316) (lf 13422649416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738221977629) (lf 16980353181) (lf 3326247)) (node (lf 1026919682631073957) (lf 105015642808479) (lf 6912811049) (lf 3318163))) (node (node (node (lf 110510650499205) (lf 100066027552796) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 1925339) (lf 1144050661371723958)) (node (node (lf 10268876933) (lf 126455917625396) (lf 10268876933) (lf 10268876933)) (lf 12282290327) (lf 1613973) (lf 9482770506747171569856)) (node (node (lf 122606218043535) (lf 138553766936676) (lf 122606218043535) (lf 122606218043535)) (lf 106115557138605) (lf 193520556802128) (lf 3506485)) (node (lf 127004935774343) (lf 17248559295) (lf 68726792233005) (lf 3309935))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (lf 1035923583082487942) (lf 1597507) (lf 16980484301)) (node (node (lf 110512261243017) (lf 123155772080156) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715618958) (lf 7315529805) (lf 2056315)) (node (node (lf 12147925125) (lf 139650057355316) (lf 12147925125) (lf 12147925125)) (lf 16711606453) (lf 2801734) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 138553901154406) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472861) (lf 193520556802128) (lf 3473719))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 368675) (lf 15369543813) (lf 16040714415)) (node (node (lf 113811198713999) (lf 123155906297886) (lf 113811198713999) (lf 113811198713999)) (lf 11879686313) (lf 7449731143) (lf 1711436586065690684)) (node (node (lf 1319065) (lf 123158187999296) (lf 1319065) (lf 1319065)) (lf 16711491737) (lf 14967070931) (lf 3227925)) (node (lf 123705863938193) (lf 69823350956087) (lf 125909316706469) (lf 3227975))) (node (node (node (lf 13355786375) (lf 126453501706256) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 1646665) (lf 130857723101360)) (node (node (lf 7674638256168252850316) (lf 15435874339) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 53331750395921) (lf 210015244730430)) (node (node (lf 51129237069845) (lf 876611) (lf 51129237069845) (lf 51129237069845)) (lf 16845889723) (lf 16980353243) (lf 3490079)) (node (lf 88255274378863047984037892) (lf 106115691405471) (lf 1108016365720846534) (lf 3408215))) (node (node (node (lf 22541666230281) (lf 125354526933016) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 647235) (lf 2056371)) (node (node (lf 29139004497941) (lf 15771959336) (lf 29139004497941) (lf 29139004497941)) (lf 12148056213) (lf 1728595) (lf 17249067233)) (node (node (lf 157234323775502) (lf 125359358771296) (lf 157234323775502) (lf 157234323775502)) (lf 33538661785629) (lf 140202833862863) (lf 3244331)) (node (lf 30239724216359) (lf 9371810785588751548590) (lf 893035) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 1614019) (lf 139104127590573)) (node (node (lf 95118293082253) (lf 15771861020) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605737) (lf 14832771277) (lf 8523833435)) (node (node (lf 87421443301511) (lf 109963377180726) (lf 87421443301511) (lf 87421443301511)) (lf 12282306713) (lf 2040009) (lf 3350935)) (node (node (lf 88521357631633) (lf 16912449643) (lf 88521357631633) (lf 88521357631633)) (lf 139100905906333) (lf 15101305041) (lf 3211583))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (lf 483363) (lf 6912811079) (lf 140203773255855)) (node (node (lf 927837190414786694) (lf 136350046027806) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460905) (lf 14027448463) (lf 139105067180221)) (node (node (lf 87421711769747) (lf 15772155968) (lf 87421711769747) (lf 87421711769747)) (lf 1116992775226982552) (lf 9224371956933029675162) (lf 3375385)) (node (lf 8265006124671624741008) (lf 34638576148511) (lf 125909249589412) (lf 3408201))) (node (node (node (lf 11208417415) (lf 139647641436176) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 5436416009) (lf 1007715)) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (lf 837769598330101906) (lf 114912858284177) (lf 9445881521099734106334)) (node (node (lf 121506572230797) (lf 16912449603) (lf 121506572230797) (lf 121506572230797)) (lf 1548349) (lf 16980386013) (lf 3227941)) (node (lf 125906229469349) (lf 140200686117047) (lf 1108016365720617126) (lf 3539287))) (node (node (node (lf 79791760605864921497911300) (lf 136349643374616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 1679555) (lf 1126035161941164210)) (node (node (lf 10182836931262867980292) (lf 100067638165556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1396149973036711974) (lf 1728659) (lf 141304224751809)) (node (node (lf 122606352326811) (lf 136354475212896) (lf 122606352326811) (lf 122606352326811)) (lf 95509714830349899919622172) (lf 140202699514015) (lf 3178801)) (node (lf 56628540137479) (lf 1441187619047702576) (lf 1941739) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 1613893) (lf 69826438291535)) (node (node (lf 112711552966797) (lf 10603487262) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783081) (lf 13758931085) (lf 16980598971)) (node (node (lf 100615985488007) (lf 12214689846) (lf 100615985488007) (lf 100615985488007)) (lf 12953493657) (lf 136354475868312) (lf 3547567)) (node (node (lf 106113677910169) (lf 138555109113976) (lf 106113677910169) (lf 106113677910169)) (lf 9298010295745849426076) (lf 1859683) (lf 3350935))) (node (node (node (lf 1006706695) (lf 86871082516496) (lf 1006706695) (lf 1006706695)) (lf 1532077) (lf 6912794631) (lf 16040960177)) (node (node (lf 10035389090457605750796) (lf 12080021539) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1466419) (lf 16040845519) (lf 1153060609606910172)) (node (node (lf 120407060603027) (lf 13422362691) (lf 120407060603027) (lf 120407060603027)) (lf 4228358203) (lf 68725987057741) (lf 3490073)) (node (lf 811043) (lf 69823216672815) (lf 7449927751) (lf 3244363))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 114912455614601) (lf 679987)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (lf 1387141674136125460) (lf 14027432137) (lf 9445881518900173848766)) (node (node (lf 8117288054694580748428) (lf 123158724870216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33539064504349) (lf 139103322218653) (lf 3227943)) (node (lf 125905692565637) (lf 105015911309471) (lf 6913040425) (lf 3277149))) (node (node (node (lf 110512261111943) (lf 10469269532) (lf 110512261111943) (lf 110512261111943)) (lf 7449468943) (lf 1794255) (lf 17114783975)) (node (node (lf 12147925139) (lf 109963242962996) (lf 12147925139) (lf 12147925139)) (lf 1396149973036711974) (lf 1728661) (lf 17249018081)) (node (node (lf 122606218076311) (lf 15301697636) (lf 122606218076311) (lf 122606218076311)) (lf 103916399665309) (lf 1144037465621381278) (lf 3375413)) (node (lf 127005338443943) (lf 12953575613) (lf 1941613) (lf 3211631)))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 11879653541) (lf 13490495621) (lf 16040911055)) (node (node (lf 9961593105864873598982) (lf 105563719991326) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12953460911) (lf 1695823) (lf 9372081034554964132026)) (node (node (lf 18790686740) (lf 139650191573046) (lf 18790686740) (lf 18790686740)) (lf 16711590041) (lf 12765696388745191374874) (lf 3293455)) (node (lf 123708011454623) (lf 35738356244511) (lf 1876069) (lf 3473729))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 127007083520135) (lf 17248919729)) (node (node (lf 114910844559501) (lf 1597475) (lf 114910844559501) (lf 114910844559501)) (lf 3959873587) (lf 1712209) (lf 1153060608667254972)) (node (node (lf 120409073901723) (lf 15301640259) (lf 120409073901723) (lf 120409073901723)) (lf 12685107355) (lf 12839492372788972978204) (lf 3293467)) (node (lf 55528894308389) (lf 96114251527134608856891438) (lf 61029808136231) (lf 3178833))) (node (node (node (lf 40133852209159) (lf 10201096216) (lf 40133852209159) (lf 40133852209159)) (lf 12684992653) (lf 14027399305) (lf 2023635)) (node (node (lf 15944596496403) (lf 123156577386536) (lf 15944596496403) (lf 15944596496403)) (lf 12148170901) (lf 15101206729) (lf 141304359002337)) (node (node (lf 8117414157133615890572) (lf 15772221512) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311925) (lf 139103053652125) (lf 3457321)) (node (lf 1026915284316102788) (lf 140200551833775) (lf 8121000009) (lf 3375457))) (node (node (node (lf 110512261111941) (lf 105563585773596) (lf 110512261111941) (lf 110512261111941)) (lf 11745419407) (lf 1053962173398220994) (lf 2039929)) (node (node (lf 12147957909) (lf 12080472116) (lf 12147957909) (lf 12147957909)) (lf 9076653868811560468630) (lf 120960373522580) (lf 3162371)) (node (node (lf 122608365592727) (lf 139653278580836) (lf 122608365592727) (lf 122608365592727)) (lf 106115557138589) (lf 193520556802128) (lf 3522869)) (node (lf 127005875364007) (lf 12953559217) (lf 13429720636300764741676) (lf 3342703))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 1035927981531652230) (lf 581699) (lf 16980484269)) (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 5167947789) (lf 8523849851)) (node (node (lf 6641530511650192507012) (lf 105565330604086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953510057) (lf 1843401) (lf 3260675)) (node (node (lf 8191210140627843072142) (lf 139653412798566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 103915996946589) (lf 15101321437) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (lf 876589) (lf 8412634141899923931268) (lf 140203773452495)) (node (node (lf 96217938911367) (lf 125354929586206) (lf 96217938911367) (lf 96217938911367)) (lf 106114751766673) (lf 14027448519) (lf 1711436586065559612)) (node (node (lf 32437673631771) (lf 125357211287616) (lf 32437673631771) (lf 32437673631771)) (lf 864791196094234776) (lf 14967070875) (lf 3277077)) (node (lf 123708011454621) (lf 35738356146207) (lf 130307497435301) (lf 3260743))) (node (node (node (lf 10134610055) (lf 15771762704) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 5436416071) (lf 1153052362329948336)) (node (node (lf 7674638256168252850312) (lf 876579) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550856883) (lf 53331750363153) (lf 210015244632126)) (node (node (lf 51131384569877) (lf 1597547) (lf 51131384569877) (lf 51131384569877)) (lf 12550824091) (lf 14832853149) (lf 3522847)) (node (lf 99517413531813) (lf 140200686117051) (lf 1108016365720846502) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 876623) (lf 1859795)) (node (node (lf 29138736029701) (lf 136350717116456) (lf 29138736029701) (lf 29138736029701)) (lf 103915996881045) (lf 745555) (lf 17249067201)) (node (node (lf 1288063580369010702) (lf 126458870415456) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 68723570810925) (lf 123710025097375) (lf 3260715)) (node (lf 30239321546759) (lf 1581121) (lf 909419) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 3288670247) (lf 1630403) (lf 139104127393965)) (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 15906513101) (lf 8523833403)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 16711606441) (lf 1646745) (lf 3416479)) (node (node (lf 106113677910173) (lf 16913358972) (lf 106113677910173) (lf 106113677910173)) (lf 7084401006900703232156) (lf 17248821469) (lf 3277119))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (lf 876603) (lf 4899528711) (lf 9372022478413690945710)) (node (node (lf 44531361898505) (lf 138549069316126) (lf 44531361898505) (lf 44531361898505)) (lf 11879653521) (lf 14966972615) (lf 141304224653533)) (node (node (lf 102815008792731) (lf 136352327729216) (lf 102815008792731) (lf 102815008792731)) (lf 1116998272919339160) (lf 1810525) (lf 3408153)) (node (lf 303139) (lf 69823216705591) (lf 1062975421309026468) (lf 3457353))) (node (node (node (lf 13355901063) (lf 85772107743256) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 12101424440460528091144) (lf 1007699)) (node (node (lf 10403094675) (lf 17046683683) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 15101206735) (lf 9445881521099734106302)) (node (node (lf 103914386137229) (lf 16913031292) (lf 103914386137229) (lf 103914386137229)) (lf 35738222026805) (lf 15101304989) (lf 3309861)) (node (lf 125905424130181) (lf 106115691307167) (lf 9076870067985174806694) (lf 3359067))) (node (node (node (lf 84122371432583) (lf 138548666662936) (lf 84122371432583) (lf 84122371432583)) (lf 7449468967) (lf 1794253) (lf 17114800375)) (node (node (lf 10268876947) (lf 105565196386356) (lf 10268876947) (lf 10268876947)) (lf 170428463505458) (lf 14698569875) (lf 17249050849)) (node (node (lf 122606352326807) (lf 138553498501216) (lf 122606352326807) (lf 122606352326807)) (lf 106115557187765) (lf 1144037465621479630) (lf 3211569)) (node (lf 88859811084653856798556166) (lf 175926223028284) (lf 1958123) (lf 3178861)))) (node (node (node (node (lf 106662426886276) (lf 3219847) (lf 106662426886276) (lf 106662426886276)) (lf 11342766245) (lf 13758963909) (lf 69826438291503)) (node (node (lf 918828891648401540) (lf 92369580261406) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524493969) (lf 15906611405) (lf 17114816731)) (node (node (lf 711652314142883974) (lf 15772074038) (lf 711652314142883974) (lf 711652314142883974)) (lf 16711688373) (lf 1794139) (lf 3383707)) (node (node (lf 123705863954585) (lf 139654620758136) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808193998979228) (lf 6913040483) (lf 3375425))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (lf 1925293) (lf 98531217785703672605851654) (lf 17248936145)) (node (node (lf 10035389090457605734408) (lf 12214255651) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3691421747) (lf 14966972559) (lf 1153060609606910140)) (node (node (lf 120409073885339) (lf 13423370312) (lf 120409073885339) (lf 120409073885339)) (lf 4094124059) (lf 53332555702301) (lf 3522841)) (node (lf 1351717) (lf 69823216672799) (lf 6912794663) (lf 3260747))) (node (node (node (lf 13745036271623) (lf 98966247473176) (lf 13745036271623) (lf 13745036271623)) (lf 12684992677) (lf 13490512009) (lf 1666398938913718322)) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (lf 1387137825643986964) (lf 114912724066449) (lf 9408965512754617893054)) (node (node (lf 8117414157133615939732) (lf 125357748158536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 16980353229) (lf 3260711)) (node (lf 125906229436549) (lf 140200551866551) (lf 8121016393) (lf 3293533))) (node (node (node (lf 84122371432581) (lf 92369446043676) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 1925327) (lf 17114783927)) (node (node (lf 86321931657349) (lf 123157382692916) (lf 86321931657349) (lf 86321931657349)) (lf 12282388647) (lf 1810629) (lf 17249018049)) (node (node (lf 122608365592731) (lf 15772450916) (lf 122608365592731) (lf 122608365592731)) (lf 139100906021045) (lf 1144036915530023070) (lf 3391797)) (node (lf 100616656707719) (lf 12953575601) (lf 68726792429645) (lf 3244399)))) (node (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (lf 11342749833) (lf 125907571875973) (lf 16040911023)) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (lf 11879702673) (lf 5436465223) (lf 2072701)) (node (node (lf 153933305774088) (lf 12885450816) (lf 153933305774088) (lf 153933305774088)) (lf 12953395353) (lf 14967087323) (lf 3457297)) (node (lf 88521223381137) (lf 69823350956091) (lf 7315693637) (lf 3506497))) (node (node (node (lf 9597689991) (lf 109960827043856) (lf 9597689991) (lf 9597689991)) (lf 128655344124076) (lf 127007486173319) (lf 15906513073)) (node (node (lf 6493974569610265067656) (lf 13422362659) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691405331) (lf 53331750412361) (lf 2089087)) (node (node (lf 981886983952621714) (lf 15302418532) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845873339) (lf 15101305051) (lf 3359007)) (node (lf 55528894341157) (lf 96114251527134608856825886) (lf 13208364209366475784230) (lf 3293521))) (node (node (node (lf 13745036271621) (lf 13087473688) (lf 13745036271621) (lf 13745036271621)) (lf 15906349229) (lf 936859236700815496) (lf 2023603)) (node (node (lf 29138736029715) (lf 125355600674856) (lf 29138736029715) (lf 29138736029715)) (lf 99517816152213) (lf 14027399313) (lf 141304359002305)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 35738221912093) (lf 9298167940976811278492) (lf 3522857)) (node (lf 1026919682362613892) (lf 140200551833759) (lf 8120999977) (lf 3408225))) (node (node (node (lf 92919001391241) (lf 10469531676) (lf 92919001391241) (lf 92919001391241)) (lf 16040452263) (lf 1679437) (lf 3080313)) (node (node (lf 99516339626117) (lf 15772057652) (lf 99516339626117) (lf 99516339626117)) (lf 12953510069) (lf 22951903302) (lf 3187075)) (node (node (lf 7010483411371519295630) (lf 15435915366) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139101174472885) (lf 23623114844) (lf 3359031)) (node (lf 127005338427527) (lf 17248559293) (lf 16980484325) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13fa4cdc3a307dd 0x10c427f499d885a 0x1aec2ad888e933f 0x1f824d0c34d06b6) (w 0x15fc3f0c731101e 0x269634386c49347 0xf4411f49a7876e 0x193c36243c7878e)) (q (w 0x1fa640e87e89353 0x26ae38b87c30a09 0x26be09089ad8e5a 0x1f0a4d8c495012d) (w 0x209c3bf49b3904e 0xbbc4dbc72d136b 0x206a4dcc2b7023a 0x26f63ef89bb903a))) (q (q (w 0x14d44dfc57f0d46 0x79417649c18bee 0x1d940e28231076a 0x1c0c37f87050e92) (w 0x171a4e1c0090dfa 0x4fa4e2c65f0cd2 0x271e0aa815d067a 0x14044e4c9b30e59)) (q (w 0x1b1432882ee9397 0x1c4c4158787139b 0x273e3e387cb0e22 0x27462b3856308f9) (w 0xbba4e9c6550a01 0x1a4435a49d5856e 0x2766413882493af 0x1a9c36289db9032)))) (q (q (q (w 0x39416a49dd8d0e 0x278632a835b13bf 0x23523abc7f90ead 0x275a4f1c92f064a) (w 0x17fc47c49e58db2 0xc5446a49e79206 0xf3c11f49e98632 0x143447a43c5878a)) (q (w 0x248a4f6c90113d7 0x27c649789ef8a1a 0x27ce288850f12bd 0x21b44fac50d10c1) (w 0x143c47a49f793e6 0x2094413880893f3 0x1b7c35c49fb8cfe 0x67449749fd8d22))) (q (q (w 0x1e624ffc96d115a 0xc8c4f14a01903a 0x1b8c36c89309407 0x26643768932940b) (w 0x17fc4eb4a05940a 0x24cc504c927140f 0x281c46f4a0b9262 0x1eca503c8eb11d2)) (q (w 0xc7c4734a0d902e 0x22924f1c9e31406 0x2372501c1a9032a 0x1a4435c4a0f8a16) (w 0x284e1bf89fc9423 0x209450ac8270fb9 0x1c5c4008656942f 0x28661f0823e9003))))) (q (q (q (q (w 0x142c50dc50f12a9 0x1de64078778943b 0x26544cb86df125d 0x26d43ba4a05940a) (w 0x106c2ff85a8943f 0x288e28789229443 0x289646a830d120d 0x2894184831f11a5)) (q (w 0x2154183885a944f 0x1f0a513ca2710b2 0x28a627f8a15942a 0x1e7c515c7e50fc5) (w 0x1dda517c583145b 0x1ddc16b4a319402 0xc844364a338e1e 0x28d64f1885510b6))) (q (q (w 0x1f7a51bc64f0d81 0xc4c42d4a39903a 0x1ada4f4c9e910aa 0x25dc11f4a3b8d22) (w 0x243251ec1c7039a 0xe943624a3f8a1e 0x290e41387969483 0x2592522c6dd1421)) (q (w 0x26d43cb4a478ba2 0x292e0c5817e9493 0xb5a150c2a1047d 0x1b041e04a4d856e) (w 0x1af2527c6510572 0x29241f84a518bfe 0x19fc389881094a7 0x1f6c3dc47e38fc6)))) (q (q (q (w 0x295611884690ed2 0x17bc52bc623047d 0x296e1b9838314b3 0x190a52ec0f5002d) (w 0x29862ff8a5f8c46 0x1dae118870d0ed5 0x298e3bb881d1015 0x299e5268a658cfe)) (q (w 0x1ae2534c9a909fd 0x1a5411f4a6b8716 0x29be0c5889694db 0x29c6468830d11d9) (w 0xc64539c30311a5 0x20743bb4a7194e2 0x252e4a5801694eb 0x15762ae86050d79))) (q (q (w 0x173253bc7e50ef5 0x8fa53cc1f90cf2 0x290c41243d787ae 0x6840c588a49487) (w 0x29f6407880c94f7 0x1a343624a7f8f36 0x2a0e2ff86409503 0x190a542c6930a59)) (q (w 0x1da41184a878bfe 0x2a262a68a448ed3 0x5a545c9a90a01 0x29241f748a19142) (w 0x1c5c3bf82f0951b 0x1de63bc881e8eff 0x14e41b486a705aa 0x203c40f4a8f81ca)))))) (q (q (q (q (q (w 0x2a4e3bc86a69523 0x1a9a52ec10514b9 0xc1442c4a958a72 0x23b254cc857152f) (w 0x2a6654c8311063a 0xfba54dc3a505d9 0x2a341764a9d8f2e 0x280440d4a9f874a)) (q (w 0x15ba550c3ef1403 0x5fc2578aa38a4e 0x106c2d64aa5830e 0x2aa634d866c954f) (w 0x2a4c1694aab89d6 0xb52549c3690a72 0x6244284aad8caa 0x11a450687f4955f))) (q (q (w 0x2ac61d48a0d8c32 0x1c4c41587cb14d1 0xbb43c187870e22 0x203c3e34711874a) (w 0x13fc3e3c82b0e27 0x194432a8a411567 0xd6c1f947118e22 0x2ad60c3818d109e)) (q (w 0x214455bc3ab07e1 0xd245574ab5956a 0x13944d4866d0756 0x1c5c3e1882509fe) (w 0x8fc1598ab50f2e 0x1924320828704aa 0xbe417b83e710d6 0x216417d830f03fa)))) (q (q (q (w 0x78c33887111532 0x2abe10c8648904b 0x1b5417c827b0406 0x2096338882510e2) (w 0x1e0a55ac6910d99 0x2ae64158783901e 0x192255dc6c505da 0x824185820304ee)) (q (w 0x1a0c4128a3510b6 0x1a441848258cfa 0x1d944038702957b 0xe2411f4abf8012) (w 0x14c42bf4ac186ee 0x2b1629a857a9587 0xb4a563c9bd0d4d 0x12bc4124ac9856e))) (q (q (w 0x143422084b3094e 0x170c0288429081e 0x182c2d448258b82 0x2b3630585aa9597) (w 0x8fa567c2b705d9 0x1b12568c379071a 0xd0c1f24ad3942e 0x1c2a1f2c1870302)) (q (w 0xb1406c470b8e1a 0x2b56163866c8e1b 0x1e1c3e5c7e50f95 0x2b6634386a695af) (w 0x161251cca390eed 0x28b41f749bd937a 0x15fa56ec57f15b7 0xd342014adf9452))))) (q (q (q (q (w 0x2a8655086a695c3 0xb54518ca3107dd 0x129c304847c95c7 0x2b9620786490c86) (w 0x1902563cac70afd 0xf8a573c64904aa 0x2b5c2824ae98642 0x2bb634b857095d7)) (q (w 0xc841f183410cd9 0x2b9c308434184f6 0x14941a04aef8c82 0x80c36684af0ae2) (w 0x2ba21a0c05104f6 0x9ec10183410d32 0x864572434180a2 0x80c2f98697047e))) (q (q (w 0x1434220452580a2 0x1b34578c4af15d3 0x9ec1a083d90a4a 0xd060288579081e) (w 0x149613b82190405 0xd04578caf10da9 0x2bc21a0c051081e 0xd0417c8af1881e)) (q (w 0x17042e180510ce2 0x2bce34c823e8683 0xfcc57aca010d49 0xbc257cc35d15ef) (w 0xadc2828afb95ae 0x2bfe286890c95fb 0x1104580c4a70c91 0x80c13b8b038a1a)))) (q (q (q (w 0x2c16028840f0616 0x9dc581c40f1605 0x236a583c0510406 0x1ac4d74b098a1a) (w 0x2c364f888d51617 0xfca587c4290cfa 0x17d457b4b11850e 0x129c3248641050e)) (q (w 0x27b41ae8ae90b86 0x2bde028840f0cfa 0x1902589cb0b11a1 0x192257ccaf90bea) (w 0x129c5898af9050e 0x2c3c57b84450882 0x103c3438b07060a 0x170c58280510852))) (q (q (w 0x1434585896295ef 0x2bde2148af711d6 0x2bdc57cc2191605 0x56a57bc5c300a2) (w 0x1c5439b4b0581b6 0xd0457b88248e6f 0x2bde25e85848683 0x1c0e38287030011)) (q (w 0x48a382c4e30c81 0x14ac06c4b079346 0x19242478610961f 0x4bc0c14b138c86) (w 0x2c5e0328120962b 0x191258cc76b0ff9 0x12f43224b1b8bea 0x1d7e38a875e963b))))))) (q (q (q (q (q (q (w 0x8fa3c4c7150f11 0xe643614b1f83ea 0x1c5638a877c9643 0x1a8a3becabf0461) (w 0xb2c3364abf8bea 0x1d963b282309647 0x8fa3dac7b508d1 0xdd411f436f86de)) (q (w 0x28043554b25870e 0x1b843758998964f 0x80c34a8ad49653 0x2b9c13b8219047e) (w 0x4c42964b2b8c92 0x2cbe34b856b165b 0x2cc63bb881d0e5d 0x1eba599c18d0191))) (q (q (w 0x35c16647af8ffe 0x2cd63288a4081af 0x20da59bc08902b9 0x16aa59cc06b00ce) (w 0x19443624b3b8c1a 0x2cfe4db8120967b 0x1bf637f86fd0011 0x1d7237fc3b705e5)) (q (w 0x17cc579475d8ffe 0x2d062b586d695e7 0x1cc25a1c13108f9 0x2d163cd8731901e) (w 0xbca5a3c2c70695 0x1a443674b498746 0x2ba62078ae89697 0x2d362e180511605)))) (q (q (q (w 0x9cc30c839f1631 0xb5a58cc6c10d8a 0x2d460918b4f9662 0x229a5a9c0630245) (w 0x1e5c1f94b558bc2 0x1ae43e1834d0e2e 0x139433184f109fe 0x110423b84a71656)) (q (w 0xa1c0288429081e 0x19c42e185c10a1a 0x10a433e8b0d169a 0x170c0288af9104a) (w 0x170615b82f089e3 0x13c418585251605 0x113a278c5c300a2 0x258a38bc4fd082a))) (q (q (w 0x1bac27847c38a1a 0x2be63ee857e89e3 0x2c0e281865505e1 0x140a586c4250b59) (w 0x1a0c5804b2b8caa 0x14420784410b86 0x4825a6c50d04ee 0x2d661f98b57968a)) (q (w 0x80a5adc06b0241 0x14418d8b4d060a 0x2d760738122969b 0x55a5afcafd1235) (w 0x2340624b61825a 0xb5432886a696c7 0x1c3e38787771036 0x1dde39a8a7705a9))))) (q (q (q (q (w 0x160a048c09102b9 0x31240dc505142a 0x28a42c14a778556 0x2d9637b89309453) (w 0x221a5b3c21107e5 0x56c4394b698bc2 0x2db6035887696d7 0x25f25b7c0db09f9)) (q (w 0x23ac4b18b718bc2 0x13b4164866c96e7 0x14c42738ade96eb 0x2de609680d896ef) (w 0xf6436b4b7b81e6 0x2d7e0f18b5e96fb 0x2d7c1878b0b11d1 0x1a0c1a0890312c2))) (q (q (w 0x13c441284290872 0x14440288ae9169a 0x13c603b80c08683 0x55a412c6eb0c91) (w 0x33c0c04b4d8262 0x28c651882d296bf 0x19b25bfc369158d 0x15ea1a4c349068e)) (q (w 0x2242784b818986 0x2e0e19e839089e3 0x2b25bec69916f9 0xa441f940ad84fa) (w 0xbd456b8502970b 0x2e1e32784fe85eb 0xe5a1b7c37b06dd 0x2ba21bdc393046a)))) (q (q (q (w 0x9ec5784393895e 0x25ba1cbc0510406 0x2b945794af18a12 0xb525c4c5f30d2e) (w 0x29241794b8b943e 0xe4c3664a4987e2 0x7d402885251712 0xe4e33885c3072e)) (q (w 0x12bc220845315cd 0xbe436786d515e6 0x103c338839303fa 0x25c21c9c5c300a2) (w 0xd041c983978a12 0x60c2598b428727 0x2d0e20789d1030e 0xe4c3708341072d))) (q (q (w 0xe5e1b183f28727 0x190a5c4c3ab0d89 0x14125c6c649091e 0x2ac0c24b8f885a) (w 0x2e4e05080c69723 0x2e5633885990b95 0x2e5e006800b022d 0x20fa5ccc08d02b9)) (q (w 0x8fa5cdc06b00ca 0x29525cec3710702 0x29725cfc6150c2e 0x16642e34a5d881e) (w 0x1fae40787ea9743 0x23cc47f89d11131 0x1fb63ff87ec901f 0x172a4e8c0a10509)))))) (q (q (q (q (q (w 0x20325d1c1e30852 0x2a46353880d9522 0xd2a5d2c9b31011 0x153435e4ba7825e) (w 0x2eae30985c49753 0x25625d6c12f02ad 0x2ec62f18baf8bb2 0x1b3a5d9c5ff0d6d)) (q (w 0x19d42e78bb58cc2 0x2ee626e8648976f 0x225ddc4990131 0x2840c3470b8e16) (w 0x2efe04f80c6977b 0x1b1a1ebc3dd07ad 0x17d43234bc19486 0x1e863d187a09787))) (q (q (w 0x14025e2c4e10191 0x2f1e3438b890f8e 0x2fa5e4caf30d9d 0x16a25e5c0430092) (w 0x8fa5e6c6010832 0x2eaa5e7c38306e6 0x8e41ca4bab8852 0x16642e243958466)) (q (w 0x1d1e3d1874697a3 0x2e225e9c6870d85 0x29fc1f84bd58d0e 0xd8c43d4bd78cfe) (w 0x188c5794bd99236 0x28645edc6d50da2 0x286633a861b16fa 0x1ad45eec6610b5d)))) (q (q (q (w 0x8fc1ec86d097bf 0x196436a4be195e6 0x9640ee46d38da6 0xac4d846d58052) (w 0x2b602480ac9363 0x18ba34ec5f30d39 0x103c221462f8bde 0x166e209859a8887)) (q (w 0x109a220c40f0881 0x17b43084427881a 0x35e1a380d68c23 0x7c21a3c5e50bf9) (w 0x6c40f741f18362 0x10de203843683df 0x18620e1c1af0385 0x6bc0e245fd8bce))) (q (q (w 0x13c60cf84f0838b 0x2d0a30cc23715c9 0x14e45bf4ae58322 0x2dfe2f38b9e9687) (w 0x270a527c2b7149d 0x1c2400449c3835e 0x1c0638080088e13 0x8c2004c7070011)) (q (w 0x1d8c11847078ec2 0x8c63b382308ec3 0x11a23b1c7b108d1 0x1edc23447678f66) (w 0x1ece3dc84688f63 0x1472234c7bb08d1 0x1f4428e47b78f9e 0x1ee640186568a3b))))) (q (q (q (q (w 0x1cfa32bc8050cad 0x209c3db473f904e 0x1ee640e87b88f6f 0x1cd238fc7ff0e3d) (w 0x1f943a247358fca 0x1c863d187208e8b 0x1d8a383c8150e0d 0x205c3a54763902a)) (q (w 0x1c0640b87008e97 0x1d9a3b0c8170ec1 0x201c3924767902e 0x1d36403874c8e4b) (w 0x1e923aac8070ea9 0x1fe43d347a3900e 0x263fc80088f4b 0x1ec2118c7f90461))) (q (q (w 0x1f6c38e47a78ff2 0x1ca63ed87288e3b 0x1ea239ec7db0e79 0x1f6c3df47a98fb6) (w 0x1eee3ed87d68f63 0x1eca384c7db0e11 0x1e543c947b38fb6 0x1d463ca87508f27)) (q (w 0x1caa3adc7950eb5 0x1e543b9472b8f2a 0x11ce23980168ee7 0x5a208c411002d) (w 0x22f400b440d881a 0x1efe4a380168f2b 0x5a202c405002d 0x104c00b440f881e)))) (q (q (q (w 0x11b623680168827 0x5a23cc479002d 0x24fc00b47cf91b2 0x1f5e49b80168fa3) (w 0x5a3edc921002d 0x254c00b47e5929e 0x1ffe48580168ff3 0x5a401c943002d)) (q (w 0x24ec00b480590be 0x20564798016900f 0x11f200bc881002d 0x3c23e4015802a) (w 0x4e009847c801f 0x11f62f185df12ad 0x1df615d82b90ef9 0x205e16c82d50376))) (q (q (w 0x3c00980151295 0x42c4a5481d9316 0xe8c177410b8222 0x209e33c85ca8223) (w 0x1e24177485f83f2 0xa941c74881905e 0x1af435a864b0d2a 0x136432048bd8bfe)) (q (w 0x97c35c48d98c02 0x242e1db89d491e7 0x248633f8a7f07dd 0x23ea49bc35b0756) (w 0x190a49dc8f5085a 0x10bc381493f8c36 0x250e280850509d2 0x25f24a3c2b70221)))))))) (q (q (q (q (q (q (q (w 0x24324a7c9630bba 0x21e24a9c9110bba 0x24325cfc35d06c6 0x23e25f1c8a30746) (w 0x25825f2c8f50bba 0x19fa5f3c97b0bba 0xd8c4cd8a7f94fe 0x180c0fa8af297d3)) (q (w 0x186c49f86cf0b8e 0x171a5f5c5990cea 0x166430d8bed83f2 0x156c35e4bef8cee) (w 0x2fce2ad86b897e3 0x29b25fac6d502b9 0x95635e86b904aa 0x8fa536c6910da1))) (q (q (w 0x48a153c2a70536 0xb0c5d34bf781c6 0x20ec0d1887a97f3 0x2ff650b857e97f7) (w 0xbba5ffc2bf05dd 0x1a5435c4c018caa 0x1c9e00487269807 0x21f2602c5330afd)) (q (w 0x1ae2603c83d031a 0x3743844c09892e 0x4c00a87da9817 0x79c1784c0d801e) (w 0x3c00987f8981f 0x1ec0644c119326 0x1cc5df4c138112 0x30561e98402977f)))) (q (q (q (w 0x1cb260bc3b10d89 0x27644e64c1993b2 0x27363f387dd0f12 0x17942f586a51319) (w 0xefc118878e9837 0xac2134c1d866a 0x57427e8495183f 0x17ac3514c218206)) (q (w 0x309634586a69847 0x309e6098bbf1295 0x30a6133826b0d85 0x30ae133826b0d8d) (w 0xcba616c6df1475 0x3052617c2e90582 0x17f43604c158dce 0x30ce383876c9863))) (q (q (w 0x1ef626487630f79 0x29b24e8c3db13a1 0x1dcc2344c3587be 0x99c13282f28ee7) (w 0x308e2f28c2284cb 0x305261bc3531849 0x1c9c0764c398332 0x1c9e0c78c1481db)) (q (w 0x1dc261dc7371025 0x186c32447718e06 0x30fe25f87b4987b 0x1c0c3ea80dd0a79) (w 0xf12620c7b50f4e 0x199435c4c438c0e 0x179c3604c4585d2 0x1a3c3624c478bd6))))) (q (q (q (q (w 0x1bc44994c49873e 0x1b9c4cc4c4b8db6 0x592625cc4b1262 0x1b4a134c26704d2) (w 0xd341f74c4d8c36 0x314625086c0989f 0xe7c1f74c538b06 0x315e017840c98ab)) (q (w 0xfba62cc06b0245 0x1f4262dc353073a 0x317600780150026 0x1f9262fc61b0dad) (w 0x63c09f4c61820a 0x2fd65fa8c2e827f 0x17f2606c92d1819 0xe9c1f84c638fee))) (q (q (w 0x319e34786c298cb 0x2ad2634c55b10e5 0x181c51d4c6b8c42 0x312637c38918db) (w 0x2c82638c0a309a6 0x1b6c5084b218c26 0x1ecc3f983469423 0x31d63fe85fc98e7)) (q (w 0x192a63bc7e10241 0x171a621c4031886 0xd4c62a4c798c36 0xa24146876898ab) (w 0x187c0fe85c698f7 0x31fe36d8c6e98fb 0x32063cb89d90d89 0xf02613c18d184d)))) (q (q (q (w 0x198436b4c838f1e 0x321e1b1888e990b 0xfba644c7a107dd 0x322e1a88c819902) (w 0xfba646cc4914a9 0x257a647c7310f36 0x324e4bc8c918bc2 0x1b1a5a2cb450245)) (q (w 0x2f041f84c9593b2 0x325e34a86ba9783 0x26d44ec8b3505dd 0x1b9c1e38bda966b) (w 0xa741e38bc89933 0x20725e4c6e70552 0x1fec2fe4c9b8aae 0x2cfe59f82f2993b))) (q (q (w 0x100a64fc5d51305 0x310a650c2b10332 0x1bc415884df0332 0x2f2430d8b8c9887) (w 0x1b02651c6e70c36 0x9fc11f4ca58c26 0x198434a85cb0b8a 0x329e35e86b90c0e)) (q (w 0x2072654c3991351 0x269a655c4cb09aa 0x1bfe37f8cad9572 0x134c2af818d0181) (w 0x1ada657c4750146 0x12843de4cb18d2a 0x2ff65fe89a49967 0xfc265ac61f0b99)))))) (q (q (q (q (q (w 0x181c35b4b45968a 0x244265bc23f1582 0x1a1c5634cb98bc2 0x32f60098c569977) (w 0x258a65fc00f084d 0x19842e34cc18bc2 0x330e370861b0d9a 0x331636686610b89)) (q (w 0x1b84661861b0682 0x14e41b18aa09987 0x2bd657a83ee9543 0x248a663c9b705e5) (w 0x3042664c9270bc2 0x1f72608c993002a 0x28b42bf4c95992a 0x46e39a811a9997))) (q (q (w 0x15fa666c6d91475 0x12c436b4ccf8a5e 0x334e262858499a3 0x8fa66ac5390afd) (w 0x1cb266bc2a9053a 0x31bc1e34cd98efe 0x48c3f0858298df 0x40c082801699b7)) (q (w 0xba436a815299bb 0x1e5c4da82ee99bf 0x338e1f7865119c3 0xe8c672c3631542) (w 0x280650083f299cf 0x2cd266ec0f519b9 0x9fc1014b35874a 0x24a2674c5cb0b8a)))) (q (q (q (w 0x166a675c9270baa 0x1e5c1f8459b8be2 0x2922676c3a5166a 0x30246664a4983d2) (w 0x33be515857e9813 0x1b02678c5210d39 0x1b0250bc57f142e 0x18845774cf38d0e)) (q (w 0x33d6047815c95df 0x275a67bc6230d9d 0x31267cc6050aae 0x1b3a67dc29f0142) (w 0xba267ec62307c2 0x236a67fc6d50cd6 0xc044884d018bba 0xa2c6324d0391be))) (q (q (w 0x3416249842698cb 0xa4a683c3a302c9 0x1541104c339866 0xe840f582ec9a13) (w 0x1c240f682f09a17 0x340446f4d0d8ed2 0x343e3f1857e9a03 0x1912688c5d111c1)) (q (w 0xa3c1f94d138c36 0x249c2ee89229a2b 0xe4e1c985c69a2f 0x346633786bf0b8a) (w 0x110268dc35d0d49 0x28ac4084d1d895e 0x34863f783469a3f 0x13f2691c4c70b05))))) (q (q (q (q (w 0x8404c4d258b4e 0x110a010c0c5018e 0x19dc5a54d27895e 0x42408687ce9a53) (w 0x34b637786b49a57 0x1102697c5ff0d69 0x180c1e34d31894e 0x19d430d8bc89a67)) (q (w 0x34de2fa85b09a6b 0x140269cc6010c95 0x28542804d3b8c9e 0x347c2c14d3d8afe) (w 0x35063438b429a7f 0x8126a1c64f158d 0x3516028827f0b86 0x23826a3c6df1695))) (q (q (w 0x34f26a4c8db0bae 0x35365638d4b8c9e 0x3224dec9bd0d55 0x13ac27e4d4f811a) (w 0x180c0e985aa9aa3 0x17141a085c69aa7 0x35562cc85aa8683 0x16a26abc9b30a01)) (q (w 0x8045ca4d598b32 0xe142ad89fc9ab7 0x2b4e569857e9abb 0x357e33885990681) (w 0x29b26b0c9430f69 0x5d40aa4d638cde 0x139c69e416f82de 0x1b0a6b3c5311acb)))) (q (q (q (w 0x19fa6b4c68713f6 0x35ae2818ba5974a 0x20226b6c409080e 0xbbc33f8d6f936a) (w 0x19b26b9c2b71ae3 0x39408e4d758b32 0x48403588d69aef 0x142449c4d798636)) (q (w 0x35f61d289ce9af7 0x1b4a6bfc51110b9 0x26cc27f4d818c46 0x3616404867e9b07) (w 0x19fa6c3cd6d1291 0x13842c94d8994fa 0x317a6c6c6ef1b17 0x10e42e24c5f8cea))) (q (q (w 0x364636d86b89b1f 0x1b326c9c5df1279 0xfba6cac6750c36 0x204c33f4d9786ba) (w 0x102420385029b33 0x36762b286d29b37 0x204433f4d9f8c42 0x368e12d81d89b43)) (q (w 0x366a6d2c3850d79 0xe1435c4da79366 0x18842b686d29b53 0x36b62ad86ba9b57) (w 0x1a446d7c3830d6d 0x202c33f4db18c1a 0x36d62cc8aa69b67 0x4726dbc69119f9))))))) (q (q (q (q (q (q (w 0x101c07285031392 0xc8c42e49c98812 0x272618b88f11392 0x36e66bc850d1269) (w 0x36e26b1c6d91ac5 0x102428187cd0e6e 0x14444a44db9880e 0x33841f74dbb9ada)) (q (w 0x36f614883f099c3 0x29026dfc7971335 0xadc32b4dc18d0e 0x102e343840b0812) (w 0x58c32bc7450f0d 0x16aa6e1c1110746 0x370448f4dc58bfe 0xe14528893c9b8f))) (q (q (w 0x235c43f85e10ab6 0xe9448f83211392 0xadc20582ef129a 0x1e2439b8d7911e2) (w 0x217427f87cd0f96 0x102420389350a22 0x36e46bf440b8a1a 0x1b3c3308d1890ff)) (q (w 0x1e2417783990c36 0x23c415b85030f9a 0x101c205895110fe 0x2532205c6710812) (w 0x20b437586f71b8e 0x102420384ff0f96 0x21fc370895090ff 0x16aa205c9090816)))) (q (q (q (w 0x19c090487f85c2 0x272620d85a89213 0x21726bcc2af0c91 0x1cdc22683250242) (w 0x1f742c18d9b0f9a 0x176c46b8d9b1366 0x102c4a0850d126a 0xadc16a440b9af6)) (q (w 0x35c63288d709af7 0x206a205c40b1b0d 0x1cd46d04d7f889a 0x153c2c94da18242) (w 0x69c1be81569b73 0x37262b485929b8f 0x29026e5c2ad0c95 0xfca6e6c68713f6))) (q (q (w 0x17fc6584a7f94fe 0x373e30d86409963 0x14b26e8c5990b59 0x1b4a6e9c5610d2e) (w 0xbba6eac4a90956 0x376615b8dd7874a 0x1c426edc35d05a5 0x23c064471183d2)) (q (w 0x357a6efc4db1bbb 0x132c3244de18c36 0x190a6f2c6251bc7 0xadc4ef4de78956) (w 0x1c96392878a9bd3 0x36da3c5c18f02ad 0x22ec6194db78db6 0x106c6ac4c33928a))))) (q (q (q (q (w 0x37b631286429bd7 0x2a726f7cdd50c8d 0x368c2d44a9d86b6 0x37c63338da38b5a) (w 0x1ad26f9c6ef14a1 0x37d634885ff0db6 0x37de2a686dd13ad 0x762635c56518d5)) (q (w 0x180c2d54df984b2 0x37f62cc8a209bf7 0x1b9423584cf15dd 0x37fe4e982f095df) (w 0x2c945fcc3d917f1 0xaac14f823f15e6 0xa8614a82a09c03 0x2b4430f82990c85))) (q (q (w 0x19d42e24e038d7a 0x381e33c8ad49c0b 0x382630d86750b99 0x382e1d783b514a9) (w 0x95c706c02f03b1 0x19842d58e0f8b52 0x1bac2ff8a510d6a 0x384e2cc885e9c23)) (q (w 0x1af270ac44513e1 0x325a70bc3850de2 0x201264bc23f15a2 0x21ac0078013002a) (w 0x2d7e0668b5e9c33 0xbba694c3d71a51 0x386e4d989b513a6 0x1ad412f8339047d)))) (q (q (q (w 0xb741664e1d8d72 0x1df416a42dd81a2 0x1a1c1b48a948efb 0x387e1b386a6952b) (w 0xd9c169824b0d55 0x140a710c9bb14ea 0x1e244d982f1007a 0x10da711c8131012)) (q (w 0xe945454e25893e 0x6bc0d98dda9c4f 0x38a628788be9bb7 0x2e9428089fb1351) (w 0x143445f4e2b8756 0x14e41b18ac69c5b 0x323e647811c9c5f 0x38c6035842d135d))) (q (q (w 0x2d1603282911689 0x1912719cc3b0245 0x7f45d04e3589ba 0xc142ec88ca9743) (w 0x2e8271bc3011166 0x19e42ef88c30c3e 0xc144658e37118a 0x233271bc3011166)) (q (w 0x14bc55f4a219442 0x33cc4674abf8b52 0x5271cc6130c36 0x18043ca823f0d36) (w 0x2a9c2d481d703a6 0x80471b88c90836 0x16642e284390b8e 0x22fc33c85df1186)))))) (q (q (q (q (q (w 0x232c2ec88c50bc6 0x38de18088b3060a 0x19b471dc4e509fd 0x38e42e284291c6e) (w 0x176446285990cf2 0xc0445985df1186 0x288416083051196 0x19fc40489b313b2)) (q (w 0x23142ef88c30b32 0x22cc2f188bf0bb2 0x288618288cb0602 0x48a51bca370a01) (w 0x17fc6aa4e3780ca 0x22ca71ec1cd1c73 0x74c59d4e3f8bc6 0x4840358e2c9c83))) (q (q (w 0x214c17887870e6a 0x22dc0d981b1063a 0x38b618d88b31442 0x390e30d86751695) (w 0x1aea722c67f1195 0x2ae43614e47869a 0x6cc0d882f09573 0x19fc40987891c93)) (q (w 0x22dc7168e4b9196 0x131c2c24a219442 0x32d60fa8cb49c5b 0x3936373861b1625) (w 0x171c727c4b10881 0xc7c71f88ca9ca3 0x38a46ed88b90646 0x38a651088b514ea)))) (q (q (q (w 0x38fe0338c771a45 0x394e5108ddb1169 0x217a72ac41b09f9 0x166455f4e579ca2) (w 0x2314461841b1caa 0x178c2ec85df117e 0xb5c45988cb01b6 0x26ec0d783070616)) (q (w 0x288445a87b909ca 0x394c45c81b3036a 0x34cc49f4abf94ea 0xc847224d3397d6) (w 0x39645ad88b29cb3 0x396e28688ca9cb3 0x396445f850d1c89 0x1e1c4da87351012))) (q (q (w 0x22e455f88b705e2 0x6c471488531ca6 0x33ba55fca750366 0x19fc16988110d42) (w 0x6bc0d985071182 0x378a350ca21116a 0x1a8472d4de38c42 0x34d43738d328d43)) (q (w 0x231445988c31172 0x175c2f185dd1ca6 0x37844624d339192 0x37862f085db1186) (w 0x142446083211166 0x38a46ed88b89c53 0x1a8445f8d331196 0x1a1c4678a21116a))))) (q (q (q (q (w 0x3912350ca75157e 0x378445f4abf8616 0x34ce284850d1182 0x10542158c51089d) (w 0x23143f78d590ec6 0x17842ed88c3068e 0x89428688bf00d6 0x12242fa88c71176)) (q (w 0x2b6440086a50a32 0x6cc69988cf0d0e 0xd7441487ad036a 0x376c38a88230eea) (w 0x1a84405867f1196 0xc3c4598a21116a 0x2afc45c867f1196 0x22da227c6a11016))) (q (q (w 0x6cc0d8844f05e2 0x39120d8c6a10f02 0x6c4429880b0a22 0x186c68c41b18d42) (w 0x19fc53182d6889f 0x288445a81af0366 0x1eb62ad88748d43 0x1eb47084abf8d72)) (q (w 0x178408f88c301ca 0x1cd428688bf00d6 0x214c4598e490f0e 0xc2c1918321116e) (w 0x6c44668a21116a 0xd341ad8abe8647 0x1ae41a682d28f5b 0x156c71388cf0d22)))) (q (q (q (w 0x20bc08e80e510ea 0x1e2453a87350f96 0x6cc72487810f0e 0x233451088b5035e) (w 0x13dc6ac4abf8362 0x34ce70885ff18a3 0x17842ed88c3118a 0x143445f88b31442)) (q (w 0x214c55f88b7061e 0x22e40d888cd0a22 0x198c27e43238646 0x23343758322957f) (w 0x28cc3c043238362 0x28843d688b49467 0x376e53282d28f5b 0x2e4a6f0c623179d))) (q (q (w 0x3912714c07f052e 0xc8c7254e458646 0x17d42d188c29c97 0x13f435e8a51082a) (w 0x1eb443a86630ab6 0x6bc18488b906b6 0xd3451088b5036a 0x105606d81b1119a)) (q (w 0xc1b6872501d5 0x8961168225000e 0xb4c16b841510a5 0x204c40587150fd2) (w 0x22d40d781b31c8a 0x8b672588b71442 0x214a1b6c3ab07dd 0x51c2bf44158a16))))))))) (q (q (q (q (q (q (q (q (w 0x8960d882250e4b 0x6cc273868d0f71 0x120c29e4853836a 0x214c2c1857f1187) (w 0x1cac3ec86db119e 0xb4c112835b01d6 0x202c40887151456 0x2304350867f1026)) (q (w 0xc0d9822d082a 0x6c446681af000e 0x288445a83231196 0x2b9433c8bd08007) (w 0x1e542eb8115118a 0xac24a88bf084e 0x13f41cc86130a0e 0x193c27289a90d82))) (q (q (w 0x276419188cb1192 0x6c4466855b1012 0x204c3c48e49116e 0x1a1437787ac800f) (w 0x202c0da80070f72 0x6440ab812d02ba 0x36c0d888cd0ab6 0x204c38a82d3069a)) (q (w 0x21d40d981af0cfe 0x288445a86a101ca 0xc8c4658e2b112a 0x15fc46080078006) (w 0x232c33f88111456 0xc1c45941b58646 0x26d472488b70bc6 0x89619188cb0eea)))) (q (q (q (w 0x5743318c1f09f9 0x21d435c8a510aba 0xb4c06d80e5069a 0x141c45f822505ae) (w 0x288445a81af0366 0x23342a686f30006 0x2d3c6bb42258362 0x8940d3887501ca)) (q (w 0x288445a81af0366 0x343c46042258006 0x232c0da88b9044a 0x127c5c341b58646) (w 0x1d8c20acc53045b 0x160c46184830fa6 0x214c4d989d91456 0x39440588091022))) (q (q (w 0x231c45d86a10cfe 0xc51088b50362 0x6d60da83231196 0x22e224ac6791741) (w 0x6d44608225000e 0xc8c53288ca800f 0x89625e8582836b 0xd3443a855b1b21)) (q (w 0x6d416b82d301ca 0xc00388cf0d22 0x6c446681af0366 0x18ba001ca21116a) (w 0x1e321864b0956 0x6be30284d90c95 0x19b20d8c3850ab9 0xd2406b81310d3a))))) (q (q (q (q (w 0x6d63098b1c8367 0x36c2191cdbb10b9 0x1b6c721455d8dbe 0x6c637881b08d43) (w 0x330a395c2b11871 0x19c41a047958cea 0x1eb63388d748683 0x2bba429c6911811)) (q (w 0x312c505485d88ee 0x225633a8ca290eb 0x32ba459c6e718dd 0x11d42ba48b588d6) (w 0x196c2e645738ae6 0x1b6442945758b92 0x173623888948b93 0x214e2ec85df12e5))) (q (q (w 0x225647380831091 0x22de47380751295 0x22e600180e31815 0x1af462286631a49) (w 0x40c1c5855b0d72 0x22fe00a8cbc9177 0x87422c86490c4a 0xbc24981dd084e)) (q (w 0x1a4c12d84fd047e 0x1af42f986630d2a 0x40c1c58a6b188a 0x2ec46a448c18ab6) (w 0x2e6c55e8860918b 0x23260e082d6918f 0x362a465c6dd1569 0x294446048cd8dca)))) (q (q (q (w 0x233e2ad838b0dd6 0x1af23f9c7b10fe5 0x15146064a0b8926 0x18745608ca70aae) (w 0x37fc0f185750c3e 0x1cb433889b51366 0x26bc09089290852 0x241c496806b0bb6)) (q (w 0x37fa510c6eb060a 0x27c2532c9b51366 0x216c33e88d51442 0x29ae2e989269443) (w 0x2886288831b1441 0x30d255ec4e90a05 0x30cc3b84ae58cee 0x31723b8c0030526))) (q (q (w 0xe2435e4aef92ee 0x177c47543898c0e 0x2e8668f8584963b 0x2974604c45109f9) (w 0x307e15f82f09817 0x2612619c42709f9 0x18a42ba4c358bae 0x285650a85049873)) (q (w 0x2ad2622c6130509 0x154c2c94c5d8db2 0x2a4433f4c6f89b2 0x2e461f08b909523) (w 0x1b0a651c68d0d81 0x1eac21b4caf9ae2 0x330e36e8ae4997b 0x15fa68fc66709f9)))))) (q (q (q (q (q (w 0x2c62692c5830906 0xc5bf4b198006 0x205e001881696ff 0x2237ec0030df9) (w 0xc38040098006 0x1c2e001870a8e03 0x1c22381c0030e05 0xc3b447098006)) (q (w 0x1dae001876a8ed3 0x1c1a3b2c0030ec9 0xc3b047078006 0x8c600182308ec3) (w 0x32324a1c0031285 0xc52a4c8d8006 0x31ee0018c7a94ab 0x3b2620c0031881))) (q (q (w 0xc60e40ed8006 0x34360018d0c983b 0x382a6a4c0031ac1 0xc3be4d618006) (w 0x1df628f85708007 0xa1c6c5c4bd0c95 0x36c625f8a549b23 0x36ee1d58b3d15c5)) (q (w 0x7ba705cd2508d1 0x244a721c7090eb2 0x1f52722c9110ba2 0x392646187a78f4e) (w 0x1f4c461814502c5 0x160c69284a10ec6 0x1e5c39f85e70afe 0x1da239fc79f1456)))) (q (q (q (w 0xa3c52a48c38e12 0x369c39f4e4b8f7a 0x2a046dd83ef0f2e 0x1cfe1d586c7134a) (w 0xeac39f8c89105d 0x96c12786448e7f 0x1b437e87189913 0x714384874e80db)) (q (w 0x31763378c5c8e33 0x369e3378671130d 0x540078013100d 0x1c2c2344dbb92d6) (w 0xfcc1cd8c7a9ca7 0xf9c4f44e5987de 0x396c2ea88669cb7 0x219443588b30d42))) (q (q (w 0xdfc34886df1766 0x396e2a28e189167 0x216272ec1a30805 0x397e1cc83cd13aa) (w 0x185c1da8ab9159d 0x5b40ae4ab983d6 0x1244505416d82b6 0x282e0de82d68923)) (q (w 0x5726f0cde11a8d 0x15d2730c26104be 0x1f4c29d4e63963e 0x7c38c47638ec6) (w 0x241238cc2d305aa 0x1a9c328868705aa 0x8cc11c838e8fa7 0x399e1eb86d69ccb))))) (q (q (q (q (w 0xd2a734c10509f9 0x173a735c6610cd2 0xab44724e6d83f2 0x39ba738c5df1cdf) (w 0x17b44e44e738bc6 0x1142204e758be2 0x2fb633c8bec9cef 0x171273cc4290ae9)) (q (w 0x315c73dc5c700a2 0x17c42f78e7a9cfb 0x1ed43d184369cf7 0x1e8e2ec8e6e886f) (w 0x2b3a737c5d91315 0xac43824e7f83d2 0x17b423b84710bde 0x1e8e3d1898a8e0b))) (q (q (w 0x190422c85090e09 0x17b42f786f70b52 0x2572382c7a30be2 0x1c144bb47a39cea) (w 0x1b8c33786ce8e0b 0x1c142ea88e49d03 0x3a0e39a8d768e0b 0x1c123d1c7a312ed)) (q (w 0x39ec2204705855a 0x17bc742c5c51cf7 0x260433885f108ee 0x144c4b54e878e0a) (w 0x17c42f78e870682 0x1b3a289c7051302 0x1c2c65e47058cea 0x3a1e34386a2997b)))) (q (q (q (w 0x173c744c4290a09 0x36b44464e8b8cf2 0x39cc4c5488d931e 0x39c45774e738a26) (w 0x262c739895d1cea 0x11c423b847b0a26 0x16ac70685a888e3 0x144e27487b888f7)) (q (w 0x19023dcc6751a8d 0xd044b586f509c2 0x351e2f885ed0bde 0x25da738c5e312b9) (w 0x39c67388e750bbe 0xacc6a3898b11ca 0x351e238823b046e 0x29fa739cd7d0a09))) (q (q (w 0x28f42d54e75869a 0x17b411e823b12ee 0x17bc5f6423b8be2 0x2cf41764a3d8be2) (w 0x204c404878913b2 0x351a5f6c67f05db 0x30042814e8d8432 0x26cc40987891d1f)) (q (w 0xd6c4464e919012 0xd342f685f306ba 0x26cc4ec8a68911b 0x262c1d2867f1012) (w 0x29a633a86711326 0x39b25f6c3a517d9 0x39b62f885ef0cf2 0x262a749c5ef0ae9))))))) (q (q (q (q (q (q (w 0x3814338899317da 0x245c74981e30b8a 0x24b42f885ef1cda 0x171a5f6cd4708e2) (w 0x28f448b8e8d14d2 0x17bc6a38bed0852 0x29a6238892d0be2 0x2c462388b111259)) (q (w 0x29a44c085d10475 0x1e844468b1097db 0x23fc4098471125a 0x70a446c67f17da) (w 0x139c27f41c3803e 0x17442eb87a29623 0xc6c2ad838e8f47 0x8dc66686d90d6a))) (q (q (w 0x11c42f6823d0be6 0xc3c4ea8916846f 0xd741f68797136a 0xc6c36788ff0732) (w 0x19bc14385ef0be6 0x8dc4c78471125a 0x9cc52a42378dc2 0x223411b898a847b)) (q (w 0xd3c1ac876a846f 0x33b4187891697db 0x262c238892d050e 0x8de11b8993111a) (w 0x9e0ac802702ad 0x29a4238c5db1301 0x143411b88e512ba 0x351e0dd82d2911b)))) (q (q (q (w 0x39ba736c36114a9 0x23945348981111a 0x1d343b24237846e 0x17c42f685aa911b) (w 0x17b411b864294d3 0x2a344ea4e6f8bde 0x3a3634386a4951b 0x1b1a749c6f71cdd)) (q (w 0xe946be89d31102 0x3a5e3758e6e9d2b 0x260274cc6e11cdd 0x25ac4ae83410ba6) (w 0x17c42f785090a1a 0x25741a084709d37 0x17bc284850d12d6 0x3a6c11d88e50be2))) (q (q (w 0x160c51c82d28477 0x19b432282b5097a 0x17cc28484f312d6 0x263c1ae82370bde) (w 0x16a4749892d1d2e 0x29a40db85ed0be2 0x8ec47f8e9b12ee 0x274c2de8aba8477)) (q (w 0xe9474a8d7d1ce6 0x19cc4c0891708e3 0x264c343823b0ce2 0x263c749892d1d32) (w 0x14c45bf423b9d2e 0x23fe0db82d88be7 0xfc24bbcccb07e5 0x274c4404a6996ae))))) (q (q (q (q (w 0x370455dc9cf1103 0x6f41694b57874a 0x39c06f8d0c9997 0x3a5e1a682d49d27) (w 0x262c69fcd3f0cfd 0x8dc32284bd0476 0x25ac74cc5ed0bde 0xb4a74dc92d0df2)) (q (w 0x18543604e9d8572 0x39be74d8e6e8c2b 0x3a6e11d85d71315 0x11dc2f78e7b1c09) (w 0x260433a84450be2 0xf9c2bc86fb1d36 0x39be11d8e6f0d3e 0x19142708909108d))) (q (q (w 0x1cdc11b85ed0bde 0x262c4b5867f1026 0x1c1c3f748478476 0x21ac73788468fdf) (w 0x21ae25e8d3e908f 0x8dc2f685ef0c8a 0xb240898b7a9cdf 0x38d44b54b7b89da)) (q (w 0x17bc423895d1d32 0x17bc32182370bda 0x25aa423c2370bda 0x211c4c786ef1cde) (w 0x17bc321823b1316 0x1dba11bc2370bda 0xa4c031805d0e02 0x211e1cf8c668bdb)))) (q (q (q (w 0x1c0a4aec0610e11 0x1a924b5c76503ce 0x11024c7c68b06ae 0xdc5814c67809e) (w 0x1d843a94e358072 0x39ee1cc83ee9cdf 0x1da2737ce6f03dd 0x369274cc3a9073e)) (q (w 0xbca74dc6f30aaa 0xac0ae4e9f83c6 0x1c6412182d28057 0x20244ec89a49d43) (w 0x2952752c67f1d47 0x274c0884ea78942 0x3aae29a8cd29d53 0x3aa756c39b0ec9))) (q (q (w 0x3a12757c6fd0e46 0x17c423b85ef0cea 0x2b3c10582d288ef 0x1e843c4871507da) (w 0x17c62608a548bdf 0x262a742c1e10441 0x8da738c23b1ce2 0x2cd44c94eb18a1e)) (q (w 0x19fc4048eb108ee 0x39c44728a3d122e 0x8ec4c587a31302 0x8ec18f892c8477) (w 0x8de73888e5046e 0x330a11dc05b023d 0x10d428144778ad2 0x146c40047a38e16)))))) (q (q (q (q (q (w 0x23962528cf28a37 0x1b94369491789fe 0x17e4352492d87be 0x262e3c683be9303) (w 0x264e35d86850d81 0x229251ec68b0d49 0xb62661c18f034e 0x6fc16c4e7186b6)) (q (w 0xd844c04eb186b2 0x21bc45988709303 0x8042e548b390ae 0x17ac2f488009d67) (w 0x6e41ac82d88bd3 0x305e3478c169d6b 0x270a75bc68d08d1 0x270e0de82b70372))) (q (q (w 0x1b1275cc09f00a5 0x381275dc68f066a 0xbf275ec61b0b32 0xe144834ebf8cee) (w 0x8dc1eb4ec190f6 0x16c275fcebf07af 0xd5c74e4ec38bfe 0xe741d387649d3b)) (q (w 0x16be35985ae9d8b 0xfaa04ec2710139 0x194435141438286 0xfae3748dc884e3) (w 0x240a504ca091261 0x241447c8dc99bea 0xd3447f8bde9d8f 0x295a47fc5ff14a2)))) (q (q (q (w 0x196c5ed8ab50672 0x17fc76185a904ae 0x295e11b86911766 0x21ca5edc6931821) (w 0x1bc44924197832e 0xa46fc4ec98dde 0x391e72382d49bf3 0x3b2e0dc836505b1)) (q (w 0x31e2766c61b0e09 0x1b4263cc6750b32 0x16a2767c677079a 0x1bbc4874ed18cc2) (w 0x19d431488ca9da7 0x3b560a383ee9197 0x23e447d89e71ab1 0xf1e11b83c69daf))) (q (q (w 0xf1211fc237047d 0x8dc58943c5846e 0x2b4611b8ad09627 0xdba592c2371649) (w 0x8dc5ce436f846e 0x286611b8a18973b 0x2b025e7c237179d 0x8dc5f04ac1846e)) (q (w 0x3e11b800e97c3 0xa9a12ac23704a9 0x8dc00942a7846e 0x5611b80148027) (w 0x329a621c2371885 0x8dc5e44ca7846e 0x32de11b8cb69793 0x32fa64cc2371931))))) (q (q (q (q (w 0x8dc66b4cbf846e 0x34d611b8d3499af 0x34a270ec2371c39 0x8dc1504d29846e) (w 0x380e11b8e028543 0x325a700c2371c01 0x8dc45f4c97846e 0x393611b8e4c917f)) (q (w 0x398a733c2371ccd 0x8dc58f4e63846e 0x8de11b8de0963f 0x21426f0c24d1ac1) (w 0x3b665018863033a 0x1da276dc00f1029 0x186c7024edd8742 0x3c00a87fe9dbf))) (q (q (w 0xa7c30f89d09dc3 0x543f24ee383fa 0x5400988029dcb 0x63c4194ee7801e) (w 0x140a603cc070332 0x6744394ee98852 0x3b6a661ccc3110a 0x37ea76dc0150026)) (q (w 0x180c2d84eeb8392 0x543e74eed8392 0x33f45f04eef801e 0x36061f08d809de3) (w 0xf8411f4ef39582 0x3bde1ae86aa9deb 0xb4a77cc0390a05 0x4c7724efb8ca2)))) (q (q (q (w 0x90c1f64ee5801e 0xd3c1ac87689dfb 0x3c0677d86a69dff 0x295a781c42f0a05) (w 0x65c4424a578db6 0x64c419419794f6 0x67c41a48338316 0x21da419c83310e6)) (q (w 0x3bcc508483594de 0x28405f4a6f8db6 0x3bce02b812094f7 0x3c1614c82a5047d) (w 0x4bc11f4f078442 0x5740ab808d1e13 0xf5411f4f0b95a2 0x22cc42d4f0d87b6))) (q (q (w 0x12bc25886cc9167 0x12d42b84f0f8886 0x3032788ca6d1696 0x5a789c56b0ada) (w 0x3c5600780150026 0x23da78bc2570d79 0x15b46dd4f198602 0x6fc1694f1b8ad6)) (q (w 0xa943214f1d86b2 0x4c7774f1f8c36 0x3b860098ee09ddf 0x8fa790c3c3047d) (w 0x7ba791cad1175a 0x307c5ff8f2584da 0xf261e48f209e4f 0x3c860898115100d)))))))) (q (q (q (q (q (q (q (w 0xb4a78ccf19121d 0x133c2c94f298496 0x8fa796c6ef1e57 0xfb2797cf0d162a) (w 0x17fc7684c299852 0x2194798cd2f1da3 0x1d543da4f3390de 0x18be265862e9e6b)) (q (w 0x252a79bccd70805 0x387279cc1150226 0x643844f3b87ba 0x3cfe0e48b3a9e7b) (w 0x252a633c61d18cd 0x171a7a0c109021a 0x2bcc5fc4f438c3e 0x159c40e4bf9847e))) (q (q (w 0x3d1e2b38f2c9e8b 0x1acc14c86250c8d 0x15ac40e4f499582 0x3d363778d2e9e97) (w 0x229a7a7c1090ffd 0x206a7a8c7d10212 0x1b8c4c34f538862 0x9bc3614f559252)) (q (w 0x3d662ba89829eaf 0x1b5a7adc6211039 0x10642d84f5d8c5a 0x159440e4f5f8c02) (w 0x15b47a54f618ac2 0xe043118b129e97 0x2c7c7a14f63973a 0x3d963308695047e)))) (q (q (q (w 0x15d2614c3a91851 0x107c2d84f678c26 0x196c2d64f69839e 0x3d3e0868f4e9ed7) (w 0x3db608681090ff1 0x1f927b7cb310239 0x30727b8c113022a 0x3dce1788c1d84da)) (q (w 0x1fbc1a34f7593aa 0x2c561ec8b148fdf 0x5527bbc3db05f9 0x10c47294f798262) (w 0x10a47b34e53886a 0x223644681c49ecf 0x1cbc3e28ef9023d 0x17c3848e989df3))) (q (q (w 0x2f061458bc09ef7 0x3b727bec4410b9d 0xf845a54edd8736 0x37127bfc6750c52) (w 0x3e0e7a68f818cc2 0x8fa14ac29504a9 0xbf433482c71e86 0x22fa7c2c6791e1a)) (q (w 0x3cc434984cf09b2 0x22f67a68f83117a 0x59a570c39915c1 0x2b4465341678256) (w 0x1cb408e4f83996a 0x15ac2b68ee09f0f 0x3e2e56886b89f13 0x270a7c6cca50681))))) (q (q (q (q (w 0x2bec28049c38376 0x8fc3158e1895f7 0x12bc25385929f1f 0x3e4e02584409f23) (w 0x18ac25a84b907c9 0x15762ae83c687cb 0x1a4436784b514d9 0x393e7278ce88c57)) (q (w 0x3e5621481e31729 0x3b6a7cbc34d05b1 0xc2c4764f998a3e 0x1c5416c4f9b862e) (w 0x3e7e30e85749f3b 0xf1a7d0c9c305ad 0x95c0ec4fa38c0e 0x3e9e51088ee9f4b))) (q (q (w 0x335c7d4c61d0c91 0x1a4c34a881d1956 0x3eb6053823e9f57 0x10647068fab1b5d) (w 0x16642ff85a90b56 0x1a847d186429b5f 0x25e27d1cd350c36 0x75c2d64fab8bc2)) (q (w 0x1342e5441f883e 0x1a4c30e88be9f5f 0xe0c1548bb30c86 0x16ac2d484191c1a) (w 0x177c43285990bfe 0x132c32542a990aa 0x1a4c66b8419117e 0x25927d8c5ab0b52)))) (q (q (q (w 0x3ed646e8fb38bbe 0x2ecc65886611f61 0x2c744be4fb18bfe 0x1ee631487b8963b) (w 0x297a7dbc6290b8d 0x2ecc1b98bcf19ae 0x297e34888530bfe 0x23427dcc5df10c9)) (q (w 0x3ef647c8fbb8bbe 0x21927dfc5df12f9 0x23aa7e0c8611f62 0x2462530c8df14c2) (w 0xf1c3dc4fc38792 0x24423dccbcf0706 0x3cda7e2c90d1f62 0x4c3eb4f37878a))) (q (q (w 0x100a7e3c015001e 0x3ec44b14295852a 0xc1c7e24fc992fa 0x3e767ce88129f8b) (w 0xb627e5c3071221 0x32c466b4fcd9662 0x1a4c30e8c0c9f9f 0x93c2488bb30c86)) (q (w 0x16ac23d85a904ae 0x249c49485ff0b32 0x3f4610485df0bb2 0x3c7a7cfc4391f3d) (w 0x2c7c7db4f1f8c0e 0x2b2a7dbc675047e 0x132c7d44acb8832 0x3f4e30f823e9f53)))))) (q (q (q (q (q (w 0x181c33086950682 0x186c30e8c109fab 0x3f66303823e9faf 0x198434a8c7d0d7a) (w 0xf6411f4fdb8d72 0x3f7e14f88249fbb 0x2b9c17c84531c11 0x181c12886429fc3)) (q (w 0x3f9614f8b929fc7 0x15d47c281150881 0x2b440c881fd1e8e 0x360e2148d829fcf) (w 0x57409880951039 0x18746c74fe982ae 0x3fae13b86429b1f 0x188c6944fed9e86))) (q (q (w 0x19027f7cad1071a 0x9fc7f54ff18c4a 0x3fce5218b3c9fd7 0x2a7e1d28a9f07de) (w 0x16aa7fac24f0c95 0x3fd42d54ff784ae 0x93c2d54ff588f6 0x152435d4ff988f6)) (q (w 0x78c7b345498d26 0x3ff67eb83409ff7 0x1c4277ac3d91de9 0x31f411f4711885a) (w 0x3f9a7ffc6610d2a 0x3f9e568838d0c3e 0x3e32800c429135d 0x15d27c6c6610d0a)))) (q (q (q (w 0x18a4694500385f2 0x12741318a54a00b 0x15ac2b68fc6a00f 0x402e2b58eeea013) (w 0x11ea806c7b31d31 0xb4a807c6b50cc2 0x3e6435c4a4f949e 0xd346b1862b0b92)) (q (w 0x1a441f883f30732 0x16c0904f998cde 0x404e0358cdaa023 0xe3a80ac56b1dcd) (w 0x7f47bb50178672 0x183478b8b3a9eef 0x2cee70d872c8c1b 0xb4a314c6290929))) (q (q (w 0x3dc59b4f178372 0x2b8e7f98ae281ef 0x252a59bc6791eed 0xa0c7be4f7780de) (w 0x3d3a141c0ab014e 0x1b746354f4f821e 0x2e462b68b9098d7 0x31f20d7c6ef035d)) (q (w 0x139c2804c7d8cf2 0x399e33b8e669efb 0x32f276bc69f1dad 0x2c945fc4cbd880e) (w 0x3fce3738fa297f3 0x10da7f7c6db1fdd 0x189c1f24437880e 0x394e2038e5287cb))))) (q (q (q (q (w 0x3c9a13ec27d0505 0x1b9c7b14283800a 0x2c666238b189e4f 0x3c9a45dc8bb1181) (w 0x232c70e48c1870a 0xe6470d4f2794da 0x32da80cc6a11ec7 0x21fc5d9501b87b2)) (q (w 0x1a547ec501d8bfe 0x2b447ecc6b90d7a 0x408621d845ea03f 0xbf2811c1cd1b89) (w 0x3d12332c6590cca 0x360480f4f458ac6 0x409e33086baa04b 0x3cba814cc5911cd))) (q (q (w 0x29ba5decf0d177a 0x406c3504f2f8ad2 0x40ae36d86911efe 0xfba816c1310305) (w 0x10c22f4ae395c6 0x40c663d8212a05f 0x40ce090805508bd 0x3bc456085c92011)) (q (w 0x19bc34888a31b6e 0x3d7281acc7f0db2 0x31e27aec56d07c2 0x346281bc6a104f6) (w 0x164a68cc5990c4e 0x13442c950398322 0x1e5c0a1816289a3 0x50e3c389b50e8a)))) (q (q (q (w 0x40ee0c88f450b25 0xfc481ece1b0f2d 0x410671a8120a07f 0x237a821c47d11b5) (w 0x259a688c8531a22 0x411e46e90458bb2 0x412642a85d910cd 0x1a82825cfb910a9)) (q (w 0x3402826cc7f07ae 0x17644c34d0188fa 0x3f8c35b504f91d6 0x1a8430d83d70c0e) (w 0x237a35bc6910db6 0x1b1a828c5dd0bc6 0x26cc27f82ed1ff6 0x2442176c80913b2))) (q (q (w 0xe9417650538bbe 0x415e32c8f42a0ab 0x383e2cc8e0f1aa9 0x1b6c3508f1f07ad) (w 0x3c1430c8fb69e3f 0x416e09e852ca0b3 0x41764be85d1130d 0x23e482fc5d111f5)) (q (w 0x418e24f8436a0c3 0x2022832ca4712cd 0x85449f50679aae 0x17fc6aa86db18f2) (w 0x17fc2aa8e02842b 0x16d427f50698dde 0x261c7f78888a0d7 0x19fc61d811ca0db))))))) (q (q (q (q (q (q (w 0x21942e888669877 0x41c62e88886a0df 0x300e5608c03047d 0x41ce2ee85d112b1) (w 0x41cc4ab85d712e5 0x540078412a0e7 0x198435c50758026 0x19e42ad8fdaa0ef)) (q (w 0x41ee286896ca0f3 0x41f628683e70661 0x38dc69287bd0b05 0x276439a8a2b18a6) (w 0x41fe16b87750ef6 0x47221bc4a5086d 0x127c3de49cb9396 0x420e0328848a103))) (q (q (w 0xd3416c8d570ee9 0x421633c855b1fb6 0x34942c18c0520c5 0x26cc5158ef909fe) (w 0xb643ba877b14ea 0x16cc842888306b6 0x139c83f4ef992b6 0x6f477c86550c9e)) (q (w 0x24d446d895712b6 0x178447c4ef991ea 0x28a283fc8d120c7 0x160a226c44b089a) (w 0x26cc3f384ff088e 0x1134091872d0e6e 0x1dd421489aa889b 0x187c0fe82d50aea)))) (q (q (q (w 0x156c7ed901f069a 0x27845b64a298cf2 0x2db639b87150246 0x26a43608c531561) (w 0x1f9c4178d25188e 0x139c5148b6d1563 0x113432a864f0812 0x160a226c5b320fe)) (q (w 0x193c5584a298892 0x113477c4ab18812 0x239a226c6b716e6 0x11343758b6d9926) (w 0x25c42848996889b 0x324e284895496e7 0x17844b24ef992be 0x3e5a843c8dd210b))) (q (q (w 0x1cbc7ed81bd14ea 0x40a42a688e712f2 0x40a684386790a12 0x40a4480850911ed) (w 0x2d460de8b50a053 0x40a477c508780d6 0x1bac377896c9df3 0x113683e844d1df2)) (q (w 0x219477cc5e110c1 0xc9c83e844d10aa 0x3dbc16b444d87ce 0x2c6283ec2bb2053) (w 0x13a44e5508998a6 0x2de62768b78a117 0xe44d6c9ad0239 0xb640e08002a11b))))) (q (q (q (q (w 0x146427f40039d62 0x1ea63d487b31c4a 0x3ac63d985190a01 0x2592847ce9907dd) (w 0x2372848c9790a12 0x425647390938a12 0x205608a81131029 0x1b1c69284bf2019)) (q (w 0x1cb44ec8ca32026 0x1ac09187370fce 0x4266699844ca12f 0x265c84b81b52025) (w 0x16642ff86b71ff2 0x29d475a89491312 0x257c03581230e5e 0x37ca0dac9191bfa))) (q (q (w 0x153484bc5ff1c1e 0x113484c81b512da 0x15142ab8eee836b 0x6d469988e6a133) (w 0x34cc48041b5889a 0x21b20dac44d036a 0x6d622681b51a66 0x3ae2226c69316e9)) (q (w 0x80421e811500e6 0x42762f08926a137 0xc2c48885e11219 0xf343154cc99992) (w 0x6d42868cc8a13f 0x243c18589249993 0x1f8408e50a18a12 0x2352851c5830fc3)))) (q (q (q (w 0x3322852c8d30616 0x33260da90a51a66 0x27f26d2c55b1b49 0x187c32447b98f72) (w 0xd342978fdaa14b 0x29d43f382d90afe 0x47433c872f0e6e 0x36bc28a50a7837a)) (q (w 0x36bc85389789b5f 0x15e4473886d1202 0x24640da892f0de2 0x141c64841b59992) (w 0x239c84b89791b5f 0x141c4af50a78a9a 0x100c14d8254a153 0x429e853896c84ab))) (q (q (w 0x429a855c50712d9 0x3f6a0daccc9036a 0x23cc4eb4cc98cf2 0x33bc40848f38d22) (w 0x42b661d81b4a14f 0x12fc2248b111a91 0x28ac66750af80c6 0x42ce33f88112163)) (q (w 0x160a85ac67d0661 0x129465e50b7882a 0x42ee37888d4a173 0x1a841eb8ccf11e5) (w 0x2fce5f9884ea17b 0x8f285ec6db2179 0x155c70c50bf894a 0x3aec11e50c18a8a)))))) (q (q (q (q (q (w 0x1ee44388a371352 0x34942c1852f093e 0x139c43483230afe 0xb5c16a81b90a02) (w 0x28ac85a850513a6 0x204438a89b313b2 0x215433f88131012 0x8f60da90ad10ae)) (q (w 0x25c285ac50712c5 0x23d2861c6ef0db6 0x28c0c350c58a0e 0x61c25480c6a18f) (w 0x425c43250c98146 0x3322865c2d9037a 0x153486550cd8a9a 0x218c33f88130e2a))) (q (q (w 0x215442b81b5047a 0x34ec5c441b5a15a 0xd3437790cca197 0x8f44318859036a) (w 0x139c55841b5a15a 0x265c558c501047b 0x8c464150ad925e 0x26cc78f90ac8463)) (q (w 0xc3c08e872d0e6e 0x326a641c1b50b66 0x19544e54c9b8a8a 0x9e411f50ad85aa) (w 0x8f611e8d56a19b 0x6d4641830f12d9 0x433e7ea86b89907 0x15fc2978e1d0d41)))) (q (q (q (w 0x434e48e869121a3 0x434c0fa8e891871 0x26cc3f38ab1123a 0x16cc08e872d0e6e) (w 0x246448786eb120e 0x3c0a558c1b51906 0x29d44d9800313c2 0x1cbc39683a912f2)) (q (w 0x47464788bd111e 0xd34283895f1fce 0x25244c486791fb6 0x265c480892f0a9a) (w 0x42b223bc30f08ee 0x30e608e872f14ea 0x320e0fc86791cad 0xd3472bc36d132d))) (q (q (w 0x3f9e33c8fdb1e3e 0x29143428b89132d 0x30e2522c54d0d72 0x27645228b89869a) (w 0x22b2522c11d0e5a 0x24044978a4508ee 0x11042ba4477861e 0x11de3778476948b)) (q (w 0x2ac423b85091231 0xc8448c4477836a 0x11de0da8477060e 0x2ac62a285571e29) (w 0x15fc44250ad8ab6 0x3422869c52f0ab6 0x6dc1f98123050e 0x2ab46ab4d0985b2))))) (q (q (q (q (w 0x199459085c6955b 0x181c35d86610d0a 0x2c32590c6791f0a 0x11da86ac599039e) (w 0x3a242ba44779876 0x193c36090d78c26 0x355e4ec89b31aae 0x407c15784e12149)) (q (w 0x435c51b50d98dde 0xd441af8768a1af 0x139c346851ca1b7 0xd541b287688a3b) (w 0x437e2458426a1bb 0x2432870cd571b09 0x438e48885dd0a0e 0x19d436e85691e4d))) (q (q (w 0x141c4304f278d22 0x439e78f8870a1cb 0xb52874c1f91aad 0x43a487350eb8572) (w 0x439e33f880910b2 0x43b633f90e91011 0x439e23b90e70369 0x2164873830f10d9)) (q (w 0x3a420dac1b508ee 0x32bc33f86131cf2 0x11de4da8e9f13b2 0x3a7e1d28e799b0a) (w 0x13a472150e791de 0x13a42f48760a1df 0xcd40f78e430ea6 0x9b400e8e350492)))) (q (q (q (w 0x2754178811f1af6 0x1e2439b87151366 0x299c33f88131012 0x43c6175840b056e) (w 0x14145328ffb146d 0x2d860798b609ff7 0x43ba879c509125d 0x386c5328501076a)) (q (w 0x43be175840b1366 0x276417881e321ad 0x47439689b51366 0x265a86bc1b5056e) (w 0x153428488ad1e4e 0x47439689b50222 0x265a793c2b721e6 0x43d64ea83990d42))) (q (q (w 0x435c08e872d136a 0x172287bc1b51876 0x18ac2b58dbb1d2e 0x17264b886d91ac6) (w 0xd6416c824307e5 0x7bc00089429d2f 0xbac20587650eaa 0x43e43508990a1f3)) (q (w 0xadc17885b31d2e 0x27541d0839b0732 0x17262e488a4a1f7 0x26d44d9879f21f5) (w 0x1cbc396873514ea 0x6d486b8209023a 0x43f61cc86a0a1f7 0x47439689b513aa)))))))))) (q (q (q (q (q (q (w 0x6d486b90fb1266 0x26d46ec90f4a1af 0x6d461d811d0e5a 0x38943d287d4a1eb) (w 0x139c4f0803d0a7a 0x14142bf8d250b06 0x43d433885c90a02 0x376408883991e4e)) (q (w 0x26cc3f389d505e2 0x1cb439b8a75136a 0x16cc34f811d0e5e 0x435c0da82b71876) (w 0x26cc4ec8ffa8b93 0x435c2e489f08f4b 0x3c240c245c99876 0x1f5625584a9050a))) (q (q (w 0x474784c7a50e59 0x18ac1cc89b89e4f 0x265c33a87b91936 0xf9c1908f27140a) (w 0x6d461d869f0b92 0x28161d18a8c8b93 0x323c15e824521f1 0x9944d982ef05e6)) (q (w 0x43f408e872d136a 0x241436c8f9913da 0x1cb439a87a50f3e 0x23f419088ef023a) (w 0x16cc10485c91202 0x25522e4cc3b036a 0xbac1934c8f8a1a 0x3e827ccc5c9036a)))) (q (q (q (w 0x102c1d7850109d2 0xadc17881e705d6 0x3c9c7d188ea9f43 0x311c7d04f278dda) (w 0x25d44a187649ff7 0x2e5419a81b90376 0x141421482d505ae 0x275417881e304da)) (q (w 0x29d44da89b31416 0x3c9c62c872f0e5a 0xadc2e482eb0816 0x6e687b8f99036a) (w 0x26cc4ec8ffb1c35 0x1cbc3968a75136a 0x155c7e34f27823a 0x258c3dc862b0a8a))) (q (q (w 0xe6437686710a1a 0x47439689b513aa 0x17240dc8b091e4e 0x6e67cc90f7036a) (w 0x78c2148b9520fd 0x1cb44d98a650a0a 0x234428688f518b2 0x30ec2e481b91202)) (q (w 0x290443841b9836a 0x41522e4c6850d22 0x20244ec83a51352 0x2c2436d88709613) (w 0x20244ec85c90d72 0x213c2ad886d0cfe 0x35ec1a6885b06b6 0x21b433f88130e2a))))) (q (q (q (q (w 0x2c260dc8857036a 0xcb414a839905dd 0x242c6bd8ed9069a 0xbac40987890e2a) (w 0x21c433f8857056e 0x15e4379854d0f72 0x2c240dc886d036a 0x3b662228514852b)) (q (w 0x10e458f860f1c31 0x1b0430985c50b8e 0x196434286950d26 0x333c35c86bd20ee) (w 0x183e4318ed910c2 0x20244ec82eb065a 0x35ec1a688111456 0xa5433f88130e2a))) (q (q (w 0x6d40dc885710da 0x1ee431590c0852b 0x21c433a8f279cbe 0x204c3c48b09052a) (w 0x6e442b886d0cfe 0x27644d482ec852b 0xf428242ed9012 0xa527fdc2f11f33)) (q (w 0x2fca14acb090de2 0xb54584c34d06b6 0x17246ec878114ea 0x3f5435e45c9856e) (w 0x1c5416a834d0d72 0x216c2e4882f056e 0x17244168a2b199e 0xa54284886310b6)))) (q (q (q (w 0x1bac0da81b910ae 0x178443245c9852a 0x21542868ef897e7 0x219282ac3211fab) (w 0xa542e483211a66 0xa542e490550372 0x183480745c98372 0x3e2e2ad8f8a8c1b)) (q (w 0x4444288f7f21a1 0x1dd43bd89b51456 0x216c58482d50d22 0x1b643488857056e) (w 0x142443185c910e2 0x3e8c0dc8295036a 0xa542e488710db2 0x407c43d41b58372))) (q (q (w 0x15d20dcc1f903ea 0x18fc31982211cee 0x6ba14ac5931e5a 0x13f430e8cbf1e0a) (w 0x198c34a86930b8e 0x17262a686590cc2 0x171c25880130881 0x13f458f84210b96)) (q (w 0x196433186950d26 0x302442f477b8b32 0x217a604c6610cc6 0x34c242fc4e51dd2) (w 0x347c324811508a2 0x31f414c861f1f0a 0x3f6c7c1901f071a 0x34c62ad81f90cf2)))))) (q (q (q (q (q (w 0x19843428ca51d15 0x1722652c9b313b2 0x32fc27e45c98a0e 0x3632745c6630d26) (w 0x3eac4734d8d834a 0x4c00a840c9dd3 0x13f2796c4250842 0x32fc00a8fdb8822)) (q (w 0x407a65fc013001e 0x3f9c456505583fa 0x223c497855b1a62 0x43a43cb88090cfe) (w 0x6d407280db0656 0x430682a8d569fcf 0x318a7f3cfe70661 0x141451b8943094a))) (q (q (w 0x17421789ae98c7 0x435e212840ca1a3 0x7e4590838d1f09 0x13f468f885e9643) (w 0x14545908f21083a 0x178c4aa485f8ab6 0x276442f83309643 0x38ac40488a51366)) (q (w 0x3b4c4b688850cfe 0x39406d8ec90dde 0x1aea42fcfe7036a 0x171c769cad10c62) (w 0x43d633186671e86 0x114465a8ed30ae9 0x43d427e85151812 0x202433f888f0ab6)))) (q (q (q (w 0x15e433c90e903f2 0x32d62bc85149813 0x28dc25280391979 0x48406f80e70a0a) (w 0x26cc4ec8cb5088a 0x19fc40988090e6e 0x36c2d98c091232 0x3f9c42f833101ca)) (q (w 0x6e42e4485f836a 0x3b042ad90690d72 0xf9c183887b121e 0x141c84b847c9813) (w 0x3b4e43b88850a9a 0x3024769838520f1 0x6d406d80e510be 0x39406d8c09065a))) (q (q (w 0x1712604c85f036a 0x1b0428a861308a2 0x1964331868509fa 0x3b4e2ad90770d72) (w 0x33246ab81fd179d 0x2044515887b199e 0x3b4a664c67f1012 0x30242bc8cc9070a)) (q (w 0x217c0da80e501b6 0x302633f880913b2 0x39844d883c904a9 0x145212ac38502ba) (w 0x207412a81a71b1e 0x198c34984fd0922 0x156c6d290770d72 0x24644478679070a))))) (q (q (q (w 0x6d407280db1812 0x1c843f349b190be 0x1bc44d84c09816e 0x16c85c485f90be) (w 0x4842828a3700d6 0x332669883309363 0x240447690ed0661 0x139c3de4d3190be)) (q (w 0x2c5c2808a37094a 0x95455f4ed38a0a 0x1bcc0d38e9b0d72 0x26a212ac55b070a) (w 0x318c51b850104e6 0x37407189b098c7 0x26c62d9830711a2 0x156c35c90551949))) (w 0x27644d88879070a 0x204c40487371366 0x23b469886f10cfe 0x217e0da885f1202)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51177428023221085793878941840464576518),(3,9445877009802451091630),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(16,515044718053547161499015979150),(19,8117414157133615939717),(21,66498188942734347585355909),(54,178283314408939000453610389508),(72,66497856833787026402869381),(78,9961593115210722435078),(86,113260906021007),(107,100067639189659),(118,19949194611137382822494212),(123,66497856775238581711151237),(133,9150409303414520447096),(136,1396151622304153631),(141,235846922043400),(159,65893578449967793822720146),(161,93996380831016567831765013),(179,5801467372029653294544076086067214),(182,67405731857672160349945996),(183,67405731727066671241920652),(203,725163659088871452),(215,139103322087600),(216,139101979811997),(217,42208100642526010571310295726876237979),(218,1139537711398584340),(220,633901773195591972935426293788),(225,10773132750418941878293),(226,10773348923201055662084),(247,10847144907794660253702),(248,10847144912193109417990),(266,1148557008704413865),(274,23624032353),(278,188024743403599),(280,311992928758686608703401328670),(283,9408979023550479843517),(285,1261030437329993735),(286,15939846936156990873665),(287,12483674284),(298,9335065917328345768084),(306,170427993694255),(308,157233451491359),(312,1711436585126035507),(318,74357461319985226751139983),(321,11438305440069153259539),(330,2854839790550308920728294323522868099400630432),(336,106115355779241),(339,106115355779217),(340,42540427886736085599074359456962650136),(366,102266796662933),(374,1697984061635018807),(378,3025581314150834257958),(401,548888),(416,1121527164602957921),(419,1639370194458083372),(420,1108009767241474203),(438,1441221704109490207),(439,106115557138606),(445,1135012671898681500),(452,1153060607593193645),(457,75264709141078651300274302),(458,1135011022027219100),(459,1441220604597764125),(482,106115691282591),(483,140200686117036),(484,106115691372716),(491,140200551833772),(498,591805161882311353947127013526),(501,77077323026172059369865375),(514,80273342496835),(517,1491011),(518,108311694327940),(519,109411205955716),(520,116008275722372),(521,124804368744580),(522,115465403821325875768074319),(527,1031448572972146821),(531,1026932878649892996),(539,274854729019115365490221441030),(544,113263121064070),(545,126457663250566),(550,9335160511064878538899),(551,140204444541154),(564,15053020595190753755202),(566,112709740839044),(568,572024229798092855),(569,113809252466820),(571,15238051006225121263671),(572,120406322233476),(573,8707894651362471149736),(574,125357748330537),(584,1153060606586691772),(586,1071983720276615343),(616,77379554490089513927573649),(632,7674552683927042113669),(649,1878068121399869459),(653,15237452008780970213426),(654,1891581668658733082),(658,100067437764742),(676,1139540462795194525),(686,1148557008569901247),(697,139653010940062),(698,130857387475110),(717,15436906723),(727,76473007717346079250292900),(736,170427993727014),(740,626473528497005943554923872404),(742,140203236368577),(756,227056332455986),(758,12130544221903226470881691335905116169),(759,1072075721353374567144484126761),(760,17614238560735380151424580822902341649),(761,21104030009139818081447655068085469228),(766,1648378493358686254),(774,633901773380099977408807338152),(775,4259921493032401630224993643681661416394186776),(776,1135037413527748780),(778,1720444884832018511),(780,9445804942310728138925),(788,1148544913941913775),(789,9445881522749001294014),(791,9372022476213258363054),(811,2547999),(818,1130507972356915350),(846,1144052860663316666),(848,140204712976574),(859,140204712976567),(873,1153061708313116862),(874,125355601207437),(894,1751936540138848260),(895,572025875844087839),(896,1769950938648330244),(897,1787965337157812228),(898,9445881521099197178046),(899,1751958533056086060),(900,1823994134176776196),(901,1842008532686258180),(902,7748447747163028619411),(903,15385147558008749203476),(904,4685936905620382212137),(905,3449175),(906,3547445),(907,812155164439587352626661474312),(908,51177306242105847302383458256748167174),(910,3318031),(911,3481873),(912,3547409),(914,1585320399242240021),(915,9408708775685859303581),(916,3318037),(917,1148524020469325969),(920,3449113),(922,3514649),(923,3547417),(926,3318043),(927,4685909879624235917343),(930,3514655),(931,3547423),(933,3219749),(934,3252517),(936,3350821),(938,3252519),(939,3285287),(941,3350823),(942,3481897),(943,3547433),(944,1769972931565568044),(945,262472305979671133941301526556),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(952,1176501089039917271056484411686916),(953,11252991316006586122306),(955,1265544484197122068),(956,3121461),(957,5132071145447509560589128478040212),(958,1008928926910234782),(959,227052842532902),(961,3449143),(964,3547447),(965,66498041368781208153178260),(969,3350847),(970,1148554809681100897),(976,3547457),(977,123625283092458096472244228),(978,227064654323767),(979,12876304794493026664514),(980,551314261058928101829838814208406013362182),(982,9224493560170953719986),(983,3481929),(984,3318097),(985,14942340130748496445506),(986,14610298737421724516418),(987,15237560094622271291418),(988,1148557008704340161),(989,3318109),(990,262470492148165809933201719312),(991,80273342496875),(993,139654687866952),(995,3137879),(997,3514711),(999,756685010740740136),(1000,1026900988382969956),(1001,940927526516756041472816939028),(1002,34730280319139297086324911542025560206),(1003,900800198816596040),(1005,864771401797632064),(1008,23689633812),(1009,2891897),(1010,1134987379439861884),(1012,3416421),(1013,3449189),(1014,3481959),(1015,32947139744644019507281964),(1017,2990417),(1020,1143994578694602878),(1023,819735405523927094),(1024,1860053722890649650),(1025,1035908187637710950),(1026,684627416702812184),(1027,1008886589873487968),(1030,3121529),(1031,8302039248048467902494),(1034,6752319066331931508788),(1035,51177427936563469212387987541813526534),(1037,6510215238),(1038,1117012568181407864),(1042,1139547610896007344),(1043,1040455772025577638),(1049,725163654659670032),(1050,6198831172421740118044),(1059,1720444884026400827),(1065,126459139006505),(1070,1148556458747240655),(1071,626472621802425019665935155225),(1077,14026743905),(1082,8117432152838212714560),(1087,1062975421308969141),(1088,210579428458551),(1094,262473513614020486333089488900),(1098,9150490359409638965264),(1104,711649014467035166),(1113,5608377720134768689176),(1114,623989487800123290906336002184),(1115,74960817064825511073480744),(1116,14942159953224739758086),(1117,140754468380829),(1118,5192923325414011229617768054988956),(1119,981897982156251301),(1120,9408866404422468894877),(1121,262463237744553761983627837444),(1122,126457260343417),(1123,900803498021822473),(1124,11363649242107861958661),(1125,9408979015306290380975),(1126,9408852909568585629841),(1127,139104932503709),(1132,1153052361860325581),(1138,1720444885033148487),(1145,1153061709319733421),(1151,762648444787333532176175505428),(1156,153936527040529),(1157,1396185707164639263),(1163,14094852773214035787855),(1168,66524816064572),(1174,9408911458013143294111),(1179,4686017966014822866973),(1181,1035937877538168884),(1183,1153061708178972848),(1185,1788117073453924356),(1187,1396151622304178207),(1189,1116972980930379896),(1191,1144039663100477561),(1193,1026930678418055222),(1198,122406174390860263425384454),(1205,17613609726801645310645872814238875652),(1211,436899745752383536),(1216,14020088513049668362285),(1221,118479379190005248588890142),(1223,1711436585125765173),(1225,115461750888668854173556846),(1229,1441187618913443871),(1230,188023401234505),(1231,188023401234511),(1232,626473226892776309469433274421),(1233,18858385500),(1234,210015244755006),(1235,1720444885032951839),(1236,210015244410942),(1237,3383366),(1238,4697825300),(1239,4697825288),(1241,3383639),(1242,3383607),(1243,2547993),(1244,279253417023709204),(1245,3416445),(1246,4612172460519632535612),(1247,563017030879158364),(1248,563017030409396301),(1249,421971238626495623837783361260723659489286),(1250,130857387319462),(1251,544759509646406076895413289100),(1252,129757741859017),(1253,5503131668),(1254,194072325636151),(1255,188574767497271),(1256,71937838568131166416920721),(1257,2801715),(1258,170428463505461),(1259,1153061709319864540),(1260,3383679),(1261,3137917),(1262,572025878327312444),(1263,11363464594523139842073),(1264,11363568183911840456729),(1265,84120693112872),(1266,1148557009912430812),(1267,1067452076055625780),(1268,99510097608728),(1269,136901277843508),(1270,98964100153396),(1271,136902083149888),(1272,105561169920064),(1273,10268639304),(1274,136899398795288),(1275,8053653528),(1276,98966314745908),(1277,3137657),(1278,1148557007965921468),(1279,9150310206077084893214),(1280,209461327659056),(1281,869283249036984350),(1282,292766964819337247),(1283,77379369779402714337017896),(1284,77380661285711338512613440),(1285,11363649242107862130708),(1286,274854729019115366590001463342),(1287,92369245175848),(1288,140204712886460),(1289,1148557007965921461),(1290,2891846),(1291,572024230268117084),(1292,9445881510652762488991),(1293,123155570753608),(1294,10268442696),(1295,2548021),(1296,1139547607808778304),(1297,105563384512576),(1298,864775245390069800),(1299,35187996295192),(1300,1585320400047890441),(1301,3514721),(1302,2892097),(1303,21542740048),(1304,2398355985748044693540),(1305,1400648624526098452),(1306,65974992961560),(1307,210029673177198),(1308,2892085),(1309,1153061709319864508),(1310,1711436585125773371),(1311,100065826373686),(1312,1720444884831707191),(1313,3137857),(1314,8781690623862789947526),(1315,1026943868463800416),(1316,3800322047248498556969),(1317,57429843203460139597349006),(1318,1387138925356941332),(1319,63477087367588006146745252399651520542),(1320,1153060608197492924),(1321,170978420703280),(1322,262470492037476332793191841836),(1323,1148557008570138820),(1324,140203773083820),(1325,1148557009240989885),(1326,109413554888838),(1327,77380661434351021567451177),(1328,633901771166247462291637043240),(1329,3088693),(1330,27716411430),(1331,544965795038658580),(1332,292768063860973576),(1333,1026926275069550656),(1334,9445881522749001416894),(1335,9408979010358152175775),(1336,84116263829544),(1337,815243901798891560),(1338,3416373),(1339,7674624745369370738828),(1340,1071983718196240553),(1341,53199193144132843315757192),(1342,3449209),(1343,66524816048176),(1344,210015244476478),(1345,1153060608801546448),(1346,9335052421375286984858),(1347,1153060608801546416),(1348,140204712927420),(1349,210029673177150),(1350,292768064666525749),(1351,37783433305389451108917273),(1352,563017031751532604),(1353,37783433305389451108974621),(1354,14020097521897922011165),(1355,1121495823218556952),(1356,136892821962776),(1357,11437553318590417354790),(1358,1855518784765730845),(1359,571992890830938150),(1360,4612235510912603635741),(1361,1144037465621381275),(1362,628941247145531512119742349454),(1363,125909249630372),(1364,9076816018191502762162),(1365,1108009767845454002),(1366,1860155974921658388),(1367,1153052360450580647),(1368,1139532215585308700),(1369,25703366726),(1370,9445881522749001547998),(1371,1441221704109391903),(1372,4686022490505305563183),(1373,210565000052791),(1374,22951804947),(1375,138003474841748),(1376,139100905971886),(1377,193522435891291),(1378,1585335794821365837),(1379,563017030140919868),(1380,1387141674270367780),(1381,1139536614974398665),(1382,1139536614974398628),(1383,1396149973036736550),(1384,139100905914525),(1385,572024229395660862),(1386,9224480046622017282231),(1387,2810167),(1388,1711437685778513980),(1389,194068164886588),(1390,436899745752399932),(1391,53332488634438),(1392,9445602257235134111805),(1393,4685765762786892619796),(1394,9445881522747390484639),(1395,140753461969069),(1396,136903023714438),(1397,2547782),(1398,9408970004258610593950),(1399,1026940575633997924),(1400,138555176222816),(1401,140204578291884),(1402,4612235516959917588540),(1403,193528073035868),(1404,27649646684),(1405,45083668135974),(1406,38486598393894),(1407,136901412061238),(1408,1153052360383717552),(1409,1540401501561085990),(1410,8117414155484147056661),(1411,436899743067701256),(1412,633901773896261945780009869336),(1413,40136872370201),(1414,125909249327237),(1415,75868175800576053846638739),(1416,22951977030),(1417,9445868003702573760684),(1418,77077212197062438848536726),(1419,153934379556881),(1420,115457101795687043277791276),(1421,130855843790957),(1422,1144039660952993913),(1423,1040433780048076967),(1424,1008916275814727721),(1425,9224480046622017282195),(1426,103915996954781),(1427,1445724207111176252),(1428,141303955308668),(1429,22951804979),(1430,75566055071195379098968221),(1431,9408830389920510238877),(1432,2531609),(1433,62870636590033324993511560),(1434,227057674494007),(1435,8523220018653901873302),(1436,756683907134595081),(1437,18858098743),(1438,210015244238899),(1439,279253416017076232),(1440,77078245480485829578571935),(1441,563017030140600349),(1442,2398355975300804935697),(1443,9224227824150620070042),(1444,1396151622304055327),(1445,9445881522749001547966),(1446,66499000599473590939918484),(1447,1265540635704983572),(1448,30527332525343722908581896),(1449,1261048029516038149),(1450,1026907581358350366),(1451,69827377504311),(1452,292766964349345800),(1453,153936527171609),(1454,1261037034399662085),(1455,8191075032088595030158),(1456,8117414157133750182035),(1457,62870636653085369849487502),(1458,1157563659410440256),(1459,1441187618913329161),(1460,1026906481846722588),(1461,544750442628953971534915158044),(1462,1117018065336598648),(1463,120960373522453),(1464,1144039658133987369),(1465,139646433427552),(1466,1126035161940942995),(1467,68725987041350),(1468,6567757048903082606739),(1469,100615985537171),(1470,9408947493956987871391),(1471,314470321470415540720478142508),(1472,1585320401323008073),(1473,9298023808193998979227),(1474,1441187618913329169),(1475,22952239174),(1476,103907405799444),(1477,1400652473018236948),(1478,140753461944496),(1479,22952075337),(1480,9408771818932743168154),(1481,62870636662092569238446216),(1482,1121523316177813670),(1483,86871620378757),(1484,66497856833787026402869393),(1485,900799093062967305),(1486,106115557081245),(1487,810733703222796349),(1488,207264452149328),(1489,1108012517093335079),(1490,2809977),(1491,75564874335441879278280861),(1492,1153060608667295932),(1493,1108012517093662791),(1494,66497856896837421320347796),(1495,1035937873578754089),(1496,126457259958313),(1497,1153060609606852796),(1498,9445881518900173889726),(1499,77380661366797577248817318),(1500,1153052361591693488),(1501,1067447680156934276),(1502,549700692145356836058130727057),(1503,62871559003799854343397511),(1504,4685968426419525902353),(1505,1153052360450637933),(1506,8301827554674377588872),(1507,572025877656248351),(1508,1148553160883183793),(1509,6494006103054195196039),(1510,125909249663177),(1511,139101174472878),(1512,1108016365720871110),(1513,1720444885033402430),(1514,1720444885033033759),(1515,66524816064560),(1516,9297978754048064987190),(1517,9372085538152712339582),(1518,1130533264211607716),(1519,77380587570812985120686244),(1520,77380661402821424854696095),(1521,7379517371482253041727),(1522,1026930678283837492),(1523,1135032463845720185),(1524,4612230989720118878237),(1525,77380661335271279808610473),(1526,15089914069593136472110),(1527,1148544913941913769),(1528,1153060608666992797),(1529,1026904282823467032),(1530,337597995446056364462690448302451536887956),(1531,1261023840260128773),(1532,9408654724793481027741),(1533,7121262956098378498064),(1534,572025878663102526),(1535,170428463505427),(1536,170429872848951),(1537,9445872497403442348204),(1538,193520556793885),(1539,725166955476254736),(1540,13023761630398553096200),(1541,8117513258868225253510),(1542,981897982156210240),(1543,1396146124410396679),(1544,1144034165945630846),(1545,62871559003799854209179781),(1546,9408708775685859311775),(1547,210015244214303),(1548,3137817),(1549,208924121587772),(1550,311992928795602618697113722910),(1551,170427993604115),(1552,564567156582745544208336289949),(1553,208915598762076),(1554,1711436584052031547),(1555,5030552625516973389041000359534712),(1556,115464222261428487545389103),(1557,210015244132399),(1558,1148557009039663292),(1559,614076294861681134167680811156),(1560,115465919361883271307313198),(1561,68916889231294380517785732),(1562,1135033558257049673),(1563,1711436584052072507),(1564,32988905807892),(1565,8120377364),(1566,1153061707843240112),(1567,980480551227314684194674253890),(1568,168797668150216573936684183442075429158916),(1569,9334957830937624436881),(1570,7010555477762455486575),(1571,25636626539),(1572,210015244263483),(1573,141295700901952),(1574,1153061707843354814),(1575,175934544551998),(1576,129757876101341),(1577,14094897809210108289103),(1578,1441221708136063035),(1579,108312969494662),(1580,1261048030589820948),(1581,1441220604597854239),(1582,1148557009912447198),(1583,1148555359436914878),(1584,9297974246605583335548),(1585,115465033918156736186302468),(1586,1441187618040832017),(1587,1076487317957959831),(1588,1139532212363051036),(1589,1148557009711014095),(1590,1153061709319471277),(1591,9445746397714998100125),(1592,7637744768021773295756),(1593,269902968788186869195566759980),(1594,1837529677708247086),(1595,23689633800),(1596,140203236565158),(1597,14905446628855839596585),(1598,127008761110703),(1599,140204712566957),(1600,572024227247931452),(1601,8523413685533043662982),(1602,9408947493957323702462),(1603,9150287690829337731133),(1604,130855843766437),(1605,4686022469615054446621),(1606,63473212927219888730776961222961381420),(1607,136904230830152),(1608,1117002666804551721),(1609,136902620217416),(1610,194072326029374),(1611,9335115471767049961629),(1612,1148553159809441964),(1613,1139547059999326328),(1614,1819515279198765102),(1615,1117019159478968361),(1616,9445602264933595340945),(1617,210015244632155),(1619,77380587615850080906035388),(1620,210019539738707),(1621,1117012568382709880),(1622,1400689311489646623),(1623,14093884495994609451063),(1624,1153060608197230779),(1625,274854728576352975324545826832),(1626,136352864862305),(1627,9445872513896452366510),(1628,1026920775497990185),(1629,572025878663102524),(1630,30830486416546749686530052),(1631,68916889267324277317238932),(1632,1144024264971427881),(1633,869283245211238428),(1634,77380661402830224773333190),(1635,154485544902694),(1636,348491185593017252589931952302866448973972),(1637,11363649245956354228265),(1638,1148557009912430780),(1639,23624130657),(1640,77078245480477032680317118),(1641,1585320401323008017),(1642,193522435891229),(1643,12953534641),(1644,154485075099686),(1645,436893145997934600),(1646,99515802632220),(1647,4624854909797813294788254985568404),(1648,292768064666525746),(1649,553978492455714871),(1650,4612122903329531944989),(1651,4612122903329061986333),(1652,74357461319984127709347974),(1653,1035953271506206761),(1654,69823350890544),(1655,28790497372),(1656,1144052860663341242),(1657,210015244755054),(1658,66498484090639526938181777),(1659,9445881521099733713071),(1660,140754603188429),(1661,7674633752569565028492),(1662,9445881521099733590175),(1663,68916557090809215412502669),(1664,125357748715641),(1665,1026920227554115624),(1666,1067478469435760772),(1667,1288065231247106062),(1668,53175367506852064870946329627006803988),(1669,11437445232199360462895),(1670,421967749342159459622661963987299036446724),(1671,8120967260),(1672,126459139391609),(1673,1148547662855405744),(1674,1441187618913361937),(1675,1026930679089143872),(1676,1148554809681158351),(1677,14020088513050138124341),(1678,122608969900166),(1679,124809335308436),(1680,1747456585514975276),(1681,193520556646417),(1682,23623114829),(1683,126458804101254),(1684,9445881522748464226476),(1685,6198822165229935296552),(1686,1139548160517742812),(1687,1153060609606852828),(1689,9335174024613210783912),(1690,140203236270257),(1691,125907236061293),(1692,1153047412648550576),(1693,2801787),(1694,6510313554),(1695,8120967248),(1696,572025878662783005),(1697,563003285909954620),(1698,131404995559591),(1699,11363464594523139940357),(1700,846783026726185151529126215684),(1701,8255184988),(1702,68725987049532),(1703,62870636653085369849487496),(1704,120960977502356),(1705,125909249466541),(1706,129757876101284),(1707,227064654643327),(1708,129757876101316),(1709,9187519006128649724039),(1710,140204712665245),(1711,1121527164602982497),(1712,2576128490155799620174094440783916),(1713,1148557009912316094),(1714,6510313563),(1715,8389402715),(1716,572025880273862718),(1717,8120844358),(1718,991299),(1719,3088695),(1720,67628085788727),(1721,66524614680629),(1722,9224480049372071608498),(1723,153935184896025),(1724,1153052360450580625),(1725,1387141674270367764),(1726,188574767521847),(1727,53331213467657),(1728,1153061707238989983),(1729,27717591122),(1730,3375225),(1731,2031683),(1732,3448953),(1733,140753327489105),(1734,9335065933273747398801),(1735,1108012517094449353),(1736,140753326710833),(1737,125352446287913),(1738,1153061709118496990),(1739,1441220604597878837),(1740,3539065),(1741,2801731),(1742,9445881514501254799550),(1743,1153061707440578750),(1744,8120377352),(1745,8449626707038980866180),(1746,1153060608667033757),(1747,136905774579814),(1748,9445872513898734166173),(1749,1153061706232479903),(1750,1139548160517439645),(1751,1117016410699898921),(1752,17614238560735380151456110419145769004),(1753,3407993),(1754,127008962584740),(1755,1148557009710604447),(1756,9445746397715199426717),(1757,1008926177124515936),(1758,1441187619047546897),(1759,1855518784631529503),(1760,1720444885033033783),(1761,292764215704543258),(1762,139103590695076),(1763,68010194790009567702106260),(1764,9408870922864898834484),(1765,1153051260939149481),(1766,572025880273494071),(1767,1153061708178972880),(1768,127008962543780),(1769,9408852908469007302810),(1770,1153061706366836926),(1771,1396185707835744306),(1772,1396185707835744309),(1773,544968543817842724),(1774,62871706577752443885592712),(1775,7563957791726800871560),(1776,21103705478202829551900480125868154935),(1777,1153061706232570032),(1778,1153035317550645423),(1779,1153051261006373040),(1780,11363464595622852796441),(1781,129757876101321),(1782,1153051260871901359),(1783,77380661366800326631866544),(1784,8449559153044570308740),(1785,1139536614907412668),(1786,140204712960220),(1787,140204713017569),(1788,98967322140813),(1789,125909249400996),(1790,139103724937417),(1791,188037292548134),(1792,9408654726441876037777),(1793,77380587570814084632092829),(1794,1148548762367180998),(1795,9224412492627606724791),(1796,140203236311206),(1797,123323420585954960200024130),(1798,887308094182588581),(1799,8707903660211597377704),(1800,9335174023513095176360),(1801,1040457421293019305),(1802,110513804476480),(1803,1139540462862344349),(1804,981897982155882520),(1805,27716468791),(1806,9445872513898734149806),(1807,14020088513049064284205),(1808,15385147558008279416877),(1809,1697902143186812935),(1810,12027736547755672788998),(1811,1720563082667237431),(1812,62870599741582824055185553),(1813,69827109068831),(1814,1585320401322975249),(1815,563017030140698653),(1816,56629748113433),(1817,207259619721224),(1818,1540401500554076167),(1819,1261030437329993745),(1820,139103724937380),(1821,22952960070),(1822,1139537714687156393),(1823,53331213099025),(1824,1139536614974202029),(1825,252559716987521837668862312452),(1826,1035953270835585078),(1827,762647537982319881949832167444),(1828,2515281262251981717995589676318748),(1829,144294679032498808326202026140991415001134),(1830,77078319199902630703136940),(1831,609138741169542754876534358150),(1832,74357461319985228361810054),(1833,32040334654432609967423492),(1834,1031445275041407124),(1835,96723437632118461076832287),(1836,122113314174702019414515753),(1837,9335047910078071111704),(1838,77378373754336014173970577),(1839,93701159728911094554992664),(1840,8744747577974843482260),(1841,8781690619463803961513),(1842,864795044384989340),(1843,9408965508355497320620),(1844,990907379897245829),(1845,1022421581635739802),(1846,20771337592410081520240230993746149422),(1847,262474118076930293647676858374),(1848,11363487112520337170452),(1849,69823686516791),(1850,103911969529904),(1851,113263121064073),(1852,1040401341031628855),(1853,175934678769724),(1854,74357719596934551949320338),(1855,11437445230550093045801),(1856,9408965514403885097150),(1857,235848801165337),(1858,564555066070044689668406050948),(1859,1711437685778645084),(1860,2801863),(1861,626473528386289439872636223636),(1862,1711437685778645052),(1863,1540401501561143351),(1864,207262639964215),(1865,3456759802610970293228846919682433648594984981),(1866,69826370871351),(1867,11807303351597028188180),(1868,14905541226988472623148),(1870,1387177408666705956),(1871,1040401341031653431),(1872,51177306242105847302383461005527236614),(1873,207266465685566),(1874,69827377963070),(1875,2251609936497483573855380341899308),(1876,1540401501225541663),(1877,1585335794821341201),(1878,119687567144360528807575596),(1879,19948309149407446254534660),(1880,122416357286360314299383874),(1881,9076838540037124972679),(1882,11363487112520941248532),(1883,123315119627687931564097602),(1884,59847953106111429574983815),(1885,210015244230715),(1886,140203236565190),(1887,9408663734191759081622),(1888,9334903781686459678748),(1889,139103590449316),(1890,14610298723676822274079),(1891,8117378109642684268596),(1892,141304223498304),(1893,11363433064927097757716),(1894,1153061709118496958),(1895,9445881521098123124919),(1896,139105067114692),(1897,520008286831402935157572177843396154826777),(1898,11806335077677747380245),(1899,9334935305786890158132),(1900,136354475475017),(1901,981897982156111924),(1902,14905446628856175190060),(1903,140203236540614),(1904,981897982156128310),(1905,1040432130981879953),(1906,1135026966690889852),(1907,1035947774888738918),(1908,1117018063188721737),(1909,125909249401001),(1910,125907236135081),(1911,981897982156013608),(1912,77380661420849020724936863),(1913,153933305749511),(1914,140200551743647),(1915,14020088505352482988085),(1916,900803495136141336),(1917,1387176309222187044),(1918,11806208975238779478053),(1919,14905446628856040955950),(1920,114859316620739711664037924),(1921,188021991874567),(1922,12483698857),(1923,837762450564874376),(1924,154496886890551),(1925,626464157218668824716580651153),(1926,105015642783903),(1927,77380661420849021262028934),(1928,633902378470275643323538981022),(1929,9408843892471847182400),(1930,981897982155915292),(1931,11363464594523139973161),(1932,1008899231706431540),(1933,9408848406517640323168),(1934,11363649248705133297709),(1935,1148557008704037033),(1936,8264965591174996852832),(1937,626464157218722868461999202452),(1938,10847144917140509089798),(1939,51512777764949918573124141468141133848),(1940,11363685274753373192237),(1941,9445746397716005118112),(1942,125908712800453),(1943,9408979012007419617439),(1944,1153060608197492932),(1945,77379369905517797554552856),(1946,10884056434532395089986),(1947,77378373745327715139190943),(1948,9150409306713055330424),(1949,77380661434362018496241847),(1950,1824030971037630470),(1951,1139536614974136489),(1952,9150301217023463555192),(1953,1108012517094187174),(1954,9150598493085333971064),(1955,9335065932173363380383),(1956,633901772826603069157905178793),(1957,9408956492908697215096),(1958,1139548160047980764),(1959,716156463525953590),(1960,68914417101837637952241694),(1961,56631359045711),(1962,9482747976646218530880),(1963,14093884496541143916583),(1964,9150657026134043983974),(1965,9408956501705730130040),(1966,9408965512752537133215),(1967,125907840344228),(1968,9408956494009484279928),(1969,27717525559),(1970,9335183040058936885417),(1971,127004733988935),(1972,1062975419631083653),(1973,135805055565988),(1974,9371662145907978174590),(1975,20736843796),(1976,9297983259302731743356),(1977,51510140682738183651674896389533696030),(1978,51510140682738183577860897397419638814),(1979,74959046177398833338679416),(1980,66499000473372251483439244),(1981,172881056005580874663032708443925809012742),(1982,2801755),(1983,9445881522747994398879),(1984,139105067114660),(1985,633901773749043862782241743005),(1986,8523220015354763010198),(1987,27649056788),(1988,9408843892471176093750),(1989,1153060609606402205),(1990,14094443012725268275297),(1991,591805162288193768964094099480),(1992,9445746396615621009568),(1993,113263121064079),(1994,1121523316176773159),(1995,1387212592636002324),(1996,22951550983),(1997,136902150111284),(1998,1697890048424574996),(1999,127007486189734),(2000,56830785129391737090029689932116992020),(2001,1153061709319823553),(2002,851279296895164548),(2003,1139547607807819828),(2004,1153048512093036720),(2005,1117018059967111209),(2006,837764099362381959),(2007,9076838540037124710535),(2008,9445872502352587006140),(2009,1026943868463743017),(2010,1026943871618064480),(2011,9408879933363091505321),(2012,1026904286044692504),(2013,810740300024422452),(2014,1026919682362253364),(2015,1144039658134380585),(2016,633901771793495298795079532568),(2017,9150454360302924267574),(2018,633901771793495308140928368694),(2019,981897982156275784),(2020,633902076238582029088610615368),(2021,1026926829254770742),(2022,1265544484197007380),(2023,9445872502352050094257),(2024,77380587372627656836644905),(2025,131407143190700),(2026,1121488676393361432),(2027,1076487319165960318),(2028,1153060607593250990),(2029,8117450179332826775684),(2030,1148522920018280607),(2031,9335174028460092154001),(2032,633902377916805754471646159021),(2033,1153060608801218733),(2034,7674633752569565028488),(2036,41210530509533317509903960959219826808),(2037,140753327480999),(2038,77380329325407001470845103),(2039,1148557005885464733),(2040,1153051260939264175),(2041,140204712976577),(2042,77379960349987631531458728),(2043,1062975421308969133),(2044,8707894651362471190696),(2045,1540401500554412039),(2046,75264155684706096182706273),(2047,9335183040058936975532),(2048,13354868744),(2049,1071983718196306103),(2050,77380661434351570652618924),(2051,512560070679870683213390626860),(2052,9408843892472384053320),(2053,77077249176143169047486504),(2054,2576128490155799620174094575067180),(2055,633901773380099974107588034728),(2056,153934379556871),(2057,3579028678404768735252),(2058,77077507507122496574054502),(2059,7084410015749225414812),(2060,1860126850816991287),(2061,633902378470293639577623445663),(2062,9445872513899338416309),(2063,1153060607593136285),(2064,7674777890300112208007),(2065,1139536614974202025),(2066,77380661434346625333190813),(2067,1139540463332327612),(2068,238718270457454612),(2069,1148557008704020639),(2070,67103463518288104782012566),(2071,7674750867053080797319),(2072,8194826372417464354146006098804744),(2073,10331113540514049720345),(2074,77078356174440177445961758),(2075,1148557008704413871),(2076,77379554490089513994674333),(2077,5192910944804508034723052925460600),(2078,21542453303),(2079,35738289102896),(2080,12618969216237137240071),(2081,1026930677478531144),(2082,1035951067718484009),(2083,1035951070872805472),(2084,1035920283473485848),(2085,1026913084218744856),(2086,1148557008704037045),(2087,1144040760464621689),(2088,125355600846921),(2089,1026920778719215657),(2090,77380587548290036698243229),(2091,1130530515231039654),(2092,5192928279894472853236560499785897),(2093,75566055071195379099197599),(2094,1144040764491153529),(2095,1035926878462713908),(2096,1035953270701367348),(2097,1026919675986346025),(2098,1035953273654157408),(2099,3088466),(2100,9335092958720137961629),(2101,188023938277458),(2102,76473044444180145037426716),(2103,1035953268822319128),(2104,1026906485068455964),(2105,126459139653753),(2106,124809201172684),(2107,1153060608063275196),(2109,123158792175712),(2110,238710573137821715),(2111,1026919682361860148),(2112,262470492148156800534856613904),(2113,9150233644879728287753),(2114,1026943866785833001),(2115,30528070408622419048865812),(2116,945892580172179107348673470508),(2117,1677885459),(2118,13745237598215),(2119,122113314269300151913250860),(2120,125352379449440),(2121,136900472733736),(2122,92367030583336),(2124,1139532215585407016),(2125,8523301086194899755143),(2126,1026926273056210985),(2127,77380661434359818600587447),(2128,136895640633398),(2129,53331682861076),(2130,1153048512159940783),(2131,25300836444),(2132,136354542321736),(2133,136352931709024),(2134,139103053660188),(2135,6936846557056639626116645272100873),(2136,28791513185),(2137,14832050273),(2138,139653077254216),(2139,14094897927407943819343),(2141,1157564203729944616),(2142,12987656384900228374625),(2143,2251609936497299083896645445173292),(2144,1022615853037272397103374770303),(2145,141304223744096),(2146,123707138310196),(2147,67103020796430335752716433),(2148,512564606734553706001419346056),(2149,1720563082667237407),(2150,105015844151468),(2151,633901773859751354871053779041),(2152,4899151879),(2153,1585406172089524252),(2154,127008962322565),(2155,125907303022726),(2156,76473081499818222893113489),(2157,14905446628856040898589),(2158,14905446626656480772125),(2159,1026935627428962436),(2160,127004734120057),(2161,1026944422313402422),(2162,123705259261976),(2163,69822550443186899342778420),(2164,1860113651979329663),(2165,1387141674538803220),(2166,1040432130578964601),(2167,124826276807602585760481284),(2168,36573769426860688531464212),(2169,123707944009792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c34984eb1659 0x19fc3d288089363 0x1f2c4178e26994b 0x34c66ec87870f12) (w 0x240274dcca5125e 0x3a6e42f8e9b21ce 0x3f9e72180370241 0x1cdc175840b0412)) (q (w 0x27541da82b705e2 0x217a83cc8130f12 0x69c0155097994a 0x20746c785151a0a) (w 0x1964331869309fa 0x369452890770d72 0x223c1c2855b0362 0x36c07286f1212e))) (q (q (w 0x43ba015ce9b036a 0x36964d98a651f32 0x41a435c81f50b91 0x15343788385203e) (w 0xac65289008b93 0x43a443d402b90be 0x14bc2ad888515f2 0x109c0058ae890bf)) (q (w 0x17fc4128d1f094e 0x2ba614c8f430c0a 0x407c7018f830c3e 0xc3c28681b910f6) (w 0x36c284885f0dd6 0xac0da80e50ce2 0x34cc2f090908373 0x19f42848c8f212a)))) (q (q (q (w 0x220a42fc1b90056 0x3e2c74dc87716d2 0x27646ab8f8d03fa 0x20b46184f8d81ca) (w 0x1f2c3fa868d04c6 0x14143808c41203e 0x12fc46b88e310ee 0x1a7c035844921a2)) (q (w 0x14bc06f80e701ca 0x187c14f86488893 0x236c4418b9b203e 0x48429784bd0892) (w 0x16cc2bf85831a4a 0x3e3439687dd01ca 0x1bac28683271a66 0x6e40da802b10be))) (q (q (w 0x11268678e168373 0x428443d8ec10ab6 0x6e41f386ed0616 0x6e60da80e50056) (w 0x1bb64d989d918c5 0x380c7c181f515d1 0x407c30f850d0ce2 0x3a2a42fc6eb0ab6)) (q (w 0x1ae46538649094e 0x34cc0d88385053a 0x407c30f885f064e 0x1bac33888850ab6) (w 0x21f2574c50d0a12 0x21da618c32110be 0xe142244b6996d2 0x3a6c224c6eb0ab6))))) (q (q (q (q (w 0x34c461883271a66 0xac06d850d15d2 0x6e417581b501ca 0x234469990628373) (w 0x27b406d885f15d3 0x6e401581b50cfa 0xfbc1cf8c7a9863 0xc3c5744c6387e6)) (q (w 0xac33e89ed11da 0x12fc6204ae98372 0x160c2bf8d25180a 0x2ba43d290d10fba) (w 0x27b4618887901c6 0x23c447e867d0d3e 0x6d4015850911ee 0x3dfc7c5402b8372))) (q (q (w 0x40147c541b98d22 0x2ba6348855b11e6 0x31ac30285611e29 0x1a4433a8df71b2a) (w 0x30c68618893110a 0x19c47590d91099 0x1cdc0904ca780d6 0x329e2ad8ca71026)) (q (w 0x95612a85c90659 0x30c44cb8ca70cfd 0x172601581b501ca 0x37d43028561197d) (w 0x19d46fb8d9518d6 0x430c06d85c90d22 0x6d40728c310ab6 0x251a2e4c4450056)))) (q (q (q (w 0x243c45289250f12 0x2ba40dc8d5d1026 0x329e4b689710cfe 0x18142b08507197d) (w 0x31ae6ca8c6b1bea 0x42d434886751bee 0x30c42ad8ca70b92 0x430c0da80e501b6)) (q (w 0x38d472145c98056 0x329e2bc8ed89863 0x310265fc41709f9 0x160c6928039093e) (w 0x14147be857f0242 0x3872701c99112a2 0x380a1eec3dd199e 0x39c015869f217a))) (q (q (w 0x204c39b85c9036a 0x204451588091366 0x313c4834e178cfe 0x21ec2ad8d5d0d72) (w 0x1b6c350839913aa 0x28ac70b8e030d22 0x1e843c487371366 0x19fc40988091022)) (q (w 0x39c072802b0d3e 0x36fa2e4c5c9036a 0x24644568e1b069a 0x6e41cc86b9125e) (w 0x1a842ad8d5d15d2 0x265c44786910db6 0x6d4072802b0b92 0x23ac6998b708b93)))))) (q (q (q (q (q (w 0x17242868963061e 0x217c1934ae98056 0x224c57484498892 0x1424072802b12e2) (w 0x217e0da80db0b92 0x189c574c56d18b9 0x38740dc8ab0989f 0x3947bf8c4f0d42)) (q (w 0x9a2627c6d90d22 0x2a343c38eff0e8a 0xe6443e89d5207e 0x434438486a11fe6) (w 0x222c439887b1106 0x281449242698816 0xd3422488a5121e 0x9a42ad8d5d0d72))) (q (q (w 0x1b6428686b7189e 0x36c284885f0d22 0x6d406f80e701ca 0x155c76d42698b92) (w 0x38742b5856d0b93 0x1b6c3508d9519fa 0xac48286750d22 0x1b74635485f84d2)) (q (w 0x6d406d8df70a9a 0xac48286750d22 0x40f41f746dd84d2 0x23bc694834d11da) (w 0x1a443dc88f30d72 0x1a841cc861b0db6 0x1ee60158269120a 0x23e401d85dd1979)))) (q (q (q (w 0x26cc75e81650a0a 0x38c24e84af0e8e 0x15c43f387dd09d2 0x15142bf8d3d10f2) (w 0xe643dc852f0ab6 0x23dc36d86a11b2a 0x240442f88990dba 0x241434881b50b66)) (q (w 0x172201dc02b04d2 0x3b542bf45c98a8a 0x386c43c87970fba 0xe64476844911de) (w 0x23dc35086b71fe6 0x9a4482803b0a12 0xae0da80db0056 0x178c43288bd10a9))) (q (q (w 0x6d406d8cc90bba 0x1bbc015886d0a9a 0x376442c403b87ce 0x19fc40987890076) (w 0xee015885710da 0xac18385e310a9 0xcb458f82948dbb 0x4f41c18d05005e)) (q (w 0x1ae435a8f4d09fa 0x386434984eb0a5a 0x3d1c377859309b2 0x191a14ac54d033a) (w 0x1a545e78cd70c3e 0x38643028d2d1752 0x1b7414a85630b12 0xec42d819d1e8e))))) (q (q (q (q (w 0x15340da80db088a 0x4394377802b10da 0xee015886310e2 0x202214ac3231d5d) (w 0xc8c2d9867f0dda 0x6d442780e910e2 0x954872802b10ae 0xec4288e2b10b6)) (q (w 0x21c40da80db10c6 0x219201dc02b10da 0x9560db81bd1b6a 0x3c2a35ac4e90a01) (w 0x301461f46dd831a 0x21b23dccd250b06 0x1643d4485f8bc6 0x29fc10984c11dfe))) (q (q (w 0x15fc69285830752 0x1b744188dbd0522 0x156c82a86f110b6 0x1e8443483230b66) (w 0x28ac4d988130ebe 0x43a442a82551022 0x21846ab81fd03c6 0xb4a02cc67f1012)) (q (w 0x1c541ad90670caa 0x1bc415447a99026 0x1643d4884e8553 0x2154430825501b6) (w 0x16633f880921d2 0x36f43638a811965 0x21441d585831a4a 0x2184154885b00b2)))) (q (q (q (w 0x43a4515885510be 0x202440887a113b2 0xc8c0da867f1026 0xac42b886d10d2) (w 0x15d422a8f0680b3 0x2c7c30f81b70c92 0xe0c1b98bcf05a6 0x1bc4156860f069a)) (q (w 0xbb41d2885b065a 0x27645158ca710c2 0x204c40488110e2a 0x16442c82b70cfe) (w 0x21b4438803b0af2 0xa5201dc02b10ae 0x3d9c27f40598d6a 0x2a6c4d486c703c6))) (q (q (w 0xe944da89b313b2 0x21546998bf284ab 0xac33e89f7061e 0x95454e42a98076) (w 0x2b3a176c2b7074a 0x1bb222ac3b503ca 0x1c94665460f81d2 0x219430787750fba)) (q (w 0x216c51a83211a66 0x112415b884f05da 0x16cc4fb82a910b2 0x218c33e88570646) (w 0x6d406d803b0a12 0x3c9a01dc02b10e2 0x39ea154c6750dbe 0x216c36d86a11612))))))) (q (q (q (q (q (q (w 0x204c3d087890552 0xac42b886d0cfe 0x3872154c03b0d22 0x2b7429786b91cca) (w 0xe64427885b06b6 0x1a4435084491fe6 0x142443186b70db2 0xec15481b501b6)) (q (w 0x14a0dac02b10ae 0xaa621f85cf0972 0x6d2176c5df124d 0x142c47b44498a16) (w 0x183e04f80c08973 0x1b1459e86851c8d 0x1c9659a8d848d6f 0x3e46bd835b1109))) (q (q (w 0x1ad44e147a981b6 0x204c40489b30f12 0xadc6078a670cfe 0x217e33f88130f12) (w 0x22f643b8937112d 0x28724e1cfd111a9 0x2a6e18688dd0bc6 0x1dac63a4a9d836a)) (q (w 0x2cf63c48dd89613 0x2a74487867f1026 0x181c79b4ba992da 0x30fe35c86bd0d2a) (w 0x217c07080e90e11 0x156c442835521ba 0x22944b4834d187e 0x115415b8c0f1216)))) (q (q (q (w 0x115633f88130f12 0x332c0db8e3912c9 0xc7c46e845505a6 0x2ea476489251406) (w 0x2a7448782b71216 0x19fc40987890e2a 0x25b40da81190646 0x6d425c844912e2)) (q (w 0x332a22ac1b50a22 0xd6c66544b9856e 0x280e0ee82e890bf 0x47254ec1e914c9) (w 0x2ea615b81e919b2 0x275417883651839 0x1cb453a89b51af6 0x39415b811d0e5e))) (q (q (w 0x1cbc53a89e0981f 0x272e0728d771396 0xbc460ec5b70a09 0x47439689b51366) (w 0x35ea627c2b701ca 0x190a635c11d1662 0x37d42ff8ab10c42 0xab46ae8c4f20e2)) (q (w 0x329e1d98e6e98eb 0x29941b283551ff6 0x31ac4da89b31c36 0x22246bb80e50e5a) (w 0xd5615b897f1152 0xd546278c7510ed 0x29921b2ca5f1aba 0x1dd452fc9b3183a))))) (q (q (q (q (w 0x2ecc2e8897498eb 0x31ac607834d12fe 0x296c3694cb381ca 0x3bbc84c856b13fa) (w 0x296e1e98dab19f2 0x27f45d9854515dd 0xe3a664ccf90d22 0x14b447986b9027a)) (q (w 0x1b44606865d0a8a 0x3c4c6c08f8b1b56 0x3f2a699c69119f2 0x3f145e78623150e) (w 0x2a1e15685d10bae 0x281c33b909f2131 0x2a1c2ec85d111a6 0x15c2503c6bf0d3e))) (q (q (w 0x1b4c2a286b31bde 0x1ace2ec88d28ae3 0x8dc6c086771f11 0x472543c3d3179e) (w 0x37be07287778eee 0x29d45564df7856e 0x3946bb872f0e5a 0x380e2ed895e955b)) (q (w 0x383a70bc5d512f1 0x63c61f4e478bfe 0x175c7e44c3f8ab6 0xc1c48e4e658ba2) (w 0xe14607c893181e 0x39ee0af899107ce 0x21c473d8c3f181d 0x57c4c883e7063e)))) (q (q (q (w 0x27547418786981f 0x2ea60728ba89cf7 0xd946bd8c7510cd 0x31d4503891298eb) (w 0x197422c84fd01b6 0x8dc2b88d290c92 0x15e45e783c70c46 0xab463ac383069a)) (q (w 0x41ca741c5790a2a 0x15e431185711bea 0xa841e38bcf0a1e 0xa86741838306e6) (w 0x3b9c70c8c4f140d 0x15e428a82ad1bc6 0xa844fe85570a8a 0x143c5d99072989f))) (q (q (w 0xa8634882a1189e 0x22244278365140d 0xa86150831f1aba 0xd961b98cd718e9) (w 0xf1c78886770659 0x27f461685450c0e 0x15e428a82cf06ca 0x10b446d43658542)) (q (w 0x281e4d98505153a 0xa841b2850f1189 0x2ea470c42a19f46 0x36042b58ee71e2a) (w 0xf4c6d58bcf150e 0x15142ec8ee686cb 0x2314287836513fa 0x36ac67c8d5d14b6)))))) (q (q (q (q (q (w 0x32cc70c436587a6 0x36042b58f151753 0x1afc1f38bcf150e 0xf4c6d5815f0d22) (w 0x2ac45d48ee0950f 0x2a1c4fe83070a8a 0x1a4435f83e7063e 0x36ac67c815f1aba)) (q (w 0x258a1b2c36507a6 0x2f6a543c50f0bae 0x6c480f86b91bca 0x2ab20d8c55b070a) (w 0x224c7328ba9869a 0x2a1c43885150362 0x261c2bc904f055a 0xedc57589d48363))) (q (q (w 0x5fc5518186950f 0x270a551c0a12192 0x175c49449c3859e 0x30b62ee892697b7) (w 0x35425edcbdb042a 0x37943248c0d08b2 0x156c80f82990c46 0x2ab461c887d01b6)) (q (w 0x2f6c511892310b6 0x270e67c834d1386 0x17441cc86a106a9 0x288c42d8e7b1fa2) (w 0x188469489070bba 0x1514493887d181a 0x1ae45d986070ab6 0x1a4416789c31476)))) (q (q (q (w 0x2bac088435599f2 0x116432449c3856e 0x15c46fa906088b3 0xf1c66b823f0c46) (w 0x15c61bf838306e6 0x15c2575c5db11a1 0x3e8c83045719f46 0x15e42b886911766)) (q (w 0x2f6c1898d1097b7 0x15c43488bb31f46 0xdfc73245718af2 0x190c7208fd297b7) (w 0x17fc2cc8fcf1962 0xc4c47585df12fa 0x24141bf8bdb130e 0x188c6ea864097b7))) (q (q (w 0x33e42a28c0d0bfe 0x313c13c8642989f 0x17444938a090bfe 0x23bc56086230d3e) (w 0x177451188b29413 0x58c2be8145023a 0x26cc39b87470fba 0x10a425e85050f9a)) (q (w 0x177c46a8e630c92 0x40dc1cc8279124e 0x188c50489290d42 0x31fc34f83771582) (w 0x227447788bb10fa 0xdde2e88926828b 0x15d2459c6911766 0x12a42ef88d5155e))))) (q (q (q (q (w 0x22cc4948d95095e 0x15144938c0d0c42 0x1a440a28a111766 0x15ac6c0414599f2) (w 0xe0c1b98edb047e 0xdce1e98dab06fe 0x33242a285d11dcd 0x3e8c6d5837313fa)) (q (w 0x36aa1b9c3d319f2 0x32dc60688b387b2 0x26d44d98ea89413 0x13f422c8514955f) (w 0x2124033895e88b3 0xe0c1e38236989f 0x31d6275866c846f 0x8dc1e386071999))) (q (q (w 0xcec3364cb38cde 0x37d4479859b071e 0x1a84788854509d6 0x34682438f8d22) (w 0xb7616e82cd09fa 0x332630382510c8d 0x188c35c8f8b071d 0x1a447888b4b0a8a)) (q (w 0x33262548cc8871f 0x333615f80cb1b85 0xf8e119823507c5 0xb32574c62115d1) (w 0xb3633684fd01a2 0x370e34883e11c39 0x2432731c3b71cf5 0x3dbc5054e659c62)))) (q (q (q (w 0x3e8470d4e8381ca 0x1cb453a89b51366 0x38c44b14e8b8e5e 0x3f340914e9b90e2) (w 0x3abe1ad80e51d53 0x16a26d4c55b1b51 0x29947c34ec189ee 0xadc1ad8dee9db3)) (q (w 0x3cc43498f2c9bdf 0x1a4c6974ee19a5e 0x356430e84f71e5a 0x3162783c5ff1abe) (w 0x19c4264e8b9d16 0x3c9e28888549e2b 0x80c27c800b1405 0x280e13d8ac11806))) (q (q (w 0x284468282e31a3d 0x11042a2800b13ae 0x280c70484af1c32 0x113c3508f070cd2) (w 0xbac2ed88670f2a 0x21847938c7f19f2 0x144454b85110a1a 0x237a171c51110e2)) (q (w 0x9e45304a978ba6 0x2ecc84c8ac10c56 0x176c54b859d1bea 0x31ea530c66f0d22) (w 0x22e40a18163024e 0x1e1c02d811d0e8a 0x2abc5a48b3f0e5a 0x220c0f490350746)))))))) (q (q (q (q (q (q (q (w 0x143453088db12b6 0xc5c2058a211176 0x3412093c2eb05c6 0x11044eb84fd0016) (w 0x382406d84af2132 0x199c3968a03023a 0x113c35090190cd2 0x143463f88e10f2a)) (q (w 0x4054454414385d6 0x19bc6b186a10c56 0x4843968aaf1ec6 0x288467c814300d6) (w 0x13dc2d84143862e 0x37d42ff8bb305c2 0x151461941638d22 0x12bc2208fc70016))) (q (q (w 0x280c08e857501b6 0x2abc33486670e5a 0x1e5422786a10c36 0x33e40a18959206a) (w 0xc5c510850d18fe 0x58c171812705d6 0xc1473288d2824f 0x10a45018e088287)) (q (w 0x113c35089af0cd2 0x234c489890d00d6 0x58c0938143060a 0x49e1718c7f0a1a) (w 0x411a0a1c3171441 0x36c47f41639c8e 0x332455a48ff89fa 0x275e31086771a52)))) (q (q (q (w 0x3602501c5611b29 0x177450e4a218ada 0x2f3c7ec4a6192ca 0x9fc20e8e849867) (w 0x13f422c851508b6 0x2ea4442427f8466 0x9fc3318da90d72 0x218c47b8c33055a)) (q (w 0x255213fc96d14c2 0x1a4c6dd85dd1bca 0xd3435e86b90c0a 0x116661982ad18d6) (w 0x259422c8307121d 0x218c13f80db11ee 0x9fe189896d14c2 0x17748328fa912a9))) (q (q (w 0xf4c6d5445992ca 0x15142ab8dba88b7 0x8fa664cee11753 0x1a5479f8f051bda) (w 0x2f3a682c5ff0cc2 0x36726f6c2ad1bda 0x17744304e6587a2 0x34147704e8590ca)) (q (w 0x39963168e649a0b 0x41a79bc65d09f9 0x2e2c4ea4f63819a 0x2d3e5a78c589717) (w 0x2944708866110fd 0x236a43fc5ff1a5e 0x2cec08e4e118baa 0x19544ce4f678746))))) (q (q (q (q (w 0x3a3a7c1c1111eff 0x15d44da89b30852 0x2cfc09081e30e5a 0x3e261c48c029f0f) (w 0x15c27c6c6231fbd 0x28847ee437386e6 0x15ac5774f999b56 0x22227e2c56d1f43)) (q (w 0xd341ad86b90ab6 0x1ae27e4c8e11996 0x332c1a6835b18d2 0x217c7774c69912e) (w 0x15b42b58dc31562 0x36543508c690372 0x6e667c86911f92 0x25cc4538fc51b29))) (q (q (w 0x1a4415b81110372 0x15b480a41b999f2 0x32dc4598ee690bf 0x217c5378d810a8a) (w 0x22ce67c869111f6 0x1ee2558c56b14dd 0x35ec169801f0e06 0x35b44088a2b0e2a)) (q (w 0x26cc15b8ffb0d6a 0x19fc40987891012 0x30fe1c28c3e8f73 0x82634c7b318f5) (w 0x235265bc233053e 0x370e46888d305fe 0x300c72c826321b5 0x14bc29987b30712)))) (q (q (q (w 0x160c2bf8d25097e 0x3f2686d8e589f8b 0x3f2e26185370b09 0xe847e6c28907e1) (w 0x3f144494fc99f92 0x267458c4fc59322 0x15c27e8c4e70d1a 0x19f44758a5b0542)) (q (w 0x17c385457191aa 0x423452dc4690f7a 0x301407281232116 0x34427e9c5831a4a) (w 0xee35f850f0076 0x16f47214fd98ae2 0x28dc01e83b501c6 0x141470d811d1bfe))) (q (q (w 0x21dc35a831510aa 0x3f6416788bb1b86 0x1cdc4d989d90ae2 0x19fc40988090f12) (w 0xa82071c8d711aa 0x177c07142a186ca 0x5147898a6e81c7 0xd9667c82cf1426)) (q (w 0x15147898d811411 0x33e43488365028a 0x34020a2c2cf06e6 0x311c76940e381c6) (w 0xdcc7d182a086cb 0x15c6493867d12fa 0xd94504c50f10c9 0x204c39b893d088a)))))) (q (q (q (q (q (w 0x349440489d91366 0x19fc4088a2b0b06 0x2a2a1b2c57111be 0x15c61db89cf1102) (w 0x3ed468080e306c9 0x2c742e881b881c7 0x19fc40987150f12 0xf9c1ee838e86cb)) (q (w 0x402a1c7c6770d22 0xe3c1ef8ae51b56 0xe3e47588d319f2 0x28ac16783650bbe) (w 0xd96071867f1022 0x1a446d58a212035 0x3bbc84c8ab087bb 0x234444b8cf907ba))) (q (q (w 0x2abc2ef888191d6 0x3c42558c67f1012 0x57c1eb859b18ea 0x31fc33b82c1209a) (w 0x234c1c788810d22 0xd9455885df11d6 0x38c33f88111456 0xee167803a86cb)) (q (w 0x21521c7d0c11a21 0xd7c68a48818a1e 0x1054558c7bd14aa 0x14bc7c4826315cb) (w 0x30142c1857f1a4a 0x111446888bb10ee 0x177c6248c471b36 0x27644088a2b0076)))) (q (q (q (w 0x204c3d088091366 0x38c68083650cfe 0xe643508d108077 0x204c3d0835b07de) (w 0x6e21b2c0e30cfe 0x1ae47f789110bb2 0x237c1b288870ab6 0x1c543c486910076)) (q (w 0x6e6071867f1026 0xd961ee8fa114dd 0xd944538aaf1b7d 0xd343118d291222) (w 0xd9663f8a111f12 0x244463acaaf15f1 0x18841ee8d29114e 0xd94297854515de))) (q (q (w 0x33e40dc88f918fe 0x1ef20dcc0e30076 0xd6c6028a7f0522 0x34a633f88111456) (w 0x1054694838f110d 0x160c69289110a5e 0x27645158e270afe 0x19fc40488111366)) (q (w 0x237c49e8975088a 0x34946028ae4871f 0x20443d08a2b0b06 0x276462489b31026) (w 0x454605857495cb 0x2cdc30f81fd0cce 0x38ac4538d1118fa 0x1c9448882c11f12))))) (q (q (q (q (w 0x25f4859838f11f2 0x38c680803b0372 0x38e20e8e688077 0x3ed20dcc3a91f99) (w 0xdfc807403b8076 0xa821c1ca510706 0x97401042a18cfa 0x17fc1c14021818a)) (q (w 0x23fc20d88c48707 0x19fc72388130e2a 0x29446978663059e 0x2f7c17384fc871f) (w 0x2f7e2f1896291ff 0x3cb43128fed1189 0x31267c488ff0836 0x198432c85ff11a2))) (q (q (w 0x294469786930cc6 0x176447d4d29871e 0x34a41c78a511c8e 0x198433186931892) (w 0x17fc6978a510cb2 0xfcc6c88584871f 0x42cc1c74c49869a 0x5420985a8871f)) (q (w 0x17fc7968013001e 0xe3e1c7803a9a53 0x58a6c8c29f047d 0x36fe01d838f059e) (w 0x23dc47f841b1641 0x17fc69786631b7e 0x36fe1c788dd0076 0x178c32084cb12a9)))) (q (q (q (w 0x58c56086251b87 0xec2ff8dbf1752 0x370a0b1c38f11ba 0x2ea446e90470c3a) (w 0x17fc1c7816314a2 0x104c2d7403b8076 0x4c0078f2d002a 0x236a0b1c5570a8a)) (q (w 0x17d42d4438f8a1e 0x1ecc7e884c88b5f 0x349474c84150f62 0x276451583ef0b06) (w 0xa3414887a11366 0x29fc40988091022 0x42ec01d47b18cfe 0x1b6c4754dbf8af2))) (q (q (w 0x20226e1c5790076 0xa3c3de4f11966a 0xfcc1f785dd1d32 0x1ecc7888a7106b6) (w 0x30146928583082a 0x1e8447188d71b86 0x20244ec89b31026 0x237c33f88111456)) (q (w 0x2fdc6a44dc39b7e 0x30ac1f84f11a15e 0x10547888ae50752 0x23ac6028d250b06) (w 0x1e8447188d70db6 0x27644d988130e6e 0x2b964088a2b1012 0x15e401d8dc310aa))))))) (q (q (q (q (q (q (w 0x39226e1cdbf0cfe 0x34942c184151efa 0x1a7c36d88eb0afe 0x238c46b85790076) (w 0x28ac40489d91366 0x370e6e1867f1022 0x30866108cff02b9 0x3b4a29ec7a70a79)) (q (w 0x34942c184151e22 0x1bc41764415980a 0xbb66e185790076 0x1e2438589d31ff5) (w 0x26cc35a8d9b1026 0x1845fb47a79012 0x27644d990b697ef 0x2044515880919ff))) (q (q (w 0x3c4662389909da7 0x2fd264eceb11939 0x2fd62ad81030716 0x1ec2758c5df1b85) (w 0x143c23e47b186b6 0x10527e6cdc31f43 0x1e6c4d989d90e62 0xe7c1d48ab10f2e)) (q (w 0x160c3de829117ae 0x2aca20ac7e3180a 0x2ac62c18c53093e 0x1052559ced30cfd) (w 0x1f427e8cab320a2 0x2cdc11f820103a2 0x5a4097812d05fa 0xb0436a815b02d6)))) (q (q (q (w 0x2fd44888c2f0cf2 0x6d439281030716 0x3f44443855b1a22 0x3f344328e2b114e) (w 0xbb41f38dc30cfa 0x1b6c4be893d12ea 0x5a675885790076 0x7461af828d07e5)) (q (w 0x5a4176c7e31a49 0x264c309864482d3 0x17fc2cc8e471ff2 0x1b0413985fc9327) (w 0x26a632789a9166f 0x17fc4918deb1251 0x36fc2ec85e30de2 0x2fd60b485790076))) (q (q (w 0x30be3d987fb1351 0x264a6dfc50f12c5 0x23ac4708a4114e6 0x29ce275905a9327) (w 0x29c214fc29f1545 0x383a45ec8bd0e4a 0x370e2ff8d5505c2 0x187465b8c89047d)) (q (w 0x1a4c79680a309a6 0x64c6e186bb0d2a 0x16642d484211aaa 0x14bc26388370bfe) (w 0x22f43f1857f0b06 0x23ac0b48445118a 0x2fd42bc803b0db6 0xc0c48648bd871e))))) (q (q (q (q (w 0x258c3d8872511ea 0x178c08c832312b6 0x1b6c5fa850f1106 0x22f42f185790076) (w 0x13fc3e389928f63 0x392422384e70d1a 0x15fc2c18d25097a 0x464191869f1566)) (q (w 0x236c3f188eb11c6 0x15e401d86db17ea 0x143c46285b30282 0x1f1e0b487b10ab6) (w 0x9044ec86851631 0x391c23d88091b5a 0x1c9448683030cfe 0x16cc2ff8bf51566))) (q (q (w 0x36fc28788c50b32 0xec36d87c70bc6 0x1ec60b487b10af2 0x215443b8ae50cfd) (w 0x15e401d87b117ea 0xbb455984148f8f 0x220c4ad896305db 0xbb220ac93510c2)) (q (w 0x2504433888912fe 0x106c2d48599209e 0x1f1c2f185d9082a 0xec36d87b117ea) (w 0xee0b485ff0af2 0x762176c67d0a29 0x36b40808103071a 0x3b0c2d486611a3e)))) (q (q (q (w 0xec2ad82ed0836 0x1ec40b485790bfe 0x19b416f8e548077 0x16644e4896282d3) (w 0xa8216fd04f0bc6 0xdcc5ed44158de2 0x130c23447b18de2 0xa5600f82948f8f)) (q (w 0x20f407c8e291e15 0x1a34520889d10fa 0xc8c34f88330a7a 0x30ba346c52f0232) (w 0x1bc46e547e389ce 0x1adc1da90dc917b 0x21d447787b901d2 0x1ecc23487a7117a))) (q (q (w 0x17fc18c8df51e22 0x1c5408c83230d3e 0x167440489d91026 0x160c25f84bd1a4a) (w 0x28ac2bf85330a5e 0x22f451146b79022 0x389c4b147a78bfe 0xec28787a71bea)) (q (w 0x1ee61cd87608f4f 0x34ca43ac50f1145 0xa841aa89d50732 0x6d435f869f1896) (w 0x37c38542a1859e 0x14cc620435581ce 0x15fc6928505093e 0x40924c9c01b0b06)))))) (q (q (q (q (q (w 0x312c60749c98db6 0x39c8784a419266 0xf425285bd197a 0x28dc52088b095cb) (w 0xec104869f15ca 0x117a520c5050d6a 0x13a40764ae58836 0x141400d80391326)) (q (w 0x366c090811d0a02 0x2f6e18989069327 0xea1b9c41506e5 0x135472d4415863e) (w 0x106c45e8ded1e66 0x41bc4308fc10bfe 0x16cc34f86f1082a 0x105601d85d70ba2))) (q (q (w 0x175c20a8a2310b5 0x1b7c7d18372882b 0x1b7e0da886686e7 0x2fd620a803b063e) (w 0xec10a8c2d1445 0x249c35b868c842b 0x24ac01d85dd098e 0x3b4c2b8880913b2)) (q (w 0x160c25e8d250afe 0x24cc51188111456 0x24a4483867f042a 0x85620a86df17ea) (w 0x1bc433e81b11209 0x27645208a648363 0x175c33f88091366 0x3b842a28eda882b)))) (q (q (q (w 0x3ec445e8ded09aa 0x1a7c83089e711ea 0x1a3637885d70ba2 0x14f432486131945) (w 0x15fc6928fd3097a 0x1cdc7698f110b06 0x28ac40489d91026 0x1a3435bc67f1022)) (q (w 0x1a7c15686f10362 0x175c08c802b0076 0x6c61b982150816 0x19fc07380df20f1) (w 0x244c47d90f1130e 0xec10483730362 0x6c610a81190056 0x275420a83b71265))) (q (q (w 0x19fc40987890542 0x6c44778929120e 0x6c610a81190056 0x1ad47fd8ea107e5) (w 0x2844722834d056e 0x102c2bf852f1bea 0x1e243d085d10b66 0x20244d988130e2a)) (q (w 0x85633f88111456 0x16cc150c50f20e5 0x2ecc2978c48882b 0x1b6c34885ff1bea) (w 0x204451588130f42 0x6c433f84150d1b 0x41bc346867e9483 0x29062d981b11482))))) (q (q (q (q (w 0x6c433f868d0541 0x89611286488d1b 0x2f5c40882871456 0x186c35083990cfe) (w 0x1a360d886db0d1a 0x123e247848b0b51 0x1b7a5fac55b1e45 0x3912346ca410d1a)) (q (w 0x29062d9905d166a 0x14bc28787a71219 0x29042c1857f097a 0x20444d989d91456) (w 0x175c0d8867f1012 0x216439288708f4f 0x1e9e34681b10f4e 0x303e4898b35130d))) (q (q (w 0x954616c50f129d 0x30be33f8809056e 0x303c617850f12a5 0x20243d386df0d1a) (w 0x2022617c1b10cfe 0x1dec6d64c0f981e 0xd341ad88930ab6 0x299c12a82d301b6)) (q (w 0x204c38a8809056e 0xec2cc8f3f0cfe 0x111c3f184fe84ab 0x243455985831a4a) (w 0x6dc12a8915123a 0x17fc607850f1aaa 0x26cc4ec8a2b185e 0x102c33f88091022)))) (q (q (q (w 0x1e9c36f868d0362 0x241474f88fa84ab 0x1a340d8825511da 0x82410a42558f4e) (w 0x18aa10ac1b10076 0x16a476d90170cb6 0x106c2ad85451dda 0x279c47a8ec71766)) (q (w 0x1b6c67c821520c2 0xec34f86bf0d22 0x46401581b107ce 0x8562eb85d104aa) (w 0x36c346cd1f0b51 0x258c08e90d30836 0x1cdc2bc8e271aee 0x20244ec89b31026))) (q (q (w 0x1dee33f88111456 0x1e9e273906b1945 0x34947e987e38a7a 0x245448e8ab30afe) (w 0x290451585ff0ef6 0x204439b89b313b2 0x1a7c33f88131012 0x175c12a81b10816)) (q (w 0x35c4238477b842a 0x23b448289e7874a 0x8560d882150ef6 0xbc43bdcc310241) (w 0xe843c487371366 0x39c06f88131012 0xadc878867f1ae6 0x102c48988fb185f))))))))) (q (q (q (q (q (q (q (q (w 0x95408c802b042a 0xae01d82090362 0x51635f86db0289 0x21840d8c41b1d85) (w 0x219210ac319039a 0x16cc01d82150542 0x249a10ac5d70ba2 0xc4c49142558626)) (q (w 0x9540e68ec30836 0x9562eb85d10076 0x229c14383a3207d 0x151457783dd1bc6) (w 0x1b6c67c907306ca 0x18842548ab486cb 0x2ecc0b1865b1e92 0x1a440e690231bea))) (q (q (w 0xd9448841638db6 0x17442d9803b02c6 0x35f44c9416384aa 0x29044be872d0fba) (w 0x258a1b2c5d112ea 0x734761841b13ce 0xb3c01d869f06ca 0x58c10a82550bae)) (q (w 0x7340d841638056 0x175c0b18e45121a 0x58e015803b0b66 0x24ca0d8c3131251) (w 0xec0d88ca50f62 0xec0a28bdb059e 0x20220a2c1630056 0x22cc33f88a9155e)))) (q (q (q (w 0x14bc35c41b18db6 0x1f741f7857f069a 0xc6442842158f2e 0xe648158215155e) (w 0x1a4436d81b10d42 0x19fa12ac2cf0076 0x3a7c4384365981e 0x9541b2803b0632)) (q (w 0x9560a281630056 0xec12a831910b1 0xb3c0d842558056 0x273c39689928363) (w 0x261c1d28b35139a 0xb3c34f897f0362 0xe6470d82148363 0x85634886db0d42))) (q (q (w 0x273c39685e71325 0xe943d28e95139a 0x26cc515899286cb 0x204c40488110e6e) (w 0xd944c883dd8cfe 0xb3c34f81b1042a 0x6c448a83dc8363 0x1a7c0b1814504aa)) (q (w 0x24a2015c02b059e 0xc3401d414586ee 0x175c49141638056 0x35b435b41b19252) (w 0x1bc41b9906120ba 0x41bc2228313055a 0xec34f9073028a 0x333c6fa421582c6))))) (q (q (q (q (w 0x34947e9853c84ab 0x204c39b8ed30afe 0xdce33f88111456 0x28ac12a89330f4e) (w 0x202440889b313b2 0x24a4477885b0cfe 0xc04183891f1256 0x58c10a82ed088a)) (q (w 0xac01d85790d3e 0x3e2414c90a4842b 0xc3418081b484ab 0x85601d802b042a) (w 0xdde71e830d0369 0x41b21eec00f0821 0x1ade35f8fef20e2 0xac35b8ccf0d71))) (q (q (w 0x1a4433f88111456 0x1cdc8308d770db6 0xa84837867f1026 0x1e9c1d48c9c8d6f) (w 0x34941b98a811946 0x2acc6238d9b0afe 0x276451586b720ba 0x19fc40488111366)) (q (w 0x41cc222869f20c2 0xc0410a82a120de 0x23d2150c02b0076 0x293a1b9c8fb0bae) (w 0x1e4c32282430c26 0x12f41438c2b1d32 0x29fc1f784690f66 0x301455985831a4a)))) (q (q (q (w 0x1c543d0835b126e 0x366c4088a2b1026 0x20244ec8c471366 0x175c43046b78cfe) (w 0x14523d3c8670f27 0x58e2bc867d02c6 0x275c00a80130825 0x37d451d8cf90a8a)) (q (w 0x3e723d8c5ff0db6 0x2414072867f06b6 0x85c17e48b390e2 0x205449bc6690cb6) (w 0x1adc71588991e1a 0x342235bc1b71166 0x1e8439b871501b6 0x204c68f81f3069a))) (q (q (w 0x19fc2ad8c971b5a 0x198443889051126 0x1aec06d8f96902b 0x434c459c6611a3e) (w 0x204c40887151456 0x104a4c9c5790cfe 0x3cc49b89e7822a 0x156c44c8d1f1e1a)) (q (w 0x20544c988791c56 0x16a40db87b10d6e 0x143c7b48eed1d86 0x85401581630836) (w 0xc0401d82a10bfe 0x253a0b1c02b0076 0x3c7c0da850f21da 0xc0401d802b02c6)))))) (q (q (q (q (q (w 0x58c1bb803b0056 0x35da015c02b0076 0xee33f88130e6e 0x23120b1c02b208d) (w 0x58e0b182158a0e 0x2cba150c19b0b25 0x45417e437789d6 0x1ec601590648d6f)) (q (w 0x1ec63d8850720e5 0x3a40ac0df2115 0x14124c9c4cb09aa 0x34147a64a3b886a) (w 0x3f8c80b4a418a9a 0x1bbc5204a4f8c42 0x255428788629483 0x58c01585d71482))) (q (q (w 0x379c6644ab38f62 0x17fc76482ad117a 0x1c5445948bd924a 0x19fc44288130ab6) (w 0x6dc0e688f70076 0x17fc20d85a91d86 0x2f6e01585d712aa 0x1d6438088b916a5)) (q (w 0x29045ed47598ea6 0x2ace0b187b11566 0x259c0b18a410f61 0x2d1a0b1c02b1566) (w 0x14422043c38786 0x2ea23d8c5c50b8e 0x3b24156827f08b2 0xac7da867d124a)))) (q (q (q (w 0x116680c897084ff 0x1164559c3a508ed 0xc04487867f1012 0x3ed453081b504fe) (w 0x142c13fc1630056 0x22e45a9870888b3 0x1ade10086b694c3 0x8825a9c2391f11)) (q (w 0x133c2ba8e7705c2 0x3e2412a8f050c3e 0xe245a98b1f0d72 0x300a12ac6ef0a9a) (w 0x95432c86611e86 0x15341c48b53163e 0x11640da42558dde 0x9fc0b1825502c6))) (q (q (w 0x95613f85071a02 0x255401585e311b9 0x22f412a427f8056 0x29cc6dd44598056) (w 0x2f8436b86af0c4e 0x166456685ab1e36 0xf6411c86750d22 0x22140cb8bf48d5f)) (q (w 0x1abc0db82d306b6 0x1ea415b8111114a 0x8e4015825502c6 0x65c186890e832f) (w 0x3edc40987890e2a 0x6d447b84550cfe 0x9542cc8f3f0056 0x9fc22c8e3d02c6))))) (q (q (q (q (w 0x58a015c16304aa 0x3fac82b41978892 0x1bbc2cc8f4d0bfe 0x153412a81631582) (w 0x15346f9802b032e 0x58c6fe82550056 0x327c4bc402b84aa 0x1bac378892e82c7)) (q (w 0x25647088956832f 0x9562ed890c8473 0x9fe14987070ed9 0x25ca224ca9711c1) (w 0x11662ed84558bc2 0x10d44d744498892 0x17544ac46af80b6 0x8e622482388f53))) (q (q (w 0x23aa224cf2711cd 0x1afc09348bd824e 0x11c46be8d3a824f 0x2c7e0158b6c94e7) (w 0x48439687370479 0x257c0158ee8847b 0x2db677186dc96a7 0x2f6e0dc90db07dd)) (q (w 0x2f6c3848d7d0d69 0x2fcc035823c97b7 0xd94469423d8b66 0x2f6a1b2c2cf0892) (w 0x1cb4090803917ee 0xe943d28e730f2e 0x256c4418861121a 0xac34f8365047a)))) (q (q (q (w 0x6d4182840b1176 0x8f637582390a22 0x187430f8ba91f11 0x243c03583a51f0e) (w 0x8f464788dd10c6 0x8e428881b5060a 0x3e1a11ecb1f0dd6 0x186c350806b0732)) (q (w 0x23745b98863121e 0xd960da8305191e 0x1cdc3cf87e71f89 0x247403581210e6a) (w 0x49c17188bd12c6 0xc14205823d06ca 0x1bac28881b51176 0x49e11c8b1f0056))) (q (q (w 0x50c11ec5110369 0x49e11c8b1f024e 0x19647ff41438a12 0xac0a18b5285c7) (w 0x1a3c1d786c48287 0x171430c823e86cb 0x198434b869918fa 0x1b9c30d8d350e0a)) (q (w 0x6942c94449879a 0x2c7e4068d1a917b 0x2d4e47e8d1b1255 0x346a5b9c61d17a1) (w 0x1bac78349db93b6 0x25ae0f2896a9753 0x25825edc5f51a35 0x29a25f0c96f0a0e))))))) (q (q (q (q (q (q (w 0x25ac1784a698746 0x2fce15b80df01ce 0x171c2e280510405 0x196432f8ba697eb) (w 0x300e02882fc974f 0x8e22b0c5611d9d 0x8e617f81b50a0e 0x15346974c0f860e)) (q (w 0x1832607c6f3181e 0xbfc33083070d5a 0x15346f9854d0de6 0x8e61838239181e) (w 0x11ea306c5d312bd 0x8e2356c5ab04b2 0x151c1bb42398a16 0x303e1b48df686ef))) (q (q (w 0x472618c3691bd1 0x2d2200dc1210036 0xd401b8d070cae 0x6c09080ed0caf) (w 0x2abc7b3872d199a 0x48405885829883 0xfc470d872d0fba 0x6ac0634c49a07a)) (q (w 0x2f463388bd09897 0x327675e805118f1 0x2ec2651c3671e2d 0x34948404cb78aea) (w 0x26cc7be85050b06 0x33264088a2b1012 0x3494682c53108d1 0x1a1c6298d078afe)))) (q (q (q (w 0x1dac3b0878d0782 0x342614587bc8783 0x2f5c33f8d6f04c9 0xaf401b88c284cb) (w 0xbbc179801b0242 0x1e245ff873704ca 0x472699c67f1026 0xd6c39f4d6f81b6)) (q (w 0x370e1ae873e9ae3 0x16c208bc0cd022d 0xb540db865117b6 0x2e2a5edc35d05b2) (w 0x27844ce4b8b856e 0x1cbc3968a751366 0x376a4f0c0e5023a 0x28542bf4dcb86ba))) (q (q (w 0x376e2ea87d0942b 0x2eca3b1c4890ec5 0x14126f3c6910db6 0x294c1774de98856) (w 0x37b67be853a9bd7 0x11023ddc7bb01ca 0xd746704dfd9f22 0x337427e4e11856e)) (q (w 0x2a4266ec52f0a72 0x3cd40f74e298ca2 0x416470241ef8856 0x186c33086970d32) (w 0x265a702c6e51b2a 0x3b741f84e3d8ae2 0x39641a9836118f6 0x1ac09087350f3e))))) (q (q (q (q (w 0x258c4758933123a 0x143418d8317060a 0x1c0606f87009c8b 0x102c5ff89d501d9) (w 0x26ec7804e4785d6 0x6f483e4e5994ea 0x176c4b14e5b81be 0x39de2e9897c9ce7)) (q (w 0x3a864cb831b1209 0x265c660c50d1981 0x23ac2868e729d63 0x26cc1078dfe9d8f) (w 0xd8c3968b59136a 0x247465889990242 0xc5c18286831266 0x74c6af861f047e))) (q (q (w 0x14244b885e112fa 0x23ac286896300d6 0x83e4388ec7130e 0x2b12658c42b135d) (w 0x32c43d98ac58986 0x391439b8d670fce 0x1a0c45d89990242 0x14344b189511322)) (q (w 0x83c449850912e2 0x23ac286896300d6 0x96c003420f90e2 0x83a722c233049e) (w 0x24142888ea105c2 0xd7472c420f932e 0x3abc449855b1332 0xadc5a74ea18a5e)))) (q (q (q (w 0x3b1e1ae8ea8969f 0x3564764c5db130d 0x77c0ec825b1da7 0x258c167802d09f6) (w 0x258a770c8eb0a1a 0x3b4e12d850d1da6 0x35c4d784291ab5 0x4d429587f90f5a)) (q (w 0x39cc4c383411fae 0x258c0358971059e 0x24cc757889310e2 0x56c438896300d6) (w 0x13cc27b85a50842 0x76412b82591da6 0x224c7708509059e 0x1ac0db89331d5e))) (q (q (w 0x23ac438850d12c6 0x18047fe8ec881af 0x13f468f84eb0b52 0x48209ac42512c6) (w 0x25c409a8ea10e5e 0x35c438896300d6 0x6dc4998ee10a12 0x258c5b888eb0a1a)) (q (w 0x2fa06bc8eb0a1a 0x190a09ac0c9095a 0x96c1278e451fae 0x14ae2a385590dee) (w 0x224c07283691d51 0x49c0ed89990a56 0x1ac28482cf036e 0x23ac438850d12c6)))))) (q (q (q (q (q (w 0x6d4764412781ae 0x29d416c83691332 0xb3c07281230e5e 0x1f7a295c87100d6) (w 0x2cc409047ad9cb2 0x3f5c6af4e459592 0x151c2ac8ea19d92 0x6dc093852b1126)) (q (w 0x14344b1850912e2 0x13ac750412791d6 0x14344b188eb09fa 0x2dcc271864a9d43) (w 0x261c6d384290dee 0x5740d18e9b135e 0x169c127825704b2 0x1ac4b88ea11c1a))) (q (q (w 0x23ac438850d12c6 0x3a8630085a89d37 0x3a6c2108ec99a3e 0x13f4294813e9d37) (w 0x34017815b02ba 0x76c0ef823504ae 0x14ac4498e9b0daa 0x142447582cf036e)) (q (w 0x35c770850d12c6 0x2a4a06bc997024e 0xd7451841278d0a 0x265c28880d6827f) (w 0x77e288899681af 0x40a211ac5471821 0x21c40db8529856e 0x28c6187891c8a57)))) (q (q (q (w 0x48274dc4bf1035 0x3b4e02e81ed19b2 0x264477f8d7f1c89 0xadc7698709085a) (w 0x9ac2df4d7f92a2 0x1e146f586530fda 0x7ac68583a105ea 0xadc2168d7f05eb)) (q (w 0x1dd4721877e9aff 0x391456483a100ba 0x6d44cc835d027e 0xc844998d7f130e) (w 0x1424286897112c6 0xadc29580df01ce 0xb3c0db89511462 0x35c0ef88710412))) (q (q (w 0x37c72140d7932e 0x35e06b820e83bf 0x6c35a83b31c85 0x482107ce1b14ca) (w 0x3ebc674452b80ba 0x15642a3800e8eff 0x9341238a7e9463 0x14bc6878970849b)) (q (w 0x35fe2768e550a0e 0x36826f5c599104d 0x34c0a94ee180aa 0xda416c4ee3819a) (w 0x274c1694ee981ca 0x204c40487151366 0x16bc3524f018cfe 0x14bc32880db1a3e))))) (q (q (q (q (w 0xb4c16c81db1c1a 0x26ec1a682571cb2 0x19fc40987151016 0x6dc0158999120a) (w 0x68c58b884c83b7 0x153c2bf89708b5f 0x2044515815d0a5e 0x1c5477488930b5e)) (q (w 0x1cdc0db802b1332 0xb5a2d7c67f1026 0x16bc06d8e0d93a6 0xc1c4758df903b6) (w 0x204c40487151366 0xbfc0db89050cfe 0x9b43bd41db81ae 0x26cc4ea82f10b5f))) (q (q (w 0x202406f87890e6e 0x254433f8a671026 0xd5c6868209056e 0x9b406f80e706ce) (w 0x27541788a4d1592 0x25444c887890e2a 0x366415b802b1332 0x24741898905036e)) (q (w 0x25aa3bdc0d703b6 0x37c0738f0786ae 0xbc45268ac91946 0x366415b87890e2a) (w 0x6dc4a88991120a 0x3666475802b1332 0x3c2e21e807308bd 0x3c2c3fc8d6f1afd)))) (q (q (q (w 0x106c58b884d09be 0x178c58e896303ae 0x204c39b88eb209e 0x3c2a6bfcd990cfe) (w 0x141c4b84d9989be 0x24743bd8d7e9e17 0x35fa0edc0d703b6 0x372a3bdc0d70412)) (q (w 0x34ec3524d7f856e 0x202c4dd859f1e23 0x168a2cfc8091366 0x3c92326c6a50c9a) (w 0xbc43b087532082 0x3c5e17783a10736 0xd842fc859f0c99 0x204c39b87891e2e))) (q (q (w 0x26cc40589bb0fd2 0x167e2e8867f1012 0x167a132c3a104c9 0x20244d9899113a6) (w 0x24140e6897d0cfe 0x26640ed89331afe 0x23ac0db80d70056 0x3bcc149459f8ef6)) (q (w 0x1da43b087090ede 0x19361f983ef04ce 0x274a16fc20905bd 0x19fc404877b9366) (w 0x35446084f1781ae 0x258c2d38d8f0c02 0x178c16f86790b32 0x8d22d3c8eb209e)))))))) (q (q (q (q (q (q (w 0x16644b18d8f0c02 0x178c16f85a70cf2 0xc044758b1d209e 0x24741b188930206) (w 0x3c5c6e589050b3e 0x24cc0158999036e 0x24cc53f80d703b6 0x3c2a11ac0d703b6)) (q (w 0x48403589631992 0x25444c888eb0522 0x24cc33f88130e6e 0xc0411a80d703b6) (w 0x6dc78b8dcb120a 0x76c499802b1332 0x76e2cf891d01ae 0x247211ac99f14a9))) (q (q (w 0xb7e0ed8871061a 0x35fc48281cd1859 0x26640ed8871036e 0xb7e16f80d70056) (w 0x167e4088a2b19a9 0x141c4b885a78cfe 0x23ac5ef802b1332 0x23aa58ec0d705be)) (q (w 0x2f7e03f808117be 0x332647585e31b7d 0x28ac2858d2312e1 0x2144b1867f1022) (w 0x2f7e5ef884d1992 0x15d2785c50b12e1 0x19ec21f81ff07ca 0x13cc2d28f2d0cda)))) (q (q (q (w 0x25c2698fe487cb 0x1a322d2c6011822 0x1a7411f85a507ca 0x4b4098812f0ff2) (w 0x247455788b11eda 0x9641f3830305b6 0x55c07c86d51bf2 0x96607c8df905c2)) (q (w 0xcf412b82e10721 0xf9c12c815502ba 0x142c4b88ccf01f2 0xd8429885f084b3) (w 0x15fc2c18d2518ca 0x22c44268b8518b6 0x6840c5819f12e2 0x271a0d0c9511322))) (q (q (w 0x57c2bf852f1aa2 0xa1c53d884c85b7 0x95c53f8b85047e 0x5540ae833d069a) (w 0x333c33f88130f42 0x204451582db1162 0xa4017800d0cfe 0x28ac0d082591e16)) (q (w 0x204c40488110f42 0x2f7c16f88eb0cfe 0x19f458e889301f2 0xac0ed88711332) (w 0x3324438402981ae 0x2e0c0ae41a183b6 0x3dcc177425982aa 0x76c18f887085b7))))) (q (q (q (q (w 0x35c0d080291266 0x1c544dd8bda8053 0x3ae206bc8131016 0x27c5528aa304ee) (w 0x369c1c98bd08343 0x34420741db8b32 0x1b9461e40d1805a 0x11ac23a855e85bf)) (q (w 0x12a42468eda8727 0x2e8c28243e58a3e 0x2bd223ac9b314ca 0x14340a145a599c6) (w 0x19ee11e88fa8be3 0x14440da85d311f5 0x23e4481867d13da 0x1a7670d8af88d1b))) (q (q (w 0x2eca36acdc90d19 0x1724315855d149e 0x1a4433786d50ab6 0x157634689030db2) (w 0x17261908a7311dd 0x27aa346c5d311f1 0x19ee481867b15d6 0x8f447685c911f5)) (q (w 0x2414481867b061e 0x2c083423d8aba 0x133c26c8eda8abb 0x19ee2ec88d08b93) (w 0x1b563378bb50681 0x25aa4f5cb9d0805 0xe6436a4a4f857a 0x176c47d861b1f0e)))) (q (q (q (w 0xc847cd88d100d6 0x142447b89ed0dc6 0x1b8e480851110ae 0x240253dccd510f1) (w 0x187c5894aa38642 0x269258ecb9d0702 0x187c6af4abb9576 0x2e8e3968b5a9707)) (q (w 0x3e6c2ed88fb0f4a 0x1b8c482851110ae 0x1b8e55188d11202 0x27b2551c4db1db5) (w 0x144442b46e38dc6 0x171c0288524976b 0x2eac27f45258b8a 0x135469c4bab99e6))) (q (q (w 0xa745e78fce97a3 0x30463008d5897bf 0x2e8433f4c659e5a 0x1f863f085849743) (w 0x13f2664ce330cfd 0x3a1c0ec852f005a 0x16b448185f50c06 0x16cc2ce8ed71ab2)) (q (w 0x1743814ce38b32 0x73c5534dc980c6 0x3af464e84409c67 0x3c2e1b98be51daf) (w 0x2e8278bc53f0b91 0x3c5c47b852f097a 0x3c5e33b8c989743 0x23da78fc6e71b29)))))) (q (q (q (w 0x2b6c2c2458d8b1a 0x12f42978547173e 0xe6411e86e311de 0x1634290866f0da2) (w 0xf961f28ba11202 0x2e7a56dc3a50d85 0x26ec2978ad90a8e 0x14bc25e85810fbe)) (q (w 0x241437188ef0b1a 0x2e84480823d07ca 0x2e845da890087cb 0x1741cc8e468b03) (w 0x474090801b1baa 0x157c0a08e27120a 0x26cc3f387370f12 0x16143ee89d913da))) (q (q (w 0x3b6c2c084bd0a5e 0x15e41f286e311de 0x8f434f848d0b1a 0x23b22c0cba11202) (w 0x357c47d4bb5861e 0x2ed446885db20fe 0x3b6c25589ed0b02 0x24042c6848d07ca)) (w 0x3e59742 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51177428023221085793878941840464576518),(3,9445877009802451091630),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,18790686725),(16,515044718533180521813973803150),(19,8117414157133615939717),(20,17047003262),(21,2072697),(29,66524010487833),(44,12617699060402448547844),(54,178283314408939000453610389508),(72,66497856833787026402869381),(78,9961593115210722435078),(86,113260906021007),(104,896314743211597958),(107,113949707990238809494560788),(113,990907380232790149),(118,19949194611137382822494212),(123,66497856775238581711151237),(133,9150409303414520447096),(136,1396151622304153631),(139,711652314142908550),(141,235846922043400),(147,75864707303714712369528861),(154,7637744768020833730696),(159,4611978786491584626724),(161,139103523373224),(162,1035953271506673728),(177,1117019166726881321),(179,5801467372029653294544076086067214),(180,5071211536631588105248280392671397),(182,67405731857672160349945996),(183,67405731727066671241920652),(203,141304223694912),(208,42207532596392408275597741237162016903),(215,139103322087600),(216,1035937878343884864),(217,42208100642526010571310295726876237979),(218,139103724535960),(220,1441221704109383721),(225,10773132750418941878293),(226,10773348923201055662084),(232,1441187617906696221),(237,9187550532427632853094),(239,16948995716527066676862577939511820292),(247,144296673057029219465988015936441631956998),(248,10847144912193109417990),(263,68628332559757982853375094135856504838),(266,126458938065017),(274,1585407822296121441),(278,188024743403599),(280,311992928758686608703401328670),(282,56826647010265992593040693969094557740),(283,1148557009710751933),(284,139103321989303),(285,1261030437329993735),(286,136901278269492),(287,12483674284),(294,66527768879149),(298,900819987944882217),(300,5111711971772587458231506138464396),(306,66524816007215),(308,9335092931777203183641),(312,1711436585126035507),(318,74357461319985226751139983),(319,32038674262801896899411984),(321,11438305440069153259539),(330,1365185175439622160390),(335,5152286693895557650829802397114504),(336,77379554490089513994674321),(339,106115355779217),(340,609136323133350497794323972231),(358,5071211535724672334564730135298228),(365,6287858970060813425031847625457694),(366,4807495643222028636018607446720691),(367,1148544913673683120),(369,1139548709937668268),(374,123158725329017),(378,3800344566895902867503),(401,548888),(416,1121527164602957921),(419,1639370194458083372),(420,1108009767241474203),(426,15089733919008555704326),(434,210015244214327),(438,1441221704109490207),(439,106115557138606),(441,1035937877538578484),(443,140202430685341),(445,1135012671898681500),(449,9445872502353862074536),(452,1153060607593193645),(455,92369244979240),(457,1135030266232430748),(458,1135011022027219100),(459,1441220604597764125),(480,4259921471263311311127493434648431170305753118),(481,9224241334949502181530),(482,106115691282591),(483,140200686117036),(484,106115691372716),(491,140200551833772),(494,8043730788922128744582),(497,864796144030818462),(498,1153043014668943412),(501,77077323026172059369865375),(514,80273342496835),(517,1491011),(518,108311694327940),(519,109411205955716),(520,116008275722372),(521,124804368744580),(522,125354594213991),(527,1031448572972146821),(531,1026932878649892996),(539,274854729019115365490221441030),(544,113263121064070),(545,126457663250566),(548,1148553160413421751),(550,9335160511064878538899),(551,140204444541154),(554,1035953265466482729),(556,126459138613289),(557,1153061706232504479),(564,15053020595190753755202),(566,112709740839044),(568,572024229798092855),(569,113809252466820),(570,1860121901538230327),(571,15238051006225121263671),(572,120406322233476),(573,8707894651362471149736),(574,125357748330537),(583,125909249695949),(584,1153060606586691772),(586,1071983720276615343),(604,11363649245956488470569),(616,77379554490089513927573649),(632,7674552683927042113669),(649,1878068121399869459),(653,15237452008780970213426),(654,1891581668658733082),(658,9076870067985174675633),(660,247727118979637268),(661,153936527040519),(670,307041169708493860410606764060),(676,1139540462795194525),(686,6641530511650192507015),(688,77380661420837475651690679),(696,8523276319),(697,139653010940062),(698,130857387475110),(717,15436906723),(719,207266331238429),(722,4612172442925433061431),(723,68727597703197),(727,3813849425608767342576058227803715171034218500),(736,170427993727014),(740,1013429776953016372),(742,140203236368577),(756,227056332455986),(758,12130544221903226470881691335905116169),(759,1072075721353374567144484126761),(760,139104932888744),(761,21104030009139818081447655068085469228),(766,1648378493358686254),(774,1117002666804568165),(775,62870046294216368882516103),(776,1135037413527748780),(778,1720444884832018511),(780,9445804942310728138925),(788,1148544913941913775),(789,9445881522749001294014),(791,9372022476213258363054),(806,3568500365629460897859111363821633588982595588),(811,292764214429294599),(818,1130507972356915350),(829,810740300024438836),(838,1026919677999783988),(846,53332488470583),(848,140204712976574),(854,8707894651362471116941),(855,56627600498695),(857,819747499279179830),(858,2801683),(859,74357461157846294518292615),(873,1153061708313116862),(874,77380661416341023655182433),(878,76472675441731484377055377),(879,1139509671972618264),(881,106114952658996),(886,15237582618116758192132),(894,1751936540138848260),(895,572025875844087839),(896,118779396986059571631013892),(897,1787965337157812228),(898,9445881521099197178046),(899,1751958533056086060),(900,1823994134176776196),(901,1842008532686258180),(902,7748447747163028619411),(903,15385147558008749203476),(904,4685936905620382212137),(905,3449175),(906,3547445),(907,812155164439587352626661474312),(908,51177306242105847302383458256748167174),(910,3318031),(911,3481873),(912,3547409),(914,69827109068855),(915,9408708775685859303581),(916,3318037),(917,1148524020469325969),(920,3449113),(922,3514649),(923,3547417),(926,3318043),(927,4685909879624235917343),(930,3514655),(931,3547423),(933,3219749),(934,3252517),(936,3350821),(938,3252519),(939,3285287),(940,730469250679269274514310184966),(941,3350823),(942,3481897),(943,3547433),(944,1769972931565568044),(945,269902968640626434001976442908),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(952,1176501089039917271056484411686916),(953,11252991316006586122306),(955,270245118056013844),(956,3121461),(957,3383347),(958,1008928926910234782),(959,74357461319984127709347991),(961,3449143),(964,3547447),(965,66498041368781208153178260),(969,900803496478826520),(970,1148554809681100897),(976,3547457),(977,123625283092458096472244228),(978,227064654323767),(979,1035937875659530264),(980,1035937872236576809),(982,13023964316573926596644),(983,3481929),(984,9076870067985174872264),(985,14942340130748496445506),(986,14610298737421724516418),(987,15237560094622271291418),(988,118780872779649556926545964),(989,1002834798520928812165306195989),(990,262470492148165809933201719312),(991,80273342496875),(993,139654687866952),(995,1010191112170163810792387452994),(997,3514711),(999,756685010740740136),(1000,1026900988382969956),(1001,940927526516756041472816939028),(1002,34730280319139297086324911542025560206),(1003,900800198816596040),(1005,864771401797632064),(1008,436899746758729748),(1009,520008283728186838159442624001553405067292),(1010,1134987379439861884),(1012,3416421),(1013,3449189),(1014,3481959),(1015,32947139744644019507281964),(1017,2990417),(1020,1143994578694602878),(1023,819735405523927094),(1024,1860053722890649650),(1025,1035908187637710950),(1026,684627416702812184),(1027,1008886589873487968),(1030,3121529),(1031,8302039248048467902494),(1034,3556974611),(1035,51177427936563469212387987541813526534),(1037,6510215238),(1038,1117012568181407864),(1042,1139547610896007344),(1043,1040455772025577638),(1049,725163654659670032),(1050,6198831172421740118044),(1059,1720444884026400827),(1065,126459139006505),(1070,1148556458747240655),(1071,9408875428115404546150),(1077,14026743905),(1082,86871686840350),(1087,9445872513349582553256),(1088,110512193208344),(1094,262473513614020486333089488900),(1098,9150490359409638965264),(1104,711649014467035166),(1113,762647537465770515498914979876),(1114,623989487800123290906336002184),(1115,74960817064825511073480744),(1116,14942159953224739758086),(1117,140754468380829),(1118,77379554490089513994657937),(1119,981897982156251301),(1120,9408866404422468894877),(1121,262463237744553761983627837444),(1122,126457260343417),(1123,900803498021822473),(1124,11363649242107861958661),(1125,9408979015306290380975),(1126,9408852909568585629841),(1127,139104932503709),(1132,1153052361860325581),(1138,1720444885033148487),(1145,1153061709319733421),(1151,5192923327529778987905855465693365),(1156,153936527040529),(1157,1396185707164639263),(1163,14094852773214035787855),(1168,66524816064572),(1174,9408911458013143294111),(1179,8375677594009993519254),(1181,1035937877538168884),(1183,1153061708178972848),(1185,1788117073453924356),(1187,1396151622304178207),(1189,1116972980930379896),(1191,1144039663100477561),(1193,1026930678418055222),(1198,122406174390860263425384454),(1205,2150098843603716459575852614696964),(1211,436899745752383536),(1216,14020088513049668362285),(1221,118479379190005248588890142),(1223,1711436585125765173),(1225,119860794826885),(1229,1441187618913443871),(1230,188023401234505),(1231,188023401234511),(1232,626473226892776309469433274421),(1233,18858385500),(1234,210015244755006),(1235,1720444885032951839),(1236,14094960859603549184078),(1237,3383366),(1238,4697825300),(1239,4697825288),(1240,1139532766213562525),(1241,3383639),(1242,3383607),(1243,2547993),(1244,279253417023709204),(1245,3416445),(1246,4612172460519632535612),(1247,563017030879158364),(1248,563017030409396301),(1249,315287711735259167),(1250,130857387319462),(1251,544759509646406076895413289100),(1252,9408979010358151995549),(1253,35737684910105),(1254,194072325636151),(1255,188574767497271),(1256,71937838568131166416920721),(1257,2801715),(1258,170428463505461),(1259,9445881522746383900855),(1260,3383679),(1261,14130768977492395434037),(1262,572025878327312444),(1263,11363464594523139842073),(1264,3800358077694650589209),(1265,84120693112872),(1266,1148557009912430812),(1267,8375646055617254277252),(1268,99510097608728),(1269,77378373754329416970010781),(1270,98964100153396),(1271,136902083149888),(1272,105561169920064),(1273,10268639304),(1274,136899398795288),(1275,8053653528),(1276,98966314745908),(1277,3137657),(1278,1148557007965921468),(1279,9150310206077084893214),(1280,209461327659056),(1281,9445881521098727366875),(1282,292766964819337247),(1283,1860096608541925431),(1284,125357815267352),(1285,11363649242107862130708),(1286,274854729019115366590001463342),(1287,92369245175848),(1288,140204712886460),(1289,1148557007965921461),(1290,6510313542),(1291,572024230268117084),(1292,9445881510652762488991),(1293,123155570753608),(1294,10268442696),(1295,2548021),(1296,1153061706232357023),(1297,105563384512576),(1298,864775245390069800),(1299,35187996295192),(1300,1585320400047890441),(1301,3514721),(1302,2892097),(1303,21542740048),(1304,121509860581509),(1305,1400648624526098452),(1306,65974992961560),(1307,210029673177198),(1308,2892085),(1309,22952075271),(1310,1711436585125773371),(1311,100065826373686),(1312,139103590686889),(1313,3137857),(1314,8781690623862789947526),(1315,1026943868463800416),(1316,3800322047248498556969),(1317,57429843203460139597349006),(1318,1387138925356941332),(1319,2150098842696874520912291057254404),(1320,1153060608197492924),(1321,170978420703280),(1322,262470492037476332793191841836),(1323,1148557008570138820),(1324,140203773083820),(1325,144294679032498808326202026118998497763334),(1326,109413554888838),(1327,27716804663),(1328,1002816059322052934992117514246),(1329,3088693),(1330,27716411430),(1331,544965795038658580),(1332,2398324453952106733576),(1333,1026926275069550656),(1334,9445881522749001416894),(1335,9408979010358152175775),(1336,84116263829544),(1337,69825901109303),(1338,3416373),(1339,7674624745369370738828),(1340,1071983718196240553),(1341,12987318561594747396148),(1342,3449209),(1343,66524816048176),(1344,210015244476478),(1345,1153060608801546448),(1346,9335052421375286984858),(1347,571995639274446879),(1348,140204712927420),(1349,210029673177150),(1350,292768064666525749),(1351,37783433305389451108917273),(1352,563017031751532604),(1353,37783433305389451108974621),(1354,14020097521897922011165),(1355,1026913080930017320),(1356,136892821962776),(1357,1008906932113580128),(1358,227056063799337),(1359,571992890830938150),(1360,4612235510912603635741),(1361,8043721781721263382580),(1362,628941247145531512119742349454),(1363,125909249630372),(1364,9076816018191502762162),(1365,1108009767845454002),(1366,32988905840665),(1367,227053513662495),(1368,12987079852120919916623),(1369,15238051006225121288247),(1370,9445881522749001547998),(1371,1441221704109391903),(1372,4686022490505305563183),(1373,69827377479735),(1374,22951804947),(1375,138003474841748),(1376,139100905971886),(1377,193522435891291),(1378,1585335794821341257),(1379,563017030140919868),(1380,1387141674270367780),(1381,1139536614974398665),(1382,1139536614974398628),(1383,1396149973036736550),(1384,139100905914525),(1385,572024229395660862),(1386,9224480046622017282231),(1387,2810167),(1388,1711437685778513980),(1389,14093884496544365289527),(1390,436899745752399932),(1391,53332488634438),(1392,9445602257235134111805),(1393,4685765762786892619796),(1394,1031438677367636104),(1395,140753461969069),(1396,1148557009912193183),(1397,810740298816233524),(1398,9408970004258610593950),(1399,1026940575633997924),(1400,138555176222816),(1401,140204578291884),(1402,4612235516959917588540),(1403,193528073035868),(1404,27649646684),(1405,45083668135974),(1406,38486598393894),(1407,136901412061238),(1408,1153052360383717552),(1409,1540401501561085990),(1410,8117414155484147056661),(1411,436899743067701256),(1412,33551602663459632861003820),(1413,40136872370201),(1414,125909249327237),(1415,75868175800576053846638739),(1416,22951977030),(1417,9445868003702573760684),(1418,77077212197062438848536726),(1419,153934379556881),(1420,115457101795687043277791276),(1421,130855843790957),(1422,633901470964173111270768509085),(1423,13909408048607880814645),(1424,1008916275814727721),(1425,9224480046622017282195),(1426,103915996954781),(1427,1445724207111176252),(1428,141303955308668),(1429,22951804979),(1430,75566055071195379098968221),(1431,9408830389920510238877),(1432,2531609),(1433,62870636590033324993511560),(1434,227057674494007),(1435,115465919361883271307313215),(1436,756683907134595081),(1437,18858098743),(1438,1950128462002315317),(1439,279253416017076232),(1440,77078245480485829578571935),(1441,563017030140600349),(1442,2398355975300804935697),(1443,9224227824150620070042),(1444,1396151622304055327),(1445,9445881522749001547966),(1446,66499000599473590939918484),(1447,22064925588528413144195092),(1448,30527332525343722908581896),(1449,114855037223830736656498795),(1450,1026907581358350366),(1451,69827377504311),(1452,292766964349345800),(1453,153936527171609),(1454,1261037034399662085),(1455,8191075032088595030158),(1456,8117414157133750182035),(1457,62870636653085369849487502),(1458,1157563659410440256),(1459,1441187618913329161),(1460,1026913084486787100),(1461,544750442628953971534915158044),(1462,626467483461876802519519363217),(1463,120960373522453),(1464,1144039658133987369),(1465,1108012517295775942),(1466,1126035161940942995),(1467,68725987041350),(1468,6567757048903082606739),(1469,100615985537171),(1470,9408947493956987871391),(1471,314470321470415540720478142508),(1472,1585320401323008073),(1473,1121523316177625185),(1474,1441187618913329169),(1475,22952239174),(1476,103907405799444),(1477,279256165937225748),(1478,140753461944496),(1479,22952075337),(1480,9408771818932743168154),(1481,62870636662092569238446216),(1482,1121523316177813670),(1483,86871620378757),(1484,66497856833787026402869393),(1485,900799093062967305),(1486,106115557081245),(1487,810733703222796349),(1488,995410428694569012),(1489,226504294604825),(1490,2809977),(1491,9113547359708362563741),(1492,1139547610426417249),(1493,945889562248446120849728053330),(1494,66497856896837421320347796),(1495,1035937873578754089),(1496,126457259958313),(1497,1153060609606852796),(1499,77380661366797577248817318),(1500,1153052361591693488),(1501,1067447680156934276),(1502,549700692145356836058130727057),(1503,62871559003799854343397511),(1504,4685968426419525902353),(1505,1153052360450637933),(1506,8301827554674377588872),(1507,572025877656248351),(1508,1148553160883183793),(1509,6494006103054195196039),(1510,125909249663177),(1511,139101174472878),(1512,1153047412447191216),(1513,1720444885033402430),(1514,1720444885033033759),(1515,66524816064560),(1516,9297978754048064987190),(1517,940927525594490895379565289492),(1518,1130533264211607716),(1519,1153060608197271729),(1520,138546787385416),(1521,7379517371482253041727),(1522,1026930678283837492),(1523,1135032463845720185),(1524,4612230989720118878237),(1525,77380661335271279808610473),(1526,15089914069593136472110),(1527,1148544913941913769),(1528,1153060608666992797),(1529,51509734935509093791522633484526100501),(1530,74357719596934550942761128),(1531,1261030437598470149),(1532,9408654724793481027741),(1533,7121262956098378498064),(1534,572025878663102526),(1535,170428463505427),(1536,170429872848951),(1537,74356280566225577106915463),(1538,193520556793885),(1539,725166955476254736),(1540,13023761630398553096200),(1541,8117513258868225253510),(1542,981897982156210240),(1543,562980193548083225),(1544,127008962617540),(1545,62871559003799854209179781),(1546,9408708775685859311775),(1547,210015244214303),(1548,3137817),(1549,208924121587772),(1550,22952075303),(1551,170427993604115),(1552,4624934143703094195728004704084116),(1553,208915598762076),(1554,1711436584052031547),(1555,5030552625516973389041000359534712),(1556,115464222261428487545389103),(1557,210015244132399),(1558,1144039659946360953),(1559,299612319550725181515109826585),(1560,11363757329598631878681),(1561,1153060607593291950),(1562,1135033558257049673),(1563,1711436584052072507),(1564,32988905807892),(1565,8120377364),(1566,1153061707843240112),(1567,1153060605781074077),(1568,19949674348097532512665625),(1569,9334957830937624436881),(1570,7010555477762455486575),(1571,25636626539),(1572,3578961118363983749137),(1573,68009752068149049088393352),(1574,1153061707843354814),(1575,9150485859658302169097),(1576,129757876101341),(1577,14094897809210108289103),(1578,1441221708136063035),(1579,108312969494662),(1580,1261048030589820948),(1581,1441220604597854239),(1582,1148557009912447198),(1583,1148555359436914878),(1584,9297974246605583335548),(1585,122113314269300151913250857),(1586,1040457422635385037),(1587,1076487317957959831),(1588,2150158270771006118245676664365097),(1589,270246217768968212),(1590,1153061709319471277),(1591,9445746397714998100125),(1592,7637744768021773295756),(1593,269902968788186869195566759980),(1594,436899745752342559),(1595,23689633800),(1596,140203236565158),(1597,14905446628855839596585),(1598,127008761110703),(1599,140204712566957),(1600,572024227247931452),(1601,8523413685533043662982),(1602,9408947493957323702462),(1603,9150287690829337731133),(1604,130855843766437),(1605,4686022469615054446621),(1606,63473212927219888730776961222961381420),(1607,136904230830152),(1608,1117002666804551721),(1609,136902620217416),(1610,194072326029374),(1611,9335115471767049961629),(1612,1148553159809441964),(1613,1139547059999326328),(1614,140203236565127),(1615,1117019159478968361),(1616,9445602264933595340945),(1617,11363757328498919055401),(1618,127002116825143),(1619,17614339905927684190041041413173665798),(1620,210019539738707),(1621,1117012568382709880),(1622,1400689311489646623),(1623,14093884495994609451063),(1624,43435608449032),(1625,1148557009912078527),(1626,136352864862305),(1627,8781551007874012880937),(1628,1026920775497990185),(1629,572025878663102524),(1630,30830486416546749686530052),(1631,990907380501389460),(1632,1144051203006308393),(1633,869283245211238428),(1634,77380661402830224773333190),(1635,154485544902694),(1636,66522131365896),(1637,11363649245956354228265),(1638,292764214429392915),(1639,23624130657),(1640,77078245480477032680317118),(1641,1585320401323008017),(1642,193522435891229),(1643,12953534641),(1644,154485075099686),(1645,436893145997934600),(1646,63475837468670134038831197),(1647,4624854909797813294788254985568404),(1648,292768064666525746),(1649,7707887646904536295039931434131508),(1650,4612122903329531944989),(1651,4612122903329061986333),(1652,74357461319984127709347974),(1653,1035953271506206761),(1654,69823350890544),(1655,28790497372),(1656,1144052860663341242),(1657,210015244755054),(1658,66498484090639526938181777),(1659,9445881521099733713071),(1660,140754603188429),(1661,7674633752569565028492),(1662,9445881521099733590175),(1663,1860180168674123855),(1664,125357748715641),(1665,1026920227554115624),(1666,1010196854899879905402200621122),(1667,123323420671528301392150594),(1668,17614096561584327188257083269163917359),(1669,11437445232199360462895),(1670,421967749342159459622661963987299036446724),(1671,8120967260),(1672,126459139391609),(1673,1148547662855405744),(1674,1441187618913361937),(1675,1026930679089143872),(1676,1148554809681158351),(1677,14020088513050138124341),(1678,122608969900166),(1679,124809335308436),(1680,1747456585514975276),(1681,193520556646417),(1682,23623114829),(1683,126458804101254),(1684,1139536614437535948),(1685,6198822165229935296552),(1686,1139548160517742812),(1687,1153060609606852828),(1688,69823350890549),(1689,299613528476544799992709480473),(1690,140203236270257),(1691,125907236061293),(1692,1153047412648550576),(1693,2801787),(1694,6510313554),(1695,8120967248),(1696,572025878662783005),(1697,563003285909954620),(1698,131404995559591),(1699,11363464594523139940357),(1700,846783026726185151529126215684),(1701,8255184988),(1702,68725987049532),(1703,62870636653085369849487496),(1704,120960977502356),(1705,125909249466541),(1706,129757876101284),(1707,227064654643327),(1708,129757876101316),(1709,9187519006128649724039),(1710,140204712665245),(1711,1121527164602982497),(1712,2576128490155799620174094440783916),(1713,1148557009912316094),(1714,6510313563),(1715,8389402715),(1716,572025880273862718),(1717,8120844358),(1718,991299),(1719,18791702553),(1720,4685909879623765975069),(1721,66524614680629),(1722,9224480049372071608498),(1723,153935184896025),(1724,1153052360450580625),(1725,1387141674270367764),(1726,188574767521847),(1727,4612230989720119058468),(1728,1153061707238989983),(1729,27717591122),(1730,3375225),(1731,2031683),(1732,3448953),(1733,140753327489105),(1734,9335065933273747398801),(1735,1108012517094449353),(1736,102266461061265),(1737,125352446287913),(1738,1153061709118496990),(1739,1441220604597878837),(1740,1040442027995701383),(1741,2801731),(1742,9445881514501254799550),(1743,1153061707440578750),(1744,8120377352),(1745,8449626707038980866180),(1746,15237582618115550019588),(1747,136905774579814),(1748,1153060609606557853),(1749,1153061706232479903),(1750,1139548160517439645),(1751,1117016410699898921),(1752,17614238560735380151456110419145769004),(1753,3407993),(1754,127008962584740),(1755,1148557009710604447),(1756,9445746397715199426717),(1757,1008926177124515936),(1758,1441187619047546897),(1759,139648245416008),(1760,1720444885033033783),(1761,4686035998006323879967),(1762,139103590695076),(1763,68010194790009567702106260),(1764,14647043593583743614985),(1765,4612230989719984816164),(1766,572025880273494071),(1767,1153061708178972880),(1768,127008962543780),(1769,9408852908469007302810),(1770,1153061706366836926),(1771,1396185707835744306),(1772,1396185707835744309),(1773,8412372896833289904169),(1774,62871706577752443885592712),(1775,7563957791726800871560),(1776,21103705478202829551900480125868154935),(1777,1153061706232570032),(1778,1153035317550645423),(1779,140204712960188),(1780,22951878729),(1781,1040457421293019302),(1782,12840474159157208514588),(1783,292764215905853465),(1784,8449559153044570308740),(1785,1139536614907412668),(1786,140204712960220),(1787,270246217769000985),(1788,98967322140813),(1789,125909249400996),(1790,77379554481071319019683974),(1791,188037292548134),(1792,9408654726441876037777),(1793,1117002666804568105),(1794,1148544913673797801),(1795,9224412492627606724791),(1796,140203236311206),(1797,123323420585954960200024130),(1798,1540400400908451860),(1799,8707903660211597377704),(1800,562985691710414901),(1801,1040457421293019305),(1802,110513804476480),(1803,1117018059967356969),(1804,981897982155882520),(1805,27716468791),(1806,9445872513898734149806),(1807,14020088513049064284205),(1808,15385147558008279416877),(1809,1697902143186812935),(1810,12027736547755672788998),(1811,1720563082667237431),(1812,563016480049299507),(1813,69827109068831),(1814,1585320401322975249),(1815,563017030140698653),(1816,56629748113433),(1817,1031448572972048517),(1818,1540401500554076167),(1819,1261030437329993745),(1820,139103724937380),(1821,22952960070),(1822,1144050652847464479),(1823,53331213099025),(1824,1139536614974202029),(1825,252559716987521837668862312452),(1826,2213857015964125831176),(1827,93694038664112275101630468),(1828,2515281262251981717995589676318748),(1829,144294679032498808326202026140991415001134),(1830,77078319199902630703136940),(1831,609138741169542754876534358150),(1832,74357461319985228361810054),(1833,32040334654432609967423492),(1834,1031445275041407124),(1835,96723437632118461076832287),(1836,15385147558008749203492),(1837,454892702174224403),(1838,77378373754336014173970577),(1839,93701159728911094554992664),(1840,8744747577974843482260),(1841,4685720721840870236185),(1842,9445881507353221144751),(1843,9408965508355497320620),(1844,990907379897245829),(1845,1022421581635739802),(1846,20771337592410081520240230993746149422),(1847,262474118076930293647676858374),(1848,11363487112520337170452),(1849,1144024264971444265),(1850,103911969529904),(1851,1144039658134233161),(1852,1040401341031628855),(1853,279253417023741977),(1854,74357719596934551949320338),(1855,11437445230550093045801),(1856,9408965514403885097150),(1857,3726481021160122458137),(1858,1026930676404789272),(1859,1711437685778645084),(1860,2801863),(1861,314468809206178739378416984084),(1862,1711437685778645052),(1863,1540401501561143351),(1864,207262639964215),(1865,3456759802610970293228846919682433648594984981),(1866,69826370871351),(1867,11807303351597028188180),(1868,14905541226988472623148),(1869,53331616145478),(1870,1387177408666705956),(1871,1040401341031653431),(1872,125909249663172),(1873,207266465685566),(1874,69827377963070),(1875,2251609936497483573855380341899308),(1876,2213847999418284015624),(1877,1585335794821341201),(1878,119687567144360528807575596),(1879,2398315440155648008200),(1880,1143983582638546985),(1881,9076838540037124972679),(1882,11363487112520941248532),(1883,123315119627687931564097602),(1884,59847953106111429574983815),(1885,210015244230715),(1886,140203236565190),(1887,9408663734191759081622),(1888,129757741859037),(1889,139103590449316),(1890,14610298723676822274079),(1891,37781330178397317089099784),(1892,1031445274705821844),(1893,11363433064927097757716),(1894,1153061709118496958),(1895,9445881521098123124919),(1896,139105067114692),(1897,3800358072196891090951),(1898,11806335077677747380245),(1899,1148544913942102216),(1900,30239120105492),(1901,981897982156111924),(1902,14905446628856175190060),(1903,140203236540614),(1904,9194905625),(1905,6936696433976968110220),(1906,1135026966690889852),(1907,1035947774888738918),(1908,11363757328497979400217),(1909,125909249401001),(1910,125907236135081),(1911,981897982156013608),(1912,77380661420849020724936863),(1913,153933305749511),(1914,140200551743647),(1915,14020088505352482988085),(1916,900803495136141336),(1917,1387176309222187044),(1918,11806208975238779478053),(1919,14905446628856040955950),(1920,66524480446500),(1921,188021991874567),(1922,12483698857),(1923,170158797070203461017491916287379673071620),(1924,154496886890551),(1925,9408767329078353010740),(1926,105015642783903),(1927,77380661420849021262028934),(1928,1711555883278630972),(1929,9408843892471847182400),(1930,9371594577064925274121),(1931,1148539963723669676),(1932,1008899231706431540),(1933,9408848406517640323168),(1934,11363649248705133297709),(1935,1148555359436914881),(1936,8264965591174996852832),(1938,10847144917140509089798),(1939,136900472274968),(1940,11363685274753373192237),(1941,9445746397716005118112),(1942,125908712800453),(1943,9408979012007419617439),(1944,1153060608197492932),(1947,135804451586196),(1948,9150409306713055330424),(1949,77380661434362018496241847),(1950,1824030971037630470),(1952,9150301217023463555192),(1953,1108012517094187174),(1954,9150598493085333971064),(1955,9335065932173363380383),(1957,9408956492908697215096),(1958,1139548160047980764),(1959,716156463525953590),(1960,68914417101837637952241694),(1961,56631359045711),(1962,9482747976646218530880),(1963,14093884496541143916583),(1964,9150657026134043983974),(1965,9408956501705730130040),(1966,9408965512752537133215),(1967,125907840344228),(1968,9408956494009484279928),(1969,6641530511650326749316),(1970,9335183040058936885417),(1971,292764214429425684),(1973,135805055565988),(1975,20736843796),(1976,9297983259302731743356),(1978,51510140682738183577860897397419638814),(1979,74959046177398833338679416),(1980,66499000473372251483439244),(1981,172881056005580874663032708443925809012742),(1982,2801755),(1983,188023401160755),(1984,139105067114660),(1985,103374595022287392515481631),(1986,8523220015354763010198),(1987,8781690544688220807176),(1988,1153060607593193646),(1989,1153060609606402205),(1990,9408979025200753795217),(1991,591805162288193768964094099480),(1993,113263121064079),(1994,1121523316176773159),(1995,1387212592636002324),(1996,1153061706232332447),(1999,127007486189734),(2000,125354594213929),(2002,851279296895164548),(2003,1139547607807819828),(2004,1153048512093036720),(2005,1117018059967111209),(2006,837764099362381959),(2009,1026943868463743017),(2012,1026904286044692504),(2013,810740300024422452),(2014,1026919682362253364),(2015,1144039658134380585),(2017,9150454360302924267574),(2019,981897982156275784),(2020,122113314174702019078856733),(2021,1585320400316342301),(2026,1121488676393361432),(2029,8117450179332826775684),(2032,633902377916805754471646159021),(2034,7674633752569565028488),(2035,5679327248739455240542899692257284),(2036,41210530509533317509903960959219826808),(2039,1148557005885464733),(2040,1153051260939264175),(2041,140204712976577),(2042,77379960349987631531458728),(2043,1062975421308969133),(2044,8707894651362471190696),(2045,1540401500554412039),(2048,13354868744),(2049,1071983718196306103),(2051,512560070679870683213390626860),(2052,9408843892472384053320),(2053,77077249176143169047486504),(2054,2576128490155799620174094575067180),(2056,153934379556871),(2057,3579028678404768735252),(2062,9445872513899338416309),(2063,1153060607593136285),(2064,7674777890300112208007),(2067,1139540463332327612),(2069,1148557008704020639),(2070,67103463518288104782012566),(2071,7674750867053080797319),(2072,8194826372417464354146006098804744),(2073,10331113540514049720345),(2076,77379554490089513994674333),(2077,5192910944804508034723052925460600),(2079,35738289102896),(2080,12618969216237137240071),(2081,1026930677478531144),(2082,1035951067718484009),(2083,1035951070872805472),(2084,1035920283473485848),(2085,1026913084218744856),(2089,1026920778719215657),(2095,1035926878462713908),(2098,1035953273654157408),(2103,1035953268822319128),(2105,126459139653753),(2106,124809201172684),(2109,123158792175712),(2110,238710573137821715),(2111,1026919682361860148),(2113,9150233644879728287753),(2114,1026943866785833001),(2115,30528070408622419048865812),(2116,945892580172179107348673470508),(2117,1677885459),(2119,122113314269300151913250860),(2121,136900472733736),(2124,1139532215585407016),(2125,8523301086194899755143),(2126,1026926273056210985),(2129,53331682861076),(2131,25300836444),(2132,136354542321736),(2133,136352931709024),(2134,139103053660188),(2136,28791513185),(2143,2251609936497299083896645445173292),(2146,123707138310196),(2147,67103020796430335752716433),(2148,512564606734553706001419346056),(2149,1720563082667237407),(2150,105015844151468),(2152,4899151879),(2154,127008962322565),(2155,125907303022726),(2159,1026935627428962436),(2160,127004734120057),(2161,1026944422313402422),(2165,1387141674538803220),(2168,36573769426860688531464212),(2169,123707944009792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24022c0c6031ab1 0xf961f28ba10d06 0x1b1a2c6c50d1201 0xac48046c78756) (w 0x2f7a5d0c69f047a 0x2840104bb58de2 0x3b6a010c29b0332 0xac472e4bdf8146)) (q (w 0x2cde59b86c49cbb 0x2b9267cc6db19f1 0x13f2572c0750876 0x3c8e20d84ed01e6) (w 0x3aec52a83610775 0x1a1c3628cf304e6 0x2cb21ddc7b30f22 0x442ae47918a8e))) (q (q (w 0x2cb62a38f788abb 0x34ca626c6e71899 0xe9c7364f33848a 0x39b662d83f107e6) (w 0x3cd679686010935 0x1b4470e82811569 0x12fc2c14ab58d22 0x3d2636d8ab49e7f)) (q (w 0x36f252cca591ccd 0xc944374f69874a 0x39c3804f6d91d2 0xce412890cc8e03) (w 0xbf4056817e8673 0x27da056c2c7025e 0x33427b9c5d30ba2 0x126a668c441095e)))) (q (q (q (w 0x1c1a045c4230116 0x25321cec3a7073a 0x10f47594f798056 0x363c7724eb38cf2) (w 0x16a427e84970a42 0x106c27680f516ea 0x3acc20f87e50cf2 0x13bc55444978b32)) (q (w 0xbee17d870c89df 0x7f424a828105f9 0x2f3422044958cf2 0x209c2e384b1002a) (w 0x13b4336869b0022 0x1c3633c85990582 0xd2438680f505f5 0xbee2cc867909da))) (q (q (w 0x97c386c0f505d1 0x7f411f81d30b56 0x2aa617d82c10b32 0x125411f82e51bf5) (w 0x166417d82c1019a 0x16ac12f82e89bf7 0x1a4c00a4f9183a6 0x33c46054acb9596)) (q (w 0x354220866d1596 0x3e4411f8629092a 0x209c2e384b11bf6 0x19e400882fb1552) (w 0x4a06ac2c10b32 0x19b42758f2d1d42 0x110402782fd068a 0x354c11f82c10b86))))) (q (q (q (q (w 0x187433c859918fa 0x1f3c2f1894a85f7 0xd1610081d70fae 0x12562d68b0d0819) (w 0x125470983050689 0x35417d85cb0402 0x125217dc6790b32 0x1714100840f03ae)) (q (w 0x19e406a85990b8e 0x252c4fd8cf2868b 0x16a42ff8497060a 0x107c20d8db50052) (w 0x184c17d861b1d66 0x35606a8599068a 0x1ada018c0ff0061 0x3cb42d440ff8cf2))) (q (q (w 0x1b5c2c586ce85f7 0x37e424d43458cca 0x125e20d8580892b 0x38d2258c5df110d) (w 0x20244d988130f12 0x162e07281228b03 0x170e235846f0add 0x2fdc332d0110e05)) (q (w 0x249470288d48d6f 0x22f627088bc93f7 0x391a466c1a51199 0x474179801b007a) (w 0x204c39b87891d22 0x160c2988db09553 0xbc2565cd250afe 0x1a92678c2ef1e4a)))) (q (q (q (w 0xfb61b083ed048e 0x36c64d2827319e5 0x37ee29f854b1039 0x116a702c12f0309) (w 0x1ba4732445b8dce 0x39962b48f1a9c27 0x3da0edc5b303b5 0x15546c640f7833e)) (q (w 0x31b636d8c6c8aab 0x1e422b0c6970ac1 0x1bc4619479189d6 0x275e36d89d69867) (w 0x112261fc6f1187d 0x19647b244498cee 0x2c262f38b089b1b 0xe0a5dec18d1779))) (q (q (w 0x10ac74d43838de2 0x250e6cd89429d37 0x1af2759c0df20f9 0x120c72446bd91fe) (w 0x23fe1158d088907 0x3082256c4ad0fa9 0x23fc72547d58206 0xeee62383ba91ff)) (q (w 0x25ea610cc3512c1 0xb7a61ac9850ba2 0x175c48944dd89ba 0x95c0ae4d09921a) (w 0x3d7a724cdf904b2 0xf0a24ac601092a 0x4de34d8b9d026e 0x30421e1c5e516a5)))))) (q (q (q (q (q (w 0x1a5c50144198832 0x158c81c4a038dca 0x17644c24b538a86 0x34ce1b08d329823) (w 0x392e1a685f51d19 0x3c6e4388de31c31 0x23a2792c3611a29 0x171a7b2c97b0bbe)) (q (w 0x19d43308af304ee 0x25842f188e89f23 0x243406a88f49f37 0x234c06a88d09f3b) (w 0x2cda7cecf9d0bc6 0x2b223feceb70ffa 0x1c541b38e8d0496 0x3ade40589bb1026))) (q (q (w 0x3e8e5ea8a4306d9 0x3f1a4efc36913bd 0x19fa29fc53f0a96 0xd744904eb79d6e) (w 0x3ebe1ae8a7e9243 0x4b40a983390309 0xac4744fb196be 0x15ac0c5902c9f6b)) (q (w 0x3f062ed89849f6f 0x25827e2c5e112f5 0x25ea7e6c9850bb6 0x150c2964fcf8baa) (w 0x16f451b45438262 0x3f4e2eb86ec9fa3 0x1cb439b87e719fd 0x2fac30183c69faf)))) (q (q (q (w 0x24fe15686e7127e 0x2fae30d8fe107ad 0x33a27ecc04f1549 0x186c36a44418882) (w 0x15ac3684fdd8dc2 0x40bc1024fdf8d2e 0x12c1424d459a8a 0x30f27f0c1ff0aea)) (q (w 0x32944cc4c3d8dce 0x35422b891b1d7a 0x125c6da807b03b2 0x17644c28f9b1eca) (w 0x14bc50a4fe391d2 0x10a420d8a5d1aa2 0x3fae07289ac94bb 0xb472a85471122))) (q (q (w 0x13ac52e890303b2 0x117c21484391dca 0x10646cc8fe317c2 0x3d946da841b092e) (w 0x137c2ec89850bc6 0x143c43788e91f36 0x400475e4a5d9f36 0x21bc52e884b00ca)) (q (w 0x23a42ec89850a1e 0x2c5a5f0cf651f36 0x13ac6ba4d999e12 0x8fc77282c70d36) (w 0x166433c8c7d1b1e 0x2662784c419092e 0x29744258be11b32 0x3c2448d850f10de))))) (q (q (q (q (w 0x3e6c47485d9130a 0x151c72a4a5d9eca 0x265418c8a5c97c3 0x9e4159431d863a) (w 0x3d965578d848567 0x38227cdc06b160d 0x1c2a7f1c1f91d12 0x3f8c47d8a3b0036)) (q (w 0x29541f883a111da 0x1ad447888fd11fe 0x31cc689905e9fdb 0xd4c7828a3d0bea) (w 0x1ef47928fed0666 0x204c39b87a111a2 0x20244d9880b1376 0x14d447885310cfe))) (q (q (w 0x23c447e846911fa 0x2e8448185350a62 0x10c42824fed897a 0x3f8c2c188fb1fda) (w 0x202440889b31456 0x23444fc88570cfe 0x18424f6c9ed11da 0xdca24cc2610932)) (q (w 0x15a444c43738a0e 0xd4c15e8ce09fc7 0x26d44d98e8e9fdb 0x36461558d909d1f) (w 0x3da27fec3ab15a5 0x32327b4c82f0f42 0x27640dc8981122e 0x1f743d089bb1366)))) (q (q (q (w 0x3ffe34387e70fbe 0xd841468a011301 0x6e45218db09403 0x1e7c5158cfea00b) (w 0x3da46e0500f8f2e 0x40561d283ee9ed3 0x40c268ccd191dad 0x401462a801f03e2)) (q (w 0x43ad8b57023a 0x7c418788d083e3 0x1ecc3da8d491b92 0x1ad42c184bf08d2) (w 0x1cdc3af87131456 0x20b429885350f42 0x33cc50b882f1056 0x2d5c47683410c26))) (q (q (w 0x23f422789050d0e 0x215c47a823d11e2 0x1b8c477850911ee 0x41fa3adc5b30cfa) (w 0x1f741125017861e 0xe6481f8e1b050e 0x2414370861b1fba 0x8f480b88ed16ae)) (q (w 0x1b8c477850911ee 0x23d43ad85990cfa 0x1a3447a42258a22 0x23b2346c22511f6) (w 0x234429c830f1882 0x8f44788e31142a 0x1b8c477850911ee 0xc3c575475b8cfa))))))) (q (q (q (q (q (q (w 0x8746c5881a95d7 0x3cb476d86010b62 0x142447b8dab1fbe 0xddc796421d8dc2) (w 0x190c1f78621173e 0x3c143018eed0f2e 0xe641ec8ef51d1e 0x2bac4768327043a)) (q (w 0x19f437188ef047a 0x215c370875b1132 0x11c457588ec843b 0x24ec10e89050d0e) (w 0x23bc28888f5047a 0x89447d867d0dc6 0x1a1c238421d8d1a 0x19c4476890511f6))) (q (q (w 0x8f410e86730cde 0x163433e86e311de 0x934746421d8cfa 0xf0429883bb044b) (w 0x314c4d2857f1a4a 0x27645158c551b62 0x202440887a11376 0x38ac33f88131016)) (q (w 0x1a1c59b423d8d0e 0x87433f89008783 0x1ecc3fd83c088e3 0x20444ec8a2b18a6) (w 0x23c447e84711012 0x14d429886870b66 0x343c08c81b51206 0xf06482821d1202)))) (q (q (q (w 0x7e44e2861319e5 0x240c238880913b2 0x320a2c6c119036a 0x1b0c1cc80ff0a0e) (w 0x7e433c85c70c26 0x24042838be481ff 0x166407f4673843a 0x23bc71588990ce6)) (q (w 0x11c440489d90d0e 0x240408c81b51206 0x3fe183858d043a 0x2342238c08d14ed) (w 0x240447b80ff0bc6 0xf0447b90c5043a 0x125c7ce40ff920a 0x3e721e0c21d1202))) (q (q (w 0x3ef410e89010a1e 0x3fc42b820905d6 0x215c538821d1202 0x29e207fc2eb01fe) (w 0x240430d8ba51d12 0x3eec2c6c0ff043a 0x381a339c21d1202 0xf04346c23f15e6)) (q (w 0x3af431484291c76 0x23e42cc80ff05d6 0x19fc40489b30ce6 0x3fe2c6821d1202) (w 0xdce10e83731201 0xbac11e43c181fe 0xac48188fd11e2 0x23da11ec21d1202))))) (q (q (q (q (w 0x47211ec23d0782 0x163620d852f16de 0xbac2bf85d913d9 0x23ec33f88111456) (w 0x3fc47b821d1202 0x24042eb823d120a 0xf0407f88fb043a 0xf0600d8e52847b)) (q (w 0x14d42bd84850d45 0x141435a83c08ce7 0xac426f8bbe8783 0x23ec183867a8d87) (w 0x240411e88ef01fe 0xe8438340ff843a 0x23ec0f18e08847b 0x141454e8a650852))) (q (q (w 0x24144d980ff11da 0x2404468867f1012 0x13945d5467b843a 0x166433d8ce30cba) (w 0x276447d88f50836 0x178c7de89bb1366 0x19fc40588090bb2 0x24044688ba11206)) (q (w 0x1e94476467b843a 0x8744808d8501fe 0x19fc52f88088dc7 0x3fc47686e311f6) (w 0x2a8a371c21d1202 0x343c47b470789a6 0x3b23adc21d1202 0x47400d85810d6a)))) (q (q (q (w 0x26cc3ad85391b42 0x19fc40988090e6e 0x3fc47688f110ae 0x874480802b1206) (w 0x23c5ef475b91ee 0xabc03f80c9018e 0x131c41c87fb8316 0x34fc33d88f7097a)) (q (w 0x1b8c482837713f2 0x23dc29c88790eb6 0x874480802b1206 0xc7c7b288ee90f3) (w 0x3fc47688791132 0x874480875b0cf6 0x23c64fc875a90f3 0x19ec1bb87070ff5))) (q (q (w 0x20e453d86e3120a 0x204444c8a2b1c5a 0x3fc476867f18ea 0x874480802b1206) (w 0x1b8e43c875b11ee 0x19ee3ad831f0cf5 0x23c433d86e311dd 0x1b8e1308bba8cf7)) (q (w 0x19ea383c50b0cf5 0x3f8c369475b8a0e 0x3fc47683990746 0x34cc4cd46d38cf6) (w 0xdce1b9867a8ff7 0x3fc4778e9f11d9 0x21e61b9821d1202 0x1b4c324828717ad)))))) (q (q (q (q (q (w 0x1b94501861b0b92 0x23bc1b98879120a 0x172633d821d1202 0x133c3108bc90c91) (w 0x1b4e33d85c90df2 0x141c10e8f0b1201 0x1b4e482867b0da6 0x2414369867506e5)) (q (w 0x1b4e26c8d3886e7 0xab43698571101d 0x23d45f285e311a2 0x19ec2e486f90eb6) (w 0x3fc476821d1202 0x242441c46d386e6 0x1cdc0ce859309c2 0x19fc2b888131132))) (q (q (w 0x1b4c1b980ff11da 0x1be410e890111ea 0x1b4e3ad867b0b92 0x17d419682af0c95) (w 0x26ec4848e871072 0x19fc409880b0e6e 0x1d6c47a854d1206 0xdcc369852f07ca)) (q (w 0x87448080ff0232 0x3fe33d85c90df2 0x3fe07f870710ad 0x3a9a10ec6ef1505) (w 0x305c6928583048a 0xdb43638c2b1502 0x20443d089d91456 0xeac5eb88131012)))) (q (q (q (w 0xdce3438a9286db 0xf967098bcf1511 0x3caa18ac31501fd 0x2ee468e45c98aca) (w 0x34d475e8c9d189a 0x16645fa467b8c36 0x3fa363c6750c36 0x2afc6d4436f86de)) (q (w 0xdfe1bf80fe8da7 0x19fc40987a10ff5 0x1d6e07a8c608e0f 0x354a3fdc50d12c1) (w 0x186c496480f8b32 0x2ffc1d08eac9073 0x1d3c3a6872901d6 0x3d42394c01f038a))) (q (q (w 0x3623a7c15f021a 0x8fc3e884eb0676 0x28c050809f15de 0xcfc11f433b82fe) (w 0x5ec0508aef0f22 0x5ee047808d0146 0xcfe5bd81150fa1 0xa1442bc1e314c9)) (q (w 0x249c5ce8371054e 0x295243cc9b31c4e 0x1a9433984e70496 0xb4c3438afb06ca) (w 0x3fc4bd81e3056e 0xdc41538263050a 0x25d45ce837d070a 0x1dd440c834d127a))))) (q (q (q (q (w 0x389a1b8c8790fba 0xdc61b889271afa 0x226627e850d084d 0x139444c867f12f1) (w 0x234653e87130a02 0x33cc577837712f9 0x2bba476c613096a 0x23c61bb88ef8ada)) (q (w 0x19fc47688791011 0x23c44be802b12f6 0x127425a837090f3 0x25e444c84eb15de) (w 0x544468882b10f2 0x23c44be833f1222 0x53c19d817b030a 0x52c0c6808d0112))) (q (q (w 0x159c5774151811e 0x5444b243718ac6 0xcec0bd818506e2 0x224047808d031a) (w 0x33820a5c14b029e 0xd340a7cd7d13a6 0x3bd4488897d124e 0x52c1cc83c51e1a)) (q (w 0x2ec25d414b811a 0x5465ab89108177 0x6045c8833f12fa 0x151c0a6897b15de) (w 0xa1c622414d8ab6 0x12ea0bdcced1d2a 0x25f43168285017a 0x13c026891102f6)))) (q (q (q (w 0x1f440098173067e 0x634050814d16c2 0x4c404780890296 0x2ee02280ba817b) (w 0x2ec02984a7018d 0x61c13d828104f2 0x1f440988013017a 0x6340a68b6102ae)) (q (w 0x2840a58089011e 0xcfc0bd89108177 0x63413c82770342 0x2f64be80a10112) (w 0xa12098c5471699 0x5d40d080b90086 0x5420a6c0a102ee 0x2e605c804313a2))) (q (q (w 0x25ec05c80bd018d 0x2840a681570ab6 0x12d41b888f112fa 0x52c0988aef0952) (w 0x2e605d808f031a 0x24442ad8b5712f5 0x2e43e88b7b16c2 0x63405d88f112fa)) (q (w 0x2e60a58089011e 0x2ee77a856d0309 0x54205ecf0d02a1 0x25f405e817f067e) (w 0x55c2ad897b0176 0x23405c823f025e 0x4c457780a30112 0x2e6047818d0296)))))))) (q (q (q (q (q (q (q (w 0x2ee66f86f70659 0x2ec19080830a29 0xb2c1588403018e 0xac406340bb8fa2) (w 0x1d3c19f80bb0082 0x2ee0c6812f02fe 0x202433f86f712f1 0x1f445bd891114ca)) (q (w 0x31c14281e30086 0x2ec11f82a70806 0x2241b884b50952 0x52c0988aef0146) (w 0x249c1e2808f031a 0x31a05dc08d0172 0x1f44020804d095a 0x6140c382a7025a))) (q (q (w 0x249c1e280bb1c0a 0x4c457780a30172 0x224047808d031a 0x88419640b98296) (w 0x7840a584030dee 0x249c0268041011a 0xcfc48880f91a62 0x40c07f88f112fa)) (q (w 0x1f4404f818502fe 0x5240c6808901e6 0x249c158808f0172 0xcfc4be89111a62) (w 0x6340c2817f11e2 0x40c07f8149011e 0x2e407987d1013e 0x34c44be404d8112)))) (q (q (q (w 0x3c3477a89271222 0x40c07f804d078a 0x2772026c08d0172 0xddc57740b98732) (w 0x2e44be85590177 0xd34568852f12f6 0x284079815302aa 0x4b4026818d0146)) (q (w 0x12342548aee8173 0x55419c851f018a 0x2e40c080f302a6 0x2e6096804d031a) (w 0x3fa05ec3cf1739 0x1cb41c389b513aa 0x53c4be81211dea 0x2fc02a80bd124e))) (q (q (w 0x21947d88911069a 0x5e40be81131dc6 0x6341cc80b90e9e 0x147c47740b9809a) (w 0x61405180ba817b 0x25f42ac818d017a 0x2f61a6814f0177 0x55405e83a50175)) (q (w 0x63408980cd1222 0x2ee05c812d009a 0x60c28f855915dd 0x634096817f0146) (w 0x2f40798154817b 0x4b4026818d0176 0x123457740bb8172 0x33425481550a3e))))) (q (q (q (q (w 0xa6c0c2817f018a 0x2ec4938b9d0142 0x2e4096804d031a 0x2e407981528173) (w 0x136026818d025a 0x141205cc2bf149d 0xc5c07f40bb8b7a 0x192c140862e817b)) (q (w 0x2c5a0a4c3f70c86 0x180c003414b99b2 0x1e1fb83c5079e 0x536532872d162d) (w 0x236c37b8ca1107e 0xc2c48686ff1146 0x328c3398c7282a3 0x1f7421884e70d4a))) (q (q (w 0x2bf457d88190eea 0xadc4ad893514ca 0x5420a9c1e90d0e 0x228c0a9834d000e) (w 0x7a42ea86ff12ae 0xc2c48686f712b2 0x1afc28688db017a 0x54e1fe8b1c82a3)) (q (w 0x100c1588d99107d 0x16740a98abb0732 0x2a3c441869f0dee 0x3fe20b9c2b70d0e) (w 0xe6455d41758c6a 0x2e740ba840302ef 0x255c6af85990c3e 0x2a3c441815102e6)))) (q (q (q (w 0xadc37b82cf0d0e 0x236c05e830b121a 0x186c0ed41518a1a 0x375434b8fc682e7) (w 0x2e3430183c71d02 0x1bdc5e486430c92 0x3dbc4ef41798cde 0x2e7444180e502f7)) (q (w 0x2cc42c5417d856e 0x52c41f418193be 0x236c15b84030562 0x5742a38fc68297) (w 0x220c06d808d09b6 0x2cfc4ef811d118e 0x1e1c3258a750e6a 0xf1c73f86030f02))) (q (q (w 0x5f40a5839907ee 0x7a40bc86230c42 0x1bdc4ab817312b2 0x236c185890d056e) (w 0x186c3d4414b92c6 0x2fc04d816482f3 0xf4c1e388a3011a 0x1ea204dc2b10732)) (q (w 0x26c7408661089e 0x26e090817900aa 0x25ac201839905e5 0x3a741a680df01ce) (w 0x1e0c6658a0b1946 0x26c3a0874314ea 0x1bdc58b883f0562 0x258c15b895b126a)))))) (q (q (q (q (q (w 0x1df4730409b837a 0x1e543218c150952 0x186c69a8e4d187a 0xd3406d85d512b2) (w 0x1cbc53a8ccb1416 0xadc2bc86f70136 0x26e2ce89630d3e 0x52c04d8e831105)) (q (w 0x243415b88db02a2 0x2f428685110616 0x12ac7e3409b8642 0x15142ab86430c96) (w 0x50c1c18bb50bfe 0x2fe4b083210dee 0x387a04dc50d0136 0x27da0a5cca30ef2))) (q (q (w 0x324a04dc09b0cfa 0x26e04d81518a1a 0x5e646d81bd1dd1 0x255a0bec27b040d) (w 0x16444aa41858baa 0x242a0d0cfdd187a 0x63c45181db995a 0x81e15b83731106)) (q (w 0x228c0bc8a1f1215 0x25540d3819d1106 0x25640d08963040e 0x236c4ab81bd030a) (w 0x7a417841798642 0x242c4b1817312b2 0x20fc58b872d136a 0xadc60788830346)))) (q (q (q (w 0x220c46381808343 0x684451818f0332 0xfe448682b702f2 0xc8446d830b0802) (w 0x143405f85110136 0x2b4a04dc51113ea 0x3b6205fcd3d0c9e 0x26c05e417983d2)) (q (w 0x6862b185428137 0x3002103c01f00b1 0x14e471442778f12 0x32f213cc9df06d2) (w 0x349424f80390782 0x26cc6b385050b06 0x4844088a2b1012 0xa0640987370036))) (q (q (w 0x9e633f8a6304f1 0xa6e0c184b702fd 0x6f437e84891a41 0x8ec3e98ecb1d1a) (w 0x3fc07283691dd2 0xb2e17f80fe854f 0xa9a19dc2bb0a25 0xa9e07f89df0576)) (q (w 0x312a15dcee90376 0x2e9c056433f8562 0xab469c907286e3 0xdce26c86f9118a) (w 0x15dc1838ed72085 0x11bc23586f90b26 0x36821fbc54b09b2 0xc1c43088db118e))))) (q (q (q (q (w 0xfdc0d4c1a90356 0xac432443f786e6 0xff41b844018df2 0x1f5c08a864919ae) (w 0x231c2c5888316f6 0x276467986130802 0x19fc40988090e6e 0x3fc2b4886112c6)) (q (w 0x236c17f85930a16 0xfdc18383cb033a 0x11ac11c89610df2 0xdca1b8c54b09b2) (w 0x392c24d43738a0e 0x220c080809302da 0x1cdc38a89bb054e 0x258c33f88131016))) (q (q (w 0x642a589350ad2 0x182411f416d8846 0xd14323869903fa 0xf3430d8d350e0a) (w 0x11ac37c8577172e 0xa9e33c84d908de 0xa9c183816d11b5 0xbfc2c9850b10c2)) (q (w 0x136411c89610df2 0xdcc28383710a96 0x2ab20b6c5070352 0xc4c07f42a786d2) (w 0x204c39b8b16868b 0xac441f83718cfe 0xdce18388db10c2 0xbf40238dfd196d)))) (q (q (q (w 0x12c6fe40478cf2 0xa1402386690b9e 0x220c2a78b9d0c3e 0x100c18388db0cf2) (w 0x3fda023c6f906e6 0xb1c11f847d04be 0x319c41343f78cd2 0xbf482185990b8e)) (q (w 0x11c0a0839507ee 0x19e417f82390806 0xdcc37c830711b6 0xf347528962808f) (w 0x239458443738732 0x36c44e985051946 0x204c38a8c17146e 0xe5640489d91366))) (q (q (w 0x1f5c66b81011759 0x153c5ce8b7b0806 0xaec44143f78df2 0x258c1ca88a307ee) (w 0xc1c46d85b3126a 0xdcc023820103fa 0x258417f80ff10c2 0x1cdc28381a90472)) (q (w 0x202c4dd88130e2a 0x15846cf8fc6808f 0x16d428241a98df2 0x26cc4ec8959146e) (w 0x258c33f8809008e 0x8e44b083730352 0x15e450e850702da 0x5b63438a90808f))))))) (q (q (q (q (q (q (w 0xb620d4cc5314a9 0xd9c74682bb8496 0x335c5ce8bac85ff 0x23121b9c18f053a) (w 0x1fcc1a343958892 0x29721fbc4850992 0xc7443743138626 0x12162978e548803)) (q (w 0x17ca24dcd250a79 0x26ac3ba44ad8a6a 0x2e541ae842905b2 0x3fc1908217120e) (w 0x6dc172802d03b2 0x13ec6ac8dd104b6 0x142448744b781b6 0x33ca2a1cba90a27))) (q (q (w 0x113c48e868713b6 0x3fc48d89070bea 0x1c4c59582d28ac3 0x33cc417882b0e2a) (w 0x162e0b9891c8aef 0x85c5ca84290aee 0xd742b085ab036e 0xc84483831b01fe)) (q (w 0xd0430985431236 0xc9a2b0c5990a26 0x1afc0b945918a22 0x16d60c68e4882e7) (w 0x5744868d2317f5 0x1ab428684fb04ae 0x17d42d485ab08f6 0x21ec35386a50a5e)))) (q (q (q (w 0x12f42fa8ff484af 0x28ac343857b0d46 0x33cc41489bb105a 0x8fa23dc91d0c26) (w 0x5740ab808d0686 0x348c41d8bfb1cba 0x11ec297809b0c3e 0x1a1c2b08257069a)) (q (w 0x2a5443d882d1456 0x184c67988291376 0x247407f85990682 0x1a0c25b851302e6) (w 0x15842c885431236 0x113c50b891c84af 0x166428983410c26 0xd0c343858a8687))) (q (q (w 0x11a21a1c5431236 0x12fc07687b303e2 0xc5c48385830246 0x1ad430e84410066) (w 0x1cdc3af87131456 0x20bc415882d0f42 0x1ac0b9891d19e6 0x14442868859121a)) (q (w 0xd0c29c85310a6a 0x245420586710b66 0xd0430985431236 0x158446985990a26) (w 0x1daa0b9c257059e 0x1ff475a88470372 0x130c53a89d90f3e 0x1cbc39687351fae))))) (q (q (q (q (w 0x7c603581232026 0x95e0dc8eff18c5 0x27645158d250ff9 0x95c3cb879f201e) (w 0x39c06f87090e16 0x26344a690d103e2 0x7c4784896083e3 0xc3c474831110de)) (q (w 0x184c06a80ff0b66 0x166422789990682 0x38bc27b8b6a83e3 0xd0e066811301a6) (w 0x13ec2798b0f16e9 0x1a1c6e18343117e 0x1ab40148c570916 0x19c42d5864b1c1e))) (q (q (w 0x5d407f861d089e 0x16641a080d5061e 0x435c27780148687 0xd0c3018601047e) (w 0xd0430e8c7d0ce2 0x15dc01443438b32 0x17d423dc5ab036e 0x13cc6ba868515ea)) (q (w 0x13c17e84290732 0x19c41a182011ab6 0xd041ae844f0c26 0x1a0c06a80ff0b32) (w 0x3c555823e8687 0x35646d18ea10c06 0x187463e86710686 0x3542cc8341061e)))) (q (q (q (w 0x180c214847a8687 0xb1c17b823f172a 0x31f422786130686 0x3fc2cc834106ba) (w 0x1c620f8c1f101aa 0x15fa17bc2d501be 0x18a434643438f5a 0x5cc5d481f088f7)) (q (w 0x20bc39b8b5a83e3 0xd0446a861319e6 0x113c4998ba91262 0x248c288885b0b32) (w 0x5cc18581f1061e 0x194468d41f18a1a 0x17fc760887e8917 0x221225bc5990dd6))) (q (q (w 0x6dc2718eaf0b6a 0x190c2d58ff50c3a 0x249407f85991ff2 0x12fe46e895500d6) (w 0xd2410080d90819 0x31f411f8f85058e 0x180c34184be89df 0x13cc2128f2109de)) (q (w 0x19c421084fb09ee 0x25c47d188a50a1a 0xd744318599089e 0x144425b8af1124a) (w 0x142406a80ff0616 0x96445a8a30897f 0x1e845c28841031a 0x346c7578823110a)))))) (q (q (q (q (q (w 0x6dc6fc802d004a 0x37446d185f50c06 0x1ac45284bf1ab2 0x25541ae86871f46) (w 0x2374492886312e2 0x3fc28885090a1a 0x1664227830b01aa 0x7c40b984b715e2)) (q (w 0x21620b9c173061e 0x1ad435b41f18a22 0x12fe1b0876a896f 0x38ba245c48b05a9) (w 0x2b2a277c5391a96 0x316c1f9828d0512 0x150e80186d48a27 0x37c6e48e9b0f69))) (q (q (w 0x162e5178ab68ac3 0x323a2c8cb5b12c1 0x16d60b989650bc2 0x243c2da830f11b9) (w 0x173e18280fe8b6b 0x31bc2a9809302dd 0x5be0d08191001e 0x68630d86610e09)) (q (w 0x14242da4553889e 0x17ce7ff8ab08b6b 0x234a304c1731971 0x2b2a314c6090642) (w 0xea41cf80031472 0x365a316c35d15c6 0x1c242348e99201e 0x18b407380df0e16)))) (q (q (q (w 0x14c486886871382 0x2832316c35d1976 0x27645158cf318a6 0x88c4c088191042) (w 0x32ec4e085310c5a 0x12f46e7422386ba 0x1e7c2fa8a2b0b06 0x3f741cc8d9715ea)) (q (w 0x16cc111891d0dc2 0x5cc48889150816 0x3fc1ae85b503e2 0x241c30488d30636) (w 0x3cfc6a441f18c52 0x14d40e089b31456 0x2b7409f87970f3e 0x24747ee83991b2e))) (q (q (w 0x7c432886870d12 0x5cc48889150816 0xc6c07f835d0b6a 0x18a4483860911a6) (w 0xc6c0da413f95fe 0x14340b981430a22 0x4fe09f891b0383 0x7c62ba82191719)) (q (w 0x2582304c30f027d 0x5cc7e24629836a 0x18a40e0860911d2 0x143409f8311060a) (w 0x16d41ef8fdc8383 0x178442a462d827e 0x5cc43286090c5f 0x19f44fb813f0622))))) (q (q (q (q (w 0x1f7c41490888623 0x39c21987088c6b 0xb641e1876914aa 0x18d453a89bb1d3a) (w 0x280480289c10a62 0x1a1c1ae8e5b158e 0x101e20380ff037a 0x2c2432a84650be5)) (q (w 0x18d453a8e9d1996 0x15dc50089c10bce 0x14c480281bd080e 0x3fc343835d158e) (w 0x101c2868956880f 0x5cc2d9867d13e2 0xc1418581c10622 0x33ca219c5b5027e))) (q (q (w 0x1ecc50682571486 0x14d42988cb1200a 0x101c563893d12ea 0x1ac34380ff06ba) (w 0x5cc2d98433213a 0xc1418581c10622 0x236a203c5b5027e 0x237c46a850d0446)) (q (w 0x5cc2d988e311ae 0x70418886870c12 0x4fc18280ff0616 0xc4620382238b6a) (w 0x101e4758cc112f9 0xc46188860902e6 0x2fac4518b55112d 0x5cc1888fdd0c5a)))) (q (q (q (w 0xc4609f86090b6a 0x10a4219c4bd1035 0x3f741eb854315ce 0x101c2da813f0c36) (w 0x27c2203c60902e6 0x370c11189270bc2 0xc2c0e08311080e 0x5cc33e830501fe)) (q (w 0x2c2209fc13f0b6a 0x290c4d2417384e6 0x1a0c09f41c19b2e 0x88e12f8610827f) (w 0x2d62188c2c50e19 0xd7414382af1e2a 0x1196121864c880f 0xb4c00d83f301be))) (q (q (w 0x29d439a87971af6 0x102c3c08787136a 0xd74670839b05d6 0x130c2c14543856e) (w 0x1cdc12187e714aa 0x1540908b591c8a 0x150c17881e30442 0x33841d0839b080e)) (q (w 0xadc4cc835d1ace 0x3a6c18d80ff036a 0x102c475851110e2 0x4fc014899105d6) (w 0x258c4b88933080f 0x82c17845438a1a 0x1cb47228b59136a 0x1ac4cc812106ba))))))))) (q (q (q (q (q (q (q (q (w 0x3fc15b8871036a 0x258c499813f0a22 0x2dc2105c5430a1a 0x35d22bbc61d1e5a) (w 0x203c11f82c30d36 0x2c2bb846f1132 0x19c41a08e4f0c3e 0x14344b1820905d6)) (q (w 0x2dc21a0c4f3027e 0x14344b183410b32 0x25c427d85430416 0x357c589420b8a12) (w 0x2e8a1a0c2330c3e 0x166409f867108ea 0x21c447585e112fa 0x14344b185110642))) (q (q (w 0x82e27b820b0a87 0x25c4286840712c5 0x17842a189330a12 0x37444be850d12c6) (w 0x3c4a105c0290416 0x186c3ca82af171a 0x37a46a444078d06 0x20f4203820a8a87)) (q (w 0x1cdc4d9820e880f 0xbac20587e70fba 0x1b8430d8d78841f 0x43441078583097a) (w 0x16cc41e8407113a 0x248c1058209027e 0x19f470a89231c7e 0x101e597889c841f)))) (q (q (q (w 0xb4c60d846507e5 0x29d44dd87350f2e 0x37c3c08787136a 0x26ba232c35d01ce) (w 0xbc47218037007a 0x2a341d0839b08ca 0xadc175840b06ba 0x3f72232c0e701be)) (q (w 0x83c54685778732 0x27522dac13f0416 0x15de09f857714a6 0x2540ae816b02b5) (w 0x15b43ca40958ab2 0x3f7477a80951dca 0x127c241415b86ee 0x31d44e185831efa))) (q (q (w 0x1f2c515815b115e 0x15dc1f489d50f0e 0xbac20585b5069a 0x1194448898d01b6) (w 0x4fc104820b041e 0xb3c13480e50b66 0xf44d6415b8232 0x26343b0875319e2)) (q (w 0xb3c13482090b66 0xe8415b82f10232 0x1cb44da89d50736 0x35ea0b5c13f023a) (w 0x3a5c0b5846586ba 0x1cbc39a8a750f3e 0x83c09f815b023a 0x5ae1cd8fec82b7))))) (q (q (q (q (w 0x56c107c31b01fd 0x3c145c6415b8642 0x15ac2b683d91c32 0xf64502885087b3) (w 0x28d419280ff06ba 0x186c3ca8fdd0636 0x4fc104867d0dc2 0x15de217850487b3)) (q (w 0x16d66e08b3d105d 0x3fc09f83d90416 0x82433e8a350636 0xf640da8f6c87b3) (w 0xf66192831b0412 0xc941ec850910c5 0xf661d18ce0864b 0x14922f9c9d915b5))) (q (q (w 0x218a0bac59902ea 0xbca292c5090a22 0xbac20582ef0172 0x18263138d9c8173) (w 0x37022f7c2b70bdd 0x17be1ae85ef105e 0xbac20583671e0d 0x18b618b81b48c23)) (q (w 0x213c0d98b9d0f15 0x20a442889bb152a 0x13ec2798cf30ae2 0x187c07f820b09ee) (w 0x21bc18b8d191b46 0x184c727800b0c5a 0xbac33885991abe 0x144442d8325027e)))) (q (q (q (w 0x18ba316c525088a 0x14443168865064a 0x3f52316c67d13ee 0x634428462f864a) (w 0x18d67b485711062 0x1a1c31a8aa1109d 0x319470c4635874a 0x18d42b888510262)) (q (w 0x2c9430e88550206 0xe943438aa1109e 0x4fc2cc844f0416 0x357c30f862d064a) (w 0xe942f780ff0a4a 0x21942cc844f0416 0xc9409f88550c5e 0x3ff22f7c5110c5a))) (q (q (w 0x3f407f462f8d0e 0x17bc80e886e81fb 0x4fc17583270b32 0x18d631683e7064a) (w 0x18d434986951f1d 0xc9c72085251abe 0xf9c192813f05d6 0x16642f7886f0c5a)) (q (w 0x356417084908c6b 0xc9c31a860b159a 0xf9c192813f05d6 0x16642f7886f0c5a) (w 0x17bc432886f0dd6 0x3be442a42e18a22 0x1434288832505c2 0xc963d28af885c3)))))) (q (q (q (q (q (w 0x2d6c4918b5712c1 0x262248c7a50e5a 0x26606380c104a6 0x1cb2060ce8f0e59) (w 0x3e542814253966a 0x20ac3c4871305e6 0x4fc1d28adb105e 0x17bc13b882e8bdf)) (q (w 0x1a1c09f83a515b6 0xe942a9820a84ef 0x3e1a2f7c13f0732 0x14344aa806b0c36) (w 0x4fc49288dd0bde 0x3e1a305c50905c2 0x17bc286895500d6 0x4fc170892511ba))) (q (q (w 0x9dc842462d8a12 0x82c316861304ef 0x249428689550c16 0x3b2305c50911ba) (w 0x102c32a82bf1e06 0x184c7c342bf85d6 0x1b8410583a504ee 0x255446e806b0c16)) (q (w 0x4fc17089250a1a 0x2d5c49242778a12 0x9de10782768c17 0x50c2ff8c5110fd) (w 0x9dc57886eb0636 0x9de05e850d01fe 0x82a18dc429176d 0x23544748b571fba)))) (q (q (q (w 0x2f413b872d16b6 0x82a316c13f05c2 0x18b431acfdd0f4a 0x3fc13b813f1176) (w 0x3fa316c20f0d06 0x2cec5ad41038206 0x1e1c3e586b48d1b 0x18c08e8e4701da)) (q (w 0x386c7c390d10e5a 0xe640a082eb0816 0x186c09f82e10c5a 0xf7600983dc8d5b) (w 0x233c3968b5b11d1 0x1ab41058abb1c36 0x4fc3168399041e 0x4fa316c0ff05c2))) (q (q (w 0xe6431a46ad9c36 0x9dc5ad872d0d5a 0x17ba31ac13f05c2 0x389c10586ad0dc2) (w 0x235409f89b313b2 0x3746e445ef817a 0x17bc396811d0242 0xb84175840b0f6a)) (q (w 0x18b443b88e3027e 0x1ab62998d648bdf 0x33c432a844b0a05 0x48406e805d0eb2) (w 0x1e2439b89b3023a 0x17bc7e587e70fba 0x18d443b8e9b0d5a 0x4fc175840b0b66))))) (q (q (q (q (w 0x83c13b82e10c5a 0x18b65d481428bdf 0xe647c38211207d 0x1244105861b1fba) (w 0x4fc28688db0c5a 0x27c410782e104ee 0x84633e85ef0136 0x110213bcc950afd)) (q (w 0x11062cc800b21aa 0x844134c2cf04d1 0x1e1a248c2e10232 0x76c452411b8236) (w 0x18b604d89228bdf 0x39409f82b702f5 0x38420bdc2e10422 0x1de46bd46358746))) (q (q (w 0x6ec4a146d58d4a 0x1d945f98b4f0dfb 0x7944d982eb0816 0x79615b89b505e2) (w 0x1b5607283690da9 0x1bfe07283691715 0x56c1cc868d11d1 0x2bc409f86bf1fba)) (q (w 0x1244286896105c2 0x16444db890a8d1b 0x18747724591915e 0x54c23f85750262) (w 0x16640f185430852 0x11d45328f7d0a0a 0x2634175840b1366 0x31c47724475831e)))) (q (q (q (w 0x4c41e28095011a 0xac41a08b9d1942 0x11d43968b171096 0x3944488591031e) (w 0x23a474580db01ce 0x34c449886f70642 0x25844c6868d0416 0x1244108867115e2)) (q (w 0xd0609f82e10a1a 0x100c0ba85e11085 0x11d610482cf1942 0x11d40a98b831739) (w 0x124409f821105d6 0x250a23ac6710136 0x102c3b28bf315ae 0x11d22a1c0e705d6))) (q (q (w 0x31642a1888b0dee 0x2c5c1a0817b0136 0x11d6170813f0422 0x248c495854318b1) (w 0x2c5c6518c0708ea 0x84415b872d0eea 0xb840bd813f0a1a 0xe645ab87a50682)) (q (w 0xd0455d83b5075e 0x2b5c6784475827e 0x1646031805d1286 0x78c309849d1489) (w 0x20b457e8cf30ffa 0x1c0c3e58033085e 0x16cc3b587651286 0xed41d782eb0816))))))) (q (q (q (q (q (q (w 0x1a1c40c86731576 0x39c06f87a50fba 0xd9c79486a48067 0xcc2c8811e8d1b) (w 0x1d4c3b2872d0b66 0x20643ba868d0ec2 0xed415b86870f4a 0x248c019cabb075e)) (q (w 0xca2c8cb571256 0x164404d832111c6 0xb8409f821108ea 0x25a223ac3410a1a) (w 0x328c0f245918a12 0x18745fa41e5856e 0xf1404a83cf1b76 0x259414385990806))) (q (q (w 0x184409885e10426 0x1ac175834d05a2 0x39c06f80db11ba 0x33a4024817e812b) (w 0x6cc1e28b950efe 0x141427986030852 0x25946e88d550b32 0x25416984b9036e)) (q (w 0x1d7439a87cb023e 0x1e043c2878714ea 0x19c424882cf05d6 0x60466188850dee) (w 0xadc19088dd00d6 0xd042c885090c16 0x57c09f82e10422 0x27aa024c20b08ea)))) (q (q (q (w 0x42142cc81751e86 0x2754178839903c6 0x6044428cc30092 0x1bdc19088dd00d6) (w 0xb3c17585090c16 0x57c09f8211056e 0xd04105847505c2 0x143423a8c930ce2)) (q (w 0x150c74540498416 0x20643ba80330d1a 0x1e9445583af076a 0x1a1c15b81db1576) (w 0x143417082110bde 0x1241a0820b027e 0x2d5c49140338a12 0x143409f80330136))) (q (q (w 0x2da2019c20b0682 0x12643be852702b2 0x2e3432184a920ea 0xf4c1fa83f90c92) (w 0x3f7437083271792 0x3464227861b0f2a 0x19c42bc817b02b6 0x844167811905d6)) (q (w 0xd042868491027e 0x12617080330d7e 0x7c45898e6507c5 0x124417583210432) (w 0x186c2868d190092 0x1f2c28284291c12 0x154c1cc89d50f0e 0x113c3308d950422))))) (q (q (q (q (w 0x126019813f0dc2 0x12a427184991795 0x19245c686430b12 0xc9c1018d3507f2) (w 0x10a4704827b0092 0x27543c387cb0a0a 0x19842a98d950732 0x3464227861b0dc2)) (q (w 0x844167811905d6 0xcc09f850d0922 0x56c649404985c2 0x1afc024809b064e) (w 0x844167850d0066 0x4fc17582e10232 0x1261cd823c8067 0x2bb204ac37d01fd))) (q (q (w 0xa1474080a1014a 0xe045ce8c990c46 0xbc41cc81e31cba 0x19bc37b82b713aa) (w 0x242441b80bd0562 0x14143e687890e6e 0x26c01988e1085a 0xc5c7f580fe814b)) (q (w 0x238421680a510ee 0x296284809b0066 0x3c9c052830b11a5 0x4fe2e988e0814b) (w 0x42620adc09b0066 0x2ed432586430956 0x56c46f887f0bfe 0xbda0adc6f711d2)))) (q (q (q (w 0x1a3465081ed069a 0x3fc41b82b715fa 0x1c544dd83171212 0x1f343e280070e6e) (w 0x15c442a8505112e 0xc2c4698511085a 0xcc47088d711be 0x23ac343809b0dee)) (q (w 0x26a003c15b014a 0x1e0198007027e 0x1c0c38c85f70f69 0x1a2407080e91c46) (w 0x2a446bd86ab0c9e 0x1c5415b83691c42 0x29640589bb1026 0xda4052822d1521))) (q (q (w 0x239a052c8091366 0x3ed42cf80070cfe 0x3772070c00711ce 0x3fa074c1a30562) (w 0x281c0f7413f99ba 0x56e47188d711b6 0x56c22282811101 0xbbc32783b30ce6)) (q (w 0x14047be85051bfe 0x238c35a89d31ff6 0x202c4dd88130f12 0x204451588091366) (w 0x239c6ae88e90cfe 0x143c196415b800e 0x1c66b872706fa 0x33c20bac2eb0666)))))) (q (q (q (q (q (w 0x1e3c3b387570862 0x19cc0ba83bf0f1a 0x140401e826d0c9e 0x3df42828dff13a6) (w 0x1e241f388e311ae 0x28ac40589bb1026 0x26cc0ad88971022 0x3574474867f1012)) (q (w 0x239c47580e110ee 0x1e244e982ef000e 0x19fc40489b31026 0x81a0bac00711ce) (w 0xadc6bd82d30232 0xd341be80ff065a 0x348c41b417b85d6 0x204c38a817b0e56))) (q (q (w 0x56c44b88111456 0x19fc40489b30aee 0x236c00388e710ee 0x38647580e102ea) (w 0x1c473839511a5 0x1c01588e682b7 0x1ad4140867e82eb 0x5ee33f88091366)) (q (w 0x111400388e711c6 0x5d60ba88e91102 0x15b4805415b82b6 0x7be65f85148367) (w 0x56a0f8c56d218d 0x2d72070c8eb01c2 0x9ec33d415b80c6 0x34041ca8c790d8e)))) (q (q (q (w 0x1c47386e9118a 0x141c47580e111ba 0x2372070c0e111ba 0x3fa0bac50702ea) (w 0x35841dd420793d2 0x429c46e420b934a 0x2cb41c080968423 0x866237818f0262)) (q (w 0x3a62116c6131635 0x2e1c3524225844a 0xa061d18706847b 0x3bba168c50911cd) (w 0x380459942e198e2 0x23ac44b89af00aa 0x238446b8a731882 0x1c46a80ff0066))) (q (q (w 0xc14469431790ee 0x348c41b808f062e 0x12f428688db085a 0x238466a858310ee) (w 0xf0218bc0ff0066 0x1f9c3ee87371366 0x11fc6b388e3062e 0x3c9c474803311c2)) (q (w 0x13f42108a96862f 0x236c2ac899d09ca 0xcce01988e10a1a 0x1cdc08e85610241) (w 0x10b45bb83330f9a 0x238c46b850d11b6 0xcce01988e108fe 0x1c3c1a0c7df19a9))))) (q (q (q (q (w 0x8d21bec53901ca 0xfcc32a82b904ce 0xb5474b85311b2e 0x29d438789b30f3e) (w 0xd74397872d0e6a 0xccc06d811d046b 0x238c46b837d10ee 0xd7423f803311c2)) (q (w 0xc5c793800711aa 0x14d4387431791d2 0x3bba199c72f046a 0x3fa1becdab1fbe) (w 0x350c56f42c5858a 0xeee2168a14872b 0xf3e01988e111b6 0x23ac44b839906f9))) (q (q (w 0x234c5398c411c8e 0x235c34083050d06 0x1c46a803311c2 0x18c3e6878901fe) (w 0x14e44d78505135a 0x236c1e7842d21a2 0x238428888550a1a 0x158461c43058066)) (q (w 0x8d409143cf935e 0xe5429a83ce846b 0x21541cac42d16ee 0x235c286851111b6) (w 0xd7401988e111c6 0x2b1a1e7c00711aa 0xc121f1c6890a62 0xc1618b88e9079e)))) (q (q (q (w 0x26f218bc6550d19 0x36aa1e7c5f7098a 0x3a3c3cb43f58dc2 0x27c3e743f987de) (w 0x94412f8b630116 0x4b40978b9d0722 0x23c0aa815d0dba 0x56419c817e8117)) (q (w 0x3140208d91025e 0x3cc3e7809f0c1e 0x23c67d808b0202 0x3161ef8fde8117) (w 0x236c07088d71fa5 0x94600388e702ea 0x3bea12fc02b1319 0x9341f98d1b0486))) (q (q (w 0xb94110444f86b2 0xe1e1c380fe88eb 0x3fa0e3c1c701fd 0xb3c08342e985d2) (w 0x3c607880fe820f 0x3fa07ac0f501fd 0xb9407f4105820a 0xc6618c80fe85cb)) (q (w 0x3fa0e5c1cb01fd 0xc0c07f43018602 0xb0616080fe8607 0x3fa161c2c301fd) (w 0x73407f437586ea 0x74e0e980fe839b 0xcc20ebc1d701fd 0xb3c1964331859e)))))))) (q (q (q (q (q (q (w 0xc9e1678326865b 0xca2195c2cf0655 0xb3c0ec4329859e 0x78616781e083b3) (w 0xe421bdc2cf06f5 0xb9c07f4391859e 0xe2e1c580fe85cf 0x3fa248cb2501fd)) (q (w 0x31fc07f44ab9582 0x13ce50980fe89c7 0x3fa2a1cd0301fd 0xb3c6f845539b8e) (w 0x162670080fe8ac3 0x3fa1c4c38901fd 0x22ec07f45919816 0x182e73480fe8bdf))) (q (q (w 0x3fa307ca6f01fd 0x3cbc07f461197f2 0x19ee81580fe8ce3 0xb3220fc41f01fd) (w 0xb3c16e42cd859e 0x1a0616786de85bb 0x3fa0b4c16901fd 0x1f5407f46838d7a)) (q (w 0x1b7e7c480fe8d7b 0x6d2374c2cf1b45 0xb3c7b141b5859e 0x96616782588def) (w 0x3fa382c2cf1f49 0xb3c72440d581aa 0xf0e16783c28e0f 0x3fa24ac2cf0929)))) (q (q (q (w 0x354c07f40318062 0x1576167855c8e1b 0x3fa18ec31d01fd 0xc4c07f44018802) (w 0xc4618880fe8627 0x3fa071c0e301fd 0xb3c31447418eb6 0x1d0e40780fe8c53)) (q (w 0x3fa045c2cf0115 0x2f0c74640ff88ea 0x2eca167c34d07fa 0x46c17844759da2) (w 0x1d3e1db89b88237 0x1d5e2e38b8d20e9 0x17ac51580a50af5 0x14e433f8a911022))) (q (q (w 0x2961b482eb0816 0x15ee34c82c30cd9 0x184234cc34d05d1 0xba23acc4911732) (w 0xdba1bac2c306ea 0xd4c25f40218042 0x7ac00e888c897f 0x1e2438a82f105ae)) (q (w 0x123440e475b856e 0x3f5c806448d8a3e 0xd7c0a38e37168a 0x12da0a3c5370a66) (w 0x1e5c3cd89b30e62 0xfbc0e88e98896f 0x14cc3d987b5096e 0x22e4845475f8a6e))))) (q (q (q (q (w 0x3a643b290110e06 0x7440dc8bf7073e 0x1d7c8078fd707de 0x30146928c8c8ebf) (w 0x1cdc7eb89d90fce 0x1de60dc81d10e5a 0x260a3bfc0dd2115 0xfbc1cc85d50d42)) (q (w 0x37d45088979069a 0x33544ca857f0a5e 0x1cdc3bc87e7132e 0x25244c484b70d6e) (w 0x193c71744b78efe 0x3ce486588ac8ef3 0x122a3c1c9d91366 0x202a245ca751376))) (q (q (w 0x64463747858e1e 0x1c0c69287b48f17 0xadc1ad8ce08f1f 0x346c24483468f2b) (w 0x16c21a3c35d0d4e 0xce432147a9839a 0xb145bc43399696 0xdb61b6867e8f5b)) (q (w 0x1a923e7c6e70c91 0x14e438747d38ca2 0x34a42af47d586d2 0x3a1c6c4881e8abf) (w 0x1ff63ea8db28fe7 0x158420884cb15c9 0x203e20d84ed07ba 0x2f82359c6b31225)))) (q (q (q (w 0x36c24248278206 0xd745ed84859cb2 0x121416c48318836 0x3034203887c890b) (w 0x156c2a2855e880f 0x13b427583dc9077 0x39542a38884908f 0x143c43180db01ca)) (q (w 0x9241ab875a90f3 0x43c46bd8a4d023e 0x35c4928307121e 0x25a420d859d10f2) (w 0x8246dd850f10c6 0x19fc40987150e6e 0x211c435802b12de 0x92628384d50996))) (q (q (w 0xc040f18a65121d 0x7343d4863f0442 0x106c33f88090492 0x926283886b08ba) (w 0x210222ec8271109 0x218c46e84df06e2 0xdc6287850710d6 0x18fe2a380f31ca9)) (q (w 0x299a124c24906e1 0xc1c110890f036e 0x201c03a845f00a2 0x151c31f8e550202) (w 0x35c49282ad0492 0xac4b7867f10f2 0x1a921b8c5070836 0x3ba432881b71a6e)))))) (q (q (q (q (w 0xdc4442836913be 0x204c40587151376 0x143c431841b0cfe 0xdc6283802b12de) (w 0x249407f8287072d 0x1d422f834500a2 0x395430580f5100e 0x1aaa028c5070836)) (q (w 0x14429784f90d32 0x204c40587a11376 0xac4b782490cfe 0x106c3d485f50a0e) (w 0xdc40e68aa70cd2 0x146283837108ba 0xa0437d8f5d1149 0x3c1411f89251bca))) (q (q (w 0x40c78c8375068a 0x218c4b489390a1a 0x141c015896f0a1e 0x198420d8f6b1dda) (w 0x408207fc1cd154e 0x1176239837180ea 0xe4c72a860b01ea 0x7347af8dbb01fe)) (q (w 0x141c01582490836 0xec44240ff80a2 0xe4e283850f10c6 0xe4c08080f308e5) (w 0xe4e20d824906e2 0x13e649282ad0f9d 0x19fc40589bb1dee 0x14bc3f989710c42)))) (w 0x36ec2fa83931caa 0x92420d8f5f0b62 0x3fc028802b12de 0x3938a0e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51177428023221085793878941840464576518),(3,136902151045160),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,18790686725),(16,515044718680813020649050218548),(19,8117414157133615939717),(20,17047003262),(21,2072697),(24,59243416400315122732539956),(25,2040039),(29,66524010487833),(35,1013416031312355400),(36,14352044306644888641580),(38,68914638489795267929342052),(40,69219083792708239044321376),(44,12617699060402448547844),(54,178283314408939000453610389508),(69,36557989132888942947406864569157984296),(72,66497856833787026402869381),(74,106115556941876),(76,515044717463179285298995593348),(77,16711688264),(78,9961593115210722435078),(82,37783396411902403402858525),(86,40877939517238254298639882952757133456),(92,93695662009130803884531716),(93,188023938277415),(94,16711688244),(95,69825498677310),(96,154486081830967),(98,9445881518898898460831),(104,896314743211597958),(106,127008962437172),(107,113949707990238809494560788),(112,106114147401768),(113,990907380232396852),(116,7674768878700193783944),(118,19949194611137382822494212),(120,86321663205428),(122,10000425012),(123,8117414155484079988869),(126,10268876852),(127,69218751710764920218583092),(129,10537312308),(130,10000310324),(131,5756068780064155664437),(133,9150409303414520447096),(136,1396151622304153631),(139,711652314142908550),(141,2029367048981818015752),(147,75864707303714712369528861),(152,8080520668986331078804),(154,7637744768020833730696),(155,8080543201829485658269),(159,63475837256996001871011892),(161,139103523373224),(162,1035953271506673728),(163,172881056634404897925903762985984406528017),(164,77380624464301681020510399),(165,37783433282871452972195881),(166,247720522044088337),(167,571992890965196855),(168,16710893640),(169,77380550654806287996919965),(173,1261048031395127301),(177,1117019166726881321),(179,5801467372029653294544076086067214),(180,5071211536631588105248280392540212),(181,68723839295543),(182,572025880273715260),(183,42540367024654714735253421508955111557),(185,4095636594410694066220),(186,110513871978536),(187,105011884302391),(188,463901000940593172),(189,4612231012262926155801),(190,1035932929870848134),(192,4611924736697375596552),(194,1026930673116053545),(203,141304223694912),(208,1153061707843395774),(212,4259921471595942850919671708045275787168170028),(215,139103322087600),(216,1035937878343884864),(217,9408843892470236569640),(218,139103724306485),(220,1441221704109383721),(224,572025876515373109),(225,10773132750418941878293),(226,10773348923201055662084),(227,95119098552372),(229,92919806599220),(230,125905424130100),(232,1441187617906696221),(233,125905692565556),(235,125905155432500),(236,774711505958502453),(237,572025875844210719),(239,16948995716527066676862577939511820292),(240,1026915284114505781),(242,68627642574071255702200345418388545561),(247,74961665948359411211894932),(248,77076658808251026444042385),(259,35187862077464),(261,519972560685190728660015027419023581478942),(263,16711491636),(264,1697980216096030760),(266,126458938065017),(268,66195809783272061550067844),(270,1139541562978214096),(273,1135037413527748797),(274,8195034352693138744060349929480252),(278,114361021358189),(280,311992928758686608703401328670),(282,170158797820741754382772532258128628187144),(283,1148557009710751933),(284,139103321989303),(285,1261030437329993735),(286,14021065795818545004604),(287,12483674284),(292,125908108779641),(294,66527768879149),(296,1860092760250712068),(297,154489907060791),(298,900819987944882217),(299,122113314269300151913193513),(300,5111711971772292256281481385705525),(303,8322490475),(306,66524816007215),(308,1139537709518725145),(312,1711436585126035507),(315,572017632325894206),(316,4612231007312170688537),(318,74357461319985226751139983),(319,32038674262801896899411984),(320,309521583738395428196966457369),(321,11438305440069153259539),(330,1365185175439622160390),(333,7637807818416556556438),(335,5152286693895557650829802397114504),(336,77379554490089513994674321),(339,68723033743385),(340,609136323133350497794323972231),(345,7084410009151618744464),(349,11363685274753373151252),(351,846773051796784138341539028996),(352,12282388532),(353,12550823988),(354,12013690932),(357,12953509940),(358,5071211535724672334564730135298101),(359,940911809890931379114311934077),(360,123706333397032),(365,6287858970060813425031847625457694),(366,4807495643222028636018607446712373),(367,1148544913673683120),(368,4422070426331027477288471005069352),(369,1139548709937668268),(370,11074183220),(371,103914923008052),(372,846774597487591476),(374,123158725329017),(378,3800344566895902867503),(379,51177306242105847302383458256748224518),(381,1062975421309206734),(383,114859316629765052390809620),(384,12282306612),(385,12282175540),(386,1135044006570106920),(392,103365100068916),(393,1135013217291935796),(394,12953264180),(395,114859316620756205881958445),(396,11342651444),(397,77380661366797576711749703),(398,138548733771828),(401,548888),(402,1040401339421261879),(403,864791195288797237),(404,1116998272919339061),(405,1116998272919207989),(406,1116992774421545013),(408,1116998271979683893),(409,46691668915620048241870534991835209748),(412,77380661434359820681314493),(413,1878068121399894035),(415,8301971688004395319432),(416,228706807980061),(417,4612122918172804685860),(418,12953395252),(419,940944446718709452740103675948),(420,1108009767241474203),(426,15089733919008555704326),(434,210015244214327),(438,38387859362265205253349407),(439,106115557081140),(440,7674777890300112478343),(441,8117436684477735870612),(442,842263300809064500),(443,140202430685341),(445,1135012671898484789),(446,633902378211832056412202328104),(447,139101174472756),(449,1139536614571647144),(451,103915459944500),(452,1153060607593127988),(453,139100905775156),(455,92369244979240),(456,9298023808194401632309),(457,69218751710764923104469088),(458,2535563674878206155837746635513881),(459,1441220604597764125),(462,14352044306644888551455),(477,56631359144009),(480,103373488231170263176806425),(481,14020390255875379257397),(482,106115691282591),(483,140200686117036),(484,106115691372716),(487,37782658542159797596684305),(491,140200551833772),(492,292766964819312671),(494,981900731069595794),(497,68725987041340),(498,1148557008301580481),(501,77077323026172059369865375),(502,114859759342613973703311405),(506,1148554808070226079),(507,32946918298147842523758608),(508,315287712205078583),(512,138546787024920),(514,80273342496835),(515,5172559206024668032593786094993436),(517,1491011),(518,108311694327940),(519,109411205955716),(520,116008275722372),(521,124804368744580),(522,125354594213991),(524,127008962617545),(527,1031448572971753524),(531,1026932878649892996),(537,14026547270),(539,274854729019115365490221441030),(544,74357461333499325846044805),(545,126457663250566),(548,140203236270263),(550,9335160511064878538899),(551,940931155286215545140632002605),(554,1035953265466482729),(556,126459138613289),(557,140201625657503),(558,62871780477338521422676100),(562,11363757335096324431892),(564,15053020595190753755202),(566,112709740839044),(568,7674624745370176069774),(569,113809252466820),(570,1153060608197296316),(571,15238051006225121263671),(572,120406322233476),(573,77077544427643237276508332),(574,125357748330537),(577,307041169708493862060008423452),(578,8458527445005698071776068515569700),(581,126035128867268016761905172),(582,9150589484786903531640),(583,125909249695949),(584,103915527053364),(586,567043036587551853609265463349),(587,127008962584749),(588,138554371768461),(589,7139715221655244070559828821950492),(597,139100905914420),(598,2576175538225075449395465035399212),(600,1026906485067948060),(603,982999349021063507869763346457),(604,11363649245956488470569),(607,15089999660526313381934),(616,77379554490089513927573649),(622,1148544913673625776),(625,140204712501300),(631,68725986828317),(632,7674552683927042113669),(633,1148557007965921332),(636,77077802659532372716552256),(649,479170744280076426255279550720858522984479),(653,15237452008780970213426),(654,1891581668658733082),(658,16710893592),(660,247727118979637268),(661,153936527040519),(670,307041169708493860410606764060),(671,1013431426019295304),(673,1026875694246166568),(676,1139540462795194525),(681,68010194789996373361197108),(682,1139534415682314385),(686,702645114753835061),(687,69219268309697920373457052),(688,8449559153043764707381),(696,8523276319),(697,139653010940062),(698,130857387475110),(699,22951829511),(701,9408947487359112798260),(704,207261632897031),(708,9408636702147627589684),(709,4685909887870908629023),(710,10331208121054227308569),(712,8117513258868224868404),(717,15436906723),(719,207266331238429),(722,4612172442925433061431),(723,68727597703197),(727,3813849425608767342576058227803715171034218500),(730,572025876515315765),(736,170427993727014),(737,139653010940109),(740,9445881507354093674656),(742,140203236368577),(743,16711606324),(756,227056332455986),(758,12130544221903226470881691335905116169),(759,140754468184116),(760,139104932888744),(761,15237582629114357489719),(766,1648378493358686254),(772,9445881510652964102334),(774,1117002666804568165),(775,9408979010358151995444),(776,9408623198495705374772),(778,1720444884832018511),(780,9445804942310728138925),(788,8523296565550492745781),(789,9445881522749001294014),(790,136902620020800),(791,4686035998008135917599),(794,562985691240636447),(799,8449595189539579863187),(806,3568500365629460897859111363821633588982595588),(811,292764214429294599),(818,119996218070693340011184132),(824,9408979012007419437108),(825,14021110831815758454861),(829,1148557008703840308),(832,1139494275453984792),(833,633901773380099974109601497140),(838,114859316620756203868667949),(846,53332488470583),(848,140204712976574),(854,6510305309),(855,56627600498695),(857,1035927981128622134),(858,2801683),(859,119996218070693340279676946),(862,564567156213756608542091223092),(865,7416460400330923974791),(867,9408879935012090527912),(873,77380587498737247328641172),(874,37783433354930146722947097),(878,76472675441731484377055377),(879,1153060607593136180),(881,130302598029444),(884,8449626707038175264821),(886,15237582618116758192132),(891,5756068781163868618805),(894,14648255065733676212261),(895,4611965271844411645977),(896,14499438108649850052614),(897,1787965337157812228),(898,851272699623800885),(899,5111711971772144704848539717632053),(900,1823994134176776196),(901,1842008532686258180),(902,125909249400884),(903,15385147558008749203476),(904,4685936905620382212137),(905,3449175),(906,3547445),(907,812155164439587352626661474312),(908,51177306242105847302383458256748167174),(910,3318031),(911,3481873),(912,3547409),(914,69827109068855),(915,9408708775685859303581),(916,421967749281309754024528143833368843452437),(917,1148524020469325969),(920,3449113),(922,3514649),(923,3547417),(926,3318043),(927,4685909879624235917343),(928,1134989028707237940),(929,127008962355252),(930,3514655),(931,3547423),(933,3219749),(934,3252517),(935,4685720721840870203412),(936,3350821),(938,3252519),(939,633899657833711630902858481830),(940,5172559195142638352926123196817460),(941,589386673867345363569313690212121238994953),(942,3481897),(943,21103644608692004141345673642869235737),(944,1769972931565568044),(945,269902968640626434001976442908),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(952,1176501089039917271056484411686916),(953,11252991316006586122306),(955,270245118056013844),(956,563003285305827357),(957,3383347),(958,1008928926910234782),(959,1946361875),(961,1022613432602728661173228470337),(962,13909408032111985074196),(964,3547447),(965,9445746397714998091933),(967,7139670653093488380752792299552772),(968,1126021967331451037),(969,900803496478826520),(970,292768064330965021),(976,3547457),(977,123625283092458096472244228),(978,227064654323767),(979,1035937875659530264),(980,1062975419295539252),(982,5866771763054439981108),(983,3481929),(984,9076870067985174872264),(985,14942340130748496445506),(986,14610298737421724516418),(987,15237560094622271291418),(988,118780872779649556926545964),(989,1002834798520928812165306195989),(990,262470492148165809933201719312),(991,80273342496875),(993,139654687866952),(995,1010191112170163810792387452994),(997,3514711),(1000,1026900988382969956),(1001,1711436585125773363),(1002,15385147560757058314260),(1003,900800198816596040),(1005,864771401797632064),(1008,436899746758729748),(1009,520008283728186838159442624001553405067292),(1010,1134987379439861884),(1012,3416421),(1013,3449189),(1014,3481959),(1015,32947139744644019507281964),(1017,572025880273846364),(1020,1143994578694602878),(1021,138555176222792),(1022,4612231007312170688532),(1023,819735405523927094),(1024,1860053722890649650),(1025,1035908187637710950),(1026,684627416702812184),(1027,1008886589873487968),(1030,3121529),(1031,69219046903725342667604021),(1034,3556974611),(1035,51177427936563469212387987541813526534),(1037,6510215238),(1038,1117012568181407864),(1042,1139547610896007344),(1048,69293717358578410461377033037666492452),(1049,725163654659670032),(1050,6198831172421740118044),(1052,9408879932815751700639),(1053,9335083948771836018892),(1059,14161658060),(1065,126459139006505),(1067,27717328951),(1070,1148556458747240655),(1071,9408875428115404546150),(1082,86871686840350),(1087,9445872513349582553256),(1098,9150490359409638965264),(1104,711649014467035166),(1113,762647537465770515498914979876),(1114,623989487800123290906336002184),(1115,74960817064825511073480744),(1118,9445746397716004708497),(1120,9408866404422468894877),(1121,262463237744553761983627837444),(1122,126457260343417),(1124,11363649242107861958661),(1125,9408979015306290380975),(1126,9408852909568585605265),(1132,1153052361860325581),(1138,1720444885033148487),(1145,1153061709319733421),(1151,17614096561584327188257083269163991089),(1156,153936527040529),(1157,1396185707164639263),(1163,14094852773214035787855),(1168,563016478237376565),(1179,8375677594009993519254),(1183,1148544913941995689),(1185,218276009943044),(1187,1396151622304178207),(1189,1116972980930379896),(1191,1144039663100477561),(1193,1026930678418055222),(1198,122406174390860263425384454),(1211,436899745752383536),(1216,14020088513049668362285),(1221,118479379190005248588890142),(1223,1711436585125765173),(1225,119860794826885),(1229,1441187618913443871),(1230,188023401234505),(1231,188023401234511),(1232,626473226892776309469433274421),(1233,18858385500),(1234,210015244755006),(1235,1720444885032951839),(1236,14094960859603549184078),(1238,4697825300),(1239,4697825288),(1240,1139532766213562525),(1241,3383639),(1242,3383607),(1244,279253417023709204),(1245,3416445),(1246,4612172460519632535612),(1247,563017030879158364),(1248,563017030409396301),(1249,315287711735259167),(1250,130857387319462),(1251,544759509646406076895413289100),(1252,9408979010358151995549),(1253,35737684910105),(1254,194072325636151),(1255,188574767497271),(1257,2801715),(1258,170428463505461),(1259,1148557007093473463),(1260,3383679),(1263,11363757328498918924313),(1264,3800358077694650589209),(1265,84120693112872),(1266,1148557009912430812),(1267,8375646055617254277252),(1269,77378373754329416970010781),(1271,136902083149888),(1272,105561169920064),(1273,10268639304),(1275,8053653528),(1277,77077544396099340535857192),(1278,1148557007965921468),(1279,9150310206077084893214),(1280,4612235513111626752041),(1281,140203236532443),(1282,292766964819337247),(1284,125357815267352),(1286,274854729019115366590001463342),(1287,92369245175848),(1288,140204712886460),(1290,6510313542),(1291,572024230268117084),(1292,9445881510652762488991),(1293,123155570753608),(1296,1153061706232357023),(1297,105563384512576),(1298,864775245390069800),(1299,35187996295192),(1300,1585320400047890441),(1301,3514721),(1302,2892097),(1304,121509860581509),(1305,1400648624526098452),(1306,65974992961560),(1307,210029673177198),(1309,22952075271),(1310,1711436585125773371),(1311,100065826373686),(1312,139103590686889),(1315,1026943868463800416),(1316,3800322047248498556969),(1317,57429843203460139597349006),(1320,1153060608197492924),(1322,262470492037476332793191841836),(1323,1148557008570138820),(1324,9408965499556988379308),(1325,144294679032498808326202026118998497763334),(1327,27716804663),(1328,1002816059322052934992117514246),(1330,27716411430),(1331,544965795038658580),(1332,2398324453952106733576),(1333,1026926275069550656),(1334,9445881522749001416894),(1336,84116263829544),(1337,69825901109303),(1338,3416373),(1342,3449209),(1343,66524816048176),(1344,210015244476478),(1346,9335052421375286984858),(1347,571995639274446879),(1349,210029673177150),(1350,292768064666525749),(1354,14020097521897922011165),(1356,136892821962776),(1357,1008906932113580128),(1358,227056063799337),(1359,571992890830938150),(1360,4612235510912603635741),(1362,628941247145531512119742349454),(1363,125909249630372),(1364,1697891148070354969),(1366,32988905840665),(1367,227053513662495),(1369,15238051006225121288247),(1370,9445881522749001416924),(1372,4686022490505305563183),(1373,69827377479735),(1374,22951804947),(1375,138003474841748),(1377,193522435891291),(1378,1585335794821341257),(1379,563017030140919868),(1380,1387141674270367780),(1381,7139717697535322551235190590914604),(1383,1396149973036736550),(1384,139100905914525),(1385,572024229395660862),(1386,9224480046622017282231),(1387,2810167),(1388,1711437685778513980),(1389,14093884496544365289527),(1390,436899745752399932),(1391,53332488634438),(1392,9445602257235134111805),(1395,140753461969069),(1396,1148557009912193183),(1401,140204578291884),(1403,193528073035868),(1406,38486598393894),(1407,136901412061238),(1408,1153052360383717552),(1409,1540401501561085990),(1410,8117414155484147056661),(1411,436899743067701256),(1412,4095636594410358423596),(1413,40136872370201),(1414,125909249327237),(1416,22951977030),(1417,9445868003702573760684),(1418,77077212197062438848536726),(1419,153934379556881),(1420,115457101795687043277791276),(1423,13909408048607880814645),(1424,1008916275814727721),(1425,9224480046622017282195),(1427,1445724207111176252),(1428,141303955308668),(1429,22951804979),(1430,8080394567646874599564),(1434,227057674494007),(1436,756683907134595081),(1439,279253416017076232),(1440,77078245480485829578571935),(1441,563017030140600349),(1443,9224227824150620070042),(1444,1396151622304055327),(1445,9445881522749001547966),(1448,30527332525343722908581896),(1449,9445746396065931976861),(1451,69827377504311),(1453,153936527171609),(1455,8191075032088595030158),(1456,8117414157133750182035),(1457,62870636653085369849487502),(1458,1157563659410440256),(1459,1441187618913329161),(1462,626467483461876802519519363217),(1465,1108012517295775942),(1467,68725987041350),(1469,100615985537171),(1470,9408947493956987871391),(1471,314470321470415540720478142508),(1472,1585320401323008073),(1474,1441187618913329169),(1475,22952239174),(1476,103907405799444),(1478,140753461944496),(1479,22952075337),(1481,62870636662092569238446216),(1485,900799093062967305),(1486,106115557081245),(1495,1035937873578754089),(1496,126457259958313),(1497,1153060609606852796),(1498,139103590424753),(1502,67102135271649454511538321),(1504,4685968426419525902353),(1506,8301827554674377588872),(1507,572025877656248351),(1510,125909249663177),(1512,1153047412447191216),(1513,1720444885033402430),(1514,1720444885033033759),(1515,66524816064560),(1516,9297978754048064987190),(1518,1130533264211607716),(1521,7379517371482253041727),(1523,1135032463845720185),(1524,4612230989720118878237),(1526,15089914069593136472110),(1527,1148544913941913769),(1528,1153060608666992797),(1534,572025878663102526),(1537,74356280566225577106915463),(1538,193520556793885),(1539,725166955476254736),(1540,13023761630398553096200),(1543,562980193548083225),(1544,1135033558257049641),(1545,62871559003799854209179781),(1546,9408708775685859311775),(1547,210015244214303),(1548,3137817),(1550,22952075303),(1551,170427993604115),(1552,1135033563357347961),(1553,208915598762076),(1554,1711436584052031547),(1555,5030552625516973389041000359534712),(1556,115464222261428487545389103),(1558,1144039659946360953),(1559,299612319550725181515109826585),(1560,11363757329598631878681),(1561,139102986444974),(1562,1135033565236396153),(1563,1711436584052072507),(1564,32988905807892),(1565,8120377364),(1566,1148544912532709552),(1567,139101174227101),(1568,19949674348097532512665625),(1569,9334957830937624436881),(1571,25636626539),(1572,3578961118363983749137),(1575,9150485859658302169097),(1577,14094897809210108289103),(1578,1441221708136063035),(1581,1441220604597854239),(1582,1148557009912447198),(1583,1148555359436914878),(1586,1040457422635385037),(1588,2150158270771006118245676664365097),(1589,270246217768968212),(1590,140204712624301),(1591,9445746397714998100125),(1592,7637744768021773295756),(1593,269902968788186869195566759980),(1594,436899745752342559),(1595,23689633800),(1596,140203236565158),(1597,14905446628855839596585),(1598,127008761110703),(1600,572024227247931452),(1602,9408947493957323702462),(1603,9150287690829337731133),(1604,130855843766437),(1605,4686022469615054446621),(1606,63473212927219888730776961222961381420),(1608,1117002666804551721),(1609,136902620217416),(1611,9335115471767049961629),(1612,1148553159809441964),(1613,1139547059999326328),(1614,140203236565127),(1615,1117019159478968361),(1616,9445602264933595340945),(1617,11363757328498919055401),(1618,127002116825143),(1619,17614339905927684190041041413173665798),(1620,210019539738707),(1621,1117012568382709880),(1623,14093884495994609451063),(1624,43435608449032),(1625,1148557009912078527),(1626,136352864862305),(1629,572025878663102524),(1634,77380661402830224773333190),(1635,154485544902694),(1636,66522131365896),(1637,11363649245956354228265),(1638,292764214429392915),(1639,23624130657),(1640,77078245480464937515466886),(1641,1585320401323008017),(1642,193522435891229),(1643,12953534641),(1644,154485075099686),(1645,436893145997934600),(1648,292768064666525746),(1650,4612122903329531944989),(1651,4612122903329061986333),(1653,1035953271506206761),(1654,69823350890544),(1655,28790497372),(1656,93702598165046504173404166),(1657,210015244755054),(1658,66498484090639526938181777),(1659,9445881521099733713071),(1660,17114833101),(1662,9445881521099733590175),(1663,1860180168674123855),(1664,125357748715641),(1666,1010196854899879905402200621122),(1667,123323420671528301392150594),(1668,1035937877672796214),(1669,11437445232199360462895),(1670,421967749342159459622661963987299036446724),(1671,8120967260),(1672,126459139391609),(1673,1148547662855405744),(1674,1441187618913361937),(1675,1026930679089143872),(1677,14020088513050138124341),(1679,124809335308436),(1681,193520556646417),(1682,23623114829),(1683,126458804101254),(1685,6198822165229935296552),(1686,1139548160517742812),(1687,1153060609606852828),(1688,69823350890549),(1690,140203236270257),(1693,2801787),(1694,6510313554),(1696,572025878662783005),(1698,591804859687790478531419766951),(1699,11363464594523139940357),(1700,846783026726185151529126215684),(1702,68725987049532),(1703,62870636653085369849487496),(1704,120960977502356),(1706,129757876101284),(1707,227064654643327),(1708,129757876101316),(1710,140204712665245),(1712,2576128490155799620174094440783916),(1713,1148557009912316094),(1715,8389402715),(1716,572025880273862718),(1717,8120844358),(1718,991299),(1719,18791702553),(1720,4685909879623765975069),(1721,66524614680629),(1723,153935184896025),(1725,1387141674270367764),(1727,4612230989720119058468),(1728,1153061707238989983),(1729,27717591122),(1730,3375225),(1731,2031683),(1734,1139548709937578153),(1735,1108012517094449353),(1736,12483698833),(1737,125352446287913),(1738,1153061709118496990),(1739,1441220604597878837),(1741,2801731),(1743,1153061707440578750),(1744,8120377352),(1746,15237582618115550019588),(1747,136905774579814),(1749,1153061706232479903),(1750,1139548160517439645),(1751,1117016410699898921),(1752,210015244754991),(1754,127008962584740),(1755,1148557009710604447),(1756,9445746397715199426717),(1757,1008926177124515936),(1758,1441187619047546897),(1759,139648245416008),(1762,139103590695076),(1765,4612230989719984816164),(1766,572025880273494071),(1769,9408852908469007302810),(1770,1153061706366836926),(1771,1396185707835744306),(1772,1396185707835744309),(1773,8412372896833289904169),(1775,7563957791726800871560),(1776,21103705478202829551900480125868154935),(1777,1153061706232570032),(1779,140204712960188),(1780,22951878729),(1781,1040457421293019302),(1782,12840474159157208514588),(1783,292764215905853465),(1785,1139536614907412668),(1786,140204712960220),(1787,270246217769000985),(1789,1117016417478754424),(1791,188037292548134),(1793,1117002666804568105),(1796,140203236311206),(1797,123323420585954960200024130),(1798,1540400400908451860),(1800,562985691710414901),(1803,1117018059967356969),(1804,981897982155882520),(1805,27716468791),(1806,9445872513898734149806),(1807,14020088513049064284205),(1808,15385147558008279416877),(1810,12027736547755672788998),(1813,69827109068831),(1815,563017030140698653),(1817,1031448572972048517),(1818,1540401500554076167),(1819,1261030437329993745),(1820,139103724937380),(1821,22952960070),(1822,1144050652847464479),(1825,252559716987521837668862312452),(1830,77078319199902630703136940),(1832,74357461319985228361810054),(1833,32040334654432609967423492),(1834,1031445275041407124),(1835,96723437632118461076832287),(1836,15385147558008749203492),(1839,93701159728911094554992664),(1841,4685720721840870236185),(1843,9408965508355497320620),(1845,1022421581635739802),(1846,53171655395067583412431608611286155295),(1847,262474118076930293647676858374),(1848,11363487112520337170452),(1849,1144024264971444265),(1850,103911969529904),(1851,1144039658134233161),(1852,1040401341031628855),(1853,279253417023741977),(1854,74357719596934551949320338),(1855,11437445230550093045801),(1858,1026930676404789272),(1859,1711437685778645084),(1860,2801863),(1861,314468809206178739378416984084),(1862,1711437685778645052),(1863,227053849264183),(1864,207262639964215),(1865,3456759802610970293228846919682433648594984981),(1866,69826370871351),(1867,11807303351597028188180),(1868,14905541226988472623148),(1869,6510207049),(1870,1387177408666705956),(1871,1040401341031653431),(1872,125909249663172),(1873,207266465685566),(1876,2213847999418284015624),(1877,1585335794821341201),(1880,1143983582638546985),(1881,29139474259987),(1883,4686036011199792324653),(1884,59847953106111429574983815),(1885,210015244230715),(1886,140203236565190),(1887,9408663734191759081622),(1889,139103590449316),(1890,14610298723676822274079),(1891,37781330178397317089099784),(1892,1031445274705821844),(1894,1153061709118496958),(1895,9445881521098123124919),(1897,3800358072196891090951),(1898,11806335077677747380245),(1899,1148544913942102216),(1900,30239120105492),(1902,14905446628856175190060),(1903,140203236540614),(1904,9194905625),(1906,1135026966690889852),(1907,1035947774888738918),(1908,11363757328497979400217),(1909,125909249401001),(1910,125907236135081),(1911,981897982156013608),(1912,77380661420849020724936863),(1913,153933305749511),(1914,140200551743647),(1915,14020088505352482988085),(1918,11806208975238779478053),(1919,14905446628856040955950),(1920,66524480446500),(1926,105015642783903),(1927,77380661420849021262028934),(1928,1711555883278630972),(1931,1148539963723669676),(1933,633891194098460600404196442136),(1934,11363649248705133297709),(1935,1148555359436914881),(1936,8264965591174996852832),(1937,1031445274437066899),(1938,1441220604597739537),(1942,125908712800453),(1944,1153060608197492932),(1945,2454434025279855001543575337312281),(1946,69219120722229034256801932),(1947,135804451586196),(1948,9150409306713055330424),(1949,77380661434362018496241847),(1950,1824030971037630470),(1951,193520556695625),(1952,9150301217023463555192),(1953,1108012517094187174),(1954,9150598493085333971064),(1955,9335065932173363380383),(1956,1148557009710989532),(1957,9408956492908697215096),(1958,1139548160047980764),(1959,716156463525953590),(1961,56631359045711),(1962,9482747976646218530880),(1963,14093884496541143916583),(1964,9150657026134043983974),(1965,9408956501705730130040),(1967,125907840344228),(1968,9408956494009484279928),(1970,66524816007199),(1971,292764214429425684),(1973,135805055565988),(1975,20736843796),(1976,9297983259302731743356),(1977,6913040408),(1978,51510140682738183577860897397419638814),(1979,74959046177398833338679416),(1980,8322490435),(1981,172881056005580874663032708443925809012742),(1982,2801755),(1983,188023401160755),(1984,139105067114660),(1985,103374595022287392515481631),(1986,8523220015354763010198),(1987,8781690544688220807176),(1989,1153060609606402205),(1990,9408979025200753795217),(1992,9408970011955728621740),(1993,113263121064079),(1995,1387212592636002324),(1996,1153061706232332447),(1997,3579082721600297181204),(1999,127007486189734),(2000,125354594213929),(2001,572025876515356703),(2003,1139547607807819828),(2004,1153048512093036720),(2005,1117018059967111209),(2006,837764099362381959),(2007,563016478237302832),(2009,1026943868463743017),(2010,92367299223592),(2011,77077101530108245583274134),(2012,1026904286044692504),(2015,1144039658134380585),(2016,1135033558256656425),(2017,9150454360302924267574),(2020,122113314174702019078856733),(2021,1585320400316342301),(2022,1135033563357347881),(2023,1135032458745274409),(2024,14094852773212559302695),(2027,154489907322959),(2028,628941247145531512119742283911),(2029,8117450179332826775684),(2031,9445881518898898518175),(2032,8781690615065086386311),(2034,7674633752569565028488),(2035,5679327248739455240542899692257284),(2036,41210530509533317509903960959219826808),(2039,1148557005885464733),(2040,1153051260939264175),(2041,140204712976577),(2045,1540401500554412039),(2048,13354868744),(2050,572025876515250217),(2051,512560070679870683213390626860),(2052,9408843892472384053320),(2055,176480139878479),(2056,153934379556871),(2058,1441221704109490231),(2063,1153060607593136285),(2067,1139540463332327612),(2073,10331113540514049720345),(2077,5192910944804508034723052925460600),(2080,12618969216237137240071),(2082,1035951067718484009),(2083,1035951070872805472),(2084,1035920283473485848),(2085,1026913084218744856),(2089,1026920778719215657),(2098,1035953273654157408),(2103,1035953268822319128),(2106,124809201172684),(2109,123158792175712),(2113,9150233644879728287753),(2115,30528070408622419048865812),(2116,945892580172179107348673470508),(2117,1677885459),(2119,122113314269300151913250860),(2121,136900472733736),(2124,1139532215585407016),(2125,8523301086194899755143),(2129,53331682861076),(2132,136354542321736),(2133,136352931709024),(2134,139103053660188),(2136,28791513185),(2143,2251609936497299083896645445173292),(2148,512564606734553706001419346056),(2152,4899151879),(2159,1026935627428962436),(2160,127004734120057),(2161,1026944422313402422),(2165,1387141674538803220),(2168,36573769426860688531464212),(2169,123707944009792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c544dd883109f1 0x188433f88131016 0x3fc015896f0492 0x13e61c981b70a0e) (w 0x17d43228613146d 0x3cc72a852f0fe6 0x3ba44928885055a 0x26ec41889b313b2)) (q (w 0x204c40588090e2a 0xac4b789710cfe 0x143c283886301fe 0x9241b88473036e) (w 0x13e41c981cf0836 0xab43738bd089f3 0x202c38a84848c17 0x12161ae867f1026))) (q (q (w 0x1a664d989d9146d 0x25c4309867f1012 0x2494156860b0c8a 0x13e46dd8601090a) (w 0x14407f8393036e 0x141c015896f0492 0x38cc40781cc80a3 0x199c2758aa7179a)) (q (w 0x363c823405180a2 0x13b42758bcd07ba 0x141c028865d0cce 0xe4e21c904481ff) (w 0x180c0ec802508be 0x14446e82490836 0x356482344398a0e 0x141c028841b0872)))) (q (q (q (w 0x237420c90448873 0x411a27cc50700a2 0x25c2305c50700a2 0x147c29087f31e3e) (w 0x7640168e550a5e 0x182c6ac84970bea 0x249421c84f91b76 0x25bc20d81b7090a)) (q (w 0x3fc28380510056 0x3f7c3188b4081ff 0x3fc6da90448873 0x3fe283805111ba) (w 0x117c021804105f9 0x2df4055823e8083 0x10e310856d0976 0x198434b8bcd1b75))) (q (q (w 0x13e60278c02890b 0x106c1c98ee108bd 0x218c02888dd0492 0x19b21c9c50f0a0e) (w 0x107c423840f058a 0x166420c8c9d1d7a 0x141c1c98485208e 0x16c21c9c0ff00a2)) (q (w 0x411a242c60303a6 0x141c02883930cea 0x17d42c687f28727 0x106c32d865d0b52) (w 0x25c433f88130e6e 0x218c015896f0726 0x3d0a290c50f0a0e 0x3d411f880703fe))))) (q (q (q (q (w 0x14bc0b48e550d36 0x17d46dd88470fe6 0x10646ac8d8f083e 0x148482385991b6a) (w 0x3fc242839312e2 0x106c015896f00a2 0x16f450640518a0e 0x14146238a3711ca)) (q (w 0x14c44d989d914ca 0x1fcc40483b50a6a 0xbac205867f1576 0x261207fc0510bea) (w 0x29942828a370b7a 0x20244d989d90f4a 0x3fe2ff80ff0cfe 0x29942828fd11b49))) (q (q (w 0x39c0b4c9d91366 0x824015886f03ff 0x82a1c9c67f1012 0x219c27386150ce6) (w 0x269c611880103fe 0x14bc1c986871d6e 0x27645158e5505a6 0x204406d87151376)) (q (w 0x299c409880b1012 0x8243d482b70cfe 0x144175840b0a1e 0x16a42ca86671ab2) (w 0x106c07f85b1036e 0x28dc0f384368417 0x28ac33985051efa 0x26ec4d989d914ca)))) (q (q (q (w 0x19fc40588091022 0x17644bf89850d0e 0x238453988d483cf 0xac22281e702ea) (w 0x106c07f8d590416 0x3a2422f40ff80a2 0x79e40489b300aa 0x3bd477886310dad)) (q (w 0x82e47588970366 0x412433f81e71b41 0x79e124850f0836 0x19fc63c88571011) (w 0x3fc0f38db50052 0x190425a883a83cf 0x33e452b86db1bea 0xe4e283841b0bfe))) (q (q (w 0x214220cc65b1909 0x16dc49444379b42 0x26cc5578a650a0a 0x15421b85219b0a) (w 0x15b469386e708be 0x196c28784190d9e 0x79c1b885990cc2 0x1636310841b0492)) (q (w 0x79c77683c70a41 0x143c02a84370836 0x106c0f38eed1dea 0x88431e8f0e886f) (w 0x16340be843708be 0x79c175824906e2 0x16c42cc86610cb6 0x14bc68f417d8836)))))) (q (q (q (q (q (w 0x47434e837181b6 0x117c03a8478886f 0x141468f84290202 0x213c4d985470c7e) (w 0x21bc33f85a71012 0x79c124850f0836 0x148602886670056 0x148468783711875)) (q (w 0x3d7c0be90750836 0x42c468f417d80a2 0x299c33f80db1022 0x1440be81b7039a) (w 0x1a8a0bec1e70836 0xa42d885f51a76 0x26cc40589bb0836 0x3fc4cc867f1012))) (q (q (w 0xd9c3ad43718056 0x40c08f8d7b131e 0x14e468f889301b6 0x1c544dd83710a5e) (w 0x17d4409880b0e6e 0x261c43885b10cfe 0x5f401489991322 0x143c20d859d0b32)) (q (w 0x79c10480ff00a2 0x13ac407417d8056 0x28ac6678e5486e3 0x19fc533881101b6) (w 0x7341b881b700a2 0x2f340f38e33154e 0xdec5a3417d82fa 0x147c2918f1714b2)))) (q (q (q (w 0x79e1eb86970a8e 0x1a1c50b822d137d 0x14bc687805086f7 0x148e37383308a43) (w 0x28ac0818cd510f5 0xac48d867f1022 0x7346c786b28b1b 0x2a9c5e6865d108e)) (q (w 0x106c2c68d1f1caa 0x1636028817d0a42 0x9422f84291c75 0x39545538bcd06e2) (w 0x1484124841b1a3e 0x163433f88091366 0x163406d8c3a8b1b 0x5f60be850f10b2))) (q (q (w 0x57c21d8307080d 0x44c0678188880f 0x110c2078d270966 0x33e1ef8bef080e) (w 0x349c2598c0716bd 0x13e483a8e37081e 0x198433484390416 0x7646da8aa70b62)) (q (w 0x204c06b8737019e 0x14420d82790cfe 0x1afc27a80db0a42 0x5f41ef815f0cee) (w 0xac40cc90c8819f 0x10e4425833120ea 0x2a9c2d88e370cc2 0x143c20d81d911d2))))) (q (q (q (q (w 0x3dc41ef86770a1a 0x626124839302fa 0x2dec1bb845d1dc9 0x1cdc0c4803b1122) (w 0x5f420d867f1026 0x36c06782490726 0x116c00940cf88ae 0x2dec1bb885b100a)) (q (w 0x1ff433f884f01ae 0x143c20d80cf10de 0xe4c06d817d00a2 0xddc42740cf8492) (w 0x6264378e190ffa 0x106c22f80551991 0x19dc06780430312 0x36c124839302fa))) (q (q (w 0x2962021c50f00a2 0x1a5c2b5852d027a 0x24dc06689e6819f 0x10c5e68f5f092a) (w 0xf7c29082490836 0x188420c404382fa 0x117c00781899a4e 0x8c6da8f5f154e)) (q (w 0x33c021800b005a 0x13d429082490836 0x192a021c17d07be 0x180c2d8824f0a46) (w 0x1434287841b1dda 0x35c33f40cf8492 0x10e06780428417 0x117a020c4f90081)))) (q (q (q (w 0x7cc03a82850096 0x8fc0ec86230532 0x10433482c7154e 0xf5c33b82490836) (w 0xbf20f9c17d019e 0x87c10b845f01a2 0x19dc124841b03b2 0x45c0be80cf07ae)) (q (w 0x346287804303e6 0x33da0c4c1890885 0x86c19882050dce 0x19a417e818908be) (w 0x45c0688aa70cc2 0x1434287841b03e6 0xf5c02186770492 0x117a021c17d019e))) (q (q (w 0xb40118aa70312 0x92420d80430016 0x10e0be80cf07ae 0x33c021859908f5) (w 0x2012021c4f502fa 0x350442740cf9992 0x2cac16b40d190de 0x204c40487151366)) (q (w 0x34208bc4290cfe 0x45c22f80551992 0x36c124850f01e6 0x10c01485ff036e) (w 0x2a9c20d85a900a2 0x117c02a80ce81a3 0x92428780d1081e 0x2a9c016841b01b6))))))) (q (q (q (q (q (q (w 0x1d408b845e819f 0xb430181d9019e 0x106c55385a9036e 0x3832067c0db0492) (w 0x204c40487151366 0x3460db80db0cfe 0x1b1420983990081 0x202442789d901e6)) (q (w 0x196c06d867f0ffa 0x5f412486870cd2 0x344761886f019e 0x10c43880510836) (w 0x1ff442741178a1e 0x143c43781170202 0x34476180db00a2 0x12b467941178836))) (q (q (w 0x224c44487f305fe 0x204c38a8279131e 0x20244ec880b1376 0x28ec3c741898cfe) (w 0x26344c28891180a 0x110c55e849d0312 0x8c080845f0852 0x26cc06d800b0032)) (q (w 0x19fc4088a2b1012 0x349452d858283e7 0x28ac6028cc919fe 0x20244d986b51022) (w 0xe64545421b8cfe 0x224407984130082 0x26644c28a3b0436 0x196c06d8445131a)))) (q (q (q (w 0x20244ec89b30cd2 0x2694499421b8cfe 0x62210fc3990792 0x87c020841301e6) (w 0x27640f9821b01ae 0x361c08b867f1012 0x3b0c2d885f50c06 0x196c334859901a2)) (q (w 0x106c06d8043019e 0x5f402882490a1a 0x117c2148d6a8087 0x2f342728371004a) (w 0x10c68f8e55154e 0x10e29082490836 0x212c44881470ebd 0x21bc4c688e91262))) (q (q (w 0x271c3098d6904ee 0xfc04b81ad0976 0x117c014857300e6 0x361c1cc83d71e1a) (w 0x17fc20880410876 0x107c32e84ed108e 0xc0455385a9179a 0x143c68f8e551aa2)) (q (w 0x14412485070a1a 0xb2c20d84850a42 0xfe0be80430582 0x3c3402082e51ed5) (w 0xb0420d84850492 0x33e021803f02fa 0x266433b83d70081 0x24c406788af1c56))))) (q (q (q (q (w 0x106c24282490e82 0x5f402182c10596 0xb9c81340cf807e 0x106c2ff8ec30b52) (w 0x34601f80430a42 0x45e02182e5007d 0x28ac4d28cd51125 0x19fc404881113b2)) (q (w 0x104c020839907ae 0x33c08b8f6b154e 0x40c07a810501a2 0x10c24282c1007e) (w 0x106c124805102fa 0x1cdc38983c0807f 0x20bc41585190a6a 0x22b44d28bc70c5e))) (q (q (w 0xf24786899713e2 0x27dc020839907ae 0x141c4b68989088a 0x260c20d8f6b090a) (w 0x19a4286803f1b6a 0x1cb421b4043954e 0x265c77a88ad155e 0x265a028c39916ae)) (q (w 0x24bc1e380cf9576 0x141c4b6839900a2 0x143448c841b090a 0x146222803f13ee) (w 0x30c06381a30dc5 0xac4039845f0096 0x239c0f4814d1092 0x16c422289f7068a)))) (q (q (q (w 0x2c6da89830836 0x12e01f850d1232 0x22b450a85391881 0x4c22f84390852) (w 0x265c197845d00ea 0x14402589f116ae 0x4400580431232 0x252422289f70a1e)) (q (w 0x143401f850712da 0x106c2d88f5f1ed6 0x2082008caa70cc2 0xd34355804399de) (w 0x4fc4a583110097 0x12c17440c38cce 0x17d433480c3020a 0x25b4008813f0b62))) (q (q (w 0x106c283850d007e 0x239a008caa70cce 0x1f9c1a28737162e 0x265c5ab8583125e) (w 0x3dac48c80510d9e 0x18ec31984bd0cc2 0x11144fb88490b62 0x141c286803f12da)) (q (w 0x106c553801109be 0x19463b85828097 0xf5c367405193ee 0xc0402888e68187) (w 0x12f426f88490096 0x141c4b684450022 0x26fa008c50d007e 0x1cdc819404b8d0e)))))) (q (q (q (q (q (w 0x28543f3842900a3 0x3d629c80d18afe 0xf743e6843b00a1 0x13b45e685011296) (w 0x395468f8d5109ca 0x223c08180d10a5e 0x4420d81d701ea 0x11144fb850712da)) (q (w 0x3d62028c50d007e 0x2bda07ac1e303d2 0x212458b87370fce 0x734473805109be) (w 0x141c286896d0022 0x46222803f13ee 0x14e472a8103111d 0x132c42380110a5e))) (q (q (w 0xfc4b6805109aa 0x1aea008c5070a1a 0x12aa028ce5505ce 0xfba082c6b11fe2) (w 0x6e43b2839f1d76 0x2ecc0cb81d1096e 0x1f743d089d9020a 0xe4c4cb857f0fce)) (q (w 0x326c2ad84cb111e 0x199c47380510a5e 0x3b0c2d487a90cc2 0x106c00889950bfe) (w 0x25b44c4844513ee 0x46286803f0a0e 0x3945d98e71032d 0x15fc3f387151f2e)))) (q (q (q (w 0x6dc447866101ca 0x17fc761855b0b52 0x25b422289f70836 0x44286803f0a0e) (w 0x10c77b40518a5e 0x147c7ad40438bea 0xf1c3738c990d9e 0x4140258996820b)) (q (w 0x17d43018043125e 0x3d7c55385b10cc2 0x141c4b6841b1ed6 0xfc02889950a5e) (w 0x3cf2021c0110a1a 0x7644d98a3b1d66 0x1f741398b090ed2 0x285c1ab8367055a))) (q (q (w 0x32ec1bd857f15a6 0x1a1c0db89891292 0x12e40e849d1956 0x32ac025824f06f5) (w 0x2d0c44785470ab2 0x41629789970d0e 0x223c1cc86ff1231 0x12342a386d11d9e)) (q (w 0x378c32d86611956 0x180c12785a90c96 0x10c08286e70836 0x25b40088051132a) (w 0xfc22289f70a0e 0x303c48c41178a1a 0x26542a381e7111e 0x4fc65580d0827f))))) (q (q (q (q (w 0x27dc20d8105022e 0x44283896d088a 0xfc02889950a5e 0xd0a068c0430a1a) (w 0x6dc06889f106ba 0x14bc02889950086 0xfc283896d088a 0x211a021c0110a1a)) (q (w 0x106c72a8d1f179a 0x36c61c40518086 0xdc4719833081a3 0x34472a8d1f179a) (w 0x27dc021850f0836 0x27c4008835d0a1a 0x24da068c445007e 0x1c143c183ef0732))) (q (q (w 0x268401687991232 0x1dd453a8a730d76 0x260c4cb86611a3e 0x9a46fa85a91166) (w 0x27c406889950bfe 0x11144fb850f0836 0x10c008850d007e 0x1bc47984105836e)) (q (w 0xc1c2948918822f 0x2f441b88e5501b6 0x10c0db844513ee 0x73c008850d007e) (w 0x25a09fc105055a 0x4bc0ac8e6b179a 0x18dc7ec845e828f 0x51c11f80a7050a)))) (q (q (q (w 0x63c361821707fe 0x2aec2b88399115a 0x252c45b83071232 0x1a1c5a1888f1e46) (w 0xab409f86e7132e 0x25b41048eed039e 0x45c4ca80110a0e 0xfc20d8043020a)) (q (w 0x12f4851413f8a1a 0x5220a6c041028f 0xcb40a683cd07f6 0x269460c811c8293) (w 0x5361cc83cd132e 0x246415b8a331cfd 0x252a0a6c399029a 0x19a432d8f230292))) (q (q (w 0x76424b86030b52 0x4fc2b08e5501b6 0x41420d80430a1e 0x27dc283896d0022) (w 0x526286803f088a 0x81463582fd1231 0x223c2ae86f706d2 0x196c334814d0292)) (q (w 0x180c06d89830b52 0x76472a8233092e 0x6dc22289f70ac2 0x10c0828117132a) (w 0x239c008850f0836 0x52601f850d027e 0x1ed439b8eb30cc9 0x13fc29885350f9a)))))))) (q (q (q (q (q (q (q (w 0x349c64c89970096 0x132c6c7845f0852 0x13942758bcd093a 0x395468f80510cba) (w 0x6401681d5004a 0x4fc47381490016 0x6dc0828117132a 0x252422289f70836)) (q (w 0xfc283896d1312 0x2e02180110a1a 0x12f426f908319b5 0x5e448c8041004b) (w 0x3afc3118d448083 0x246437383c70d9e 0xda465d8c6b132e 0x3cc066888f0a72))) (q (q (w 0x1b9c787404b81b6 0x8c65d845f132e 0x1574083853906d2 0x5e47e14023911e) (w 0x8c080894b0082 0x239c06d89830096 0x25b422289f7004a 0x26546da8f6b0a0e)) (q (w 0x180c33486611d86 0x2a9c68f80db0b62 0x143c021841b0016 0xfc28688e70022) (w 0xd74199811c8047 0x27dc01189f1004b 0x25b44c48949088a 0x36d44c180110a0e)))) (q (q (q (w 0x143401f8ec3132a 0x2c5538d1f01b6 0x2652011c0430836 0x143401f8ec301a2) (w 0x8a020c41b0016 0x78c66c404b860e 0x40445b8221023a 0x31ac1b4888f1e46)) (q (w 0xab40258919056e 0x4422289f70082 0x143401f8ec3132a 0x2c5538d1f01b6) (w 0x8c10480430836 0x47480883548017 0x8e7be83c08023 0x10634886cb1e75))) (q (q (w 0xc1447382110cfd 0x15e4474853911ba 0x358c67c81b28087 0xf7c34f8fb511ce) (w 0x12c02190928097 0x14410a88e680a3 0x10c46e85691072 0x31bc1be404b8096)) (q (w 0x21dc0c885690dca 0x12e1ef86770096 0x146473850f1a01 0x202406a8ab311a5) (w 0xfc46240cd8cfe 0x4162d980d19a22 0xd341ae80cd0d79 0x41608288e11f6a))))) (q (q (q (q (w 0xfbc40589bb0449 0x45e33f88130f42 0x225a09fc2471e21 0x3b7462d88d30096) (w 0x45c475813f0ed2 0xfbc868826714c2 0x235c471839706c6 0x26ec40987370f42)) (q (w 0x20244d986b51016 0x20445158cd511ba 0x20da025cfb50cfe 0xb3c20141179212) (w 0x45c15881ab09c2 0x33cc4d286130732 0x12c46a80e10df2 0x204c39b8cd511ba))) (q (q (w 0x20244ec880b1376 0x3ed433f88111456 0x215466a8a0e8097 0x19fc4088a2b0096) (w 0x12e43b88db1f6a 0x12a09fc6e51b3d 0x13ec383404b8a0e 0x17d40c88d551ab2)) (q (w 0x2f5474680cd112e 0x276440589bb0056 0x23547da867f1012 0x3404068804b0a9e) (w 0x2b9c15940cd8a0e 0x129c09f88cd05be 0x3af476b861b095e 0x340406688eb0dca)))) (q (q (q (w 0x12c2a7850701a2 0x69459c8120819b 0x172476b80d08293 0x1cdc0a486bd0dca) (w 0x215446d867f1026 0x142c283804b0a9e 0x2354066835d069a 0x41447540d19f6a)) (q (w 0x5242a780cd01a2 0x204c39b88d50096 0x215428388db0cfe 0x328408b404b8a16) (w 0x1cdc73c86f90732 0x175c470867f1026 0x38428388db11a6 0xd3428588550096))) (q (q (w 0x56c1288808819b 0xb2c33f88130e6e 0x141c46d850b10aa 0x230a066c0cd0096) (w 0x10bc165836702b6 0xee41d884e90a0a 0x269c4d2850111a6 0x235c47180cd112e)) (q (w 0x141c46d850b10aa 0x27644d988130e6e 0x3847da867f1012 0x3df450640cd8096) (w 0x27640708cf301a3 0x3ed433f88091366 0x10b421588e311ae 0x3a3434386a70912)))))) (q (q (q (q (q (w 0x202c4dd80e1019a 0x236c0258fb50cfe 0x27640708db10a0e 0x12c7da867f1012) (w 0x19fc40489b30a0a 0x33624f85048097 0x28ac40489b30b06 0x12c46e867f1022)) (q (w 0x48401c870a820b 0x14c423485050036 0x238c35a857f1a4a 0x204c39b8fb511ae) (w 0x204451588091366 0x41402588dd0cfe 0x4160e982e88073 0x45e01c8a7110a9))) (q (q (w 0xb820a4c039040d 0x16243ac808d0ab2 0xe3a0a6c61106ee 0x21544088a2b1a46) (w 0x12c46e867f0072 0xa140f18dfe82b3 0x5341f086230142 0x20d40ac88370b12)) (q (w 0x215407e804310ee 0x204c3c489b30072 0x3ed46e688eb0056 0x20240a48aaf112e) (w 0x12c46e81170cfe 0x16240448c70822f 0x13047be87b28293 0xfbc75585831dba)))) (q (q (q (w 0x1674639414d86ba 0x14c446d8f3f00a2 0x8c461b8a3d0a1e 0x3ebc1f78267029a) (w 0x235c4718eab089e 0x204c38a87a10cfa 0x20244d9880b1376 0x237433f88111456)) (q (w 0xe442a815f0096 0x1afc07088d506ba 0x22a028cfb5022e 0x2d8a045c55909b6) (w 0x7c458a8ef51b22 0x28c26984f11a56 0x20dc0458eef0366 0x21540c5811700a2))) (q (q (w 0x14643b83770072 0x37a2045c5d71419 0x236c33f88091366 0xcdc584414d82ea) (w 0x14744ce8e1f0d4e 0x53404584e70a62 0x26cc53e88d711c6 0x19cc6d88cf3022e)) (q (w 0x28ac40589bb0d0e 0x19fc40489d91022 0x236c7da804b11ba 0x53647588d502ea) (w 0x2154471808b071d 0x204451586730072 0x26ec1ae8ad90a62 0x36c408b86871016))))) (q (q (q (q (w 0x19fc40489d919e6 0x235c7da804b11ba 0x23846aa8d008117 0x1c1c04586150a1e) (w 0x2b6468d852f0bea 0x1a1c0a683e706ba 0xac0c5805111d6 0x276440589bb1f6a)) (q (w 0x3e408b867f1012 0x14601c885510ee 0x1db452a84c10525 0xf8c62d839d04ce) (w 0x113c7d783ef1a4a 0x289a045c35d0b06 0x22c46a80e1134e 0x235c4718051112e))) (q (q (w 0x204c38a87a11f6a 0x20244ec880b1376 0x237433f88111456 0x10c08b80390096) (w 0xe602588dd0056 0x14c41238c550351 0x346c6148a7f0a6a 0x1e84343835d15b2)) (q (w 0x28ac40489d91026 0x33d2021c67f1022 0xe8c3ca404b8ab2 0x22e01c82d080a3) (w 0x317455a86212131 0x2374182866f0db2 0x38601c88e70116 0x29cc46989cb0b9d)))) (q (q (q (w 0xcc470851110aa 0xe4473800711aa 0x17c2003c0e111d6 0x1c43b855b10fe) (w 0x239c04588dd060a 0x237418286eb0072 0x1e01c88e70116 0x426425484b50c81)) (q (w 0x1bac00385ff10fe 0x239c2f8803911ce 0xc1484940078072 0x1e01c88e7000e) (w 0x21fa01cc34f21d5 0x1384150408b8dd6 0x45e47f8e6c81c3 0xfca054c0a900a5))) (q (q (w 0xac447414d8162 0xf944cb415981ca 0x26e461d89ff076e 0xf9c2bc81a702b2) (w 0x37542c941598a12 0x39ec4cb83990aca 0x3d1c45641759cc6 0x1bcc2a6888f02ea)) (q (w 0x13420acc1590a12 0xac0ac41758ace 0x15c461f88ac82b3 0x5646ae802b132e) (w 0x2e3c4af41598a12 0x1424015886c82f3 0x1a0acc50b02b2 0x14244af417d863e))))))) (q (q (q (q (q (q (w 0x3b9a0c4c5070056 0x6d20d4c81d0066 0x6a20d5c9830a16 0xe0c2ed85510a82) (w 0x6aa0d6ca41000e 0x6ae28489790ba6 0x5640c4802b035a 0xd146f9814282b3)) (q (w 0x15340ac837f0a0e 0x260c1c48d8c82b3 0x1ae401589790ba6 0x62637785090a9a) (w 0x14244568671132d 0xfbc4cd83a50a9a 0x22b47c18982835b 0x19c467c8f611196))) (q (q (w 0x6ce2a689b3136a 0x12ac0d98b35132d 0xd340d687970a12 0xac87981890056) (w 0x1ee20c4c1ab02b2 0x33c44ea87530742 0x622002c2b7000a 0x11140a141898056)) (q (w 0x178c00341898312 0x6b6285896c8357 0x50a0d9c3ad13a9 0x2b3a040c07f0102) (w 0xed44da89d91eae 0x1e4038894a83a3 0xfc83741d3800e 0x756433803f8f26)))) (q (q (q (w 0xc2c183904b10d9 0x7ce7b9886683cf 0x2c77581ab10c1 0x6ae019886d0b32) (w 0xc2c005879310d9 0xf240f381ab10ce 0xfe2d9803e8357 0x248406a83012095)) (q (w 0x6ac42d839903aa 0x7561d28ea28357 0x79e07380611d51 0x1a102c5dd12d9) (w 0x7340034211868a 0x856269881c839b 0x3f942c48d4f0c21 0x243c07f89548437))) (q (q (w 0x34d458040ff92e2 0x1b9c75e861b1dae 0x8160198204843f 0x1bfc76c8b051109) (w 0x218a112c02b12de 0x38240f18225063e 0x1e1c3e585050852 0x177c003834513aa)) (q (w 0x12641e6890f0732 0x190c2ce802b0446 0x1df4019896d0c36 0x1a5c78f852707a6) (w 0x34d43738fa91b76 0x81610289550b9a 0x8144b2893f0d8d 0x36ea102c3d1079a))))) (q (q (q (q (w 0x34d45c68c3d1baa 0x19d410286cf0d2e 0x3822102c6e70c36 0x14140f182238852) (w 0x78c581422594ca 0x91e2e285c70852 0xfcc1cf828d0ed5 0x9260dc8bed07de)) (q (w 0x93e37383c70805 0x3c609680f102ad 0x94611c81590ffd 0x32320cec19d07d5) (w 0x3522134cc531586 0x1b4a139cf7d0036 0x421c00342a18ab6 0xc8415a87d101ca))) (q (q (w 0x8dc3368475017a 0x1034209809b0cde 0x1f9437886910822 0xad6015894a8567) (w 0x1f946ae80170566 0xb3e01587e48567 0x1d3c0a183070ffd 0xa8452888a101b6)) (q (w 0x156c61f83850bde 0xacc3fc86f1081a 0xb3c40e809b088a 0x1f94236847308f2) (w 0x13f429783ba8543 0x26c0d48411081a 0x11cc23c82cf103a 0x1f94128880708da)))) (q (q (q (w 0x94408380bc84a3 0x464167881d0542 0x41e236847908e6 0xad2128c5dd0fad) (w 0x41c70c82a18a22 0x1f94236847908e6 0xa8615087e4820f 0x83c0a1855f0115)) (q (w 0x1bac2f785090a1a 0x11cc23c802b103a 0x17c2045c7e508da 0xde416641438dd2) (w 0x42b4348866f1422 0x29cc6f787f9002e 0x22c0a1830f0ffe 0x104c015881d0352))) (q (q (w 0x11e42398411081a 0x41c3ed87e508da 0x1a045c2a1100a 0x541ee41078642) (w 0x6a60198f548287 0xf0a062c6770189 0x66436142a18bd6 0xad637285c88567)) (q (w 0x3192166c4e1067d 0x3402642cf88d6 0x13626d80e8801b 0x3f82074c19b02e9) (w 0x19dc06141758c3e 0x66e2f287ee8187 0x53a168c5e71419 0xd74245414f874a)))))) (q (q (q (q (q (w 0x8604a802085c3 0x30a2056c3d50159 0x1b6c19c42e58d0e 0xb7633582dc85cf) (w 0x1a0a9c3ff02a5 0xa9400342a38546 0x71e0e38006854b 0x1a156c2ad000d)) (q (w 0xc1c00342ff861e 0xabe1578006860b 0x1a14cc299000d 0x1fc0034297852e) (w 0x20e041800680ff 0x1a042c085000d 0x1c4003407980f2 0x1d603a800680e3))) (q (q (w 0x1a0e5c1cb000d 0xc040034307861a 0x7d60fa80068603 0x1a0fdc1fb000d) (w 0x72400341f983f2 0x73e0e780068393 0x1a03ec07d000d 0x7dc0034217842e)) (q (w 0xc3618c800683ef 0x1a107c20f000d 0x82410140078442 0x77610481dc8407) (w 0xcba0ecc20903b1 0x82419842218412 0xc66104832c861f 0xca218fc209064d)))) (q (q (q (w 0x3ccc1f742098412 0x2c3eb432197ae 0xca60e685ac864f 0x16a42d6825b03b1) (w 0xcb60fc85ca84b7 0x372c33f8651163d 0xcc6288894a865f 0x1f4476f85d11005)) (q (w 0x103c20985150016 0xca43e843339296 0xcbc0be87da866f 0x16b42d481b70bea) (w 0xce60458413081a 0xce43e8850f04a1 0x178c19387d084a3 0x9ec10143278bbe))) (q (q (w 0x94619382508407 0x104c20685dd066d 0x94428787d7064e 0x9ee33c832c84a3) (w 0x376a128c2510661 0x103c2e2432d84b6 0xcc63fc84130c36 0xcde33f880d0085)) (q (w 0xce61ae87850cfd 0x252c1288c3b1009 0x10347ed433f8a12 0x423a19fc33f01b6) (w 0x17d45ee43459e4a 0x177476786a90fa2 0x3ba43ff8651036e 0x1c544dd8c3113be))))) (q (q (q (q (w 0x1fe433f88131016 0xda419c816d0fb6 0x163c2c3801701ca 0x252c19f852f0a9e) (w 0x103428385090fae 0x5e0458251100a 0xce600b8d0f100d 0x1cdc0bd8f3f04e5)) (q (w 0x28ac40489b31026 0x9ce29a867f1022 0x1efc12888050672 0x5c403808b080a) (w 0xcfe15687268673 0x41c12d85d30fa1 0x252c019809b1006 0x104c20687db0672))) (q (q (w 0x14d42fd89bc8673 0x1c242348edd0986 0x1f5c7698e9b0e16 0x359c07380df0a1a) (w 0x1ffc15b8ce118d6 0x20143df840505fe 0x201c19c835d04a2 0xcc401808b002e)) (q (w 0x10340198803065a 0x19d4198432d8826 0xcdc19987f88663 0x101419c832d1296) (w 0x5c403808b0f7e 0x22e107801784a2 0x22c2ed850d0fad 0x22e4a580331006)))) (q (q (q (w 0x22a128c3310ff1 0x103c13d432d994a 0x200c128832d0ffe 0x22c20983270ba2) (w 0x19cc25280d084a3 0x1a1c6d88cf30a0a 0x94612887d081a3 0x5c12883270651)) (q (w 0x946045840d0826 0x221c453800d1085 0xabc0d28bc4801b 0x2c7e7427b8112) (w 0xca62ef897a864f 0x56c721432d8016 0xb5a198c03d085a 0x76073811f003a))) (q (q (w 0xb5e15781f9000d 0xcce5f38deb1841 0x10f47048d571331 0xce66bb8890866f) (w 0x7e433f83371011 0xcde4bd8c350bbe 0xdc60fb82011821 0x1a19bc00b066d)) (q (w 0x24c21bdc2a50392 0xb1c27c83c91c56 0xdec7c2823f115e 0x13c02289991e86) (w 0x178c33c8c790b32 0x25845f38c210666 0x3552022c371066e 0x1664728404f8c06))))))))) (q (q (q (q (q (q (q (q (w 0x2f9c61083330cf2 0xc0219bc00b0667 0x347c2e341e183c2 0x2664448861b1462) (w 0x3e7c33c90e10076 0x143c4378371883a 0xce2016c1cb005a 0x22bc4098b7b0e6e)) (q (w 0x24c44cc8e2b0cfe 0x38242298c888673 0xc1419c437b8c36 0x21ba0e3c1c706f6) (w 0x9440f081c7060e 0x177c61a8333005a 0x3822016c33712f6 0x21bc128833908ae))) (q (q (w 0x21403e83050602 0x25ec2ef8333000e 0xb60168337186a 0xbf40698e750695) (w 0xc0419c83d715e6 0xab449882870cf2 0xa9414c823f058e 0x30ec06d837081a7)) (q (w 0x34c3f2830110de 0xccc016830710de 0xcdc4bd85df186a 0x34e34d852c805b) (w 0xb60fc80450059 0x1164c4803312fd 0x71e019851110cd 0x7861528299047d)))) (q (q (q (w 0xb1e30084210b61 0x299c49180471a11 0x347c06d867f01ae 0x6dc5d882fb039a) (w 0x258416382cf0c02 0x1084237846b0056 0x192a06bc5070a96 0x24a4199c2ad0df2)) (q (w 0xbec68f80db0416 0x18040e6802b1842 0x11ac26c82c7059e 0x141c2a5842108de) (w 0x35e06b85e30bae 0xb62105c46f059d 0x21b4497835d1ede 0x34b44ca833301b6))) (q (q (w 0x73417d86611a3e 0x13641638601036e 0x257c10589830bb6 0x1084237846b01ae) (w 0x1424283850b0a96 0x82e0808f3881af 0x194c28185bb0b81 0x8fc099825085b3)) (q (w 0x21ba099c1fd0402 0x7c0e242fb8056 0xd5c15c8e9d05aa 0x942199c74b0ec2) (w 0x2492079c10101e6 0x4241284337840a 0x174c4b34109821a 0xce62eb8a1a821b))))) (q (q (q (q (w 0xdc621e81fb0ae9 0xdee2cc81cf1619 0x22a137c26f1cdd 0x61c096812f1f5a) (w 0xce44b6408b8306 0x143c59041838a22 0x144454d896c8673 0x14442f1896c86fb)) (q (w 0x19fc0ea892502fa 0xac4b7837d121e 0x143c4aa851112da 0x8140c1896686fb) (w 0x262a0c1c37d12e2 0xd5c87542058ec2 0x259c63c89648707 0x2144aa85d70bba))) (q (q (w 0xc346bf81b7000e 0x14444b6802b12de 0x60c492837d12e2 0xc32042c307121e) (w 0x1e2404281e30b82 0xc1c487867f1026 0xc32042c51112da 0x249404282871f5e)) (q (w 0x25b4015896f0306 0x14444b683390a22 0x60e244819a810b 0xce61d4861717a5) (w 0x41942eb800b12a9 0x186c1b8437d92ce 0x30d40058c2086e3 0xe260fa8f42870b)))) (q (q (q (w 0x3e421c7c02f03b1 0xb7e30d82df15ce 0x22221c9c1a718dd 0xe764c288671862) (w 0x7921d8c1a713d5 0x3c12843b98366 0x133c007c0150026 0xab461e8b8d0027)) (q (w 0x13a00ac61b1406 0x4040b7404f8392 0x19a4333801705fa 0x9f405580a70cc2) (w 0xec430f81fd050a 0x2ae1e5867916f6 0xbac20583a30641 0x7143a687f08203))) (q (q (w 0x7266ef800e82df 0x146a13ec2a11319 0x5bc1a342fd8a32 0xc867ef800e82df) (w 0x3a1a3c6e5027e 0x40445443bb8146 0x66c170410192fe 0x71419743c18706)) (q (w 0x316c762819b0e9a 0x202c4dd8715089e 0xcbe33f88130f42 0x8c4345816f1d39) (w 0x3aac1e080e7065e 0x99c199876f0526 0x20445158a7f07de 0x202c4dd8715089e)))))) (q (q (q (q (q (w 0xd7433f88130f42 0x3edc0f8800e82df 0x1e8422741f18326 0x202c4dd88130e2a) (w 0x11946bf87890e52 0x99e33f88130e2a 0xcbe60f81e3000d 0x322199c08510c5)) (q (w 0xa8e0c6808d0546 0x1c8a1e0c6751989 0x7c0758d730092 0x3ae0df8005800a) (w 0xecc2bb86b51c85 0xf0e4d989d514ca 0xa0e3aa82830e05 0x28641e081e10c31))) (q (q (w 0x186c33a856916fa 0x299a1e0c6e51406 0x15ec11f420d841a 0xeb41d98764878f) (w 0xe1c08240b98172 0xe1e2b5800e820b 0x177c4b380d512c9 0x327410143ad8bb2)) (q (w 0xadc651420398f2 0xf3618a88648793 0x249a1e8c3571849 0xd8453f43cd879a) (w 0x43c0f843d5851a 0x52403b81c883e3 0x280c46c800e8293 0x17b20e4c61b0dca)))) (q (q (q (w 0x151400743dd80ce 0x554096801687c3 0x1564047807100f2 0x1a00bc2af1bbe) (w 0xa044b04007839a 0x4b6205890d1146 0x35fc2cf800508c9 0x204c38a878910b6)) (q (w 0x10641c48af2800b 0xf1a0aac61b18be 0x31e42cc874303ea 0xf1e2cf884e8503) (w 0x11f21f2c19f1bbd 0x3ee21f5cbb1059e 0x38221fdc8610016 0xeec063440583f2))) (q (q (w 0xabc063c18d1bbe 0x3a03fc07f0777 0x377c063840789a6 0x332c0cd40c7855e) (w 0x1c5474b44139946 0x63406344198f42 0x131c03f8848818f 0xeec424407f897a)) (q (w 0x4721ddccab112a 0x123c007441b998e 0x192c32186610c4a 0x10de2ed8982883f) (w 0x16a221cc00b1c2d 0x34bc3308dc5071e 0x9421c7c6eb0bfe 0x1e2c007407180e2))))) (q (q (q (q (w 0x10f60c882b50dca 0x107e69785ff083d 0x107a221c5d51221 0x94220fcd2f0d26) (w 0x2441e2445386f6 0x2460c781530806 0x115e02a804d189d 0x5660ac82391231)) (q (w 0x8e62ac8547001d 0x32ea22ecc711039 0x10dc4af446d86ba 0x11ce5798e6688df) (w 0x11d601981071251 0x11b64c3846d1309 0x207223cce73130d 0x26cc7be447b81ae))) (q (q (w 0x122e15b8f74890b 0xd343f38ccf13f9 0x39408e87770e6e 0x35740ac888f12da) (w 0x123615b892f132a 0x3a6c23483551871 0x7e42e3448fa1a2 0x56428a44958b32)) (q (w 0xcec6864497925e 0x1a3400e85b9094f 0x1a1c15b82f106ca 0xc1225dccf31376) (w 0x36c425d89190bb6 0x1e2439b8715105a 0x5e43e687c50f96 0x21b449789891292)))) (q (q (q (w 0x257c4c18497132a 0x3a3c5708d7a8977 0x47c397872d14ea 0x11ac267903a8987) (w 0x12ee25d899688d7 0x313c22b8f451179 0x1346607886c8997 0x207422bc457135d)) (q (w 0x21b4268888f06ee 0x134622d895f085a 0x116c6fd84d90339 0x2464062881d0a2a) (w 0x12ec373845b09a2 0x24bc4c18497132a 0x17d4270864a833b 0xadc0c086d5189e))) (q (q (w 0x1a34737418190da 0x29d44dd81d10706 0x47c217872f0e5a 0x153c26584c30236) (w 0x257c4c48181111e 0x21b448c82b70df2 0x26542d982ad0d0e 0xdec048411b836a)) (q (w 0x86440e4091855a 0x153c2358393117a 0x12640ae41818df2 0xb3c26c81530c96) (w 0x2440c08f450ac6 0x36c072888f0a9e 0xab437c81b510da 0x5408d89968123))))))) (q (q (q (q (q (q (w 0x24637c83190122 0x265443689d313bd 0x26cc3978a75036a 0x82c056411b8e5a) (w 0xac466b837308d6 0x19e437c80ab0a9e 0x39408d811e8157 0xc1403580ab111e)) (q (w 0x32d44b689ff0122 0x257c0af892f033a 0x4dc11f409190da 0x4bc14d80ac8157) (w 0x63c1e582b119ae 0x29d44648168815b 0x1234397872d132e 0xadc0728c0f023a))) (q (q (w 0x1a34686411b9232 0x1dd43c4833b003a 0x20bc41488190e5a 0x2aec1d78cf30d32) (w 0x2c4c4cb86130d0e 0x2e741c088c104c6 0xadc4c489490806 0x25e42cb886d1232)) (q (w 0x3f5c52a4181932a 0x4746b389c106ce 0xebc1da868718d6 0x1f2c51d419d9576) (w 0x1da468687090f0e 0x5a440c87750d1a 0x1a1c15b80e701be 0x67455d83af076a)))) (q (q (q (w 0x26244a486e7132e 0x25e44c1886d1232 0x5a661f89950016 0x6041cc83d3019d) (w 0x30fc0c7899502d2 0x2c4bc811b111e 0x2444c1886d1232 0x2c70b892f055a)) (q (w 0x24485589830122 0x100c0bb8996819f 0x63c4ca8153182a 0x5a626f8c268237) (w 0x25e44c489490339 0x5de48c886d0016 0x137c0988fe51739 0x3bcc42483bb112a))) (q (q (w 0x5dc06d80df0e12 0x1dd400e868d0ed2 0xebc3d288190e5a 0x265c3438abb076a) (w 0x2524156811b0dce 0x63c00582b71312 0x265448c8c0f111e 0x42ac18c886d036a)) (q (w 0x33e048892f019e 0x33c08dc305125d 0x5a60b4884882ef 0x5dc4c184390121) (w 0x363c518802682ef 0x2b40978e6b1e72 0xf2c0a9840319ae 0x9e005818f0cf2))))) (q (q (q (q (w 0x38dc5a8877b0e59 0x3fa411f40ad80ca 0x1264322861d0c3e 0x55c0ae8cab025e) (w 0x5ca0a9c00b0262 0x285c24e835706ce 0x14bc11c8cbb17fa 0x16cc05680db02a6)) (q (w 0x2c4bc8305031e 0x2d0c447802707fe 0x265422489970d0e 0x5dc048886d036a) (w 0x2dec0b4892f019e 0x265c3438b43111e 0x24bc06780910892 0x2b60bb81b5132a))) (q (q (w 0x39ac2e280652001 0x335c31c8849025e 0x9c1ff80ad0562 0x2d0c44786790796) (w 0x265422489970d0e 0x5dc182886d036a 0x42ac4978091019e 0x26d41dc40278122)) (q (w 0x2b610f8faa8123 0x1cb2067c48d1c79 0x334c036416994be 0x4840118a3b0a6a) (w 0x6fc56440238036 0x27541d98d0d06ce 0x8c3e687890366 0x37c52f87750fba)))) (q (q (q (w 0x33c0b4811d0036 0x252415b800b12f2 0x9c456886d1312 0x8e4c18cb5088a) (w 0x8e011811b1231 0xe642938b051371 0x98434b8ecd1e3e 0x230440e86430472)) (q (w 0x173430d8de31c9a 0x265c447800b0dce 0x21b448c81db181e 0xab465a8027115a) (w 0x8c0da8995125e 0x260a011c92f060a 0x33e0118cb50872 0xb4208dc3190045))) (q (q (w 0x3f5c4ec86991b62 0x187c05541698e5a 0x207404684990c8a 0x68c026849d0192) (w 0x212423484df0562 0x48458b801100aa 0x2c4bc89c102d2 0x1a1c6a08d67111e)) (q (w 0x265408d8449132e 0x8c06785b3036a 0x24bc4c48949196a 0x1ebc38b402390da) (w 0x484261873301b6 0x233442384bd189e 0xad437c83931b72 0x10b454389970a9e)))))) (q (q (q (q (q (w 0x303c44781a712be 0x5644ca8027115a 0x8c4b6892f10da 0x13422b8f60809b) (w 0x257c2168a87132e 0x9c4568c0f111e 0x8c4b68159132a 0x2462026c86d125e)) (q (w 0x260c02680ab860a 0x59a026c92f055a 0x1fdc2fe822904ea 0x1ad436489430e72) (w 0x1f2c417815b1efa 0x1e1c3c4872d0e8a 0xedc485842b1c36 0x2ac3438a87181e))) (q (q (w 0x1342d98015132e 0x1be401388ad10da 0x8c4b68159132a 0xc64013c95f125e) (w 0x2ae2378026809b 0x25b40ac82a71329 0x326436892f0046 0x37ac63e82f90761)) (q (w 0x10a47d586f90b32 0x24bc011896d135e 0x21b44af802700d6 0x32444780ab009a) (w 0x25e45b9847a819f 0x4dc4d785e10852 0x223c0678cd7053a 0x13405586790192)))) (q (q (q (w 0x21b44af802700d6 0x9e497802312da 0x8e01380232155 0x123a013cf4b1391) (w 0x1361ae8cbb0a6a 0x2ae02a80c7189d 0x3342064c1d3018d 0x171c4e284f90cc2)) (q (w 0x46e7f78a10819f 0x4de0728539160d 0x21b401189e1111d 0x257c4ca81b51306) (w 0x3d144d8881c82b3 0x407c2358299035e 0x1454377854d02b2 0x3bfc72b4159932a))) (q (q (w 0x377c38482631ec2 0x1e842aa81a5055e 0x313c03180df203e 0x26b444787cd00aa) (w 0x272c0bc90d1135e 0x26244a48159115a 0x1bbc2a6886d0046 0x6d44c1842d0a2a)) (q (w 0x10b4585895f132a 0x257c4ca81b51306 0xddc21e415990da 0x16d44cb81678a9e) (w 0x8c0ac85151232 0x1a6c12e839082e7 0x5de3c88b2d0262 0x19dc1ef878b068d))))) (q (q (q (q (w 0x3dfc16a41818dca 0x1cbc3968a751366 0x5dc064419d823e 0x8c1f380db16f6) (w 0x5ce0c081728193 0xd744368aad111d 0x60a0bbc02302b2 0xb843cf8e970006)) (q (w 0x1cbc39a8a750e1e 0x272001c35d0246 0x33cc05980b70942 0x1e5c3ce89d90e3e) (w 0xea43b48345051e 0x2ce3438c81073e 0x212406480171e89 0x90412c80870166))) (q (q (w 0x1c2438d854f0ed2 0x36c07380df0e02 0x32041d4839f0006 0xf9c4c4894921a2) (w 0x57c1ae869f12be 0x1a1c28a81770322 0x21b40ac8b571232 0x74c13d40038046)) (q (w 0x5ca00bc1131e72 0x145400189970ad2 0x101448c400382ee 0x10b44da8983128e) (w 0x26bc4cb872d0852 0xc4568fa30242 0x5641ae886d12be 0x8c1f3830f0046)))) (q (q (q (w 0x1a941168cf28007 0x3a6420c8823105e 0x3943bf8c810e12 0xd744c48949111e) (w 0x1454270806300ba 0xc0358c4f055e 0x8c343886d12be 0x158c5de406382b2)) (q (w 0x18c06382a3002e 0x3e8c5ab88ad1232 0x154011815906ba 0x313c270895f00d6) (w 0x5e28a886d0006 0x6946ef8f611b71 0x5c4cb86e502ee 0x313c03584e1055e))) (q (q (w 0x257c28a800300aa 0x7e47c2400390da 0x346c2d08e9c802f 0xa2c76e8b870462) (w 0xfcc68a87b31ca6 0x26cc3cf85351b2e 0x1cd44d18a751376 0x18e1ae872f0e5a)) (q (w 0xd542348535079d 0x272c44740b380ae 0x21b2064c86d0046 0x1f8c2bf41599872) (w 0x1cdc4d989d90fce 0x48c26084c50e5a 0x1214241412399b6 0x47405f872d1fae)))))))) (q (q (q (q (q (w 0x309a05fd0a30756 0x12f44248173855e 0x2dec0018cdb0246 0x26240a080bf115a) (w 0x29cc48c80c91292 0x8c4ca81b51306 0x3dec1dd412390da 0x15fc29e85171502)) (q (w 0x27643f38a3b1a4a 0x1cb439b8fd71366 0x5de0a089891292 0x1d9474c86171781) (w 0x17e02f87030e12 0x4720b9c4df02e5 0x422c001812302ee 0x2fc456815906b2))) (q (q (w 0x3244a489890282 0x8c4ca81b51306 0x25e44c185d510da 0x26540da80030016) (w 0x265c5c48a10817f 0x26542ad886d017e 0x2fe00190ab0192 0x8c05f835d1871)) (q (w 0x3df470540bf90da 0x10d44d987e706aa 0x26bc39687371fae 0x1e840a641238242) (w 0x140440d87cd029b 0x13f422f84e50852 0x10ec054415980aa 0x29c56881308153)))) (q (q (q (w 0x26c4228805302e2 0x3ce40fb80a9103a 0x2dec20b841d081a 0x32ac0ac83ba80a7) (w 0x15402984fd09d6 0x36c4c489490246 0x246406480bf0ab6 0x265c0da898314e6)) (q (w 0x29e001886d0046 0xeec02fc05700bd 0x15402984fd09d6 0x48c2ad89891292) (w 0x25240538359069e 0xc06f80db1312 0x29cc48c80c9017e 0x8c4cb81b51306))) (q (q (w 0x1d1c0b2405390da 0x1b451d80350f9a 0x48c1ac834f00be 0x14c45683ab0e7e) (w 0x25240da89830baa 0x37c07384451312 0xc05f800b12f2 0xd6011886d132e)) (q (w 0x355c38487970689 0x260c0b481f91de6 0x2d5c48c89891292 0x206c26080b280a7) (w 0x14c729812300bf 0x37c07389891292 0x1a1c4e0835d07c6 0x2c4bc8023132e))))) (q (q (w 0xd44ca886d017e 0xc0b988490006 0xd747d188ad16f6 0x26545ab89190192) (w 0x14e0118997006a 0x29543848fd72021 0xe7c0298a011d32 0x7041f189c10752)) (q (w 0xd44ca835d0d0e 0x39c01189891292 0x2fc005897901be 0x42ac4cb800310da) (w 0x9c45640358006 0xd347f78919140a 0x8c2ad8cf91422 0x29c0350192))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1117002668952191029),(2,34438773408060909679794672557445414363538582208536),(3,8449401510561984184360),(4,1805979735667294212),(5,1876169),(6,8412377381734373883920),(7,14631420108),(8,15090697696477517783065),(9,123709689569484),(10,9445881510652963987496),(11,8523220015354293174312),(13,18790686725),(14,11364455386441161318405),(16,62871669760841433184608308),(17,1116976278525182005),(18,2535563674878206124311999018115092),(19,631425893744210530132670259320),(20,17047003262),(21,2072697),(22,9298199445277173030952),(24,59243416400315122732539956),(25,2040039),(26,1144050654995480629),(28,1387144423317872660),(29,66524010487833),(31,83571004727320),(32,9408979010907908071607),(33,7707630123941009700147670532235317),(34,8053940326),(35,1013416031312355400),(36,14352044306644888641580),(37,7564011834922329342097),(38,21104029996758604041519935853225746457),(39,127008962355240),(40,292764215905869853),(41,1139547055368110133),(44,12617699060402448547844),(47,11419163618633396122591016376466874545752623947785),(49,14111697172447643151238439146419656388443604054667665875279876),(54,178283314408939000453610389508),(56,657605269384101928),(58,110510113611816),(60,79723788017704),(62,110510113595432),(63,41210489828338376600585412824657371176),(64,1139536060319146121),(65,110510650499112),(66,15033639008),(69,4503165401215313196312055503683704),(72,68627642574071255702186833519189418009),(74,106115556941876),(76,515044717463179285298995593348),(77,16711688264),(78,9961593115210722435078),(82,37783396411902403402858525),(85,5030577384014900443416787589210121),(86,631424381959656635297597825065),(89,11419163618633396122610823417095440630151009935369),(92,980542206775998777279083962372),(93,188023938277415),(94,16711688244),(95,1116976278525091860),(96,154486081830967),(97,9445881521099196784812),(98,1153061707037728927),(99,8043496574799511093288),(100,1116978479696379957),(102,22951895119),(103,5172623587370113928863628788162726),(104,63478344985992276066438654363905564738),(105,8191345281055680061594),(106,127008962437172),(107,15369773261),(112,9445746397716004724881),(113,990907380232396852),(116,9445746396615620681873),(117,28317943562667428423004941529295202814494670782485),(118,19949194611137382822494212),(120,66497856775239681491230772),(121,10537312390),(122,74962182358064795186700327),(123,8117414155484079988869),(126,10268876852),(127,76775239163221091778560072),(128,792351144206987336039570792473),(129,10537312308),(130,8449410521610939695156),(131,16711688232),(132,87421443301508),(133,9150409303414520447096),(134,1035951066376306761),(136,1396151622304153631),(139,3568289390562456733461773799184536994226585631),(141,1148557007965839517),(145,2576128494085509465153294571839496),(147,75864707303714712369528861),(150,5111662451147889607531420501680153),(152,8080520668986331078804),(153,69822218365786768201179268),(154,7637744768020833730696),(155,4612122896730247340040),(159,140202833731774),(161,119860929085644),(162,1035953271506673728),(163,114905474867220),(164,42373564366741046240971477182202290228),(165,37783433282871452972195881),(166,15975245195140443283465),(167,69823350931511),(168,16710893640),(169,2810231493508765092900227167774298513209458808),(170,77078097838970447452274728),(173,1261048031395127301),(177,1117019166726881321),(179,1148541614937071773),(181,68723839295543),(182,572025880273715260),(183,171523084570021160452959997526519249698841),(186,1040435979339817095),(188,1540367425425309799),(189,4612231012262926155801),(190,12953264168),(194,1026930673116053545),(196,1139536065150394423),(203,141304223694912),(205,4021840609816753848364),(206,31132533349956579221471240),(208,1153061707843395774),(212,1157562001888428096),(213,7047480478460130828312),(214,136349710483552),(216,1035937878343884864),(217,1396148323769294879),(218,139103724306485),(220,1441221704109383721),(224,572025876515373109),(225,10773132750418941878293),(226,10773348923201055662084),(227,16710942744),(228,1148544913942257870),(229,90718635196456),(230,125905154768936),(231,125905155432488),(234,1697926886896181303),(235,125905155432500),(236,774709854475821097),(238,1026915284114505769),(239,16948995716527066676862577939511820292),(240,12483698728),(242,68627642574071255702200345418388545561),(243,2213848002167801323525),(247,74961665948359411211894932),(248,631411082262931280449613537425),(249,126454038568984),(250,127005338427432),(252,127005875298344),(253,127004801294376),(255,124826276595932303762595861),(257,9408879935012694573097),(258,311992928795602617047980539934),(259,35187862077464),(260,1116998272918396969),(262,36572035423903963441954825),(263,16710533160),(264,12952436776),(266,9150566960191360868472),(267,11208532008),(268,66195809783272061550067844),(269,631412290081838163164841181236),(270,1139541562978214096),(271,1148544913942053057),(272,1116998272919207977),(273,140203236048967),(274,1860174679707017271),(280,311992928758686608703401328670),(282,170158797820741754382772532258128628187144),(283,1148557009710751933),(284,14832746653),(285,1261030437329993735),(286,14021065795818545004604),(287,12483674284),(291,103374595666392860080226359),(292,123624471543818438381576233),(294,66527768879149),(295,9408708775685859410080),(296,9798992004),(297,154489907060791),(298,900819987944882217),(299,122113314269300151913193513),(300,5111711971772292256281481385705525),(301,8449626707035758698537),(303,8322490475),(306,66524816007215),(307,20771641868174866238558723643757789208),(308,4259921471596003737765284261537266373740576812),(311,274854729018971232707811794950),(312,1711436585126035507),(313,37783396452457892477943833),(315,572017632325894206),(316,4612231007312170688537),(318,1711506409751666741),(319,32038674262801896899411984),(320,77078097838974297084166184),(321,983018086707045130882353512452),(330,1365185175439622160390),(331,97318524297256),(332,11879702568),(335,5152286693895557650829802397114504),(336,1711473419906539573),(337,62870525909568882736169000),(338,11879686184),(340,609136323133350497794323972231),(342,12953460776),(343,11879456808),(345,905329638645047431),(349,11363685274753373151252),(351,846773051796784138341539028996),(352,12282388532),(353,12550823988),(354,12013690932),(355,15369609380),(357,12953509940),(358,1013416028762390664),(359,127008962724045),(360,33551455035463848864268334),(363,8523220010955307024424),(364,12618969118933311217717),(365,6287858970060813425031847625457694),(366,586852495510456498789616607285),(367,9445881521648483180752),(369,1139548709937668268),(370,115464222261430136812830767),(371,9408979023553500119229),(372,846774597487591476),(374,123158725329017),(378,3800344566895902867503),(379,51177306242105847302383458256748224518),(381,83571206201368),(382,1860040528415645746),(383,16711606312),(384,12281348136),(385,12282175540),(386,12953509928),(387,12282175528),(390,10268082216),(391,1116998270905131049),(392,103365100068916),(393,1135013217291935796),(394,12953264180),(395,114859316620756205881958445),(396,1116992773346992169),(397,77380661366797576711749703),(398,138548733771828),(399,864791194214244393),(400,77380661402812630775087263),(401,548888),(402,1040401339421261879),(403,1135017615338299433),(404,1135032458745421865),(405,1116998272919207989),(406,1135017615338446889),(407,93698245012712816172662803),(408,46524460644180556933683895065135751186),(409,15033171992),(411,1148544913605656640),(412,14093884498193162969135),(415,9408708775684718436392),(416,228706807980061),(417,4612122918172804685860),(418,1000352270494192435406595129361),(419,9408947486808954355871),(420,1108009767241474203),(426,15089733919008555704326),(434,210015244214327),(438,38387859362265205253349407),(439,106115557081140),(440,1148544912062472232),(441,8117436684477735870612),(442,842263300809064500),(443,140202430685341),(445,127008962027560),(446,126458870571104),(447,139101174472756),(450,138553901154425),(451,1148540514352070815),(452,1108012517094187048),(453,139100905775156),(455,76473745600619275146928169),(458,2535563674878206155837746635513881),(459,1441220604597764125),(462,762647235012634889993859817525),(470,8264965570280584282153),(472,77379554359468629979152541),(477,614084153359024889931694931984),(480,1148544913673281576),(481,68627683081935247302133951045640118276),(482,106115691282591),(483,13909547676690144829464),(484,11363757329598632009769),(486,1026875694917255192),(487,37782658542159797596684305),(488,1711436584052023349),(490,563016478237237289),(491,140200551833772),(492,292766964819312671),(494,1480779323962796200058800211902473),(496,139103053660364),(497,68725987041340),(498,7563957790077264994440),(501,981897432131379241),(502,114859759342613973703311405),(506,1148554808070226079),(507,32946918298147842523758608),(508,315287712205078583),(509,684613668645969944),(512,138546787024920),(514,1148544911861538856),(515,119860794851473),(517,1491011),(519,109411205955716),(520,116008275722372),(521,51177813408813617934255669873480155177),(522,125354594213991),(525,279253416017076244),(527,9445872502353861935279),(531,1026932878649892996),(537,14026547270),(539,1117019159478738985),(544,74357461333499325846044805),(545,1026920777511256105),(550,9335160511064878538899),(551,940931155286215545140632002605),(553,1040457417802956840),(554,1035953265466482729),(556,126459138613289),(557,140201625657503),(558,5030577385224453465862169294897272),(562,11363757335096324431892),(564,15053020595190753755202),(566,628949710769570595687635623989),(568,7674624745370176069774),(569,9408911456361258533036),(570,136896043286568),(571,15238051006225121263671),(572,1144040762612105257),(574,125357748330537),(581,6287858970060813425031847826784286),(583,2150175605558333603939160057880601),(584,103915527053364),(586,9076870067985376010280),(588,138554371768461),(589,7139715221655244070559828821950492),(595,312064763531410136841940497757644820050464697567510532),(597,139100905914420),(598,2576175538225075449395465035399212),(600,1026906485067948060),(603,982999349021063507869763346457),(604,11363649245956488470569),(607,15089999660526313381934),(622,1148544913673625776),(625,140204712501300),(631,68725986828317),(633,1148557007965921332),(649,479170744280076426255279550720858522984479),(658,16710893592),(661,153936527040519),(671,1013431426019295304),(673,1026875694246166568),(676,1139540462795194525),(681,68010194789996373361197108),(696,8523276319),(698,130857387475110),(699,22951829511),(704,207261632897031),(708,9408636702147627589684),(709,4685909887870908629023),(712,8117513258868224868404),(717,15436906723),(719,207266331238429),(722,4612172442925433061431),(727,3813849425608767342576058227803715171034218500),(730,572025876515315765),(736,170427993727014),(737,139653010940109),(742,140203236368577),(743,16711606324),(756,227056332455986),(759,140754468184116),(761,15237582629114357489719),(772,9445881510652964102334),(774,1117002666804568165),(775,9408979010358151995444),(776,9408623198495705374772),(778,1720444884832018511),(788,8523296565550492745781),(789,9445881522749001294014),(790,136902620020800),(794,562985691240636447),(806,3568500365629460897859111363821633588982595588),(811,292764214429294599),(825,14021110831815758454861),(829,1148557008703840308),(832,1139494275453984792),(833,633901773380099974109601497140),(838,114859316620756203868667949),(844,27717001326),(846,53332488470583),(848,140204712976574),(854,6510305309),(855,56627600498695),(858,2801683),(859,119996218070693340279676946),(878,76472675441731484377055377),(879,1153060607593136180),(886,15237582618116758192132),(894,14648255065733676212261),(896,14499438108649850052614),(897,1787965337157812228),(900,1823994134176776196),(901,1842008532686258180),(902,125909249400884),(904,4685936905620382212137),(905,3449175),(906,3547445),(908,51177306242105847302383458256748167174),(910,3318031),(912,3547409),(914,69827109068855),(917,1148524020469325969),(920,3449113),(922,3514649),(923,3547417),(926,3318043),(927,4685909879624235917343),(929,127008962355252),(931,3547423),(936,3350821),(939,633899657833711630902858481830),(942,3481897),(943,21103644608692004141345673642869235737),(945,269902968640626434001976442908),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(952,1176501089039917271056484411686916),(953,11252991316006586122306),(956,563003285305827357),(958,1008928926910234782),(959,1946361875),(964,3547447),(970,292768064330965021),(976,3547457),(977,123625283092458096472244228),(978,227064654323767),(979,1035937875659530264),(982,5866771763054439981108),(984,9076870067985174872264),(985,14942340130748496445506),(986,14610298737421724516418),(987,15237560094622271291418),(989,1002834798520928812165306195989),(990,262470492148165809933201719312),(993,139654687866952),(995,1010191112170163810792387452994),(997,3514711),(1001,1711436585125773363),(1002,15385147560757058314260),(1008,436899746758729748),(1012,3416421),(1013,3449189),(1014,3481959),(1021,138555176222792),(1034,3556974611),(1035,51177427936563469212387987541813526534),(1037,6510215238),(1038,1117012568181407864),(1042,1139547610896007344),(1049,725163654659670032),(1059,14161658060),(1065,126459139006505),(1070,1148556458747240655),(1071,9408875428115404546150),(1082,86871686840350),(1098,9150490359409638965264),(1114,623989487800123290906336002184),(1118,9445746397716004708497),(1126,9408852909568585605265),(1145,1153061709319733421),(1151,17614096561584327188257083269163991089),(1156,153936527040529),(1163,14094852773214035787855),(1185,218276009943044),(1187,1396151622304178207),(1189,1116972980930379896),(1191,1144039663100477561),(1193,1026930678418055222),(1198,122406174390860263425384454),(1211,436899745752383536),(1216,14020088513049668362285),(1223,1711436585125765173),(1225,119860794826885),(1231,188023401234511),(1234,210015244755006),(1235,1720444885032951839),(1236,14094960859603549184078),(1238,4697825300),(1239,4697825288),(1241,3383639),(1242,3383607),(1245,3416445),(1246,4612172460519632535612),(1247,563017030879158364),(1248,563017030409396301),(1249,315287711735259167),(1250,130857387319462),(1253,35737684910105),(1254,194072325636151),(1255,188574767497271),(1257,2801715),(1258,170428463505461),(1259,1148557007093473463),(1260,3383679),(1264,3800358077694650589209),(1265,84120693112872),(1266,1148557009912430812),(1271,136902083149888),(1272,105561169920064),(1273,10268639304),(1275,8053653528),(1277,77077544396099340535857192),(1279,9150310206077084893214),(1280,4612235513111626752041),(1281,140203236532443),(1282,292766964819337247),(1284,125357815267352),(1288,140204712886460),(1290,6510313542),(1291,572024230268117084),(1296,1153061706232357023),(1297,105563384512576),(1298,864775245390069800),(1299,35187996295192),(1300,1585320400047890441),(1301,3514721),(1302,2892097),(1306,65974992961560),(1309,22952075271),(1311,100065826373686),(1315,1026943868463800416),(1316,3800322047248498556969),(1317,57429843203460139597349006),(1322,262470492037476332793191841836),(1327,27716804663),(1330,27716411430),(1332,2398324453952106733576),(1333,1026926275069550656),(1334,9445881522749001416894),(1336,84116263829544),(1337,69825901109303),(1338,3416373),(1343,66524816048176),(1344,210015244476478),(1346,9335052421375286984858),(1347,571995639274446879),(1350,292768064666525749),(1354,14020097521897922011165),(1356,136892821962776),(1358,227056063799337),(1359,571992890830938150),(1360,4612235510912603635741),(1362,628941247145531512119742349454),(1364,1697891148070354969),(1367,227053513662495),(1369,15238051006225121288247),(1370,9445881522749001416924),(1372,4686022490505305563183),(1373,69827377479735),(1375,138003474841748),(1377,193522435891291),(1378,1585335794821341257),(1379,563017030140919868),(1380,1387141674270367780),(1381,7139717697535322551235190590914604),(1385,572024229395660862),(1386,9224480046622017282231),(1387,2810167),(1388,1711437685778513980),(1389,14093884496544365289527),(1390,436899745752399932),(1391,53332488634438),(1395,140753461969069),(1396,1148557009912193183),(1401,140204578291884),(1406,38486598393894),(1407,136901412061238),(1412,4095636594410358423596),(1414,125909249327237),(1416,22951977030),(1419,153934379556881),(1420,115457101795687043277791276),(1425,9224480046622017282195),(1427,1445724207111176252),(1428,141303955308668),(1430,8080394567646874599564),(1434,227057674494007),(1439,279253416017076232),(1444,1396151622304055327),(1445,9445881522749001547966),(1449,9445746396065931976861),(1451,69827377504311),(1453,153936527171609),(1456,8117414157133750182035),(1458,1157563659410440256),(1459,1441187618913329161),(1462,626467483461876802519519363217),(1465,1108012517295775942),(1467,68725987041350),(1469,100615985537171),(1471,314470321470415540720478142508),(1472,1585320401323008073),(1474,1441187618913329169),(1475,22952239174),(1481,62870636662092569238446216),(1485,900799093062967305),(1495,1035937873578754089),(1496,126457259958313),(1498,139103590424753),(1514,1720444885033033759),(1516,9297978754048064987190),(1521,7379517371482253041727),(1523,1135032463845720185),(1524,4612230989720118878237),(1528,1153060608666992797),(1534,572025878663102526),(1538,193520556793885),(1540,13023761630398553096200),(1544,1135033558257049641),(1545,62871559003799854209179781),(1547,210015244214303),(1550,22952075303),(1551,170427993604115),(1552,1135033563357347961),(1558,1144039659946360953),(1559,299612319550725181515109826585),(1560,11363757329598631878681),(1561,139102986444974),(1562,1135033565236396153),(1565,8120377364),(1566,1148544912532709552),(1569,9334957830937624436881),(1571,25636626539),(1572,3578961118363983749137),(1575,9150485859658302169097),(1581,1441220604597854239),(1582,1148557009912447198),(1588,2150158270771006118245676664365097),(1589,270246217768968212),(1590,140204712624301),(1594,436899745752342559),(1596,140203236565158),(1597,14905446628855839596585),(1600,572024227247931452),(1603,9150287690829337731133),(1605,4686022469615054446621),(1608,1117002666804551721),(1609,136902620217416),(1611,9335115471767049961629),(1613,1139547059999326328),(1614,140203236565127),(1615,1117019159478968361),(1616,9445602264933595340945),(1617,11363757328498919055401),(1618,127002116825143),(1619,17614339905927684190041041413173665798),(1620,210019539738707),(1623,14093884495994609451063),(1624,43435608449032),(1625,1148557009912078527),(1626,136352864862305),(1629,572025878663102524),(1637,11363649245956354228265),(1638,292764214429392915),(1643,12953534641),(1650,4612122903329531944989),(1651,4612122903329061986333),(1653,1035953271506206761),(1654,69823350890544),(1657,210015244755054),(1660,17114833101),(1662,9445881521099733590175),(1666,1010196854899879905402200621122),(1667,123323420671528301392150594),(1668,1035937877672796214),(1669,11437445232199360462895),(1673,1148547662855405744),(1675,1026930679089143872),(1677,14020088513050138124341),(1679,124809335308436),(1681,193520556646417),(1682,23623114829),(1687,1153060609606852828),(1688,69823350890549),(1690,140203236270257),(1693,2801787),(1694,6510313554),(1696,572025878662783005),(1699,11363464594523139940357),(1700,846783026726185151529126215684),(1702,68725987049532),(1704,120960977502356),(1706,129757876101284),(1707,227064654643327),(1708,129757876101316),(1712,2576128490155799620174094440783916),(1715,8389402715),(1718,991299),(1719,18791702553),(1720,4685909879623765975069),(1725,1387141674270367764),(1727,4612230989720119058468),(1728,1153061707238989983),(1729,27717591122),(1735,1108012517094449353),(1737,125352446287913),(1738,1153061709118496990),(1741,2801731),(1744,8120377352),(1747,136905774579814),(1749,1153061706232479903),(1750,1139548160517439645),(1751,1117016410699898921),(1752,210015244754991),(1755,1148557009710604447),(1758,1441187619047546897),(1759,139648245416008),(1766,572025880273494071),(1769,9408852908469007302810),(1771,1396185707835744306),(1772,1396185707835744309),(1775,7563957791726800871560),(1776,21103705478202829551900480125868154935),(1779,140204712960188),(1782,12840474159157208514588),(1786,140204712960220),(1787,270246217769000985),(1789,1117016417478754424),(1791,188037292548134),(1793,1117002666804568105),(1796,140203236311206),(1800,562985691710414901),(1803,1117018059967356969),(1806,9445872513898734149806),(1808,15385147558008279416877),(1810,12027736547755672788998),(1815,563017030140698653),(1818,1540401500554076167),(1820,139103724937380),(1822,1144050652847464479),(1825,252559716987521837668862312452),(1830,77078319199902630703136940),(1833,32040334654432609967423492),(1836,15385147558008749203492),(1839,93701159728911094554992664),(1851,1144039658134233161),(1854,74357719596934551949320338),(1858,1026930676404789272),(1859,1711437685778645084),(1861,314468809206178739378416984084),(1862,1711437685778645052),(1863,227053849264183),(1864,207262639964215),(1865,3456759802610970293228846919682433648594984981),(1866,69826370871351),(1868,14905541226988472623148),(1869,6510207049),(1870,1387177408666705956),(1871,1040401341031653431),(1872,125909249663172),(1873,207266465685566),(1877,1585335794821341201),(1880,1143983582638546985),(1883,4686036011199792324653),(1884,59847953106111429574983815),(1886,140203236565190),(1890,14610298723676822274079),(1891,37781330178397317089099784),(1892,1031445274705821844),(1894,1153061709118496958),(1897,3800358072196891090951),(1898,11806335077677747380245),(1899,1148544913942102216),(1902,14905446628856175190060),(1903,140203236540614),(1913,153933305749511),(1914,140200551743647),(1918,11806208975238779478053),(1919,14905446628856040955950),(1920,66524480446500),(1926,105015642783903),(1933,633891194098460600404196442136),(1934,11363649248705133297709),(1936,8264965591174996852832),(1938,1441220604597739537),(1942,125908712800453),(1945,2454434025279855001543575337312281),(1946,69219120722229034256801932),(1947,135804451586196),(1951,193520556695625),(1952,9150301217023463555192),(1956,1148557009710989532),(1957,9408956492908697215096),(1958,1139548160047980764),(1959,716156463525953590),(1961,56631359045711),(1968,9408956494009484279928),(1970,66524816007199),(1971,292764214429425684),(1979,74959046177398833338679416),(1980,8322490435),(1982,2801755),(1984,139105067114660),(1986,8523220015354763010198),(1987,8781690544688220807176),(1989,1153060609606402205),(1990,9408979025200753795217),(1993,113263121064079),(1996,1153061706232332447),(1997,3579082721600297181204),(1999,127007486189734),(2000,125354594213929),(2001,572025876515356703),(2003,1139547607807819828),(2005,1117018059967111209),(2007,563016478237302832),(2009,1026943868463743017),(2015,1144039658134380585),(2016,1135033558256656425),(2020,122113314174702019078856733),(2021,1585320400316342301),(2022,1135033563357347881),(2031,9445881518898898518175),(2034,7674633752569565028488),(2035,5679327248739455240542899692257284),(2036,41210530509533317509903960959219826808),(2041,140204712976577),(2045,1540401500554412039),(2050,572025876515250217),(2051,512560070679870683213390626860),(2052,9408843892472384053320),(2055,176480139878479),(2056,153934379556871),(2058,1441221704109490231),(2063,1153060607593136285),(2080,12618969216237137240071),(2089,1026920778719215657),(2109,123158792175712),(2116,945892580172179107348673470508),(2125,8523301086194899755143),(2132,136354542321736),(2133,136352931709024),(2143,2251609936497299083896645445173292),(2148,512564606734553706001419346056),(2159,1026935627428962436),(2161,1026944422313402422),(2168,36573769426860688531464212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2730340 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c468f8edf1305 0x207440d84170852 0x2462053c49d0982 0x260c7048a6503f2) (w 0x1cb40318429007a 0x11a409089af06aa 0x14bc29a80a70166 0x36c4c489491a9a)) (q (w 0xf8c35f80df01ce 0x26541ae800b12f2 0xeec0af802300a6 0x21b405f83770006) (w 0xf9c18780c9006a 0x114468f403d8046 0x186c0fc8e090b8e 0x17c4d740638cee))) (q (q (w 0x14d46a6405f87c6 0x10a420289831ca6 0x16fa053c3e31312 0x1fb403189830b2e) (w 0x14d43de84a1006e 0x17c03687c90a5e 0x26bc2828a151036 0x11144c48949014e)) (q (w 0xd406f80e701b6 0x2fc005897907c6 0x22b450289190006 0x26541ae886d007a) (w 0x332a01ac02300a6 0x1cb453a89b313a6 0x1e845b340378e5e 0x1f3202fc7e7007b)))) (q (q (q (w 0x17c2c180cd007a 0xdc090801108d2 0xd40de83430a6a 0x25e44c4894907c6) (w 0xd74001886d0016 0x42ac0118053132a 0x12cc7c940038006 0x278c0014023954a)) (q (w 0xde287860c806b 0x190c30f84f71865 0x3eac5da85ff1ab2 0xf64af85db1306) (w 0xf2029c50f0005 0x65c01a80030a1e 0xb4202fc92f132a 0x3df46d884a51702))) (q (q (w 0x1a6451581790a0a 0x206441089b313b2 0x257c4a48539152a 0x6f409340a7932e) (w 0xf4c33a89790d9e 0x29c373821f0c36 0x246415b85db1306 0x29e4af80030612)) (q (w 0x1f7435286730825 0x52a054c8190eea 0x12941688b090a6a 0x26cc34c8f7d0a0a) (w 0x2aec1da83af0152 0x191a054c2b70d0e 0x2afc211849321be 0x3e41bb8239103a))))) (q (q (q (q (w 0xf4c69a86750d9e 0x1b9c22d821f0c36 0x29c44780a9132e 0x24642ed89831292) (w 0x29e4af80030612 0x14140f183990635 0x26d44d98a6513aa 0x186c4bc8ccb0eea)) (q (w 0x176c4c186e7043e 0x22b471e895f056e 0xc1848919014e 0x24bc02f803500a6) (w 0x17e22289f2806b 0x29e2128f370881 0x29c12d82191e59 0x65c01e40a78b32))) (q (q (w 0xf6001892f13c6 0x20740498f410115 0x358424e856f1fd2 0x265c4c489490732) (w 0x14c429a8abb02ba 0x3e409883670a5e 0xd340018369111e 0x265c2bc8571115a)) (q (w 0x3a6c5848a168117 0x257c2ed8abb076a 0xd9c04589970d0e 0x65401e899506ae) (w 0xc2448c8571115a 0xd4497800313c6 0x98c5794035932e 0x12743138a550dae)))) (q (q (q (w 0x2b44c1403d8cea 0x257c01a817d1c06 0xd6029892f0006 0xa045c9971a62) (w 0x24e0458919060e 0x170c29382150131 0x252c04f818702fe 0x2660c980ef01f6)) (q (w 0x2a64af85db0125 0x3f2c6028f3f08d1 0x2b63cb87dd0492 0x2ce6918a2d1709) (w 0x1d9c3fa89a90a01 0x26cc7e58c051e7e 0x1bb205fc0ad13b2 0x262405680a90032))) (q (q (w 0xd44af80931292 0x80475c40ad932e 0x4ec7968faa8193 0x13b416480d909fa) (w 0x326c05680c904a2 0x26540a080992192 0xfcc14389831a82 0x1e841f783990046)) (q (w 0x262405480bf0fce 0x22c48c810f1292 0xd6c05988490326 0x35c4456895f0126) (w 0x15e40018997006a 0x3cb422682508133 0x17fc6ac859916e6 0x264040807700de)))))) (q (q (q (q (q (w 0x1e841f783990046 0x21240c980bf0fce 0x2a44c186790166 0x35044568995021e) (w 0x26244a4835b1ae2 0x22c48c89970006 0xd4049857912be 0x8c65484fe8133)) (q (w 0x2a64ec89b30852 0x8e203bc0771eed 0x377c22e40ad916a 0x3e459682590556) (w 0xf6c14f40bf8006 0x3362ad86dc8193 0xf9c2bc80ad017d 0x4bc52540ad806a))) (q (q (w 0x252c786823f013e 0x3340568089011a 0x3e45bd80770192 0x22b44248833021e) (w 0x265c001873f0166 0x15e44af808b1232 0x26444780350126 0x348c1488c088113)) (q (w 0x21240438069098e 0x1a60c58b6d02ba 0x21e26382910b15 0x13b442382a90821) (w 0x20421384fd1a3e 0x2340ec81331c72 0x3dc0ab815d0216 0x21c424819f0096)))) (q (q (q (w 0x265c33c8069115a 0x24c4af808b1232 0x265407c855b069a 0x223c01a808906ba) (w 0x24c21b80030132 0x17e001805f12be 0x8fc40e833d1509 0x3874479865d1b56)) (q (w 0x33e43488a111e92 0x36aa034c6db1b02 0x14bc64d8add0732 0x1b6c67c8f4b00d2) (w 0x20629c8d4c80d3 0xd6c02f8069132a 0x1b6c5364069806a 0x14e43bc8ade810f))) (q (q (w 0x1b343108c9a8113 0x22e36d86911e92 0x8fa040c35b0101 0x37d4479859b15aa) (w 0x2d2c64d88470c46 0x1a4433b86a10c56 0x2b72049ccf90db6 0x22c1cc80410a5e)) (q (w 0x19dc04089950126 0x1a445680511232 0x14601a805f06b6 0xd3401383d91159) (w 0x9e2ad8cf91422 0x2b2435a85770529 0x1f7438a89b308ca 0xddc03f85830fce))))) (q (q (q (q (w 0x257c02f80030232 0x22b41ae8051111e 0x265410480350c6a 0x14444782b7004e) (w 0xd41f3891900be 0x1a62ad811a804f 0x1fe0018307004d 0x7c403b808f0159)) (q (w 0xf7c5bd80b31092 0xd744af80030316 0x223c0138069132a 0xd403f805f00a2) (w 0x328c37e8ec480ef 0x1c544d983ef05a6 0xd743f387dd0f42 0x29d46a389428103))) (q (q (w 0x1e5c3cc87b51366 0x2042898ac51e7e 0x13fa040c35d07c6 0x160c3cb89b3088e) (w 0x295204cc35d0a26 0x13fc144828d0856 0x1f743d089b307e6 0x2b1c29a80990fce)) (q (w 0x20432886550572 0x1fc03b88ad07c6 0x2524034899506ba 0x257c01a805f1312) (w 0x9e0138051111e 0x295476e868b1541 0x14c01340358f66 0x31b44eb8c9a804f)))) (q (q (q (w 0x22c04983d70082 0x9c0d640418cee 0xb7c6ca40038006 0x79a013c565099e) (w 0x28fc42c40518376 0x17e287886e80a7 0x1de48685db1225 0x256203fc5090005)) (q (w 0x1334007408b8a1a 0x26624d857e8127 0x1d603e807504a1 0x1f1a03ec11504a1) (w 0x3b4c74d881b06aa 0x3b2204fc2b7135a 0xf7c1fa800f1e5a 0xa056c6e1018a))) (q (q (w 0x10b44d640b388ea 0x241a064c0b3017f 0x19c09140d9820e 0x41c492892b107a) (w 0x3be00182ff0816 0x174c3428d2f124d 0xe6414286130d82 0x273c05081e3105a)) (q (w 0x3342ad8afd0f96 0x41c498887d0a0a 0x336157842d0006 0x3bc06681071139) (w 0x36c2168003150e 0xbfc06480d901ca 0x2d92059c0b30006 0xc05980c98dd6))))))) (q (q (q (q (q (q (w 0x33608380028167 0x3e3206ccdf710f9 0x20f406c8f8b028e 0xcc494819d00ce) (w 0x29aa06cc6910006 0x12a442340ef9bce 0xb742cd88250cda 0x3d244f286230532)) (q (w 0x156c7c583791bea 0xd3406c80e510fa 0x33e4337869101de 0x24c449489071266) (w 0x32417f80cd124a 0xc22280b30066 0x1a6405d8a648167 0x26c4f840bb9366))) (q (q (w 0xc28480030166 0x10b46b3809e8167 0xcc494892b013f 0x33449289070006) (w 0x2cc00182ff0816 0x32604d89ee8167 0x1c2059c0030166 0x1424059407180f2)) (q (w 0x2ce69880798006 0xe8c043885f1151 0x156c50840cd8732 0x2a3444480d9869a) (w 0x369c67c80cd0f2a 0xc0198985130e 0x2fe03c80bf019b 0x156c73b8f811a5d)))) (q (q (q (w 0x27844cc80291126 0x2ba419040ef80f2 0x281454688730732 0x3de001888b1dfe) (w 0x188c14c84331049 0x3b4c38480f71f16 0x278421682b705ea 0x33e4348800300f2)) (q (w 0x36dc4e188a481ef 0x1a4407b88851f16 0x3de03c89e1085a 0x15403380c71095) (w 0x3ee2168377135e 0x224407d89c3115d 0x39c06f80ef01ee 0x2784216840b017e))) (q (q (w 0x2fe03c80b3019a 0x33405f866f01dd 0x2fe03c80030166 0x21a066c7c30005) (w 0x21e1cc8be32012 0x1e5454680d91105 0x14343fd8cf9010e 0xc03c80cd0cde)) (q (w 0x25c2043c0b3017e 0x102c4c38991013e 0x3661ae8c6a817f 0xfd4007847f091d) (w 0x25fc44488a906ee 0xbda077c0030066 0xa8441185d30e2a 0x3bc769809f044e))))) (q (q (q (q (w 0x359c31a8e110732 0xd7415b840b07ce 0x1c6204fc0e500f2 0x3b7474787750ba6) (w 0x3be15b8ed3085a 0x15403380c71081 0xb4a033c377135e 0x26d453a87971dfa)) (q (w 0x229408883a30f02 0x3b4c38480ef00ce 0x25a406f80e7056e 0x259c21680e5110a) (w 0x102c05f80d9013e 0x1e41ae80030066 0x1b204fc0cd00cf 0x206c0f687cd029a))) (q (q (w 0x394c57e8505135e 0xfd41bb800f08fe 0x38446b3839917c6 0x25544ac895b1106) (w 0x143407380e501be 0x102c033809f01b2 0x1e41ae80030066 0x2442033c0b3010e)) (q (w 0x407c14c85d3083e 0x244c4f0887b0ab6 0x2bfc00180790066 0x18841f040878006) (w 0x33e43378c5d156a 0x19c043891a813f 0x14341ca890c810f 0x244c48a808706ba)))) (q (q (q (w 0x102c03c8067121e 0xbfc03f80030066 0x34c448d40678006 0xcc2da891280ff) (w 0x1e403386eb00fe 0x2ddc02640878006 0x24544878aff085a 0x1bd403f840b0b6a)) (q (w 0x1e400180670dd6 0x2fc3e1404d810e 0xcc0268b29123a 0xc03386f50dc2) (w 0x19e019808a809b 0x20b41f9861511fd 0x14143e687cb0f42 0x39c06f8e531036))) (q (q (w 0x14d41f18687004a 0x7041cf835d1976 0x1fe49a895b00f3 0x13600182ff0099) (w 0x2d6c07386ed0e59 0xcc4bf89131d16 0x21e205804d0006 0x21c059c5db0099)) (q (w 0x17540058926810f 0x21c04d89231252 0x2fe02680030066 0xa066c50912cd) (w 0x2c22140d980ce 0x21c06c8a73121a 0x2592043c04d017e 0x14244aa85d50016)))))) (q (q (q (q (q (w 0x217c3be8a10817f 0x33e404f82370c56 0x3a06cc0331966 0x3f7c0db8973058e) (w 0x3a741cc84b908b6 0x7944ea82db1152 0x29d44da83c90122 0x25fc026872f0e5a)) (q (w 0x6a46d389871252 0xcc48982b7010e 0x3647e08b5b0006 0x24a44c38da70352) (w 0x21c02680030066 0x3cb475040878af2 0x2cc0434091801e 0x176c0018033019a))) (q (q (w 0xf9c18f4087809a 0x21e08c804d010e 0x3664b1800b12f9 0xc043809b063d) (w 0x24a2043c119009a 0xc01980870616 0xd6c3af8f9a81df 0xe3c22a40f781ca)) (q (w 0x1bac2ad901f0466 0x25fc07780f71112 0xc019804d1282 0x14d4298848e81ef) (w 0x3dc4c2846d06ba 0xcc4bf89410d7e 0xcc06680ef0006 0xc019808b0006)))) (q (q (q (w 0x2fc41c6838e8117 0x17fc00186eb0ab6 0x3ee059808a81ef 0x132083c2e5102d) (w 0x22c00589270baa 0xc07d809b1246 0x255c07b88828217 0x446001804d0a1a)) (q (w 0x44203fc07f12c1 0x272c07d808b0baa 0x1fa088c04d0216 0x13403c8111064e) (w 0x1e608580fb0116 0x24d400585d51279 0x1e4286895a80ff 0x3ec045804d00fe))) (q (q (w 0x2c64940798006 0x3ec03c80be80ff 0x1e6001804d0116 0x22e02685db01dd) (w 0x322077cf35001d 0x347a045c0030116 0x3b1c44480db0472 0xb1c4c281b7026e)) (q (w 0x3c0488f2d19f2 0x21c1ef83f5018a 0x1e44c386e10116 0x326001803312e6) (w 0x3dc4e980811309 0x272c39688891366 0x25cc06488a916b6 0x2504045804d00d6))))) (q (q (q (q (w 0x1784001803312fe 0x20602685db009a 0x20400180330199 0x2b9c1eb40818166) (w 0x362059c13f0c42 0x204033804d0baa 0xd0203cc00300f2 0x612064c0e50faa)) (q (w 0x8e403380db015a 0x258402680c91106 0xf7c1fa800f19f2 0x1e4370850d018a) (w 0x2b60408003010e 0x136c04780ef0309 0x8e405682351736 0x33e44b080c91106))) (q (q (w 0x3141fa800f08fe 0x22c033804d07be 0x1b84286893512b6 0x204001808700f2) (w 0x58462d812a811f 0x1f3425187a10e8e 0x11a439d85051036 0xd5429a80091ca6)) (q (w 0x946a6805107c6 0x220c034896106ba 0x228c4e586af102a 0x14344ad8935011e) (w 0x21c0408067009a 0x2600180790116 0x20403380bf0099 0x28d4004c0090006)))) (q (q (q (w 0xbfc6988858804b 0x94001851110e2 0xbfc42c40258012 0x176c0e3404d8a22) (w 0x94028c0090006 0x1a62ed8866804b 0x270c4288ae9070d 0x1b840048cf9013e)) (q (w 0xfd400740798006 0xbbc0db8399058e 0x1f343ba87891592 0xadc001850514be) (w 0x213c1bb85d310ca 0x1e4437835d0112 0x14440e3842d009a 0xc0048025146a))) (q (q (w 0x20431a88508103 0x10b4026807910de 0x14440048a35038e 0x960288003004a) (w 0x136430800b10c9 0x27da028c05f12c1 0x242928009004a 0x7fc87840038006)) (q (w 0x26001867f1012 0x37c136852b1c85 0x43c44ea82f101ce 0xbb2012c003056e) (w 0xac4c2405f888a 0x388410289d480f3 0x20615b89bb07a2 0x21e4898d551221)))))))) (q (q (q (q (q (q (q (w 0xa045c7d305a9 0xb3c007403b8076 0xb6016891a811f 0x246c056c1f91aad) (w 0x19fc40480790012 0x26001802b0006 0x166424a82471235 0x266433a861b17ce)) (q (w 0x204c3c488091366 0xc22280790cfe 0x178c001802b0012 0x56c37640098006) (w 0x3a45a9808e817f 0x3a32062c4e10a9e 0x66a064c3670bf2 0x1cdc05f40cd8bba))) (q (q (w 0xc33f88091026 0x3a62f38cf2817f 0x26cc2808409017d 0x2fe001867f1012) (w 0xf4202fc05f0005 0x243a077c98f0ec6 0xf9c150840b0086 0xc33f880b1376)) (q (w 0x25941bd8f2081ef 0x7e412089811f0a 0x1eec4b388a51d32 0x20244d98ea30086) (w 0x5b424483e70542 0x26ec3438d1b06ba 0x1e246ec80f71016 0x10e001867f1026)))) (q (q (q (w 0x247207bc44f1d31 0x1cdc3c48025060a 0x2544001867f1026 0x33c20240fb9266) (w 0xec41ce8912819f 0x360415683d3060a 0xf042b486e51252 0x2434f80fb00be)) (q (w 0x19fc4098715017e 0x9444d410b8006 0x42c44e889f060a 0x19fc40987370f12) (w 0x9cc2bf40258006 0x42e4bf894112ce 0x4462828a290241 0xcc2085c3370215))) (q (q (w 0xbc435a85050766 0xc1448982b713aa 0x26cc3c489411252 0x9440987371012) (w 0x3522012c0030cfe 0x1414007842b08fe 0x24ac48f89fb0aca 0x1b940128a03002a)) (q (w 0x56c07d81110216 0x1cdc05f80091efa 0x28ac40489b31026 0x96001867f1022) (w 0xec2b481671111 0xcaa07dc9871152 0xf9c001867d05d6 0x1c416b410b804a))))) (q (q (q (q (w 0x1c4484884c80e3 0x224c085891d16f6 0x1cdc45880290076 0x19fc02f80fb1026) (w 0x682085c003017e 0x1e244ea82470732 0x19fc40489b31026 0x46e30d86750006)) (q (w 0x19843ab82a50185 0x7e424a85c710ba 0xf04501811b1136 0x42c33a861b0dca) (w 0x2fc34f805f01f6 0xe9c3b8405f8012 0xfbc1f9844f01be 0x56c484805d18b6))) (q (q (w 0xd7402f8121023a 0x1cdc3d08009004a 0x202c4dd88130e2a 0xc2f180030cfe) (w 0x9615b8e928013 0x246a009c4d90025 0xac498405f8056 0xd9c15d808a817f)) (q (w 0xc2eb80088117 0x30e1a480d28013 0x219c5138ca50005 0x160c19b40d38012) (w 0x1b9c61e8015097a 0x2044515885b055a 0xc00488670cfe 0x540698870802b)))) (q (q (q (w 0x44c22940158012 0x32400b8865022a 0x122442880cd0482 0x2f541728859073e) (w 0x754751816d1d1a 0x1a04437835d10ce 0x26ec40987a10012 0x19fc40489d91016)) (q (w 0x218a066c003002a 0x251c00288510782 0x1a04437886710d2 0x19fc409878907ce) (w 0x240668871002a 0x6ac06740d38006 0x33e30d867503f2 0x3bd40aa856d1dad))) (q (q (w 0x21440df824110ca 0x21644a38d7f01a6 0x3344388675019e 0x5433f88130f12) (w 0xc433868110de 0xbba004c009088a 0x13fa00ac2b7075e 0x22066c687062e)) (q (w 0xf82004c0030bae 0x2cc10140cf8aae 0x1b9476b84cf0c12 0xc2f180088167) (w 0x20e04180c68013 0x9b47218e351b41 0x275407380df0b82 0x204c3c48f7921e2)))))) (q (q (q (q (q (w 0xc33f88091366 0x31c182805e818f 0x31e001802b1262 0x34e0018f79185d) (w 0x18a016c02d0005 0x3e7c1b8823901e6 0x34c016406383f2 0xc0158079018e)) (q (w 0x24e26b8092805b 0x31e00181b500f1 0x18a4016832d0005 0x31c001800900f2) (w 0x1cdc106811e805b 0x19fc40987890b82 0xac00140c78006 0xd641a7802481a7))) (q (q (w 0xadc68582eb0816 0x90c1cd802481e7 0x3cc53f83ef1592 0x1c5439b87a1023a) (w 0xadc68582eb0816 0xc33f88130f12 0x3ee14b8b9281e7 0x16cc61a800b12c1)) (q (w 0x34c0048003005a 0xacc6098250805b 0x1702085c1990562 0x275407380df0b5e) (w 0x1cdc3c490f11ada 0x19fc40489b31026 0xc1448a41138006 0x44c0bd81158542)))) (q (q (q (w 0x19fc40589bb0012 0x1932089c003005a 0x137c085411b81be 0x210c45388870217) (w 0x360058927001a 0x5ea08fc5d102dd 0x19fc40489d901d2 0x30742e041238006)) (q (w 0x20244d988130f12 0x3412093c0030cfe 0x1ad4094412b8a6a 0x26cc27386890f6e) (w 0x220c19f88a28253 0xa006c00d1246 0x1c54045412f9876 0x22e40589bb1026))) (q (q (w 0xd52006c00d01b1 0x32099cd071de6 0x1a340e24137869a 0x1e8c5c386551e02) (w 0x14d40958e530ea2 0x202c4dd88130e2a 0xc33f88091366 0x1aac12583f6828f)) (q (w 0xf8c0a385851cb2 0x9e4099800d069a 0x28ac4dd88130e6e 0x19fc40581231022) (w 0x174409780df01ce 0x4dc17b400d8006 0x195432784c10d1a 0x344cf8a3b0b06))))) (q (q (q (q (w 0x204c38a82790ba2 0x28ac40489b31376 0x19fc40581231022 0xc1448f400d8006) (w 0x24016800d0816 0x202c4dd81150226 0x44c09380030cfe 0xef40b2400d805a)) (q (w 0x1b438080af0f1a 0x30ec21a86b50b06 0x8bc11581210036 0x340bd85051b36) (w 0x204c3a38737024e 0x204451588091366 0x44c09180030cfe 0x47a006c009005a))) (q (q (w 0x26ec1f382a101e6 0x34001867f1016 0xb400481130246 0x2494182890e801b) (w 0x248c023890c815f 0x2bc089c50701e7 0x45600190f1015f 0x27542e0826d1fcd)) (q (w 0x39c06f80af1ada 0x1e240068009022a 0xc33f88130e6e 0xebc00e84a6822b) (w 0x275416c8ab91d6e 0x1e2440582b71ada 0x26cc40987150e6e 0x1a1c001867f1012)))) (q (q (q (w 0x16cc1be8002823f 0x47c089c0030226 0x22c2458d7a823f 0x19fc40987150f12) (w 0x118407741278006 0x1e343ec83bf0a76 0xbf4093870106aa 0x17040f681eb0102)) (q (w 0x35b44ea82d91862 0x204c38a8789056e 0x20244d9880b1376 0x47c08980030cfe) (w 0x340168009022a 0x256c28389688103 0x20600680090102 0xc6b681df21e1))) (q (q (w 0x2be057800281df 0x256c0128d3b0d19 0x202c4dd87150a0e 0x204c3c48d6d056e) (w 0xc33f88091366 0x3bc08e85b306fa 0xbc400e83b32082 0x2bc15b89d50366)) (q (w 0x1e2439b87151366 0x20433f88131012 0x3401680030012 0x255c0e7807c804b) (w 0x9040648071002e 0x2dec1a28e99107e 0x220c4868ea30f76 0x1e8428389591146))))))) (q (q (q (q (q (q (w 0xf9c15088091366 0x204c3c48dd91f46 0x202c4dd8e8d0912 0xc1ae816d0cfe) (w 0x1dac3ec8dec802f 0x1c5400b80390116 0xb941f382a11366 0x204c3d0880913b2)) (q (w 0x202c4dd8e8d0912 0xc1ae816d0cfe 0xd747d18042802f 0x195448b8b188087) (w 0x24e4021808b05aa 0x276434389b30e2a 0xd7433f88131012 0xec00b40438006))) (q (q (w 0x13744a840178086 0x19341438941126a 0xd7462d8faf089e 0x204c38a87370f42) (w 0x19fc40589bb0542 0x37c073800307ce 0x22241e088728087 0xf0445140719126)) (q (w 0x10c283895912c6 0x19fc4098737023a 0x3c7408d40438006 0x2754232839b003a) (w 0x2594031890f056e 0x25c401d800b110a 0x10c4b389551272 0x1e243d0835d002e)))) (q (q (q (w 0xa8440987150e6e 0xf9c33f880b1376 0xb400680250006 0x3dc4d240178012) (w 0x204c38a87a10f76 0xf9c15089d91366 0x26ec74684891012 0xd740b6867f1016)) (q (w 0x17440cd401d8006 0xce438a80390116 0x1224404881313b2 0x19fc40589bb1d1a) (w 0x74001835d02da 0x113c6cd864c803b 0x1cdc3d0835d18b6 0x20244d988130e2a))) (q (q (w 0x19fc40589bb0542 0x37c073800307ce 0xee2b481668073 0x141c4b188a31106) (w 0x1cdc08e80e50072 0xdf4001867f1026 0x2400b85b3003a 0xb4012800d0006)) (q (w 0xc0058fb2801b 0x762ef8002802f 0x8ec045835d020d 0x204c38a87370f42) (w 0xc33f880913b2 0x256c00180c701e6 0x95a012c507126a 0x2b6468d84890f76))))) (q (q (q (q (w 0x204c3d0868706ba 0x20244d9880b1376 0xc6201cc0030cfe 0x9401c8923008e) (w 0x256c00185790cfa 0x24016800d0a0e 0xe60918016804b 0x9401c812312a9)) (q (w 0x96006802d0012 0x2eba00ec01d0019 0x258c00e89570166 0x9400680090a0e) (w 0x5ec00b401d8006 0xc00e802d0012 0x1f042644017801a 0x25144b485830022))) (q (q (w 0x2c5c00b846708c6 0x204c39b800d0012 0xc33f88111456 0xc33e8515003a) (w 0x1e9442c400d803a 0xc33f8809015a 0x18c1e34011801a 0x6d4283886310de)) (q (w 0x5e006800910c2 0x21a442d8f1d0009 0x19fc4098715001a 0x3c6a002c2b70006) (w 0x397c2e68ecd0d2e 0x216400286e7055a 0x19fc4098789002e 0x21c4026850710c6)))) (q (q (q (w 0x16cc0da886f0022 0x2400688610006 0xc006803e800b 0xfec006800510ce) (w 0x1600680090006 0x142c00240098a1e 0x46002800d810a 0x1200bc5071a2d)) (q (w 0x9c0e4401d860e 0x13b459140258dca 0x13c207823f15e6 0x19d475e8c9d0712) (w 0x16641bd801d123a 0x15d410b85aa804f 0x3a3430980a90bea 0xd7454a8cf31066))) (q (q (w 0x243402f8f4f1a46 0x1afc1b680ad1136 0xc8c1bd8599004e 0x27642bc80050232) (w 0x9f44088a2b1012 0x4433f880b1376 0x254c00183e70056 0x14287801d0006)) (q (w 0x4640528266804f 0x552016c003000a 0x3b5c02784af1dea 0x22bc01cc6751d7a) (w 0x2abc2ce802d1332 0x26ec13e80271012 0xac008867f1016 0xb201fc00307ce)))))) (q (q (q (q (q (w 0x35fc052846501d6 0x1c543c480050232 0xc008867f1026 0x26ec13e803f17ce) (w 0x16cc33f802b1016 0x3a7c013800307ce 0x9e00480270006 0x9c002817d1261)) (q (w 0x162016c0030056 0x1e2400281191ff6 0xb4c00f88091366 0x204c38a82b705aa) (w 0x29400fc0030cfe 0x345a01fc0110006 0xf0c021c89d0072 0x202400281190646))) (q (q (w 0xc33f88130f12 0x9c2d989231266 0x275465385c0808f 0xc33f88130f12) (w 0x24cc02380010086 0xfc1ab83671256 0xb42d980270006 0x6004800502fa)) (q (w 0x260028027144a 0x7448e821f12a5 0x143c00080090006 0xc8c5654001800a) (w 0x204451580050232 0xd9475b8c471b62 0xc33f880913b2 0xac00289311446)))) (q (q (q (w 0x12004c0030022 0x4004801182fa 0x4640138a27004e 0xd7400f4001800a) (w 0x40d88003014a 0xac0008c210006 0x44002800d0006 0x3422004c0050a1e)) (q (w 0xc0008005060e 0x142c04240018012 0x1428780008013 0x4c4025800e8003) (w 0x12cc2388472801b 0x3af426981fd095e 0x4630d8ed718f2 0xaac0ae81350471))) (q (q (w 0x35544c3401d811a 0x334584402792fa 0x17143d88429093a 0x269c60b8a3f0cf2) (w 0x26ec40987150bb2 0x2ec42cc89b31016 0x33cc3098db10a1e 0x14433f880913b2)) (q (w 0x400185e301a6 0x29a016c0050232 0x3a1c24e852f001a 0x288c0cd8b09069a) (w 0x7541e48015003e 0x1c543c485d9121a 0x36c46798bb11026 0x28ac339880913b2))))) (q (q (q (q (w 0x62c07c86871022 0x2a54441802d10ea 0x14433f880b1376 0x143c08c85df01a6) (w 0x1400180010bc6 0x43c01185c4801b 0x21d40c5800d0cf2 0x184c4418399005a)) (q (w 0x1afc6798a95134a 0x276440589bb0af2 0x34c028867f1012 0x2ec42cc81190bc6) (w 0x400180050a1e 0x442e0890c801b 0x2e14441883f033e 0x288c0f1835d0b3e))) (q (q (w 0x346df821f18f2 0x1e243d0850f1762 0x34c028867f1026 0x46400080030bc6) (w 0x40018fa1000a 0x60028009000a 0x143c5d84003861a 0x41c58dac800b)) (q (w 0x4015831c801b 0x196430f8e7c8023 0xe2c64b818b01e2 0x56000800d0ab6) (w 0x1f9c58487a10371 0x15fc24e835f06a2 0x14bc0678add04ee 0x3d43278d82803f)))) (q (q (q (w 0x2a7c640861f0f2e 0xe941a684ab202a 0xd4480340238002 0x8fc29b853306be) (w 0x1a545698c81103a 0x8c35d86850d26 0x108400a888f003e 0x16643a18e391ab2)) (q (w 0x4641918983115a 0x1142b883a50bfe 0x400189f30e22 0x406a8436802b) (w 0x27cc28880151232 0x288445640158006 0x12ac29780cf18ea 0x1b6c6f38df51232))) (q (q (w 0x5428889970606 0x24ba004c0090002 0xc7400880091f4e 0x53a004c001062a) (w 0x4667683a51e66 0x4402f80d50709 0x24437898d129a 0x13b420740158002)) (q (w 0x3af433a837b0502 0x178c00fc001193a 0x544cc85d700f2 0x84200ac00b12c2) (w 0xc4c49840238002 0x560158001002a 0x32d2016c59d0099 0x87201fc0090016))))))))) (q (q (q (q (q (q (q (q (w 0x1a0c79684cf0c4a 0x3d3436f86630d26 0x25b42a685ff0dde 0x400a8995007e) (w 0xfe000820e802b 0x2c7e64043802a 0x11e02180150066 0x2a6405e871110b5)) (q (w 0xcc433859d009a 0x540048001007e 0xb9c25a80ce8097 0x17fc6f38df5013e) (w 0x21c4028c6d90cde 0x11c00a80090096 0x2564539890c8013 0x1661298b5a8097))) (q (q (w 0x3e9c02585db1226 0xcc00585cf017a 0x5400480430002 0x14423c4009808e) (w 0x24019800b007e 0x216a004c015008e 0x24001886d1b9a 0x288a00ac0010422)) (q (w 0x1eb2021c92f0bc6 0x2d5c00440478002 0x10e00a804300a3 0x18e2ce85e30099) (w 0x10e00a804310da 0x18e000831500c5 0x1f62b38563011d 0x10c18a806310d9)))) (q (q (q (w 0x101a00ac001002a 0x944037821b07ca 0x16240a48109008e 0x41bb818b01fa) (w 0xf42148b108087 0x3b5c3a18ebd2012 0xd841a983991d56 0x2e146de8bb107d6)) (q (w 0x204c3d08043107e 0x256c4088a2b1366 0x102c2cf888306ee 0x248c557887505d6) (w 0x19fc40483150a1e 0xc6df80010012 0xf600185e3002a 0x36fc28780b31761))) (q (q (w 0x5401e80850bc6 0x31a41f8403d8006 0x1f746928c5b1e7e 0x2145578d670f2e) (w 0x142c1d182eb0816 0x26244af8315125e 0x10e00080090a1e 0x11e00081d71619)) (q (w 0x11c7a08125030d 0x80c76b84af0966 0x176c4c185991d7a 0x22b44cb895f05d6) (w 0xc01e850f0086 0xe43d3403d802a 0x20245578851088a 0x54438802d0cfe))))) (q (q (q (q (w 0x4103803d10da 0x178c01e802c802b 0x5600a803d10da 0xbac20580bb01a1) (w 0x27644d9880b1376 0x19fc4088a2b1012 0x2acc1088924805b 0xb407f85d712ce)) (q (w 0x276417586bf01d2 0x4004867f1012 0x220c1ba81e08073 0x40e6800b000e) (w 0x38d40768c1f03c6 0x368400d80db00aa 0xbac205859f023a 0x26cc40987370f12))) (q (q (w 0x54004867f1012 0x17a43da40078002 0xafc076828309d2 0x3cfc6d0801b00ba) (w 0x175c2cf811d158a 0x1cdc3c482eb0816 0x3df44088a2b1026 0x433f88091366)) (q (w 0x540038009007b 0x25c400f837c800f 0x1c32003c039000e 0x16f44ac401f8cd2) (w 0x2b6c5598e8f05e6 0x204c3c48687074a 0xe633f880913b2 0x1c243b48f2500d9)))) (q (q (q (w 0x99406e8e350087 0x4746d0801b02d6 0xe406c803b1106 0x8c4ad8923025a) (w 0x102c34f859d0016 0x1cdc3c487a105d6 0x19fc40489b31026 0x10bc13740398012)) (q (w 0xfb417985e7057a 0xe9456d8dd71d1e 0x1e243d086870bae 0x276440589bb1026) (w 0x40202ec67f1012 0x3a42031c8b1004a 0x15d414284290732 0x18c411f81f50142))) (q (q (w 0x9c4c380c50c06 0xdd401d81e1109a 0x40e6859d0206 0x112c126823c804f) (w 0x3746d0826507ba 0x1c408e8363072e 0xbac2058063004e 0x26cc40589bb0f42)) (q (w 0x1742eb87371212 0x19fc40488130072 0xe8c55440278012 0x2433f802717d2) (w 0x7840ba823e804f 0xb0c6b782e880bb 0xd34188825100ba 0x11dc2fa83991d1a)))))) (q (q (q (q (q (w 0x24a46aa837b009e 0x40e680090bae 0x24cc01281b080bb 0x2024011802700ba) (w 0x202c4dd88130e6e 0x5401c84450cfe 0x46428a4007800e 0x2aa013c00b002a)) (q (w 0xfbc090834d0262 0x3a3c0c887970e5a 0x40c2b883a5115a 0x30448440398002) (w 0x233445688490746 0xe44cb8f610076 0x8fa01cc95f0a9e 0x196c6e9813d0e1a))) (q (q (w 0x36046fd8847103a 0x1b947b0813f068e 0xe941d18997115a 0xfe202ec0010732) (w 0x10b401cc039190e 0x54005800912be 0x9c0e682c700ba 0x172a031c001000e)) (q (w 0x40c0fd82e90cbe 0xd8c188888f1296 0xe42d28429069a 0x35541bd85f50002) (w 0x17403189830b32 0x2c0e68009058e 0x40138015000e 0xe6011892e804f)))) (q (q (q (w 0x1c0a003c007004e 0x9e175840b0d6a 0x9c3b2800b12b5 0x6c80883d500d6) (w 0x1cdc6d0826502d6 0x19fc40489b31026 0x9e00380150012 0x14fa02ec00b1761)) (q (w 0x2e6c16680e10146 0x1f46d086f900aa 0x256445180d101fe 0x102c005895b1246) (w 0x26cc40589bb05d6 0x2044515880913b2 0x176435f80090cfe 0x3a401640638ae2))) (q (q (w 0xb633f880913b2 0x9c00385e300c5 0x87c5d84063802a 0x167400580d91246) (w 0x18c01380070bc6 0x18e08c8cb4804f 0x17ca036c00b002a 0x4847c3872d0c26)) (q (w 0xf9c110406f874a 0x5408c82eb00e3 0x18740074081800e 0x138445e86490a4e) (w 0x154c0ae80970562 0x24bc37c8095034e 0x16643a180470102 0x257c00385db1306))))) (q (q (q (q (w 0x25b406b854f0016 0x4081802700da 0x1be343806e80db 0x5d2040c5390649) (w 0x4f44a5823f19ae 0x37ec40e852d0276 0xf1403e8599008e 0x432e86590e86)) (q (w 0x252c21f80f4810b 0x9c41a5813905e2 0x14bc2fa83fd19ae 0x18742c986410c92) (w 0x196432f8085099e 0x27fc37c8599008e 0xf14040896d00fa 0x24bc3a18571115a))) (q (q (w 0x260c036888f00de 0x2c4af806b0bb6 0x9c0048015000e 0x1cb44da872f1376) (w 0x30c40e40478002 0x187411f8dfb108e 0x26cc02382470c3e 0x1d0c2cc872d136a)) (q (w 0x25b42b888ad00fa 0x260c036888f0102 0x2c4af80070bb6 0x11e00080270012) (w 0x212427080211941 0x25b437c80471212 0x15c445683c50102 0x223c037892f0e86)))) (q (q (q (w 0x1ac2ed898300da 0x54003800b12be 0x35c00080270012 0x1b4447808112da) (w 0x257c00385db1306 0x8601380090016 0x844cb821f0441 0x176c4c1811905d6)) (q (w 0x2c4af8007002a 0xc040294007804e 0x453840158002 0x216406a87a68043) (w 0x400a84450042 0x542f18052802b 0x3540024021800e 0x542ce804d0002))) (q (q (w 0x1c01080150bc6 0x2c088890c800b 0x204451588091366 0x243c33f88130e6e) (w 0x2432002c007000a 0xba200ac5e30016 0x7d430f834d138a 0x13c2fa823f1d1a)) (q (w 0x242ce8913010e 0x40e6810306ea 0x2f6410889068043 0x17d448e8e8d0042) (w 0x175c6848087004a 0x202c4dd8507121a 0x1a7c2ce81cd0cfe 0x40028009000e))))))) (q (q (q (q (q (q (w 0xc02002c007002a 0x35402e80158002 0x2462002c001000a 0x400280070602) (w 0x408181048043 0x257c2ed8020804b 0x246406a89830016 0x160008005000e)) (q (w 0x1e000801f0049 0x3e6467e86610121 0x1b841bb80070c22 0x12003c001000a) (w 0x27da00fc001041e 0xcc33e851100d2 0x2572010c01f000a 0x2cfc63d8ccd00b6))) (q (q (w 0x2f8c4518a490836 0x176c4ad81e90816 0x1c2778882804b 0x176c03f816b004a) (w 0x2c23c866f0012 0xcc00f80510042 0x3f244444025800a 0x22a456280070f66)) (q (w 0x1cdc557879f0fce 0x4846b3872d0e6a 0x19c4b3806b1962 0x19bc2848025008a) (w 0x19f4004800b08f2 0x7c00280330816 0x952003c02100a2 0x1c489801f0016)))) (q (q (q (w 0x24a2003c0050066 0x7c31685db017a 0x1c00280330016 0x29943ee40078002) (w 0x173c00240098afe 0xbea002c001000e 0x63410d40079b9a 0x1ec128400b8002)) (q (w 0x405e401f80e6 0x9600082ca8043 0x40a013c00105d1 0x416240458002) (w 0x13600082c0808f 0xe2a027c00106fd 0x410340518002 0x176000849080b7))) (q (q (w 0x173a034c00106dd 0x4271406b8002 0x1be00084f280db 0x150a039c00101d9) (w 0x42c8407b8002 0x1fe00085ee80fb 0x1842040c0010c1d 0x401840858002)) (q (w 0x21e00084008063 0x252045c00101c5 0x433d408d8002 0x2460008374811f) (w 0x72a04ac0010629 0x40e140978002 0x28600083cc813f 0x272000c0010759))))) (q (q (q (q (w 0x15e05b80b500ae 0x160c1f880b10241 0x2cd44e687970e5a 0x177c050409d874a) (w 0x16c003886c8143 0x4405f40078006 0x46175840b04be 0x34947be84a10ee5)) (q (w 0x27344e785830526 0x53c04e824504d6 0x24bc6768e95074a 0x16e175840b1312) (w 0x1c02d802d0021 0x46001886c800f 0x246202dc01500bd 0x1c02d809d802a))) (q (q (w 0x28ac4c0908880b7 0x202440889bb13b2 0x24442e8867f1016 0x540028687120e) (w 0x1c04e805b000e 0x7cc4324007807e 0x324202dc0330a22 0x1401589790a1e)) (q (w 0x1c043802b10da 0x4641758220813b 0x26435b87b48147 0xca44ca40999a4a) (w 0xac70b40a5800a 0x1d7c4bb40a7800a 0x1d92054c28d06be 0x50a055c3a9073e)))) (q (q (q (w 0x347c6a886051b1e 0xb8c017808b001a 0x9c2ad867903ba 0xbe002804d00a2) (w 0x198c6c781ef001d 0x181c2a4800d0cc2 0x19e4028855b005e 0xbe3478c8a801b)) (q (w 0x1cc45158a810131 0x1e6c3cf900f13b2 0xbc3b281b90f2e 0x2a405580a90efe) (w 0xbe4c48949096e 0x464053800d1305 0xac017888f008a 0x29401589190a2a))) (q (q (w 0x2fc497400d8232 0x1c04e80a3001a 0x36c41ea8268801b 0x28ac339880913b2) (w 0x202c4dd86871022 0x2764017c0e90cfe 0x146191867f1012 0x144bc85e113ed)) (q (w 0x177c497405180a2 0x1c028808b924e 0xba028c005001a 0x20244d989d91b36) (w 0x184090402f8cfe 0x1d9480886b50e06 0x20ac1a987370e26 0x28044d28c81105e)))))) (q (q (q (q (q (w 0x4a43ee40618d0e 0x2665bf84ad0afe 0x2c6425284a11035 0x27044a48cf30132) (w 0x1a1c4bc8e2f1402 0x426c4c14099800a 0x642ea884904a2 0x160c384812b0982)) (q (w 0x28ac80886b50afe 0x20ac41687370e26 0x1cf45bd8099105e 0xe7c74c88ad0ed6) (w 0x26244a480610756 0x223c5ab89191402 0x1434389791c5e 0xbc4bc90051922))) (q (q (w 0x1c028808b000a 0x16c006c005001a 0x1640254019800a 0x1ac03b402f85d6) (w 0x64286802f0066 0x33ac0068033000e 0x140068033000e 0x3617d886c800f)) (q (w 0x58a00ccc111329 0x6600280190056 0x2122017c67f1329 0x13c01588ad1886) (w 0x1cb44048b17005e 0x342b880190f4a 0x17c48c4019812a 0x8c00c8025005f)))) (q (q (q (w 0x1c04a8515000e 0xcd41b590be8033 0x27045fe8a17142a 0x1a1c29c86ad1a9a) (w 0x13e01180068097 0x2541f380a110d9 0x146002804f000e 0x359c65d8de1137d)) (q (w 0xbac20586871382 0x2c5c05d872c80b3 0x42c0a988491306 0x2340c78b6106e6) (w 0x127402c405b808a 0x1a7c02d852f0472 0x223c2b888ad1576 0x102c4c489790096))) (q (q (w 0xb428a800505d6 0x64003809500a2 0x948294019809e 0x1c00c804f000a) (w 0xb40128918805b 0x1c01080070032 0x25e4015897a800f 0x174c0a84019800a)) (q (w 0x86019896712ca 0xb600387251249 0xb448780010029 0x1c010402d800e) (w 0x1c016896d000a 0x140038a468043 0xb43d28966805b 0x1c4b6867f1012))))) (q (q (q (q (w 0xb4012890e805b 0x26a016c021000e 0x840168033021a 0x1e002800712ca) (w 0x2d5c00385090031 0x11f4002807a8043 0x1400380210a0e 0x141c23e80228043)) (q (w 0x140038021124e 0x25e428480068043 0x1e2010c0050042 0xbcc74885bd1566) (w 0x1e2402f83a5195e 0xb640489d91026 0x1c0168b5721c5 0x8c00b80050cfe))) (q (q (w 0x5e0028007002a 0x5448c81892151 0x2d5c4ca402d800a 0x8c4978007005a) (w 0x5e00b80151232 0x5a016c0210bbe 0x1c01680211b5e 0x42003c0070a12)) (q (w 0x10544bc4011807e 0x5e0028865000a 0x38d4010c6b500e5 0x167c08e81210036) (w 0x26cc40987370f12 0x255a016c67f1012 0xb44b285d70a0e 0x244400c8017000a)))) (q (q (q (w 0x5e002840b12f2 0x5c006802b006d 0x174400b400d810e 0x3c2b58080805b) (w 0x1b6c0368f99019e 0x1e5c76a400f99f2 0xe8c34e8aaf1ece 0x22b444790ab006f)) (q (w 0x265c36d800f00fe 0x6c039404b800e 0x2abc7b3872d199a 0x12c4ca4037806e) (w 0x1834006802d1232 0xfba006c017005a 0x222025c3530736 0x143c436404f8862))) (q (q (w 0x141c1994051805a 0xb4028860c80b3 0x2b5c5a44051802e 0x16e01b81ed1476) (w 0x168a02fc4c11ea5 0x1fa404f8057090e 0x1f9c3ef87e10e42 0x1d242fb8eab098a)) (q (w 0x12452a812b0e3a 0xd841f484bf1dba 0x297c3cb40498742 0xe8429a8a551e4a) (w 0x3c9202bc05f1892 0xf3c52a85f9164e 0xe8402f804900ae 0x212024c5971892)))))))) (q (q (q (q (w 0x63404982a301f6 0xddc0248849112a 0x359c0b5805b115a 0x5c205850712da) (w 0x1444cb8989001a 0x15e003802d1232 0x16e4568ce72155 0xd43de85f91379)) (q (w 0x9fa01ac53906c6 0x1fac1f985a30486 0x1204411881f0f42 0xd42fb89bd0d56) (w 0x33941d0853906c6 0x13c6b3816b0092 0x16c0af90ab0b2e 0x5c2058057111e))) (q (q (w 0x24640288989001a 0x5c3068445005a 0x21c2006c015005a 0x5e0028007185a) (w 0x16040f0832f00e5 0x474090801b00aa 0xa444980450122 0x1c40987370f12)) (q (w 0xb679287648053 0x6c06e85810085 0x474025812104ca 0x26644c884450052) (w 0x204c39b87a10056 0x5c33f894f000e 0x14003840b123a 0x3e7c11c807c802f)))) (q (q (q (w 0x17401340299c12 0x13b4014821703ea 0xa61b88045008e 0xc40f084991a25) (w 0x25c20e89930122 0xdc4014807504a2 0xddc014c005008a 0x219c0158f6510a2)) (q (w 0x34001884f0006 0x19fc2cf80588063 0x14c01580870062 0x3a12015c017088a) (w 0xe002802b0006 0xa61bb808f0051 0x1604141802d1089 0x5ac132801b0106))) (w 0x222408083770242 0x1e243d0807912fe 0xae33f88130e6e 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1008906929965891625),(1,9150404782216934916120),(2,229),(3,127),(4,53332488413222),(5,9408776313736076075144),(6,136346354589736),(7,17114833055),(8,8053391384),(9,15101280465),(10,1499176),(11,1144014369030938664),(12,16644014180),(13,18790686725),(14,56825896815999336691409032),(15,110510717673609),(16,12617870199387311882244),(17,1581096),(18,1581239),(19,103366039732372),(20,9408879919617384095784),(21,347126233641299991717524564428298381393945),(23,136351656673334),(25,2040039),(27,29318886388636701576863750),(28,136347495432232),(29,140202833338525),(30,37783396411912299141726233),(31,2039848),(32,1148557009844887672),(34,1286293),(38,1499315),(49,136352864411673),(51,16710942792),(52,12953559214),(55,140204712886465),(56,1116992773347090473),(57,2435096330065307287556),(60,126452159684710),(70,12953559197),(92,980542206775998777279083962372),(128,792351144206987336039570792473),(139,3568289390562456733461773799184536994226585631),(162,1035953271506673728),(189,4612231012262926155801),(194,1026930673116053545),(273,140203236048967),(274,1860174679707017271),(280,311992928758686608703401328670),(295,9408708775685859410080),(306,66524816007215),(343,11879456808),(480,1148544913673281576),(517,1491011),(556,126459138613289),(574,125357748330537),(600,1026906485067948060),(631,68725986828317),(704,207261632897031),(719,207266331238429),(811,292764214429294599),(859,119996218070693340279676946),(901,1842008532686258180),(917,1148524020469325969),(922,3514649),(923,3547417),(931,3547423),(942,3481897),(964,3547447),(976,3547457),(990,262470492148165809933201719312),(997,3514711),(1065,126459139006505),(1193,1026930678418055222),(1241,3383639),(1275,8053653528),(1281,140203236532443),(1284,125357815267352),(1301,3514721),(1330,27716411430),(1332,2398324453952106733576),(1358,227056063799337),(1377,193522435891291),(1419,153934379556881),(1469,100615985537171),(1474,1441187618913329169),(1575,9150485859658302169097),(1581,1441220604597854239),(1615,1117019159478968361),(1682,23623114829),(1694,6510313554),(1715,8389402715),(1737,125352446287913),(1758,1441187619047546897),(1791,188037292548134),(1810,12027736547755672788998),(1825,252559716987521837668862312452),(1830,77078319199902630703136940),(1880,1143983582638546985),(1938,1441220604597739537),(1987,8781690544688220807176),(2005,1117018059967111209),(2015,1144039658134380585),(2034,7674633752569565028488),(2041,140204712976577),(2056,153934379556871),(2089,1026920778719215657),(2109,123158792175712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2730340 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xb640489b30449 0xae33f840b0056 0x3742c08e431bfd 0x47409082650036) (w 0x1e24205802b0063 0x20244d988130e6e 0x5ec487402b8cfe 0xbc48a84450a0e)) (q (w 0xc00b800d0056 0xf401d89668057 0x1e4444810112b2 0x204c3d0800d005a) (w 0xc01580170cfe 0x1e24205800d0062 0x20244d988130e6e 0xac4a980030cfe))) (q (q (w 0x460088003800a 0xe8c01b86571f0d 0xae277888e802f 0x22b400789950052) (w 0x260c008861b002e 0x265c2058919001a 0x42007c0070006 0x29a2007c00f00c6)) (q (w 0x141c14382af189e 0x280c00988ad0c92 0x246430d83c10dca 0x25b44cb800d1306) (w 0x1c0088003001e 0x24ca001c03f002a 0x3600380030046 0x241c33f802d0289)))) (q (q (q (w 0x8c002800d0006 0xfc00a80030072 0xc0038fbe8007 0x28244ab400d800a) (w 0x177c001400f800a 0x2a007c00f13ee 0x3ac2005c4df003e 0x1c001897d001a)) (q (w 0xb4429400d800a 0x414c00280030cfe 0x1a2008c0050006 0x4e39581991fca) (w 0x3200ac4b10005 0x46403840118022 0x5e001800f0a1a 0x68c158801d049d))) (q (q (w 0x2c5c090884900aa 0x76001808d008a 0x14140f182231305 0x7e4d98a65153a) (w 0xc286801d0e5a 0x260c0f48008803b 0x26540378ff30a5e 0x3932004c003125e)) (q (w 0x1a7c1208c9f000a 0x8e002800312f2 0x14142be85d51c49 0x2e43c387cb1456) (w 0x212415889890046 0x8e002800312f2 0x14e401180131159 0x1adc38587ab0012))))) (q (q (q (q (w 0x212406e805509be 0x404400d811d0242 0x24bc00e888f162e 0xc007800d0a1a) (w 0x1cb400f80028013 0x143420580170012 0x442868919001a 0x82004c01120f6)) (q (w 0xc808811d0036 0x19f42ef80188023 0x26cc00840138006 0x19fc40987371012) (w 0xc6c98141001e 0x167c00a4011800a 0x14008867f0026 0x600180090002))) (q (q (w 0x4628680411329 0x5842c184a30f79 0x26cc29a87470fba 0x359c2808d3d0f9a) (w 0x6c03984e90196 0x448088b17023a 0x3428689491312 0x45a009c003001e)) (q (w 0x160c5618d25093e 0x1e7c3f3850518b6 0x1cb439a87371366 0x25244c480110026) (w 0x2122009c00d0a1a 0x14345bd800b162e 0x9b410940158006 0xd4c0138231036e)))) (q (q (q (w 0x36f45c28f25069a 0x1ccc39a875d0f3e 0x21240328291002a 0x4c4568b7b0016) (w 0x1341758141008a 0x442868989001e 0xac0038003001a 0x400680110a1a)) (q (w 0x9449740078012 0x1c83d400b8a1a 0x600480010016 0x1e001800508fa) (w 0x1c4af818500cd 0x600280030002 0x11f44af40078a0e 0xc00080070a12))) (q (w 0x178c0014001800a 0x1422c8002800f 0x3eac00140098066 0x40038009000a) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h11 h16 h28 h43 h44 h47 h52 h58 h59 h64 h81 h92 h106 h107 h108 h120 h122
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,Z982,(R u92 Z1649 92),(R u120 Z2791 120)⟩,⟨⟨Z185,Z3948,Z185,Z185⟩,(R u85 Z1170 85),(R u37 Z1906 37),(R u108 (R u92 Z3088 92) 108)⟩,⟨⟨(R u106 Z503 106),Z4047,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u92 Z1422 92),(R (R (R (R u43 (R Z2193 u11 11) 43) u44 44) u47 47) u59 59),Z3319⟩,⟨⟨Z772,Z4149,Z772,Z772⟩,Z1540,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3574⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1038 u116 116),(R u106 Z1755 106),(R u120 Z2840 120)⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,Z1219,(R u37 Z1961 37),Z3168⟩,⟨⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z4066,(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44)⟩,(R u92 Z1438 92),(R u101 Z2310 101),Z3399⟩,⟨Z816,Z1558,(R u52 Z2554 52),Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3909,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R Z1813 u107 107),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z401,Z3999,Z401,Z401⟩,(R u121 Z1265 121),Z2020,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z671,Z4089,Z671,Z671⟩,(R u85 Z1484 85),Z2358,Z3462⟩,⟨Z903,Z1579,Z2636,Z3696⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,(R u85 Z1112 85),(R u37 Z1873 37),(R u121 Z2939 121)⟩,⟨⟨Z465,Z4027,Z465,Z465⟩,(R u92 Z1325 92),(R u120 Z2057 120),(R u120 Z3295 120)⟩,⟨⟨(R (R (R Z746 u11 11) u16 16) u47 47),Z4112,(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z746 u11 11) u16 16) u47 47)⟩,Z1515,Z2411,Z3517⟩,⟨(R Z934 u81 81),Z1599,(R u52 Z2663 52),Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u37 (R u1 Z1677 1) 37),(R u120 Z2795 120)⟩,⟨⟨Z284,Z3954,Z284,Z284⟩,Z1187,(R u37 Z1913 37),(R u57 Z3111 57)⟩,⟨⟨Z539,Z4051,Z539,Z539⟩,(R u92 Z1426 92),(R u108 (R u106 Z2261 106) 108),Z3325⟩,⟨⟨Z776,Z4156,Z776,Z776⟩,Z1544,(R u108 Z2466 108),Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),Z1765,Z2850⟩,⟨⟨Z344,Z3974,Z344,Z344⟩,(R u120 Z1223 120),(R u101 Z1986 101),(R Z3183 u58 58)⟩,⟨⟨(R Z639 u5 5),Z4072,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u92 Z1442 92),(R u101 Z2320 101),Z3418⟩,⟨Z822,Z1562,(R (R Z2588 u116 116) u122 122),Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3915,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),Z1825,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z405,Z4006,Z405,Z405⟩,(R u121 Z1277 121),(R Z2034 u56 56),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z702,Z4097,Z702,Z702⟩,(R u85 Z1493 85),Z2365,Z3488⟩,⟨Z922,Z1584,(R Z2643 u116 116),Z3721⟩⟩,⟨⟨⟨Z160,Z3934,Z160,Z160⟩,(R u21 Z1132 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121)⟩,⟨⟨Z476,Z4032,Z476,Z476⟩,(R Z1339 u122 122),(R u57 (R u43 Z2080 43) 57),Z3300⟩,⟨⟨Z751,Z4135,Z751,Z751⟩,Z1519,Z2418,Z3524⟩,⟨Z945,Z1608,(R u37 (R u21 Z2719 21) 37),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u52 Z1008 52),(R u101 (R u65 Z1703 65) 101),Z2804⟩,⟨⟨Z290,Z3959,Z290,Z290⟩,Z1199,(R u101 Z1936 101),(R u121 Z3132 121)⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R u92 Z1430 92),(R u108 (R u106 Z2265 106) 108),Z3333⟩,⟨⟨Z807,Z4160,Z807,Z807⟩,Z1548,(R u108 Z2479 108),Z3611⟩⟩,⟨⟨⟨Z87,Z3895,Z87,Z87⟩,(R u21 (R Z1059 u5 5) 21),(R u43 Z1782 43),(R u120 Z2887 120)⟩,⟨⟨Z372,Z3980,Z372,Z372⟩,(R u120 Z1228 120),(R u101 Z1996 101),Z3200⟩,⟨⟨Z648,Z4077,Z648,Z648⟩,(R u92 Z1446 92),Z2332,Z3434⟩,⟨(R u21 (R u1 Z842 1) 21),Z1569,(R (R Z2593 u116 116) u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3919,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u108 Z1846 108),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z440 65),Z4017,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1305,Z2046,Z3260⟩,⟨⟨Z717,Z4101,Z717,Z717⟩,Z1503,Z2369,Z3496⟩,⟨Z926,Z1588,(R u52 Z2649 52),Z3737⟩⟩,⟨⟨⟨Z173,Z3939,Z173,Z173⟩,(R u21 Z1143 21),(R u101 Z1892 101),(R u121 Z3027 121)⟩,⟨⟨Z491,Z4036,Z491,Z491⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u108 (R u106 Z2144 106) 108),(R u120 Z3305 120)⟩,⟨⟨Z759,Z4140,Z759,Z759⟩,Z1529,(R Z2430 u107 107),Z3547⟩,⟨Z962,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3813⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,(R u92 Z1020 92),Z1750,(R Z2829 u56 56)⟩,⟨⟨(R Z298 u69 69),Z3964,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1215 120),(R u101 Z1941 101),(R u121 Z3144 121)⟩,⟨⟨Z565,Z4062,Z565,Z565⟩,(R u92 Z1434 92),(R u37 Z2281 37),Z3351⟩,⟨⟨Z811,Z4167,Z811,Z811⟩,Z1553,(R u121 Z2516 121),Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3901,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),Z1797,(R u120 Z2894 120)⟩,⟨⟨Z391,Z3987,Z391,Z391⟩,(R u57 Z1242 57),(R u101 Z2000 101),(R Z3207 u122 122)⟩,⟨⟨Z656,Z4085,Z656,Z656⟩,(R u85 Z1475 85),Z2345,Z3445⟩,⟨Z894,Z1573,Z2607,Z3668⟩⟩,⟨⟨⟨Z147,Z3924,Z147,Z147⟩,(R u85 Z1108 85),(R u108 Z1855 108),(R u121 Z2935 121)⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,(R (R Z1314 u28 28) u58 58),(R u120 Z2051 120),Z3291⟩,⟨⟨Z721,Z4107,Z721,Z721⟩,Z1511,(R u106 Z2373 106),Z3505⟩,⟨(R Z930 u81 81),Z1595,(R u52 Z2656 52),Z3749⟩⟩,⟨⟨⟨Z179,Z3944,Z179,Z179⟩,(R u85 Z1157 85),(R u101 Z1898 101),(R u121 Z3040 121)⟩,⟨⟨(R u106 Z498 106),Z4042,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u92 Z1372 92),(R u108 (R u106 Z2156 106) 108),(R u120 Z3310 120)⟩,⟨⟨Z767,Z4145,Z767,Z767⟩,Z1536,Z2435,Z3566⟩,⟨Z971,(R u92 Z1638 92),Z2771,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z983 u81 81),Z1656,(R u120 Z2792 120)⟩,⟨⟨Z186,Z3949,Z186,Z186⟩,(R u85 Z1171 85),(R u37 Z1907 37),(R u108 (R u92 Z3097 92) 108)⟩,⟨⟨(R u106 Z504 106),Z4048,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u92 Z1423 92),(R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59),Z3321⟩,⟨⟨Z773,Z4151,Z773,Z773⟩,Z1541,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),(R u106 Z1756 106),(R u120 Z2841 120)⟩,⟨⟨Z335,Z3969,Z335,Z335⟩,Z1220,(R u37 Z1962 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4067,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u92 Z1439 92),(R u101 Z2311 101),Z3412⟩,⟨Z817,Z1559,(R Z2566 u58 58),Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3910,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R Z1817 u107 107),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z402,Z4001,Z402,Z402⟩,(R u121 Z1268 121),Z2022,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z677,Z4090,Z677,Z677⟩,(R u85 Z1487 85),Z2359,Z3463⟩,⟨Z904,Z1580,Z2639,Z3716⟩⟩,⟨⟨⟨Z156,Z3931,Z156,Z156⟩,Z1129,(R u37 Z1876 37),(R u121 Z2940 121)⟩,⟨⟨Z470,Z4028,Z470,Z470⟩,(R u92 Z1326 92),Z2059,Z3297⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z4113,(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,Z1516,Z2412,Z3519⟩,⟨Z936,Z1600,(R u52 Z2667 52),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R u37 (R u1 Z1678 1) 37),Z2796⟩,⟨⟨Z286,Z3955,Z286,Z286⟩,Z1190,(R u101 Z1932 101),(R u57 Z3112 57)⟩,⟨⟨Z541,Z4052,Z541,Z541⟩,(R u92 Z1427 92),(R u108 (R u106 Z2262 106) 108),Z3327⟩,⟨⟨Z804,Z4157,Z804,Z804⟩,Z1545,(R u108 Z2467 108),Z3601⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1052 21),(R u43 Z1770 43),Z2851⟩,⟨⟨Z346,Z3975,Z346,Z346⟩,(R u120 Z1224 120),(R u101 Z1987 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4073,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1443 92),(R u101 Z2322 101),Z3420⟩,⟨Z823,Z1563,(R (R Z2589 u116 116) u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3916,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R u52 Z1828 52),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u1 Z411 1),Z4011,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1280 121),(R u120 Z2043 120),Z3247⟩,⟨⟨Z705,Z4098,Z705,Z705⟩,Z1496,(R u106 Z2366 106),Z3489⟩,⟨Z923,Z1585,(R Z2644 u116 116),Z3722⟩⟩,⟨⟨⟨Z161,Z3935,Z161,Z161⟩,(R u21 Z1133 21),(R u101 Z1889 101),(R u121 Z2944 121)⟩,⟨⟨(R Z481 u42 42),Z4033,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1341,(R u121 (R u106 Z2096 106) 121),(R u120 Z3301 120)⟩,⟨⟨Z753,Z4136,Z753,Z753⟩,Z1520,Z2424,Z3525⟩,⟨Z954,(R (R Z1627 u16 16) u28 28),(R u37 (R u21 Z2720 21) 37),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1010 u28 28),(R u101 (R u65 Z1704 65) 101),Z2806⟩,⟨⟨Z291,Z3960,Z291,Z291⟩,(R Z1205 u56 56),(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨⟨Z550,Z4058,Z550,Z550⟩,(R u92 Z1431 92),(R u108 Z2266 108),Z3337⟩,⟨⟨Z808,Z4161,Z808,Z808⟩,Z1549,Z2485,Z3612⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,(R u85 Z1060 85),(R u43 Z1783 43),(R u120 Z2888 120)⟩,⟨⟨(R Z374 u16 16),Z3981,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1229,(R u101 Z1997 101),Z3204⟩,⟨⟨Z650,Z4078,Z650,Z650⟩,Z1447,Z2333,Z3436⟩,⟨(R u21 (R u1 Z847 1) 21),Z1570,Z2594,Z3663⟩⟩,⟨⟨⟨Z139,Z3920,Z139,Z139⟩,(R u85 Z1105 85),(R u108 Z1849 108),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z443 65),Z4018,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2047 120),Z3261⟩,⟨⟨Z718,Z4102,Z718,Z718⟩,Z1504,Z2370,Z3500⟩,⟨Z927,Z1589,(R u52 Z2650 52),Z3742⟩⟩,⟨⟨⟨Z174,Z3940,Z174,Z174⟩,(R u21 Z1144 21),(R u101 Z1894 101),(R u121 Z3029 121)⟩,⟨⟨(R u106 Z492 106),Z4037,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u108 (R u106 Z2145 106) 108),Z3306⟩,⟨⟨Z762,Z4141,Z762,Z762⟩,Z1530,(R Z2431 u107 107),Z3551⟩,⟨Z967,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1023 92),(R u106 Z1752 106),(R u120 Z2837 120)⟩,⟨⟨Z300,Z3965,Z300,Z300⟩,Z1216,Z1957,(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z586 u11 11) u16 16) u28 28),Z4063,(R (R (R Z586 u11 11) u16 16) u28 28),(R (R (R Z586 u11 11) u16 16) u28 28)⟩,(R u92 Z1435 92),(R u37 Z2284 37),Z3384⟩,⟨Z812,Z1554,(R Z2537 u81 81),Z3616⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3902,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1068 85),Z1798,(R u120 Z2899 120)⟩,⟨⟨Z392,Z3989,Z392,Z392⟩,(R u57 Z1245 57),Z2009,(R Z3209 u122 122)⟩,⟨⟨Z657,Z4086,Z657,Z657⟩,(R u85 Z1478 85),(R Z2351 u42 42),Z3446⟩,⟨Z897,Z1574,Z2610,Z3670⟩⟩,⟨⟨⟨Z149,Z3925,Z149,Z149⟩,(R u85 Z1109 85),(R u108 Z1859 108),(R u121 Z2936 121)⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,(R u92 Z1316 92),(R u120 Z2053 120),(R u120 Z3292 120)⟩,⟨⟨Z722,Z4108,Z722,Z722⟩,Z1512,(R u106 Z2374 106),Z3506⟩,⟨(R Z931 u81 81),Z1596,(R u52 Z2657 52),Z3756⟩⟩,⟨⟨⟨Z180,Z3945,Z180,Z180⟩,(R u85 Z1166 85),(R u101 Z1901 101),(R Z3050 u107 107)⟩,⟨⟨(R u106 Z500 106),Z4043,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u92 Z1375 92),(R u108 (R u106 Z2158 106) 108),Z3313⟩,⟨⟨Z768,Z4146,Z768,Z768⟩,Z1537,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3569⟩,⟨Z972,(R u92 Z1639 92),Z2773,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z985 u81 81),Z1659,(R u120 Z2793 120)⟩,⟨⟨Z187,Z3952,Z187,Z187⟩,Z1180,(R u37 Z1908 37),Z3105⟩,⟨⟨(R u106 Z505 106),Z4049,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u92 Z1424 92),(R (R (R (R u43 (R Z2195 u11 11) 43) u44 44) u47 47) u59 59),Z3322⟩,⟨⟨Z774,Z4152,Z774,Z774⟩,Z1542,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1045 21),(R u106 Z1758 106),(R u120 Z2842 120)⟩,⟨⟨Z336,Z3972,Z336,Z336⟩,(R u120 Z1221 120),(R u37 Z1970 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4070,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,(R u92 Z1440 92),(R u101 Z2313 101),Z3415⟩,⟨Z818,Z1560,Z2577,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3911,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),Z1818,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z403,Z4003,Z403,Z403⟩,(R u121 Z1271 121),Z2026,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z678,Z4091,Z678,Z678⟩,(R u85 Z1488 85),(R u106 Z2361 106),Z3465⟩,⟨Z906,Z1582,(R Z2641 u116 116),Z3718⟩⟩,⟨⟨⟨Z158,Z3932,Z158,Z158⟩,(R u21 Z1130 21),(R u37 Z1878 37),(R u121 Z2941 121)⟩,⟨⟨Z471,Z4029,Z471,Z471⟩,(R u92 Z1328 92),Z2064,(R u120 Z3298 120)⟩,⟨⟨(R (R (R Z749 u11 11) u16 16) u47 47),Z4133,(R (R (R Z749 u11 11) u16 16) u47 47),(R (R (R Z749 u11 11) u16 16) u47 47)⟩,Z1517,Z2416,Z3521⟩,⟨Z941,Z1601,(R u37 (R u21 Z2710 21) 37),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R u101 (R u65 Z1692 65) 101),Z2797⟩,⟨⟨Z287,Z3956,Z287,Z287⟩,Z1193,(R u101 Z1933 101),(R u57 Z3117 57)⟩,⟨⟨Z543,Z4053,Z543,Z543⟩,(R u92 Z1428 92),(R u108 (R u106 Z2263 106) 108),Z3328⟩,⟨⟨Z805,Z4158,Z805,Z805⟩,Z1546,(R u108 Z2472 108),Z3608⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1053 21),(R u43 Z1773 43),Z2852⟩,⟨⟨(R Z349 u69 69),Z3978,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1226 120),(R u101 Z1988 101),Z3193⟩,⟨⟨Z645,Z4074,Z645,Z645⟩,(R u92 Z1444 92),Z2325,Z3432⟩,⟨Z828,Z1565,(R (R Z2591 u116 116) u122 122),Z3653⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3917,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u52 Z1837 52),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z434 65),Z4013,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1282 u81 81),Z2044,Z3258⟩,⟨⟨Z706,Z4099,Z706,Z706⟩,Z1500,(R u106 Z2367 106),Z3491⟩,⟨Z924,Z1586,(R Z2645 u116 116),Z3724⟩⟩,⟨⟨⟨Z164,Z3937,Z164,Z164⟩,(R u21 Z1140 21),(R u101 Z1890 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z484 u42 42),Z4034,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1363 u28 28) u59 59),(R u121 (R u106 Z2100 106) 121),Z3303⟩,⟨⟨Z754,Z4138,Z754,Z754⟩,Z1524,Z2428,Z3545⟩,⟨Z956,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1016,Z1712,Z2823⟩,⟨⟨Z293,Z3961,Z293,Z293⟩,Z1213,(R u101 Z1938 101),(R u121 Z3138 121)⟩,⟨⟨Z555,Z4059,Z555,Z555⟩,(R u92 Z1432 92),(R u108 (R Z2274 u107 107) 108),Z3339⟩,⟨⟨Z809,Z4165,Z809,Z809⟩,Z1551,Z2488,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3897,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1062 85),(R u43 Z1785 43),(R u120 Z2889 120)⟩,⟨⟨(R Z377 u16 16),Z3983,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1235,(R u101 Z1998 101),(R Z3205 u122 122)⟩,⟨⟨Z651,Z4079,Z651,Z651⟩,(R u21 Z1449 21),Z2343,Z3437⟩,⟨(R u21 (R u1 Z849 1) 21),Z1571,(R u52 Z2600 52),Z3665⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,(R u85 Z1106 85),Z1851,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1311 u28 28) u58 58),(R u120 Z2049 120),Z3262⟩,⟨⟨Z719,Z4105,Z719,Z719⟩,Z1506,Z2371,Z3501⟩,⟨Z928,Z1591,(R u52 Z2651 52),Z3746⟩⟩,⟨⟨⟨Z177,Z3941,Z177,Z177⟩,(R u21 Z1145 21),(R u101 Z1895 101),(R u121 Z3036 121)⟩,⟨⟨(R u106 Z495 106),Z4038,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1367 u11 11) u59 59),(R u108 (R u106 Z2147 106) 108),(R u120 Z3307 120)⟩,⟨⟨Z763,Z4142,Z763,Z763⟩,Z1532,(R Z2433 u107 107),Z3563⟩,⟨Z969,(R u92 Z1633 92),Z2753,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1026 92),(R u106 Z1753 106),(R u120 Z2838 120)⟩,⟨⟨(R Z326 u5 5),Z3966,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1217 120),Z1958,Z3155⟩,⟨⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),Z4064,(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44)⟩,(R u92 Z1436 92),(R Z2299 u47 47),Z3388⟩,⟨Z813,Z1556,Z2541,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3903,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),Z1801,(R u120 Z2900 120)⟩,⟨⟨Z395,Z3990,Z395,Z395⟩,(R u57 Z1248 57),Z2011,(R Z3210 u122 122)⟩,⟨⟨Z660,Z4087,Z660,Z660⟩,(R u85 Z1481 85),(R Z2354 u42 42),Z3447⟩,⟨Z898,Z1575,Z2613,Z3689⟩⟩,⟨⟨⟨Z150,Z3926,Z150,Z150⟩,(R u85 Z1110 85),(R u108 Z1862 108),(R u121 Z2937 121)⟩,⟨⟨Z460,Z4025,Z460,Z460⟩,(R u92 Z1317 92),(R u120 Z2054 120),Z3293⟩,⟨⟨Z723,Z4109,Z723,Z723⟩,Z1513,Z2375,Z3512⟩,⟨(R Z932 u81 81),Z1597,(R u52 Z2661 52),Z3758⟩⟩,⟨⟨⟨Z183,Z3946,Z183,Z183⟩,(R u85 Z1167 85),(R u101 (R Z1904 u69 69) 101),Z3052⟩,⟨⟨(R u106 Z501 106),Z4044,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1393,(R (R u106 Z2168 106) u122 122),Z3317⟩,⟨⟨Z769,Z4147,Z769,Z769⟩,Z1538,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3570⟩,⟨Z980,(R u92 Z1643 92),(R Z2776 u56 56),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z988 u81 81),(R u37 (R u1 Z1672 1) 37),(R u120 Z2794 120)⟩,⟨⟨Z247,Z3953,Z247,Z247⟩,Z1182,(R u37 Z1912 37),(R u57 Z3106 57)⟩,⟨⟨Z506,Z4050,Z506,Z506⟩,(R u92 Z1425 92),(R u108 (R u106 Z2260 106) 108),Z3323⟩,⟨⟨Z775,Z4153,Z775,Z775⟩,Z1543,(R u108 Z2462 108),Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1048 21),Z1761,Z2849⟩,⟨⟨Z343,Z3973,Z343,Z343⟩,Z1222,(R u101 Z1985 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z621,Z4071,Z621,Z621⟩,(R u92 Z1441 92),(R u101 Z2317 101),Z3417⟩,⟨Z819,Z1561,Z2586,Z3647⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3913,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1080 21),(R u52 Z1824 52),(R u120 Z2909 120)⟩,⟨⟨Z404,Z4005,Z404,Z404⟩,(R u121 Z1274 121),Z2029,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z690,Z4093,Z690,Z690⟩,(R u85 Z1490 85),(R u106 Z2362 106),Z3467⟩,⟨Z920,Z1583,(R Z2642 u116 116),Z3719⟩⟩,⟨⟨⟨Z159,Z3933,Z159,Z159⟩,(R u21 Z1131 21),(R u37 Z1880 37),(R u121 Z2942 121)⟩,⟨⟨Z473,Z4031,Z473,Z473⟩,Z1331,(R u57 (R u43 Z2076 43) 57),(R u120 Z3299 120)⟩,⟨⟨(R (R Z750 u11 11) u47 47),Z4134,(R (R Z750 u11 11) u47 47),(R (R Z750 u11 11) u47 47)⟩,Z1518,Z2417,Z3522⟩,⟨Z944,Z1606,(R u37 (R u21 Z2716 21) 37),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u52 Z996 52),(R u101 (R u65 Z1698 65) 101),Z2799⟩,⟨⟨Z288,Z3958,Z288,Z288⟩,Z1196,(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨⟨Z544,Z4056,Z544,Z544⟩,(R u92 Z1429 92),(R u108 (R u106 Z2264 106) 108),Z3331⟩,⟨⟨Z806,Z4159,Z806,Z806⟩,Z1547,(R u108 Z2473 108),Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1057 21),(R u43 Z1774 43),Z2858⟩,⟨⟨Z360,Z3979,Z360,Z360⟩,(R u120 Z1227 120),(R u101 Z1995 101),Z3198⟩,⟨⟨Z647,Z4076,Z647,Z647⟩,(R u92 Z1445 92),Z2329,Z3433⟩,⟨(R u21 (R u1 Z836 1) 21),Z1566,(R Z2592 u122 122),Z3656⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3918,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R Z1840 u44 44),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z437 65),Z4015,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R u120 Z2045 120),Z3259⟩,⟨⟨Z714,Z4100,Z714,Z714⟩,Z1501,(R u106 Z2368 106),Z3495⟩,⟨Z925,Z1587,Z2646,Z3733⟩⟩,⟨⟨⟨Z172,Z3938,Z172,Z172⟩,(R u21 Z1142 21),(R u101 Z1891 101),(R u121 Z3026 121)⟩,⟨⟨(R u106 Z489 106),Z4035,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u121 Z2109 121),(R u120 Z3304 120)⟩,⟨⟨Z757,Z4139,Z757,Z757⟩,Z1527,(R Z2429 u107 107),Z3546⟩,⟨Z959,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3868,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u92 Z1017 92),(R u106 Z1749 106),Z2824⟩,⟨⟨(R Z296 u69 69),Z3963,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1214,(R u101 Z1939 101),(R u121 Z3143 121)⟩,⟨⟨(R Z560 u107 107),Z4060,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u92 Z1433 92),Z2276,Z3341⟩,⟨⟨Z810,Z4166,Z810,Z810⟩,Z1552,(R u57 Z2490 57),Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3900,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1064 85),Z1788,(R u120 Z2893 120)⟩,⟨⟨(R Z379 u16 16),Z3985,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u57 Z1239 57),(R u101 Z1999 101),(R Z3206 u122 122)⟩,⟨⟨Z654,Z4080,Z654,Z654⟩,(R u21 Z1455 21),Z2344,Z3439⟩,⟨Z883,Z1572,(R u52 Z2604 52),Z3666⟩⟩,⟨⟨⟨Z146,Z3923,Z146,Z146⟩,(R u85 Z1107 85),(R u108 Z1853 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1312 u28 28) u58 58),Z2050,Z3263⟩,⟨⟨Z720,Z4106,Z720,Z720⟩,Z1507,(R u106 Z2372 106),Z3503⟩,⟨Z929,Z1592,(R u52 Z2655 52),Z3747⟩⟩,⟨⟨⟨Z178,Z3943,Z178,Z178⟩,(R u85 Z1156 85),(R u101 Z1896 101),(R u121 Z3038 121)⟩,⟨⟨Z496,Z4041,Z496,Z496⟩,(R u92 Z1369 92),(R u108 (R u106 Z2154 106) 108),(R u120 Z3308 120)⟩,⟨⟨Z766,Z4143,Z766,Z766⟩,Z1533,(R Z2434 u107 107),Z3564⟩,⟨Z970,(R u92 Z1637 92),Z2770,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1029 92),Z1754,(R u120 Z2839 120)⟩,⟨⟨Z331,Z3967,Z331,Z331⟩,(R u120 Z1218 120),(R u37 Z1959 37),Z3158⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4065,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R u92 Z1437 92),(R u101 Z2304 101),Z3395⟩,⟨Z814,Z1557,(R u52 Z2553 52),Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3906,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1810,(R u120 Z2901 120)⟩,⟨⟨Z400,Z3993,Z400,Z400⟩,(R u57 Z1251 57),Z2016,Z3211⟩,⟨⟨(R Z670 u69 69),Z4088,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1482 85),(R u106 Z2356 106),Z3460⟩,⟨Z901,Z1577,(R Z2620 u59 59),Z3694⟩⟩,⟨⟨⟨Z152,Z3927,Z152,Z152⟩,(R u85 Z1111 85),(R Z1867 u116 116),(R u121 Z2938 121)⟩,⟨⟨Z462,Z4026,Z462,Z462⟩,Z1322,(R u120 Z2056 120),Z3294⟩,⟨⟨Z724,Z4111,Z724,Z724⟩,Z1514,Z2379,Z3515⟩,⟨(R Z933 u81 81),Z1598,(R u52 Z2662 52),Z3759⟩⟩,⟨⟨⟨Z184,Z3947,Z184,Z184⟩,(R u85 Z1168 85),Z1905,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z502,Z4045,Z502,Z502⟩,(R u92 Z1421 92),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3318⟩,⟨⟨Z771,Z4148,Z771,Z771⟩,Z1539,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3572⟩,⟨Z981,(R u92 Z1645 92),(R u120 Z2790 120),Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
