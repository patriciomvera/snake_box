import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s2753631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351522422836) (lf 57349) (lf 57349)) (lf 483375) (lf 14027448463) (lf 1859763)) (node (node (lf 1207006484530069517) (lf 15435915366) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12953460905) (lf 9076798002144061472918) (lf 16711950529)) (node (lf 5838659603) (lf 12953559227) (lf 15101321423) (lf 3195205)) (node (lf 55528088969221) (lf 14027382981) (lf 13282196222757368004648) (lf 116557896908816))) (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 123709085573265) (lf 16577781975)) (node (lf 13892706439) (lf 32988906012708) (lf 8255168603) (lf 3260685)) (node (lf 155037179789339) (lf 12953575611) (lf 53332622934048) (lf 3342667)) (node (lf 8412526040113757855906) (lf 630851) (lf 16980484325) (lf 548899))) (node (node (node (lf 1543577607) (lf 17046683715) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 102157552558725185994768402) (lf 68726792364093)) (node (lf 5570224147) (lf 4161159190) (lf 12839366271999406669900) (lf 3260709)) (node (lf 990895282853150860) (lf 1728707) (lf 486445941139456036) (lf 3162463)) (node (lf 127004935774343) (lf 1925339) (lf 17114718415) (lf 1335403))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 8117540287063797563540) (lf 17114833145)) (node (lf 46732801122309) (lf 4228341787) (lf 9298167940976811344076) (lf 3309873)) (node (lf 12953329809) (lf 56630687948871) (lf 56631493189671) (lf 3309933)) (node (lf 97318121824421) (lf 14832738445) (lf 811059) (lf 126455112319016)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597632) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 16040845519) (lf 16712114389)) (node (node (lf 13758505101) (lf 139653412798566) (lf 13758505101) (lf 13758505101)) (lf 434227) (lf 136903762043093) (lf 3187075)) (node (lf 117657878806662) (lf 106115557138605) (lf 17114587355) (lf 3342661)) (node (lf 88255274378863047984037892) (lf 14564253833) (lf 876643) (lf 126453501706256))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 14027432081) (lf 8523849851)) (node (lf 1771031555610981269512) (lf 101716973740181) (lf 16846135515) (lf 3178773)) (node (lf 14698111123) (lf 17114325167) (lf 8302034753247350751392) (lf 3260753)) (node (lf 1368103) (lf 745551) (lf 130307497500845) (lf 14227767331))) (node (node (node (lf 2617368583) (lf 125358553464916) (lf 2617368583) (lf 2617368583)) (lf 7449600047) (lf 14698602707) (lf 68726725247036)) (node (lf 12013707411) (lf 136902151184565) (lf 15101305051) (lf 3227943)) (node (lf 999887088542466190) (lf 55531042021381) (lf 130307497435301) (lf 3342687)) (node (lf 1384489) (lf 6241787981) (lf 131407143362735) (lf 16912449571))) (node (node (node (lf 2751537159) (lf 126458870415456) (lf 2751537159) (lf 2751537159)) (lf 106114751783081) (lf 9003002018649834291348) (lf 2089209)) (node (lf 117110136283283) (lf 12685107379) (lf 53332690001999) (lf 3244349)) (node (lf 319523) (lf 12027736546106338197510) (lf 468430992672604198) (lf 3244399)) (node (lf 101716705222821) (lf 5436465223) (lf 2056437) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 15302393956) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 1712209) (lf 16980549813)) (node (node (lf 918828891648401540) (lf 16913358972) (lf 918828891648401540) (lf 918828891648401540)) (lf 417811) (lf 16711885013) (lf 3260675)) (node (lf 2214764553) (lf 16980123837) (lf 17114587343) (lf 3260743)) (node (lf 125905692598437) (lf 14564335753) (lf 1925347) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 1712273) (lf 8523833403)) (node (lf 7674566190327676371080) (lf 9002857885867424759956) (lf 1810525) (lf 3244315)) (node (lf 14832607393) (lf 7121298999747529801888) (lf 15504023779) (lf 3195219)) (node (lf 6912548903) (lf 1695949) (lf 69826438291503) (lf 15033172003))) (node (node (node (lf 4765048839) (lf 136353669906516) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 51132995625029) (lf 69827243663423)) (node (lf 7748434236364146507923) (lf 136352328261812) (lf 123709890928845) (lf 3244331)) (node (lf 1318945) (lf 15369609413) (lf 1099004218327990436) (lf 3342691)) (node (lf 26940786663433) (lf 7315628109) (lf 16040960209) (lf 98967321215016))) (node (node (node (lf 9740061023700435124228) (lf 138553498501216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702673) (lf 51682885648406) (lf 17114603713)) (node (lf 117110136283269) (lf 9224227824150620029082) (lf 69825364418639) (lf 3162431)) (node (lf 1368227) (lf 13893165191) (lf 1071983720075411622) (lf 3252619)) (node (lf 828755251310133384) (lf 7449731143) (lf 2056439) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 16644571256) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 1513254010252525584) (lf 16712130791)) (node (node (lf 96216999387271) (lf 139654620758136) (lf 96216999387271) (lf 96216999387271)) (lf 837768498751226002) (lf 6376104027) (lf 3178761)) (node (lf 2147647496) (lf 1564735) (lf 53332690051105) (lf 3195211)) (node (lf 99517413499013) (lf 118760544960648) (lf 68726792429613) (lf 12080021539))) (node (node (node (lf 11074183301) (lf 16643981379) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 5704933395) (lf 17114816699)) (node (lf 7674638256168252833928) (lf 4228276247) (lf 53332555767885) (lf 3293473)) (node (lf 846764701211852940) (lf 680003) (lf 55531981545509) (lf 3342675)) (node (lf 6912532487) (lf 1695939) (lf 13503584176538449985582) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 125358687682646) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 50583239802900) (lf 69827176546366)) (node (lf 46732801122323) (lf 4228358203) (lf 139103053717709) (lf 3178801)) (node (lf 1581217) (lf 117111747289221) (lf 61029942616135) (lf 3342697)) (node (lf 468400752277372964) (lf 15906513101) (lf 1007715) (lf 116559507521576))) (node (node (node (lf 9731907717) (lf 15772450916) (lf 9731907717) (lf 9731907717)) (lf 106114751766673) (lf 9076798002144061571270) (lf 2072769)) (node (lf 5838659603) (lf 1423171021246464044) (lf 123710025195735) (lf 3309887)) (node (lf 29140078370853) (lf 127008023109831) (lf 57731273498665) (lf 92368640737296)) (node (lf 368675) (lf 7449731087) (lf 2056419) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 138550545711156) (lf 155653) (lf 155653)) (lf 876591) (lf 14966972615) (lf 1728691)) (node (node (lf 1207006484530044932) (lf 15772467302) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11879653521) (lf 9076798001593970114710) (lf 1843393)) (node (lf 5838659591) (lf 12685107381) (lf 17114603743) (lf 3227973)) (node (lf 55528894341157) (lf 14564253893) (lf 1925227) (lf 117657408552976))) (node (node (node (lf 4630585349) (lf 14362001475) (lf 4630585349) (lf 4630585349)) (lf 4094009357) (lf 14027448465) (lf 2039929)) (node (lf 13892968591) (lf 32988906012692) (lf 6376087579) (lf 3162383)) (node (lf 1269907) (lf 12953575599) (lf 53332622835744) (lf 3178833)) (node (lf 8412490009117514285188) (lf 745549) (lf 15906676941) (lf 1597475))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (lf 3154436111) (lf 14430150867) (lf 68727664902236)) (node (lf 3025491222364862709779) (lf 3355754518) (lf 12839492374438441861196) (lf 3309861)) (node (lf 10805764239) (lf 1859779) (lf 468429893160960036) (lf 3211615)) (node (lf 127005338427527) (lf 1053962173398220994) (lf 16040714415) (lf 1925283))) (node (node (node (lf 7305658333200028598407) (lf 138552827412566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941055115281) (lf 9003002018649834406036) (lf 2089213)) (node (lf 10182981059645083369476) (lf 8254906427) (lf 1826911) (lf 3326257)) (node (lf 15101075617) (lf 47834057990151) (lf 61029808136231) (lf 3342701)) (node (lf 101716168335525) (lf 15906480269) (lf 679987) (lf 11275165736)))) (node (node (node (node (lf 1106053) (lf 14228652116) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 14966972559) (lf 16712114357)) (node (node (lf 11610988677) (lf 16643981419) (lf 11610988677) (lf 11610988677)) (lf 3959857203) (lf 15101272279) (lf 3195139)) (node (lf 2214780949) (lf 12953559221) (lf 140202699579599) (lf 3162439)) (node (lf 88255274414894044026257412) (lf 14564335813) (lf 1007723) (lf 9664552976))) (node (node (node (lf 4630814725) (lf 15301640259) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 14027432081) (lf 8389615707)) (node (lf 2951623176328392572936) (lf 99517816152213) (lf 14832853147) (lf 3227925)) (node (lf 12550627475) (lf 12953559225) (lf 1859683) (lf 3293521)) (node (lf 3154452519) (lf 745539) (lf 9298226494919463764140) (lf 14228414548))) (node (node (node (lf 4764852231) (lf 126458065109076) (lf 4764852231) (lf 4764852231)) (lf 4058562945784431820814) (lf 14430134419) (lf 9335178535360133824700)) (node (lf 10403111059) (lf 136901614280873) (lf 139103053766869) (lf 3309863)) (node (lf 999903581619568790) (lf 11953868503918561476612) (lf 1099008066820260036) (lf 3195235)) (node (lf 26940786663461) (lf 7315529805) (lf 140203773255855) (lf 16912769148))) (node (node (node (lf 1140924421) (lf 15033262176) (lf 1140924421) (lf 1140924421)) (lf 11879702697) (lf 1761367) (lf 17114800321)) (node (lf 12147925125) (lf 16845873339) (lf 69825498701911) (lf 3277117)) (node (lf 417827) (lf 12027736550504384708614) (lf 495453140528185382) (lf 3285391)) (node (lf 101716168319113) (lf 6376005711) (lf 2007267) (lf 139649252048936)))) (node (node (node (node (lf 1335431) (lf 15436611686) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 53331750412305) (lf 16443547861)) (node (node (lf 1215997189231337478) (lf 17046683755) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 12550840499) (lf 16711950553) (lf 3293443)) (node (lf 2147663892) (lf 12685058221) (lf 9371954918371161194702) (lf 3293511)) (node (lf 99517145063557) (lf 118761216065732) (lf 2056427) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 876611) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 1728595) (lf 16980599003)) (node (lf 7674638247921714299016) (lf 9002839869819446395028) (lf 53332555817045) (lf 3277083)) (node (lf 12684796045) (lf 1597507) (lf 1876069) (lf 3227987)) (node (lf 56627600613383) (lf 1679555) (lf 69826438094895) (lf 15033720928))) (node (node (node (lf 10134560903) (lf 138552693194836) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 51132995624981) (lf 69827243532351)) (node (lf 1220629) (lf 136351858458792) (lf 15101305045) (lf 3260715)) (node (lf 6509830161) (lf 15369674949) (lf 9003074083391570215076) (lf 3178857)) (node (lf 57727649128487) (lf 6241755149) (lf 1958097) (lf 12886278184))) (node (node (node (lf 9731907719) (lf 139653010145376) (lf 9731907719) (lf 9731907719)) (lf 106114751766697) (lf 47834259308566) (lf 2072825)) (node (lf 954862087049461892) (lf 1548349) (lf 12913153249393756520526) (lf 3211583)) (node (lf 1466531) (lf 15503909063) (lf 1108012517094375590) (lf 3187075)) (node (lf 828759099802173576) (lf 5302181903) (lf 2023651) (lf 116560312827956)))) (node (node (node (node (lf 873787397950718084) (lf 16913006716) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 15101206735) (lf 16712130775)) (node (node (lf 11745239183) (lf 139654889193596) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 6241869907) (lf 3178765)) (node (lf 1269787) (lf 8523341883) (lf 53332689952801) (lf 3244363)) (node (lf 125906229502117) (lf 118761216065672) (lf 59930162339885) (lf 12080930868))) (node (node (node (lf 13221666949) (lf 16644595832) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 6107619411) (lf 16846119099)) (node (lf 1543675923) (lf 3422871575) (lf 68725987057749) (lf 3326241)) (node (lf 990879889287708812) (lf 811075) (lf 59930430971973) (lf 3178845)) (node (lf 88859811084653856798556166) (lf 1794255) (lf 17114718439) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 126458199326806) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 46734747664404) (lf 69827176415294)) (node (lf 3556941829) (lf 4094124083) (lf 14832804045) (lf 3211569)) (node (lf 1843361) (lf 125908377182341) (lf 61029942616103) (lf 3178861)) (node (lf 468396903785332744) (lf 14832738501) (lf 1007699) (lf 117659019165736))) (node (node (node (lf 11342520453) (lf 136354743648356) (lf 11342520453) (lf 11342520453)) (lf 12953460909) (lf 8191327264458147414166) (lf 16980385985)) (node (lf 188423) (lf 1423205656064114732) (lf 15101321435) (lf 3326271)) (node (lf 55528357437477) (lf 118211393151111) (lf 66527500754985) (lf 98965710602256)) (node (lf 483373) (lf 4058707078566841466894) (lf 2056403) (lf 126455917625396))))) (node (node (node (node (node (lf 286725) (lf 139650057355316) (lf 286725) (lf 286725)) (lf 876603) (lf 16040714439) (lf 9224480056518695862450)) (node (node (lf 9731940485) (lf 136354877866086) (lf 9731940485) (lf 9731940485)) (lf 12953460881) (lf 123709622509781) (lf 1144052860462039232)) (node (lf 14429642899) (lf 139100906021045) (lf 140202699612375) (lf 3260741)) (node (lf 55528894275589) (lf 13356277897) (lf 893035) (lf 123154966773776))) (node (node (node (lf 2483134469) (lf 14362894422) (lf 2483134469) (lf 2483134469)) (lf 7315365933) (lf 15101206733) (lf 1121531563521802424)) (node (lf 927837190414786694) (lf 29140413874196) (lf 4501428942933745877018) (lf 3211535)) (node (lf 1532059) (lf 17114341567) (lf 53332488618016) (lf 3211601)) (node (lf 8412526037914533249156) (lf 876621) (lf 15906676909) (lf 1335363))) (node (node (node (lf 4764803079) (lf 117661971955796) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 14698586323) (lf 68727664902204)) (node (lf 10134659219) (lf 4161060886) (lf 12839492372788973043788) (lf 3326245)) (node (lf 14966513807) (lf 1613893) (lf 486445941139210276) (lf 3293535)) (node (lf 783718705347707014) (lf 1679437) (lf 140203773452495) (lf 16643981347))) (node (node (node (lf 1122313) (lf 139652339056726) (lf 1122313) (lf 1122313)) (lf 1369121227842879528) (lf 9002984002601856041108) (lf 17114833121)) (node (lf 12147925139) (lf 4501284810151336230938) (lf 53332690034775) (lf 3178813)) (node (lf 1335331) (lf 56630687883271) (lf 495453140528414790) (lf 3162479)) (node (lf 92919941079177) (lf 8707854109071898083468) (lf 67076786634802) (lf 15771959336)))) (node (node (node (node (lf 1204357) (lf 14362869846) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 16040714383) (lf 16980549861)) (node (node (lf 13758472325) (lf 16644923512) (lf 13758472325) (lf 13758472325)) (lf 3557187603) (lf 16711885015) (lf 3227907)) (node (lf 1543675913) (lf 139101174472885) (lf 14967038159) (lf 3211591)) (node (lf 99517413531813) (lf 14027366537) (lf 1941739) (lf 15771762704))) (node (node (node (lf 2508919334607006007301) (lf 15302418532) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11611185293) (lf 1843409) (lf 8389615675)) (node (lf 2951695233922430500872) (lf 6936804533563976614036) (lf 14967070875) (lf 3277077)) (node (lf 10403094669) (lf 12953559217) (lf 6913040483) (lf 3342673)) (node (lf 56628003282983) (lf 876635) (lf 1957999) (lf 14362001443))) (node (node (node (lf 2617434119) (lf 14227955796) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 14698569875) (lf 2089087)) (node (lf 12013756563) (lf 136902151184553) (lf 14832853205) (lf 3162411)) (node (lf 999903581619568782) (lf 11953940561512599404548) (lf 1099008066820260004) (lf 3228003)) (node (lf 22542605918217) (lf 6241755205) (lf 9372022478413690945710) (lf 17046683683))) (node (node (node (lf 2751537157) (lf 15772418144) (lf 2751537157) (lf 2751537157)) (lf 106114751783057) (lf 52232641372183) (lf 2089185)) (node (lf 14295408773) (lf 12550824091) (lf 69825498701903) (lf 3309885)) (node (lf 811043) (lf 14430101703) (lf 1108016365720846534) (lf 3309935)) (node (lf 828759099802173604) (lf 7449747535) (lf 2007251) (lf 12886376500)))) (node (node (node (node (lf 1597575) (lf 1572971) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 53331750395921) (lf 16443547829)) (node (node (lf 1216014783430647814) (lf 17047576702) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12148170899) (lf 1117015867454570708) (lf 3326211)) (node (lf 1476558856) (lf 16980091061) (lf 1843297) (lf 3342663)) (node (lf 125906229469349) (lf 972891882010476680) (lf 1941613) (lf 11274616867))) (node (node (node (lf 10000375941) (lf 1925187) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 5839167571) (lf 16980598971)) (node (lf 7674638256168252850316) (lf 9002857884217955877012) (lf 68725987057755) (lf 3293467)) (node (lf 14832607381) (lf 565315) (lf 59930162520133) (lf 3277139)) (node (lf 3154436103) (lf 1794253) (lf 13503584176538450182190) (lf 15301640227))) (node (node (node (lf 11208302727) (lf 139652204838996) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 51132995510293) (lf 69826438225983)) (node (lf 3556941843) (lf 136352328261800) (lf 15101305037) (lf 3309867)) (node (lf 158336117121040) (lf 14295801989) (lf 1099008066820014244) (lf 3211625)) (node (lf 26940786647049) (lf 14027432133) (lf 1941713) (lf 11274838056))) (node (node (node (lf 11342520455) (lf 126459138850916) (lf 11342520455) (lf 11342520455)) (lf 97318390276241) (lf 51682885550102) (lf 16980582593)) (node (lf 1237015) (lf 68723570860085) (lf 12913288357932669026382) (lf 3244351)) (node (lf 1859747) (lf 14430036103) (lf 1108016365720617126) (lf 3219847)) (node (lf 828759099802157192) (lf 7449862223) (lf 2023635) (lf 117659824472116)))) (node (node (node (node (lf 1089541) (lf 17047224446) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 1712335) (lf 17114783975)) (node (lf 13892722831) (lf 33538661834789) (lf 8255152219) (lf 3195149)) (node (lf 155035032051730) (lf 8523341871) (lf 53332555735073) (lf 3260747)) (node (lf 125906229436549) (lf 118761216049288) (lf 13429720636300764741676) (lf 1572899))) (node (node (node (lf 13221798021) (lf 16912449603) (lf 13221798021) (lf 13221798021)) (lf 3288719375) (lf 5839151123) (lf 9372081034554964132026)) (node (lf 1812111379) (lf 4228177943) (lf 68725987057741) (lf 3178789)) (node (lf 990895282853200020) (lf 1614019) (lf 59930162274341) (lf 3277149)) (node (lf 96218610196615) (lf 1925327) (lf 16040911055) (lf 876579))) (node (node (node (lf 11208417415) (lf 14362173526) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 50583239688212) (lf 69826371108926)) (node (lf 5704425477) (lf 8254890043) (lf 16980353237) (lf 3244337)) (node (lf 12953329809) (lf 8412670172895966150788) (lf 57731273252903) (lf 3195245)) (node (lf 468400752277372936) (lf 13758931085) (lf 1007667) (lf 123156577386536))) (node (node (node (lf 11342585993) (lf 138553766936676) (lf 11342585993) (lf 11342585993)) (lf 11879686289) (lf 9076798002144061571222) (lf 2040033)) (node (lf 5838659591) (lf 1423205656064065580) (lf 123710025162959) (lf 3350935)) (node (lf 29139809902597) (lf 127008023044231) (lf 66527500738601) (lf 12886081552)) (node (lf 876589) (lf 14966989007) (lf 2056371) (lf 12080472116))))) (node (node (node (node (node (lf 286727) (lf 1572931) (lf 286727) (lf 286727)) (lf 10994736881380318609442) (lf 13893165199) (lf 16712114405)) (node (node (lf 11611021453) (lf 138553901154406) (lf 11611021453) (lf 11611021453)) (lf 1466419) (lf 14564384981) (lf 3162371)) (node (lf 14429642887) (lf 16980091067) (lf 14967070935) (lf 3293509)) (node (lf 88253503491431971867082756) (lf 14564335815) (lf 909419) (lf 125353990062096))) (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 1712333) (lf 2056315)) (node (lf 1187857) (lf 32988905898004) (lf 14967087323) (lf 3244303)) (node (lf 1794203) (lf 17114325179) (lf 15101321437) (lf 3244369)) (node (lf 8412526040113556504708) (lf 647235) (lf 15906480301) (lf 1597603))) (node (node (node (lf 1543626759) (lf 123159530176596) (lf 1543626759) (lf 1543626759)) (lf 4228243471) (lf 14295916691) (lf 68727664771132)) (node (lf 10403094675) (lf 106115288703145) (lf 123709890978005) (lf 3211559)) (node (lf 855771900466610318) (lf 55531042086981) (lf 130307497681061) (lf 3318163)) (node (lf 1035923583015338118) (lf 5436448837) (lf 140203773452463) (lf 16644333688))) (node (node (node (lf 1140924423) (lf 125359358771296) (lf 1140924423) (lf 1140924423)) (lf 1369121227842879504) (lf 9003002017000365523092) (lf 17114833089)) (node (lf 14295408787) (lf 12819341499) (lf 69825498701915) (lf 3195197)) (node (lf 303139) (lf 12027664488512300269574) (lf 495453140528414758) (lf 3211631)) (node (lf 101716168335497) (lf 1695823) (lf 2023669) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 15033958496) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 8781650092566125265038) (lf 16980549845)) (node (node (lf 13758734477) (lf 16912449643) (lf 13758734477) (lf 13758734477)) (lf 483379) (lf 15101272277) (lf 3252619)) (node (lf 2214780937) (lf 12953559213) (lf 17114587351) (lf 3227975)) (node (lf 95119098552453) (lf 14564237449) (lf 1958123) (lf 136349106503696))) (node (node (node (lf 10000343173) (lf 15435874371) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 15101206673) (lf 8523833435)) (node (lf 6493974569610265067656) (lf 9002857885867424759972) (lf 9224371956933029675162) (lf 3195163)) (node (lf 12684845197) (lf 12953526449) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 2751782919) (lf 12175328519692063703106) (lf 69826438291535) (lf 14362632278))) (node (node (node (lf 4764917767) (lf 15772319828) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 1744981) (lf 69827243663455)) (node (lf 14161240211) (lf 105565532881064) (lf 16980353243) (lf 3195179)) (node (lf 999903581619536014) (lf 14295867589) (lf 1062975421309026468) (lf 3309923)) (node (lf 57727112241189) (lf 7315497029) (lf 1958125) (lf 17046986878))) (node (node (node (lf 2751602697) (lf 136354475212896) (lf 2751602697) (lf 2751602697)) (lf 12953460911) (lf 51682885648454) (lf 2089153)) (node (lf 14295670933) (lf 16845856923) (lf 69825364451415) (lf 3326269)) (node (lf 1351843) (lf 15503843527) (lf 1108016365720846502) (lf 3342703)) (node (lf 792726454291169416) (lf 6375989319) (lf 2007219) (lf 12080144436)))) (node (node (node (node (lf 1335443) (lf 1925312) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1513262256791076940) (lf 16443416757)) (node (node (lf 9731956871) (lf 138555109113976) (lf 9731956871) (lf 9731956871)) (lf 12550824083) (lf 1794139) (lf 3350935)) (node (lf 2147663880) (lf 16980091053) (lf 53332690051153) (lf 3162443)) (node (lf 125905424130181) (lf 114362498449544) (lf 68726792429645) (lf 11275624488))) (node (node (node (lf 11074117765) (lf 1597547) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 6107603027) (lf 17114816731)) (node (lf 7674638256168252850312) (lf 9002857885867424645268) (lf 68725718605909) (lf 3326235)) (node (lf 14832607373) (lf 581699) (lf 59930162520101) (lf 3293523)) (node (lf 6912598055) (lf 1925325) (lf 13503516619794991923246) (lf 15302156388))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 50583239802948) (lf 69827176546398)) (node (lf 5704425491) (lf 1531963) (lf 16980386013) (lf 3326251)) (node (lf 1319057) (lf 15369543813) (lf 1892455) (lf 3228009)) (node (lf 216195324652584968) (lf 14832771277) (lf 130857723101360) (lf 13087604776))) (node (node (node (lf 92918464454789) (lf 15301697636) (lf 92918464454789) (lf 92918464454789)) (lf 11879686313) (lf 423386199232135190) (lf 2072801)) (node (lf 188435) (lf 68723570810925) (lf 12913288357382577635406) (lf 3277119)) (node (lf 1351717) (lf 15503777927) (lf 66527500755045) (lf 10939924496)) (node (lf 385069) (lf 6375989263) (lf 2023603) (lf 123157382692916)))) (node (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 14027448465) (lf 17114783959)) (node (lf 11745222791) (lf 33538661720085) (lf 6376087635) (lf 3244301)) (node (lf 155037179535378) (lf 1432213954964701230) (lf 53332622934096) (lf 3293515)) (node (lf 6641602578041397330052) (lf 647245) (lf 13429788191944845393964) (lf 1573027))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 6107586579) (lf 2072701)) (node (lf 5570207763) (lf 4161159206) (lf 68725718556749) (lf 3227941)) (node (lf 990895282853200012) (lf 1630403) (lf 486445941139456068) (lf 3342685)) (node (lf 127005338443943) (lf 1794243) (lf 16040911023) (lf 1925155))) (node (node (node (lf 13355901063) (lf 15772336214) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 9003002018649834406084) (lf 9408965512754617893054)) (node (lf 5704687637) (lf 4228341811) (lf 16980353229) (lf 3260721)) (node (lf 15101075617) (lf 1630279) (lf 61029808365607) (lf 3244397)) (node (lf 468400752277356552) (lf 15906611405) (lf 811091) (lf 125355600674856))) (node (node (node (lf 756683911430455428) (lf 139653278580836) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751733905) (lf 9076770979996205891734) (lf 2040001)) (node (lf 712727) (lf 106115557187765) (lf 15101321431) (lf 3178821)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 1621353597059760168) (lf 13087408144)) (node (lf 385059) (lf 16040730831) (lf 1859795) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xada44ec0df0225 0xc4c156c2ad0bde 0xab215bc0eb0332 0x196a44fc0eb0326) (w 0x10d423848a18c52 0x190c2ed84569147 0x229e2ed865a914b 0x14040a7805f081d)) (q (w 0xd72454c24f04a6 0xa8a455c6150c2e 0x22be14488ad81be 0x142e30f850b08f1) (w 0x22c62b485e10585 0x153e2a785eb0aa9 0x81c18e81ab057d 0x1a3c35e86d10312))) (q (q (w 0x24343868d0d12 0x96e12d80a48aab 0x22ce2fb86010add 0xb0245ac0ff0225) (w 0x178c23848b78bba 0xec073801a9173 0x118245dc45f08c6 0x118a230c4690bda)) (q (w 0xa2416044698bf6 0x22fe21a8458917b 0x230615a81eb0561 0x230e09180e50271) (w 0x11ee23d85f50901 0x3c4240c35508c9 0x21c40af881a918b 0xc841918214918f)))) (q (q (q (w 0x232e29685649193 0x233640c84911015 0x198633586611035 0x198444d86751039) (w 0x19ae3ba87188cc3 0x15ca031c37500c5 0xdcc23f48cf86e6 0x234e2ed865691a3)) (q (w 0xd3c22f48d588de 0x23661ba847a91af 0x1aba46dc57710cd 0x17dc15846af8eea) (w 0x9ce139821491bb 0x90e1238243057d 0xa92123c34f08c1 0x1d1c38f48df8512))) (q (q (w 0x238610383af0daa 0x3a4471c2950561 0xfcc1fc88d491cb 0x23561ba801a87e7) (w 0x1b5a473c18d0559 0x118a36bc2070d2e 0x17842a148e98886 0x1374307846291d7)) (q (w 0x133426d83c291db 0xe641ea839a91df 0x1f1c41d801a91e3 0x23ce1ba847e9077) (w 0xd3c26d80e708c1 0xad4301846691eb 0x23de30b819506a6 0x116a46ac33f11a9))))) (q (q (q (q (w 0x18bc32d48f9886a 0x23f6063814691f7 0x81a47fc5e308b5 0x7040f946d58daa) (w 0x113409484ae9203 0x240e14081f28253 0xa8a45dc8ef1175 0x12a430248ef8512)) (q (w 0xd3c0768460920b 0x111c1e1801b09b6 0x91a483c8bb088a 0x1941ce490989b6) (w 0x19fc406490b8822 0x243e3148646921b 0x202a488c66910a9 0x12b428949138cfe))) (q (q (w 0x24560a781470806 0x181248bc3530aa1 0x34c15349198c76 0x2476213839c9237) (w 0x1774323491f869e 0x248e275846e9243 0x24961d7866b0ecd 0x1dc434649278b6e)) (q (w 0x24ae00486d11253 0xebc00489290e35 0x24b62ca86449253 0x1c6a497c2890541) (w 0x17642a049318ee2 0x24d621a89229267 0x24de09384cf095d 0x85249cc289057d)))) (q (q (q (w 0x150a183c307062e 0x1a5c34a431782fe 0x1a5e069845c8d2b 0x14fa49dc5950c85) (w 0x238a49ec4570bbe 0x5fc0ec48e381ca 0x2f605e811c927f 0xa9208ec5dd057d)) (q (w 0x168c2a5494182ee 0x251606f84589287 0x11d24a3c6390429 0x11f24a4c4eb01fe) (w 0x3d408b494b8a0e 0x253e3148642929b 0x224a8c5db08b1 0x1162346c68f0d1a))) (q (q (w 0x181c2a5468f8bc6 0x1a3e34782a492a7 0x191a4aac34508b9 0x1bc08b495785e6) (w 0x256e224891892b3 0x190a4aec0f50225 0x6fc10a495f879e 0x258e33f87ec92c3)) (q (w 0x237a4b2c0df08b9 0x24ac103496781be 0x25a631386429257 0x81a4b5c67f1039) (w 0x178415f46d18da2 0x25be18c865e92db 0x25c622c85db0c85 0x14fa4b9c5dd0c85)))))) (q (q (q (q (q (w 0x1c6c1d749758bb2 0x25de17f82148e37 0x25e618983030429 0x19a444a497b902e) (w 0x25fe2ed864692fb 0x49c257498188ae 0x261631b85091307 0xa924c3c5a10a99)) (q (w 0x8ac158498991fe 0x263606f82a49317 0x224c7c2870569 0x11ca343c6890d0e) (w 0x10d41af868981fe 0x264e06f88be9323 0x10d434449958976 0x251e2c98946932f))) (q (q (w 0x26660b3816b1319 0x18dc4cdc5090cbd 0xdcc4c8890c933b 0x267e27185209323) (w 0x44a4d0c0fb022d 0xc6416249a381a6 0x269e21a8472934b 0x45a4d4c2890585)) (q (w 0x124431249ab80ca 0x11cc2f182c2935b 0x26c61ad8550935f 0x24424d9c4eb0a41) (w 0x36c08c49b59292 0x26441af89b4936f 0x26d41b98844936b 0x56419849919322)))) (q (q (q (w 0x19fc40b88ba936b 0x18240308171067e 0x26441bc84430912 0x26e6091813c9177) (w 0xd7c45d89491219 0xcfc24889069177 0x241e304806102e2 0xa8a4ddc0870169)) (q (w 0x25f448349bd9242 0x25f607f89ae920f 0x241c1bc866910ca 0x22ec4c881a906be) (w 0xd6e1ad84609177 0x241e3ed84eb0fd5 0x4f24c8c3270cbd 0x31c0a449bf824e))) (q (q (w 0x270e25d86469383 0xbb617782ed0c09 0xbbe1d7866b0e85 0x18e44c8466b89ee) (w 0x29612b80a48c73 0x14a2184c30912ed 0xd14230497789fe 0x271633e88729323)) (q (w 0x15024e3c44308c9 0x272e15289c98bc2 0x15924d6c6091359 0x2da4e6c4730bbe) (w 0x14c42b949cf8136 0x13e423c49d18c32 0xc3c10a44f98892 0xd142a949d38602))))) (q (q (q (q (w 0x1c063ba870093ab 0x68c15749d78e4a 0x23824ecc20b0526 0x15a24edc5af0b62) (w 0x10b41ce49dd8bbe 0x1864303862493bf 0x27764ee847293c3 0xab24f1c12505e1)) (q (w 0x15b24f2c02f0062 0x49409e49e78b5a 0x15e02b857293d3 0xaba4f5c0330aa1) (w 0xaca4f6c5eb0c02 0x224f7c5eb0c02 0x18742b746958d2a 0x27ce310857293e3))) (q (q (w 0x25c05b49f58a62 0x27e6296856693ef 0xaca4fdc3770735 0x19dc40d498b9316) (w 0x27fe01b814093fb 0x103a500c52d0ad1 0x10b41cd4a03813a 0x15402c80ae940b)) (q (w 0x279e1af89e6815f 0x1962503c5310ad9 0x24c43814a098c52 0x68a498c34d075e) (w 0x96a505c037045a 0x164052425b881a 0x282e0b78a0a814b 0x18f214cc1730531)))) (q (q (q (w 0x163c2e645938b26 0xdfe19f837e8b9b 0x22aa1aec33d06b9 0x5c40e2463d867a) (w 0x71e0b881c6838b 0x68a2d5c58d0b55 0x5bc0cf41a382de 0x6960b781a4833f)) (q (w 0x6820d3c16f034d 0x16142cf41a182de 0x16762c2859c8b3f 0x11020ddc1690375) (w 0xcd41a644418672 0xd9e19b8366869b 0xda21b5c33706d5 0x59c0c34369866e))) (q (q (w 0x16e62c385b8830f 0x16d21a5c3350695 0x161c2db45b58b0e 0x14be2c4852e8b6f) (w 0x62a0c4c1670311 0x1d4480418b82ce 0x24063cf897a9157 0x26c248bc613122d)) (q (w 0x84c4ec497b8c26 0xfce27883f28427 0x22a24d8c58713b5 0x59c2aa425184a2) (w 0x1a4e34980088aab 0x22345c68b0011 0x1b3410340098d22 0x1b3636782068d23))))))) (q (q (q (q (q (q (w 0xeba103c6d3040d 0x1c641d746cf8e2e 0x1c5e38e83ae8da7 0xeba38cc71f075d) (w 0x1cdc22043af8e42 0x1c7e39984408e3b 0x1102390c7350881 0x1cc422047338e72)) (q (w 0x110639784408e63 0x14ba397c74d0a5d 0x1d2c29747358ea2 0x14be3a7852e8e6f) (w 0x1a8a378c7730de1 0x1dcc38546a38ee6 0x1ce63b987408e17 0x1a423a0c7730ec9))) (q (q (w 0x1dcc36746918ee6 0x11063b984408d9f 0x1b9a34ec7750d39 0x1dd43ae46e78eea) (w 0x1a2e3ba868a8e97 0x1b4a366c7750d99 0x1dd439846d38eea 0x1cde3ba87368e63)) (q (w 0x1afa355c7710d55 0x1dc436446bf8ee2 0x1c0e3b887028d93 0x1d5a387c7710e1d) (w 0x1dc438f474d8ee2 0x1cbe3b8872e8e3f 0x1c12360c76b0d81 0x1dac35047058ed6)))) (q (q (q (w 0x1b7e3b586de8d43 0x1ca2388c76b0e21 0x1dac00447298ed6 0x81e3b582068013) (w 0x1ad238bc76b0e2d 0x1d1c35c46b58e8e 0x1c1e3a387068d73 0x1caa389c7470e25)) (q (w 0x1d1c3a2472b8e8e 0x1a4e3a386928e8b 0x1c7238cc7470e31 0x1bf437d471d8e8e) (w 0x1b1637e86c48df7 0x1bba35bc6fd0d6d 0x1bf435d46ef8dfa 0x1b8e37e86e28d77))) (q (q (w 0x6a1dcc3b90035 0xcf400d43418682 0x1bf63d1801a867b 0x6a3a3c8370035) (w 0xcfc00d43338666 0xd0e1a1801a867f 0x6a1d9c3b30035 0x1f5c00d43bf877e)) (q (w 0x1d46416801a8e9f 0x6a3abc8210035 0x20fc00d475d9012 0x1dae421801a8ecb) (w 0x6a3b8c8250035 0x20a400d47739062 0x1e8e3f8801a8eeb 0xf0a00dc77f0035))))) (q (q (q (q (w 0x1e9c1e140198032 0x4600883c28eff 0x1dfa00ac0150785 0x59437e43c38f86) (w 0x1d1e3e087468dfb 0xd0a199c7a50665 0x5b439a434382ea 0x14be0b6852e8e6b)) (q (w 0x1cba39bc16d0e6d 0x1e5c3a7472f82da 0x1d463db87508e9f 0x1d723abc7ab0ead) (w 0x1f2c3b2475d8f3e 0x1dae3e7876a8ecb 0x1dca3b8c7af0ee1 0x1ecc3ba47738f76))) (q (q (w 0x1dfe3cd87a28eeb 0x272a00dc7770035 0x5fc2a247a382fe 0x5fc47582a08f4f) (w 0x10b41a9839c8f67 0x5400c883a8f83 0x69a3e1c88d0022 0x70445581f1044e)) (q (w 0x65414a82b283e3 0x1fc61a284668faf 0xaba404c48708c9 0x84c14988218072) (w 0x209637f834a8427 0x190a414ca0b0281 0x24a2416c5410bb2 0xb02418c439086e)))) (q (q (q (w 0x138c24148379392 0x210e47f82a2907f 0x84e14982130561 0x22a613c826d0429) (w 0x282c0ef80650171 0x1a32455c1c902ee 0x5ec36a48eb81ee 0xc7415e831b03b2)) (q (w 0x23ee27388fa9393 0x272e0ee82bd0229 0xb124ecc0e50ead 0x27e24edc11503a2) (w 0xa4c4f14a0d8362 0x772508c635141f 0x24a2509c117057a 0xa3c4954a1581ee))) (q (q (w 0x5a40b381d8942f 0x6bc06b892a9433 0x7744e5817b0302 0x112449b49cb83be) (w 0x34249bc6330a0e 0x28762258a1b820a 0x287e0728123052a 0x2722057c12d015d)) (q (w 0x1b403480f70d26 0xb024e4ca130226 0x288e22c8a218216 0x1a52512c3cf08b9) (w 0x45c06e80d701f6 0x35c0894a278232 0x1a434a4a2981ee 0x28a45138a2b80da)))))) (q (q (q (q (q (w 0xa3c07b82c0944f 0x6bc0d586d70d2a 0x77c0ee818102f6 0x28be14882c0945b) (w 0x28ac5164a3181ee 0x12cc22b4a2b9462 0x12cc2738520945b 0x28d62f182c09467)) (q (w 0xcf251bc09d0169 0x17dc14a847d020e 0x22ac11381a29473 0x14842718a39056a) (w 0x118c23284b106aa 0x28e624384430392 0x14fc2a081810695 0x28f60ab877c9477))) (q (q (w 0x3bc51fc48708c5 0x110c30884dd1483 0x29160d885689487 0x291e07480f10665) (w 0x142a524c0ef08c5 0x136446b450b86da 0x143428387c291af 0x5400c875c9497)) (q (w 0x43c0ed4a4d8022 0x5a40b581670586 0x29460d782c2949f 0xb0406e81af142d) (w 0x276e51889db058a 0x225400880150ed5 0x21403c80b8942f 0x295603989f694a7)))) (q (q (q (w 0x18e039809700c5 0x295e40a86671125 0x4452cc41f0171 0x179252dc08500f2) (w 0x15043da445188a2 0x23aa52ec16702da 0x297e16188eb81f6 0xae414880e30229)) (q (w 0x1aac0ed818114be 0x236608388d88d57 0x223a52fc4bb0a49 0x29862c2858b0c8a) (w 0x1a44531c6e505f1 0x1a32533c2dd14cb 0x1b440d780dd01ae 0x176c31682c308b2))) (q (q (w 0xb645324a698bba 0x29a64ed8a690c8e 0xafa535c0970ec9 0x7540e586d10d56) (w 0x17742ec862d0a82 0xc7c10386f694db 0x162c5334a6f85b2 0x190a533c6490c86)) (q (w 0x185c5204a718b16 0x18ac3354a738886 0x196253ac90f0c8e 0x1c6433586d505b2) (w 0x23ce08388f294ef 0x77c2a2806d0695 0x29ee14785e494f3 0xdd400a850d08f5))))) (q (q (q (q (w 0xd543a88a7d820e 0x118c23284cd09b6 0x29fe43c8443090e 0x197a540c62d0c8d) (w 0x295441d4a838c3e 0x185c4624a8594a6 0x414083883a918b 0x1b6c18d86cc950f)) (q (w 0x8742c2826713b6 0x8ec11f865893b7 0xce419a84569513 0x8ec11f865c9517) (w 0x287c52a875c951b 0x19e43be843114a6 0x54c0a8825f151f 0x5a402686869523))) (q (q (w 0x35c29e811703b6 0x116422b806f01ba 0x1b3c39584370832 0xfac2cf875b0ec2) (w 0x2a2c29285210796 0x29543b24a938b0a 0x1e4450f843114a6 0x5440a98a91152b)) (q (w 0x2a4612f821d1526 0x288e2ee85db1445 0x2a3e0a98151151d 0x2a4e20c8a270e59) (w 0x46254bca27075d 0x205454b4a9981a6 0x2a7616a82ac9537 0x1a408b804d03b5)))) (q (q (q (w 0x1b5415e82e4953f 0x98408b81db05fa 0x1cb420c806f04c6 0x2434a86930dd6) (w 0x5dc2a085e1153e 0x116406980d7153a 0xeb421b84a30942 0xa6c18a86791536)) (q (w 0xd1c52e8a8b0392 0xfac548893d0692 0x97c54785250a42 0x5440a98a948947) (w 0x223c5198a968e5b 0x2a6e337889a952b 0x148440d83eb152a 0xd1c251872d0a4a))) (q (q (w 0x97c5488a5d127a 0x1d2c36d44a39516 0xf2c548c2670b3e 0x42c22e4a95843a) (w 0x1b3c3ad859e9543 0x161410e83cb1547 0x2a9e03681da954b 0x202a551c5851545)) (q (w 0x290e39686791486 0x2a22554c21d1545 0x47611d8239023a 0x14b4555c5b70cad) (w 0x1a4436c4aad8bb2 0xa42a24aaf84ce 0x128c12f8a429563 0x106436787229487)))))))) (q (q (q (q (q (q (q (w 0x2ad618d82be9567 0x1c04369833b1475 0xafa55bc4190e4a 0x14fc2a285e10396) (w 0x2aee18d8aae9573 0xf1c2a28ab90432 0xdcc23c4abd956e 0x8742cf4abf8c42)) (q (w 0x72c1478ab49583 0xcec3ad85430d22 0x2a8c2cf87a1066a 0x1a543844ab58b0a) (w 0xcd40148ac38696 0xcec0c08928958b 0x2b1429f85450b12 0x2ec07d8ab514ba))) (q (q (w 0x1aa4071492989ce 0x162451d4ab58d0e 0x1c043a58ac1156e 0x11f255bc4190e4a) (w 0x2ae2563c443090e 0x176410c8a891576 0xf2c29f854514ba 0xe9655b83a5078e)) (q (w 0x105408c8929022d 0x1bc13182611253 0xe961f584e7074a 0x2ae608b81d10585) (w 0x151455dc0290231 0x3ec345818100da 0x28ec2f08ab901ee 0x1c043a58ac114ba)))) (q (q (q (w 0x106455b87250756 0x1a2c3a184f6956f 0x2ae407b80fb1593 0x151452e85e10302) (w 0xe8c1e383cb0a7e 0x2ade1f58ab70742 0x3d4565c61f158d 0x1bc08b880b103a)) (q (w 0x128c33c83a5156e 0x290c29084e30a4a 0x263e0bb898e874b 0x207255bc5890a81) (w 0x98c4944acd8cc6 0x139c1f58abd00de 0x2a943e4888f023a 0x24a641e83eb09ce))) (q (q (w 0x15a2552c5b70cb1 0x221c0e88abd8bc2 0xd7c1b981171572 0x121c563847901ea) (w 0x24a444d861f0886 0x148427183a510a6 0xe962518a430a4a 0x165c13386e3075d)) (q (w 0x190c544821b0b0a 0x18a448784e709da 0x8ec11c82c48947 0x99a521ca691253) (w 0x1a2c0ed86db0472 0x3ec22e83490a7a 0x290c087810b01ee 0x299a534ca8b043a))))) (q (q (q (q (w 0x190c10d8a230476 0x16145344a238c92 0x54c14d8a4f1446 0x2b3e16d85e494d3) (w 0x1e84419833b155e 0x128c544821b0672 0x1a32419c629121e 0x43c08580fb005a)) (q (w 0xb0404085350a6e 0x1b7416d869d0bca 0x99c5578a310db6 0x76a016c21d14de) (w 0x43c07d80090302 0xbe451882c50dd6 0xb4100823b0472 0x19ac53a862b093e))) (q (q (w 0x206527821d0b2e 0x72c34ec23b057d 0x20b410d85dd14da 0x1102536c6490c86) (w 0x191c0168a6f1462 0x99c55786d90c5a 0x1ba2016c597043a 0x191c0c082f90d1a)) (q (w 0x43c07d85dd03b6 0x28c4568c2c5057e 0xb4100823b0472 0x29b410e80810752) (w 0x16145384081949e 0x29c6337884094db 0x20cc0408ad3900e 0x29b414d815314d2)))) (q (q (q (w 0x76c03788328103 0xebc513816902ce 0x14941f58a6d1516 0x18a4321859709ce) (w 0x16dc29685e495ab 0x1db44708a77051e 0x59c0ed476d8e32 0x1c843b64a7782d2)) (q (w 0x185c4c7476d8e2e 0xcec40f85430bca 0x29dc562876d0672 0x45c06980bb01f6) (w 0x2b54419806f0232 0x2a24179821b0b2e 0x18a448784e70c86 0x1db629283eb14da))) (q (q (w 0x1cac32185970831 0x99c55786e10c5a 0x2b561f5883394da 0x166456bc21b0c91) (w 0x1bac394841895b3 0x29b4394ca7505f2 0x2b6e545852507d6 0x2b762cb83471279)) (q (w 0x2b6456a820115b5 0x106256acadd0a4a 0x7fc13386e10e56 0x14941f58ad915aa) (w 0xaec2f24ad595ba 0x115c29e853503b6 0x19ac533862b086e 0x1bc130811714ee)))))) (q (q (q (q (q (w 0x29b45458add15aa 0x2b5629283eb15b2 0x14941f58ad91065 0x2b6e37382f89067) (w 0xfac536829b0e51 0x190a394c52515a6 0x25d62cb83c712ea 0x2b6441982010e51)) (q (w 0x1ca6040852512ea 0x99c1a587070dc1 0x59c0b681ff0a86 0x25d456c8729000a) (w 0x1062394c0810a4a 0x19bc42a483393ae 0x22243108ac693af 0x20724ebc9d70cde))) (q (q (w 0x19aa565c80b1596 0x14b42f28339093e 0x18b432382db13ae 0x2b7e07a84e314da) (w 0x13dc1d582f914e9 0x1b5434887450dca 0x2b2c536829b15be 0x98408b8a7701ea)) (q (w 0x2b544ba872900de 0x20429283eb0eda 0xe9456c829b09c6 0xb645278aae8103) (w 0xeae48788a1151a 0x2a72394c50f1039 0xea40164a8d82ee 0x1b843958419074e)))) (q (q (q (w 0x2b64536826714ce 0x28c45698ad0805b 0x2b64100823b0472 0x293c4ba8153005a) (w 0x147c0a983ab14d2 0x29b456c80810a42 0x15a2016c29b074a 0x8e44fc4081809e)) (q (w 0x2b3440d43a5847e 0x1b8606e8118874f 0x14b42a0472b80da 0x11741a3883094d3) (w 0x1592565ca8b08b2 0x2aea566c3ef07ea 0x2ec34a4abb80da 0x7540c08119022e))) (q (q (w 0x206026808095a3 0x87410c831f106d 0x1bd436e826703f6 0x2a542a048379252) (w 0x2ae449481d50bc2 0xf1c1a54ad3822e 0x2b061e58ac095ab 0x297256cc50f1135)) (q (w 0x27ca56fc1ff152a 0x2b8644489f386e6 0x2ac2571c52d0a7d 0x2b445534ab18302) (w 0x2a9e3ad87630d0e 0x2b961d483a30831 0x2b9e1e683d10a89 0x1a3439e80d70989))))) (q (q (q (q (w 0x201a574c71b0e2e 0x2bb641e8aeb8cf2 0x114c24d80bf0881 0x2a4610e8a9088a7) (w 0x2a72577c443147d 0x3dc3454af1862a 0x1b6c57ac0fb15e7 0x7540c08267022e)) (q (w 0x2ae257bc1670432 0x17842c48abb142a 0x2aa452e85410a8a 0x20a50aca9f15ce) (w 0x1a6c04a80ab07a6 0x3dc34586870d4a 0x60457b811701f6 0x28540b3821903aa))) (q (q (w 0x146428b849909da 0x11544ed853e87a7 0xb1416186ab0bc2 0x1b740e581d5022a) (w 0x1b6c57a821904ce 0x1a6e10c818104ce 0x16dc3b387010695 0x1cf4382834a8d4b)) (q (w 0x115435283a9098a 0xb0c0e881151562 0x43c15e81da898b 0x176432d8657098a) (w 0x29a42a085450bc2 0x293c34d8ae71522 0x16da262c11d02a6 0x1a3432b876907da)))) (q (q (q (w 0x2a7c07b85d91576 0x2b4c53485410a8a 0x47454a8adf15ee 0x28ec22a853e8d37) (w 0x1dbc5608aad0d4b 0x72c5688aa70e12 0xaf447d46ab8792 0x3dc35581db142a)) (q (w 0x45c08c8a7701f6 0x148c34d806f0826 0x2bb408e83d3098a 0x195a1e9c02d0536) (w 0x223a262c58b0b0e 0x19e440e469b94ae 0x2b1236ec6630d57 0x2bd4161470588aa))) (q (q (w 0x2abc133828f0db6 0xdae1b583fa93b7 0x1b7450aca9b1035 0x24c2da836a9477) (w 0xf4e1e98a3a8127 0x14fa2daca731015 0x185c4294a5787a2 0xa4438285429523)) (q (w 0x2a7c55c81130bc2 0xdcc2b6470595ce 0x20254dc5bb152b 0x10c41cb4aa78a5a) (w 0x114c06081149553 0x191429b85e50882 0x1b6455782df05b2 0x146413388a1098a))))))) (q (q (q (q (q (q (w 0x2a2425a84bb02a6 0x2aaa16fc2190c52 0x99c05585170826 0x1d0435086df0106) (w 0x11c55386a90d5a 0x46405d8ab501c6 0x7540c082df022e 0x2a2425e84bb0432)) (q (w 0x16642a240478c52 0x1b6437f82670696 0x148c1f686568157 0x161455b40e389da) (w 0x166410d864485bf 0x2abc18d88a08883 0x18a454481530a32 0x6c415e8aa488a7))) (q (q (w 0x99c03781db022e 0x1b3c36986d90ece 0x11c16f845301c6 0x2a2425a84bd0536) (w 0x2ad2229c6290882 0x45c08c80bb01f6 0x1ab62218a408d53 0x1fc2520ca73103d)) (q (w 0x150c30b844301de 0x1fc60b3816d0f52 0x1b6c1028adb14c1 0xeba4edc26713b6) (w 0x3ec34a871506d6 0x8f449483a51462 0x276c101823b047e 0xa6c0a9851d0a32)))) (q (q (q (w 0x1fc425a84bd0c7e 0x86425884bb1482 0xa6c35481810396 0x12c425d8a410fe2) (w 0x2ad20e5c18103aa 0xf419e41d58176 0x178434e80aa847b 0x1a1c08c854303a2)) (q (w 0x2ae07b81d51586 0xb9436d86af023d 0x8743208aaf04ce 0x8e415d82bd0bb2) (w 0x2aec0ed85430a8a 0x3dc16f80ab00da 0x2b8428789d68157 0x150c0e8c52b0b6a))) (q (q (w 0x6a40d881d51576 0x2ac03781db0232 0xa6c54f870501ea 0x1fc452084b5097a) (w 0x1102055c4b10976 0x17921b5c5991266 0x18b436d873103a2 0x6c415d8aaf04ce)) (q (w 0x3dc0ed81a90472 0x24a0e8c0f5021e 0x1a8c3a081af0362 0x1b6c36c82c30da6) (w 0x2abc133870f051e 0xdac0e88929106e 0x2ac0a9851d0a32 0x1fc422981cb05be))))) (q (q (q (q (w 0x12ec25e84b51482 0xb601684b107a6 0xb425d8a731091 0x3a43a840938962) (w 0x11fc462846306ea 0x28fa055c443090e 0x72e221811301a6 0x20420e8c0691341)) (q (w 0x24c43e83a58cf2 0x30422c4093805a 0x62c54f43d381ae 0x1b5436886930d7e) (w 0x6400a875088a7 0x287c53f451d8022 0xb4424861701de 0x18b42ce86428d47))) (q (q (w 0x114e1338453082a 0x21fa354c21d15ad 0x114a357c11d0cde 0x19e443e44538d52) (w 0xa6c35784530e0b 0x1d8c292881110ee 0x28a434586db144e 0x1cac0e887b51056)) (q (w 0x42c51283ae88a7 0x290c27684e70dc6 0x1aa451183ab04ce 0x21f21d5c1530536) (w 0x21fc35783ab151e 0x204435184530cde 0x21dc3da882b0126 0x197a016c25f005a)))) (q (q (q (w 0x1b40ef40938b76 0x121c46843ab8302 0x1340ea44538886 0x28640ee81170232) (w 0x1a8e3088a9083ab 0x294c1cb83dd06b9 0x10c414283730282 0x2bbc3c0884b02c2)) (q (w 0x2ad414882c30362 0x74414d811301a6 0xf9c00a46af8616 0x214044871b0eae) (w 0x213c4268781024e 0xc2c577813d0282 0x27da36dca1f02b2 0x1e043ab8431050a))) (q (q (w 0x287c36d80ef01d6 0x1abc07b868d02b2 0x1bc0328a1903a2 0xeac52081d50b6a) (w 0x1d5a357c4b10536 0x294c36dca1f012e 0x1cc62188285016e 0x1abc30b878102c2)) (q (w 0x754032806f0b6a 0xa6c25e84b51482 0x214a357c3ab0962 0x16d435186ad0cf2) (w 0x1a8e258802d0d5e 0x4640ef80d31519 0x197435289c88d5f 0x148c32583ed0b2a)))))) (q (q (q (q (q (w 0x38c27686270bb2 0xc5451d871b0dfe 0x2054308868d0d0e 0x744258881b100e) (w 0x2643b246a59432 0x1f2c1498295042a 0x39453540999122 0x2e40438099056a)) (q (w 0xa1452988ab016e 0xc2c3c881610862 0x26633c806f00ca 0x294c05b8a1f14d5) (w 0x1e440b08431050a 0x19403780990c22 0x162417286d08133 0xbf42cf853f0bb2))) (q (q (w 0x5ec0d582bb023e 0x4640ef81dd08aa 0x1d7c04c8a13022e 0x2434686b30dd6) (w 0x28a450c86a515da 0x12e425981d10e56 0xb414d86a30976 0xaee39887808133)) (q (w 0x185c15d42fd8d5a 0xbf603282bb85fa 0x1e0403980790ead 0x212a351c6ad143e) (w 0x179c2f58617119e 0x6a415d81b10d46 0x1a8e07784668577 0xaec0ee46a58886)))) (q (q (q (w 0x12c415dc5b505fa 0xb404c815302a2 0x1cc64148a9c8d67 0x2c4044835d072d) (w 0x25c03983750862 0xc5439880eb0eba 0x5443be881b143e 0xa14396473182a6)) (q (w 0x19e4396c1530f22 0x113c25d87310e83 0x72425880990d66 0x8f60b7823c8133) (w 0x2932357c1c90d5d 0x58417e46b3902e 0xeac0ea806f0f02 0x1ab417ec81f0536))) (q (q (w 0xbf2356c5b5005a 0xb42da86ad0c2e 0x1abc1798a7485fb 0xf1c1e5893c8b6b) (w 0x2a2c0378a928d5b 0x149429086ad07d6 0x106404a80a88d5f 0x1a9c39381ab0106)) (q (w 0x5ec026868d0d3e 0x45c0ef81dd07a6 0xfac3578a8b0e56 0x286429285210d5a) (w 0xbf404ac099005a 0x5440a982ba8153 0x18a15dc02d0152 0x3ac08a875d01ea))))) (q (q (q (q (w 0xb02031ca1f01a6 0x1ba417c82fd85b2 0x190c323868d044a 0x11642f185db0872) (w 0xa6c0348111021e 0xeac3ce880707a7 0x260429e86488d3f 0x6a40318a9d05e6)) (q (w 0x1a7c0ef81dd02ee 0x1df422781c90e62 0x13b432d406382a6 0x2a2c1d583d28d4f) (w 0xb0416c89ca87a7 0x11744c085e30216 0x6ac533853d08ae 0x5ec0ee8a6d1516))) (q (q (w 0xf4e1e986ad83be 0xa143c946af8536 0x286435787408e63 0xb405482bb00c6) (w 0xbcc51c40638132 0x185c53a815701de 0x202c403879f0efa 0x25d45368411005a)) (q (w 0x264292852107d6 0x201c2da40a980de 0x25d429083eb14da 0x26401680a90a4a) (w 0x2b541e388328153 0x41408383b88577 0x1acc462836d08f6 0x110c26c84cb090e)))) (q (q (q (w 0x138c405879f1036 0x2a404c80630a42 0x191c31584f68153 0xb6451845b5921e) (w 0x166419d82f90d16 0xeac50c882d0a86 0x2bcc16246af8dce 0x1d0419c85e48e83)) (q (w 0x18b416c8a670a6e 0x73417c820105b6 0x286414d86af02f6 0x16d437380690756) (w 0x106439287230e72 0xfac1d5806f0576 0x14de29289750a42 0x2b1c18585f70569))) (q (q (w 0xa6c0ea881f0c2e 0x464069811701ea 0x14dc2dac1df02ee 0x14de29084e30756) (w 0x1c9436984e71475 0x2b22357c3eb0832 0xafc08680f71392 0x15142f081cd0586)) (q (w 0x1abc1d183cb0a7e 0x1bc15d80691432 0x14fa357c3ab07d6 0x1abc373c5850b12) (w 0xeac1f5806f0576 0x1c943a5859e8d5f 0x14fc2a1841902f6 0xaec357833b0742))))))))) (q (q (q (q (q (q (q (q (w 0xaee1f583ab00de 0x16d21d0c6310cb1 0x14dc27182bb0756 0xb405485250a42) (w 0x142c35940a98132 0x25604a80a88577 0xaea054ca5306b9 0x110c24384cd09b6)) (q (w 0x14de34f86ac8577 0x20741d382bb1016 0x85215dc79d0536 0x2a74455822704e2) (w 0x243c21182f30426 0x133426d881b0d66 0x72430b84dd01de 0x14da1d3c8170f3e))) (q (q (w 0x85229bc79d0536 0xc5413e82710426 0x14dc40d8611151e 0xaec16a83a71016) (w 0x18c04c802d0392 0x1df440b879f02a2 0xcf2109c09502a6 0xad42fb817311e6)) (q (w 0x10c446284651156 0x110c30b8285090e 0x6a15dca1f01de 0x1e3424388c514fa) (w 0x133426d8a1f0576 0xaee0a981510886 0x1b6c3ab8073016d 0x10c41e98a53143e)))) (q (q (q (w 0xe9e0a8829b050a 0x54c14d83d30f01 0x28421d3ca4f074e 0x1e343bb82151192) (w 0x2a3c13d828504de 0x54c15d83a70e5a 0x18c04a82130616 0x2aa016c02d0132)) (q (w 0x18e30b81cb01ea 0x21f204ac019067d 0xb440840998cc6 0xf1c1e588a48157) (w 0x1c643b0859c8397 0x190c0e582250427 0x28cc25d8525121e 0xf2c10942bb8c52))) (q (q (w 0x243c32184e7044a 0x29cc25885250a42 0x18a407182bb1092 0x19bc43f882b10ee) (w 0xe9e3b785b68577 0x1d4215dc2bb0e09 0xa142188a5314aa 0x54c1e9c787143e)) (q (w 0xb405582bb02a2 0x121c4cf8478805b 0x15f440840ab8886 0x12ec38242bb805a) (w 0xebc0e587048a6f 0x148429283eb144e 0x167e337887f1466 0x21dc03188490a6e))))) (q (q (q (q (w 0x18e310882b0f6a 0x12c4055859f1091 0x1ed443b82bb00c6 0x21d41b986211056) (w 0x18e016857d0af6 0x5440a983d31021 0xb6016857d00c6 0x15ba031c62b0c8d)) (q (w 0xb440642bb8b76 0x4400a877087a7 0xb9229bc85f0032 0x23842a2831b0c82) (w 0x15f408e80470882 0x11e25a84bd0c52 0x1e0c220c285016d 0x11c1d581d500de))) (q (q (w 0xe3c3b885370142 0xd141aa834f0716 0xa1c301846308ce 0x46c0938123056a) (w 0x5640a0813d1416 0x211430b830b01de 0x72414d84b10976 0x38c42e88230f5a)) (q (w 0x219442c857d0c52 0xc6c17c40478cde 0x1c641d786ed1456 0x1db44ba85990237) (w 0x1494487864309ce 0x18a407180470a42 0x217441187ad0536 0x15f41e9866f10ca)))) (q (q (q (w 0x2da023c02d10b2 0x19e443141d582c2 0xb41e980470717 0x14dc21185d6808f) (w 0x21c04481270b56 0x16b40778141027a 0x146425d8657108a 0x18a431f81510962)) (q (w 0x139c251811a8757 0x16642cb890f09da 0x46e314857d0c86 0x228418d831d14c9) (w 0x243c32185990236 0x1eb414d86290756 0x19bc432885d1046 0x54c3c182850616))) (q (q (w 0x20341c58859101a 0x2142016c02d008e 0x11e25884bb14e6 0x287c08dc1571509) (w 0x120c2ff856c8717 0x190a1d5c3730b76 0x17e432f43d38b2e 0x109c1a783948947)) (q (w 0x11fc28280530f86 0x110c30f850b08f2 0x10dc22b453786ea 0x16d631a864a8b3f) (w 0x11ea34fc02d1031 0x150a356ca871496 0x19bc44c46af8a5a 0x1c161e586428db7)))))) (q (q (q (q (q (w 0x11c391c5251566 0x1bc41c888b0c52 0x1ce633c88968e5b 0x29c391472d8e5a) (w 0x1c8e02388391116 0x2b1c34686e110a1 0x1f1407a80f701f6 0x222c38d81171072)) (q (w 0x1c8c3c746e19072 0x18a429286e1082a 0xd9c2b446e1808e 0x1c8e0d8852d01f6) (w 0xf4c38d870f022e 0x11c3708621110a 0x218441c888b0c52 0x222c3e28a9687a7))) (q (q (w 0x253424146e19072 0x1c6c38787228e83 0x138c1e987388e47 0xf4e36d84e709da) (w 0x214239cc0470e71 0xdcc31080ab0dc2 0xe2a055c579110a 0x2ac20a878f050a)) (q (w 0xf4c39c85250822 0x1b6c27684e70e5a 0x1a7c016886110f6 0x28341f885688157) (w 0xe2e0d8852d0af2 0x19e444b80470a41 0x121c2218abe808f 0x2e40a180b287a7)))) (q (q (q (w 0xb402388608167 0x1f0a023c0ab0d3e 0x2a12055c41d084e 0x1e3c50f82850862) (w 0x11c0a881531032 0x1482016c02d10c2 0x16fc2ba404787d6 0x1a7e00a823c8287)) (q (w 0x1b8627684e70e31 0x1cb627684e70e35 0x1ce62de836f0ae9 0x285a3a5c4371459) (w 0x118a3afc8950032 0x11fa3b6c4430912 0x143c4204777929a 0x20a625d85208fe3))) (q (q (w 0x20ce283850d0d65 0x12e441bc4150a49 0x139c08b87231157 0x852391c52109da) (w 0xaba499c27b04de 0x120a49ec17302de 0x15ca4a6c0f506be 0x1e324bac4830bfe)) (q (w 0xc2c49e499f850a 0xdb41ba80949343 0xad45058138812b 0x272e074833e9393) (w 0x190a462c4431189 0x143423c49d78c56 0xa4c15a49db86da 0x23c41ae839893ef))))) (q (q (q (q (w 0xd3c1e1833c9423 0x141c08280ef08ca 0x276c462847908fe 0x13341e14a138886) (w 0x11943b6834f067e 0x276c4628a1301de 0x186c2468a1f0886 0x123422188f30c16)) (q (w 0x1e41cd4a138c36 0x9640e24a178862 0x852511c5730ada 0x9f401e890113ee) (w 0x2c405c839d0136 0x10c403c80eb010a 0x3c40b877d147a 0x240650f875d0163))) (q (q (w 0x24024fbc4e30a45 0x23c2480c48d0c16 0x213c3c0801500e6 0x1cc218839a944f) (w 0x28a441487909453 0x138c2868a270ce6 0x41c479847b0892 0x2404246861b06ea)) (q (w 0x2842480c02d1426 0xcc1c9407f80fe 0xd741c940338736 0x1acc2248478944f) (w 0xcc20e84271066 0x1fe05381c900fe 0x204c25d85790e45 0x205440d881d1016)))) (q (q (q (w 0x15cc391c811100e 0x23cc50885ff00aa 0x1fe037807f0016 0x19a403f83730e45) (w 0x1bc246861b0ce6 0x1fe01689011426 0xac2391c0e908c9 0x6c40ec48219042)) (q (w 0x112e22583409203 0x1fa508c6290cad 0x1d7203fc02d0cfe 0x287c3be8a171452) (w 0xdd4058833e9427 0x1e7c246860b1426 0x1fc33f8153143e 0x2240a0407f805a))) (q (q (w 0x9c404d80b48163 0x19fc03f880c9427 0x14ec22b407f805a 0x28a6545881e942f) (w 0x1d82515cacd0a45 0x1d862ce834d0e0e 0x28b622c82250052 0x229251cc53b0b3d)) (q (w 0x149251fc597068e 0x6e41614047808e 0x1b4434988eb1483 0x6e41b34a438daa) (w 0xfa42b24a4d8aca 0x1d722b2ca2b07da 0x2dc05c8097010a 0x293e0bb82b29457))))))) (q (q (q (q (q (q (w 0x1d42532c50508f1 0x8840c34a67820a 0x29d630f8a9a94d7 0x29f61a480dd08b9) (w 0x15a53fc3530345 0x26c0a3405780aa 0x2a3633c87d2950b 0x154253fc35514fd)) (q (w 0x1bfc1a64a8f93de 0x21c05c4a918d0e 0x2a5e22284669527 0x2a6e2d2819b0a99) (w 0x15ba54ec433107d 0x153245dc56d1176 0x14c44a94a9f8a62 0x186429888ba954b))) (q (q (w 0xfce1f983fa9557 0x18921fdc44308bd 0xd4c22f4aad891a 0x12144744ab7891e) (w 0x126424f845891d3 0x5a40b582be9573 0xce419b86889577 0xce406f845a957f)) (q (w 0x1a0c4134ac1866a 0x19e441e84bb1587 0x1812564c44f1452 0xec2314acd8a62) (w 0x2b4e3048ad188be 0x2a2a56ac1b10585 0xa5411e4ad78976 0x2b6e23382ad0562)))) (q (q (q (w 0x208a56fc45b103d 0x2b5c40f4ae1957e 0x2bd6344882295e7 0x2bde076835508c1) (w 0xcca57cc48715e9 0x2be257dc0c701da 0x24a57cc339066e 0xdbc2b640938c3a)) (q (w 0x2bfe2be854295fb 0x2c0619c83371245 0x179216ec2dd14f5 0x2c0e19d83390512) (w 0x11ca582c6211529 0xcca583c339066e 0x1f52584c0190022 0x5fc57f4b0b95fe))) (q (q (w 0x288a586c33b066a 0x2c3e31083730a62 0x15ec2be882f1056 0x8bc0cf4b118faa) (w 0x234631088d09627 0x2c5619d83371489 0x2c5e0ca82c70559 0xac40ce82950665)) (q (w 0xd5c2a84b19855a 0x2c6c344807e9637 0x1f54199867b104e 0xad41638601052a) (w 0x184419c8337055a 0x64c5854b1b861a 0xcec19a8b1d8666 0xb1c5854b1f82ee))))) (q (q (q (q (w 0x20ac58f80cd0562 0xc34308833b066a 0xd4c2324b0b82ee 0x2c54587882e963f) (w 0x1f5455f88231622 0xc3458d8b0b162e 0x121c53f84649617 0x2b5c55f881f1046)) (q (w 0xbb43388592961f 0x20bc29886210c0a 0x1f540938b11162a 0x2c3c4138ae105db) (w 0x65419980cf019a 0x20f430a819d0336 0xcd457f45939616 0xc2c1584aff8676))) (q (q (w 0x2b5c5614b0f858e 0x1f545878617103e 0x2c7441580cd15fe 0xcd40bb85931056) (w 0x164e585883d0676 0x122c1b9842d0065 0x208c03f882f104e 0x1f542be8689162a)) (q (w 0xccc18582ad058e 0x2b0e4158339066e 0x2bfe14082c703d9 0x2c5450087d50352) (w 0x2c3e41583370aee 0x121c579caf3104d 0x2c3c41788d10916 0x33c0658ae1107a)))) (q (q (q (w 0xc2c15a40cf9586 0x16a411a4ac38c06 0xcbc10a8011011e 0xc9432f85c70b8a) (w 0x2c5442087f1105e 0x17f414985e50c52 0x1f5458885f7050e 0xc2c58b8b19056a)) (q (w 0xce441a87a50666 0x33c30a883d0676 0x16a60938b0b0b26 0x2b5c40f83531011) (w 0xacc16382ed104e 0x20f456185a9019a 0x2c2c2c980cf0c2a 0x291c56f40cd95c2))) (q (q (w 0xcd419c80cd01a6 0x33e1b98398819b 0x289a176c62914e1 0xbb42f245938066) (w 0x2bac41e833b0672 0x201c06687ef0512 0x2afc2458822819b 0x16a6298891685db)) (q (w 0x201a2e2cac1103d 0x171e06688390cea 0x19d630d848908f9 0x11da3d2c0df1169) (w 0x2c04413447781fe 0x118c1ed84648fe3 0x182457d8480905f 0x289e19980cd1072)))))) (q (q (q (q (q (w 0xcdc513844315e9 0x122457a4a278672 0x20e419c8337144e 0x20f45798123019a) (w 0xdcc47844898b8e 0xce419b84768b8f 0x11dc27f882288ef 0x19f4244447789c6)) (q (w 0x11f2066c0cd1072 0x11ea244c47900be 0x29c60838a2786f6 0x11ec1fe84490029) (w 0x12341cd88f108fe 0x23c602a805d0c36 0x15ca561c1070905 0x3fc16048f191e2))) (q (q (w 0x2b7e1a9854a95af 0x235a570c613163d 0x235e22184870c1e 0x54213834f0725) (w 0x121c46c84ad0a1a 0x20d41ba8ac9103e 0x2afc41180cd100e 0xdee1bd8482819b)) (q (w 0x53a256c41d0739 0x122c46c4aeb8142 0x10942944af389fe 0x12c42698a2895eb) (w 0x2bee1858b169453 0x58e0b1830b0279 0x2c0630a81950565 0x462585c0d311f1)))) (q (q (q (w 0x11dc2944b0f80de 0xbb6176815b085a 0xbb223bc44708c5 0x5458442ed9452) (w 0x111c5704a29906a 0x2c4629885509613 0xe4a58bc5010a51 0xdcc2ba4b1986de)) (q (w 0x13242574b1b8c42 0x186c4788a22963b 0x2c7e29888f186e6 0x2c8621580890171) (w 0x4f2564cac9100d 0x12c4069830b02b2 0x1fbc06685210226 0x179445082b91606))) (q (q (w 0x209c19d83390c52 0x136c09e42ed85da 0xbb40a8830b01de 0x138c28685071452) (w 0x1fbc55f8823019a 0x2362176c6291606 0x2be44624a2995f2 0x28a45238a1b0666)) (q (w 0x2c0c2f287ef050e 0x19bc420862905da 0x2bb455f88230886 0x33419d8339100e) (w 0x1492066cac9103e 0xe4a176c1191216 0x242e1b6841d06a6 0xfea50dc4bb08ad))))) (q (q (q (q (w 0x11244a543fb86a6 0x1544589854a9297 0x153a514c5ed0bfe 0x9142dc4a478b4a) (w 0x2bb6258864a9593 0x67a57cc6150565 0x16942a64b13845a 0x2c9645c82c29647)) (q (w 0x5400880190ead 0xc9c5074b27909e 0x8544a38979141f 0x112a594c27d04e2) (w 0x188423d847d06fa 0x65414982ae8897 0x9ce13482729657 0xeba596c61d0ad9))) (q (q (w 0x114a597c3d10932 0x18742ba44538c42 0xc744704b318b76 0x107c5014b338636) (w 0x85418385b4883f 0x16d625d8980860f 0xb024c0c0c51381 0x270607f88b99172)) (q (w 0xaa606482a90531 0x29921fdc61307f5 0x622501c61f0892 0x1a4c35f810314a2) (w 0x1922532c6d50da2 0x2cd617b82a10442 0x40c161805108e5 0x2ce607f82c2966f)))) (q (q (q (w 0x118a59dc4eb1145 0x121c4624b3d8922 0x13ac0a98522918b 0x27d61b989f4967f) (w 0x29d2469c8d308e1 0x19453b4b418a62 0x2d1607f88a29687 0x2ce60b581691671)) (q (w 0x2d1e221848715c1 0x1e7254ac5311529 0x17ec2414b498cf2 0x19fc3ce45fb8cbe) (w 0x18a427586569697 0x2d3e07f8b3a969b 0x22fa5a8cb390f59 0x187c1d54b538976))) (q (q (w 0x2d5603281da8757 0x120a0a1c1bf0285 0xc644da41bf81ea 0x50c184879d1576) (w 0x18843df81650502 0x50e3ce82c706e6 0x1794219883f0cad 0x16b43e6805d0c52)) (q (w 0x15cc2b68a751446 0x2d243e4816d02d6 0xc260a183730c42 0x1ec42458b431409) (w 0x14c43da802d0afa 0xdcc0a187950612 0x2d445a587c508d6 0x185417f8b2a805b)))))))) (q (q (q (q (q (q (q (w 0x54447e4143858e 0x34c01781190dfa 0x27ac37e42ff80ca 0x15430a87d713de) (w 0x50c13981ed03ea 0x1e7416387bf02ca 0x31417f4309832a 0x95c184802f0dfa)) (q (w 0x7b402a81c704aa 0x6540a1827303ea 0x1e743df8165058e 0x1b8c1334165805a) (w 0x1bc1f883670e2a 0x286453b85670ad2 0x7e40b6800702d2 0x1e542bd8b3903fe))) (q (q (w 0x1f1401687b902ca 0x10dc1a541659696 0xd9c38687010da6 0x159c2b4859707e2) (w 0x18a42f28a5d0a86 0x1c002816b02d2 0x1ef43d0816d02ce 0x15dc59c8b490f92)) (q (w 0xb43dc81650f6a 0x1f32016cb4b0f8a 0xb63ce802d0cde 0x150c2a085970695) (w 0x160b68167000a 0x119a0b2c10b08e9 0x15ca0b6c61306a6 0x1e620fcc1c106ee)))) (q (q (q (w 0x11620ffc02d1332 0x5ac15242678976 0x59e016879902ce 0x264217fc2f31235) (w 0x176c491430981a6 0x26f2371c0e307d2 0x26643d446fd8976 0x1e6459c87ad090e)) (q (w 0x1c2c37f402d805a 0x280400283f106ce 0x1c0b4857713f2 0x1ee45a587c51672) (w 0xb457084530f6a 0x2ce43d687a90886 0x3d40ff86790f92 0x34c0b581690586))) (q (q (w 0x14ba002c79d02ce 0xcec39740078676 0x59e19d8734805b 0x1db20b4c33b0e6d) (w 0x110c33a416b8c12 0xcee24383fa83ff 0x1a921fdc48f0f81 0x15dc500452f8c2e)) (q (w 0x1a962bb8aa68ceb 0x2ab2385c6191175 0x184c55b472f8c32 0x171e24685c68e6b) (w 0x2cba39bc4871215 0x15dc534476d8b0a 0x1e6625f8a3e8f2b 0x14da0f8c00b03e1))))) (q (q (q (q (w 0x185c56d4537890e 0x1e862bc8a0c8f3b 0xdaa3d4c5790d5d 0x55c515436b8432) (w 0x15c42f985748f5b 0x7c603a81f08ae3 0x72a2bac4bf15b9 0x15f443a41cb897e)) (q (w 0x1f43c747b18af6 0x1d441d47b58fce 0x5fc46f47b98fce 0x12cc25c83ae8f7b) (w 0xc5e29683168f7f 0xc5a34fc0190d3d 0x20449547c18aee 0xa8411d82d90176))) (q (q (w 0x24e416181d9054a 0x1f1600281b10512 0x1f140ec821b0541 0xa923e2c1b10512) (w 0x33414487c5003e 0x14b40d8857903b6 0x1f163d0858702fe 0x76a3e4c1850549)) (q (w 0x2a423e6c1b300d2 0x3e423947d7800a 0xb6c15f483f887a 0x25b42b3487585b2) (w 0x23f611f823b1177 0x1472485c0ff0229 0x2ec562451d90f2 0x2ee0028119022e)))) (q (q (q (w 0x1faa48dc0f908e1 0x1d0c27a492b8afa 0x2104449896d8da6 0x266607889ca9323) (w 0x272e08082910585 0x27ae25f895f08ad 0x2c9210cc2190315 0x6400d4a0181fe)) (q (w 0x28163c680150022 0x13e2506c49f0e41 0x195a27cc62106e6 0x1962317c62f09de) (w 0x1c541b44a19916e 0x13bc27888e09457 0x17fc2334a3f800a 0xf242904a5d8bd6))) (q (q (w 0x144d843c98a46 0x1a1e00286869363 0x1a2a004c0050011 0x14418468b800a) (w 0x1a5600286949063 0x1a4a346c0050d19 0x1436a4693800a 0x1b5e00286d68dab)) (q (w 0x1a42368c0050da1 0x143664691800a 0x81e00282068d9b 0x238253bc0051595) (w 0x1455748e1800a 0x2a9e0028ae89523 0x2b12556c0051569 0x145374aaf800a)))))) (q (q (q (q (q (w 0x23ae00288ea94df 0x2cca521c0051485 0x145324ab5800a 0x29961aa8398800b) (w 0x2ade34986cb0375 0x2aee42c85a910b5 0x1da2562c6930da9 0x89c2eb4acb8d1a)) (q (w 0x543ba4adb845e 0x2b7643680190022 0x159a574c695075d 0x2cbe1618b2b8bc2) (w 0x2cce0db831d1271 0x50259cc17f0549 0x2582118c2330462 0x2d0e2b8896182e2))) (q (q (w 0x1cee367873b0981 0x238450482451271 0xbd425f84b7156a 0x139438d4b4985ee) (w 0x18041784b4b89d2 0xa2456b42f18bf2 0x2d5e14087e496a3 0x2d5a5acc17f0d1d)) (q (w 0x184c56f4b5b8afa 0x228256fc5910b1a 0x1842b64b5d89d6 0x2d7e2c8858f0ade) (w 0x2d8638d870f06d1 0xafa1bec37d1585 0x6c40ee4ac38362 0x2b0e1448ac296c7)))) (q (q (q (w 0x267a5abc57b16ad 0x54c292499f80de 0x15340bb890096cb 0x1f942c8858d04be) (w 0x2d9e33f888d16ae 0x153a5b4c0df0229 0x7640bb829f12aa 0x225425d890f0362)) (q (w 0x2244341866f15ba 0x184c30687ff109e 0x22345ab8b670c2a 0xef41db825f0cfe) (w 0x21e43f2858d0782 0x2d5e0d88a0092ab 0x1f925b3c57916c5 0x1f9412f8b67133e))) (q (q (w 0x6c449f495592aa 0x267e32a82c4927f 0x25525b3c2f511dd 0x1a0443649558502) (w 0x220c2c8858f0e16 0xd7c2b8468192aa 0x217c2758a008e17 0x15c42b681a90c42)) (q (w 0x28aa5b5c5910b1e 0x1b5c1d34a2b8d2a 0x13ac341886c874f 0xd7c44a80ff08ea) (w 0x217c2b785710c3a 0x220c2c78591160a 0x5fc3ff4b6d92aa 0x68c5ad82af03b2))))) (q (q (q (q (w 0x2234106825f0a3a 0xedc1de83c10d02 0x179c0d4832f065a 0x8440e2800b0bee) (w 0xac21dbc7e516da 0x213c0cf83451616 0xedc56f854d0a96 0x179c2fb81c50016)) (q (w 0xcb42c68211041a 0x1644582885f065e 0x2db44aa88830b1e 0x8345af81c4841b) (w 0x2554441821116da 0x6a41af897c841b 0x832108c56f0ada 0x10f42f2420d8502))) (q (q (w 0xcbe01685e4865b 0xede07f8a350d11 0xb12106c20d102d 0x61a1dec67508da) (w 0x8942a043c1804e 0x15e449f4591843e 0xd9408189dc8d03 0x223635f86d08fcb)) (q (w 0x24fe31584b70c85 0x25560d88abd057d 0xef60d883bd16ad 0x16e44eec6d70edd) (w 0x2af63148644946b 0xa82585c4b51361 0x13ac28f4b5b82fe 0x2db621a845696bf)))) (q (q (q (w 0x290a421c0df1085 0x1b425b7c0db01aa 0x2cfc3c64b7191d6 0x10441b9843110be) (w 0x163c10685d716d6 0x2cfe33788950b1a 0x13ac4278a7310bd 0x149429184b10976)) (q (w 0x1044218878d02a6 0x16342c7820d0bae 0x44a42fc66f112a 0x1c7c05f8a7381ee) (w 0x2b7c43c852d0bca 0x12f4275872d109e 0x149429184b50976 0x160c218878d02a6))) (q (q (w 0x175c2088629106a 0xa242c6858f041a 0x19bc44a885f0ffe 0x1a0c4368b3f1106) (w 0x83640b86791122 0x14fa2c1c6950e65 0x2ba22c6c54314d6 0x12ec4a2458f81aa)) (q (w 0xa2e14582a08f1b 0x1ffe27685af0cad 0x134c27f84850a51 0x1d6e348875a902f) (w 0x19d241ac0d70229 0x2bba0d9c1b306ca 0x29cc346484f8c1e 0x23ac089485f954e))))))) (q (q (q (q (q (q (w 0x21e6245897690db 0x220e36881af0d19 0x224607c80fd0d29 0x225631682f50c89) (w 0x26ba4bbc34511f1 0x26be07f80450086 0x1b1a090c2e10241 0x27aa170c1bb0d9a)) (q (w 0x2440a04a6b886a 0xd6e076835a94e7 0x159a56fc1a90589 0x12f441b4aef8bb2) (w 0x2cfe27283ae906f 0x1f925b5c1030d19 0x9242b347e58372 0x3f408a4b738482))) (q (q (w 0x1440ee4b7580d2 0x2de61b48b77808a 0x11ca5bdc02b03bd 0x2df6448869506ca) (w 0xd345bfc4990b3d 0x115a5c0c709075e 0x179252bc34714ae 0xfc4508449d893a)) (q (w 0x2e16278846f1707 0x2dc203809706fd 0x2ddc239437f872e 0x18a203c8910d2a) (w 0x16643224063896e 0x272c2c38ae896ef 0x1b4a5c3c1b10f42 0x272c38681cd05be)))) (q (q (q (w 0x26bc5c38a2b06d2 0x242c55c83cd0692 0xfbc55f845908b6 0x3fc45184350d12) (w 0x3741f78a2a970f 0x22443df4b8981ae 0x116428c84e90226 0x1a408a4b8b886a)) (q (w 0x11cc02881da971b 0xc7a5c7c0fd00d2 0x19541478b918de6 0x1e84161868b0492) (w 0x228c0d881b3077a 0x2e1c06b80dd01fe 0x1b3451f8b90877b 0x7740bd823b14ae))) (q (q (w 0x2e3c16285e1051e 0x2e240d78b3700d2 0x10d43448b87077a 0x223a1dec0ff1146) (w 0xa1c15a86110c86 0x17940bb84550616 0x162416f86e7102a 0x34c1de85850b16)) (q (w 0x1b9e21a80cd170e 0x28c414881210185 0x26bc1d786b70d2a 0x242c55c83cd0692) (w 0x1a241f7845908b6 0x30e07f88a3086a 0x13bc3ee86710fd5 0x2df452b83af09ca))))) (q (q (q (q (w 0xfbc3f187d50a5a 0x3fc45184350d12 0x1f7433389068243 0x2dda35bc46b0cf6) (w 0x1e862778ab50b22 0x1e8452bc66f0fd5 0x1442ee85e1058a 0x1a241f78a2b166e)) (q (w 0x48435b87e9086a 0x1f8c06180dd01ae 0x15d407f88a30faa 0x3fc45186b70fd2) (w 0x1eb2090c6e70fa6 0x1f5a35bc75d00e6 0x189c32b46e781f2 0x19dc4394b778c96))) (q (q (w 0x2e4e19a87d69713 0x10bc1cb4b9581f2 0x1464498886b0f16 0xfbc032806d00de) (w 0x11cc08a811306be 0xd1419a83cd01fe 0x10d422c845b1572 0x14923c5cb450242)) (q (w 0x2e5e3df8457078e 0x101c34a8219171d 0x94435b44078d8a 0x1d7410a86b3085e) (w 0xa4c14a81270122 0x4f40a0819d0336 0xc540ad8af10562 0x1e7c407881b0c2a)))) (q (q (q (w 0x12fc128c20d1022 0xb5425880d3078a 0x10be090878b0c46 0xfbc2178815075d) (w 0x3fc583840708e6 0x4843c580dd01ae 0x2d1424c84350536 0x10bc40a87be885f)) (q (w 0x1e2c06e80d7080e 0xfbc583829b0242 0x2d1421a80ff08e6 0x1b161d18b80885f) (w 0x135c1284af189ea 0xf141e7894f1036 0x205431184ef075e 0x205416a8af1101e))) (q (q (w 0x11cc1f780d30c46 0x2c1c2038749168a 0x1e2c06e80d701fe 0x10bc22b829b0242) (w 0x86c0ef4251886a 0x2bc631682f9043e 0x2de25c0c0650731 0x1b041b28b8f0432)) (q (w 0x1c5437286eb0d0e 0x8640ed46c1880e 0x28ac36181b116c6 0xa1c52742198d26) (w 0xb5410c8b37171e 0x34c40886151702 0x2c1c23983ef06be 0x1e2c06e80d701fe)))))) (q (q (q (q (q (w 0x115c1a2829b0242 0x12545a28435085e 0x188c23582510a2a 0x19ec43e4219889e) (w 0xbe4322425190ce 0x130c2c5820503fa 0x2e3a0fec73f075e 0x2caa217cb37131e)) (q (w 0x6c416282c30caa 0x94430a842f1456 0x7f425f82518616 0x126427a876d0d82) (w 0x101c3a4847307de 0x34c21a829b160e 0x9420fec0dd01ae 0xe8c1e784f5129e))) (q (q (w 0x1c2423983ef069a 0xa6c58384070e92 0x34c0fe843508ae 0x1a6a0fec0dd01ae) (w 0x21f2128c7bf0976 0xc7a261c87f0cce 0x178414785670492 0x1bcc0d882c50586)) (q (w 0x1854217868b1456 0x10be239830b0986 0x190c324811115e1 0xf1c1e7842f0a4a) (w 0x11cc069834d0d82 0xa6c58384070e12 0x7f4275825108ae 0x11cc1f784070432)))) (q (q (q (w 0x37406b80ff160e 0xa6c21a8b450f16 0xf343eb41118242 0x86601187d683fb) (w 0x4541f780231261 0x8c08c425188e6 0x116c22c8b8b0a32 0x3fc128442f886a)) (q (w 0x1f540908b451572 0x116422d83cd0fc6 0x942261c111086a 0x116c1e688a31572) (w 0x3fc360c43508b2 0x253c33b87e88e2b 0x14c430e8a228edb 0xd9427787e10fd6))) (q (q (w 0x1f543eb8931007e 0xfbc1af87df0fc6 0x1f5e5cb83ae8f17 0x1e2a4c7c1110fa5) (w 0x10d423980d701ba 0x130c09080ff1146 0x6743a7478b8222 0x2cdc14382b50246)) (q (w 0x58c1d78695007e 0x1e2c22b84b10932 0x35c06e87e30faa 0x228c21a847307de) (w 0x130c069830b01fe 0x263c09087df0c2a 0x13d20b1c1110fba 0x1f5434587430eda))))) (q (w 0x1fa23a1c7dd07de 0x187433d87eb129e 0xd943f085311446 0xf3c3a1835f007e) (w 0x11cc06b80dd08aa 0x1f7c07f88a3086a 0x130c4c787dd0242 0x11560b183a30222)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144296340689158281091032394228289358675972),(3,222108194734179),(4,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(22,218259904036963),(25,118761216065669),(35,53332488609824),(43,1108012517093875847),(49,68725584339004),(63,1026920227353051177),(64,468430992672219143),(73,1148555359436914878),(74,70730204196258027511496836),(76,140203034378340),(82,113260906021007),(84,564564738657337358001124933777),(85,136354073288824),(87,53198897996225465208152199),(88,8117490733720645304465),(89,7674638251220450508936),(93,3099395315890183536646),(94,155035032051733),(97,3911164655023249965076),(102,67),(103,1040450275608395912),(113,572024229395554336),(136,54710091988563471920439337),(141,9150521906049252991096),(142,8523227183),(144,54710091988563472859979861),(148,1126021967399051411),(161,1031430430090764457),(177,448185073570311966920175951948),(178,423386198426525717),(179,224307217989731),(180,216060880781411),(181,1121517267924459668),(182,1031445275242807444),(195,10773132750418941878276),(196,10773348923201055662084),(197,10773348927599370608644),(207,810742502202318980),(208,1026919682631073957),(209,1026915284316102788),(210,1026919682362613892),(211,1026919682631049348),(217,4464575992130506661895),(221,10847144907794660253702),(223,9076798001593970114583),(226,95668787273862),(227,126455515504774),(229,68725181653069),(232,2751725575),(234,7674714826158011170952),(248,8523422683936004055175),(252,1108012517094137991),(254,30226576895548098724544516),(255,1121518367436087446),(259,1806001728584532012),(262,235),(264,1108016365720846423),(265,269902968788186869195566759980),(268,30225949706249592599814150),(280,1067474069577007252),(286,108312969494662),(289,3355828239),(291,990910679573176468),(296,144296340851476987808024374821576117501972),(301,131401304367238),(307,563003285440184340),(313,8633945523490613698722),(325,32989308690468),(332,102266662445202),(340,102266997989525),(342,846777897163456660),(347,101167217877125),(349,1148553160413692070),(366,53881573187643),(367,58830852235300),(368,262474118076930293647676858374),(374,7969876198701979140116),(375,12950091770787864870978),(376,1022421581635739802),(382,33539064479766),(383,103913848479780),(387,626471413061316077540284399778),(388,990910679572062229),(395,3837386693623106936873),(406,549493036447842323),(407,14647264289761727758386),(409,80273342496835),(413,125908847091925),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(421,1459212463857246212),(422,1459221259950268420),(429,1031445275444158597),(430,1026937276964839556),(435,1468220762757849094),(436,1468229558850871302),(437,563007134804353069),(445,74357129229057803783684231),(446,9076838537839242788999),(447,569517103277352646072343863432),(453,56631627472937),(464,69826370846779),(466,16980410468),(467,33551602663459632861003820),(469,1148544913472413846),(471,15053020595190753755202),(473,923326993851793540),(475,5839044670),(476,932334193106534532),(478,299613529878659492927129534505),(479,986377388634980484),(480,10773132750418941878293),(481,119860593524899),(484,53332622811168),(489,127008492937429),(505,38387453479846891496267846),(509,125909182619784),(515,67958890902716908795147193889167917060),(527,1071978770998018193),(535,32040113316027771843526676),(544,7674714817361918148744),(549,69823657410009289765077124),(552,4501446957881608413234),(553,127008023158934),(554,448185073570311966920175951941),(560,990910679573102740),(564,9261364524272049627284),(571,9003002018649833898131),(573,999917878962077846),(576,9002984002601855647877),(580,9076798002144061571207),(590,441403896880578610),(593,9408947493957323702462),(598,118761148940424),(609,54710091988563471920439316),(610,8523702366),(636,1040455223679320279),(645,1148536666665402575),(654,1026940575633997924),(663,990910129817288885),(667,9408956488511254487160),(679,129757741613220),(682,172881056695185275556332245608118544809988),(690,3837386691975785865248),(696,130857387475110),(698,563007134804648013),(705,222855202075917003446466691076),(710,722988418740655753939327975428),(711,2150158270771006118239077111218180),(712,468429893160902701),(713,8412688191693260423366),(718,1639370194458083372),(719,50583642480708),(724,127008962683044),(725,1135037413527748780),(730,563003285440069692),(731,1648378493358686254),(732,1648386740299874350),(738,14227628085),(739,1121523315238346888),(742,1144045712428351662),(765,631423777755100336306609701014),(791,69826371084375),(796,1148553160883421371),(798,1103494072113733764),(816,16711139452),(821,311992929939422362203222278210),(826,544992186539229222),(832,463926290513526825),(835,1751936540138848260),(836,5839142982),(837,1769950938648330244),(838,1787965337157812228),(839,414377898519330836),(840,1751958533056086060),(841,1823994134176776196),(842,1842008532686258180),(843,81919790981188),(845,8456732779),(846,27491079413798),(847,8634058124478226407589),(848,3285261),(849,9003002017000365523125),(850,544992186538844167),(851,572024229395554366),(852,68725651152941),(853,17047724158),(854,74961370777932934717407352),(855,468430992873914404),(857,119860593524928),(858,3318043),(859,7674710322558450933892),(860,3318049),(861,3350817),(863,3252517),(864,32040223960462316294815764),(866,8275485591804860815202791891419140),(868,3252519),(870,1769972931565568044),(871,14352044320389790793794),(872,1783483730447679532),(873,14499618272979467206722),(874,1819512527466643500),(875,1842030525603495980),(877,136352394887288),(878,2072702),(879,3285297),(880,122408425186410819356295234),(881,4685909891720273322016),(883,247614304797868557027942383620),(887,3350845),(888,3187007),(893,3350847),(894,4612122914324513988628),(896,3219781),(897,3252549),(898,563017029805285453),(899,3318085),(901,130857387212871),(903,3252551),(904,3285319),(905,3318087),(906,3911160151423622594580),(907,14794766178158820032578),(908,14942340130748496445506),(909,14610298737421724516418),(910,14942268070955837972498),(911,14647120165776485146642),(912,14757800630218742456338),(913,73752444949314404689027219),(916,122609976475774),(917,46731995906053),(918,119688342092277903713206338),(919,1121530463137751224),(920,1144020420103487504),(921,15052948535398095282194),(922,1031448024491663570),(923,125908511531215),(924,135255434059942),(925,262472305979671137239970709570),(928,74357129229057803178737672),(930,3318111),(931,80273342496875),(933,53332421550148),(934,3252585),(935,756685010740740136),(936,1026900988382969956),(939,954843394345042004),(941,1643872141999194156),(942,105562915258500),(943,1144034165945630846),(944,4021840609817492029444),(946,1134987379439861884),(949,1143994578694602878),(952,963850593599782998),(953,1035908187637710950),(954,1008886589873487968),(955,74356907868128918664118280),(959,810728206269186100),(966,563003285440184373),(970,544994935452770340),(972,68726255427661),(974,544758000333941088814342766726),(976,11602063208964359515170906937417545555881677570111),(977,3984965149811403989012),(978,47834460495904),(979,3984965149812410720297),(980,463926291520102436),(982,7674710322558450933896),(984,1035953266741813289),(985,3837377668281373466665),(986,1116968032187777040),(988,9150242661430939549736),(990,55528894308372),(991,123314344747336099095494722),(992,4464575992129231691817),(993,1117012568181407864),(994,56631627259945),(996,454892702778163205),(998,468430988847120391),(1003,8275485590897981956027835883208736),(1010,57181517570055),(1016,123153825849411),(1023,572024229798355023),(1028,9002979499002228670612),(1035,1013428127954239648),(1040,9002857885867424759941),(1042,1747442840008957956),(1044,563003286044188704),(1046,4612172464368527310884),(1047,9002984002601856114836),(1048,262468981064678267941168398340),(1049,122609976574144),(1050,46730720731144),(1051,563003284902903825),(1053,1116972980930379896),(1055,5839044627),(1057,46733808074805),(1063,1139531666433941652),(1071,540389003854550648213962006995134970904580),(1078,1787965338097451012),(1082,4094124070),(1084,1013430876867526816),(1089,2150098843603384418182525842767876),(1094,1319612968828518444),(1096,1842020080779714564),(1098,68726724976693),(1102,46732801212438),(1103,846777897163497605),(1104,69827377741886),(1105,51682885672982),(1106,563009333223923780),(1107,69825297276990),(1108,8633945523490613641361),(1109,436895898266763281),(1110,46733271146546),(1111,5704745013),(1112,468430990793293846),(1113,130857387319462),(1114,5838733332),(1115,8254898198),(1116,51682885484566),(1117,495453140528119846),(1118,4161183766),(1119,50583374045204),(1120,73751411787513494880026761),(1121,846776246486589580),(1122,118211795656837),(1123,138549270642784),(1124,1053948428495978658),(1125,495453140528439366),(1126,119309897498708),(1127,1108012517094514854),(1128,1040450275608510614),(1129,572017632124526614),(1130,968383332164452484),(1131,139102651064525),(1132,122060287959175),(1133,8412724170455587283040),(1134,9113790554088039424148),(1135,3557064724),(1136,262470492037476332793191841836),(1137,1098981675520925843),(1138,9002970478057333629075),(1139,6936804533563641110676),(1140,9003024538847128756372),(1141,218257487486980),(1142,1139529467276443796),(1143,4026966036),(1144,9187532518028922773672),(1145,1108004270019068039),(1146,118761551667347),(1147,69219120699700039325655188),(1148,47834460618772),(1149,69825498669118),(1150,468430989384081446),(1151,46733808001044),(1152,468430989316923428),(1153,869295894495019144),(1154,74357940935342691024781490),(1155,9371909852130196578344),(1156,118761551667348),(1157,5838635016),(1158,16711860310),(1159,69827377725500),(1160,136903425769556),(1161,16711843924),(1162,628941247698974383220416757902),(1163,125909249728676),(1164,74357940935341590908985522),(1165,51682885648403),(1166,118761014722696),(1167,118761551667336),(1168,68725651243059),(1169,572010484829143110),(1170,13540387581146570522690),(1171,274854729019115366590001463342),(1172,3288719382),(1173,9371702663459204046949),(1174,130300517498940),(1175,4026966052),(1176,262473514794756239832709087236),(1177,1053948428160475298),(1178,572010484829167686),(1179,16980336855),(1180,4161183782),(1181,130300517498972),(1182,1098981675520925859),(1183,68726725238869),(1184,90713266470932),(1185,1099004218328064196),(1186,50583239802933),(1187,1148555905367113890),(1188,69825498636358),(1189,1108005919353659542),(1190,9076798001593969074199),(1191,69827377856604),(1192,67626139820052),(1193,1121526064957112516),(1194,468430990793490473),(1195,103912238432348),(1196,22542136033297),(1197,74357940935341591244529842),(1198,10133700628),(1199,563017029805252677),(1200,8634116660276118233255),(1201,16711581748),(1202,50583239688245),(1203,5704687652),(1204,137997098778716),(1205,17047691390),(1206,311992929976338370547801489474),(1207,9408965512754617892927),(1208,563009333223923732),(1209,68726725247027),(1210,74357461301979076122427542),(1211,108307734503444),(1212,1053946228801650850),(1213,1031448573777313925),(1214,5839044646),(1215,68725651431484),(1216,999887088206897294),(1217,1126021967399051474),(1218,140202498285778),(1219,1139544861513105572),(1220,382843355278901268),(1221,9002839869819446468756),(1222,46732801359908),(1223,58035117819528148075339861),(1224,76771438557433324471173196),(1225,50583374045237),(1226,563003285574426677),(1227,5839167558),(1228,7859209291242790887558),(1229,9408965512754617868478),(1230,1148553160883396798),(1231,572018181947047958),(1232,1098984424299995299),(1233,9999482902),(1234,12818104342),(1235,47834460635158),(1236,3557081110),(1237,9194176534),(1238,136905708183736),(1239,5838544903),(1240,314470321470415540720478142508),(1241,572010485164728352),(1242,869299194305118384),(1243,29139205685253),(1244,990895282853150867),(1245,7674638263316085088398),(1246,563000534983155732),(1247,990912327162527892),(1248,6308945982),(1249,563017030140862524),(1250,139654687866976),(1251,9002984003701568995476),(1252,4949472500775113761823840770670740),(1253,5838782483),(1254,4058752127208035762198),(1255,7674638264415596716168),(1256,1121523316177813670),(1257,1053948428361777314),(1258,9003074083391569952837),(1259,68726725247067),(1260,7822234720708013883476),(1261,1108004270019068111),(1262,1652879341253935148),(1263,123709555245192),(1264,1121523316177961144),(1265,1126004373065261234),(1266,846777897163235461),(1267,1108012517093662791),(1268,990895284665188500),(1269,563017029335531597),(1270,1022420481855627428),(1271,1022418282630906004),(1272,1148548762367180966),(1273,127008761372838),(1274,127008962699430),(1275,122602056712224),(1276,495453140528439334),(1277,1040450275138142343),(1278,15101067388),(1279,8117414159882596286597),(1280,6308945958),(1281,1148538315999994054),(1282,981897982155816976),(1283,1108016365720871110),(1284,69827377872958),(1285,125355601207437),(1286,14757823148216879308818),(1287,1148555356550946997),(1288,69827377872990),(1289,936844940499099788),(1290,16912466044),(1291,4021863141561068068946),(1292,69826370846742),(1293,563003285440184388),(1294,968371786755506323),(1295,14429888659),(1296,34088216174613),(1297,9076838540037124849798),(1298,490942942623146004),(1299,8191327264457945694343),(1300,8449559153044570308740),(1301,30830486412040401280090116),(1302,269901155104287026273338302525),(1303,4160929811),(1304,507923),(1305,572010485097603104),(1306,38085258972469627871150124),(1307,7674777876553801015436),(1308,4021863141561068118101),(1309,1032316),(1310,12886220816),(1311,2576128491667288936085707345477676),(1312,56628204453895),(1313,2150190453584585924434242635448324),(1314,468430992672604201),(1315,125907236135076),(1316,9003002018649834406069),(1317,1117015317564457080),(1318,807170154911494033511581073447),(1320,27490542338055),(1321,936845490254913669),(1322,936845490254913671),(1323,106114147401768),(1324,7637744768020833730696),(1325,70730204146703035830247557),(1326,1022438075987951764),(1327,563003285440167968),(1328,16912310332),(1329,1747430194417139756),(1330,972894630789054597),(1331,8412683654553561759844),(1332,486445941273698340),(1333,563017029469773901),(1334,8389484636),(1335,4649056922774018572332),(1336,999917878962151559),(1337,544755279439118145865087320196),(1338,140203236540631),(1339,262473817100029646078455365636),(1340,6571768138067424790125688861827108),(1341,67076786634811),(1342,55531511914501),(1343,959375034069352613),(1344,68725651243067),(1345,9408965508355497582782),(1346,7010550965915685666961),(1347,1117010915222388856),(1348,69827176046639),(1349,6174711875),(1350,16979918888),(1351,73752924488084832814137492),(1352,3910970979345934680080),(1353,7674638263316085088392),(1354,1108016365720871127),(1355,9003002020299101733012),(1356,9999482888),(1357,1099004218327867565),(1358,9076766467046702309459),(1359,1099008066954502308),(1360,414377899525939223),(1361,37480722203628425615786028),(1362,1121526065091354820),(1363,20605184100368234123130393486312914948),(1364,108864805675144),(1365,1121527164602982497),(1366,25389877416323669033009156),(1367,3099395315889445421062),(1368,3984965149810598518789),(1369,32039854998555396720312336),(1370,314468809833471633322033012780),(1371,252559716987521837668862312452),(1372,52232909922324),(1373,7896165820435117408342),(1374,69827377856572),(1375,712771),(1376,5704802357),(1377,56629010014249),(1378,262463237744553761983627837444),(1379,1108007568553975958),(1380,1648386740299874343),(1381,1652857348336697348),(1382,75566940623003906559590578),(1383,549493036112388155),(1384,9003002018649834406021),(1385,9187469459386929922181),(1386,56628204609558),(1387,5838979122),(1388,1135029716073300092),(1389,130855843766437),(1390,1008926177124515936),(1391,11207688214),(1392,1031443076219551892),(1393,486445941273698372),(1394,184724061036560),(1395,468429892825489444),(1396,262470492037476332790507159556),(1397,8191286718314249896071),(1398,9335178535360133562461),(1399,554003234286264358),(1401,15101255815),(1402,8302034753247350726816),(1403,120960776315013),(1404,8449437547608159846548),(1405,1031430429688012948),(1406,1108016365720846543),(1407,869294245227577508),(1408,8449437547608159887508),(1409,8187830325),(1410,130857387704535),(1412,1031443076219043987),(1413,21104030009139818081447655068085469228),(1414,544991084745760809),(1415,22542136016913),(1416,1099005318040944804),(1417,810740302977540228),(1418,57181517406249),(1419,8302025743848535875744),(1420,1040450275138724036),(1421,130857387614374),(1422,9224385468831423414426),(1423,9187532518029124100264),(1424,923334691372802184),(1425,1099004218327802020),(1426,51682885287958),(1427,981901280825409620),(1428,9408893419422357930129),(1430,1148548762367180998),(1431,495453140527923222),(1432,140203236311206),(1433,69825901010991),(1434,563000534513369133),(1435,47834259144711),(1436,454892702778335252),(1437,572010484829167638),(1438,9187577547977010069652),(1439,1010191112170186332089059213378),(1440,140203236565207),(1441,71939720383737310022566057),(1442,6308946005),(1443,125908511531156),(1444,2576175536713549185944262510354485),(1445,119687567288493311217205314),(1446,572025879535558743),(1447,69825498636373),(1448,5838979125),(1449,563003285574426644),(1450,617050326306177060),(1451,56631157776425),(1452,3726656680787848798228),(1453,454896551270432809),(1454,572025878663061566),(1455,572010485164728400),(1456,262474119257666047147430658054),(1457,468430989316923400),(1458,53332488618001),(1459,68723436593172),(1460,46732801130504),(1461,14647106643978392584196),(1462,50583374045252),(1463,2150190453584585937947240675246101),(1464,32038969451239472898433028),(1465,468430992672546863),(1466,47831507435527),(1467,626471413061253009550160543838),(1469,3837233542096905895941),(1470,123616465476733269268643844),(1471,52232909922372),(1472,118760544960521),(1473,572025878461669447),(1474,572025877991931983),(1475,3837377678728411553812),(1476,139654956302432),(1478,22541464928263),(1479,3837314625581896466439),(1480,1765480327390117934),(1481,3689691126247949647876),(1482,30226355566146061204504580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753631,get4 s2753631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c25f867b0fd1 0x10d43ee816308aa 0x115a0b1c111131e 0x11408b834d0a32) (w 0x10d45a587030d1a 0xbe40fb831e88ab 0x1a2c34986f30dda 0x18b445b8b370e87)) (q (w 0x1db653586490bba 0x115c1e786630fd2 0x241c27584550972 0x3fc451847302c6) (w 0x1f8c26180dd01ae 0xa6c09081110faa 0xa9a088c43508d6 0x81c37541218c82))) (q (q (w 0x2e54128416385f6 0x94619a8b750ffa 0x162c2c4828d0bc9 0x86608a86c10432) (w 0x86419a8b750dcd 0xcd455c8b7504a2 0x10d422c845b079a 0x8665a28111170e)) (q (w 0x37c3fe87ef0779 0x18a453583ae84a3 0x1fb21dec4ef09e2 0x130e10c811101be) (w 0x1ff43f783a90d89 0x13c433888048d83 0x1b163fe87ef075e 0x1b04362839f09e9)))) (q (q (q (w 0x200c1de87490fee 0x94420384c30cf6 0x35c3f787fd0fee 0x44421a821901be) (w 0x1b44854219968a 0x1fb210cc21901ba 0x13ac128c8050cde 0x101e10c8111168a)) (q (w 0x37c22c85190f49 0x10d410c8b45080e 0x1f8c3ea80c28433 0x86408887d101be) (w 0x37c3f187d50e2a 0x44608882190fa2 0x2dea203c42d0725 0x9c0ef44c38046))) (q (q (w 0x16242f241df803e 0x98436846c18b16 0xa240bc855484c3 0xb6432d455582fe) (w 0x14c459646c58c62 0x1c6400346e78b76 0x12fc25b871a800f 0x98613182608f17)) (q (w 0x203a3d2c5a10a9d 0xbd414544d789ae 0x11640fe845a8517 0x3840be88de83fb) (w 0xb8e17185e4916f 0x203a4c7c973057d 0x19de33b8a4f8cf2 0x21ca01bc0371625))))) (q (q (q (q (w 0x19944074ab98cf6 0xaea332cb890cce 0x15aa15dc61d0a62 0xaec449456b8362) (w 0x28ba578c88110ee 0x6c41b44a2f8202 0x2c4e298854a960f 0x232210ac20d0429)) (q (w 0x8344bc48c9841a 0x274e10689d292f3 0x22a2008c20d0021 0x83400a48a9841a) (w 0x661068018802b 0x24ca52dc20d14b5 0x83404a4933841a 0x23c610688f0812b))) (q (q (w 0x2c7a139c20d04e5 0x8345944b1f841a 0xc1e10683069653 0x2d0a34fc20d0d3d) (w 0x8344b04b2b841a 0x1fb43338804841b 0x2cb6536888e92c3 0x1dfa53dc62d14f5)) (q (w 0x164417c4b438022 0x298e3488a6296eb 0x1d925bcc5dd0c89 0x72410c4b7b8032) (w 0xd1c5be83ae8433 0x116422b8a8b01ae 0x28f2545c43514fa 0x2a8c2a04a3d82b2)))) (q (q (q (w 0x2dd40fb8647030e 0x17742f0828f063e 0xb1435f86fb0dde 0x14438d83af166e) (w 0x2a2c344834716c2 0x3fc21780dd08ae 0x10d427484e5019a 0x203a0c3c29b0432)) (q (w 0x1bee33783478cda 0x1bec43986831039 0x20f42174187830e 0x2dd43234b8796a6) (w 0x2cdc2ee85e1051e 0xebc5458b610dde 0x37c4018575134e 0x10d40668b8701fe))) (q (q (w 0x15d60c384e509d2 0x116406f86710fed 0x15d62ba8187086a 0x2012377c9450fd9) (w 0x1bbc2ba8945928a 0x2cda0c3c435030e 0x185454745758512 0xd140698a8b832a)) (q (w 0x226c43f8a1b16a6 0xb1c0c384350cde 0x2bec4334a1b8222 0x2a3e088867101a6) (w 0x2a3c0698afb10fd 0x116450d8111030e 0x19bc4a24a1b886a 0x2d0a50dca1b086a)))))) (q (q (q (q (q (w 0x2c8a547c019002a 0x2be43db4afb8322 0x291a57cc17302de 0xf3c3b641918322) (w 0x3fc40d880708aa 0xd1c21a868908ae 0xa6c40e80dd01ae 0x61c50d84350dde)) (q (w 0x1fda0c3c43508b2 0x199c0c343478cf6 0x19ee139833088ab 0xa4c0ac86ef9192) (w 0x34c15682b1031a 0x10bc3b6c2c70f9e 0x18441868ab91082 0x61c21a8455128a))) (q (q (w 0x643a7430d8222 0xd145c044558022 0x10d422b868906be 0x1df403e8398928b) (w 0xd7c4a2811702a6 0x3fc22b8689068a 0x11ac2278515092a 0x10d410c87d30c46)) (q (w 0x61e0c3830d0cca 0x2372186c3290429 0x35c5be46658bce 0xa8246ec4350ff6) (w 0xfbc34449458bba 0x4400a8b7a9437 0x2ae62b081ba948f 0x19d24a2c9450c8d)))) (q (q (q (w 0x2a9a33ac8cb1592 0x2b2606e8117135e 0x12ec24c80cd01fe 0x61c27484b90a32) (w 0x2c8c066842e9647 0x10d450d896c9647 0x61c25f80cd0932 0x286c33688709437)) (q (w 0x2c4250dcb230cc6 0x25b2591c615032a 0x61c24c84bb097e 0x10ba4b6c99707de) (w 0x126428c84b91592 0x10be4cb83ef01fe 0x1c52564c067022d 0x49410a40c38186))) (q (q (w 0x2ae655c85e48e2b 0x25b650d884112d9 0x2e2233dc1250cf5 0x226c4208187085e) (w 0x278a0c3ca1b12da 0x61c5a2442f8bde 0x25b626786b2830f 0x286e28485110d65)) (q (w 0x1152252c62b0949 0x9040dd4455802a 0x22441f483ae8c57 0x3742918a330792) (w 0x2d0e19b84eb0216 0xbe25bacb4f030d 0xd342cc8535159e 0x18a422b894f121e))))) (q (q (q (q (w 0x2dee44883bc959f 0x2be4185867b0279 0xb1425883190f42 0x2cdc02885e1159e) (w 0x35c06e81590d2a 0x44421a80ff0d12 0x1c6437683bd01a6 0x13c455f86cf0dfe)) (q (w 0x61c277862914d6 0x1e8458088108cf7 0x14414385e1058a 0x35c06e8695166e) (w 0xef433d80ff0d12 0x44421a80d3157e 0x61c3148a6b09e2 0x1bbe09286ee8cf7))) (q (q (w 0x19ec22d83350185 0x1bbc09e467b886a 0xc042df8b2a95f3 0x2ad410b8af913a6) (w 0xd7c56784b1058a 0x2dec34a847300a2 0x34c06b80dd11ba 0xef43cd8111086a)) (q (w 0x1fb45ba87f702be 0x1b3c37f87190dda 0x18a453584f10fde 0x30c33d818709de) (w 0x24b233dc67b0fde 0x14c415a854d05e6 0x1e844088615032a 0x204c16282870bc2)))) (q (q (q (w 0x1a545be8051166e 0x1a2406980d701ba 0x10d416380c301fe 0xef43148a6b09e2) (w 0x423d0c187157e 0x2cac3bf85c9011a 0x4940938123042a 0xcac3cd8141027a)) (q (w 0xb142588ab5042e 0x237401f8051159e 0x35c06e835f0d2a 0x30c07f868901a6) (w 0x1e843fb87ed02be 0x1b3c1de86ed0dfe 0x29ac33d8abf0e32 0x2dd408884350c52))) (q (q (w 0x57e0c384f109de 0xcc41f0827f0121 0x1bbc4648af90272 0x5bc0c68193077b) (w 0x34c1858159055a 0x17244fe880e8b93 0x172406680c28b93 0x17260888b7502be)) (q (w 0xd1e3f683471005 0x17260af8b750b92 0x7a40488421016d 0xc7455c41e9831a) (w 0x108616082c30ca6 0xa1c15a88c103d1 0xf1400a80a10842 0x1a5434583af0d8e))))))) (q (q (q (q (q (q (w 0xb1c066875d007e 0xb0418c814e8143 0x4410a82870146 0x2340458109056a) (w 0x48c050800b0326 0x50409e8125024e 0x184418a84d702b6 0x206c06980d701ba)) (q (w 0x265c061880f0f3e 0x10d423582c701fe 0x13c427784e30432 0x17241a380cd030e) (w 0x2d145ba811102be 0x50c13981f48117 0x37434a408d832a 0x9242db40a181ae))) (q (q (w 0x44611082a08213 0x6220a1c68313f9 0xda20afc2a3043e 0x194c38985e50ac2) (w 0x108416182c10d96 0x8644cb84f108da 0x10d42ba8289030e 0x2b2045cb450116)) (q (w 0x20520c3c2230436 0x86643581e98d06 0x161c2c5865709d6 0x19c443542238116) (w 0x162c2c286430976 0x88c44988150d36 0xa24360408b8116 0x22c33e88008447)))) (q (q (q (w 0x228c5a1846e84e7 0x8945314347886a 0x1e7a26bc2490843 0x1a0c40c45759342) (w 0x227c47383bc8b6f 0x16fc2b743bd8616 0x8544a38a0e8b93 0x9ac0de81f28ca7)) (q (w 0x19ee0a9878e83e7 0x1a0c4378b3b0db5 0x1a6e07f808b1032 0x226a377c66910e5) (w 0x2841d747a18cd2 0x23060288a2a913f 0x1a6a46ec6190c49 0x63410a48e78cfa))) (q (q (w 0x24b615882ad0526 0x2cec4a3c67f101d 0x2686473869b01fe 0x1db24fec36108e9) (w 0x5323b6c81d0616 0x19a43b64a0f8246 0x239c37782670c16 0x1e8421a869b1342)) (q (w 0x1a6c339869b1342 0x1bbe0a987928d37 0x1db626484d50031 0x2002139c69b04e5) (w 0x2cec402808b0cd2 0x1a6c07f82730fee 0xc4618887ec84e7 0x197a34dc5711109))))) (q (q (q (q (w 0x10c55b45cb8b96 0x168c1a8854e8f43 0x85410685c891cf 0xe641af846e9343) (w 0x2b3e2d685709573 0x2be62f385f30aa1 0x228c16183ef1181 0x2572460c43508e6)) (q (w 0x6a4161495d81be 0x22c2db886e9603 0x2cac33e89469657 0x12fc25b88e09657) (w 0x14e629c845a9677 0xb0c5a1c24114dd 0x225a5bdcb5116eb 0x22c13984350f1a))) (q (q (w 0x1d6c2ce478d9656 0x12ec4c982728eb7 0x1e3433f8b2b1036 0x1941af839684e7) (w 0x264e093813a8f1b 0x2632595c2f71685 0x2ba25c0c28902ee 0x2b12574c36506c2)) (q (w 0xd7c5674ac58372 0x2e1e33c8818959f 0x6225c4c09d016d 0x2e1c1394189911a) (w 0x87c0b1488d8116 0x1b6a5cac2d91717 0x19cc4464b9789d6 0x17dc068427384e6)))) (q (q (q (w 0x25b626f896c911b 0x2d1445f85191169 0x15525cdc0df1733 0x23240a5455582fa) (w 0x14b40bf8540973b 0x2c3e0a98b0e973f 0x259a5d0c15312b1 0x3fc4d44ba382fe)) (q (w 0x2e9e2de8570974b 0x67a5d4c29b059d 0x88c3fe4bab8456 0x2eb604f82148447) (w 0x2ebe1ab819d0aa1 0x261a5d8c05d0ae5 0x24ac43f49878c1a 0xd5c0cb8b109257))) (q (q (w 0x2ece14d82d286af 0x7f25d2c1b11749 0x2e9a0fecac1051a 0x2d3c33b4ba786de) (w 0x1d7a5dac63f1476 0x273a5dbc5bb0b7a 0x16f457e49cf84e2 0x2e7e2bc8b9e95fb)) (q (w 0x192a534c57914d1 0x2b3a5dcc633099e 0xc9c1864acf8352 0xc9e4918898861b) (w 0x1152491c4130a45 0x1a408b45098a12 0x2ef60bc82a09777 0x2a5227cc48b09f1)))))) (q (q (q (q (q (w 0x15e418b4a958c42 0x205e0ad8816862f 0x20c25d7c615175d 0x15ec5b148318672) (w 0x25d6310897496c7 0x232515c3371455 0x25e4329408d858e 0x24b649e892c8ca7)) (q (w 0x2d82498c3351261 0xb1c1de4b61866e 0xcde19b8ae8877b 0xe8247ec1b711f9) (w 0xb643a143a18636 0x230655f88c08e87 0x854231838f03e5 0x8bc0d1893d0526))) (q (q (w 0x119c2a4879d0016 0xac42fe864b0c06 0x3bc156861109ba 0x5641de438f862a) (w 0x15261b88396877b 0x1096212841b0021 0xe5a308c17d0549 0x1941cb479d9356)) (q (w 0x144419485ca927b 0xb140288a2a8b97 0x10d406e80ff0d12 0x15dc3f049ab945e) (w 0x21a23d8c7b10fbe 0x2222574c7dd0af6 0x2c5a5dfc7eb0af6 0x13c44d5441b8836)))) (q (q (q (w 0x21fc2bb88889357 0x236e46d8868962f 0x2f0627489af1455 0x1eea4d5c9ab1689) (w 0x27c25e1c7b70aee 0x5c40ba87cf0b76 0x64008834293e3 0xfc45b04bc5802a)) (q (w 0x132c26c8454978f 0x39c22388ec9793 0x2f2e01c846091db 0x8525e6c3f11455) (w 0x65c4bd4bcf849e 0xeda5e9c53117a3 0x3fc50c85ad0e16 0x2ada385c0ff15be))) (q (q (w 0x1b043664a19887a 0x6ec55b86c7087a 0x844d7821f05b2 0xb0c48588ef0482) (w 0x33414488df16a2 0x2b3c4694adf81fe 0x2f564a48b25159f 0x26e25ebc0e70efd)) (q (w 0x39c41d49b981ce 0x11c418e8a1897b3 0x3fc06689c1164a 0x13ac07f8bd49433) (w 0x97438a814c97ab 0x2e225edc3ff07fa 0x14423a4b8980fa 0x2f7e08182c317bb))))) (q (q (q (q (w 0x2eea5f0c43308e1 0x2f5433b4bbb81fa 0x5fc0bc800497c7 0x2c945ee8a18800b) (w 0xf0c19f4a1981fe 0x334144800497bb 0x11c45e08472800b 0x2f8e5f186dc9783)) (q (w 0x13bc5f2c43b08e1 0x246e21e891a97cf 0x2fa618e81ab1271 0xffe1ea83ff0029) (w 0xa9a081c10314a1 0xc260bf87b30612 0x2a7a4eac59513a9 0xa245ad4a518c1a))) (q (q (w 0xa9c1468aae97d7 0x2b561448ad497db 0xa625f7c0ff1741 0x32630284670192) (w 0x268a14cc3450f4d 0x10741cd4bf182a2 0x1b26364876897e7 0xd024bec1b112f9)) (q (w 0xc6c36a4bf58786 0x2fe612288e097ef 0xc42138c2710429 0x29543a74311862a) (w 0x11c218ac15714a6 0x2ff621d8bfb81fe 0x5fc5ad8bed0f65 0x2ffe03689b697db)))) (q (q (q (w 0x224a371c6e30a45 0x13ac3714c01898a 0x42608486568dc7 0x2d82453c5db114e) (w 0x300e2378471009e 0x2f8c3f68ba51025 0x19e43e982d5071e 0x11b43ce438f8c46)) (q (w 0xaac0b6446d86be 0x4045b542ab8c0a 0x36c06a86948f3b 0x229c36481ba96d7) (w 0x1b7446983f10ac6 0x144238838f0392 0xef21c7c0ff08ea 0x1c4c36543bd81de))) (q (q (w 0x2c94120838e8d93 0x1aaa1c7c0ff1382 0xe3e331838f09d6 0x97236ec353072d) (w 0x152a389c5c30146 0x204a1eac3d907aa 0x157423a43d98cf2 0x15dc40849c1964a)) (q (w 0xbfc3254c059026 0x5dc2fc860f14ba 0x2616222898485ff 0x421c7c38f0ced) (w 0x11d2603c41d084e 0x3fc1db89cd0caa 0x17fc2fa81f89813 0x22cc12981ee83f3)))))))) (q (q (q (q (q (q (q (w 0xcf4106821500ae 0x8362fb82950526 0x196a129c673170d 0x2982459c6310636) (w 0x5fc16f4b8785e6 0x15ec2b34c0b90ee 0x281a606c5890b0e 0x17b423c4c0f8b7a)) (q (w 0x304e2d2819e9823 0x21c2441c1ab1105 0x141504c158cfa 0xfec43e40058512) (w 0xb0a1fdc87110a6 0x35406d888311d6 0x6dc4fc4c178512 0x10be2f4842e93f3))) (q (q (w 0x15bc2b680610389 0x306e2f3847c9833 0x3076405838f1019 0x307e3f98bb50fe9) (w 0x13f4245836d08f1 0x4f401a80909843 0x179c6084035827e 0x261626689849823)) (q (w 0x308e08b801f0225 0x44c08c804114ed 0x18645034c2594fa 0x1b9c03082ba940f) (w 0x18841b78c0e984f 0x2ef617b8bbc981f 0x25ee0ce89ef12f5 0xeba4f7c21f03b1)))) (q (q (q (w 0x8c4184c29896a 0x46422e84590082 0x1142b440418226 0x1a9635281170086) (w 0x23a630b80ef11d1 0x30ae19f834108f1 0x12c425d852f0ead 0x30b6045880c8a5f)) (q (w 0x211a617c5ad1699 0x15ca618cbb5071e 0xdcc619c17102ea 0x307a61ac7af0c42) (w 0xf0a60fc7f5071e 0x8740ec43c38992 0x2942534c17b14d2 0x13541e14a518b42))) (q (q (w 0x1cee1e8873a8787 0x2bd2177c2ef09e5 0x10e422c44f389aa 0x245a61bc0d915eb) (w 0x116261cc17502de 0x29342b34c3b92fe 0x275e25a89d6949b 0x1a4a474c4d311d1)) (q (w 0x117a61ec0d701ba 0x21c09c4c3f8c2e 0x185c25886a29883 0x310e30c8a228d47) (w 0x11ca622c49108bd 0x185c54b4c478bb6 0x10a62148396952f 0x2d6a624c0d50d15))))) (q (q (q (q (w 0x12ec44d49219242 0x31364b588989897 0x2b6a3d4c7a91111 0x1a7e34f8bb7083a) (w 0x29625dbc03d1795 0x301c1ce4a5982c2 0x414083876a9797 0x314606988de989f)) (q (w 0x5dc62880ef1009 0x315642a8b4718a7 0x315e202840908f5 0x2c0227bc4f70a3d) (w 0x2ec45114c598512 0x136c26680109763 0x1344263801098b7 0x179c6104c5d976e))) (q (q (w 0xf401c8c5d08ca 0x30862218485189e 0x1d7c5d08a590f25 0x3d440e84db099a) (w 0x282c3f581a1044e 0x6860188c2110e6 0x2eda62fc46b00fd 0x1fac62f81a1090e)) (q (w 0x6920d0cc2110e6 0x21cc0d08c5f80fe 0x6863f5846b1842 0x31543f5846b18bd) (w 0x100c26d875e9843 0x179c23f847d094e 0xf42218bb708ca 0x68461084870072)))) (q (q (q (w 0x306a5dbc85518aa 0xe462e846509fa 0x289a60dc4850886 0x3a43af876b09fa) (w 0x30fc23284d1098e 0x110c60d81a50c2e 0x112c3d441a5890a 0x21fc0bb84ff0f9e)) (q (w 0xf41a284850fd6 0x6845db8873034a 0x1aba0d0c85518aa 0x5dc4688889162e) (w 0x313c1a2887f0886 0x313462a8487007a 0x31452e403d90aa 0x1d7c3b588cf094e))) (q (q (w 0x109c018805303ca 0xf4c1c98399083a 0x121c310845306e6 0x185c39141a5962e) (w 0x1216629885483cb 0x15a446582451469 0xd7c1bc88890a5a 0x304227ec3e71126)) (q (w 0x13343af84fd0a1a 0x16644a282f509b6 0x12c430b882d100a 0x5dc242846108ca) (w 0x68401e81a50886 0x21546268c5510fe 0x183c26e845e8343 0xf422181a11136)))))) (q (q (q (q (q (w 0xf642a848710aa 0x68606280cb0271 0x24b20d2cb3f0a41 0x7840de833117e2) (w 0x9a449641e1858e 0x44c0a8833101de 0x240a242c2c70c2e 0xcc40a8811700ca)) (q (w 0x1214069892d04d2 0xf443280ff03c2 0xb1c30b88e50ed6 0x1f3c464819310aa) (w 0x7920c9c30b031a 0x2cac49741e1888e 0x3fc4498b510586 0x5dc1c7889b0512))) (q (q (w 0x219442a8193100a 0x220a0c9cc4d007a 0x35406d848585ea 0xb0c46f892f177a) (w 0x224c40284fd8512 0xe3c44d81771082 0xe5a391c7eb01fe 0x15c23d4c37700e6)) (q (w 0xb0c1af81a90b9e 0x232e3218973188e 0x1ea43b584470d46 0x21cc5d087930862) (w 0xd4c2a585950d06 0x2efc495819d0a62 0x1fac07f838f1136 0x232a467c7230c2e)))) (q (q (q (w 0x2d52465cb130b2a 0x232c444837f0362 0x1e4c398843102ba 0x12c424788731742) (w 0x111c074816d03ca 0x219407f838f1136 0x16e21bfc3530c2e 0x2cbc494806d1596)) (q (w 0xd844e581d903b6 0x16e607f897d0362 0x21ca3d4c4310f51 0x1ea43c986831742) (w 0x1dac01f85b91112 0x21040ce835306fe 0xdfe43280ff02ee 0x21cc465c48f080d))) (q (q (w 0xddc3d487931742 0x11cc1f78b6091cb 0x165c24b892988e2 0x150c2a2869f0bbe) (w 0x68c4728345069e 0x5dc449800b007e 0x2e2ab887f0fd6 0x165c24b81031251)) (q (w 0x151434f85e10bbe 0xd1453f834f0a86 0x230a34fc55702ee 0x21cc5d0879302ba) (w 0x1dac22381e5091e 0x2e20ccc1990456 0x1e4c398843102ba 0x21cc24789de83cb))))) (q (q (q (q (w 0x68c01881e51742 0x224c005869f0332 0x21fc07f838f1136 0x1c8c467837f1416) (w 0x16e2005c7eb10ca 0x21fc00588890366 0x1fac0bb884106fe 0x64c43288cf0e46)) (q (w 0x2074626803d10aa 0x14841f584188017 0x123c294403d8a4a 0x6665ba82c08327) (w 0xe720d9c6071621 0x133423141e58baa 0x64e26981928457 0xdfe25d81cb0a49))) (q (q (w 0x25604a836d0021 0x112c08381051855 0x112e1a889428833 0x298a294c28f1105) (w 0x5322dcc31b063a 0x279c237469f824e 0x19bc40247239422 0x233e2d18b128e63)) (q (w 0x119a472c153022d 0x4143bf492b81ce 0x250e1c68460925b 0x178c21c88830585) (w 0x10c45b2877a92fb 0x1694589477b8822 0x2060408a4093bf 0x2a3a4f3c6790fd9)))) (q (q (q (w 0x24c2505c5070a1a 0x23644964a278052 0x42432d4a3588f6 0x190c26b8a108213) (w 0x18a4450890f05b2 0x175c33785cc89af 0x1d41b886dc8b9b 0xd4c223892a9483)) (q (w 0x136c22f492b8c26 0x11ec2f38a0b069e 0x110c243837508fe 0x3b45eb447f820e) (w 0x2a3e26d8a0a94ff 0x2872496c1071259 0x87c2a2412b8256 0x2a3c1238a0a8a8b))) (q (q (w 0x11f4255888c9417 0x1dfc51a892d012a 0x110c3cd847f06aa 0xd5449644ab9416) (w 0x12ac23185e708fa 0x2fe2255ca0b0886 0x282416082c5051e 0x1dfe26b84e7156a)) (q (w 0x8942cb84d709da 0x1fe4487894f01ea 0x184c258847d1006 0x119423085e70c1e) (w 0x1ff43f787f70956 0x1962255ca0b0886 0x134c25547f996e6 0x12bc06583be8957))))))) (q (q (q (q (q (q (w 0x1224221809506aa 0x179c2f48c1108fa 0x1e6c255846308c2 0x24b2065ca0b0886) (w 0x179c23e846106b2 0x110c065882f1416 0x29fa065c0cb09b6 0x260a065c0cb08fe)) (q (w 0x23ac38d4463899a 0x1226266899288ff 0x32a255c9d30661 0x182462240cb890e) (w 0x15cc1c281b28f37 0x186429881e703d6 0xe1606d8c4883d7 0x8a61738229179d))) (q (q (w 0x26dc06d802111bd 0x1b1412489dc85cf 0x13bc31788a10212 0x8c1a5488d8c52) (w 0x11641e68b92925b 0xe3c40f498388b6 0x1134482481f907a 0x18542988a9a920b)) (q (w 0x246622689189327 0x1f6a4eec6151535 0xf92505c7d9176a 0x12dc2524037806e) (w 0xd4c4ef44a5886e 0xcf41cc49df8c26 0xb642104a35867e 0xda4364862a8843)))) (q (q (q (w 0x1b263098acc8c57 0x2a3e45082491421 0x103c02c82570389 0x4940a640598ae2) (w 0x29fe0778a7e9537 0x25ea095c2970255 0x18642b6497b81e2 0x118e22284629597)) (q (w 0x108220cc6210831 0x14431544218b0a 0xe9e2c383a68c57 0x29a22b5c57b0ad5) (w 0x10045ed4a698af2 0xaae30a82aa8803 0x1a92106c1730419 0xce44be46a58aee))) (q (q (w 0x25f607382468673 0xb0c46f81cf15bd 0x3fc04580df0512 0x34c5c382b4959b) (w 0x206a588cbb511f2 0x269c1b184570f16 0xb1c0668435176a 0x37405082b31122)) (q (w 0x15fc3a6875901a6 0x3342ab85330392 0x2ebc4ee820d1622 0x2c8c1a2808b0a62) (w 0xd1447c8615032a 0xbcc55e420d9646 0x1d6627886d286c7 0x1d62566cacd1009))))) (q (q (q (q (w 0x18a45a28a6b09de 0x3345da88030ffa 0x155c3368acc8eb3 0x37c56f4acd841a) (w 0x1d541068acd0eb2 0x22c29981c90afe 0xdc473420d8aae 0x29b451340378b46)) (q (w 0x1fb23aac45708b2 0x1e2c01685e50512 0x18a406685570a66 0x1d6621a84570446) (w 0x179c49f85951625 0x14c42ab87231806 0x2c4a391c435170a 0x1e2e2f38af91826))) (q (q (w 0x6a436b821b03ad 0x30642b782db046e 0x289e2ca85cf157a 0x2b6c2d682b91411) (w 0x1e2c513854f033e 0x15fc2f28b61134e 0x74000802b0046 0x1c6c4988753005a)) (q (w 0x1c8c27786cf075e 0x10b40458759068a 0x83429885570a66 0x88c3148a6b019a) (w 0x63418435170a 0x3fc4b381cf0585 0x1fa440182890116 0x61068bb50002)))) (q (q (q (w 0x1404016c36f00b1 0x233a111c42d0b7a 0x17c409442b986a2 0x2d8401f83bf1446) (w 0x138c40a879f06be 0x155c21a8b450d12 0x2e143148a6b092e 0x125c3aa84b1086a)) (q (w 0x10d43148a6b170a 0x17c66008c028aff 0xb22bfc6830afd 0x138c34186b30b7a) (w 0x19342ab842d0be2 0x10d45c2862914d6 0x24fc112888c805b 0x15fc01683ad00c6))) (q (q (w 0x2ebc15c8143170a 0x14cc21a80010c2a 0x610685310aae 0x18c49f8a2d0b3d) (w 0xb621a83a3096e 0x54008833f0dcd 0x834111875f0032 0x3062111c00113e2)) (q (w 0x9362eb856f049a 0xae430a84d5006d 0x834216822306a2 0x177459b80a0841b) (w 0x12fc4f5874908b2 0x269c1f7899109ea 0x210421a8515168a 0x88e07f8bb51136)))))) (q (q (q (q (q (w 0x410684970cda 0x30c1b280a08003 0x30e40a8813075e 0x30c16185dd13d5) (w 0x10d404588130aba 0x2d1407f89a707de 0xa0c5c440c3819a 0x434180c2841b)) (q (w 0x60a18533005a 0x23e408a83451279 0x3012061c9a706be 0xd9604580010d06) (w 0x12dc49f8a390059 0x285c4a7402d8116 0x15f43f443a38eaa 0xd2447c43ad90fa))) (q (q (w 0x125e07e88910142 0x2ad42cc81871579 0x12c08b81551356 0x269c0618b61008a) (w 0x1aec3928417092e 0x33440a83af0da6 0x14540168b850f32 0xd942ab842d086a)) (q (w 0x1a0c5da881b0d06 0x600086831022 0x19b444d802d0445 0x1792000cbb50002) (w 0x24ba003c6c1000e 0x11617b8abd0442 0x282025cbb51091 0x46408b80c381f6)))) (q (q (q (w 0x23c2d383e4830f 0x202c000880c8447 0x1a740ec43659032 0xbf616d82fc87cb) (w 0x23244e98087027d 0x39c23b44178646 0x6541c0824c88ef 0x2a7c29886210ada)) (q (w 0x24a2126c6151626 0x1574460449781fe 0xb2e16588dc89eb 0x15fe03680dd0229) (w 0x167e5da838f1095 0x28422d3c3ef1705 0x1f621f6c3ed07d6 0xe6a2f8c7e9071e))) (q (q (w 0x145460a469d83ce 0x15ec0d888b08d83 0x2fc1718a308e47 0x1af43488687051e) (w 0x2b8c01382210b1a 0x2c72171c52d0d5e 0x131c39a4749824e 0x173c32f44c7888a)) (q (w 0x1cd60a987908cbf 0x13ac3a9c56311a5 0x13823acc0ff1812 0x1d7e09f8149094e) (w 0x1b063608001112d 0x21c4275888f068d 0x2d2c55c478b8d82 0x19401184b90d1a))))) (q (q (q (q (w 0x46422c80f901fa 0x223c47c83450226 0x113c24a8435107a 0x3e6360887108d6) (w 0x13c1f484b3154d 0xf2429188a30a42 0x10d441e888f08de 0x13e06e86c110e2)) (q (w 0x22445be8bc1022d 0x13a427287d7086a 0x3e406e80d7009e 0x21c421a883d111e) (w 0x193451d404f8d82 0x3e6218839281bb 0x23e41a2893506be 0x1e44235844f092a))) (q (q (w 0x1b04438804f02a6 0x13e06e889b0f16 0x28bc4d3855d0c55 0x40604581011396) (w 0xfa63268661009d 0x21c41f48b4f1135 0x17c48a43e98d82 0x10a61a8842880bf)) (q (w 0x21c43738bd51135 0x2d1c247838910c6 0x1d940cf80e91612 0x1ea44ef85a900f2) (w 0x15ec44383ad06a6 0x252444d43898fd2 0x12a414a86c90c3a 0x2ebc4cc8a970eca)))) (q (q (q (w 0xd7c1a985310f96 0x13340b644a9888a 0x12a40cf80390abb 0x218c52384450953) (w 0xfec1cb848706de 0xae43d48389073a 0x184c2d4835313be 0x221c2be83ad089e)) (q (w 0xe263f484310af6 0x18842838bb10905 0x10a452383fb8892 0x10a62988c0f06e6) (w 0x188421480731445 0x214c027886306e6 0x221c29886230712 0x13e1d687e90af6))) (q (q (w 0x1e442168bef10e1 0x1e421c4c7e9009e 0x13e3f4804f17de 0x131c2478b19148d) (w 0xae41c4804f10e2 0xfa4429861306a6 0x1fa42bd8887075a 0xd442138396809f)) (q (w 0x288c02a83fb148e 0x303c4fa83730713 0x13c43185310c42 0x1fa42bd8887075a) (w 0x303c3108388809f 0x2c921c4c53113ea 0x16f402c81a909c6 0x21c202ccba7083a))))))))) (q (q (q (q (q (q (q (q (w 0x16452384c717aa 0x214c30982b901fe 0x226c1c4886307d2 0x12a443840598dce) (w 0xae452384c7088a 0x214c30985a913be 0xdbc1bb886307d2 0xe5202cc05906e6)) (q (w 0x66c4644389980e 0xfee25e8642875b 0x16aa214c57715c5 0x2af2119c23307c6) (w 0x135a1f1c5990b22 0x2a3a254c4eb096a 0x26c43fc44c789d6 0x1b3c41245918a5a))) (q (q (w 0xd661ac84608b57 0x1382138c27d04e1 0x245a13ec3b10776 0xec62ff8a290062) (w 0x24fa270c4bb16d9 0x16763b183af0b3a 0x18a44a784210c8d 0x19862f7864a8843)) (q (w 0xcda360c15b0325 0x1c1428f46c99846 0x1f436e4705897a 0x10c452a46dd8862) (w 0x23ac3bf4763850a 0x135c27387ef0e36 0x1fbc1098a7d0ffa 0x1ff426b84ed09ce)))) (q (q (q (w 0x28823c5c7f30976 0xf3c2f1845d0b72 0x12ec3fe837f13d6 0x8943c582250c52) (w 0x12ec31486470c86 0x201433c88030fe6 0x15a23c5c7f70cde 0x10cc2ef82c3129a)) (q (w 0x1e2c3f647a98bc6 0x2d5c2d389268f17 0x2d3426384eb1292 0x20160d88a688faf) (w 0x1f5a412cab5124e 0x13ac38287ef0ffa 0x12a431480cb0fea 0x1f443fe80cb0fea))) (q (q (w 0x9463c587f704a2 0x200460f80cb12c1 0x94440144a992c6 0x1fd2128c78b0952) (w 0x12a63fb80cb17aa 0x1e2e4e087591649 0x13ac25487fb01fe 0x32e3fb80cb0fea)) (q (w 0x12a625d831d0841 0x1fb4140877b0bad 0x253c2ca82510fee 0x12ec2548a090b5a) (w 0x279c40180cb0fe6 0x168c2eb40cb8fee 0x12a60d489f484a3 0x32e3f680cb0e61))))) (q (q (q (q (w 0x32e06586830fd9 0x2802281c5030d81 0xf92360c0ff133e 0xf344af43e58356) (w 0xe3c3e583bc8e63 0x185c4c588c8877b 0x1fa3bdc0ef0f96 0x3bc43882ad075a)) (q (w 0x1f2c235830b11d2 0xeb456b8862875b 0x1fa43bd82870632 0x1dee4998330875b) (w 0x21c403f80ef168d 0x1f463f4846b11d2 0x1e423bdc7cb0ef5 0x1dec0a8816112b2))) (q (q (w 0xc2c07782b10526 0xeb43e8886301fe 0x218a0b0c7e90c2e 0xa42d543ad968e) (w 0x1c241cf834a8ef7 0x177c34a8a2b0a86 0x11c448d8475039a 0x1a407f8a0116ae)) (q (w 0x166c558406980da 0xfc44128aad074e 0x6bc0d5843b1216 0x246c03488d31166) (w 0x28045ab88b908e2 0x1fc07f894909d6 0x20f4447829b10fa 0x16b42b8888680d3)))) (q (q (q (w 0x234c1af81a90362 0x1b607f89491402 0x1fa451d80ef075a 0xe9c27583ac874f) (w 0x3bc2278a3b00d2 0x50c3f4804f10e2 0x13c33f8896809f 0x12e1c7804a809f)) (q (w 0x1d4422282e901a1 0x26c04b851d042a 0x1a63db8147013a 0x147423182eb0429) (w 0x1edc04e81450136 0x28020a2c089010e 0xba6454825d0352 0x1edc40889d30602))) (q (q (w 0xc063048b3c85d7 0x2d3428e898510fd 0x21f417585ad0812 0xbaa025c4e30096) (w 0xc04222851d0812 0x138c09b804b10f6 0x4cc0348145029a 0x4bc0ab8087010a)) (q (w 0x140428e404b8112 0x41c53342eb89f6 0xbac433804b10b2 0x55c0348145029a) (w 0x4cc0428089010e 0x141c28e404b825e 0x232440840698a1a 0x21c3db804b0267)))))) (q (q (q (q (q (w 0x51626689be8097 0x1f44e4867f05a5 0xa5c14280b70662 0x14c22043018ea2) (w 0x49421781470602 0xba410a430182ae 0x10241fe88590602 0x27404284e300d2)) (q (w 0x55c02581450a3a 0x21c40888c90112 0x100405b42e98f6e 0xc063a8805300ba) (w 0x5340a788a90246 0x204446482e91536 0x1edc0a2851d013a 0x214044808702ae))) (q (q (w 0x7bc16942e98096 0x69c02583310cfe 0x204402e8053010e 0x1d4404b814701de) (w 0x4b40ab808501ce 0x4cc408828505d2 0x274a025c0870f6e 0x4b60ab812f150a)) (q (w 0x2240348b4510b1 0x12e025884909c6 0x48c45483010a39 0x53454d814f024e) (w 0x12c042808902ae 0x12e3db80871192 0x1d4431d829713c5 0x25c28e821513a6)))) (q (q (q (w 0x2324025809d0136 0x21404480870f6e 0x1edc099404b9022 0x5dc49d8234812f) (w 0xc9443f862912ce 0x4d443e881104f2 0x32c02584b1099e 0x4be073884901ca)) (q (w 0x4bc099c4171021 0x55c3db851d012e 0x8d204bc09d0246 0x274c45483df1702) (w 0x20444648321082e 0x32c02581570f6e 0x3944248097025f 0x25e04d812301ce))) (q (q (w 0x25c09c89d31021 0x12c0ab87b70136 0xff428e40978246 0x8a425380b507ae) (w 0x69e3db81390276 0x1a43af8bb510b1 0x55c0a4804b05d6 0x93c09742299092)) (q (w 0x4d411483d7016a 0x55c0258149034e 0x39c07281331092 0x1edc04b8149034e) (w 0x25e091804b02ae 0x2044097c32313a5 0x55c3db80970342 0xf5c28e40978096))))) (q (q (q (q (w 0x3141fe813b094e 0x9b40a68147016a 0x1edc40889d30136 0x25c091804b02ae) (w 0x4ce45f8858818b 0x25c410983ed0a3d 0x143c43f8459086e 0x21dc4de82f70266)) (q (w 0x14741e284e31056 0x1db426f887d10ce 0x39c04e851d1092 0x12c425380cb01a6) (w 0x230c09c814b028e 0x25c06281a1027e 0x12e02581570246 0x300a04bc2910a51))) (q (q (w 0x214a062c4eb170a 0x2a42099c86307d2 0x29f453b413580de 0x3b424041398976) (w 0x68606f86fc8293 0x8745f488750269 0x1a045f581db0b0a 0x6c40bf8579173e)) (q (w 0x1f6c4ca87d8826b 0x17ac47841a78fba 0x237c08681da843b 0xc6c07b80fb0aaa) (w 0x8a60d8893915aa 0x2ad211ac4fb0e91 0x18a402288a10e0a 0x2b1c2fb8a1c849f)))) (q (q (q (w 0x9b608280e70246 0x9e627587591401 0x92a169c2e711d5 0x90c2d881b7023a) (w 0x4a446a411d863a 0xc7a094c6370a0a 0xcdc37c80db16ce 0x10ec1b087050e32)) (q (w 0x11c448d84750bb6 0x3fc16181b716a2 0xbd454042438512 0xba60bf84fc8497) (w 0xb0417e82411715 0xf3c3b042eb8586 0x190414c84608603 0x14f43b042998962))) (q (q (w 0x237c4b8845d0056 0xb0c1208ac48643 0x2382191c289117a 0x91a1d3c11d0ffe) (w 0xdc41c9424789a2 0x11e0238c2486e3 0x2ce40be87310ec1 0x2cd4321868f08ba)) (q (w 0x99c25d85e30bb6 0x52c2058146875b 0xa36146832c87bf 0x1a3a196c3730065) (w 0x123c123440181be 0x13b42d98a10848f 0x105e11082a68817 0x27a2217c2f7157a))))))) (q (q (q (q (q (q (w 0x564137893313a6 0xeb606f83ac8883 0x218c09983bd02c1 0xef6258816c82c3) (w 0x215a230c59f10b5 0xf3c49644819862 0x2aba253c7950d5e 0x12f458544cf879e)) (q (w 0x137e06d858e89a3 0x6227dc48d0265 0x123406744fd9232 0x1e8c0698298819f) (w 0x1cba14cc17f105a 0x12c4490421d843a 0x1fc06543098612 0x14762ff88d08a03))) (q (q (w 0x135626a84c90021 0x14a60e4867f059d 0x7041cd85d30ae1 0x15561bb82cf00ea) (w 0x15e606f8b531019 0xde62de83790ae1 0x21ca2c7c0eb13b1 0x174c1cd459b9736)) (q (w 0x274462180550b3f 0x182c16545b38a62 0x167e0f5859e8597 0x144a340c4cd08ed) (w 0xad2204c4090a4e 0x2f92289c29501d2 0xb3446e44e589ca 0x4462d8358859b)))) (q (q (q (w 0x149e334896a86b3 0xe642b883ff0735 0x15c60d4897487ff 0x33416080970589) (w 0x33417b8484812f 0x1212347c2a1090b 0x8aa06cc0d901c2 0x15c4fd422b888a)) (q (w 0x123428e88f0890b 0x26c194814c8a3b 0x194c4bc8c408137 0x26e07281230136) (w 0x852194cbd50a4d 0x264c15c85bf09fa 0x1dc46218295080a 0x2ebc3d7860b0c32))) (q (q (w 0xddc2d944058a62 0x1f6c03f8aab080a 0x101606582cb0652 0x135626a876d067d) (w 0x203a212c4250065 0x189416485b38cfa 0x32c20286190c16 0x1dd4603832c880b)) (q (w 0x11e408381050a0e 0x18641b988f10bfe 0x1fc3e9432d8a3a 0x11ac30586250592) (w 0x1fe30c82cb163e 0x101403f867d0659 0xe6203fc0cb0596 0x2fd202bc37700ae))))) (q (q (q (q (w 0x25244f842c98022 0xd7c19f87750ee2 0x14c02e83fe8597 0x1761fa82ee80a7) (w 0xcb64058bb51019 0x1fa1ffc1a91661 0x32a202c80f0926 0x19fc202451d92f2)) (q (w 0xb2600a82c8880b 0x19fc24683291019 0x21b203fc40500fe 0x3340e8872b0142) (w 0x101624884fa8653 0xdcc58f859f1529 0x79455244fb93c2 0xa6c33f82cf03d6))) (q (q (w 0x281a0f2c9e100fe 0x13f21c0c3810ba6 0x5c4d08297852e 0xe04242839b0596) (w 0x7ac1ab8afb03ca 0x19fc15c8afd059e 0x181c29889e109f6 0x79603f829b0c32)) (q (w 0x340f2868106b9 0xaa4482400d8032 0x1864312879b08ca 0x15e440541eb889a) (w 0xaa603f86730266 0x33e4f981e7019d 0x33c1abc2a9101d 0x19fc03f829b059e)))) (q (q (q (w 0x6414b800d03d6 0x164a006c6190c4a 0xd5a067cacb0ba6 0x19fc0f280cf06e6) (w 0x442228148819f 0x341b983770596 0x299451a41eb819e 0x30cc2b981c103ce)) (q (w 0x19fc16780cf03d6 0x189403f829b001a 0x3630c8afd0c32 0x360068609019d) (w 0x33e03f829b0a51 0x4cc03f82cd034d 0x265440541a78ce6 0x1fc06781a7101e))) (q (q (w 0x19cc09986190c4a 0x2b72067c5eb121a 0x141c59341a78a0e 0x12ec2838a4683d7) (w 0xff40d381eb0a3e 0x11e42c984e30822 0x19cc30c80cf06e6 0x7ae00685ff03ca)) (q (w 0x1864312867f0aa9 0x342f5807f0536 0x12bc063833c852f 0xcf2063c45f15a2) (w 0x133422f8ad10d02 0x17fc0ba8bc5052e 0x5d600681eb0bd6 0xdbc5d3841d0d39)))))) (q (q (q (q (q (w 0x1fc14d867f059e 0x3430c85eb0c4a 0x136c3cd400d82ea 0xeca0bac00d069e) (w 0x171c0b8807b020a 0x17b41ab89f311a2 0x23744d681f10bd6 0x79403f829b0c32)) (q (w 0x171a0f2c67f001a 0xd5c0f5c9f303ce 0x19fc00685eb0c12 0x39c41741f183ca) (w 0x1ec2b982cb088e 0xd3c02b81f103ce 0x19fc0f281eb06ae 0xd3c48e8619001a))) (q (q (w 0x19fc00681eb06ae 0x4141a1405783ca 0x171c468807b00ea 0x342ff8175019e) (w 0x26b4154400d80ae 0x251c33f82cf043a 0x1fc14d8619001a 0x2e8c03f400d8cfa)) (q (w 0x33e33f88cc80af 0x15e00680570c46 0x11c41f7862b0581 0x1fc144855708e6) (w 0x243202bc05701fe 0xb0a0bac00d091a 0xa240ba80ff00ae 0x10d4067405780fe)))) (q (q (q (w 0x34311805702ea 0x2aac617852680af 0x124424988471092 0x15c339800d080a) (w 0x1d342c08272819f 0x22bc17b82f50da2 0x1f745a882c30482 0x3fc067899510d6)) (q (w 0x124c14485570c46 0x1fc339800d080a 0x6ca067c17500ae 0x26540bb886712ee) (w 0x124c03f80df12ce 0x15c339800d080a 0x2c044e841e582ea 0x1fc14481eb8706))) (q (q (w 0x794424817501fe 0x7c602b800d0922 0xa240f889410365 0x12440f2884900fe) (w 0xb0a0f8c057001a 0x10140bb82890d1e 0x5d407f80cf0ce6 0x3424881e5109a)) (q (w 0x1fc0f880db01aa 0x33c0f581b2819f 0x5d407f81e51092 0x34248807f0512) (w 0x23ac45e400d80ae 0x191203fcab500af 0x1b42067c2f70222 0x2ef44778111982e))))) (q (q (q (q (w 0x11420bac289019a 0x41c3ae41b3853a 0xc2c06541e5820a 0x7c659a8b4283d7) (w 0x87626d848712f9 0xf7a139c6a30195 0x14ec3aa42978246 0xaa621a8a6b0c86)) (q (w 0xaa42ee84f50585 0x2e6408089a70052 0x40625d808b09c2 0x32a154c5110a11) (w 0x16942e642cb9042 0xb3e33c87e8859b 0xc2e34187dd06fe 0x2acc0508067030d))) (q (q (w 0x14941858041075e 0x295c51987e30faa 0x852185c6830fba 0x1ec21abc9810256) (w 0xd5a1bbc73707a6 0x107c18a89bb0b86 0x54c3bc8285013a 0x107434187dd0f2e)) (q (w 0x12ec185835786da 0xddc3ec86790fd2 0x19fc3f383e702b2 0x2e621bbc6830fba) (w 0x15644a44347868e 0x14841e484b5124e 0xc521c0c4c7169a 0x1de4142809d141e)))) (q (q (q (w 0xc641c0815102a6 0x241c1a385f11142 0x1f8c3ea83770fb6 0x1f9c34187dd0c9a) (w 0x10741f38a570cfe 0x13942ac892686ef 0xb41d1439b88ea 0xe8e25d862914d6)) (q (w 0xc521e4c50d06ed 0x1de41ef82850246 0xc640a8815301ea 0x1c1445083810736) (w 0x17c43148b4d098e 0xf9c3f187d5068e 0x1f6c1bb84e3083a 0x1a0c3ee8a570792))) (q (q (w 0x249a1a3c67f0fce 0x1c143f187d504f2 0x131c5a684eb0c52 0x19fc3f3808b0be2) (w 0x3fc272427994ae 0xc2c3ec427984f2 0x23842c887e107a6 0x14841e584e70426)) (q (w 0xbd40ac83570a4a 0x1f6c28687e30faa 0x89431483e704f2 0x295c1a3890f129e) (w 0x1d3a185c6830fba 0x231446c847b020a 0x30c1d74377890e 0xd5c1bf80410efe)))))))) (q (q (q (q (q (q (q (w 0x139c1bb87d902b2 0x89418580cb09ae 0x1f8c3ea894f121e 0x1f6c286836d14ae) (w 0x1f741f3834704f2 0x2a343f440c38d06 0x1d3a061c0c30617 0x121c1368af711b2)) (q (w 0x1f6425d830a84db 0x9e43ed850d04da 0x1a0c3ee83e7068e 0xb3a061c0c30962) (w 0x99a136ca571142 0x1ad421b84a5017a 0x1b1411286d511c2 0x12ec4a789c30e0a))) (q (q (w 0x9b432886790fd2 0x1a0c3ee87e30faa 0x2f652b85b10b5e 0x27ac2f282db1361) (w 0x12ec3988aa084db 0x20c216dc6830fba 0xdfa185c21314fa 0x6e4160830b05b6)) (q (w 0x178c32a85af0fc6 0x12ec4a7822504da 0x139c327855f1386 0x295c34187dd017a) (w 0x298a136c2cf0faa 0x270c112893910ea 0x19e43f484bb129e 0x2f432a864f04da)))) (q (q (q (w 0x1a0c3ee87e30b62 0x1b8437640bd94ae 0x9b62dc82f91142 0x21d413680df0641) (w 0x2c6c0d487e30faa 0x16643cc86291386 0x1a0c3ee84bb129e 0x1f7c33c87e914ae)) (q (w 0x16b405e87e1152a 0x9b629e845c817b 0x14f4375840105f1 0x89439882130e2e) (w 0x295c3f185b88583 0xb3c1608964859f 0x13b4273822505b2 0x253c50889c31412))) (q (q (w 0x19e43f484bb0c52 0x1f743f187d5017a 0xe8a05eca570d06 0x24d421a87e90b4e) (w 0x2f43ed8a0b0116 0x1f9c34187dd089e 0x238205eca570cfe 0x241c26387050d8a)) (q (w 0x19343f187d50fb6 0x18a43218647044a 0x2ad445042c194ae 0x185c4178454859f) (w 0x32c53f8159028a 0x14b452689b105ea 0xf4c46c87e10f62 0x14cc38682cf09c6))))) (q (q (q (q (w 0x1f8c3ea82130da6 0x30c52b867f0fce 0x110c235822505e6 0xb6e05e87d9090e) (w 0x11543ef84cd0675 0xb0416d83c50b2e 0x191c05e87d90186 0x18a434187dd0c86)) (q (w 0x54c57242c194ae 0x1b1412486cd0e4a 0x23ec50885210a3e 0x191c11287e309ce) (w 0x18a434187dd0c86 0x13b428f42db94ae 0x1f7416d82c107da 0xc52160ca570d06))) (q (q (w 0x109c0a98779050a 0x1de216dc6830fba 0x3b43a781530ec6 0x26e416d8455028a) (w 0x1f6406186830fba 0x1de2185c159017a 0x16542eb843102a6 0xbcc4e9864504de)) (q (w 0x38c50885ad0616 0x295c314879709da 0x1a0c3ee82c10962 0x11dc2f780d08617) (w 0xc3c048431581ce 0xed40ac81450912 0x44c03588ea861f 0x54c18780d30232)))) (q (q (q (w 0xc543a787630ef2 0xc2c38d8445024e 0x1f8c25e87d5096a 0x12c434187dd02b2) (w 0xc3e05e87d90582 0xe5402d83751229 0x34c464811900ca 0x242411182db0e9e)) (q (w 0x1154213834f12fa 0x295c3268797061e 0xb04258868302b2 0x88e06180bd0fb2) (w 0x25f448482db1345 0x2f43ec82c10962 0x146421782ce85b7 0x34c07781130196))) (q (q (w 0x93a187c4bd096a 0x185c23180cb09c6 0x1154187822b0bd2 0x1f5411180f505b6) (w 0xc2c25a8a570fc6 0x1f6416086830fba 0x2802111c0c3017a 0x2d3413c81090ab6)) (q (w 0x18a432687db120e 0x2bdc111424f94ae 0x1b4c3b3824f090e 0x12c425a84bd0616) (w 0x1f743f187d50582 0x88e05e87d90d06 0x18cc28388d9018d 0x121c46b884f08aa)))))) (q (q (q (q (q (w 0x2f2430787db0886 0x1f643cb87e90be2 0x1f9c06180bd0446 0x14e44c640bd8cfe) (w 0x30e06f85e10bbe 0x1f4a063c42b0171 0x3bc06540bd817a 0x88e14a80ca81df)) (q (w 0x2132127c4b50a41 0xcb213cc88f071e 0x32a14ac46b0cf2 0x63406542c18626) (w 0xabe15780ca831b 0x32a159c2b30195 0xac406542b7856e 0xad615a80ca8563))) (q (q (w 0x32a156c2ad0195 0xa6c07942db9186 0xc2e31e80ca81e7 0x32a075c0eb0195) (w 0x3a406540e581ca 0x3c607880ca81d3 0x32a187c6170195 0xb1c06543138c2a)) (q (w 0xa4e14980ca858f 0x32a181c3030195 0x6540654305860a 0x66e0cd80ca832b) (w 0xb420cec19d0195 0xa6c0cf42d18536 0xc5647b80ca833f 0x32a196c9e50195)))) (q (q (q (w 0x27b406543479316 0xdd650f80ca86af 0x32a1bbc29b1451 0x2ca40654381918a) (w 0x23604680ca872b 0x32a1cdcb230195 0x194c06543a39516 0xf262ba80ca876b)) (q (w 0x32a1efc6650195 0x2ebc06543fd91c6 0x32614d80c8880b 0x32a155c2ab0195) (w 0x14bc065442b92f6 0x113614d8baa886f 0x32a228caff0195 0x2a5c06541e183c2))) (q (q (w 0xde14d803688ab 0x32a232c9dd0195 0xa6c1d8424d849a 0x5860b080ca8537) (w 0x32a1d8c5130195 0x13c06544858b1e 0x12264c980ca809f 0x32a04dc09b0195)) (q (w 0x23fc3e440cb9492 0x7e41a043498692 0x3442541f9888e 0x3ec5c6449390a2) (w 0x196402e88a0894b 0x23ac08a405d8c52 0xb0c5f48b70895f 0x36c30844d78512))))) (q (q (q (q (w 0x24e418d84d689eb 0x216a0bec17d02f2 0xad2249c493176a 0x622181c2930606) (w 0xb0c15281b70042 0x2bdc5ec41898512 0x110c243850a89af 0x2bdc07383b289f7)) (q (w 0x1426216881689fb 0x212a289c6831015 0x2f5423a88d30ac6 0x211427580ff164a) (w 0x2c9456784748a4f 0x6c43608b2e8a53 0x14e628988468a5f 0x195429445278a4e))) (q (q (w 0x291229dc0ff0e16 0x74415f83670bc2 0x2ed41f445558362 0x1174398832087d3) (w 0xc822acc6290976 0x1aca190c971144a 0x156e3cf809517e6 0x153a2afc22f033d)) (q (w 0xa1c1594575832a 0x91412489388af3 0x1abc06a84ce848b 0x15dc4c6854111be) (w 0x2032267c2890a5a 0xa6c57045818cde 0xbe1a9807b005e 0x112c03a84ad0029)))) (q (q (q (w 0x17fc22283770682 0x30e422f835b08ee 0x290214dc3530c26 0xb241bb8341083a) (w 0xd6e1a98c39088e 0xdc600a841d06e1 0x10c400d815305d9 0x39c19f87750726)) (q (w 0x30e41ad8ae101a6 0x13341b884d30962 0xbb61a9829b09b6 0x1334176802f1795) (w 0xee2017c3530536 0x17fc1648371080a 0x3bc4848ae10456 0xbc0f086131872))) (q (q (w 0x2d7c3c9402f86a6 0x54c3c18a05130a 0x8ae077855c83c3 0x78624381e10a49) (w 0x281414dc0ef08a9 0x1e22176c35302a6 0xbb40a98783174a 0x78405e84870962)) (q (w 0x10442188427083a 0x13ac3c94371805e 0x26144838b0f0f06 0x11140b680d30a46) (w 0x10c40f083710962 0x121c2088427083a 0x157c2a54371805e 0xdc46038bc5122e))))))) (q (q (q (q (q (w 0x107421383530c26 0x641a0827286e3 0x10742138c07002a 0x78425883710536) (w 0x104401783531872 0x78620e84270862 0x5b401c819f01dd 0x67a139c5250962)) (q (w 0x12c40b682ed0072 0x15b42fa8273129e 0x16542d085d100b2 0x1b9c58989df0016) (w 0x113c0f085310b52 0x10c420883530c26 0xbc1c3841d084e 0x12c4628816c83c3))) (q (q (w 0x16a414dc177129e 0xbb45ea886285db 0x2c2ca85a103f2 0x16a43738b1317a6) (w 0x184c61c844f0736 0xbc1c3848706a6 0xa6c0ca41f983c2 0x134214dc59503c2)) (q (w 0x54c0698789085e 0x2d34258852314ba 0x118a176cb5f09d6 0xbb43c1815313ee) (w 0x152c5e285f90516 0x104424386130536 0xd4c20e84270862 0x5dc01780cd03f2)))) (q (q (q (w 0x1aca0fcc1e1032a 0xef214dc66f130a 0xa6a176c94501a6 0x7e4005841d084e) (w 0xbb415341f9889e 0xa9e077816c8537 0xbb64a786ef0a49 0x7e41b8c5d50a9d)) (q (w 0x54c3c141f986a6 0x152a1bbc735071e 0x16843d2857505fe 0x226a17fc3530c26) (w 0x218c52384eb130a 0x149429184b105fe 0x78420e84270822 0x121c21881f906ee))) (q (q (w 0x111416441e1805e 0x5dc46f41f9888e 0xdde069855c85ff 0x242c10f82f50311) (w 0x3fc56f88ef11be 0x2b74435853306ee 0x215c24088710392 0x109c20e81f903c2)) (q (w 0xe1e017848f090e 0x30e41c3808d101d 0x10740fc81e10722 0xe1e017848f084e) (w 0x1f7403783771215 0x215c218878515ba 0x10740fc81e1090e 0x786017848f084e))))) (q (q (w 0xe4626680e702d9 0x7ba0f0c38703c1 0x1d41cb806105fe 0xe440b680ed0eea) (w 0x203c14081e1099a 0xbc247835306ee 0x172c34240618456 0xe8c18182c7042a)) (w 0x12443098c3901de 0xbc24784870902 0x17e41a98af90322 0x115c195122e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(2,2150150837689940076354300782198788),(3,2474706541639984282934696663859250),(4,1805979735667294212),(5,139649050722388),(6,2040039),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(22,563016479982411861),(23,15369699541),(25,118761216065669),(26,66498447197157976790220944),(27,69219120677191388044263477),(30,12396648917279309037584),(32,32039928803546090067722260),(34,69827377405997),(35,32040260898990309553471508),(37,125354191757412),(39,9298118385984391315508),(41,8523377665533124206727),(43,1787965340110987268),(44,1135034115059679356),(46,2576175536713659888931101622157374),(47,628941247698974383220416692359),(48,69219083806223985728757856),(49,68725584339004),(52,1026943325017047140),(54,76167012667216046649434153),(63,65965515419316605992471599460181704708),(64,468430992672440327),(69,66527433515093),(70,8449478073406662443060),(73,1148555359436914878),(74,981902929958592674),(75,3910988990995329368068),(76,140203034378340),(77,77077212084472447358869556),(80,1842018981268070406),(82,113260906021007),(84,564564738657337358001124933777),(85,136354073288824),(87,53198897996225465208152199),(88,8117490733720645304465),(89,7674638251220450508936),(93,3099395315890183536646),(94,1376296),(97,55531981676597),(98,2576175536713881281387383289954380),(99,7563957791725995524232),(100,41543364945224170936768836971429052469),(101,9003002018649834405940),(102,67),(103,563017027187785773),(108,309517049491786097645614063637),(110,2089084),(113,572024229395554336),(114,10000425012),(116,117107988783156),(117,10000310324),(119,14295408692),(120,117107988668468),(121,954845044417790005),(124,118760544960657),(128,2535600811265737796467859264962582),(129,47832111587335),(132,13503588686185123004494),(136,262463237744585288282276175893),(141,9150521906049252991096),(142,69825900986415),(144,4612176961917619044372),(148,77077138554231571340345476),(149,118210050556051),(150,58337681410423267391578253),(151,106115691421858),(153,138552828133500),(154,572013784303312937),(156,309517050082244055185573969926),(161,1843324),(162,986405429000274068),(164,1098997070630109317),(175,722987208043732520057752944644),(176,76170222711481077169332276),(177,4575269945379467411500),(178,423386198426525717),(179,224307217989731),(180,216060880781411),(181,1121517267924459668),(182,1031445275242807444),(186,37782842842948655171092521),(190,38387305779774817938227237),(195,1842018981268160520),(196,17614360279944850675042629406980997129),(197,10773348927599370608644),(198,95119098552372),(200,125907236135081),(201,1013431976244936864),(202,125905424130100),(204,4649056921673768730646),(205,125905692565556),(206,125905155432500),(207,774711505958502453),(208,563003285440004149),(209,1026915284316102788),(210,8275485590898055752009130818682912),(211,8265145765950108827744),(217,302086991699690587105714937893),(221,10847144907794660253702),(223,9076798001593970114583),(226,95668787273862),(227,126455515504774),(229,68725181653069),(232,2751725575),(234,7674714826158011170952),(239,468400752277233669),(240,125908377280633),(242,118210386124932),(244,1843307),(245,12953559092),(248,2555893127109860522943629316472871),(249,828758550046113927),(252,117112150016204),(254,247613700556247612757293187076),(255,1121518367436087446),(259,1806001728584532012),(262,936862533289246865),(264,1108016365720846423),(265,269902968788186869195566759980),(266,102266259734690),(268,876640),(270,118211795853459),(273,12013690932),(276,38387305950939093246844969),(277,69218862418250960240115764),(280,1067474069577007252),(281,138554371768461),(282,137454054760658),(286,108312969494662),(289,2555893127110266504453782480896053),(290,7449518127),(291,123709353992340),(293,68725651234869),(294,8781713155606768705588),(295,563003286044237856),(296,1071982619355881648),(297,2072696),(301,131401304367238),(304,14610298719827592028177),(307,563003285440184340),(310,4021845122214286106644),(312,102266460979345),(313,4645199225167920065505868946997280),(316,558512881428783188),(318,1135030266232471759),(325,68723436593188),(326,549493036447866899),(329,12550823988),(330,16980279383),(331,932349587208978579),(332,4381527874628413211676686955225129),(333,69218862431737565772423204),(339,1031445275242807348),(340,1148540514217558056),(341,5071211536631588105249930263961652),(342,846777896022474804),(343,9002857885867223318580),(344,9002857885867223187508),(345,9002839868169239298100),(346,9002857882567748780084),(347,101166680678452),(348,134155922612429),(349,140203236565158),(352,12684992564),(355,106115288604724),(356,981900731069595794),(357,9002857885867223064628),(358,569521636749221246274945532077),(359,2576175536713586101950408737439788),(360,136352328261685),(361,1787965339506835479),(365,846764700742025268),(366,53881573187643),(367,58830852235300),(368,262474118076930293647676858374),(369,144297005627761386033050421403847577739270),(371,3557031941),(372,37782843027600637939752982),(373,4575269945378930466838),(374,76772102770831514504233040),(375,262472306053458114634320543810),(376,1022421581635739802),(382,4094124054),(384,490947339595644932),(386,139100906020916),(387,76473561164703735578198178),(388,534854476883333206077973372969),(389,1103494072113332276),(390,140200551743650),(391,16443416628),(392,16980090932),(393,16443547700),(394,69219120699700038520176692),(395,463926291520200745),(400,4612100396325907300372),(401,2150190453584585937943940529537028),(403,76775939671074799968993350),(404,1842190506357235744),(406,846777894210412596),(407,14647264289761727758386),(409,80273342496835),(411,262474421489161483201370275844),(412,262468981064588178354757353476),(413,125908847091925),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(419,9002839868169843277876),(420,454910295165534213),(421,1459212463857246212),(422,1459221259950268420),(427,1022420481855488052),(428,8043753310768690528389),(429,69219046912736390414368821),(430,1026937276964839556),(433,103912372674668),(434,1117016417009041600),(435,1468220762757849094),(436,1468229558850871302),(437,563007134804353069),(440,125908108738724),(442,14429610036),(444,127008023109798),(445,74357129229057803783684231),(446,9076838537839242788999),(447,563003285440143392),(448,118211795263540),(450,1769950940997263366),(452,8043753302521682133125),(453,56631627472937),(455,139102516093015),(458,1148515222631358516),(464,8523726907),(466,16980410468),(467,172883715272962922361397818805930045095980),(469,1148544913472413846),(470,563003285439946793),(471,15053020595190753755202),(472,9002970478055991173172),(473,923326993851793540),(474,1148513574035144756),(475,5839044670),(476,932334193106534532),(479,986377388634980484),(480,10773132750418941878293),(481,123709890871459),(484,134152767954996),(489,127008492937429),(490,1099004218328096973),(492,16980426854),(495,1112492474402766900),(497,4686036001857030864941),(498,468401852191678500),(500,8322211925),(502,69827377635407),(505,38387453479846891496267846),(509,563017030879158349),(510,1098981675520647220),(511,140203236311079),(512,50583239565348),(514,125909249073204),(515,123709555261636),(516,9372022472365773111510),(517,572025878662996015),(523,490925348289355796),(524,8523395679932774629508),(525,1013430876934627488),(527,1071978770998018193),(528,4686035995257410584622),(530,1013429777422925957),(532,544994935452770372),(533,1031441425005322292),(535,572025875709927444),(539,4361203381411245748106015319760948),(544,990898032773185684),(549,134155788370125),(550,851272699623800885),(552,869287647956467764),(553,127008023158934),(560,1139537163924217958),(562,125909249400884),(564,9261364524272049627284),(566,7674728292422779461664),(573,999917878962077846),(575,32039854985043497655132164),(576,1139533865389334624),(578,954845043612090420),(580,127008962355252),(585,9335088446873300566118),(587,32040297760950510600945670),(590,441403896880578610),(593,9408947493957323702462),(594,2751627271),(595,802221719300356454291347898377),(596,127008962699303),(597,58337681387912967446872224),(599,1787965337292046340),(609,468412297619251205),(610,8523702366),(611,572025878663061551),(615,4464575992128224919558),(618,8302030241950000758918),(619,74961518356394068535197816),(623,262470492037476332792856092678),(624,563003285574426692),(626,53332421566486),(633,1013431976446238880),(634,29140413915141),(635,866596112242166784197556568142),(636,127008694296791),(637,140202162692303),(638,66498890031623878579757190),(640,1026874047126208553),(641,140202833780944),(644,15101255893),(645,1148536666665402575),(649,15101231188),(654,103915527094324),(659,117661972291668),(660,1040401339219894294),(663,4685941425714160279574),(667,9408956488511254487160),(668,14227865684),(669,127002116743255),(674,3984965149812410785837),(676,936862535100989575),(679,129757741613220),(682,807168341485794551230007418912),(684,38388006895678800341073940),(685,8043753311868068298888),(690,3837386691975785865248),(693,544996034964144169),(696,8523395679381877866535),(698,1062975419295539252),(700,9002839860471583375411),(703,46731995824133),(704,17114513494),(705,222855202075917003446466691076),(710,722988418740655753939327975428),(717,9371954865036054929461),(718,8275532635339926829490472726577196),(723,69827377619015),(724,127008962683044),(725,262470492258846274375257702404),(729,16711680096),(730,563003285440069692),(731,16644841592),(732,4685950410921437724716),(738,14227628085),(740,1108012517094187174),(742,71335109796399012845584558),(765,631423777755100336306609701014),(791,69826371084375),(796,1148553160883421371),(815,9408965512754550784190),(816,9335178530961013309619),(821,311992929939422362203222278210),(826,906210194384796718875747663942),(827,2072672),(829,1116971880478941217),(835,1751936540138848260),(836,5839142982),(837,1769950938648330244),(838,1787965337157812228),(840,1751958533056086060),(841,1823994134176776196),(842,1842008532686258180),(843,81919790981188),(845,9150657026134043983974),(847,999919526551486606),(848,3285261),(850,4464575992131244785671),(851,572024229395554366),(852,68725651152941),(853,17047724158),(854,74961370777932934717407352),(855,468430992873914404),(859,7674710322558450933892),(860,3318049),(861,3350817),(863,3252517),(868,2150190460839210870385626239385618),(870,1769972931565568044),(871,14352044320389790793794),(872,1783483730447679532),(873,14499618272979467206722),(874,1819512527466643500),(875,1842030525603495980),(877,136352394887288),(878,1031441425945141393),(879,3285297),(880,122408425186410819356295234),(881,572010484829118496),(883,140203236565190),(888,3187007),(893,2089056),(896,3219781),(897,3252549),(898,563017030140936269),(899,3318085),(901,127002116546622),(903,3252551),(904,3285319),(905,932349588282925222),(906,95669055668379),(908,14942340130748496445506),(909,14610298737421724516418),(910,14942268070955837972498),(911,14647120165776485146642),(912,14757800630218742456338),(913,544992184458616854),(916,122609976475774),(917,46731995906053),(918,119688342092277903713206338),(920,68727664648261),(921,15052948535398095282194),(922,1134986279256858657),(924,135255434059942),(925,269902968640626434002379194434),(928,74357129229057803178737672),(929,311980839500503972109145391108),(930,3318111),(931,80273342496875),(933,53332421550148),(936,1026900988382969956),(937,38387195225429858958237718),(939,954843394345042004),(941,32947139744644019507281964),(942,105562915258500),(945,106113610686599),(946,1134987379439861884),(949,1143994578694602878),(952,963850593599782998),(953,1035908187637710950),(954,1008886589873487968),(955,74356907868128918664118280),(957,262470492258846274375257702421),(965,4685936918816468164630),(966,114362363207689),(970,544994935452770340),(972,68726255427661),(974,1787976885251268612),(976,252559716987521837668862337028),(977,3984965149811403989012),(979,3984965149812410720297),(980,74357129228999522687541286),(982,7674710322558450933896),(985,3837377668281373466665),(986,1116968032187777040),(988,9150242661430939549736),(990,55528894308372),(991,123314344747336099095494722),(992,4464575992129231691817),(993,1117012568181407864),(994,56631627259945),(996,454892702778163205),(998,468430988847120391),(1010,57181517570055),(1016,123153825849411),(1020,38387896273771601955930159),(1023,572024229798355023),(1026,56631627194409),(1028,9002979499002228670612),(1039,558512880086581315),(1044,563003286044188704),(1048,32039670540121858879045636),(1049,122609976574144),(1050,46730720731144),(1051,563003284902903825),(1053,1116972980930379896),(1055,5839044627),(1057,46733808074805),(1063,1139531666433941652),(1071,540389003854550648213962006995134970904580),(1082,4094124070),(1084,1013430876867526816),(1089,262463237744544753136515039236),(1094,2576175536713881254364135654137900),(1096,1842020080779714564),(1098,68726724976693),(1102,46732801212438),(1103,262470492295739762522475110406),(1104,69827377741886),(1105,51682885672982),(1106,563009333223923780),(1107,13503588675189469765710),(1109,436895898266763281),(1110,46733271146546),(1111,5704745013),(1113,8523595835),(1114,5838733332),(1115,46732801286149),(1117,495453140528119846),(1118,4161183766),(1123,138549270642784),(1124,106115691282594),(1125,123709353935044),(1126,119309897498708),(1129,572017632124526614),(1130,968383332164452484),(1131,139102651064525),(1132,122060287959175),(1133,8486529217774857560160),(1135,3557064724),(1138,53327790481416),(1139,15369609380),(1141,218257487486980),(1142,139102718173331),(1143,4026966036),(1145,1108004270019068039),(1146,118761551667347),(1149,69825498669118),(1150,57181517258799),(1152,468430989316923428),(1153,869295894495019144),(1156,118761551667348),(1157,5838635016),(1158,16711860310),(1159,69827377725500),(1160,136903425769556),(1161,16711843924),(1163,125909249728676),(1165,6308945939),(1166,118761014722696),(1167,118761551667336),(1168,4612140932571314167849),(1169,436900846203306001),(1170,13540387581146570522690),(1171,274854729019115366590001463342),(1173,125908847075475),(1175,4026966052),(1179,16980336855),(1180,4161183782),(1181,130300517498972),(1183,68726725238869),(1185,8117540287063730061449),(1187,16711942240),(1188,69825498636358),(1189,1108005919353659542),(1191,69827377856604),(1192,67626139820052),(1193,1121526064957112516),(1194,468430990793490473),(1195,103912238432348),(1197,74357940935341591244529842),(1198,83018832584736),(1202,50583239688245),(1203,5704687652),(1204,137997098778716),(1206,139103053660352),(1207,9408965512754617892927),(1208,563009333223923732),(1209,68726725247027),(1215,68725651431484),(1217,30226281806164425760096260),(1219,139103590695076),(1220,382843355278901268),(1222,46732801359908),(1223,563009333223735334),(1227,5839167558),(1229,9408965512754617868478),(1230,1148553160883396798),(1234,12818104342),(1236,3557081110),(1238,136905708183736),(1239,5838544903),(1240,314470321470415540720478142508),(1241,572010485164728352),(1242,869299194305118384),(1243,29139205685253),(1244,990909028627644563),(1249,563017030140862524),(1250,139654687866976),(1251,9002984003701568995476),(1253,5838782483),(1254,4058752127208035762198),(1255,936844940499099784),(1257,106115557081250),(1258,9003042556540749717573),(1259,68726725288027),(1261,1108004270019068111),(1263,127008962683053),(1265,1126004373065261234),(1269,563017029335531597),(1271,3837197513300155637798),(1272,15503483006),(1273,127008761372838),(1274,127008962699430),(1276,495453140528439343),(1278,463922444504784918),(1279,8117414159882596286597),(1280,6308945958),(1281,1148538315999994054),(1284,69827377872958),(1286,14757823148216879308818),(1288,69827377872990),(1289,936844940499099788),(1290,16912466044),(1292,4685932413567103205380),(1293,140202699489472),(1296,34088216174613),(1304,507923),(1305,572010485097603104),(1307,7674777876553801015436),(1309,1032316),(1310,1318928),(1311,2576128491667288936085707345477676),(1313,2150190453584585924434242635448324),(1314,468430992672604201),(1317,1117015317564457080),(1319,16980377696),(1320,139103724937380),(1321,936845490254913669),(1324,7637821338010592051336),(1325,8043699247229109936261),(1326,1022438075987951764),(1327,563003285440167968),(1328,16912310332),(1329,3910984495093021786156),(1333,563017029469773901),(1334,8389484636),(1335,4649056922774018572332),(1336,999917878962151559),(1337,544755279439118145865087320196),(1338,140203236540631),(1340,6571768138067424790125688861827108),(1341,68726054076475),(1342,55531511914501),(1345,9408965508355497582782),(1347,1117010915222388856),(1348,69827176046639),(1353,7674638263316085088392),(1354,130857387729111),(1356,9999482888),(1358,9076766467046702309459),(1361,37480722203628425615786028),(1363,20605184100368234123130393486312914948),(1364,108864805675144),(1371,252559716987521837668862312452),(1373,7896165820435117408342),(1374,69827377856572),(1375,712771),(1376,5704802357),(1377,56629010014249),(1380,17593662578695),(1385,9187469459386929922181),(1386,56628405936150),(1388,1135029716073300092),(1389,130855843766437),(1390,1008926177124515936),(1391,459414994304696340),(1393,486445941273698372),(1395,468429892825489444),(1396,8486511172590022500448),(1397,8191286718314249896071),(1398,9335178535360133562461),(1399,554003234286264358),(1400,747666814557536356),(1401,15101255815),(1402,50583239294995),(1403,120960776315013),(1404,135805055565988),(1406,135255434215631),(1409,8187830325),(1410,130857387704535),(1411,12027628455864977121286),(1414,544991084745760809),(1415,53329065574417),(1417,1099008066954502340),(1418,57181517406249),(1419,9371981942711529709673),(1421,130857387614374),(1424,923334691372802184),(1426,51682885287958),(1430,16912310364),(1431,495453140527923222),(1432,140203236311206),(1433,69825901010991),(1434,563000534513369133),(1435,47834259144711),(1437,2535563671855448907461402672087084),(1440,140203236565207),(1441,4649056922774018555943),(1442,6308946005),(1443,125908511531156),(1444,2576175536713549185944262510354485),(1445,119687567288493311217205314),(1446,572025879535558743),(1447,69825498636373),(1448,5838979125),(1452,3726656680787848798228),(1453,454896551270432809),(1454,572025878663061566),(1457,544992182982221832),(1459,68723436593172),(1460,46732801130504),(1461,1842008535035191302),(1463,2150190453584585937947240675246101),(1467,626471413061253009550160543838),(1468,68726724984883),(1469,311992929644143834490854539286),(1471,52232909922372),(1474,572025877991931983),(1477,4575269945379467411493),(1479,3837314625581896466439),(1480,1765480327390117934),(1481,3689691126247949647876),(1482,4575269946479180365861),(1483,9150454321265228111959),(1484,53332153114644),(1485,53332153114677),(1486,67102504206532578171371670),(1488,53329065590801),(1489,55531041890345),(1490,56630687735849),(1491,15503843494),(1492,105565532782645),(1494,837764099563708551),(1497,136351858360373),(1500,1139544861982810300),(1501,47831507533831),(1503,9371981909726180876393),(1505,1035953269560516713),(1506,124809201172684),(1507,33551602663466231138934790),(1510,4095636590559383044100),(1512,1031448573777354885),(1514,127002116628567),(1518,65894058146399393546289284),(1519,51682885386247),(1520,116004785676310),(1521,16980435031),(1523,69825095983126),(1524,69822545518633),(1525,55529364168745),(1526,257522056647699677509469937670),(1527,53332152754193),(1531,14905541226988338266156),(1533,6308946002),(1534,6308978775),(1535,29139809861637),(1538,1035953271506673769),(1541,1026879545892315177),(1542,544994385696464934),(1543,127008962699471),(1547,982956430162043181591093911573),(1550,1139528366354800724),(1553,2147663877),(1555,140203236565127),(1556,1010196854899879905402200621122),(1558,963875881494577237),(1560,1139533859148005463),(1562,15503482966),(1563,50583239565331),(1564,15369674915),(1565,563000536660934676),(1566,1824004582758588422),(1571,67625804152854),(1573,9372080965826292457557),(1575,1144032512986611838),(1576,9999654948),(1579,1076479072627450006),(1580,11207614486),(1581,121510330744965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7217fc0750a91 0x123c0ca88e70456 0xee2115c061005e 0xbfc61c80ed01ce) (w 0x203a181c35303c2 0xe1e43983778cde 0xc0c0b684b1129e 0x239c2a78add0b2a)) (q (w 0x121c240887106a6 0xc0e017848f00c2 0xe46017848f06ed 0x282410a831913c5) (w 0x17e430085ad0b86 0x253c2ca854b0bae 0xa04073816d0962 0x21cc14d82f3101e))) (q (q (w 0x121c24088710c26 0xbc247822b0322 0x78417f83b902ee 0xc0c0cb8c3906a6) (w 0x28fc469429b8722 0x282418d80ff008a 0x173443985ad046e 0x203c140866f0bae)) (q (w 0x2b741e282b90b46 0x184c030822b0536 0x215c435882703c2 0x123c243848110e2) (w 0xd6c0ca4061805e 0x111448b844b17a2 0x18630980610bfe 0x2bf4115cba510d1)))) (q (q (q (w 0x111c222844b0592 0x215c30985f50bfe 0x123c03087dd090e 0xdbc1154237805e) (w 0x16940cf8031072e 0x1843ee81e106a6 0xbc247848710ae 0xa6c589822a8537)) (q (w 0x1843ee83530c26 0xbc247848710ae 0xd4c26d80368537 0xb3201bc06103c2) (w 0x3b40cf820904f6 0x203c0f084cd02da 0xdc56e823700c2 0xde14d802f091e))) (q (q (w 0x12c44a7866f10e5 0x16540cf803902da 0x203c01b8b1313be 0x120443883530c26) (w 0xbc2478061090e 0x173c4cd4037846e 0xdc2d4822a8413 0x1843ee848710ae)) (q (w 0x85201bc02f091e 0x144420786390146 0x112c56e40a38b82 0x21a2115c5f90c6e) (w 0x28c1af836f0e46 0x1843ee81e11872 0x123c243885701fe 0x25bc16240a3805e))))) (q (q (q (q (w 0x2cbc50085ad09c6 0x1f744348ae90362 0x88c302423781fe 0x1b9c20281f9067e) (w 0x8dc29882b9184e 0x184c61c80a30456 0xbc247848710ae 0x153a051c03700c2)) (q (w 0x76a115c5a50336 0x3fc0d887230f1a 0x18740bb886915d2 0x215c0f080a315f2) (w 0x123c03087dd090e 0xd4c01b822b005e 0x253c25882a68147 0x17cc2fa854b0b2a))) (q (q (w 0x21cc01b83530c26 0x121c24088710146 0x14ba11bc02f091e 0x3fc3ee886915d2) (w 0x1dd40e185c884f7 0x5b431d80e9042a 0x7e44a784b10556 0x2bf4202859515ba)) (q (w 0x14c42d482b91626 0x28c439823704f6 0x21c403080370456 0x184c61c88570902) (w 0xbc247848706a6 0x169c2b18926806f 0x28044a484c511a6 0x253c18e84bd096a)))) (q (q (q (w 0x3fc27580cd16ba 0x18403687e880c3 0x1b627585a10b2a 0x6c44d8821b13dd) (w 0x1b401b40a3819a 0x34c46f80ee80db 0x5dc1f381f902da 0x3342998abb124e)) (q (w 0x3a6017848710ba 0xc74074857b0145 0x28e4598a111142 0xd9c2b586550aa9) (w 0x2bf40fc41c383a2 0x2aec29882730bea 0x168c01b853310b6 0x86e01784870b4a))) (q (q (w 0x1c3c10d857b0385 0x145c276872d0a32 0x12f425a8abd0146 0x218c3ed894f0962) (w 0xbc243806d10ba 0x168c2ca8037019a 0x22541d3406d8b42 0x18a40668289008a)) (q (w 0x28e4a784b5097a 0x1fa0e1c0ef0629 0x13b4396851905ce 0x102c074407f819a) (w 0x28c03f82cf1422 0x2af417981c3008a 0x253c25884bd096a 0xbc243885d10c6)))))) (q (q (q (q (q (w 0x168c2ca8037019a 0x182036c06d0b42 0x18601b806d0b2a 0x25244698563110d) (w 0x18407f8bd51402 0xdc2d0806d09d6 0x25243a98a1880c3 0x1b627580ff1402)) (q (w 0x218c03fc6791019 0x3a606d806c8147 0x290a051c1c90146 0x36c036885b1666) (w 0x179405f8289019a 0x18a4022828b14da 0x34c0b684b10146 0x7242ba828911be))) (q (q (w 0x2c4c01b802f090e 0x184c2a5852b0bfe 0xd4c030854f02ee 0x76c3c685688147) (w 0x216c2bd80bf8362 0x15ec29741c38fb6 0x6bc5e3421b81fe 0x1c144a484e511a6)) (q (w 0x22044438629164a 0x2f407f84eb0436 0x5dc05181c3071e 0x152c589854f0a56) (w 0x121c1a9861300c2 0x18601b81e1005e 0x2224051c66f1025 0x7841a980bf0387)))) (q (q (q (w 0x28a05fc0bd00c2 0x2efc05e82378af6 0x221a05fc061017e 0x13942b0849707f6) (w 0x178407f86890586 0x16542c485df0bb2 0x177c2958b370a96 0xd4c30980bf0bc2)) (q (w 0x11b205fc38f006e 0x178c4b986890a32 0x9ce07f8a010586 0x1fac154830d0cbd) (w 0x9ec0d881c284f7 0x13a0e1c59504e6 0x1fa440d888715aa 0x17e42d280ff0386))) (q (q (w 0x2be447389170a9e 0xd4c61c80bf02ee 0xe3c030803703c2 0xaec0d48272809f) (w 0x2c4c02c800b0b2a 0x184c227804f0b52 0x18401b81e106a6 0x17cc251404f871e)) (q (w 0x2fe2c0886480b3 0x70e017848700c2 0x144402c404f809e 0x30e418642738b82) (w 0x9cc1a9804f0322 0x9cc1048bc484e7 0x17e42f988e70a9e 0xd4c0278191061a))))) (q (q (q (q (w 0x7c415042099872 0x7c60ca828902ee 0x2cb40f8866f1035 0x3fc0ca89a9117a) (w 0x237c0698a5d0962 0x1841048177032a 0x70c1c7804f06a6 0x146c36e82ec8413)) (q (w 0x311c238835f08da 0xdc0f086430bb6 0x2c2a7859501fe 0x18444d8353089e) (w 0xde02781c3071e 0x23bc44a82f70311 0x297406980ef022a 0x3fc2ca80370962))) (q (q (w 0x226c44988890a9e 0x14cc29882090016 0x7240308353089e 0xde0e1838f009e) (w 0x2e420c4c44506b5 0x7c444381b9070a 0xaec0b684b1165a 0xa8412082d90352)) (q (w 0x237c0698b511352 0x2c0bb838f019a 0x624144844f00c2 0x13c5e88917032a) (w 0x3fc30980370896 0x232440c40378386 0x23603a808c809f 0x1cc1cb805b03a9)))) (q (q (q (w 0x1f9c5f7878f050a 0x123c4378c39011a 0x12441a9848710c2 0x113c4668037005e) (w 0x233202dc02f006e 0x2360178037089e 0xad20c4c1eb0761 0x20ec21580f10656)) (q (w 0x184c02d808d0312 0x18040178491006e 0x16e1a98371122e 0x21bc2438b9710c1) (w 0xbc2488037091e 0x12c45f0816c81e3 0x3c407780ff0a42 0x21bc24388611032))) (q (q (w 0xbc2488037091e 0x6a40d8869a8313 0x53420484031402 0x48c26d87c3013a) (w 0x19bc0a2811b1372 0x5440a9878f050a 0x3c407781eb0312 0x6543f3804f1032)) (q (w 0x21841a9822b00b6 0xdc247886f090e 0x13e61c802f0922 0x13c2188ba10f1d) (w 0x3fc02d81950fce 0x1244437848710c2 0x13e0178037091e 0x274c13785c30bad))))))) (q (q (q (q (q (q (w 0x136c05587c3119a 0x113c61c8547099a 0x16e0178491006e 0x26cc0a98a370f1d) (w 0x274c137866f1132 0x4c409b80ab0f86 0x2334078c4b1099a 0x184c61c805b0896)) (q (w 0x2184247886f089e 0xbc2488037090e 0x2334078886e80b7 0x113c61c805b11ce) (w 0xdc2438861091e 0xcc202dc02f0922 0x83414288c91766 0x54c266878f0f86))) (q (q (w 0x147c290841102a2 0x2064337889909d6 0x30e4473854f0b4a 0x2184247886f06a6) (w 0x124401b84b1090e 0x16e02d804f005e 0x8341428a5b033d 0x2ac0a881530f1e)) (q (w 0x1e3a078c9b30f86 0x10340a88153016a 0x89c56d822d0a42 0x136c05587c301e2) (w 0x12c444c84eb099a 0x2184247886f0cde 0x124401b804f090e 0x113c466805b005e)))) (q (q (q (w 0x7e202dc02f006e 0x184c0b68a5d0896 0x46a05ac05b06a6 0x111c08d40f181ce) (w 0x2d2a078c0f102da 0x12aa098c523106e 0x24209bc28103e6 0x49409f82f10896)) (q (w 0x174c02f8396827f 0x4fc10a809f04ba 0x1d8c09b81e30656 0x1ee45ae831902b2) (w 0x19bc44c892b1076 0x7240c881970502 0x2184247886f1872 0x23433c8897090e))) (q (q (w 0xdc309835300b6 0x2b0a02fc02f0922 0x2ecc4da41378632 0x221409b8227089a) (w 0x17c3f3819f13be 0x124401b804f011a 0x19bc193404f805e 0x10cc20e839706be)) (q (w 0xe4018816d016a 0x21bc1a9808d009e 0x124401b8861091e 0xc602d802f090e) (w 0x1e3c218828501e1 0x124401b886f02a6 0xe602d802f091e 0xdc24388b510c1))))) (q (q (q (q (w 0x2974069802f0922 0x16c1a98031122e 0xc401c88188063 0xbe0178491006e) (w 0x64a018c4eb11a5 0x2ff44934037885a 0x13e0cd82b48073 0x196202dc4e7049d)) (q (w 0x136c058405f848a 0x2c60838aea811b 0x177417988ad0621 0x100205ac65716ee) (w 0x2622078c0df0242 0x152c2a6834502ee 0x275422e412181be 0x2a2411c8aee826f))) (q (q (w 0xb140da8a62827f 0x24e20a6c0fb05fa 0x22f20b6c31d036a 0x102026c939009a) (w 0xad2020c45d078e 0x3841a441898d2e 0x646112854481c3 0x4020c9c64108b9)) (q (w 0xfa407f88a309d2 0x5cc0b782b48203 0x17e18e805e832f 0xfb42d784f107e5) (w 0x70e25d8970836b 0x75607b80fb0d0d 0x78618e804517ed 0xab20f1c1f50179)))) (q (q (q (w 0xa0405e41f183d6 0x6560ca80bc83e7 0xfa20fac02703ad 0x2a4c1da420989c2) (w 0x211a106c9cf072a 0x2f2030c87300c2 0xd7c1ff42279206 0xc641db82c5045b)) (q (w 0x16ec07f821100b2 0x14340d342118c3a 0x165c3988428834f 0x48c072813c8473) (w 0x9be18b8500849f 0x9ce19e86830f3d 0x9ee19e867f0f3d 0x2f40b884510f3d))) (q (q (w 0x5442b28aa28537 0xbcc22e81410976 0xa6c42180f301be 0x1abc571822104de) (w 0x1dcc5e1852d0e96 0x8f41a28333186a 0xf6c1e28751067a 0x9ec41d835d07ba)) (q (w 0x3ce3ab82730eea 0x9cc3ba83450411 0x1e7a079c0f30eae 0xa6e19e87cb0cf2) (w 0xcf2153cc351785 0x9c34a42a9986a 0x45c08c83af01ee 0xf9c3b5805b80b6)))))) (q (q (q (q (q (w 0x6c2e681530cde 0x19403e838d0102 0x114414081ef0512 0x5c411e83330e8e) (w 0x9cc3ba8773041e 0x16542cb879f067a 0x1abc1378ae3017a 0xa9c15487730a5a)) (q (w 0x1dd419e83450536 0x1f1a107c75104e6 0x83e19e820f04f6 0x27c40628b851119) (w 0x1eec11285970bbe 0x1f043d987a70a86 0x7ac15a40c582fe 0x1d94062830b01de))) (q (q (w 0x1d1c33f883b071e 0xcf40b9823d068a 0x83c13987750ea2 0xcf43cf80f3069e) (w 0x3fc472801a818b 0xa040f7806500fa 0x2f419e8171047a 0x9cc3ba820f018a)) (q (w 0x1f1a062c33d0f3e 0x1f3c4f88bc30cd2 0x20ec5ea8bc281e7 0x83c06280f304f6) (w 0x3161398775067a 0x3ce22e80df0625 0x12ec2da82f30311 0x5cc25d8965041f)))) (q (q (q (w 0x1d5c14d84bb01e6 0x9cc3ba823d068a 0xcf461c833d018a 0xfa440f40c5818a) (w 0x5ce1f4827881e7 0x121211ec30f0761 0x1434538426f81de 0x9e6230849284e7)) (q (w 0x1d8a0d3c4ff034d 0x3b41ac427b82ba 0x32e18780ca81db 0xfa2140c3c309a9) (w 0xe3c14a429b94d6 0xaa62c2875a852b 0x27e2155c0c5086d 0xb41f442c98b62))) (q (q (w 0xb362c38926805b 0x16aa109c5850425 0xcd43bd42cf866a 0x4b6097812c85db) (w 0x4fa04dc0170135 0x15dc33a413f847e 0x6d61b081b4847f 0xc22178c52d0d49)) (q (w 0x9d405e42998532 0x9de13b80bc84eb 0x2f20c7c18f0179 0x9a405e418d831a) (w 0x9fe13f80bc84d3 0x2f2163c2c70179 0x9ac05e42838506 0x1f603e80bc84d7))))) (q (q (q (q (w 0x2f203bc0770179 0x6f405e407580ea 0x7060e080bc837b 0x2f203dc07b0179) (w 0x7b405e41e783ce 0x2f60f780bc83db 0x68a0e2c1c90389 0x7240cf41a38392)) (q (w 0x7be0e482d4833f 0x1d720e4c1c91751 0x1daa16ac7650cf2 0x9640e242fd929e) (w 0x96631085730ada 0xaa217fc33f0686 0x924181c643044a 0x1c1445984bb1386))) (q (q (w 0x138c0d38a111142 0x1c14181430b8c52 0x1a0c56e84bb1386 0x2284459875d0492) (w 0xee41df83b31422 0x1ea2124c2d50c52 0x84c2a589eb0bce 0x139c32182250b2a)) (q (w 0x14cc25d89c30ffe 0x122c20343038c52 0xc2c1818248862b 0xb541a183330362) (w 0x2b7417f87730a66 0xefc062833f062a 0xbc3ab83b30772 0xc0e2ca89728493)))) (q (q (q (w 0x6c418982c30a96 0x143c24180f515aa 0x12ec124876b0c3e 0xbc3ab831515ba) (w 0x3141a182ff0ee6 0xefc1d98341067e 0x1542124c2d50772 0x1daa17fc313032a)) (q (w 0x16544a7830b8cde 0x31416a854b062f 0x5dc20043278686 0xcac18b854e8657) (w 0x31417f84bb0eba 0x119a18bc2d50686 0xd0419384b118a2 0xbfc309855102ee))) (q (q (w 0xd0c18b8757018a 0x1a0c3ae43178eba 0xc5c195c775064f 0xc543ba42498492) (w 0x1d5a19ac33f018a 0xc5c19a433d805e 0x15ec12c8772862f 0xcfc1a18249062e)) (q (w 0x1dac4a782d48493 0xc5c0cf82ab0cd2 0x154456e8595045e 0x20ec303867d12a6) (w 0xb5406283430492 0x9261dc83bf0766 0x15440cfc22f033d 0x152a117c60712a6)))))))) (q (q (q (q (q (q (q (w 0x271a0cfc551033e 0x179c3bb42599532 0x31452f875704b2 0x96616a8341067e) (w 0xaae19f83410e81 0x3ec519889f0271 0xaac30f81170ed6 0x104c20a882909c6)) (q (w 0x1f4243801b0eae 0x10441cb839300ca 0x1d4419987470a4a 0xc5456e82d50492) (w 0xcfc1d983b9077e 0x1f45544139818a 0x19420882588557 0x1d5c24383990726))) (q (q (w 0x6c0a981390976 0x31418a8add0556 0xefc1d9833f05aa 0x16c43fc41398772) (w 0x179421f8a4284b3 0x12d448782f5053a 0x96631482590e32 0x159a14ec6130aa1)) (q (w 0x1d4218ac245036e 0x71218bc57d005e 0x1b9c17e41c584aa 0x20ec078879484ab) (w 0xb540bf875d0cfe 0x15ec114830a85fb 0x1d743a383331076 0x31417e8751045e)))) (q (q (q (w 0x3c43d1422f8686 0x37c16a817f0afa 0x8bc3b9800d1076 0x1d4461a824885fb) (w 0x11ac117877305fa 0x25c425d832a845f 0x153c16a80df0b2a 0xbf6062824902de)) (q (w 0xc2e23582a70271 0x16ec4f8833f0ad9 0x210a19ac76b0686 0x37c078853d0326) (w 0x253c0d98abc81e3 0x1dd4336876b0c52 0x3c42a0853f0386 0x37c16a830b0186))) (q (q (w 0x30e17e8751045e 0x20ec078c67f0eb9 0xf2061c0c30327 0x2ec381806f0e4e) (w 0x1dcc3e087cd0696 0x190429084e307a6 0xc2414c817f0b2e 0x2ffc01784870ea2)) (q (w 0xb540618757062e 0x8fa01ec0f11076 0x1c343b3805b06ce 0xe1441b8565099e) (w 0x46408b801b01f6 0x1dcc032807d0a5a 0xa9c61a8751017a 0x4e4017816f02e2))))) (q (q (q (q (w 0x1d5c23587470666 0x3c441d82d50186 0xa7201ec03d03e6 0x3143a8824902de) (w 0x16e06187570686 0xccc3de810b05d1 0x16c01e82d50e8e 0x1ffc12c40bb8eba)) (q (w 0x18a417082390a5a 0x2d0c02182f50daa 0x22f44d488ef0482 0x6143a38333021e) (w 0xc2c16a88df0306 0x2ec29980f11076 0x2ee3ae805b007a 0x9143b581e11411))) (q (q (w 0x1a4c17a86d10cde 0x3ec07b88ef11d6 0x60c0c287470666 0x16c05d811511be) (w 0x284205dc2d50eba 0x15bc48785ad0a32 0xd0c16a8621066a 0x191c24d8720821f)) (q (w 0x6e43168a7b0012 0x43c3b9852d0646 0x1d1c199892f0306 0x35406d80c308d6) (w 0x2ec08589a90352 0xb543ae805b007a 0xde45ee85728013 0x23419187730c42)))) (q (q (q (w 0xbcc17b82f5028a 0x42c4d481a90012 0x2ec06980db01aa 0xf40a881530036) (w 0xd0c3a383330eba 0x2616a80c30eae 0x1d5c00485090ee9 0x178c5c740098186)) (q (w 0x237a01ec2a117da 0x131c02286d1182e 0x1d1c3ae866f0ed6 0x1dc416a828b0666) (w 0x16e19387750012 0x1dac02d80e911bd 0xc9c3ba875d0cde 0x1b202dc0090ee2))) (q (q (w 0x31414e8751030a 0x1dc4337876b0686 0x5dc19387750012 0x1d44309819e80db) (w 0x31402d806d02fe 0xcd202dc75d0686 0x2e6c3ba406d8c3a 0x1d5c00487710002)) (q (w 0x21e2004c19300b6 0xe4c1b6828102b6 0x16e062842d0916 0xc3c062826f1011) (w 0x23600487570886 0x154c06985950385 0x9240f5816f032e 0x31428081ef0626)))))) (q (q (q (q (q (w 0x11ac31180090686 0x64c16a805b0eea 0x253c335408d811a 0xb1c3ae40bb93ae) (w 0x1d72046c009011a 0x5bc0b881ed03e6 0x2423585010272 0x16e046805b0eea)) (q (w 0x16c18983c90491 0x95202dc009011a 0x5bc2ca8773067e 0xbfc2a8854b0af6) (w 0x241a180c50626 0x43ba84bb0116 0xb5402d87710326 0x1b6036876a811b))) (q (q (w 0x1d442bb8773169e 0x22c0008775011a 0x23602d87710326 0x16c3b88bd50655) (w 0x15dc3b9806d80da 0xb3c2c640c38326 0xf04010890a8217 0x43e02d87710012)) (q (w 0x1abc25382ed1215 0x1b0c37f810b021e 0x1d1c19987190d9e 0x14b41f1808d0012) (w 0x1dcc0da86290472 0x1dc416a80c300da 0x2fea085c19300b6 0x1dc4085843b09de)))) (q (q (q (w 0x232c3ba410b80b6 0x3fc34484e506be 0x16c3b880c50876 0x1b22087c08d0eae) (w 0x232c3ba81530472 0x1a241af82ab0036 0x1d1c2ee85e30522 0x43c0468757018a)) (q (w 0x64c16a806d0ee6 0x5be02d877101fe 0x22d441b82ed05c5 0x232c00d877502a6) (w 0xccc1af83610556 0x1d5c00480c50e8e 0x6dc3f2810f011a 0x1dcc07f816f0586))) (q (q (w 0x1dc416a80c300da 0x249411f401b80b6 0x311c23a83f50472 0xccc07f801b139a) (w 0x1dcc085810f0e8e 0x1dc416a80c300da 0x1d7200dc19300b6 0xfc401c406d8cde)) (q (w 0x131c5a689490e0a 0x1dca01cc62909d6 0x1b43b5821b0e16 0x6c0c9805b0ee2) (w 0x16c29d8770818b 0x644531410b8ee6 0x18a42cb8731157a 0x5ec37f8a78821f))))) (q (q (q (q (w 0x28fc367859906d6 0x18bc50884f1021e 0x31418e831b0216 0x6c036876b0436) (w 0x243a383330186 0x64c02d877105aa 0xcf2004c751011a 0x1e1a004c009011a)) (q (w 0xb1c0b0401b8096 0x45401082a48097 0x1cd408c405b81b6 0x30e2f181fc80db) (w 0x31622d83cd0699 0x1a4a063c283018d 0x11f2085cc3d15ea 0x2052087c4830706))) (q (q (w 0x206a0b0c88b0cfe 0x78a0b7c67f0ce6 0x9ac10a417184ee 0x13fc422419184ee) (w 0x67e07781f0832f 0x3fc34485611351 0x429341b38bbe 0x2f8c1c78278836b)) (q (w 0x316c57b41e188d6 0x280c266812883e3 0x211a094c4fb03e2 0x7f606980df168e) (w 0x21bc2be86e710cd 0xd4448e422f801a 0x8fe2f3845e8473 0x48c0928bad0325)))) (q (q (q (w 0x237a0c9c14b029e 0x2e42124c02b0052 0xfbc23842558d9a 0xf44154425988e6) (w 0x16640c1854084d7 0x9e601788da84ef 0x78a0c7c18f0179 0x6f402a8215031a)) (q (w 0xa060d888ba837b 0x7b2145c1950a9d 0x4400441bd837a 0x2f2008c019002a) (w 0x30b4405401598b2 0xc342e78a828033 0xbfc145822b0bf2 0x126c24e422b8a1e))) (q (q (w 0xa6633188708517 0xab214ec09d0021 0x6a40f6426f84de 0xa9e124845c8543) (w 0xaae1448b350641 0x37c331881b0976 0x3341698112859f 0xb3e167880e85a7)) (q (w 0xb3a16ac42d10f1 0x4ca167c80b0cda 0x6340b842e38cc6 0x234083810e82e3) (w 0x180c11182ff080a 0x1f4106410f8c02 0xd1410742fd8862 0x654189822b021e))))))) (q (q (q (q (q (q (w 0x29ec17c410f8c3e 0x20c403185990dda 0x159433580bb0216 0x334045882905e2) (w 0x12ec53e852d0f32 0x54c17e877c80c7 0x43c408806302a2 0x203c331881b0e52)) (q (w 0x193440a879f1026 0x62200cc019059e 0x153c2a683450c02 0x2ee2ca80638626) (w 0x23200cc66d0031 0x23600b800f0026 0x2343268729021d 0x12ec4bf8266821f))) (q (q (w 0x206c0878c048313 0x641678663101e 0xb408040198cda 0x64406880f005b) (w 0x2f200cc80b0cda 0xbcc05d41018352 0x6633780188177 0x70a046c08d0f55)) (q (w 0x9d405c410f81be 0x2692043c157010e 0x143c1d5805901ea 0x16ec58d8a750352) (w 0x8cc2eb40598032 0x164016880c8173 0x2d142718210805b 0x6402c802d10ae)))) (q (q (q (w 0x202a00cc66d0cde 0x6600c802d8cde 0x270a02cc1cd11bd 0x8ae17a820f8c5a) (w 0x4de25d81370385 0x9d607589ff0569 0x13e18982c1009d 0x1792160c29312b5)) (q (w 0x262148c2910872 0x94204cc0190afa 0x14cc28042cf87aa 0x1a4c37c831e85e3) (w 0xbfe06f82aa85fb 0x77c180430b8976 0x12ec61d85b50c92 0x1afc37482f8862f))) (q (q (w 0x2d0c0ec818b8316 0xb6431f84bb165a 0x77c22e4317862e 0x9b40e141df8986) (w 0xbc418b426d8976 0xc5e25d81df0616 0x6bc18f810b0df1 0x334324822103b2)) (q (w 0x7dc0fd84bb03be 0xe7c0e584f68443 0x35c3a14321869a 0x8940ec81c3035e) (w 0x77c0668221043e 0x6be18583170976 0x16d432480290601 0x62a0ecc4bb0312))))) (q (q (q (q (w 0xc0422e418b8afa 0x25ca110c4bb0386 0xce416184570602 0x62c0eb8221021a) (w 0x18fc25d8b2d1686 0x15f40ec82d90616 0x8c0eb418b835e 0x7c0fa40238056)) (q (w 0x298c0d5802308ba 0x2cb40ec82d90316 0x15f4185863f0976 0x1bc418f401f835e) (w 0x19241e7834d0dfe 0x15f425d864d0b6a 0x1d1419040238032 0xc7c37986f90e02))) (q (q (w 0x8c112893f114a 0x15f423584bb0c9a 0x8e0fb81fb0032 0xae0c480290b69) (w 0x8940e180291149 0x6bc00f80230056 0x12ec00c864d08d6 0x24c051401f81ba)) (q (w 0x72c28f84e30047 0x25cc31381031726 0x2d0c18089cb0c86 0x2cb418c864d03b2) (w 0x15f42bd863f0976 0x2e6410480290116 0x1774081402b8032 0x964239829b06d2)))) (q (q (q (w 0x1c04388879d069a 0xc7c37986f70dea 0xa401581fb03ee 0x2e64104857b0afa) (w 0x7c2c0808b086a 0x64066864d01ba 0xd7c4cb8856803f 0x21a4433822f1682)) (q (w 0x62600c857b0afa 0x7e336801f06ed 0x16b41af80f50bf5 0x6c41408955058a) (w 0x30dc441418b8c3e 0x2cb406689390456 0x28a0d5c63f0976 0x77c04b80f50756))) (q (q (w 0x62c1c384bb165a 0x37431f80190c9a 0x6ac1c3418b803e 0x143c0c541af916e) (w 0xaec61381c48317 0x198c192881a8387 0x72e0e18500838b 0x99a0ebc3251025)) (q (w 0x2d8c0d8810d0f52 0x4340e581d6821b 0x640e2861f0116 0x4341928728821b) (w 0x6bc59681df012e 0x19340e2863f0976 0xddc00c818b003e 0x190a086c08b0b02)))))) (q (q (q (q (q (w 0x8a0c5c647044a 0x6c418685810a1e 0x62c2ee8627057e 0x7c04680dd0976) (w 0x64045810d042e 0x262046c66d06ee 0x27ac15440999682 0x8dc046410d92e6)) (q (w 0x199c09941af8032 0x237c408837301b2 0xaec5788b31125e 0x193449c81a9039e) (w 0x2342be857b003e 0x140206cc1af0032 0x71600c846b1682 0x6a45898303057d))) (q (q (w 0x20420e5c2bb0626 0x12ec1a281cb0cde 0x7142c083e90412 0x7c0c481af01b2) (w 0x19b400c808d0afa 0x6ac11d8254803f 0x18fc59688b70456 0x432046c4bb0d52)) (q (w 0x3662ee85e3051e 0xafc12a8a6f041d 0x2cb40d888fd01b2 0xbc425d86a90c7e) (w 0x7c326808d0146 0x3741bb808b0032 0x36611b80188147 0xac0148301131d)))) (q (q (q (w 0xa62c08b990412 0xb3a015c0d90145 0x267404980110bd2 0x70c607866315b2) (w 0x97c00c864d0a62 0xac2dd861d003e 0x21f45d185008127 0x6404580930cc6)) (q (w 0x942049c29905c6 0x141428f80110822 0x25a401140a389c6 0x70c12680a30b2a) (w 0x16ec2ab825f181e 0x2342c084bb0056 0x6400f80930c9a 0x193404685010116))) (q (q (w 0x24c045801f0032 0x23625786d08047 0x8e3268023070d 0x8c015809905c5) (w 0x24e411d8a6e8127 0x2640e280288133 0x12ec59686a903b2 0xac32680930c7e)) (q (w 0x7c01181d30afa 0x19b401181890032 0x7e0bf803c8033 0xdea00cc0190059) (w 0x132c0084023820e 0x3c00980088053 0x224063400f802e 0x252009c77d147a))))) (q (q (q (q (w 0x7c409488d511ea 0x11e400784fb090e 0x23ac4d44017890e 0x110c30f80168057) (w 0x250a00bc50f0032 0xe4c02983d709fa 0x121c1b984530732 0x23ba016c00f069e)) (q (w 0x2da01ec8df1716 0x14e0ab8b21053a 0x108c00840938506 0x14e1418b2100a6) (w 0x26618e82450cb9 0xa8c152817905f5 0xa8c5ca82a48147 0x14e0ab8052816f))) (q (q (w 0x1e3a063c5fd0cc1 0x24e05587b50126 0xa2444e87c911d5 0x24243e140d981be) (w 0x14dc285812909ae 0x3760078443090e 0x186c07388f301e1 0x5ac5698443091a)) (q (w 0x141c00840f18886 0x14c42d08120820f 0xae45dc8010821b 0x18fc0b741218b42) (w 0x244c25880f082d7 0x203c25d881a81e3 0x5ac078867f02f3 0x5e440540f1891a)))) (q (q (q (w 0x6c40be898c82d7 0x312c42a41798512 0x95c4ae814e8313 0x22742ff81be8357) (w 0x188427185ad160a 0x4bc0a541af86e6 0x56408281231372 0x235423d412f801e)) (q (w 0x3c2438af7025e 0x8743dc891e837f 0x2bdc54381bf1496 0x4b409d41bf890e) (w 0x56407381231372 0x6fc428412d801e 0x225c25d88190962 0x18841be41c390de))) (q (q (w 0x72e2438af6838b 0x240e281351109 0xbc43d84430396 0x71625884bb10a2) (w 0x141c286848701d9 0xd3c11f88f281db 0x292c0768009090e 0x21440e18443038a)) (q (w 0x21bc12988970976 0x322076c0f10962 0x17bc3008a4b07ba 0x4bc09d85f70bfa) (w 0x414091812b01a2 0x12c40ac80ed01ce 0x12ec42884431032 0x3c44378253112e))))))))) (q (q (q (q (q (q (q (q (w 0x32607888190db6 0x326064867d0b6e 0x2a1c042807714b1 0x9fc0ac809d029e) (w 0x216082848280ef 0xf4c52585070059 0x2ac01986ac813b 0x136c26680108157)) (q (w 0x133404a80aa81a3 0x3c0df848709b6 0x39e0d587128157 0xd600787150069) (w 0x22076c07b031d 0x71c0768a87052e 0x9f407380350162 0x1f0c03b8a4b10a2))) (q (q (w 0x7cc525814b024e 0x21a03bc0ab02b2 0x20dc208878f0f6a 0xf1403b88c914be) (w 0x20e44ae85210dc2 0x2ccc17b86d505e6 0x226447782f5110a 0x225c064886f0cde)) (q (w 0x3c05588511116 0x21c0828b9c80ef 0x10c408d8507024e 0x54c3c780930f6a) (w 0x94c0f9886f00ee 0xd7203bc00f02b2 0x175c1cb82310076 0x303c2de803503ce)))) (q (q (q (w 0x9f420e873901ce 0x2c6a01ac3730c42 0x1a7c1be80a504b6 0xcc401a80110892) (w 0xd6310815903e6 0x18a445081af0cb1 0x21c4ae81928077 0xd4218807d14a6)) (q (w 0x7cc525803b0632 0x226447782f302b2 0x3c42888970cde 0x1b543708520806b) (w 0x21c18e803a810f 0x20e44458035078a 0x226447782f705ea 0x225c064886f0cde))) (q (q (w 0x141c042403590a2 0x24c218811b0892 0xdcc01a81530f1e 0x21bc03b8621013a) (w 0x1b4201ac25303e6 0x23ac01dc2f505ee 0x37c055885080ef 0x136c0084035806a)) (q (w 0x121c06e84fb0252 0xdb41c44085801e 0x7c403d83550776 0xd601a8818813b) (w 0x114c4ed81f1150d 0x110c09a88850c42 0x2264017887b090e 0xc02042c035010a))))) (q (q (q (q (w 0x117432185e309ea 0x324055c0df08b2 0x226433c88970c52 0xbdc5ac88190cde) (w 0x32433c88970342 0x214406f886f006a 0x2aa01ac819010a 0x852042c0df12a2)) (q (w 0x3c46440ab801e 0x376007851c8163 0xee2073c00f13a5 0x3c04a40ed801e) (w 0x3c60078394812b 0x1062094c00f060d 0x3c138412b801e 0x4d60078440825f))) (q (q (w 0x64209dc00f0419 0x3c0de418f801e 0x3e00781388323 0x21a01ac5b70069) (w 0x23bc59982f505ee 0x6b409f81dc810f 0x3b613980ec8273 0x19407a894b0ab5)) (q (w 0x21c08c889d078a 0x252a043c0df100e 0x8e42ad8a5303ca 0x1df403e82830862) (w 0x202c043815102a6 0x123430d80c9005e 0x2074006881302c2 0x21e01a816f0cfe)))) (q (q (q (w 0x240ff88f51065 0x23cc4ed81f103ca 0x19fc246861b0886 0x36401d4119806a) (w 0x36659980df11de 0x10c400980a90739 0x54c3be807d0506 0x204440380d902a2)) (q (w 0x123404381191016 0x2074006881302c2 0x4e01a816f0cfe 0x19fc30d81c91359) (w 0xbdc2998084810f 0x2042042c16f0342 0x202c06f808516b2 0x19fc0648013010e))) (q (q (w 0xd433f85b3006a 0x2dea009c0350cd2 0x11a201ac0ff0512 0x10b428140858bd2) (w 0x2a61468a42810f 0xeec04981531169 0x46a049c01310c2 0x54c3c78431025a)) (q (w 0x7cc04980d1116a 0x1732064c01310c2 0x10c405989cf0466 0x3240a9878f0f6a) (w 0x22640748093116a 0x7cc00988610cde 0x206433c8159005e 0x3fc5cd885115aa)))))) (q (q (q (q (q (w 0x24e442801310c2 0x24c059c68310dd 0x54c56440939032 0x5144e780e68193) (w 0x2f5444c40d98862 0x2cc00988610cde 0x2842049c8190126 0x139419b40b3859a)) (q (w 0xa2407f894900b6 0x22073c4eb1236 0x243203dc07b00ea 0x2152009c0930026) (w 0x13ac3c541198b36 0x71a096c0ff0237 0x204a09fc0bd139e 0x4b440e4161825a))) (q (q (w 0x19a433f880f1026 0x19f40098093001a 0xbc43f40138126 0x64e01f80088127) (w 0x21d20d0c0e915bd 0xbec36382010376 0x75407b86e50d16 0x6ae10f80cd05d6)) (q (w 0x33436882e10055 0x47c47586b08057 0xc6c17284e7117a 0x9c06686311166) (w 0xa2415180d5125e 0x221a08fc175004f 0xe3c2c0417588c2 0x15a0d6c013002e)))) (q (q (q (w 0x92c59a86d104aa 0x1a0c40640578512 0x2365b3808c835f 0x216a0decb790545) (w 0x4320dfc889002e 0x5c431410d8c1a 0xea445341c39136 0x1720e2c71f141a)) (q (w 0xc6c45985970932 0x4220e3c8950496 0x21aa084c7690e5a 0x1eb20e4c587169a) (w 0x1cec12541cb8506 0x5c40641cf912a 0x5c43941d3903a 0x160c16e41d790ae))) (q (q (w 0xa820ecca3111f6 0xb5c43a8177031e 0xa2401e82a311be 0x77e17a8026831f) (w 0x224a0f3c28916dd 0x21020f8c85d002e 0x21c20fac823002e 0xbac47741f79862)) (q (w 0x7ee14480ff11be 0x6f20ffcc1d1035 0x8a20dec2f7082e 0x80600981b1181a) (w 0x836477821f11bd 0xa2107c52d04ed 0x1c7416e402989b2 0x1b2c28c816908ba))))) (q (q (q (q (w 0xb9c12480db0d8e 0x24e40268ab70376 0xc6c01384e71462 0x1340d541699166) (w 0x237c47787c9016e 0x6bc42b41bb8512 0x85e26e884e842b 0x216210ec68310e5)) (q (w 0x2f210fc87f002e 0xf64443422180fa 0x6ec0b4803c8453 0x6ac0c283a482d3) (w 0x5dc528816902da 0x5b614488df11de 0x34c26e884f00fd 0x202a0ddc22902da))) (q (q (w 0x6ee0dd822b8cf2 0x143428389090021 0x138c04c816901a6 0x218c42983d3090e) (w 0x24e20ddc2290376 0xdcc07a84e30ae2 0x218c1758099063a 0x5b4457896702d2)) (q (w 0x14a04cc0df0512 0x2640dd405380fa 0x1a0c43440998452 0x235c0d341699026) (w 0x219a0b6c16907a6 0x6ac07088110d06 0x259c08682eb01f6 0xa240b68539115e)))) (q (q (q (w 0x50c43840e182d2 0x26410a80e1021b 0x16c3d040999476 0x3d414889a916d2) (w 0x138c1e98483109a 0x18842f284330cae 0x21740f8828906e6 0x80c2c385891102)) (q (w 0x26600980990b16 0x27447680ed0021 0x38649b88d7090e 0x26a40d489f500d1) (w 0x141c016801080d3 0x14a016c3d30a1a 0x33404c4143926e 0x231c27180368133))) (q (q (w 0x7dc09980ff0a52 0x4c23581750342 0x1cd413f822082db 0x19c449781f702ee) (w 0x2adc4d78117006a 0x3544d481a90482 0x2b7c07f8b5101b6 0x5b444d80f302e6)) (q (w 0x4c04c81e11036 0x37c10b884a8133 0x3ce443820d01a6 0x83406f802d0455) (w 0x214a0b9c09901e6 0x5cc10680df005a 0x1fa04cc09901e6 0x264079c17517c6))))))) (q (q (q (q (q (q (w 0x5b450a41738026 0x26604c817310c6 0x2d6a0b6c17714a1 0x1a426288b302c6) (w 0xf4c46b80f509c6 0x1a65f4828908a6 0x3dc4598a9d1305 0x2124175816301ea)) (q (w 0x1294151816d10ee 0xdcc31087bd11be 0x1a414484f517d2 0x58c06f822a82c7) (w 0x1a604c83d900d2 0x121c3078149189d 0x87a0a4c44308a6 0x259c3de817714a2))) (q (q (w 0x1a40a4885501be 0x5c235809907b2 0x85c11540698026 0x1a410680d301be) (w 0x1834607812080d3 0x5f4254887c8243 0x214c06f89670f7a 0x70c447883d005a)) (q (w 0x1a4443801308d6 0x4c07980698132 0x13d45e6803081e7 0xa2408180ff1292) (w 0x218c04c84eb1236 0x242a018c0f300d2 0x16607f89a900b2 0xbcc20d81450021)))) (q (q (q (w 0x354123800509a6 0xc6c463805901a6 0xa245a88be909ea 0x218c0fb848f111e) (w 0x26401881330026 0x1651d806901e6 0x23bc01e80b703b1 0x9a018c0cd0512)) (q (w 0x61401881e7053e 0x14b404084cf0306 0xa2408e80cd0aee 0x37c0c740278026) (w 0x4c31182d11016 0xa2408e80e10cf2 0x19e440a4031800a 0x4c00b86ab0062))) (q (q (w 0xf60a1877c8063 0x4c14a803100fd 0x315c20f87928063 0xa458780950a1a) (w 0x2d1c19d80d30996 0x219410f848711ae 0x1f1458a80f50402 0x4c1c7857b15aa)) (q (w 0xa60028031035a 0x22bc37282d90145 0x13d442a81d501be 0xa245618ad50402) (w 0x4c2e280190af6 0xa600280310052 0x37c061815f1319 0x42c06080c48063))))) (q (q (q (q (w 0x1af436186870e0e 0x219a018c0df0062 0xa433b406983fa 0x1fe13c88468053) (w 0x5c439850910a9 0xbc013887c8133 0x214c2358005111e 0x223c0fd40278052)) (q (w 0x9c43180e90052 0x294c00440a38052 0x218c5d280a28183 0x9e0028029004e) (w 0x2f4032807d00d9 0x2dc0bb89390352 0x37c1448967023a 0x7cc4478027000a))) (q (q (w 0x5e2036c0291036 0x9c036883d111e 0xa40868029000a 0x302002c029142a) (w 0x9e0ae828504f6 0xa6440802d10b9 0x23447580431351 0x23bc01d8b670056)) (q (w 0x1f240e2832e80db 0x81c3b3806d0006 0x10bc5b3803b0d9a 0x18a402f88ef0512) (w 0x33422780290147 0x43c42640b7800a 0x156405140c18b0a 0x2dc060842f019a)))) (q (q (q (w 0x141c0a540a3800a 0x3c0298123020a 0x121c4f9809d0f12 0x1f406c8052801f) (w 0x14ac007880d0f06 0x45c0a881c50bca 0xc644d481a90086 0x13407d80c90ece)) (q (w 0x1b3410386d1007e 0xa2406a80290056 0x18a402f81df008a 0x28c06980df01b6) (w 0x7142f2400f800a 0x26a40d485730a56 0x18841b980fb0ece 0xac36682070da2))) (q (q (w 0x3c060884b108a 0xa2402281df00be 0x36c06f80050c52 0x1b8a007c0a301aa) (w 0xa627585a702ca 0xc2007c1a1001d 0x21540c4826d054e 0x1431f8017005a)) (q (w 0x2fc07d801311be 0x334477820d0332 0x3c14481f1037e 0xb442a40318026) (w 0xaa01fc013002e 0x2fa015c255009a 0x6fc01880df007e 0x15a018c013001e)))))) (q (q (q (q (q (w 0x2f7c08b851914da 0x26a41208ab7135e 0x2d4407f80db01aa 0xc41448adf157e) (w 0x2152007c005001e 0x1ec05e40318032 0x204038808c807f 0x3342bb852d0f92)) (q (w 0x4c0228289023a 0x9e2188026809b 0x6e408801b0f0e 0x1f413d8431027d) (w 0xbc405878103e6 0x54c2ac804d0036 0x1a64169817702a2 0x79c34886d111be))) (q (q (w 0xa2408e80cd0aae 0x1d1a026c1df008a 0x138c57b89b911b2 0x121c0ac84b105e6) (w 0x29b453084c50182 0x18fc026885d102a 0x1f2418a8a42809b 0x5c04985770a5a)) (q (w 0x2d9c0cc80f7017e 0x33414488ef041a 0x1c6009804d03e2 0x2dac53d84b50e65) (w 0xc5404081e700ae 0x24c58b852d04ee 0x35405f8017168e 0x155c03880d301b6)))) (q (q (q (w 0x1340f880cd0512 0xbfa038c44f0026 0x1c400c88550312 0x14009863f009a) (w 0x1c14073404d801e 0x145431481c909d6 0x81414682fc80e3 0x137c45a40818b16)) (q (w 0x15c2748519097a 0x2d4455f80810486 0xa2402d84e50366 0x3fc4d481b70372) (w 0x12f4614408180e2 0x2dac44880c88127 0x24c0d2409d81b6 0x132049c837013a))) (q (q (w 0x3e002800f0102 0x18a4026c05f00d9 0x19c4432406d837a 0x4aa040c09910ae) (w 0xdcc27f8099884a 0x21cc43284f90916 0x74c040844f0032 0xb9c026409d837e)) (q (w 0x1406681bd0c52 0x136009800f013a 0x53c09180a5007d 0xfe4508403f8296) (w 0x2d241f680ad07ee 0x55413281c50556 0x59c35c86d90bca 0xc01080250ede))))) (q (q (q (q (w 0x1b543688691040e 0x17c03687c90dae 0x33414488ef11be 0x2745b381bd0c52) (w 0x3c002804d0026 0x215c01688468007 0x65c04c402190d2 0x142427c83730916)) (q (w 0x7e411a8010804b 0x123c123841b010a 0x94010402d89a6 0x37c007821502d2) (w 0x19400a40038006 0x219c3e4808d11d6 0xa24407806103e6 0x237c0bb8b670da2))) (q (q (w 0x142428940158026 0xa2408e80148043 0x3340de864d0042 0x26a403d8100802b) (w 0x7cc01f80f5020a 0x138c05382d5101e 0x28440a881550632 0x16bc35c82d300ba)) (q (w 0x12c425b84bf07ce 0x2cec36a86d102ee 0xa2408e88df0556 0x33400a8b67037a) (w 0x8740e94015842a 0x4c10a8015002e 0x9604081d2802b 0x83c16481c703cd)))) (q (q (q (w 0x84413807f00d2 0x5406f8025042a 0x1400980030aae 0x56c0164003801e) (w 0x165c1b18144802b 0x1845d388670022 0xdc1e2864d10d2 0x6a4021811702a2)) (q (w 0x26a41708a3f09c6 0xc6c18e85271432 0x2afc5a880ff008a 0x37c069801308d6) (w 0x552010cadf01b6 0x1aec0418265015a 0x1cf439f86a10dbe 0x73c1e883eb0982))) (q (q (w 0x33c01a802b0c8a 0x45c24d85db08ea 0x12402b8b3700a2 0x26a41208ab70086) (w 0x2afc5a880ff0042 0x37c06d80d50512 0xc007800515be 0xc6c02d80a88043)) (q (w 0x3fc0d98b33008a 0x18a41448abf16a2 0x6f401a88ee804b 0x13041cf81ce8057) (w 0x2dac379873f063e 0xa2c01580df070a 0x26a40dc81b700ae 0x2d4407f81b300b6)))))))) (q (q (q (q (q (q (w 0x840128289157e 0x86400780050006 0x3f41b44003801e 0x13bc21d8be708de) (w 0x14240d7400f8752 0x9660b803a8043 0xae04681cd02f9 0x22dc02f896703d2)) (q (w 0x144c06f8ac1037a 0x1400180210c52 0x2fa401589668043 0xb606f81bd116e) (w 0x13d4174807717d5 0x77c01240378512 0x6c4338b0f023e 0x2fa43148b03006e))) (q (q (w 0x15f443b4025808a 0x4c01780251816 0x2c0c01588de804b 0x13d40228be90c52) (w 0xb4423402b8512 0xaa016c5c510d6 0x77c06086d1182e 0x17145f48045005a)) (q (w 0x140108003004a 0x2c34017882a8043 0xc6c088402b8026 0x2d4402c8be9008a) (w 0x4a015c1e90056 0x84015846b036a 0x3a015c0050006 0x1c1408482cd0e1e)))) (q (q (q (w 0x2d3427580710052 0x211a007c629098e 0x16406f800f004a 0x8401587f10392) (w 0x74a007c003000a 0x86009800f0d06 0x15f414483e5006d 0x7c4017821f02fe)) (q (w 0x2152012c01303ea 0x4c0128019075a 0x14009802103ae 0xd2010c00f0006) (w 0xc2416f802585ee 0xc4247817f0afa 0x21fa014c0130002 0xc4014802f010e))) (q (q (w 0x3c01080130002 0x7a014c0050006 0x15f40bf892115ce 0x1a34130401f8026) (w 0x14012801e8057 0x113c010800f0006 0x1a342098130803f 0x26dc06a80931776)) (q (w 0x6c0378b0f02a6 0xbc00f88671056 0xa40108003000a 0x205433788928007) (w 0x462001c00f0006 0xa400180130032 0xb04001c00f0042 0x67a007c0ab000b))))) (q (q (q (q (w 0xe2009c003058e 0x6e07f80cd0236 0x242c16180d30af1 0x78c0f680650352) (w 0x3fc0ca831303e6 0x2c1a00fc003058e 0x10f44e5883f04b2 0x3fc066870f0d1a)) (q (w 0x961e582128043 0xa628a81c90035 0xb6487826b1579 0x32c1ba80ed01a1) (w 0x18a01ac0030886 0xde001831315da 0x240201cc0bb129d 0xe44e1403b8af6))) (q (q (w 0x1194300804e8073 0x17e401b403f8006 0x6542d089870622 0x3c00840378006) (w 0x3e54a82b90b7e 0x15400181eb04dd 0xb1c0f981ed03c6 0x29ca021c003032a)) (q (w 0x23ac069801d007e 0x9c3c08ba1161e 0x5640f5802f11ce 0x15ec522401d8006) (w 0xae4225884b0a56 0x2c3c06981410122 0x743c0819b033a 0x1c6c3868367004e)))) (q (q (q (w 0xc4c07181d10da6 0x7ac3148043109a 0x2154422837502b2 0x76001802f0032) (w 0x740a980270f01 0x214c25e84b506ea 0x12c401788451016 0xbc40586790006)) (q (w 0x14942738024803b 0x9a012c0e30a42 0x54c3c0803f86ea 0x243c4a78225004a) (w 0x6442a85330c52 0x6c00e8003005e 0x202c33c88530a4e 0xbc00c8855109a))) (q (q (w 0xd5c23280b08037 0x7cc0f581590662 0xc0ca881b058e 0x6c25d801d806e) (w 0x18a401c4037819a 0x65401b801d0006 0x7600180cd0036 0x23ac553872d1245)) (q (w 0xde0e88ba1161e 0xdc01cc0270f21 0x223c25c84b30e56 0x9c39a40378976) (w 0x4cc1ba80370087 0x12ec017851502d6 0x11fc08940378006 0x51a022c72b01c6)))))) (q (q (w 0x16b418c825d015e 0x11428c80b50cb6 0x27c3be8a3d025e 0x7940048129161e) (w 0xb2c1ba819b01a6 0x20340f782af0562 0x189c31a8679102a 0x1684188864b018e)) (w 0x12c425984b9006e 0x33400d8b4f0626 0x1bc003003a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,53),(2,9076897086833690337467),(3,2474706541639984282934696663859250),(4,9798992004),(5,139649050722388),(6,2040039),(7,609140252326830798257750917292),(8,14631420108),(9,117110941712424),(10,15101239444),(11,17114521721),(12,17114497145),(13,1031390841631572034),(14,1031394141777174568),(15,125907034103848),(16,1787976883573407748),(17,9076798001593970188423),(18,2576168109980266146841509040062496),(19,12953206929),(20,69827377766487),(21,2150098843603495085123523357753348),(22,38388006909175855663398956),(23,1876181),(24,116556689252436),(25,118761216065669),(26,118761685950596),(27,9150616454701714776157),(28,1135013218768355344),(29,544992182982221860),(30,1139528916109950992),(31,118210453184564),(32,32039928803547739469381652),(33,9298028288150367641633),(35,32040260898990309553471508),(37,76170222711448091618607144),(41,14630920232),(46,2576175536713659888931101622157374),(49,71335072812815776356147252),(58,9195020328),(61,9799016488),(62,9731907624),(67,17114603733),(69,66527433515093),(74,119861197504711),(75,3910988990995329368068),(77,9408839364679943987252),(80,1842018981268070406),(85,12483674284),(88,12953575596),(89,2576175535504660282335779562733614),(92,9298230995219213844621),(95,14362329174),(99,1139540462862303411),(100,53327790481415),(102,67),(110,12685000756),(114,10000425012),(117,10000310324),(119,14295408692),(120,140199611998260),(124,118760544960657),(131,122609976590540),(141,572013784035155990),(144,1139537714687434940),(150,69825901371479),(153,138552828133500),(154,120959232516244),(155,604183958513105492052617633812),(156,4685941425711475925000),(157,9408776314285026508852),(166,3910989000341916581895),(176,1035933475935101015),(181,1135030265628328029),(183,2039932),(184,828757448319205416),(195,1842018981268160520),(196,9372081013107238641757),(197,68727664771117),(198,95118829191208),(200,56221839806623085169639464),(201,9798975495),(202,125905154768936),(206,125905155432500),(209,1026915284114505769),(224,127004801294376),(229,7674710306065709334568),(232,2751725575),(235,1008875593884500054),(241,828759099466383400),(245,12953559092),(246,828759099600830504),(247,136352328261673),(249,12953460776),(251,1008874494372872279),(255,963875881696043092),(260,53332153114692),(264,140203236507735),(265,32946918338680239438708780),(269,572023680042459177),(273,12013690932),(275,869295894293446696),(278,140203235270695),(281,138554371768461),(286,959370085729984564),(294,8781713155606768705588),(295,990895282853142580),(297,2072696),(308,106114751782952),(313,118761685901447),(314,73752592410659409078820916),(329,12550823988),(330,16979533911),(333,67076048461901),(342,846777896022474804),(344,9002857885867223187508),(345,9002839868169239298100),(346,9002857882567748780084),(347,101166680678452),(355,106115287646248),(362,123709823836320),(365,846764700742025268),(374,32039855012066195602448405),(375,262472306053458114634320543810),(386,139100906020916),(391,16443416628),(392,16980090932),(393,16443547700),(404,1842190506357235744),(406,846777894210412596),(419,9002839868169843277876),(427,1022420481855488052),(434,1117016417009041600),(442,14429610036),(443,17114595424),(447,563003285440143392),(448,118211795263540),(453,56631627472937),(455,139102516093015),(464,8523726907),(471,15053020595190753755202),(495,1112492474402766900),(500,8322211925),(510,1098981675520647220),(514,125909249073204),(528,4686035995257410584622),(549,134155788370125),(580,127008962355252),(594,2751627271),(626,53332421566486),(633,1013431976446238880),(640,1026874047126208553),(649,15101231188),(660,1040401339219894294),(669,127002116743255),(703,46731995824133),(710,722988418740655753939327975428),(718,8275532635339926829490472726577196),(731,16644841592),(732,4685950410921437724716),(829,1116971880478941217),(838,1787965337157812228),(851,572024229395554366),(859,7674710322558450933892),(863,3252517),(872,1783483730447679532),(877,136352394887288),(893,2089056),(901,127002116546622),(909,14610298737421724516418),(918,119688342092277903713206338),(972,68726255427661),(991,123314344747336099095494722),(1026,56631627194409),(1044,563003286044188704),(1050,46730720731144),(1051,563003284902903825),(1071,540389003854550648213962006995134970904580),(1104,69827377741886),(1109,436895898266763281),(1114,5838733332),(1132,122060287959175),(1133,8486529217774857560160),(1141,218257487486980),(1145,1108004270019068039),(1149,69825498669118),(1159,69827377725500),(1160,136903425769556),(1169,436900846203306001),(1179,16980336855),(1181,130300517498972),(1187,16711942240),(1191,69827377856604),(1195,103912238432348),(1206,139103053660352),(1227,5839167558),(1249,563017030140862524),(1250,139654687866976),(1269,563017029335531597),(1278,463922444504784918),(1280,6308945958),(1284,69827377872958),(1289,936844940499099788),(1293,140202699489472),(1296,34088216174613),(1304,507923),(1305,572010485097603104),(1310,1318928),(1319,16980377696),(1321,936845490254913669),(1341,68726054076475),(1342,55531511914501),(1395,468429892825489444),(1401,15101255815),(1417,1099008066954502340),(1430,16912310364),(1437,2535563671855448907461402672087084),(1447,69825498636373),(1457,544992182982221832),(1471,52232909922372),(1474,572025877991931983),(1523,69825095983126),(1527,53332152754193),(1538,1035953271506673769),(1543,127008962699471),(1553,2147663877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xbc00c85150d09 0xebc20a8038808b 0x74427680410142 0x10c51985210a4a) (w 0x6c596813306ea 0xbc00e8037008a 0x288201cc003019a 0xf3c4f5845d0bc6)) (q (w 0x9447d86a70426 0x270c0c5894f0b72 0x14cc59680390c52 0xc01b80cd0036) (w 0x24011896c804b 0xf7c0ce8603018e 0x10406982ad0562 0x148429284e309da))) (q (q (w 0xc1ba88150626 0xec12f86b68047 0x18c4098177033a 0xdd42d081210862) (w 0x8c0a9877d0006 0x2d3c40681ef0622 0xdc00e80cd0036 0x19e400180250b42)) (q (w 0x19e40c4401d804a 0x34c09b4023805e 0x65416382ad06ae 0x62a012c0030626) (w 0x2841d7859d0942 0x7441bf83eb0082 0xfa01bc8290a4a 0xd1407c40398006)))) (q (q (q (w 0x21944cb820906be 0x54c3c98039092a 0x14cc44d8025006e 0x224c01181eb0a2a) (w 0x19e4001802f0032 0x33400d801d103a 0x2200dc02f0032 0xc0f583fd065a)) (q (w 0x7cc0f681e300aa 0xc1898195058e 0xc49d8062803b 0xc0ab813a8047) (w 0xde00e8818804b 0x214425d8253112d 0xca41d74039805e 0x9c3c788370e5a))) (q (q (w 0x13ac276886106ea 0xc44585211466 0xec013867a8077 0xdc5a7886106ea) (w 0x214444b88190072 0x206436d8003005e 0x206433c80cd0036 0x9cc083401b8036)) (q (w 0x112c202800911b2 0x6a01bc0030626 0xbc405403982de 0x3ac4ab82b48077) (w 0x17fc4798009033a 0xc4c1ba80370c02 0x207425d80030c52 0xec30d848d0cd2))))) (q (q (q (q (w 0x19a440e40378cfe 0xdc406812d0077 0x6c33f800d1026 0x1e4004401b8072) (w 0xc159403780e6 0xfe00182b68073 0xab2020c0030561 0xc16d40438006)) (q (w 0x12600180ee808b 0xbe2026c0030445 0xc187404f8006 0x156001831280a3) (w 0xc1202bc0030525 0xc06e40598006 0x17e001834680b7 0x7aa030c00306e9))) (q (q (w 0xc28040638006 0x1a6001838080cb 0x16e2036c00301e1 0xc2c640718006) (w 0x1de001824c80e7 0x8f203cc0030841 0xc244407f8006 0x20e00180e48103)) (q (w 0x3aa042c0030135 0xc0a6408d8006 0x24e00182c68123 0x63204cc003049d) (w 0xc025409b8006 0x27600181708097 0x9d204fc0030321 0x16fc05540038006)))) (q (q (q (w 0x1de04080770143 0xb2051c01b149d 0x12dc02e831b00e2 0x98c0bb8023097e) (w 0x1bc5b181db0272 0x18c03080270f0a 0x15ec43580cd0a66 0x18a4407801d0362)) (q (w 0x21cc23580a310e2 0x6c01788470032 0x86c00f880e803b 0x64439801d10ae) (w 0x4200ec02f0036 0x18d4002864b07b6 0x1884589807700b2 0x21c442b85a1181e))) (q (q (w 0x6c423805507d2 0x3a002c531005e 0x303c040853100aa 0x6c00e88690c42) (w 0xc0c98020801f 0x12c4143857f0132 0x1c38d801f00c6 0x203c0ac831d00f2)) (q (w 0x2e14385829b17ce 0x3c42b80ff086a 0x7443480050c52 0x154299801910e6) (w 0x21ac0178847019a 0x6c4a340038036 0xe00d800310de 0x22002c94710dd)))))) (q (q (q (q (q (w 0x2540194007811a 0xb5427980090992 0x13fc216848b15e6 0xc007c15b00c2) (w 0x28242c3805c8037 0xbc33e8364803b 0xe001801b0d06 0x12fc25b82ef0165)) (q (w 0x7e07b88348037 0x21ba011c03110a1 0x64432402d83ae 0x121c01a402f90c2) (w 0x2034405803180d2 0xc601888468067 0x1df201ac4ed1245 0x1ac42f405380a6))) (q (q (w 0x1efc38d818700ce 0x24dc0298153006a 0x12ec0b584b90966 0xd640a880f089e) (w 0x54c20881cb0ef9 0x15640785210a3e 0x1c439680910d19 0x18a448787990316)) (q (w 0x324346405994fa 0x14c455872d11d6 0x35c02c881b126e 0x1544088a7d008e) (w 0x203c030807b006a 0x28c2023c003102a 0x243c0c5805900e2 0xf440d40538c52)))) (q (q (q (w 0x154023815300a6 0x184408807b006a 0x1940018815101e 0xc01980cd101e) (w 0x2c41984033901a 0x9a401ac06302b2 0x26c02080570156 0x24c024801300c6)) (q (w 0x24c113401380a2 0xfc04f8008807b 0x18401a820b0136 0xcc004c1f30126) (w 0xc40018065007f 0x1d40e0803c8063 0x62c03888a0807b 0x18a425d89c300a6))) (q (q (w 0x20c0034041819a 0x11e0018064800f 0x6e59d88050035 0x109c04780a10bad) (w 0x49409382330022 0x18c09a813d0282 0x60401540118006 0x45415e81db03ba)) (q (w 0x7c00880d3094a 0x219c013878500de 0x21a4001886b104e 0xc7400d83e70716) (w 0x12c425b801d0636 0x21c40ac87990afa 0xc433882710d6 0x1ba453d804e8037))))) (q (q (q (q (w 0x127c5bf88eb0a6a 0x1c4450805d012e 0x243c53e86430316 0x18400d87990c52) (w 0x219c413886b10e2 0xcc33c8003008e 0x4a00dc031007e 0xcc00d885700ca)) (q (w 0x19e4099401d8006 0x216400e88450082 0xcc00d885710ba 0x194004401b8006) (w 0xcc00d886110de 0x19fc01940098006 0x11ac0ff40098012 0x2440c802907d2))) (q (q (w 0x20641c7881a8037 0x7e02f81a2803b 0x6c004800d02c1 0x19e40258896801b) (w 0x221a00dc00908d6 0x2212015c8970436 0x3fc015838f0236 0x6c27580ff0a52)) (q (w 0x2200dc009001a 0x4ca00dc01b0052 0xfa4428846b052a 0x10a00dc01b0012) (w 0x18c00380350136 0x7cc01e80078126 0x24014801a8057 0x21ba006c00d0cfe)))) (q (q (q (w 0x21c400481f70ce6 0x34407401b801a 0x62a009c0130053 0x1b4438d817b15ce) (w 0x308c01040318afa 0x2e2010c0ff03a2 0x440a0841d0b7a 0x12403c84b1026a)) (q (w 0x544001863f00c6 0xc7427880310042 0x14ec38585290742 0xa4314886b104e) (w 0x219c07f801b17ce 0x34004821b10d2 0x3443780130006 0xaa008c0290cfe))) (q (q (w 0x22c01488db0afa 0x24008884710ce 0x340028003001a 0x260248014800b) (w 0x1a0c406800f0009 0x24002400d800a 0x3400280010a26 0xe2000c0050b6e)) (q (w 0x2006c003003e 0x27f2000c0050cfa 0x8b423a400589d2 0x3fc10884e31402) (w 0xd403a809c8023 0x1e0f98093000e 0x1ca009c001103a 0x308c38d82ed0d7e))))))) (q (q (q (q (w 0x54c41b8005116a 0x92002c52d01fe 0x143be807d0862 0x444098c0509ca) (w 0xc40a881101fe 0x8c00980cd003a 0x5c05f866f0002 0x2062002c0010026)) (q (w 0x4c00280118cde 0x42002c0130df6 0x4c002844f0032 0x1600380010076) (w 0x294c01b804d0019 0xdc0124007804a 0x1fc013400d8862 0x2fbc3c9881d00c6))) (q (q (w 0xc002800100ca 0x21ca005c0010016 0x26000800b0012 0x28f40368431000d) (w 0x188c02881ef0efa 0x2fbc33780050092 0x24001800500ca 0x42003c00906ee)) (q (w 0x1e00380090cd2 0x1e00380870011 0x400389110045 0x262358064800f) (w 0xc00080650059 0x113c003400b800a 0x15f4045800a8023 0x4003889910fe)))) (q (q (q (w 0xbc0078003000a 0x226443f857d0116 0xc00280070002 0xf8404c400f8022) (w 0x6440c4013808a 0x16a007c011001e 0x55c04480131426 0x240024013801a)) (q (w 0x3c00089c50006 0x24334800e8013 0x565f780048013 0x340098a1b0109) (w 0x543be8a3d0862 0x24406880f103a 0x19f400740098002 0x6443d40098012))) (q (w 0x4001801110fe 0x22c341800a8007 0x19fc00188990afa 0x1400380090002) (w 0x90cde 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h15 h27 h28 h32 h44 h58 h59 h64 h76 h78 h79 h91 h100 h116 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4047,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1050 21),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4148,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u120 Z1226 120),Z2221,(R u128 Z3309 128)⟩,⟨(R u27 Z528 27),(R u78 Z1529 78),(R u79 Z2417 79),Z3633⟩,⟨Z899,(R u100 Z1845 100),(R Z2671 u36 36),Z3907⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),Z2046,(R u121 Z3039 121)⟩,⟨(R u79 Z344 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3376⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1582 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨Z931,(R u37 Z1874 37),(R u120 Z2790 120),Z3989⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4101,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),Z2086,Z3178⟩,⟨(R u1 Z421 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2351 u14 14),Z3493⟩,⟨(R u78 Z723 78),(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178),Z3750⟩,⟨Z972,(R u101 Z1901 101),(R u120 Z2840 120),Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,Z2165,(R u128 Z3291 128)⟩,⟨Z479,(R u21 Z1461 21),Z2376,Z3550⟩,⟨(R u78 Z817 78),Z1782,Z2610,Z3816⟩,⟨Z1016,(R u101 Z1940 101),(R u57 Z2927 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4066 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R u121 Z2975 121)⟩,⟨⟨(R u78 Z288 78),Z4153,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 (R u27 Z1239 27) 57),Z2252,Z3318⟩,⟨(R (R Z562 u76 76) u91 91),Z1537,(R u79 Z2424 79),Z3641⟩,⟨Z906,(R u100 Z1853 100),(R u37 (R u21 Z2719 21) 37),Z3911⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R u100 Z2050 100),(R u57 Z3106 57)⟩,⟨(R Z374 u136 136),Z1317,(R u101 Z2310 101),Z3412⟩,⟨(R u78 Z651 78),(R u79 Z1599 79),Z2483,Z3692⟩,⟨Z936,(R u37 Z1879 37),Z2798,Z3995⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1433,(R u78 Z2359 78),Z3501⟩,⟨(R u79 Z772 79),Z1732,Z2586,Z3757⟩,⟨Z989,(R u37 Z1907 37),Z2851,Z4013⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4134,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1213,Z2169,(R u128 (R u120 Z3295 120) 128)⟩,⟨Z495,(R u85 Z1478 85),Z2387,Z3601⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1788 u36 36),(R (R Z2618 u59 59) u179 179),Z3821⟩,⟨Z1026,(R u37 Z1959 37),(R u121 Z2931 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4071 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),Z2011,(R u121 Z2979 121)⟩,⟨⟨(R Z296 u69 69),Z4159,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1251 27) 57),(R u100 Z2263 100),Z3323⟩,⟨(R u12 Z576 12),(R u78 Z1542 78),(R u79 Z2428 79),Z3647⟩,⟨Z922,(R u100 Z1862 100),(R u101 (R u85 Z2745 85) 101),Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u120 (R u100 Z2056 100) 120),(R u57 Z3118 57)⟩,⟨Z401,Z1337,Z2329,Z3445⟩,⟨(R u78 Z713 78),Z1653,(R u121 Z2516 121),Z3699⟩,⟨(R u27 Z945 27),(R u101 Z1889 101),Z2824,Z3999⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4121,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),Z2122,Z3226⟩,⟨Z455,(R (R Z1443 u76 76) u91 91),Z2366,Z3521⟩,⟨Z777,(R u100 Z1750 100),(R Z2591 u116 116),Z3774⟩,⟨Z995,(R u37 Z1913 37),(R u120 Z2888 120),Z4017⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4139,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u120 Z1218 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3300 128)⟩,⟨Z505,Z1496,Z2399,Z3606⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),(R Z2643 u116 116),Z3854⟩,⟨(R Z1039 u116 116),(R u37 Z1970 37),(R u121 Z2935 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4076 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),(R (R Z2034 u36 36) u56 56),(R u121 Z3027 121)⟩,⟨⟨Z332,Z4166,Z332,Z332⟩,(R Z1282 u91 91),(R u37 Z2278 37),Z3351⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1553,Z2439,Z3663⟩,⟨Z926,(R (R u100 Z1868 100) u116 116),Z2771,Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4097,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u57 Z2074 57),(R u121 Z3144 121)⟩,⟨Z405,(R u27 Z1353 27),Z2340,Z3473⟩,⟨(R u78 Z718 78),(R u37 (R u1 Z1677 1) 37),Z2551,Z3706⟩,⟨(R u27 Z956 27),(R u101 Z1894 101),(R Z2830 u56 56),Z4003⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z469,(R u21 Z1449 21),Z2372,Z3545⟩,⟨(R u79 (R u78 Z806 78) 79),Z1756,Z2600,Z3800⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1934 101),(R u57 Z2923 57),Z4023⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4143,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1222,Z2217,(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u12 Z516 12),(R (R Z1521 u14 14) u32 32),Z2409,Z3611⟩,⟨Z894,Z1808,Z2651,Z3900⟩,⟨(R u21 Z1045 21),(R u37 Z1974 37),(R u121 Z2939 121),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1052 21),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4149,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u120 Z1227 120),Z2222,(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u27 Z532 27),(R u78 Z1532 78),(R u79 Z2418 79),Z3635⟩,⟨Z901,(R u100 Z1846 100),Z2700,Z3908⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1084 21),(R u120 Z2047 120),Z3052⟩,⟨(R u79 Z346 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3382⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1587 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨Z932,(R u37 Z1875 37),(R u120 Z2791 120),Z3990⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1141 21),(R u121 Z2093 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z429 u137 137),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2353 u14 14),Z3495⟩,⟨(R u79 Z755 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178),Z3752⟩,⟨Z981,(R u101 (R Z1904 u69 69) 101),(R u120 Z2842 120),Z4008⟩⟩,⟨⟨⟨Z139,Z4131,Z139,Z139⟩,Z1194,Z2166,(R u128 (R u120 Z3292 120) 128)⟩,⟨(R Z484 u14 14),(R u21 Z1462 21),Z2382,Z3551⟩,⟨(R u78 Z819 78),Z1783,Z2613,Z3817⟩,⟨Z1017,(R u101 Z1941 101),(R u57 Z2928 57),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4068 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u101 Z1999 101),(R u121 Z2976 121)⟩,⟨⟨(R u78 Z290 78),Z4156,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u57 Z1242 57),(R u100 Z2254 100),Z3319⟩,⟨(R u12 Z566 12),(R u78 Z1538 78),Z2425,Z3642⟩,⟨Z908,(R u100 Z1855 100),(R u37 (R u21 Z2720 21) 37),Z3912⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4087,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u120 Z2053 120),(R u57 Z3111 57)⟩,⟨(R Z375 u136 136),Z1322,(R u101 Z2311 101),Z3415⟩,⟨(R u79 Z656 79),(R u128 Z1645 128),Z2488,Z3694⟩,⟨(R u27 Z941 27),(R u37 Z1882 37),Z2804,Z3996⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4117,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1154 u151 151),(R u121 Z2106 121),Z3209⟩,⟨(R u65 Z443 65),Z1435,Z2361,Z3505⟩,⟨(R u79 Z773 79),(R Z1734 u36 36),(R Z2588 u116 116),Z3767⟩,⟨Z990,(R u37 Z1908 37),Z2852,Z4014⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4135,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u120 Z1215 120),Z2170,(R u128 Z3297 128)⟩,⟨(R u78 Z502 78),(R u85 Z1482 85),Z2388,Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1789 u36 36),(R (R Z2619 u59 59) u179 179),Z3823⟩,⟨Z1029,(R u37 Z1960 37),(R u121 Z2932 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4072 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),Z2020,(R u121 Z2980 121)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4160,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u121 Z1268 121),(R u100 Z2266 100),Z3325⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u78 Z1543 78),Z2429,Z3649⟩,⟨Z923,(R (R u100 Z1865 100) u116 116),(R u101 (R u85 Z2746 85) 101),Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4091,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),Z2064,(R u121 Z3137 121)⟩,⟨Z402,Z1338,Z2330,Z3446⟩,⟨(R u78 Z714 78),Z1659,Z2541,Z3701⟩,⟨Z946,(R u101 Z1890 101),Z2826,Z4000⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4122,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),Z2124,Z3227⟩,⟨Z459,(R (R Z1444 u76 76) u91 91),(R u78 Z2368 78),Z3522⟩,⟨(R u12 Z795 12),(R u100 Z1752 100),Z2592,Z3793⟩,⟨Z996,(R u37 Z1914 37),(R u128 (R u120 Z2893 120) 128),(R Z4019 u32 32)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4140,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1219,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R Z509 u76 76),Z1500,(R Z2404 u15 15),Z3608⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1799 100),(R Z2644 u116 116),Z3866⟩,⟨(R Z1040 u116 116),(R u37 Z1971 37),(R u121 Z2936 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4077 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1078 21),(R u100 Z2042 100),(R u121 Z3028 121)⟩,⟨⟨(R u79 Z334 79),Z4167,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,(R u37 Z2281 37),Z3372⟩,⟨Z618,(R u27 Z1566 27),Z2444,Z3665⟩,⟨Z927,(R (R u100 Z1869 100) u116 116),Z2772,Z3984⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4098,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨(R u1 Z408 1),(R u27 Z1355 27),Z2341,Z3475⟩,⟨(R u78 Z719 78),(R u37 (R u1 Z1678 1) 37),Z2553,Z3742⟩,⟨Z959,(R u101 Z1895 101),(R u120 Z2837 120),Z4004⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z473 12),(R u21 Z1452 21),(R u78 Z2373 78),Z3546⟩,⟨(R u79 (R u78 Z807 78) 79),Z1758,Z2601,Z3810⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1936 101),(R u57 Z2924 57),Z4024⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4145,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u120 Z1223 120),Z2218,(R u128 Z3306 128)⟩,⟨(R u27 (R u12 Z520 12) 27),(R (R Z1524 u14 14) u32 32),(R u79 Z2412 79),Z3612⟩,⟨Z896,Z1809,Z2656,Z3901⟩,⟨(R u21 Z1046 21),(R Z1983 u167 167),(R u121 Z2940 121),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4049,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1057 21),(R u101 Z1996 101),(R u121 Z2945 121)⟩,⟨⟨(R u78 Z284 78),Z4151,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u120 Z1228 120),Z2250,(R u128 Z3313 128)⟩,⟨(R u79 Z551 79),Z1533,Z2420,Z3637⟩,⟨Z903,(R u100 Z1848 100),(R u37 (R u21 Z2710 21) 37),Z3909⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1085 21),(R u100 Z2048 100),(R Z3102 u116 116)⟩,⟨(R Z349 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3384⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1589 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨Z933,(R u37 Z1876 37),(R u120 Z2792 120),Z3991⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R u121 Z2096 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2354 u14 14),Z3496⟩,⟨(R u79 Z768 79),Z1712,(R (R Z2567 u58 58) u178 178),Z3755⟩,⟨(R Z983 u91 91),Z1905,Z2849,Z4011⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,(R (R Z1204 u32 32) u56 56),Z2167,(R u128 Z3293 128)⟩,⟨(R u78 Z491 78),(R Z1470 u157 157),Z2383,Z3598⟩,⟨Z830,Z1785,(R (R Z2615 u59 59) u179 179),Z3818⟩,⟨Z1018,Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4069 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u101 Z2000 101),(R u121 Z2977 121)⟩,⟨⟨(R u78 Z291 78),Z4157,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u57 Z1245 57),(R u100 Z2257 100),Z3321⟩,⟨(R u12 Z567 12),Z1539,(R u79 Z2426 79),Z3644⟩,⟨Z920,(R u100 Z1857 100),(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4088,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1108 85),(R u120 (R u100 Z2054 100) 120),(R u57 Z3112 57)⟩,⟨(R Z376 u136 136),Z1335,(R u101 Z2317 101),Z3417⟩,⟨(R u78 Z702 78),(R u128 Z1647 128),(R u57 Z2490 57),Z3696⟩,⟨Z943,(R u37 Z1885 37),Z2806,Z3997⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u121 Z2109 121),Z3211⟩,⟨(R u65 Z449 65),Z1438,(R u78 Z2362 78),Z3517⟩,⟨(R u79 Z774 79),(R Z1735 u36 36),(R Z2589 u116 116),Z3769⟩,⟨Z992,(R u37 Z1910 37),Z2858,Z4015⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4136,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1216,Z2188,(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u78 Z503 78),(R u85 Z1490 85),Z2390,Z3603⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),(R Z2641 u116 116),Z3824⟩,⟨(R Z1037 u116 116),(R u37 Z1961 37),(R u121 Z2933 121),(R Z4035 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4073 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2026,(R u121 Z2981 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4161,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1271 121),(R Z2272 u76 76),Z3327⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u78 Z1545 78),Z2435,Z3651⟩,⟨Z924,(R u100 Z1866 100),Z2753,Z3981⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4092,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨Z403,Z1339,Z2332,Z3447⟩,⟨(R u78 Z716 78),(R u37 (R u1 Z1666 1) 37),Z2547,Z3703⟩,⟨(R u27 Z953 27),(R u101 Z1891 101),(R Z2828 u56 56),Z4001⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),Z2135,Z3231⟩,⟨(R u12 Z462 12),(R (R Z1445 u76 76) u91 91),(R u78 Z2370 78),Z3524⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u100 Z1753 100),(R Z2593 u116 116),Z3794⟩,⟨Z1001,(R u101 Z1932 101),(R u128 (R u120 Z2899 120) 128),Z4020⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4141,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1220,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3303 128)⟩,⟨Z512,Z1507,(R Z2406 u15 15),Z3609⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1800 100),(R Z2645 u116 116),Z3868⟩,⟨(R Z1041 u116 116),(R u37 Z1972 37),(R u121 Z2937 121),Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4078 u32 32),Z35,Z35⟩,(R u21 Z1080 21),(R u120 (R u100 Z2043 100) 120),(R u121 Z3036 121)⟩,⟨(R u79 Z335 79),Z1293,(R u37 Z2284 37),Z3373⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u27 Z1571 27),Z2450,Z3666⟩,⟨Z929,(R (R u100 Z1870 100) u116 116),(R Z2776 u56 56),(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1132 21),(R u57 Z2080 57),Z3155⟩,⟨(R u1 Z411 1),(R u27 Z1358 27),Z2343,Z3488⟩,⟨(R u78 Z720 78),(R u101 (R u65 Z1692 65) 101),Z2560,Z3746⟩,⟨Z968,(R u101 Z1896 101),(R u120 Z2838 120),Z4005⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4127,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z474 12),(R u21 Z1456 21),(R u78 Z2374 78),Z3547⟩,⟨(R u79 Z811 79),Z1763,Z2604,Z3811⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1938 101),(R u57 Z2925 57),Z4025⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4146,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u120 Z1224 120),Z2219,(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u12 Z521 12),(R (R Z1526 u14 14) u32 32),Z2413,Z3613⟩,⟨Z897,Z1811,Z2662,(R Z3903 u32 32)⟩,⟨(R u21 Z1048 21),(R u101 Z1986 101),(R u121 Z2941 121),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4065 u32 32),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u121 Z2974 121)⟩,⟨⟨(R u78 Z287 78),Z4152,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1235,(R u100 Z2251 100),Z3317⟩,⟨(R u79 Z556 79),(R u78 Z1536 78),(R u79 Z2421 79),Z3639⟩,⟨Z904,(R u100 Z1849 100),(R u37 (R u21 Z2716 21) 37),Z3910⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4085,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R u120 (R u100 Z2049 100) 120),Z3105⟩,⟨Z353,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3385⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1595 79),(R u128 Z2464 128),Z3691⟩,⟨Z934,(R u37 Z1878 37),(R u120 Z2795 120),Z3992⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4115,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1143 21),(R u121 Z2100 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z437 65),Z1431,Z2356,Z3500⟩,⟨(R u79 Z771 79),Z1729,Z2574,Z3756⟩,⟨(R Z988 u91 91),(R u37 Z1906 37),Z2850,Z4012⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4133,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R Z1206 u32 32) u56 56),Z2168,(R u128 Z3294 128)⟩,⟨(R u78 Z492 78),(R u85 Z1475 85),Z2385,Z3599⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1787 u36 36),(R (R Z2616 u59 59) u179 179),Z3820⟩,⟨Z1023,Z1958,(R u121 Z2930 121),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4070 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),Z2009,(R u121 Z2978 121)⟩,⟨⟨(R u78 Z293 78),Z4158,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u57 (R u27 Z1248 27) 57),(R u100 Z2260 100),Z3322⟩,⟨(R u12 Z570 12),(R u78 Z1540 78),(R u79 Z2427 79),Z3645⟩,⟨Z921,(R u100 Z1859 100),(R u101 (R u85 Z2742 85) 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4089,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u100 Z2055 100),(R u57 Z3117 57)⟩,⟨Z400,Z1336,Z2325,Z3443⟩,⟨(R u78 Z705 78),(R u128 Z1650 128),Z2511,Z3697⟩,⟨(R u27 Z944 27),(R u37 (R Z1888 u5 5) 37),Z2823,Z3998⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),Z2117,Z3225⟩,⟨(R u65 Z450 65),(R (R Z1441 u76 76) u91 91),(R u78 Z2365 78),Z3519⟩,⟨(R u79 Z775 79),(R u100 Z1749 100),(R Z2590 u116 116),Z3773⟩,⟨Z993,(R u37 Z1911 37),(R u128 (R u120 Z2887 120) 128),Z4016⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4138,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1217 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u78 Z504 78),(R u85 Z1493 85),Z2394,Z3604⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),(R Z2642 u116 116),Z3825⟩,⟨(R Z1038 u116 116),(R u37 Z1969 37),(R u121 Z2934 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4074 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R (R Z2032 u36 36) u56 56),(R u121 Z2982 121)⟩,⟨⟨(R u79 Z331 79),Z4165,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1280 121),Z2276,Z3328⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u78 Z1546 78),Z2437,Z3661⟩,⟨Z925,(R (R u100 Z1867 100) u116 116),Z2770,Z3982⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4093,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u57 Z2070 57),(R u121 Z3143 121)⟩,⟨Z404,Z1340,Z2335,Z3449⟩,⟨(R u78 Z717 78),(R u37 (R u1 Z1672 1) 37),Z2548,Z3704⟩,⟨(R u27 Z954 27),(R u101 Z1892 101),(R Z2829 u56 56),Z4002⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z463 12),Z1447,(R u78 Z2371 78),Z3525⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1754 100),Z2594,Z3795⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1933 101),(R u120 (R Z2908 u116 116) 120),Z4021⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,(R u120 Z1221 120),(R (R Z2196 u59 59) u171 171),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u27 (R u12 Z515 12) 27),Z1518,(R Z2408 u15 15),Z3610⟩,⟨Z883,(R u100 Z1801 100),Z2649,Z3899⟩,⟨(R u21 Z1044 21),(R u37 Z1973 37),(R u121 Z2938 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4081,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),(R u100 Z2044 100),(R u121 Z3037 121)⟩,⟨(R u79 Z343 79),Z1305,(R u37 Z2287 37),Z3375⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1577 u15 15) u32 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨Z930,(R u37 Z1873 37),(R Z2777 u56 56),(R Z3988 u32 32)⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,(R u21 Z1133 21),(R u57 Z2083 57),Z3158⟩,⟨(R u1 Z415 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2346,Z3491⟩,⟨(R u78 Z721 78),(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),Z3749⟩,⟨Z969,(R u101 Z1898 101),(R u120 Z2839 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2164,Z3263⟩,⟨(R u12 Z475 12),(R u21 Z1458 21),(R u78 Z2375 78),Z3548⟩,⟨(R u79 Z813 79),Z1765,Z2607,Z3813⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1939 101),(R u57 Z2926 57),Z4026⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4147,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1225,Z2220,(R u128 (R u120 Z3308 120) 128)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1527,(R u79 Z2415 79),Z3632⟩,⟨Z898,Z1817,(R (R Z2670 u36 36) u56 56),Z3905⟩,⟨(R u21 Z1049 21),(R u101 Z1987 101),(R u121 Z2942 121),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
