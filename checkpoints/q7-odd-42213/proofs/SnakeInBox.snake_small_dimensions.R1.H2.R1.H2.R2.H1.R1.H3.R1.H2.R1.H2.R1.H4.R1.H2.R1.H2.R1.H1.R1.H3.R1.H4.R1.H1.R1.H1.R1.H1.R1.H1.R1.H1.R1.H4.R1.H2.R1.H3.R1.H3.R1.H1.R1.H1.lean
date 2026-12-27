import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2755958 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683676) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 56630687948871) (lf 15906480301)) (node (node (lf 9731907717) (lf 16913031292) (lf 9731907717) (lf 9731907717)) (lf 15906349229) (lf 7449862223) (lf 8523849851)) (node (lf 46732801122309) (lf 32988906012692) (lf 14832853147) (lf 3277077)) (node (lf 51129237020685) (lf 1135012671898730668) (lf 9003074085041039229092) (lf 3228003))) (node (node (node (lf 4630618117) (lf 13087604776) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 15637995717) (lf 140203773452495)) (node (node (lf 9961593105863934074886) (lf 138552827412566) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040468655) (lf 5839151123) (lf 68727731888189)) (node (lf 1677910035) (lf 11946737814) (lf 16980353243) (lf 3326247)) (node (lf 423372451980984334) (lf 17114325179) (lf 131407143526599) (lf 3309947))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 1044931881915957384) (lf 1695949) (lf 811059)) (node (node (lf 97317584773257) (lf 16913358972) (lf 97317584773257) (lf 97317584773257)) (lf 11215841098488869093392) (lf 134705007206597) (lf 1139544861982818492)) (node (lf 18143619768341) (lf 16845873339) (lf 17114587355) (lf 3277117)) (node (lf 105563922038928) (lf 106115557105825) (lf 16712016103) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 7315628109) (lf 16712114389)) (node (lf 14161207443) (lf 1466419) (lf 118211661586583) (lf 3252619)) (node (lf 87971199107208) (lf 68723839311901) (lf 15504023779) (lf 3162443)) (node (lf 99517413531813) (lf 55531042086981) (lf 1007723) (lf 138548666662936)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745435815) (lf 12027736546106338197510) (lf 9298226494919463764140)) (node (node (lf 92919001391241) (lf 125358553464916) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 16040714439) (lf 8523833403)) (node (lf 117108257235091) (lf 134702322458773) (lf 9224371956933029675162) (lf 3244321)) (node (lf 2214813719) (lf 69823350956091) (lf 9003074085041038983332) (lf 3178861))) (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 57727649128457) (lf 13289160840) (lf 16040960233)) (node (node (lf 95667176464518) (lf 15772450916) (lf 95667176464518) (lf 95667176464518)) (lf 12819226767) (lf 14698602707) (lf 68727664771132)) (node (lf 47830433718279) (lf 4228358203) (lf 16980353229) (lf 3260715)) (node (lf 4362346525) (lf 35738356260913) (lf 1044962122311188646) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 876589) (lf 1695939) (lf 2007267)) (node (node (lf 792721505079378060) (lf 139654620758136) (lf 792721505079378060) (lf 792721505079378060)) (lf 106114751783057) (lf 990909030104334484) (lf 69827176546366)) (node (lf 144128933447761928) (lf 1548349) (lf 140202699612375) (lf 3350935)) (node (lf 811043) (lf 106115624206496) (lf 16712016101) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 3020201997) (lf 15906480325) (lf 16980549813)) (node (lf 29138736029715) (lf 11289668610479358230546) (lf 118211594469526) (lf 3350935)) (node (lf 6107144219) (lf 68723570745373) (lf 59930162520101) (lf 3293515)) (node (lf 125906229469349) (lf 14295867589) (lf 2056427) (lf 12080021532)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 15503909063) (lf 13503516619794991923246)) (node (node (lf 6198790635083801870468) (lf 136353669906516) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3154436111) (lf 16040714383) (lf 16980599003)) (node (lf 117110136316053) (lf 1098977826827436180) (lf 68725718605853) (lf 3260709)) (node (lf 6375612439) (lf 8523341883) (lf 56631493189671) (lf 3211631))) (node (node (node (lf 10000375941) (lf 138549740404776) (lf 10000375941) (lf 10000375941)) (lf 468400752277356552) (lf 15570862216) (lf 130857723297968)) (node (node (lf 18143082815497) (lf 15435915366) (lf 18143082815497) (lf 18143082815497)) (lf 1450033) (lf 1744981) (lf 139105067180221)) (node (lf 118207768879251) (lf 4228341811) (lf 69825364451415) (lf 3244337)) (node (lf 18143888220177) (lf 35738289143856) (lf 66527500755045) (lf 9664225296))) (node (node (node (lf 10134560903) (lf 116561118134336) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 1925339) (lf 2056403)) (node (lf 3422724115) (lf 97318390276241) (lf 1098999269653250196) (lf 140204511707326)) (node (lf 17593863929864) (lf 33539064504349) (lf 1818844) (lf 3293509)) (node (lf 29139809902597) (lf 581699) (lf 15638241449) (lf 13087473688))) (node (node (node (lf 9740061028098481635332) (lf 15436636262) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11879686309) (lf 1062970472097415308) (lf 2039929)) (node (lf 15944596496389) (lf 1532083) (lf 6376104027) (lf 3326217)) (node (lf 14631002258) (lf 106115557187765) (lf 59930162274341) (lf 3178845)) (node (lf 125906229436549) (lf 14295801989) (lf 13429788191944845590604) (lf 14227767324)))) (node (node (node (node (lf 1089541) (lf 17046683683) (lf 1089541) (lf 1089541)) (lf 15503515783) (lf 118211393151111) (lf 16040911023)) (node (node (lf 95117487743109) (lf 126458199326806) (lf 95117487743109) (lf 95117487743109)) (lf 4058562945784431820814) (lf 5839167571) (lf 16846119099)) (node (lf 954862087250813074) (lf 12013854871) (lf 68725718491165) (lf 3211559)) (node (lf 4228079639) (lf 140200686117051) (lf 468430992672604198) (lf 3342703))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 128104984289417) (lf 745551) (lf 1007715)) (node (node (lf 2951695242168969052172) (lf 139653412798566) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416605737) (lf 46734747664404) (lf 1139548161054703804)) (node (lf 14429642899) (lf 4501284810151336230938) (lf 6376054863) (lf 3326259)) (node (lf 10625612834976674545680) (lf 35738154827808) (lf 1621353597059760168) (lf 125353990062096))) (node (node (node (lf 11208351879) (lf 12885778496) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 6241787981) (lf 1728691)) (node (lf 10134659219) (lf 11879686289) (lf 51682885648406) (lf 3162371)) (node (lf 720660063086346376) (lf 35738221977629) (lf 1818784) (lf 3227975)) (node (lf 55528894275589) (lf 1630403) (lf 16712016041) (lf 126454038577176))) (node (node (node (lf 10268778631) (lf 1925315) (lf 10268778631) (lf 10268778631)) (lf 12684992677) (lf 7449747535) (lf 16712106216)) (node (lf 46730922074117) (lf 33538661834773) (lf 8255168603) (lf 3293455)) (node (lf 51131384569883) (lf 139101174472885) (lf 486445941139210276) (lf 3293533)) (node (lf 1026919682362613892) (lf 125907840311429) (lf 15906676941) (lf 876572))))) (node (node (node (node (node (lf 155653) (lf 11274616867) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 47834057990151) (lf 139104127590605)) (node (node (lf 92919001325701) (lf 17046683715) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 7449731087) (lf 8389615707)) (node (lf 83417800140907063963435012) (lf 29140413874196) (lf 14967070931) (lf 3293461)) (node (lf 51131384569877) (lf 1135011022429913260) (lf 8707908163813707907236) (lf 3309923))) (node (node (node (lf 2483200005) (lf 116559507521576) (lf 2483200005) (lf 2483200005)) (lf 26940786663433) (lf 13356277897) (lf 140203773452463)) (node (node (lf 113809185431687) (lf 139652339056726) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 14430150867) (lf 68726792364093)) (node (lf 47830433718291) (lf 12752044182) (lf 139103053766869) (lf 3162411)) (node (lf 1318945) (lf 17114325167) (lf 131407143297191) (lf 3342715))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 1044931881915941000) (lf 1679555) (lf 679987)) (node (node (lf 6493974569610265067656) (lf 17046683755) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11215908654132681342992) (lf 121510330671253) (lf 2089087)) (node (lf 13745439023113) (lf 12819325083) (lf 14967038159) (lf 3326269)) (node (lf 303139) (lf 106115624304816) (lf 1908967) (lf 139647641436176))) (node (node (node (lf 13745036271623) (lf 14227767363) (lf 13745036271623) (lf 13745036271623)) (lf 4094042157) (lf 6241755149) (lf 16712114357)) (node (lf 7748434236364146507923) (lf 3959857203) (lf 122609976533143) (lf 3260675)) (node (lf 87971199090824) (lf 33538661785629) (lf 1053968771944571074) (lf 3195211)) (node (lf 95119098552453) (lf 55531042021381) (lf 1941739) (lf 139648178307096)))) (node (node (node (node (lf 1106053) (lf 14227767331) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 14430101703) (lf 1957999)) (node (node (lf 10268844169) (lf 126458065109076) (lf 10268844169) (lf 10268844169)) (lf 3288719375) (lf 13893165199) (lf 8255135803)) (node (lf 117110136283283) (lf 846776247694688404) (lf 1810525) (lf 3326241)) (node (lf 6375612443) (lf 4362592303) (lf 1892455) (lf 3195245))) (node (node (node (lf 10000343173) (lf 11275165736) (lf 10000343173) (lf 10000343173)) (lf 468400752277372964) (lf 127556637982856) (lf 16040927409)) (node (node (lf 113261375774854) (lf 136354743648356) (lf 113261375774854) (lf 113261375774854)) (lf 16040583343) (lf 14430134419) (lf 563017030879117372)) (node (lf 5838659603) (lf 4094124083) (lf 139103053717709) (lf 3309867)) (node (lf 2214797329) (lf 35738356260897) (lf 1071984270166769830) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 139650057355316) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 1794255) (lf 2007251)) (node (node (lf 792721505079378056) (lf 139654889193596) (lf 792721505079378056) (lf 792721505079378056)) (lf 12953460911) (lf 1098999269653364884) (lf 69827176415294)) (node (lf 17593863946260) (lf 35738222026805) (lf 140202699579599) (lf 3178821)) (node (lf 1351717) (lf 106115489988768) (lf 1908965) (lf 98966247473176))) (node (node (node (lf 22541666230281) (lf 15301640259) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 15906611405) (lf 16443547861)) (node (lf 46730922074131) (lf 1482931) (lf 122060220711062) (lf 3178761)) (node (lf 6107389979) (lf 95507501207548606221221916) (lf 55531981545509) (lf 3342667)) (node (lf 125905424130181) (lf 15369609413) (lf 1941613) (lf 12885426204)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 11745419399) (lf 14430036103) (lf 13503584176538449985582)) (node (node (lf 1155085) (lf 138552693194836) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 1071978770998018190) (lf 16980598971)) (node (lf 117110136283269) (lf 9002857884217955877012) (lf 68725718556749) (lf 3309861)) (node (lf 6375612431) (lf 8523341871) (lf 61029808136231) (lf 3244399))) (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 647245) (lf 15973843120)) (node (node (lf 26940249612297) (lf 15772467302) (lf 26940249612297) (lf 26940249612297)) (lf 35737416622121) (lf 51132995510293) (lf 139104664395965)) (node (lf 10268893319) (lf 8254906427) (lf 6376087639) (lf 3227955)) (node (lf 35736342732825) (lf 35738289143840) (lf 57731273498665) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 117660629778496) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 1053962173398220994) (lf 2056371)) (node (lf 3422740499) (lf 11879686313) (lf 1761367) (lf 140204511576254)) (node (lf 88520954929301) (lf 68723570860085) (lf 14899970208) (lf 3342661)) (node (lf 55528894308389) (lf 680003) (lf 2040041) (lf 116558433779736))) (node (node (node (lf 84122371432583) (lf 876611) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 1695823) (lf 16712106216)) (node (lf 29139004497941) (lf 1466515) (lf 8255152219) (lf 3244301)) (node (lf 14631256219) (lf 139101174472891) (lf 486445941139456068) (lf 3195229)) (node (lf 810742502202318980) (lf 15369543813) (lf 13429720636300764741676) (lf 14362001436)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487942) (lf 127007486173319) (lf 17114718415)) (node (node (lf 112161729912964) (lf 14362173526) (lf 112161729912964) (lf 112161729912964)) (lf 11879702695) (lf 6107603027) (lf 2072701)) (node (lf 954862087049461892) (lf 12819161239) (lf 12839352759550854397980) (lf 3227943)) (node (lf 4228046863) (lf 12953575599) (lf 495453140528185382) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792726454291169416) (lf 876623) (lf 1007699)) (node (node (lf 2951695242168969052168) (lf 16643981419) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 26941055115281) (lf 414377900465750036) (lf 1139548161054572732)) (node (lf 14429642887) (lf 12819341499) (lf 8523604055) (lf 3178813)) (node (lf 10805780625) (lf 106115691421873) (lf 15638257893) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 15772155968) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 6241755205) (lf 1126034062429536434)) (node (lf 14161191059) (lf 12953460905) (lf 47834259308566) (lf 3187075)) (node (lf 720660063086346376) (lf 68723839311925) (lf 1802400) (lf 3260743)) (node (lf 88253503491431971867082756) (lf 1728707) (lf 893035) (lf 10201423896))) (node (node (node (lf 11342520455) (lf 16643981379) (lf 11342520455) (lf 11342520455)) (lf 11611185293) (lf 6375989319) (lf 2040040)) (node (lf 46732801155093) (lf 29140480991253) (lf 4501428942933745877018) (lf 3326223)) (node (lf 33537319477269) (lf 139101174472877) (lf 130307766132901) (lf 3342685)) (node (lf 1026919682631049348) (lf 125908377182341) (lf 15906676909) (lf 1925148))))) (node (node (node (node (node (lf 155655) (lf 12080021539) (lf 155655) (lf 155655)) (lf 10846892702916925472774) (lf 56630687883271) (lf 139104127590573)) (node (node (lf 10268778629) (lf 17047249022) (lf 10268778629) (lf 10268778629)) (lf 8707709976289488437388) (lf 4058707078566841466894) (lf 8389615675)) (node (lf 83418980840616371454885892) (lf 32988905898004) (lf 16846151899) (lf 3244315)) (node (lf 2213753419977885646860) (lf 1564735) (lf 9003056068993060733092) (lf 3342691))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 57727112241161) (lf 15637995657) (lf 131407143362735)) (node (node (lf 113811198713999) (lf 126459138850916) (lf 113811198713999) (lf 113811198713999)) (lf 11745419407) (lf 14698586323) (lf 68727664902236)) (node (lf 1677910023) (lf 104465551376534) (lf 14832804045) (lf 3195179)) (node (lf 2214830105) (lf 1144019871287689390) (lf 1071984270166999238) (lf 83572547584016))) (node (node (node (lf 4764852231) (lf 15772057652) (lf 4764852231) (lf 4764852231)) (lf 385069) (lf 1794253) (lf 67076786634802)) (node (node (lf 720655664502898824) (lf 17047576702) (lf 720655664502898824) (lf 720655664502898824)) (lf 106114751783081) (lf 134704470204565) (lf 69827243663455)) (node (lf 18143619751945) (lf 16845889723) (lf 17114587351) (lf 3244351)) (node (lf 319523) (lf 106115624304800) (lf 15638257833) (lf 10200776728))) (node (node (node (lf 22541666164743) (lf 14228676692) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 3984911095072614285324) (lf 16980549861)) (node (lf 1220629) (lf 3557187603) (lf 122060220809414) (lf 3293443)) (node (lf 1946378259) (lf 68723570810925) (lf 1876069) (lf 3244363)) (node (lf 125905692598437) (lf 11953868503918561476612) (lf 1958123) (lf 286748)))) (node (node (node (node (lf 1204357) (lf 14362001443) (lf 1204357) (lf 1204357)) (lf 11342766215) (lf 15503843527) (lf 69826438291535)) (node (node (lf 11342585993) (lf 14227955796) (lf 11342585993) (lf 11342585993)) (lf 7449485359) (lf 16040845519) (lf 114248139091603012690067514)) (node (lf 99516071190661) (lf 1098981675319574692) (lf 68725718605909) (lf 3178789)) (node (lf 2214780943) (lf 69823350956079) (lf 61029942616135) (lf 3309933))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 468396903785332744) (lf 127556637982856) (lf 15973843176)) (node (node (lf 9346855575561) (lf 138553766936676) (lf 9346855575561) (lf 9346855575561)) (lf 16040452239) (lf 14698569875) (lf 68726725247036)) (node (lf 5838659591) (lf 4094124059) (lf 1135028616763703500) (lf 3326251)) (node (lf 4362346521) (lf 35738221944865) (lf 1071983720075411622) (lf 98965710602256))) (node (node (node (lf 2582715319200744800263) (lf 12885450816) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 876591) (lf 1925327) (lf 2007219)) (node (lf 792721505079361672) (lf 11879702673) (lf 1098995421161226388) (lf 69826371108926)) (node (lf 13745371906056) (lf 35738222026781) (lf 1144036915530088654) (lf 3227973)) (node (lf 29140078370853) (lf 1597507) (lf 15638241449) (lf 105563317338136))) (node (node (node (lf 9739988966106397196292) (lf 15302418532) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315365933) (lf 14832738445) (lf 16443547829)) (node (lf 46731190509587) (lf 12550840499) (lf 999917328870719638) (lf 3211529)) (node (lf 10404369013426366930962) (lf 95509714830349899919622172) (lf 59930430971973) (lf 3178833)) (node (lf 125906229502117) (lf 13758931077) (lf 68726792429645) (lf 548892)))) (node (node (node (node (lf 1597587) (lf 16643981347) (lf 1597587) (lf 1597587)) (lf 15503581351) (lf 15503777927) (lf 17114718439)) (node (node (lf 42333143965709) (lf 139652204838996) (lf 42333143965709) (lf 42333143965709)) (lf 7449600047) (lf 184723389923404) (lf 17114816731)) (node (lf 810731505810817156) (lf 1098981675319459988) (lf 51132995575837) (lf 3326245)) (node (lf 6375858209) (lf 11732696719620923932718) (lf 495453140528414790) (lf 3285391))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 745549) (lf 15973810352)) (node (node (lf 2951623176328392572936) (lf 136354877866086) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 26941189333009) (lf 50583239802948) (lf 139104127525053)) (node (lf 118207768879239) (lf 3959840795) (lf 8523604059) (lf 3277107)) (node (lf 35736342732817) (lf 292768064666468384) (lf 66527500754985) (lf 116557896908816))) (node (node (node (lf 13355786375) (lf 125357211287616) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 1679437) (lf 1859795)) (node (lf 5570224147) (lf 106114751766673) (lf 52232641372183) (lf 140203706269886)) (node (lf 88520954929289) (lf 68723570860061) (lf 14899970208) (lf 3162439)) (node (lf 55528088969221) (lf 811075) (lf 16712016041) (lf 117657945423896))) (node (node (node (lf 9731907719) (lf 1925187) (lf 9731907719) (lf 9731907719)) (lf 11879686285) (lf 5436465223) (lf 16712106216)) (node (lf 46731190542357) (lf 1482805) (lf 6241869851) (lf 3326221)) (node (lf 33537051025429) (lf 139100906021045) (lf 486445941139456036) (lf 3244381)) (node (lf 1026919682631073957) (lf 125908377247941) (lf 13429788191944845393964) (lf 15301640220)))) (node (node (node (node (lf 2483101701) (lf 105564391079976) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 127008023044231) (lf 17114718383)) (node (node (lf 3154255887) (lf 15772336214) (lf 3154255887) (lf 3154255887)) (lf 12819243183) (lf 5704933395) (lf 68727732019293)) (node (lf 954862087250813060) (lf 12752142502) (lf 12839492372788972978204) (lf 3260711)) (node (lf 6375858199) (lf 17114341567) (lf 495452590436827174) (lf 3187075))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 1044931881915957412) (lf 876635) (lf 1007667)) (node (node (lf 2951695242168969035784) (lf 16644923512) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416605713) (lf 50583239688212) (lf 1139548160517701820)) (node (lf 963853893275631750) (lf 12685107379) (lf 8523604047) (lf 3195197)) (node (lf 12953329817) (lf 106115691421857) (lf 15638257893) (lf 15771762704))) (node (node (node (lf 13355901063) (lf 136352327729216) (lf 13355901063) (lf 13355901063)) (lf 128655344124076) (lf 7315497029) (lf 16980582645)) (node (lf 10403111059) (lf 11879653521) (lf 51682885550102) (lf 3195139)) (node (lf 87971199107220) (lf 35738221912093) (lf 6913040483) (lf 3293511)) (node (lf 88255274378863047984037892) (lf 1859779) (lf 909419) (lf 15771828248))) (node (node (node (lf 84122371432581) (lf 16644595832) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 7449731143) (lf 16712106216)) (node (lf 46731190509573) (lf 33538661720085) (lf 14967087323) (lf 3178773)) (node (lf 51129505521685) (lf 139100905971885) (lf 130307497435301) (lf 3318163)) (node (lf 1368103) (lf 8412670172895966150788) (lf 16980484301) (lf 16643981340))))) (node (node (node (node (node (lf 548883) (lf 12885426211) (lf 548883) (lf 548883)) (lf 10847144907794593103878) (lf 12027664488512300269574) (lf 139104127393965)) (node (node (lf 11342520453) (lf 117661971955796) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 14966972615) (lf 8523833435)) (node (lf 99516071190675) (lf 103915996881045) (lf 14967070875) (lf 3326235)) (node (lf 3394471143134332141580) (lf 4362592315) (lf 9003074083391570215076) (lf 3211625))) (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 15570878660) (lf 9372022478413690945710)) (node (node (lf 113811198697607) (lf 15301697636) (lf 113811198697607) (lf 113811198697607)) (lf 16040452263) (lf 14295916691) (lf 68727664902204)) (node (lf 5838675991) (lf 1531963) (lf 16980353237) (lf 3244331)) (node (lf 2214830097) (lf 1581121) (lf 1071984270166999206) (lf 9663905808))) (node (node (node (lf 2617434119) (lf 136351522422836) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 1925325) (lf 2056437)) (node (node (lf 792713258540826760) (lf 138555109113976) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879702697) (lf 1098999269653364932) (lf 69827176546398)) (node (lf 144128933447761928) (lf 9224227824150620029082) (lf 17114587343) (lf 3277119)) (node (lf 417827) (lf 869299194305052832) (lf 15638257833) (lf 10200834072))) (node (node (node (lf 13745036271621) (lf 14362001475) (lf 13745036271621) (lf 13745036271621)) (lf 4094009381) (lf 14832738501) (lf 16980549845)) (node (lf 15944596496403) (lf 3959840787) (lf 122060220809366) (lf 3326211)) (node (lf 3959660571) (lf 68723570810909) (lf 59930162520133) (lf 3260747)) (node (lf 99517145063557) (lf 11953940561512599404548) (lf 1925347) (lf 11274616860)))) (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 15503532199) (lf 13893165191) (lf 69826438291503)) (node (node (lf 11342651529) (lf 15772319828) (lf 11342651529) (lf 11342651529)) (lf 4228243495) (lf 14966972559) (lf 17114833147)) (node (lf 117108257235077) (lf 1098981675319574676) (lf 51133398294557) (lf 3227941)) (node (lf 4228128791) (lf 8523358271) (lf 61029808365639) (lf 3342701))) (node (node (node (lf 13221568645) (lf 136350717116456) (lf 13221568645) (lf 13221568645)) (lf 468400752277372936) (lf 15570878600) (lf 130857723297968)) (node (node (lf 26939175854089) (lf 139653278580836) (lf 26939175854089) (lf 26939175854089)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 139105067180253)) (node (lf 10268893331) (lf 8254890043) (lf 1826911) (lf 3211569)) (node (lf 4362346513) (lf 292768064666468384) (lf 1908841) (lf 105562780467216))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (lf 876603) (lf 1794243) (lf 2056419)) (node (lf 1543675923) (lf 106114751766697) (lf 9003002017000365523092) (lf 140204511707358)) (node (lf 17593863946248) (lf 68723839311931) (lf 14967087265) (lf 3260741)) (node (lf 55528357437477) (lf 565315) (lf 136904835899561) (lf 10201096216))) (node (node (node (lf 9740061023700435124228) (lf 15435874371) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3984766962290204639244) (lf 15906480269) (lf 16443416757)) (node (lf 46732801122323) (lf 12148170899) (lf 1794139) (lf 3227913)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 57731139018789) (lf 3342673)) (node (lf 125905692565637) (lf 15369674949) (lf 68726792429613) (lf 1597468)))) (node (node (node (node (lf 106662426886276) (lf 16912449571) (lf 106662426886276) (lf 106662426886276)) (lf 127005338427527) (lf 127008023109831) (lf 16040911055)) (node (node (lf 9887797121271134789636) (lf 125358687682646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449468943) (lf 1728595) (lf 17114816699)) (node (lf 954846693886673028) (lf 12819259543) (lf 68725718556701) (lf 3162407)) (node (lf 1812127759) (lf 12953575611) (lf 495453140528414758) (lf 3309935))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 876621) (lf 15839592624)) (node (node (lf 2951695233922430500872) (lf 138553901154406) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 35737416622097) (lf 50583239802900) (lf 1139548161054703836)) (node (lf 14429659287) (lf 8254873627) (lf 69825364418639) (lf 3309875)) (node (lf 35736342700049) (lf 35738289045536) (lf 66527500738601) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 1925293) (lf 5436448837) (lf 1859763)) (node (lf 3025491222364862709779) (lf 12953460909) (lf 51682885648454) (lf 1148555359906676926)) (node (lf 88520954912905) (lf 35738221977645) (lf 14899970208) (lf 3211591)) (node (lf 55528894341157) (lf 1614019) (lf 1908905) (lf 125354526933016))) (node (node (node (lf 92919001325703) (lf 1597547) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 6376005711) (lf 2040052)) (node (lf 29138736029701) (lf 33538661834789) (lf 6376087635) (lf 3244303)) (node (lf 51129237069845) (lf 106115557138605) (lf 468429893160960036) (lf 3277149)) (node (lf 1026915284316102788) (lf 117111747289221) (lf 16980484325) (lf 15435874332)))) (node (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 8486466157489704943750) (lf 16040714415)) (node (node (lf 3154239495) (lf 136353804124246) (lf 3154239495) (lf 3154239495)) (lf 11879702671) (lf 6107619411) (lf 68727732019261)) (node (lf 1237015) (lf 12752142486) (lf 14832853205) (lf 3309863)) (node (lf 279240770828025870) (lf 140200686117039) (lf 131407277777063) (lf 3219847))) (node (node (node (lf 1543577607) (lf 125356405981236) (lf 1543577607) (lf 1543577607)) (lf 1044928033423917192) (lf 12175328519692063703106) (lf 811091)) (node (node (lf 88520417992841) (lf 16912449643) (lf 88520417992841) (lf 88520417992841)) (lf 35737416572945) (lf 121510330785989) (lf 9335178535360133824700)) (node (lf 1253401) (lf 12685107355) (lf 14967070935) (lf 3244349)) (node (lf 12953329809) (lf 106115691323553) (lf 128108608659625) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 5167947789) (lf 16712114405)) (node (lf 12013723795) (lf 12953460881) (lf 122609976631495) (lf 3227907)) (node (lf 84122707067016) (lf 68723839311917) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 88255274414894044026257412) (lf 1613893) (lf 876643) (lf 136349643374616))) (node (node (node (lf 92918464454789) (lf 16912449603) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 5302181903) (lf 2056315)) (node (lf 46732801187861) (lf 32988906012708) (lf 16846135515) (lf 3227925)) (node (lf 51131384602653) (lf 864795044787683500) (lf 9003074085041039229124) (lf 3162467)) (node (lf 25841275035655) (lf 1630279) (lf 16980484269) (lf 16912449564))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc52346c5e10d19 0xc7a185c30b0c9a 0x1a0436548cd85d6 0x234624c84d8919f) (w 0x234e352863b0969 0xe661cc839f04b9 0x10aa46ac63b0d95 0x191c35e48d78b8e)) (q (w 0x3ec18046bd8d82 0x23662a584e48d83 0x160e2c186490b11 0x31a2c4c6570b4d) (w 0x236e229809b0146 0x136246ec6510d9d 0x192c26448df8c86 0x194426544c989a2))) (q (q (w 0x1ada268c6670d6e 0x238e33388e18d1e 0x1aa2472c499096d 0x102c27548e78d02) (w 0xfc426648e98a86 0x1e5438e48eb8226 0x224c2fb88888e3b 0x198c33488c691db)) (q (w 0x23c62ae859491df 0x132a479c68f0d75 0x126426b48f58222 0x19f62e9867c91ef) (w 0x23ca47cc79f0ec5 0x1aea47dc3790cd2 0x19ea47ec68f06fa 0x174442a45d98bb2)))) (q (q (q (w 0x17dc2bf48ff903a 0x13a2481c3ef1203 0x197433b49058822 0x242631d86c6920f) (w 0xfa4263490b89ae 0x243e34786b8921b 0x13aa47ac66f11e9 0x244e2a289118826)) (q (w 0x97248ac5d30cf5 0x4443f8491783c2 0xb3c12e49198fd2 0x24761f484c89237) (w 0x206a48fc2db0795 0x2122490c8230222 0x1af2491c6630cba 0x199c44849258bee))) (q (q (w 0x199c41d49278cba 0x212c08888949253 0x24a633489289257 0x10fc395877d0ed1) (w 0x187412e492d84a2 0x19a432e8846925f 0x24ce10683209263 0x24d608582ef061d)) (q (w 0x120e23f84831215 0x5a485c2db0785 0x187431749378826 0x19a41bc86ba9273) (w 0x944374872c9277 0x24f632584e88e5b 0xc7a49fc4a30995 0x17c11f4941873a))))) (q (q (q (q (w 0x251610683229287 0x9724a3c6410aed 0xe141db49498d26 0x2536175830e9297) (w 0x9c412e494f8cde 0x21f643e801692a3 0x5a4a9c5fd0d79 0x824191495585e6)) (q (w 0x25661d0825c92af 0x24da4adc1bd1069 0x17ac35e493787b2 0x257e24c84b892bb) (w 0x18b2488c53f1221 0x196419049618bee 0x2596348850892c7 0x15424b3c5290d75))) (q (q (w 0x190c25c49698a52 0x1cae395825092d7 0x25b62e382110481 0x18b24b7c4890c4d) (w 0x2554190497188d2 0x114a4aac20f082a 0x156c24384fd08ce 0x193435b49738ab2)) (q (w 0x25de16d83c892eb 0x17fc4bcc2d30c6d 0x25f646a84d892f7 0x25fe099812f002d) (w 0x175c4c0c2db0481 0x25fe442897e9307 0x196a4c2c3670d51 0x22c0ad44ff89fe)))) (q (q (q (w 0x262628586a8930f 0x196a4c5c3ef0b09 0xfa4218498d8d32 0x26463218300931f) (w 0x23e621f88f90f21 0xe3c1db49938c22 0x265e34786ce932b 0x1c9c4ccc79b0dbd)) (q (w 0xdf412e499b8012 0xe3c467499d86ea 0x244cc8764933f 0x245c1884999887e) (w 0x26863cd8764922f 0xc424d1c6390ae9 0x180c2bf49a585d6 0x26a61a4830e934f))) (q (q (w 0x1b9a4d5c1d30aed 0xbbc07146e78dd2 0x12d431f85728dd3 0x26be178865a935b) (w 0x26c625a83df0afd 0x9724d9c1d30455 0x14bc4cf49b585e2 0x26e6348865a936f)) (q (w 0x1aa24ddc6630ce9 0x9dc31649bd86b6 0x18b430489bf8c6a 0x270e34b825c9383) (w 0x1a9a4e2c35b0771 0x3d43f449c78bd6 0x272e2f586a49393 0x1b7e37086df0011)))))) (q (q (q (q (q (w 0xf0a370c643096d 0xc0a4e6c2a30536 0x1ac0a746e18dc2 0x2636254898c939f) (w 0x1a924e8c11f0295 0x26d418f49d388ba 0xbac18649d5842a 0x27661a2865a93af)) (q (w 0x1b224edc20b04b9 0x266c12849dd870a 0x277e0f689d69337 0x3ec4f0c63d0601) (w 0x9424f1c9bd06b6 0xe1436b47278e4e 0x12dc31d86a493cb 0x27a631c857293cf))) (q (q (w 0x9723b2c765087d 0xd0448b437186e2 0x1aa248bc5e90ca6 0x1840a849eb8c76) (w 0x27be4b5830293db 0xc3a4f8c035061d 0x3ec18149f384f2 0x272607d89c893eb)) (q (w 0x1b2a4fbc6050b01 0x1b6400449f98c7a 0x38432d46d98db6 0x27ee093814a8db7) (w 0x270a4fec39d0da1 0x3d425b49c38bd2 0x70c0e389f493ff 0x280e17883469403)))) (q (q (q (w 0x1b42502c0e50295 0x68c4fd4a078d1e 0x282e1fd85849413 0x271a506c0f702a1) (w 0x19fc4f249c786b6 0x283e31e86a893cb 0x74c1824a118602 0x129c179865a9427)) (q (w 0x285e107881c942b 0x57250cc6610cf1 0x3fc1804a1b81ca 0x287e07284b6943b) (w 0x139a510c35b05fd 0xe8436b4a238946 0x23c0b14a258d2e 0x28a608f84da944f))) (q (q (w 0x1faa515c2bf0771 0xddc1b84a2d86ce 0x28be13c838086e3 0x142c518c1a30aad) (w 0x28d61ef84c89467 0xee251bc4a30999 0x1b2a51cc3610366 0x28f629d8a3b871e)) (q (w 0x15d251fc5170d51 0x2392520c3030c82 0x291607f8a438a2e 0x1652523c2a50155) (w 0xdc2524c4db0c7e 0x292e1e483c50592 0x19d2526c0f51485 0x9c418645c98b92))))) (q (q (q (q (w 0x293e13b86b90ca6 0x12da528c2cb0791 0x5a44964a538a2e 0x9541d24a5582ce) (w 0x2c09e4a5784a6 0x193418e4a59801a 0x29762a184e494b7 0x13924f8c9f113ad)) (q (w 0x13a252fc4a90a7e 0x298e09c8a618956 0xc2a532c13910f9 0x18da533c3cb04e2) (w 0x5222cfc6330b3e 0x15143694a69823e 0x23041b84a6b873a 0xb5c12e4a6d86f2))) (q (q (w 0x29c616b83ca94df 0xc3251fc681147d 0x29ce12a82ed03ee 0x29d602e805f0641) (w 0x275c06c803510f9 0x24b253bc2eb061e 0x154253cc60d0c1e 0x170433d4a7b8a16)) (q (w 0x29fe2b085a694fb 0x582540c2a30435 0x29d45404a8380a6 0x4dc2748321063e) (w 0x58c01683109503 0xb2c1b84a85821a 0x29c61bb8a70950f 0x1aaa544c5290ab5)))) (q (q (q (w 0x1562545c3690bde 0x4cc10d4a8d8a86 0x2a3e18e831f0536 0x2a4630583ff0b59) (w 0x232a549c385119d 0x57254ac8a10a76 0x132254bc1610056 0x197c33c4a998a16)) (q (w 0xc3c19d8a2e8cf3 0xa6c1e44a2f8622 0x2a7608f831e9537 0xe641b882d50795) (w 0x292e0df8a4b073e 0x39435d8653061d 0x2a7e25a84b90a16 0xf2c1cb839b14dd))) (q (q (w 0x85418e4a6f878a 0x2a8e1cb825c9543 0xc2a552c39d0639 0x1692553c02b005a) (w 0x2442174aa98c16 0x2ab62fb86b89557 0x2542557c53b119d 0x1542d44951853a)) (q (w 0xc5417689509563 0x133218ac3cb061e 0x14ec4684ab38222 0x2ade1cc8a50956b) (w 0x2aca55cc6150d9d 0x18d255dc66f0946 0x1b9c0044abd8b96 0x2afe2a284ea8dcf))))))) (q (q (q (q (q (q (w 0x2b062b085bb0b51 0x2a6e1cd8a9b0639 0xc824fec64713f9 0x23444504ac38432) (w 0x2b1608f8137152a 0xf2c1e4839b06e1 0x2b2619d83a4958f 0xc7430e86150435)) (q (w 0xe8c4ac4acb8da2 0x2b3612c838092b3 0x2b3e33681f10621 0x1b44568c2a70639) (w 0xc82569c68f0746 0x2b5617588cd0546 0x10a256bc69304ba 0x15742cb4ad987fe))) (q (q (w 0x233456a8ac895b7 0x27ce4f9831095bb 0x28fa56fc54509cd 0xe1418e4ae186c2) (w 0x2b9614d832295c7 0x1662573c9591199 0x1a0451e4ae98aba 0xbac56e830e95d7)) (q (w 0x2bbe1ce88cc95db 0x2bc61758ad31339 0x7da579c9c30da1 0xc442668af587de) (w 0x2be6331867c95ef 0xc7257dc5c3085d 0x149c2654afd80b6 0x9741cd8a5095ff)))) (q (q (q (w 0x972528c37b06e6 0x2aa2580c37b06e6 0x3fc5294aa987fe 0x94c12c83829607) (w 0x2c041508a06960b 0x2c2632986d0960f 0xf22585c5610b49 0x1332572c39b15ca)) (q (w 0x1a043644b0d805e 0x2c4620a8afa961f 0x1b54369861d1385 0x10fc4d0874c9627) (w 0x2a1c53749a187ce 0x193c2c34a87958e 0x178c35c45878d6e 0xf1418783150ca6))) (q (q (w 0x9ec0fb431586f2 0x1645234ac78066 0x189e2f2862680b3 0x158a20fc3d9083d) (w 0xf6c257456387ba 0xff61eb83fc895f 0x25ba304c5e30c11 0x198c4d2496f8bca)) (q (w 0x17c62ed85f0934b 0x17ca2fac5db0be9 0x71410245f38bb6 0x81e0e28206840b) (w 0xf9a174c1c705d1 0xf4420343e7879e 0x10261e88408880f 0x184a0edc1c303b5))))) (q (q (q (q (w 0xf3c1f246138bba 0x18462ee861087cb 0x7722afc5df0abd 0x70c0ef41dd8386) (w 0x23f633488fc83bf 0x262a4b6c07b12d9 0x19944fb498b8cd6 0x282e3358a0a93ef)) (q (w 0x161a523c66f1565 0xdf452745878cca 0x25ce1eb8972949f 0x255248bc647122d) (w 0x14dc241495587b2 0x29e62ee8a788907 0x2a7a46dc01311b5 0x1b940044a9f8cd2))) (q (q (w 0x1b7636e80088dcb 0x942004c6e30011 0x1c9412846e38e46 0x94639482508e47) (w 0xba2392c73305d1 0x1cdc17447298e6a 0xba639c82e88e67 0x10fa39ac761087d)) (q (w 0x1d9c21f47378ec6 0x1d863b4843e8e73 0x157a21fc76b087d 0x1e142af47638f02) (w 0x1da63c1855e8ecf 0x1a322afc77f0abd 0x1e84346476b8f46 0x1c5e3ce87168d1b)))) (q (q (q (w 0x1b8a3aac79d0ea9 0x1e7439a46e38f3a 0x157e3ce855e8e6b 0x1dca39ec79f0e79) (w 0x1e7c3c547738f3e 0x1b763cf86dc8eff 0x1cda391c79f0e45 0x1e6c37747378f3e)) (q (w 0x1bfe3cd86fe8ddf 0x1c6a387c79b0e1d 0x1e6c3a6471b8f36 0x1d663cd87588e9b) (w 0x1d8a392c79b0e49 0x1e5438847638f36 0x1d3e3ca874e8e23 0x223adc7950eb5))) (q (q (w 0x1e5412840098f2a 0x1ce63ca873884a3 0x1c0a37cc77d0df1 0x1df43a847038efa) (w 0x1d763be875c8ea3 0x1b923bcc77d0ef1 0x1df43b046e58efa 0x1bee3a486fa8ec3)) (q (w 0x1c1a38ac7490e29 0x1d2439047078e92 0x1bc63a486f08e43 0x1bd23a1c7490e85) (w 0x1d2438546f58e92 0xba63a482e88e17 0x5a3a4c879002d 0xf6c00b44498892)))))) (q (q (q (q (q (w 0xf5e1eb801687b7 0x5a3bec809002d 0xf3400b478190ee 0xf661ec8016879b) (w 0x5a1eec3dd002d 0x113c00b44438886 0x1e0e4108016889f 0x5a3c2c86d002d)) (q (w 0x213c00b478b90ca 0x1e6e44080168f2b 0x5a3cec885002d 0x21c400b479f90d2) (w 0x1e8e3e880168f43 0x5a3e8c839002d 0x1fbc00b47b38f66 0x5600a8452802f))) (q (q (w 0x114a007c00f08a5 0x7243b340138026 0x1d9e0e4876888a7 0x1d8a2afc1c90abd) (w 0x19a452747638392 0x1fbe4ea83228ed3 0x236a404c3bb160d 0x74c52048218016)) (q (w 0x4c00783da9073 0x129c46e861b109f 0x4cc097879490cb 0x21b60e9857890d3) (w 0x21c60e9894705fd 0x17f44328547109d 0x134425384a50bc6 0x134633385270996)))) (q (q (q (w 0xf6a427c0791621 0x132c26484a707e2 0x1ffa432c6670a4e 0x266a43bc35906b6) (w 0x74443cc2e505c6 0x10c2440c3050602 0x7da442c5cb07de 0x236e18889f3005a)) (q (w 0x3c009801510f9 0xfcc2184947917a 0xf5a520c5cb13ab 0x21f2527c133025e) (w 0x16a2559c133025e 0xb4c1bf4b07841e 0x1af435b86370d26 0x2c562e686650bee))) (q (q (w 0x18b258bca2f0639 0x151c0094b198bf2 0xa0435d4b1b8a82 0x8fc13881fa963b) (w 0x84610885c712da 0x1a5c4f98381061d 0x256418f4b1f8ca6 0x2c8e1c783b29643)) (q (w 0x12e2592c3590771 0x175c2174b2781fe 0x2cae1ac8b229653 0x176c132845d1259) (w 0x18ba596c5750aee 0x14cc3b04b2f8c2a 0xf642164b318a72 0x2cce0978133149e))))) (q (q (q (q (w 0xbac59ac1e70621 0x2c7a59cc669166f 0xd843f44b1f8c8e 0x8341ed4b3b86b6) (w 0x151c2a84b3d92c6 0xc741d08950967f 0x17142c48241047e 0x16225a0c20f0c2a)) (q (w 0x1e0a5a1c6150b8a 0x1f425a2c133025e 0xf225a3c133025e 0xe7e5808809073e) (w 0xf1416482d51545 0xe6c1e442d58796 0xb5458082c91013 0xb561ef84ce8593))) (q (q (w 0x1b221cfc39f0789 0x19fc2d68aa38c16 0xd241dc4b498c9e 0xbb401a830c9697) (w 0xa7412e8a7394e6 0xc541e583c50ed2 0x7543a583e4969b 0x18e43524b4f8e6a)) (q (w 0x126c4cc4b518aea 0x25ac1804b53893a 0x1aec13b894896ab 0x198433b49498d7a) (w 0x804101899a96af 0x2d6e34786d296b3 0x2d361bc86691699 0xc3c01a827d03ed)))) (q (q (q (w 0x1af435d8653061a 0xbb4539830e96bb 0x2d7e4d186c894e7 0x5425b0c65109d1) (w 0x14bc3674b6381e2 0x70c1154b658c16 0x68c4e84b67838a 0x2dae285895c96d3)) (q (w 0x2db607581210295 0x19125b7c549128d 0x1a4c35d4b718ace 0xdbc128874096e7) (w 0x2dde004870096eb 0x132a5bcc52b1219 0x39c3724b7b8226 0x4c00a879496fb))) (q (q (w 0x4c3ce4b7f801e 0x12da5c0c8c5001e 0xe443654b838a16 0x194092814e970b) (w 0x7242ba880e970f 0x4ec3ce4b898386 0x178435388be9717 0x1cec1b54b8d8bb6)) (q (w 0x2e462f086a4971f 0x1aa25c9c06907c9 0x2e5e1aa8b958d0a 0x2992475c66f11d5) (w 0xa343644a658276 0xf3c25a4b998512 0xa343664b9b87a6 0x1e242fa4b9d8512)))))))) (q (q (q (q (q (q (q (w 0x15e25cfc5db0e6a 0x10442724ba1804a 0x2e9613285f49747 0x941f286e70ea5) (w 0x177c2ba4ba7879e 0xf0c1bb8b129753 0x19042cc4bab873a 0x4ec09c879a975b)) (q (w 0x2e462ed8b90975f 0x26b25d8c2630d59 0x2e524d6c5ed07c2 0x15a43224bb3869e) (w 0x4165bb81048ad3 0x2b6a5bbc0490b31 0x5425dac28d050e 0x15d25dbc06901f2))) (q (q (w 0xf845a94bb98aba 0x2eee5cd84b7097a 0x16525deca6d0615 0xde43ff4bbf8902) (w 0x19a41bc894c9783 0x2dde0238b769787 0x15ca5e2c6150c69 0x5b40d04bc78aba)) (q (w 0x2e860ea8ba09793 0x2f2e334837913ad 0x15e25e6c39d0785 0x1aea5e7c45b08c2) (w 0x1e3a5e8c3130ca6 0x2f4e2ed8ba50e5a 0x2f562f085dd0d8d 0x1b2a5ebc6390d8d)))) (q (q (q (w 0xc2a5ecc3890d12 0x11842b94bc19782 0x2f463348bd097b7 0x16925eec66f1125) (w 0x18542e18bdf8822 0x2f8e2ae8b7697c3 0x2ea25f2c34d0309 0x98c3534ba98bb6)) (q (w 0xe241d94be78bde 0x15a634e856897d3 0x4124f4c9e90d4d 0xe41eb4beb819e) (w 0x2fbe2ae864497db 0x2fc61a783870765 0x2f9a5e4c28b1791 0x8b24d1c5ef1346))) (q (q (w 0x4c3c24be78046 0x2ec25f9c00f002a 0x1a41184bb184ca 0x128c4824bf583aa) (w 0x2fe61c583b697ef 0x1e6a5eec66917b9 0x18542d54bfb8226 0x2ffe29788ce97fb)) (q (w 0x52a600c2190649 0x216c5bf4c03833a 0x301608f8aee96ff 0x81a603c3610771) (w 0x177c2b94c098e36 0x1a243644c0b8bb6 0x303e30d8996981b 0x19a41be85ff121d))))) (q (q (q (q (w 0x304e30589dc9823 0x17ca60ac01507b1 0x184260bc7610f1a 0x1d643b24c198f32) (w 0x266e1af899a9837 0x2fa260ec6830d51 0xae43954be9869e 0x8542d34c1f8566)) (q (w 0xb5c5894c218c32 0x1e7a5d5c39d1756 0x227400a800f0026 0x30961cd83c29847) (w 0x1692613c0ab018d 0x104430a84ed0caa 0x193c36b4c298b86 0x2ff461485a50636))) (q (q (w 0x2bda614c4110c2a 0x19bc177810b13e6 0x4ec2744af791d6 0xfa42144c2b8826) (w 0x30444ac86d2985b 0xd341d94c2f8d1e 0x30ce0fe822c9863 0x2c4a61ac49b0969)) (q (w 0xe645794c378732 0x30a2579c2d70596 0x17b43524c298b86 0x30ee2e18bc49873) (w 0x2e8a61ec61515e6 0x182c3634ba38946 0x3106208842e987f 0x1a4c35c4c438b86)))) (q (q (q (w 0x311e09d821a988b 0x1ae2624c6190b55 0x9744ce8c4b8bfe 0x2db45db86de989b) (w 0x4c5f64b87970e 0x185c20685aa989f 0x231400a8b8098a3 0x314e10f85769703)) (q (w 0x315616b82cb04b9 0xf2a62bcc110731 0xb7c3de4c5985be 0x102c2098c1498b7) (w 0x317608583d8982b 0x10c262fc4a311d5 0x10442754c6187da 0x158e2f3856298c7))) (q (q (w 0x3196217802f084d 0x1332633c3fd084d 0x1442144c698216 0x31b61f6842898d7) (w 0x4ec2754c6f8102 0x12ac1ed4c718826 0x31d634086c698e7 0x238a63bc61b1381)) (q (w 0x308a295c5fd0a56 0xadc5fc4c7988e6 0x31f61af83b898f7 0x12d263fc0f514a5) (w 0x2ed41db4c818ada 0x32165cd88629907 0x1e32643c04b080d 0x32262f983e70ea2)))))) (q (q (q (q (q (w 0x322e25b826d004a 0x234e2f683e111a5 0x902646c61315b5 0xe8c18e4c8f8562) (w 0xe2c6414c918412 0x32c01480c89907 0x325615e83b89927 0x12da64bc2090639)) (q (w 0x3e425e4c99892e 0x182c2cb4c9b87c6 0x1aa433f86390dae 0x327e1ad86a6993b) (w 0x26a650c0e1095d 0x328e06480cb0052 0x1e0a652c487083d 0x5740b0810700f2))) (q (q (w 0x32a60868162994f 0xddc5334cab810a 0x19a418a4a678732 0x32b629786ca862b) (w 0x135a657c54f0d75 0x149c2644cb18a5e 0x32d62fb86b69967 0xe741cf4cb78cca)) (q (w 0x29465288a6e873f 0x2bca65cc50b11cd 0xd244c44cbb8c2a 0x2ac60298ab09313) (w 0x57a65ec5f90c6d 0x139a65fc32100a6 0x168c10d4cc1826e 0x58a2d1c05f054e)))) (q (q (q (w 0x258c2744cc380fa 0x1e41ed4cc5826e 0x29c41cc83c4998f 0x57402881629993) (w 0x2bd61f88af49997 0x333636c874b07cd 0xc44667c9f303ed 0x334e337830e99a3)) (q (w 0x33562fd81ed0b01 0x16022e0c5c10ce9 0x125c26c4cd78ac2 0x2b461558ad099b3) (w 0x2a9266dcaf50991 0x2c2610a86231612 0x172266ec05b0435 0x9dc1e145c98cbe))) (q (q (w 0x120e24184848cbf 0x270a242c4a3098d 0x256436a86d315a2 0x33861f784c699bf) (w 0x2542671ccdb0621 0xa6c10d4ce5872e 0x275a674c32319cf 0x149c35e4ce599ca)) (q (w 0x33b61a489cc99d7 0x27ca164c1bf0591 0x2ec41dc4cef81ca 0x13dc25b4cf186be) (w 0x50c26d44f789e2 0xf3c1e983d112be 0x2a7e1bc8a9e99e7 0x191267ac5610cb5))))) (q (q (q (q (w 0xdc2654cf78d02 0xbbc5f64cf9898e 0x52a67dc30b061e 0x12e44314cfd81e6) (w 0x340628b8b9a99ff 0x2902681c3ef10d5 0xf445144d05810a 0x10342d24d0787a6)) (q (w 0x15da685c6211a13 0x7a41854d0d8b6e 0xf4c1e884da9a1f 0x186c2a386d49a23) (w 0x5400783cc9a27 0x2ab63328aac9a2b 0xf541e781d31a19 0x345e13e81f29a1b))) (q (q (w 0x219a68cc08f02bd 0xfbc2664d1b89b6 0x347e2088c649a3b 0x319a690cae910dd) (w 0x18dc2fe8c6798ca 0x34963338afe9a47 0x349e1ea83cf1355 0x1332694c1bd02b9)) (q (w 0xeda695c4cb08ce 0x182c2ca4d2d857e 0x34c629284c89a5f 0x53a699c5d5103d) (w 0x1742734d35835a 0x10642754d3789ca 0x34e602d84e88833 0x15fa69dc4690d6d)))) (q (q (q (w 0xb7431a4d3d87de 0x350607283009a7f 0x34726a1c3590601 0x199c5bc4d1d8cd6) (w 0x10ba6a2c4a316f3 0x194435d4d478826 0x352e1f584289a93 0xeca6a6c5450ab1)) (q (w 0xde44924d4f835a 0x354e1bc891e9aa3 0x38a6aac0e512bd 0x4c408382ef0956) (w 0x23a448880129aaf 0x35662a285509223 0xf2268ac0131a29 0x356e163823d0546))) (q (q (w 0x3452622c5f71889 0xa743194d1590ea 0x357e09a84189abb 0x352c4884d618a86) (w 0x244603c81350826 0x25926a5c4a71a39 0x151c68a49658a7e 0x150434a85089ac7)) (q (w 0x359e2eb881e9acb 0x33da6b4cd3707b1 0x1ada6b5c3d507a6 0x2142144d6d8ca2) (w 0x35c608483cc9adf 0x35c26b9c4ab1209 0x23c46d4d71821e 0x35d61f7842691b7))))))) (q (q (q (q (q (q (w 0x35e62058d778b96 0x18ba6bdc1cb0b05 0x1e40ad4d7d8c3e 0xf3c2d8857282b7) (w 0x44449f4d7f87aa 0x12161f78484927f 0x2a026c0c3850649 0xf3417984ab120a)) (q (w 0x4dc218808f00f2 0x361625484e69b07 0x360e6c180850861 0xf3267fc11119fd) (w 0xbcc0298585005a 0xc7c191864d0cae 0x362630a88dc9b0f 0x19542c28d170afd))) (q (q (w 0x1e41e64d178c96 0x20dc1ac83b29b17 0x67425c88630222 0x21343f684db09ae) (w 0x57c0d181bd01ca 0xf4c1e88d0702c2 0x341e6c18867079e 0x6441d983590fd9)) (q (w 0x135c26d8d87070a 0xf4c6c1886707a2 0x39467f4d839a0e 0x1ec267fc3cf07a6) (w 0x6ec1dc881f057e 0x5741a481e90346 0x19b467f830f0622 0x360e6c1883705d6)))) (q (q (q (w 0x12e443181091b15 0x6f40ae8a9701ca 0xf3c1e98d83109a 0x2141e64d839a0e) (w 0x341c6c18051025e 0x360e107823e9a0f 0x5826c3c1091a95 0x32fa6c5c13300f2)) (q (w 0x172c6834cbf8266 0x47c09b8d1a9a0f 0x21ba68dc3d307a2 0x17ec2c14d8d8b76) (w 0xf4429d84d69b1f 0x1a3c65a4d9187a6 0x83c6904cb58cca 0xe741914d2183fa))) (q (q (w 0x23c686881e9b27 0x21bc107881e9b2b 0x34ca6cbc5b10b6e 0x349e2d7886b1a4e) (w 0x19f433188371a0e 0x23c2184d338cf6 0x341c43585b7103e 0x21ea6cccd3310f6)) (q (w 0x341c4358d331b2a 0x365668d81609a67 0xc7a6cdcd330861 0xafc6b34d9d8cb2) (w 0x21343d887ed164a 0x36540d181bd0376 0x3662699cd9b1a66 0x199c2634d678b5e))))) (q (q (q (q (w 0x149c4714d958a4e 0x366e10783209b33 0x367e088866f0621 0x19a443f8d010fd9) (w 0x72c6cf831110c6 0xf541e78cff0aee 0x20dc1758d0710d6 0x2bb2680cd671a66)) (q (w 0x293c0ae8ae7037a 0x19bc6cf89f30072 0xbac68088750222 0x2fb42118a629a0f) (w 0x34ce09b8cbf02be 0x362c0fb81bd14ad 0x2fb44888913041a 0x21d401c8d33020e))) (q (q (w 0xbac19088cd1a02 0x2b741864d33826e 0x244c6c5864b037a 0x244e09b82eb1856) (w 0x2b76017803702bd 0x359e02980551989 0x343443d8d271431 0x175450c4d278aca)) (q (w 0x34861e88d209433 0x8f41c282b10761 0x15dc0e58d210646 0xc82690c3d5079e) (w 0xfc44aa8b070cae 0x34846cb85b110de 0x207c50c887b0bae 0x20da50ccd011a4e)))) (q (q (q (w 0x6f44268a191a0e 0x58403c8d709433 0x57a50cca1902ba 0x24644a74d218846) (w 0x12c41ad8361106e 0x6f4537494f8692 0xd244a7884d10ea 0xb84180494f9432)) (q (w 0x34044a78d029433 0x11a42a08d62929f 0x149c34788e30da6 0x349e0d48b2a9a07) (w 0x25646814d638fda 0x220c47988e30502 0x149c68388371ac6 0x21fc3338d0110ea))) (q (q (w 0x148c68a4d03929e 0x13a42658d2b090e 0x21fc33384a309ce 0x104c6b84523929e) (w 0x219c25184e90a46 0x197c48745239b22 0xbc41538b0104ba 0xe74503831f0646)) (q (w 0x340c42685231106 0x253c43f866710ea 0x142c35f45239a36 0x219c6aa815e8cbf) (w 0x34041e784110846 0xeca4a7c52310c6 0x12d43f6884d0306 0x3940ae81a3037a)))))) (q (q (q (q (q (w 0xc7c433838512be 0x8641e682f314c6 0xf3c1e9894f0b52 0x293c2b0852310c6) (w 0x253e68083f31a02 0x340e175866d0621 0x60c683c2bf075d 0x68c0dd87ed0f62)) (q (w 0xc8c0de8385109a 0x166407281fd02ba 0x16d468d84b9096a 0xf541e783d307a2) (w 0x245443d852310c6 0x7a4083831090f7 0x23c0b04d158cda 0x358e13982429aab))) (q (q (w 0x20dc593cb270fd9 0xf4c1e682f31a2a 0x207c2918863079e 0x35c64a7886f10f6) (w 0x5826c8c3f31a01 0xe5c42683b70346 0x9041c282b112a2 0x83403b8323047e)) (q (w 0x207c6c88a4f1ae2 0x21d44a7886f10f6 0x253e2e688759a02 0x253c40f887b1b19) (w 0x19a4188487590ea 0x236c0af487b85d6 0x253e297855091b7 0x244a47bc3d111ee)))) (q (q (q (w 0xf3447b88671a66 0x218c33488db020e 0x346c56e83fd08ce 0xbac68088750a46) (w 0x213415f8c0690eb 0x6f440f87b10fda 0x574047808b0346 0x21d443f8cff02be)) (q (w 0xf4c59347b19a36 0x23de4318875879e 0x148e3d888370a46 0x7ca3d8c547181d) (w 0x17ec2c0427b84f6 0x2c9e09384da9227 0x8fa603c1e91a05 0x10a2607c5c7010e))) (q (q (w 0x11a41fe4cff8102 0x31da680c42718ca 0x543c54c778882 0x346e4478013001e) (w 0x34ce083810d0f15 0x13ac273841d18e5 0x246e162891a98e7 0x35c610582c70481)) (q (w 0x107a6c6c49909b5 0x109c218848900aa 0xdc26183fc9b23 0x1184278843e8987) (w 0x368601c81f29b2f 0x368e121829b047d 0x16542cc82930409 0x369e2b08b069b4b))))) (q (q (q (q (w 0x36a607781010dcd 0x3c00980150f45 0x42c3744dab8fba 0x12a44b24dad894e) (w 0x256450349658a42 0x36c619d825c9b5f 0x36ce35d86b70502 0x8ea6dac1a519f9)) (q (w 0x8ea6dbc0330052 0xc026dcc0350056 0x19ac242487990f2 0x36ee1b286a8890b) (w 0x13626dec10d13e5 0x370624c8dbf824e 0x369a6e1c13709d5 0x14944864da78b7e))) (q (q (w 0x371624b8644921b 0x371e29d838f12f9 0x16c44018c07101d 0x83c18e4dc98b6a) (w 0xc3c06c877c9b97 0x373e0868ace9b9b 0xbac099812f0efa 0x374e0d6814a9ba3)) (q (w 0x1b6a6eac3850765 0xe6c64b46db8ac6 0x37661b083b29baf 0x13a2677ccef096d) (w 0x44c59a4ddb826e 0x4ec4994b358cde 0x377e0d4814a9bbb 0xd846f0c1a90765)))) (q (q (q (w 0x165c30586329bc7 0x170c5c488110bd6 0x7145b382b10b96 0x370a6f2c5af0392) (w 0x175c4014de78a8a 0x8343be4de59bca 0x3454190810d1bd3 0x37ae1758dd1180e)) (q (w 0x1f1a6e6c9f11b99 0x47c07281530296 0xd245914ded8346 0x37c60868b389bdf) (w 0x37ce099812f0ef9 0x145c468852f1939 0x16c455a87e51032 0x205c1a488110636))) (q (q (w 0x202c1858d83047e 0x4340f380831be2 0x4dc6f9880d166a 0x379417581c5023e) (w 0x2be440a8deb101e 0x90c1398db0993b 0x204c0f380830616 0x9cc04782429b63)) (q (w 0x19a41b8833b0702 0x379440983110616 0xbac64e88cd15aa 0x2bb432580e29bd7) (w 0x2b9c12e83970686 0x36c43be8deb03c2 0x233456a8de51026 0xbac64e8321041a))))))))) (q (q (q (q (q (q (q (q (w 0x41c086877c9b63 0x3274190820d1b62 0x158c4ec4c9d85d6 0xc240f081e904ba) (w 0x2b8440b49d99026 0x2064403830d0cd2 0xbac1d083970676 0x37ae0d98dd89b63)) (q (w 0x2abc29784e71019 0x201c5778819119e 0xe1433488171bd6 0x6cc4f64df58fca) (w 0x9cc403824313db 0x9746fa830d06e2 0x202c3f289d91b62 0x3794409810b01b6))) (q (q (w 0x2b540728c9d0f8e 0xbac190820f119a 0x27c43258df493b3 0x90c6d8825d04e6) (w 0x79c015880b0fca 0x8344ec877d166a 0x204c1908ad5119a 0x32743e38de505d6)) (q (w 0x79c015823e93b3 0x201c6e388189b63 0xc1c0f08ce512b2 0x203411f82410612) (w 0x36c43be813b00a2 0x47c6f288130636 0xb6c403430981b2 0xac3f282431bbe)))) (q (q (q (w 0xc7402d877d03ce 0x276408f80d90612 0x32743e38de505d6 0xe6c4ab430981ca) (w 0x33960938dc693b3 0x202c40b849919ed 0x7240e3866f0cd2 0x19bc36d813c99ef)) (q (w 0xc74405805b041e 0x52c1c280f5063e 0xd2448b87e50766 0x134c1848c0705d6) (w 0x32743e381ad024e 0x83406e813c8db7 0x9746d8c31d068e 0x191c0f08ae712b2))) (q (q (w 0x204c36d830f0616 0x2064269830905d6 0x324464e87c719ca 0x1f1c1758ce51032) (w 0x79c11e46db993a 0xc7409c829d0efa 0x37746f2820915aa 0x3d43f24c9185d6)) (q (w 0x6b459a880b0296 0x1f1c08f81390efa 0x20341758ddd193a 0x37ac3f24df58db6) (w 0x1f1c59c8deb902e 0x23341c28309193a 0x19a46f54df79bea 0x38c1a1825d13e6))))) (q (q (q (q (w 0xe146fb877d0956 0x37746488df5119a 0xbac40986db101a 0x1b6e1848c9d0f8e) (w 0x233418e80dd1bd1 0x78412e8397068e 0xc3c185864703ce 0xc24175881306e2)) (q (w 0x201c6eb86db100e 0x133a184c2eb0db6 0x202c473850b15ea 0x2f0c40b87e5147e) (w 0x10ac2be8ac68db7 0xffc3d480c70c62 0x8b42cc82bf00c2 0x7240e181c516ce))) (q (q (w 0x1b6c4034af59006 0xd241848de515ea 0x1b6e57c88151b92 0xe8c40c853b12f9) (w 0x23ac405497d870a 0x23444054ab5956a 0x4dc4068df311d6 0x1b52648cad5023e)) (q (w 0x20645688c910a5e 0x2034175897d156a 0x2b5408f8df3026e 0x14bc26c4ab58f8e) (w 0x136264ec6d71923 0x125c64e88190a76 0x2b444be8ab50ca2 0x4dc406811f05d6)))) (q (q (q (w 0x10c255acad50f8e 0x53c2bb806107be 0x16dc0d681c90386 0x37a62f586309b93) (w 0x85414d88111772 0x3724403839b063a 0x47c5688de50386 0x1df4567880f0b6e)) (q (w 0x2b54406813b0272 0x2054184880305d6 0x29fa6e4cab515f2 0x2bd44034a7f842a) (w 0x2d9c1588de515a2 0xbac18883091006 0x292e4098a4a95eb 0x20643408dc50db5))) (q (q (w 0x2bd45e188171496 0x94c0e3830f0622 0x2d9c15882eb15a2 0x70c116806b0f52) (w 0x2ad418488030392 0x327236dc2a5038a 0x33dc40588190932 0xa8c36d86470cde)) (q (w 0x2b5408f82eb15a2 0x25f418e46db9b92 0x85436d881092fb 0x2b5408f82eb12fa) (w 0x29fc40746db9b92 0x1b6c2da85b71022 0x2be440a82eb15a2 0x1b6e18488031bca)))))) (q (q (q (q (q (w 0x1f1c4bec1ad1645 0x20646e6810d0692 0x174324877d100e 0x169c06c839b0746) (w 0x2b4456a831d0b56 0x1b6c6f282eb042a 0xa746f48b889497 0x1ea255ac5650b6a)) (q (w 0x52c0d88ded0186 0xac3e380c38fca 0x84c3be810d0062 0x2ad418e82a50536) (w 0x292c40880e51bca 0xc244018af9102a 0x36408f82eb15a2 0x30a3d4c6db15aa))) (q (q (w 0x84c3be80310056 0x47c07282a50536 0x37443e386db01b2 0x30e56a87a9101e) (w 0xc741cd8dd3100d 0x203c6e887c70186 0xbac56a811f0f52 0x15d2061c6db01ca)) (q (w 0x104456042a58bd6 0x1ea62db880f0db7 0x165c158860b0c69 0x292e0e481c516ce) (w 0xfac25589b90029 0x17dc2c0857f17da 0x125c29784e49373 0x205c34086450d8e)))) (q (q (q (w 0x206430586171372 0x10445f082190b4a 0x72440981c70f52 0x20442db880f0ac2) (w 0x142c4e547a98b6a 0x202c1f78ce10afe 0x1a0432284970932 0x7240e386151032)) (q (w 0x1a6400a49b98ac2 0x7b42fc877d04ba 0xfbc4c5857f03e2 0x19fc32284991016) (w 0x30c0e48813038e 0x10342d382190cda 0x16dc40785610b4a 0x20542da88111bca))) (q (q (w 0x1df6184880315f2 0x1a0429788dd1031 0x196c24b864509ae 0x26e42d283ff0efa) (w 0x20442b081c9038e 0x19b43d4880d0b6a 0xc2440185b7101e 0xbac57c88151bca)) (q (w 0x126432f84b48efb 0xfbc12e880b0d26 0x16042bf81ed07be 0x1df440b899d0bee) (w 0xbac40987a9101a 0x15846f2866d0186 0x16d440885b7101e 0x2be440a83091006))))) (q (q (q (q (w 0x1ea60dd80ca8efb 0x203a484c90909b1 0x10c41ef83ef0aee 0x7240e184991016) (w 0xac46f28636956b 0xc24401877d16ce 0x2e242fb88169583 0x206257ac5eb0d02)) (q (w 0x135c340852f144a 0x16941ff8ab50c8a 0x158412e88171372 0x2e2433685fb0bee) (w 0x2b042f58a4b1022 0x37940e48813038e 0x71411680610186 0xc24401877d0386))) (q (q (w 0x28962b08be09373 0x28944668c470639 0x2bd42fd881912b2 0xc2406182eb1026) (w 0x17ac5c489b9101a 0x4ec6e648198efa 0x9f412e8397119a 0x204c1b882eb13ae)) (q (w 0x19b45c440c38186 0x1a9c1b087e49027 0x201c5c485f7102e 0x17ac40c88130186) (w 0x30e4dc880d0efa 0x182c62185971021 0xac40e481c50c62 0x2034061877d1bca)))) (q (q (q (w 0x2d9c11680611372 0xc2440181c3038a 0x2ba440840c38efa 0x7160e283ff0822) (w 0x5820e4c06b02a1 0x17f448743099ace 0x200e32c83108efb 0x281a409c1ed13ed)) (q (w 0x78411e48198c2a 0x292e2f986a69373 0x2bda105c20b1891 0x6c40a84ab5894e) (w 0x29c455b83709583 0xd9c3f24a719992 0x71c17f80c3100a 0x30c4028ab78386))) (q (q (w 0x25de1ce897695eb 0x71c18180f30fc9 0x186c31a4af78386 0x2e260f1824296cf) (w 0xc72514c3ff1451 0x3fc3f24c4785e2 0x30c50088049893 0x1f941ac82fe9403)) (q (w 0x70c0e381bd100e 0x32762ad80c3100a 0x20142858c49096d 0xd244ae4c498186) (w 0x12646248c9c92bb 0x562500ca010f8e 0x39451a4c49811e 0x149c6a48afe946b))))))) (q (q (q (q (q (q (w 0x6f42ad4aff8cce 0x1f941ac8807193b 0xbfc29380c3100a 0x2bd440b81c3038e) (w 0x30c4028a011016 0x36d43f248078f8e 0x201c0618805024e 0x280669084e8900f)) (q (w 0x20462d889051021 0x204440381c51019 0x201c406813709d2 0x2054332880f0c96) (w 0x20c0b141c5922a 0x204609b815c901f 0x35ca40ac34916d5 0x4dc4064af58262))) (q (q (w 0x28042664cc9900e 0x39407f880b0946 0x201c40680c3100a 0x70c0e387e50606) (w 0x70e0e280c3100a 0x70a0e2c0610459 0xb1c31b41c39992 0x1f962fe8636838f)) (q (w 0x20140e18af70f8d 0x6ec2ac41c38186 0x201e2518d248f8f 0x201455b81c3102d) (w 0x148c3e740c38186 0x148e1ea87668387 0x114a3b1c3d50ec5 0xf542af445387aa)))) (q (q (q (w 0x130e23384c28abf 0x24fa3b3c1111a65 0x16c457447cf8cde 0x202e2d88ada900b) (w 0x70a406c5b117c5 0x19ac670481799e6 0x28063328c44927f 0x35c255bc66f16f5)) (q (w 0x176c6cb4af78b8a 0x82e2e2820a96f7 0x2ee258fc68f163d 0x144c4694c458b62) (w 0x31ee0d78c7a91a7 0x84263bc44d18ed 0x116461c42118016 0x2d763348b5c9873))) (q (q (w 0x268a626c6691899 0x27cc67149a384c2 0x464006811c9993 0x4761778d148233) (w 0x30f2108c07b0421 0x144c4d64c3d888e 0x2c261d18b08935b 0x2292664c66f1991)) (q (w 0x1eea670c5b50b6e 0x2982671c7b90b62 0x7845e54a6181b2 0x26ae2ae89aa99e7) (w 0x2df606180f116f9 0x26aa627c015189d 0x7641814cf78b62 0x80c032822c83b3))))) (q (q (q (q (w 0x33360618ccc9a2b 0x196a690c2d90c6d 0x11a435e4d338ac6 0x128409184da9a93) (w 0x35ce2ea86749ae3 0x2fca6cbc10d10d1 0x1a3c32d4bf39152 0x17fc1be86bc9b8b)) (q (w 0x14842948bf29b93 0xa046d98b129b9b 0x2fcc2a089970c3a 0x373447986b70bfa) (w 0x373634788a90f62 0x8126e8c5450f8d 0x48c26c4dd38082 0x5ac0cd83389bcb))) (q (q (w 0x83411f416b8d16 0x4c43ce4de980ee 0x16dc4194deb826a 0x44005811a9bdb) (w 0x48c20089989be7 0x266606188d109ae 0x132c62ec11318b9 0x144c4e984b49beb)) (q (w 0x1aa4012899a9bef 0x266e06184b7096a 0x30c36c86fd0205 0x37ee13081de9bf3) (w 0x572661c10d1985 0x367a6fec131020e 0x333e088866f199e 0x2cd26ffc1bd02c5)))) (q (q (q (w 0x23c1204b3585d6 0x3c00a87b29c03 0x2a923dec7bd0026 0x6dc64a4e03841e) (w 0x38162088a5e992b 0x1b1a67fc3f119fd 0x2422703c6870a62 0x1362704c1270a76)) (q (w 0x1022705c1270a66 0x2e0c2a94e0d8ebe 0x14c429b892c9c1f 0xb8c3604e118186) (w 0x384e0938d348d83 0x29e252ac0c314a9 0x30c4404a798186 0x2d660618b589103))) (q (q (w 0x1b62596c0c31659 0x30c00446d98186 0x1b7606186dc8013 0x1b9a5a9c0c316a5) (w 0x30c36f46e78186 0x1b9606186e48dbf 0x1cb2395c0c30e55 0x30c393472d8186)) (q (w 0x1b8e06186e28e4f 0x942391c0c30e45 0x30c5dd42518186 0x24b6061892c9777) (w 0x2dd260fc0c3183d 0x30c5c34b758186 0x4160618104970f 0x2e9a5f5c0c317d5)))))) (q (q (q (q (q (w 0x30c5e94ba78186 0x21e6061887897a7 0x1362061c0c31b51 0xfbc44b4da9823e) (w 0x385e372872a9c2b 0xc8270cc0a10341 0x74c4124e1b8b12 0x11742fa4e1d912e)) (q (w 0x74c2ae89ab0aea 0xc84104825c9c3f 0x18c2710c6530d26 0x1baa711c27d04e2) (w 0x389e0378e258db2 0x1b7c39587051791 0x1c6c1024bc98dca 0x19746b94e298e4e))) (q (q (w 0x38b629b86cc9c57 0x10fa717c5fd0c59 0x12346d54e318dce 0x11ac61b8a0709fa) (w 0xde4334890f11f6 0x23ee60887dd18ae 0x315e255813909cd 0x3522719c5f70c6d)) (q (w 0x74c1814d4988ce 0x90404387a29c6b 0x8f271bc5c712da 0x25d271cc241005a) (w 0x3cc3f849758ca6 0x288a71ec0fb1c77 0x1dc428d4e3f826e 0x7bc2c14e418e6a)))) (q (q (q (w 0x390e0d689fa83df 0x3916129825906fd 0x37e2723c1250dbd 0xa343084e49819e) (w 0x2c8410489b49c97 0x3fc50849b58646 0x256436b4e4d8a2e 0x28761ac8a1c9c9f)) (q (w 0x39461f8810f0991 0xfc4264802b0851 0x36fe29d8dbe9ca7 0x227272ac2db1059) (w 0x17942e38bdf11ca 0x74c3704e578bce 0x395e72b882d1cb3 0x1fea72dc5b71ca9))) (q (q (w 0x142c2ad4e5d81fe 0xefc72e8e571cbf 0x178c2f2862c9caf 0x395c45485bd1cbb) (w 0x17a433286b89caf 0xe744624e618bc6 0x19ac2de8d3c9cc7 0x1ae269ec5e70bc6)) (q (w 0x39962f185e90cce 0x47c6d58db50ff5 0x113422384e71c7e 0x23145ff864b08a2) (w 0x2312733c385073a 0x39a61c2839d155e 0x139a733ce67113a 0xe7418b88c517fe))))) (q (q (q (q (w 0x39a461184a30cb6 0x113422385e91cce 0x23041c285e708a2 0xeec72b888f1cca) (w 0x15fc16d8da09caf 0x178c12b866b0b02 0x396c45485af0bce 0x399e371874a9ccb)) (q (w 0x291a734c5bb0b4d 0x332c1878cfb0cb2 0x1692523c66f0222 0x179c2f285a700be) (w 0x86453a85ac9cd7 0x1d22736c5e70bca 0x27c4187865b01b6 0x1562737c5e70bd2))) (q (q (w 0x39ce4678e718a5e 0x19a4460839d118a 0xefc1c28e6d1cde 0x39b672b88450776) (w 0x39be3b287590811 0x39b273aca430ff5 0x395e72b884505d6 0xc82654caa71951)) (q (w 0x19a435c4e6d826e 0x223a73bc5e30bd2 0x39d607281111cea 0xc2c0b1823703ed) (w 0x230465482571cea 0x39e61df83bb1cee 0x57418780df0e91 0x39e43368e751996)))) (q (q (q (w 0xeec73b88c11952 0x4d418440df877e 0x308c6fe87490613 0x11342238ca901be) (w 0x37e1dd83bf08a2 0x398411881d317e5 0x227429d88cf1182 0x23140b080611ace)) (q (w 0x111c2da839d0266 0x39541c28451089a 0x22cc1dd83bf0562 0x37e06f88451cae) (w 0x32a609782f30641 0x359e0b080d902c5 0x1d2416d821b1951 0x37e72b825b01be))) (q (q (w 0x32a609781330e91 0xc8402982390435 0x19dc3268ca902c2 0x96c06f88bd0cf6) (w 0x58a06fce57077e 0x2344447810f010a 0x227429d8a97023e 0x2a5c1ce8137118a)) (q (w 0x54206fc3bf01be 0xe1473942398356 0x39645f94ca9877e 0x111c35e8e610a16) (w 0x395e2f18451089a 0x316a654cca91cc5 0x32a44604c5b80d6 0x3ec72b8e549953)))))))) (q (q (q (q (q (q (q (w 0x199c73b888f108a 0xeec2f185e90d72 0x113422880df1b56 0x53a06fcca9088e) (w 0x172c72e4ca98356 0x395e07d814c9cab 0x22a272ec1fd0639 0x37c3684e559caa)) (q (w 0x3972730c5e90bca 0x8bc0e9884505d6 0x39ce2d98e638462 0x58273acc5b1059) (w 0x1f740de8e79826e 0xac473980611cea 0x1144611882d01be 0x1f7672a8447089a))) (q (q (w 0x39ce18e8cdd063d 0xbac4668cdd0639 0x33762c580df04b6 0x136418184a1174d) (w 0x47c29d88d111be 0x8ac0fe82030646 0xac467b8c4508ba 0x398446285b301be)) (q (w 0x20b472a81d30fba 0x37fa3eeccdd108a 0x193433e4cdd821e 0x96c3ee88bd1ce6) (w 0x58a12dc58b01be 0xb6c12d47dd821e 0x96c53e88b284b7 0x39560df855a94fb)))) (q (q (q (w 0x1a92706c6e71c19 0x1cb460c4e618d02 0x96c2e188b29833 0x27d40e585809ceb) (w 0xc7c42282e10c9a 0x223c6c6811f119a 0x2f7c44e85e31a7a 0x179c2f285a507fe)) (q (w 0x396c62d8e629a7b 0xac44168d3d17e6 0x96c4598e7501be 0x11446d58a7d117a) (w 0x111e16d8447089a 0x11362c08da10afd 0x95e2f385e304ae 0x22cc2f285e70b4d))) (q (q (w 0x4bc18f445184b6 0x19341f98e6b0e92 0x74c45485810b06 0x11440fe822b0396) (w 0x20b406f85e30562 0x96c459844705b6 0x2a746c644518bce 0x95c32685a507fe)) (q (w 0x396c73288a9111e 0xb6c5ef889d08a2 0x19ec45e82f501be 0x17942f3825b1166) (w 0x14ec36b88c484af 0x95a228c4dd0a5e 0xffc22842579cea 0x4dc44e8e750b4a))))) (q (q (q (q (w 0x17942f488cd023e 0x96c45980df0bce 0x37e12b8845088e 0x2a0a12bc10907b1) (w 0x6a44ca425b80b6 0x4c4084815e888f 0x179e1c783b088a3 0xd844228e771181)) (q (w 0xac41dc8b250692 0x17a60d480df10b6 0x333a3a4c1ad1329 0x128c6ca482d85d6) (w 0x199c2518cf8908b 0x258c273488f8a4e 0x22a608f8d80913b 0xc72459c12b0dcd))) (q (q (w 0x6b41db48bd85d6 0x99c13685749183 0x258e1ad83b0918b 0x2d6253ec0fb1c85) (w 0x28ea541c2e305ca 0x47c1924a3b8a5e 0x2f7e712806c953b 0x1c9a62dc2670771)) (q (w 0x1a92667c1db0e1e 0x370269ec6830a1a 0x17a43fd4d818a5e 0x8aa06fc0df10b6) (w 0x6bc1dc45e996b2 0x216e02f8d388ff7 0xed269cc6a316e9 0x3ec25b4e25870a)))) (q (q (q (w 0x398e34086a69cb7 0x2d52732c1cb0609 0xf7c54c4e6b81f6 0x39d60e982fe9533) (w 0xbfa11cc0fb0471 0x945f54e7785c6 0x39ee1ad897c97d7 0x8b273ec6e30f11)) (q (w 0xae41184e7f8b26 0x3ec1824e81839e 0x7541f185769d07 0x80c20288049d0b) (w 0x3a2629b843e9d0f 0x18ca745c34912f9 0x37e06f85e30bca 0x1a922f1c329161d))) (q (q (w 0x1b9a2f2c68309e2 0x1a9a746c1230252 0xbfa747c68506a6 0xf7c4af4e918ae2) (w 0xe341c4872a9d27 0x3a5e0da83b29d2b 0x2aba74cc4991bed 0xbc2644e9b870a)) (q (w 0x3a7e23e843e9d3b 0x108e21284230b05 0x2c92750c08f1651 0x18e42cb4ea3857e) (w 0xa3c14a85969d4b 0x3aa608086de9d4f 0x3aae03281290299 0x10c756c04b045d)))))) (q (q (q (q (q (w 0xd7474a4eaf8812 0x1247244eb18772 0x126446884d71d67 0x5ec1d84eb58386) (w 0x99c3954eb7876e 0x8c4372828f0652 0x4a41db83b9045e 0x77a75cc1410286)) (q (w 0x8bc115814518b6 0x1b9c20284da828b 0xfc6c64c5b9d1a 0x3aee1018405045e) (w 0x1ccc198832b0761 0x12d45bd85729d7b 0x11ec27c876507c2 0x126475c88d109b6))) (q (q (w 0x19142f080eb01f2 0x316c37286df1d7a 0x3aec07580f90932 0xca469c4eb98aba) (w 0x3a0410083b70772 0x205c6bf88050282 0xf444398b9b1a22 0x13ea40bc0f51d72)) (q (w 0x2f6c25a4d39866a 0x1ca43224bdb87c2 0x35fe2f0824f0e53 0x22b445786691b99) (w 0x201423e86129d73 0x311410f8adb1d77 0x2ed43c78799174a 0x10fc2988bd89d7f)))) (q (q (q (w 0x2b6c2ee860d0e56 0x3afc5d28c45043e 0xae462d86e50f1e 0x3d43f68e870566) (w 0x15745ed80eb01f2 0x120456d4ba58932 0x15dc3b28999043e 0x1cac5d984b30a1a)) (q (w 0x157415982b90932 0x3ac07c86df0dca 0x3e424c80091afe 0x2012760c55d01d6) (w 0x3b041e883cf18a6 0x15747438bdb174a 0x165a5d2c2f50932 0x10045df4c538c26))) (q (q (w 0x11f463a4bbf9332 0x3b0e29b84d71d83 0x1b7c6bf8bbf0ec9 0x14725dfc4990012) (w 0x1472762c7390eee 0x10e42044ec78872 0x6cc3af877b0a3a 0x5340a881291d1a)) (q (w 0x3b261ff842b00c2 0x2e9417a88171c85 0x19475648179c86 0x2e9674686e709b6) (w 0x3ab626d847b0811 0x3b2e26d847b1d5d 0x3ab2766c5df1afd 0x1b9c3af8dc1024e))))) (q (q (q (q (w 0x3ab607580f90932 0x3ab675680651c25 0x154a60ec50d1839 0x1fb47564ecf8a5e) (w 0x205e721881701ea 0x136c2008e0b087d 0x157462d8bdb024e 0x3ab6415881f0932)) (q (w 0x384a768c5ef0d4d 0x136c23d8e0d0086 0x1264756812711a2 0x390c40f80eb01f2) (w 0x11ec7064817902e 0x1cca756c0eb01f2 0x1faa69cc63d1a72 0x1cca769c80115de))) (q (q (w 0xa1c1034ed58662 0x45a76bc22d0462 0x3b665e18bcb006a 0x383a76dc50b0aad) (w 0x52c0d18e0f8932 0xbd427b8bbf0246 0x3a147438dc10a5e 0x3b7624c855d17b6)) (q (w 0x3b740758e0b177d 0x15747438e8517b6 0x5325dfc2f50932 0x3b7674686e700ca) (w 0x1d5c26d80050811 0x10fc39b8e8d1dba 0x13dc42c8edd8a72 0x126425b84b908b6)))) (q (q (q (w 0x2ea40e58bca9dbf 0x116c27b8edf1dba 0x126425c83e3096e 0x22fc52187f89dbf) (w 0xf8c76f8edd1dc3 0x12dc25c84f708b6 0x12c1164edd8932 0x4a403284db1dbf)) (q (w 0x1c640a18ed69dc7 0x3b8c75686dd09b6 0x50e07580f90932 0x1a9a756c0f50fd5) (w 0x303476a83290ad2 0x1a045cc872b0c22 0x3b6c25a4ee5839e 0x205c7568edc9db7))) (q (q (w 0x1472773cdc1177e 0x2e943b887911dca 0x10fc39a87370ec2 0x12cc60585310a6e) (w 0x3ac07c80f50932 0x15c47304c0b8286 0x50c24c8c0b096a 0x337c4004c0b935a)) (q (w 0x37c175830b06ee 0x230a772c1cb0a5e 0x302c7724ee99756 0x50c07281cb1782) (w 0x3b9c17a8edd01ea 0x50e40b8dc1177e 0xf3c25c80f50fd9 0x2d720a1c4990286))))))) (q (q (q (q (q (q (w 0x290c3f34bbf86f2 0x12dc2858bbf1062 0x50c40e85650932 0x3d43f34817902e) (w 0x50e0a188171783 0x38ca40bc7710a39 0x1a145254c0b8b96 0x1cd449687891dbb)) (q (w 0x1a143534ee58a1a 0x8bc12282069dcf 0x3bae76b8dfb03be 0x10fc776c7211dad) (w 0x3bbe2ee859308fa 0x205a778c3cf1999 0x10aa779c7351dca 0x1a44d088a70b96))) (q (q (w 0x5341ff847b00c2 0xf3c22d812709b6 0x12dc25c84f707be 0x3bd66e081430932) (w 0x3b8a76ec34f1db9 0x1c545d286e71bf6 0x240ef8ee2974b 0x3b8e1248ecd0e22)) (q (w 0x67a77bc32b0c89 0x2841c383b3065a 0x191277cc2b3183e 0x3af419485910d1a) (w 0x3be41dc83b7028a 0x1bdc3728e0d0e26 0x384c5c3806500d6 0x10fc28987eb035a)))) (q (q (q (w 0x2e9426d80f51dc6 0xbd407c80eb1a22 0x11ec278853b0932 0x3bd40938dc109b6) (w 0x1daa346c4990286 0x16445ac864519e2 0xedc0a28ebd0652 0x1ac7058ef90772)) (q (w 0x10dc0d68b870dee 0x2e943a984b507ce 0x19470686e50e26 0x3ac07c849909b6) (w 0x1fac70982f51a22 0x3d40a1868d0a76 0x49c26d847b1dea 0x8ba0a2cdc10932))) (q (q (w 0x2002346c22d1bf6 0x14bc29d8ba59756 0x370477a814501ea 0x3b8e00f8ccc828b) (w 0x53423d801f1341 0x7c0a84ef589b6 0x234427b8ef49df3 0x126425b84b908b6)) (q (w 0x50c415881f024e 0x50e0a28bc1028a 0x21620a2c6a30609 0x3bd62ed85e1193e) (w 0x2f6460f8eb1076d 0x3bee1ac83049d63 0x9443a04efd83a6 0x164c366474186da))))) (q (q (q (q (w 0x3c0600a87d09dff 0x3c0e182826d0be9 0x24b221ec43d0a39 0xf4463a8bd508fa) (w 0x3c1e200892c9e0b 0x14bc0938a310295 0x28c624c84b70a16 0x3702784c78f0be9)) (q (w 0x1b943994a319462 0x1a0474c843e9e17 0x2722786c5310a6e 0x3c020a1ca310286) (w 0x7ca518c00f0026 0x165476b4f0184e2 0x24b439184810e32 0x3c3e1168231050e))) (q (q (w 0x3c461ab81d70609 0x1b2c36684f31d3d 0x3c1274fc6e51d2a 0x3c1663a88cf052a) (w 0x1faa789c24506d9 0x3c56279850f147a 0x1b41d88e811d29 0x307c75881b502fe)) (q (w 0x70c21f87610de2 0xd7c7684e8197b2 0x23341c28e2c9da3 0x10fc24c84d708fa) (w 0x50c0e1812b0dce 0x126426b8049023e 0x3a0440b4f1787c6 0x38b240bc1c30e6a)))) (q (q (q (w 0x205e40b847d071e 0x38b6468845b1e2d 0x1d640698bef0811 0x11f421f87650dce) (w 0x3a060248c750d02 0x3a0471688171069 0x116c0a181c31e2a 0x234426b8049096e)) (q (w 0x205e24c84b907c6 0x1b943738ebf1d79 0x38b62ae864501a6 0x914147836f0761) (w 0xafc11582070496 0x1bc42b58ed700da 0x1d7c322873d0e42 0x383420480d30eae))) (q (q (w 0x135c02481c31c5a 0x143c28687eb08b6 0x50c24c843909e6 0x10fa1b7c3e311a2) (w 0x116c0e1873d9166 0x12e41f18049096e 0x23f457348b38932 0x38b606f885f10c2)) (q (w 0x109a78ac0df15cd 0x307c1d74f178b86 0x6a40d0816702f2 0x1b641c287710a3a) (w 0x38b409588cd0dca 0x142c08f81430386 0x126426b804908b6 0x11fc1b783e311a2)))))) (q (q (q (q (q (w 0x12dc25c836f1166 0x135c0a188d1102e 0x3c5c42041798932 0x1cf41ff84011167) (w 0xf7c0a181c302f2 0x234426b804908b6 0x12e440b836f07c6 0x1cf20bcc499096e)) (q (w 0x22e278cc0490802 0x1fda78dc3df1e2e 0x50c0e18f191e2e 0xf8c1ff845b07be) (w 0xdbc468849909ae 0x12dc40b81791486 0x1f820bcc4990972 0xdbe2b287cb177e))) (q (q (w 0x58408380790f35 0x6f45df8cab02ba 0x1594468811f102f 0x3c764ad855a9e33) (w 0xe9c0a1836f1e32 0x3c6657787e286df 0x3c7e3f483a71da5 0xdbc521850d1d02)) (q (w 0x47c0a181c302f2 0x116c28584d711a2 0x126425c83e3096e 0x34c0048d7e82f3) (w 0x5e42f085df0c8a 0x12e40a181c307c6 0x234424c84d70092 0x10242c7864482f3)))) (q (q (q (w 0xdbe21c84f31c0e 0x3ac477581b500d9 0xdbc4d0851d0802 0x1d5438a86f10eea) (w 0x1d4c3a8874d0e2e 0x33341f380d30e96 0x135c024845b0386 0x18da378c8d10932)) (q (w 0xac460547758b96 0x1bc400f80270462 0x81a378c7d70fc2 0x9ac390822b0b26) (w 0xd7c23e86a7087e 0x31d434082450572 0x2f64378850d1e0a 0x135c024845b0386))) (q (q (w 0x1f82378c8d10932 0x1f8c3eb850b196a 0x4ac66646f18de2 0x3a062a08daa9aff) (w 0x12e43788a430f89 0x39ba378c499096e 0x7c0138f219cfe 0x143463a847d1342)) (q (w 0x142c0e18d510fc2 0x126426b804908b6 0x3c643eb87cb11a2 0x47c3e586f10f9a) (w 0x126425b84b911a2 0x12422d8d7e8de3 0x23446bfc1c31aa3 0xc8278cc49909ae))))) (q (q (q (q (w 0x3c960fe8f2385d6 0x3c1a793c11f106a 0x1c9c392820706de 0x307c3ae87230e32) (w 0xa1c7938bd90572 0x7c0138231045a 0x116c0e18f190006 0x234424c84d70092)) (q (w 0x47c716883486df 0x212c65a883e9e0f 0xb841904f199092 0x3ca627986451e4f) (w 0x6a452a83870341 0x1dc437d851d0142 0x70c39a843f125a 0x164477684528df7))) (q (q (w 0x59c0d04453845a 0x1c8c28e81a9070e 0x100476b87190ee6 0x114c79486fb08fe) (w 0xa1c024811f0932 0xae415f822d03fa 0x7c0138f070462 0x116c28588d11afe)) (q (w 0x1bee1b7849909ae 0x3bca3b8ced31069 0x1dce286892d069e 0x1c8a6bfc34f1dcd) (w 0x3b5c38c877f1dba 0xa1c15c87730802 0x7c0138231045a 0x47c3b88d5108b6)))) (q (q (q (w 0xdbc37d8a430092 0x135c25b84b90386 0x50c0bc88d10932 0x1c542c8868c86df) (w 0x34c27987530c8a 0x116c66689a107ce 0x2b9453646fb8092 0xac478e81bd0796)) (q (w 0x1bec3b8c0270462 0xe9c468850b023e 0x1bee24c84d70802 0x13cc322858f1c0d) (w 0x7c77189a101a6 0x12422d84010df6 0x1bee468849909ae 0x1d4c38b87151dd5))) (q (q (w 0xe9c3b883e70e96 0x12422d850b023e 0x1c5e0958ee28e2b 0x12422d86fb0e2a) (w 0x1bee468849909ae 0x1c567918d931095 0x37ec386812b0db1 0x70c117822d004e)) (q (w 0x1c540fe87170092 0x12422d811f0386 0x126426b81c30df6 0x39fc20446fb91a2) (w 0x1d944d08759004e 0x135c0248c7508fa 0x70c78f88d10932 0x1434468845b023e)))))))))) (q (q (q (q (q (w 0x3c7a38bc1430df6 0x7c4d0847d18ea 0x1bec521850d0e2e 0x50c0e186f106de) (w 0x12dc25c845b023e 0x5e4468849909ae 0x230c65a8ee086df 0x126425b850b17aa)) (q (w 0x5e60bc836f114e 0x24b21b7c6e71d3d 0x1c9a378c4010402 0x23ec3f146fb9812) (w 0x2b5a38bc7cb0fc2 0x8642d4477181be 0x23ee09980168eff 0xc7c1cb839b04b9))) (q (q (w 0x14547184a6d81be 0x2f9a56bc0fd0a1e 0x8c1184ae58036 0x3945764be78036) (w 0x23440bc811f0cd2 0x8c7904c098d86 0x31d475a847d0036 0x217c28b85130a1a)) (q (w 0x50c0e188591812 0x126426b804902f2 0xe3c77f4c0991a2 0xae4393871b1dae) (w 0x8c5f3822d0566 0x2c8a6a8c0490036 0x3544724817d0306 0x70c6048bd517b2)))) (q (q (q (w 0x135c02481790286 0x30ca0c1c8d10932 0x3ad4190801b0046 0x38b428b8c0985d6) (w 0x364e468811f0a16 0x3026468811f1811 0x307c11780b900d9 0x6841c58387040e)) (q (w 0x2b5c23a847f0802 0x2437687191d9a 0x6040bb86dd0dca 0x70c60480fd02fa) (w 0x126426b8049019e 0x177c3224c0991a2 0x170c5fe4e7f8bc2 0x60c6048d929d3f))) (q (q (w 0x31d20c1c1790286 0x1ffc289850d1dde 0x8c11680490386 0xbd40bc8eb50036) (w 0x50c468849909ae 0x60c0bc80e51786 0x12cc54f4ed385ea 0x34a43f04a9f8932)) (q (w 0x3b4c28b8a9f1dbb 0x50c4688183023e 0x60e17a817901ca 0x1f3454fc1a91d61) (w 0x3c940e24eb18fb6 0xbac18881cb02be 0x3ac4072811f0cd2 0x9472480cf0dca))))) (q (q (w 0x1240e18183096a 0x5e4468849909ae 0x1c9a0e2c14305ea 0x233c5cb8369052a) (w 0x217c758ca3f18ea 0x1b9436f8ecd153e 0x126426b80490012 0x39240e281c311a2)) (w 0x33c0c184b5004a 0x50c0e182f502f2 0x234424c84d70092 0x38b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,80273342496796),(44,13825794191),(97,15089819494550180372486),(111,235),(130,207993875794555023565875363844),(140,116560313385109),(142,1031423831812808851),(161,6198651001501764984857),(162,4612176961917619044372),(173,720660063086346375),(181,3357577669831729274895),(188,3407744426338527382975780057587732),(193,30077191163920478926955947063660683305),(225,548888),(226,31905143430962482961279132623457394729),(227,129757942767785),(228,184665178586120209),(236,454892702778163205),(237,10773132750418941878276),(238,10773348923201055662084),(239,10773348927599370608644),(247,8707908163811694452869),(258,1324083581899038726),(259,1324114368627269638),(261,127006881996969),(264,1040456870329131143),(284,382835107062489096),(296,1806001728584532012),(299,7859209275848755560580),(301,91819959591047),(317,810740302977540228),(338,1067410293070250020),(356,139103925969041),(362,9003002017000365129797),(372,1842004136921817106),(388,118208238657671),(389,103366241058964),(394,1139516820744831124),(439,1416241615450584450150274533054819426436694020),(440,1053948428361834670),(460,1148546560793501868),(463,1148557008905445536),(486,80273342496835),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(498,1459212463857246212),(499,1459221259950268420),(510,1026937276964839556),(515,1468220762757849094),(516,1468229558850871302),(524,999917328668999815),(527,1035945575865442438),(529,1062975419496824969),(542,12839492380485755699228),(543,15053020595190753755202),(545,112709740839044),(547,69823350833181),(548,113809252466820),(550,604186074354943536044875022504),(551,120406322233476),(552,968391028141875336),(553,257521754969624567618824372230),(577,38387453479846891496267846),(578,125908847091925),(599,981902380739747986),(609,125359158239381),(612,120960574849172),(616,140204712829076),(635,52232909922324),(639,9003029042996780351666),(657,222108194734179),(661,140204712829133),(687,213861857525859),(689,15436906723),(692,37782953708079925550268453),(705,1062977070777794724),(707,9335115476717939490980),(708,1071984270166614182),(719,129757875667111),(721,131404995559591),(736,16712106215),(740,2040037),(748,2039977),(753,572025879535263803),(754,68726725271643),(755,69823350931504),(756,144297005627674727207321776929832091926532),(760,1639378441399468108),(761,1639370194458083372),(762,1639378441399271468),(772,1135037413527748780),(776,1648378493358686254),(777,1648386740299874350),(787,1144045712428351662),(815,9335178535360133562461),(828,16712007909),(830,2040052),(838,722988418703555085364703068164),(862,139104060407996),(864,382838957635182617),(876,1751936540138848260),(877,127008962699430),(878,1769950938648330244),(879,1787965337157812228),(880,414377898519330836),(881,1751958533056086060),(882,1823994134176776196),(883,1842008532686258180),(884,7748447747163028619411),(887,3252489),(888,144296839210555928168030771995941166981159),(890,3350797),(892,3318031),(893,32040297616812779986280454),(895,3252501),(897,3318037),(899,3350811),(901,3350817),(903,3252517),(904,3285285),(906,869285997614972980),(907,7121127828872801714200),(909,3252519),(910,3285287),(912,3350823),(913,1769972931565568044),(914,1787960941393371154),(915,1783483730447679532),(916,120897083408414749952999442),(917,1819512527466643500),(918,1842030525603495980),(921,1819486138784964626),(922,14352044320389790793794),(923,14499618272979467206722),(924,14794766178158820032578),(926,2150158273491163044391430826016772),(928,307041168638452088749129302044),(929,3350845),(932,69823350833177),(934,3252549),(935,3285317),(936,3318085),(938,3187015),(940,3252551),(941,3285319),(942,3318087),(944,14942340130748496445506),(945,218259904036963),(946,14610298737421724516418),(947,815235655193903188),(948,139100369068205),(949,15053110685878018850874),(952,1139548706582134934),(953,1393940871248974846132462415720593529950797852),(954,15839568048),(956,3318109),(958,1148557009576632508),(959,1044962122311188615),(960,80273342496875),(961,756685010740740136),(962,1026900988382969956),(965,954843394345042004),(970,864771401797632064),(973,1134987379439861884),(974,1143994578694602878),(975,963850593599782998),(976,1035908187637710950),(977,684627416702812184),(980,792717656788680840),(984,17114833103),(985,657604719426961424),(990,981897982155816976),(995,14899421329),(999,990910129817165977),(1000,810728206269186100),(1006,959354691828908165),(1010,139103791849648),(1015,1053969319149797526),(1021,35738154827793),(1025,1098994319703179412),(1026,544992186539229222),(1027,139102651064468),(1028,106114684674208),(1029,544996034964398118),(1030,544992186538844167),(1031,761196308224704645),(1032,118208238657684),(1033,9335097462319832539309),(1034,139095536541757),(1035,564567155955470666312296087676),(1036,140204712976574),(1040,579421832369791276118457778311),(1046,8412674663849263308932),(1052,3984965149811403989012),(1058,139102651064516),(1063,15503401095),(1069,118211594215559),(1074,139102516314246),(1076,864775251229179968),(1078,3984965149812410720297),(1080,3837377668281373466665),(1082,5704802357),(1083,138542827675701),(1084,2150098844208105591415719610859524),(1085,139100368961684),(1086,1116972980930379896),(1088,2150098844208105591415721020260358),(1090,15369674888),(1095,139102651064453),(1102,122060220448918),(1108,97867675459607),(1113,891820490439311412),(1118,12752167078),(1120,35738289045529),(1122,468429893160902701),(1126,12752167062),(1127,69827377741886),(1128,51682885672982),(1129,68726255427661),(1130,69825297276990),(1131,1040440378728456328),(1132,1148536116574019782),(1133,73752887527039390570430612),(1134,140203706269907),(1135,51682885394454),(1136,1148557009576886492),(1137,1148557009039884501),(1138,50583374045204),(1139,69827377725500),(1140,14430101654),(1141,117112082702469),(1142,1067469668241670228),(1143,134702322122872),(1144,495453140528439366),(1145,1148557009576755388),(1146,990909030104211609),(1147,14227628085),(1148,13540387581146570522690),(1149,689133765914558492),(1150,1148557007965823149),(1151,1049444273005002792),(1152,9335151507164830122180),(1153,9335151507164830122197),(1154,127008023134358),(1155,2072825),(1156,572017632124526614),(1157,106115624304809),(1158,134154714497229),(1159,1148557009576886460),(1160,1053968221315735687),(1161,9003056068993060544676),(1162,249),(1163,9261116804849248575636),(1164,689132662241525788),(1165,1053948428160475305),(1166,120960574922900),(1167,106115489931424),(1168,6198795141428650868776),(1169,136905640345652),(1170,139103590645948),(1171,139104663568468),(1172,139104663273524),(1173,9371635122109512581172),(1174,262470492037476332793191841836),(1175,1148549312323993772),(1176,139104663568436),(1177,97867877499015),(1178,1098995419684708499),(1179,118210855846020),(1180,1148547662922252463),(1181,1139548159443738805),(1182,134704604430486),(1183,125908847075538),(1184,140200686010518),(1185,8560185559446818193543),(1186,104464947265671),(1187,1117012568181407864),(1188,76473561155696537263022254),(1189,105007722922016),(1190,134153036538004),(1191,1802335),(1192,1053947328648847525),(1193,139102986543292),(1194,1040440926672175236),(1195,104465350074518),(1196,140203437580460),(1197,810736453880905780),(1198,139102985756733),(1199,47834460618772),(1200,139104194724069),(1201,562985691710398512),(1202,139102919516314),(1203,1139548161054449852),(1204,16980361421),(1205,46733808001044),(1206,127005405552775),(1207,1144045712428294318),(1208,130857454641349),(1209,128656216727712),(1210,139104060407987),(1211,140200685936800),(1212,129757942751401),(1213,139103791587497),(1214,69823350931481),(1215,1143998428126150782),(1216,1044941227764793480),(1217,106114214838408),(1218,563017029805056029),(1219,720660063086346385),(1220,121508719468666),(1221,1044961022799683748),(1222,9003029041897000100018),(1223,127557644689544),(1224,45633759518740),(1225,274854729019115366590001463342),(1226,69823350833184),(1227,140204713033950),(1228,1182079707477549035912689670677829907248103428),(1229,1393962650317358500624415881583126218140696582),(1230,1139539361270243502),(1231,69827377741889),(1232,262473514794756239832709087236),(1233,563007134804353069),(1234,136901345706132),(1235,76473561146694288360972484),(1236,1098977826827305021),(1237,3837386693623106936873),(1238,563007134804648013),(1239,1126034062429536443),(1240,604186074354943536038968729682),(1241,3837377660034230853670),(1242,9408893424369824768150),(1243,122604070346817),(1244,8560104498502420471974),(1245,16712007861),(1246,563017029805154357),(1247,15973810349),(1248,9298230998519359766732),(1249,140204578291884),(1250,562985691106377760),(1251,1067421839351357493),(1252,98961750958101),(1253,130300517498972),(1254,106115489980583),(1255,184665178586136593),(1256,83015275585556),(1257,563017029805252677),(1258,127558717866117),(1259,134153036538020),(1260,106114617516182),(1261,8634116660276118233255),(1262,105011884277870),(1263,1099004215777730733),(1264,67623992074260),(1265,4612100396326712680473),(1266,1148548761762357311),(1267,563009333223923732),(1268,4612172464368527114300),(1269,68725651431484),(1270,617028885024022548),(1271,382843355278901268),(1272,1098981675319574661),(1273,1098977826827509908),(1274,382835108740366361),(1275,9335097462319832473764),(1276,69825297104947),(1277,47830903496724),(1278,140204176163009),(1279,414377900465430553),(1280,139103590383803),(1281,1126004373065261210),(1282,81915763957782),(1283,140204713033918),(1284,88516524711956),(1285,8560320698775009263749),(1286,238708374114467845),(1287,68725651243059),(1288,563000534983155732),(1289,454896551270359060),(1290,1126034062429560979),(1291,1040437078246555688),(1292,98410317651988),(1293,87971199107093),(1294,382841706011574301),(1295,81919790981202),(1296,562985691106394148),(1297,122060220833942),(1298,140203236565207),(1299,92919471218836),(1300,109411541114962),(1301,292766963879641105),(1302,864759852227338293),(1303,76171329511625752231428244),(1304,8634058124478226268212),(1305,14898929697),(1306,120960573808661),(1307,1098996520874180756),(1308,562985690770677785),(1309,122604070322241),(1310,69827176357953),(1311,572025877857533981),(1312,15369044101),(1313,562997787881611284),(1314,562997787881807901),(1315,959370086870941849),(1316,4058752127208035762198),(1317,110016861820443817507520556),(1318,562997787881611289),(1319,108312164229252),(1320,139103925969056),(1321,562996688168656916),(1322,262466865186185465618499870747),(1323,139650863194285),(1324,117657945956485),(1325,16443228326),(1326,118211594543302),(1327,14698602694),(1328,118210788761747),(1329,14430027923),(1330,1117010915222388856),(1331,77077654945958849548648596),(1332,680061137596874760),(1333,140204511518913),(1334,106114818867350),(1335,128655814000800),(1336,1148546560793419936),(1337,9003038032051945513128),(1338,13356122247),(1339,74962403673991224975474808),(1340,314470321470415540720478142508),(1341,1818717),(1342,391859901187923993),(1343,1071984270167023791),(1344,8486470663286946070681),(1345,2150190453584401461496005454520324),(1346,9002826357370088792197),(1347,128655813943456),(1348,16980222112),(1349,4612235513113438691357),(1350,14430101664),(1351,8486358055704008655001),(1352,1040455769877504071),(1353,105011884302430),(1354,1144052858179518559),(1355,87971199107205),(1356,117107921231941),(1357,106114818891936),(1358,104465551376407),(1359,122106193731505510781624349),(1360,127006345150639),(1361,131400163344446),(1362,140200686010534),(1363,103366240837765),(1364,1044962122310475847),(1365,70125003204989991062126724),(1366,139105000005820),(1367,69827377684542),(1368,1044962122310688903),(1369,1116976830361927800),(1370,117110136438931),(1371,990909030104211589),(1372,140204511650014),(1373,968391031027835033),(1374,15973785776),(1375,140202162569366),(1376,130618134431408136),(1377,127005539614855),(1378,9372080980673323565141),(1379,125355601207437),(1380,1144019871287713966),(1381,9408965481964265341062),(1382,1135012671898640556),(1383,1031423832416747653),(1384,16040476847),(1385,140204712542383),(1386,12148138134),(1387,2150165700526935801809428260470790),(1388,13154451527),(1389,495453140528439334),(1390,108312164221061),(1391,140202162667670),(1392,572025877857574941),(1393,11946737727),(1394,468396903785209861),(1395,1148546559988039830),(1396,468430992873930790),(1397,69827377684545),(1398,9372044973318794821780),(1399,140200686035094),(1400,1148557008905412789),(1401,1148548762568237233),(1402,127008022667411),(1403,127005338443912),(1404,2039989),(1405,15503769736),(1406,104465551253639),(1407,139102516641940),(1408,1139539361538744494),(1409,562996688168853533),(1410,138551150149807),(1411,1044962122311188649),(1412,140203236270255),(1413,1071984270167023814),(1414,9002970490149545255045),(1415,69827377872958),(1416,15503261831),(1417,140202632265900),(1418,9335083946570866393257),(1419,76171329511620254471864468),(1420,130857454837965),(1421,1148546562806874247),(1422,9335178535360200933549),(1423,1148555906575147156),(1424,1148546559786713238),(1425,69823350931488),(1426,292763116058705949),(1427,47834259308569),(1428,13288939656),(1429,571992890360987677),(1430,17282012711237326575327518455906025508),(1431,1148547662922703024),(1432,14942340133497879494722),(1433,1044919236324032644),(1434,117110136447109),(1435,1098977826223325317),(1436,1139510222869659781),(1437,98964435640381),(1438,950352440175247492),(1439,17114562767),(1440,1148546563343458440),(1441,1148544910586355878),(1442,756688860172288040),(1443,810732055700734004),(1444,9261305965378909757502),(1445,103908211294240),(1446,76473192193778621430956192),(1447,17614319690374701526303005923556532261),(1448,4612172464368527310884),(1449,262468981064678267941168398340),(1450,382843355748802580),(1451,2040021),(1452,2150190453584585897409895756611588),(1453,140204712902846),(1454,9335079442970970595496),(1455,38387453542906633537437732),(1456,138003139313814),(1457,144131132672245765),(1458,140204510666847),(1459,140203303493808),(1460,88520819679252),(1461,139100838273117),(1462,46731391868947),(1463,77078171589914098054824056),(1464,4501496501875354673202),(1465,1139544860908814523),(1466,307041168527758110209454997532),(1467,468430992672219143),(1468,139102516822221),(1469,15053034108739421585474),(1470,14942159953224739758086),(1471,981897982156210240),(1472,1144034165945630846),(1473,121501739794452),(1474,69827176415291),(1475,14647097636780345917465),(1476,8560081978854747472005),(1477,9371914346387263750270),(1478,16912310332),(1479,117268165960611931365933084),(1480,8389484636),(1481,97926090784100853938855945),(1482,68725651243067),(1483,68725651234845),(1484,69827176046639),(1485,6174711875),(1486,69825296998447),(1487,37480722203628425615786028),(1488,3984965149810598518789),(1489,127008492937429),(1490,999905232296067100),(1491,3099395315889445421062),(1492,58830852235300),(1493,140202632290485),(1494,468430990793400358),(1495,1135025313731870844),(1496,68725651152941),(1497,68725651284027),(1498,468430992873758767),(1499,382828510462550021),(1500,486445941273698340),(1501,262473817100029646078455365636),(1502,7121258459652959666300),(1503,9335079442971306139816),(1504,756651469326983189),(1505,139101174407316),(1506,140203303690416),(1507,486445941273698372),(1508,9683496604854182252543147880195922846789358632964),(1509,139101174407332),(1510,140200686092464),(1511,468429892825489444),(1512,9335043396581295685780),(1513,37480722140567033904218156),(1514,8523702366),(1515,69826371149918),(1516,69825297129531),(1517,3837377684775725842509),(1518,134702322122836),(1519,19948161548430509430849540),(1520,140203236540631),(1521,468430992873545735),(1522,19647221428669554555518988),(1523,468400752277233669),(1524,572025876515348512),(1525,207994783005536658841307095046),(1526,108312969494662),(1527,549495786166698034),(1528,68723839295520),(1529,1026940575633997924),(1530,3837377657284981891077),(1531,127008023158934),(1532,35737349513248),(1533,76170185763930494244798588),(1534,1148545463832068262),(1535,122604070346814),(1536,1040435979473830023),(1537,427876601364160532),(1538,140200686034967),(1539,125906229469332),(1540,246381715521481437341667881727837694263317),(1541,16980418736),(1542,69826370846779),(1543,1040424433796546693),(1544,140204712566957),(1545,131404458352762),(1546,8634058129426028748932),(1547,269902968788186869195566759980),(1548,33551602663459632861003820),(1549,12064648055249806393410),(1550,68725584339004),(1551,14905446628855839596585),(1552,127558852821167),(1553,981902380337037398),(1554,106115489988783),(1555,62266173747773407411372166),(1556,140203236507863),(1557,14430126215),(1558,117111747297416),(1559,1148557008905683125),(1560,292768064599228445),(1561,752158315127275528),(1562,50583642480708),(1563,1148546562739675308),(1564,563017030409265229),(1565,17114652848),(1566,140203236368577),(1567,131400163344478),(1568,127558852731016),(1569,15503909000),(1570,544994935452770340),(1571,12752216230),(1572,761196308224721044),(1573,1139548161054310573),(1574,9335178529859219923118),(1575,8634058124478226407589),(1576,127558852665510),(1577,906210193757602914019672703014),(1578,128655813984433),(1579,14899929235),(1580,106115489857681),(1581,1012666085185398941849200246788),(1582,959376134184804486),(1583,118211795656837),(1584,127557107253381),(1585,127008492937366),(1586,15570878597),(1587,1044960472104272070),(1588,9002970490152766840979),(1589,108864805724295),(1590,112713230516357),(1591,112713230590085),(1592,14899929223),(1593,1040453574142902404),(1594,69827377872990),(1595,1148556459015700687),(1596,981902380201853007),(1597,4362461201),(1598,562985690770808864),(1599,562996688168656921),(1600,4021863141561068068946),(1601,3837386693622905561120),(1602,14227832899),(1603,1468220762757849127),(1604,4021840609817492029444),(1605,269901155104287026273338302525),(1606,906210193757602915668940144678),(1607,1044928033423687729),(1608,122601385639958),(1609,792721505079378053),(1610,292766964148019217),(1611,104465551450281),(1612,116004651442196),(1613,454914145603756037),(1614,14765531289),(1615,563017030878896181),(1616,981902380739747991),(1617,7527064310176652861582),(1618,1035950524204638342),(1619,54710092164230799651012648),(1620,13745371881480),(1621,99516540985477),(1622,122604070322238),(1623,9335178535359261147297),(1624,122601385640006),(1625,139102516707476),(1626,140204712960220),(1627,139105000005852),(1628,121504558719036),(1629,1148546563343655089),(1630,127558718431408),(1631,97866803740807),(1632,122060220809369),(1633,815239503753126021),(1634,118210788901017),(1635,950343643813716100),(1636,8117526758670581694612),(1637,87971199090823),(1638,30225949706249592599789572),(1639,262460819671553603842240454660),(1640,73752887527039391577047172),(1641,959370086871089300),(1642,9003056068993060610221),(1643,9003074085041173471396),(1644,116004785676310),(1645,8117526753722108256404),(1646,959372833770766469),(1647,1148546562739552428),(1648,1035953266741813289),(1649,8486529173794392449040),(1650,69824827367449),(1651,1035925232349929606),(1652,8486358055153648713862),(1653,139104060350652),(1654,106114617499709),(1655,73751153519582910117224530),(1656,563000535318634528),(1657,1139516820744937641),(1658,9224471042172816867506),(1659,4464575992129231691817),(1660,1098999269653364869),(1661,9002898420463094104198),(1662,238708374383042582),(1663,117111277101189),(1664,1067480670338187462),(1665,125906229428372),(1666,15369183365),(1667,2398355985747239239697),(1668,1071984270166999247),(1669,1148545463832297679),(1670,544991084745760809),(1671,1031427680908943508),(1672,5839020054),(1673,17114456254),(1674,3837386660635610390535),(1675,70126147096801536703266948),(1676,92919001432212),(1677,981901280825409620),(1678,125908377288852),(1679,127558852731013),(1680,129757942751377),(1681,9335097461769137340592),(1682,139102516822164),(1683,69823350874141),(1684,106113140965524),(1685,1098995421161300116),(1686,292768063391268881),(1687,1076417492459208774),(1688,117111747281044),(1689,9224471041622993944754),(1690,35735805804552),(1691,122060220809351),(1692,1000283964893958988116212998162),(1693,9335178535359059960005),(1694,68726725238869),(1695,130857454346385),(1696,81917643235378),(1697,292763116192899092),(1698,139102651064525),(1699,127557778342023),(1700,139101979844796),(1701,125908376780947),(1702,17114521760),(1703,35738289143833),(1704,172881056776384242542701287721652147363845),(1705,1139516820744904864),(1706,92919471218838),(1707,968373436022988947),(1708,17114562775),(1709,8560158541147924627616),(1710,130857722962095),(1711,999917328669024391),(1712,118211392774279),(1713,8560140525649903517832),(1714,1148538865957093530),(1715,87971199082632),(1716,8191322758109002350724),(1717,69827377520690),(1718,1139544861982818515),(1719,108864805740677),(1720,47833453633555),(1721,16712106153),(1722,127558718496966),(1723,15369674950),(1724,125908511531215),(1725,1062977070777794597),(1726,1062977069301235887),(1727,68726725025851),(1728,122601385664537),(1729,1044962118485704840),(1730,122060489285782),(1731,125908376821907),(1732,140203236507859),(1733,10738671751),(1734,47834460635158),(1735,1044961020786090148),(1736,1076487869727162564),(1737,17540038036930896838713502354824534501836542115861),(1738,139102516822212),(1739,7084364959959796064320),(1740,140204713017557),(1741,127005539770518),(1742,14161526934),(1743,959366238378950809),(1744,887308094182588581),(1745,1044931332160127112),(1746,88859885128367218314510342),(1747,127008962560169),(1748,83019436843090),(1749,981897982155882520),(1750,959366236768223379),(1751,1148557009174216876),(1752,5071132296680644998482068432421015),(1753,76473782561669116780339374),(1754,29139004497942),(1755,792726454290980997),(1756,792726454291046533),(1757,563017029805056045),(1758,9002826357370961207429),(1759,69824827506713),(1760,51682885672985),(1761,122060220711065),(1762,9408979022453182972082),(1763,69824827367446),(1764,139102986346669),(1765,127006345150633),(1766,1148557009576820836),(1767,1031423832416788613),(1768,140202162200721),(1769,1324083581899038729),(1770,105007723020320),(1771,106114818891945),(1772,562985691710226461),(1773,118211594469529),(1774,118209446748295),(1775,292749920375586836),(1776,35738289143837),(1777,68723839320093),(1778,423386199231766547),(1779,140202162569369),(1780,1044928033289609351),(1781,9371914347487110922366),(1782,9371702663459204046949),(1783,103912372183072),(1784,1139510222869700741),(1785,116560313360519),(1786,73752592523266994566766726),(1787,563017029335531597),(1788,163423802254450952530827460612),(1789,10773348927599706152964),(1790,968373436425642131),(1791,106113140949128),(1792,1044931881915957401),(1793,1148544911525953705),(1794,15503941847),(1795,69826371084375),(1796,69826371051545),(1797,50033618206745),(1798,30830486412040401280090116),(1799,999887084045639700),(1800,2576128491667288936085707345477676),(1801,47833118089224),(1802,963887431466909782),(1803,262463237744553761983627837444),(1804,5476483349289677751891024563798022),(1805,1071984270166507670),(1806,8412679160296561352741),(1807,901257829137551587253078556713),(1808,9335183033457907671190),(1809,130857454379173),(1810,860223266982592544),(1811,19948751844240868136501252),(1812,32038674249289998237229062),(1813,16980582569),(1814,66498004443762913459535936),(1815,139104194724045),(1816,262470492037476332790507159556),(1817,139103792046256),(1818,454892702778335252),(1819,69821960097858387293913112),(1820,1044931881915957381),(1821,954809304047886357),(1822,116551789518869),(1823,122060220833945),(1824,262471399174598936929398964252),(1825,47833118089236),(1826,105565801316527),(1827,14647012045846229434372),(1828,163423802254450953630540414980),(1829,1648378493358686257),(1830,562996686692458525),(1831,9408965508356302946476),(1832,120960574496901),(1833,120960574865541),(1834,14765531281),(1835,382835107062530056),(1836,3726656680787848798228),(1837,414377900465627161),(1838,12752142375),(1839,1310813),(1840,69827377856604),(1841,69827377856572),(1842,90713736257556),(1843,1463728156904374316),(1844,1071983720276967590),(1845,382843355748802585),(1846,118209446723737),(1847,262474119257666047147430658054),(1848,1310815),(1849,1035932379846656168),(1850,454896551270432809),(1851,32989308690468),(1852,118208238657672),(1853,572025876515299353),(1854,1643872141999194156),(1855,7181320242),(1856,9408843893572164059160),(1857,382838957232390169),(1858,3837377684775725506565),(1859,4464575992130506661895),(1860,1010197459362780703868869771330),(1861,103912372183065),(1862,15089828501747556081668),(1863,68726724976693),(1864,4021845109568224796722),(1865,108307734503444),(1866,14905541226988472623148),(1867,292768064666312721),(1868,563017029469773901),(1869,105011884302423),(1870,990909025943101573),(1871,140203236311206),(1872,13288939673),(1873,2398315442904628437009),(1874,554003234286264358),(1875,468430992672546863),(1876,119989023840511190087385094),(1877,391835709247488007),(1878,864737861994487829),(1879,98531291680769657035685929),(1880,980486899120957393867513700381),(1881,175807434773135138068101242884),(1882,232759024658408804971605827588),(1883,292768063861006357),(1884,1026920229299519588),(1885,906210194384828244073138995238),(1886,14905261974123822055442),(1887,67793183675686473214771921759121055785),(1888,572025878461669447),(1889,572025877991931983),(1890,307041169708493860410606764060),(1891,12839492372788234780700),(1892,21193959383124551851232553808641465355273320431620),(1893,6612323053149729590709282486427670),(1894,1801498680323637266),(1895,14765260895),(1896,563017030409134125),(1898,1819488887564034066),(1899,88859885123832280323784710),(1900,9335007370533055692946),(1901,999887083911397444),(1902,9298028290351001731096),(1903,3837242545447534395399),(1905,30225949706249592599814150),(1906,170158797759884624772029103481517429342252),(1907,68726724984891),(1908,999905232296067179),(1912,3689691126247949647876),(1914,105561505751093),(1915,549493036112388155),(1916,310765968152494085),(1917,292763115253374996),(1918,3726535066004918345748),(1920,810745250981388420),(1921,110016824868395679249367060),(1922,314474552378742798596153229356),(1924,1837536825003573292),(1925,19949416080169151068422148),(1926,1010197460063806521014512951362),(1927,79328117714731251028505786785693058710411083075616774),(1928,454899300049461268),(1929,95509714830349899919646748),(1930,140199880654998),(1931,15503769796),(1932,8117378109642684268596),(1933,1144023165459808325),(1935,869277199910731804),(1937,12148064406),(1939,11141300275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755958,get4 s2755958 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755958 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f0a769c2b50e4d 0x71417a817901ca 0x1f6c75887e09dc3 0x3ac408f8d289d63) (w 0x126426b80490dbe 0x22fa758c1c311a2 0x3ac2775c5db1cc2 0x12472481c51dc2)) (q (w 0x33c25a84d7004a 0x50c0e1849911a2 0x60c17a817901ca 0x7341ab83048307) (w 0x8c41d489f8838b 0x7c0138303060a 0xd2449287d69d63 0x8ac14987269dc3))) (q (q (w 0xec436682fd06ae 0x1b7c3728c1f071e 0x3bb60e1810101de 0x71422d8eb106dd) (w 0x1b9454f436f8972 0x1240e18d511c92 0x210c41a8bd9019e 0x135c0c1814302f2)) (q (w 0xc1254fc8d10932 0x2e126a8c1cd04c6 0x2e743934b858d12 0x1a1c21f4b9d9aa2) (w 0x3ac636686cb08fa 0x8c432088c51dc5 0x1c9c0e68303060a 0x2e145ce8eb10726)))) (q (q (q (w 0x1b7c25b84b908b6 0x126426b80490dce 0x2f545cec1c311a2 0x3bbe49288549dc7) (w 0x1b34343847d1d89 0x1d441f34ef38d96 0x3bfe50e8ef31d2a 0x74c0e683491dde)) (q (w 0x3b8c17283030602 0x2f5434d84d70386 0x12dc25c845b0a16 0xd244924ee38932) (w 0xf8c1b7830510aa 0x142c771800303a2 0x1240e184b70972 0x2f54468849909ae))) (q (q (w 0x3bbe07f87ea9dc7 0x2f547778bd91dd9 0x234424c84d70092 0x3b8e0a18a9f1dc6) (w 0x3943e5811f02b9 0x172c2134f0791a2 0x1f2c4ad8f069e3b 0xe9c0c1814302f2)) (q (w 0x3c0c41c4f079dc6 0x1e3c1f38f0383a6 0x1240e186e70ea6 0x116c34d88d109ae) (w 0x3c8624c84b70972 0x7441f18ee10609 0x12e4468812b1e42 0x3b8624c84b70a16))))) (q (q (q (q (w 0x3b84790c0ff0f89 0x37c5374ee18286 0x3c960de815894df 0x12d4436881510e1) (w 0x294606f8a50902b 0x2e45ef4f29837a 0x3b8c7948ee09e57 0x6f450d4ee19e0e)) (q (w 0x50c0bc87cb153e 0x60e468811f0306 0x116c26b8eff10bd 0x2f5424c84b70972) (w 0x14341a98f049437 0x2e7417283011436 0x70c0e881d3039a 0x12dc25c845b09ae))) (q (q (w 0x3c1250dcbd50932 0xdbc42f850d06ca 0xc0c18282e505c6 0x1240e18bd51436) (w 0x12e422d88d109ae 0x23421b7c499096e 0x31d445f4a1b8256 0x143c1b64a9f8bba)) (q (w 0x3b5c2c986f118ea 0x1c9c371871b0e76 0x8c417182871aa2 0x7c1818305045a) (w 0x234426b804903a2 0x126425b84b908b6 0x164c50d8b9c8b27 0x2a7c0e1836f074e)))) (q (q (q (w 0x1d9428684fa86df 0x31d46fb819908fa 0x217c0ccc681119e 0x1b7c54f8b851dda) (w 0x70c024810101de 0x164c0cc8edc8b27 0x39408080ef0dbe 0x12408f81c306de)) (q (w 0x2a7c468849909ae 0x60e0a18ee10306 0x1d820cccbc30f95 0x27e43638ed508fa) (w 0x3b5a1b7cbd50c7a 0x8b439386f10e36 0x1a2419486ca8b27 0x16ec30a8b0a9437))) (q (q (w 0x7440e98ccc953f 0x1245cec45b0386 0x31ec5ef82309bef 0x1b7c3728727183e) (w 0x386276ec0490386 0x164c37c843909ea 0x307c15f83a9075a 0x7c1168231050e)) (q (w 0xc0c18282e31dba 0x116c0e181c51bee 0x1a8c2fa46f98092 0x1e3c6668839118a) (w 0x12dc25c845b0dce 0x234424c84d70092 0x37de1818641060a 0x1cec287850d06d9)))))) (q (q (q (q (q (w 0x354414386e30b26 0x37dc00f822d0462 0x2e74181830505c6 0x12e422d81c30df2) (w 0x126426b8049096e 0x1d3c1f346f991a2 0x1cee22d851d0eee 0x157a3a7c7610a45)) (q (w 0xf9c4d0874b0802 0x116c39d86a10c8a 0x1b424a80b88abf 0x4ac37c473b845e) (w 0xd6c45f46f991a2 0x250442c8cb5171a 0x39fc41c82e1114e 0x142c37c85db1186))) (q (q (w 0x5e4468811f096e 0x5e60c181430932 0xe2c5ef81af075d 0x1b7c60f8727045e) (w 0xce237cc1c30dca 0x148c2c886f9070e 0x126427984f50c8a 0x4040e180ef0dca)) (q (w 0xbf417d81cd03a6 0x70c5ac86f8973b 0x1fd465a88008df3 0x10f621b843c9aa3) (w 0x37de3f18d2910c1 0x25626d7c0df1b5d 0x14343b2495981be 0xaec7694ee18a26)))) (q (q (q (w 0x17dc2e585829da7 0x307c13786f89dc7 0x70c37282e305f2 0x47c79382fe9ddb) (w 0x3bfe11581fd11a2 0x3b4c1438bdf0459 0x3c160e186df0e4e 0x81a73bc3531ced)) (q (w 0x2fbe125832f17de 0x3c1e1c3838b0e4d 0x2741488bdf045d 0xd340ba87270342) (w 0x1b7c78381a9075e 0x11fc0d04f278386 0x5de0be817715ae 0x20d2796cf1d10a9))) (q (q (w 0x3c8c41a4d939b26 0x3cc678b88569e5f 0x3cc457783df1165 0xe2c10348b387be) (w 0xbe460f822b0762 0x3a9419c4f3385c6 0x6247068f358c26 0x10cc10f82b3183e)) (q (w 0x3c1c28e83b10766 0x73417d82fd173a 0x33c08086e50dbe 0x30c3bd843d0f32) (w 0x2e7607f80490386 0xee2763c4331d8d 0x16440d7864505f2 0x70c118822b17be))))) (q (q (q (q (w 0xd2c17183389e6f 0x3cdc15c8c1f1e0e 0x1b9436f84f309ea 0x307c2f44f398386) (w 0x3bb417f83570696 0x3ce428e846308c2 0x3b1c706843d0dca 0x3fc24c8b9d0386)) (q (w 0x12408080c30ef6 0x307a21ec1c3019e 0x3c1c2f983b11dce 0xbfa2f4c69b171a) (w 0x10042f481cd1e66 0x30742898b8d087e 0x1b7c21e869b06b6 0x1c64061878f0dca))) (q (q (w 0x33c02481010dba 0xd5c2fa443d8386 0x21b44388bcf06b6 0x1e3c259843d03a6) (w 0x10f60e180490186 0x92c10f81891e69 0x3c1c37c83b10766 0x1b7c0e682fb05fa)) (q (w 0x3b722f4c1c3019e 0xbfc37cc3570696 0x117c70685e91dda 0x3334219843708ba) (w 0x30c3cc80cf0202 0x3cda21bc0490386 0x18f41718f33183e 0x74c5d486f905fe)))) (q (q (q (w 0x126421e84b5086e 0x40436e87190dca 0x10de0e180cf0092 0x10f614782910341) (w 0x8ac14582890341 0xe5470c45e9887a 0x63c14c45e98bd2 0x8bc5ef809d0e76)) (q (w 0x1be60e186dd0dda 0xa2c14481b90341 0x1c9c37c828b9da6 0x1b7c37980970e12) (w 0x2d416146f98386 0x1cec1138495173b 0x92c0b58339031e 0x19142c8858f0df2))) (q (q (w 0x147404b84f309ea 0x1bb436f87310de6 0x1247638e0d0dba 0x63c05c416b8386) (w 0x8bc5ef809d0532 0x163c145809d8386 0x2d64393816d0c8a 0x1b7c38487050ed6)) (q (w 0x8ba145c1c30092 0x65c0c482999e56 0x70c32283390b22 0x63405b46f98092) (w 0x2f405040b78372 0x165c11080b70342 0x1bdc37c8639066e 0x12470686df0e12))))))) (q (q (q (q (q (q (w 0x8ba050c24b0386 0x2e43228bdf0b22 0x2840c7819b0666 0x70c0248e0d0c26) (w 0x92c62940a18496 0x63c0c48338817b 0x66c0cb83388313 0x18e41618189016a)) (q (w 0x28410f8227017a 0x1164050c28b0496 0xbf40b5843508c6 0x1e643b781cd05f6) (w 0x3b1c70686df0e62 0x33c0e180490ef6 0x2d64782822a816b 0x17c413740bd8386))) (q (q (w 0x5aa058c0b102d7 0x2f7c05881a1015a 0x17a2056c1c30462 0x2b4058ced30372) (w 0xbe405e8245072a 0x1c2437b874505c6 0x70c70687f90dbe 0x3b4c19481a0815b)) (q (w 0x2f7c11580b3015e 0xbfc32284530b22 0x147427984f5015a 0x3b1c70687f90dbe) (w 0x2c413740ad8386 0xb8c17c816d017a 0x1c2438286f70e8a 0x2c63fc81c30dbe)))) (q (q (q (w 0x98c32285910455 0x6820b5c36d0ed6 0x8ac059c0b3015e 0x1914229859117be) (w 0x6261978329065a 0x118405882ff02d6 0x2d4056843508c6 0x1e3c3bd8ec71c1a)) (q (w 0x12406786df0e7e 0x10f2056c7f90386 0x1c2404e8221016e 0x2f2204ec1c30dbe) (w 0x27476982890372 0x1914342816d0e4e 0x1bcc0e682fb012e 0x33c36f87090e0a))) (q (q (w 0x68c2ad409d8386 0x3b4c1158207087a 0x1fe436f870502da 0x1b7438c8ed717be) (w 0x234424c84d70092 0x148c04e8e770386 0x3b8423a847d0802 0x142c05685130a1a)) (q (w 0x40437286df0186 0x1fe402481c3019e 0x234424c84d7086e 0x1ab4050409d81fe) (w 0x1e640e682fb05fa 0x12470686df0e62 0x5aa050c0cf0386 0x1b7c39f80bd06ca))))) (q (q (q (q (w 0x2c417f81890386 0x117422f8e0d0142 0x3334219843508ae 0x404061809d096a) (w 0x1fe40e180cf0092 0x234424c84d7086e 0x1a8c763409d81fe 0x21b44d588711c1a)) (q (w 0x1dec08080ff0966 0x3c4c10340a18186 0x2f7c769822b1dfe 0x1fe40e9873f1dae) (w 0x1b7c36e8719086e 0x60c04e80ff0202 0x234406784d70092 0x12640a181c302f2))) (q (q (w 0x9b41328efe815b 0x1fe40e98c45017a 0x60c04e80ff0202 0x234406784d70092) (w 0x2c624c814302f2 0x3bfc17c869f0c89 0x2f7c5a88ed30ace 0x74c0588ed7015a)) (q (w 0x1c643fc80a1096a 0x3fc08086df0dba 0x135c0248183013a 0x70c0bc88d1019e) (w 0x2f7a050c4990286 0xcb44d9822d0166 0xb8c17f8bef0652 0x1c6404e81d30142)))) (q (q (q (w 0x50c0e181010dba 0x1240bc80cf0306 0x276468849909ae 0x3c9c7838c31183d) (w 0x6a40e186e50dbe 0xae41ae83b88143 0x6a476680a1015b 0x33c0e18eb50012)) (q (w 0x234424c84d70092 0x1eb40dd89868143 0x12d415f8c090f96 0x50c050802517ce) (w 0x12640bc811f01ca 0xa62050c09d11a2 0x89c5ce40b18386 0x2cc2fa85788167))) (q (q (w 0x91c19986450a46 0x7f40588289072a 0x11fc2008ed50e2a 0x5f456b817708ea) (w 0x364c28b81810a2a 0x1e3c372811f0966 0x1b7c39887450dce 0x12475a80091d9a)) (q (w 0x2344067849909ae 0x65c0c340b18386 0x8bc5ef81a70172 0x38343b586450b22) (w 0x10d422b87330d5a 0x99c13582690866 0x1b9c0ef8ccd048e 0x1240e186e50e26)))))) (q (q (q (q (q (w 0xa5c0d381a08167 0x8bc56d8bdf052a 0x10e40b48e0d16b2 0x2d60e186df0e4e) (w 0xffc05bc4011165 0x606345864482d7 0x5ac21f8d39016a 0x2cc0e7856b07c2)) (q (w 0x3b3437286e7023e 0x12640e180490012 0x2bbc79287ca8167 0x8ac03081fd1e5e) (w 0x47c6fb80b30462 0x34e40c087268167 0x1b9c706843f176a 0x2476686e50dbe))) (q (q (w 0x15ac1f080b7016b 0xffc24c82611bf6 0x2de0e186e50e26 0x2f7c3b584530c89) (w 0x1ccc7828ed31762 0x3b3437286df0dce 0xb0a0b5c1c30012 0x6060e186df0e62)) (q (w 0x68432280af08a5 0x61c194832b065e 0x92c0b38181034e 0x10d422f816b048e) (w 0x22ca057c1c3199a 0x1b9c78289a31d7e 0x2d20b3c3e10386 0x91c45984010aba)))) (q (q (q (w 0x2dc05783e102ce 0x37dc05884b50166 0x70c75a80091d9a 0xffc067811f01ca) (w 0x234424c84d70092 0x12d478f8d928013 0x50c00480fd004a 0x126408f81790306)) (q (w 0x26050809d11a2 0x12dc25c845b1999 0x28622e86ac813b 0x2be42f8cb510a9) (w 0x3aca058ca5110a9 0x234425a84d7004a 0x212a059c1c30932 0x1e3c78140b59786))) (q (q (w 0x2de1f182e50dce 0x147205ac0b51195 0x1b9c3bb81d11df6 0x4ac096843f0e72) (w 0x142c65a88a70a72 0x1f040ce8d0682cf 0x156c0d181bb10ee 0x142c0e181670fc2)) (q (w 0xebc1718c1e82cf 0xe141ac8a1d0352 0x1ce43bb8b5b0a3a 0x142c65a88a70ec2) (w 0x5ac78e88ac82d7 0x59c26d83ff08f6 0x116c27b852f0386 0x126425c83df096e))))) (q (q (q (q (w 0xd24732858682cf 0x22bc0b5c5f7124a 0x142c1ef81671196 0x59e24c84b70972) (w 0x142c0bcccb50fe9 0xcec497418181fe 0x3b8c13c8b13132e 0x60e06f868f155a)) (q (w 0x3fc3fa83df0a5e 0x60624c8181096a 0x6040c3c0ff0ffd 0x20040a1800902ce) (w 0x240a1816701fe 0x1e343bc8ec682cf 0x2f3c2fa8b9f06b2 0x20e427b81c5060a))) (q (q (w 0x6060e98499096e 0x4b426d80431dbd 0x14cc21f80c30313 0xf840c6c4990a72) (w 0x126440a81d30386 0x65e0c381d31752 0x50c0e180090302 0x14ec004416782ce)) (q (w 0x6f442a416782ce 0x2c60b587d70162 0x1f840c0c1bd0ab1 0x142c1ef80b110be) (w 0x14bc24c84b70972 0x1fd40c188008163 0x61c1ef80ff0a5e 0x142c0bc81868337)))) (q (q (q (w 0x200424c819b096a 0x2c629d80b101fe 0x12e41818bcf016d 0x6240cb81d3096e) (w 0x240b380b103a6 0x2c624c81430386 0x2d6a05bc03304f5 0x2d642cb4167873a)) (q (w 0x7341b1830482f3 0x2dec17286e6832f 0x12e441c830307c6 0x126429c81d3096e) (w 0x1854368419b8386 0x6862988e88833b 0x1fe4122c539087d 0x9a60e182e50dce))) (q (q (w 0x1cf2137ca790b35 0xc042af84db0a72 0x144c58182691cfe 0x70c25c84f7096e) (w 0x1e3452542698932 0x18f417b83e70ea2 0x148a13dc189039a 0x11c2cd83e70ea2)) (q (w 0x268432284db0902 0x39fc18086a10abe 0x144c581826904f6 0x70c25c84f7096e) (w 0x164c78742698932 0xb8c1b282870ff2 0xc1411682310c82 0x40e8801f0606)))))))) (q (q (q (q (q (q (q (w 0x12e427b851304d2 0x126458181c3096e 0x176c22e818c84d3 0xbe431e84b30d56) (w 0x63213dc1c305f6 0x2e34145c5130386 0xbec17c827b096a 0x9ee13484990d36)) (q (w 0xa662b086151cd1 0x1ab2161c39d0da5 0x64405c42f785fa 0x8ac03684db0522) (w 0x2f47828ed70812 0xbfc1a983650e56 0x1b6437586e505ee 0x117c0e186dd0e32))) (q (q (w 0xf9c219845708ba 0x70c06187530ebe 0x9ec73f80ef0202 0x2f613484b30932) (w 0x1ab2148c1011341 0xf9c3a8878d0be6 0xbf40e684b30202 0xbf405084990312)) (q (w 0x126425980bd0312 0x50c00480b104d2 0x70c0618244817b 0x144c1598ee48187) (w 0xec40ca83b8848b 0x14e4122c24505ef 0xbe624c8e7f0386 0xad414481b9033d)))) (q (q (q (w 0x1914342892d02da 0x1014022822f0ec6 0x4b426d80430096 0x70c21f870b0e0e) (w 0x39fc0e18ee11cfe 0x14e428984f10932 0x73417e80c305f2 0x12d427885130516)) (q (w 0x3bc13d8e7f017a 0x2c0c004814304d2 0x66a022c4990162 0x26b45d48189031a) (w 0x70c24c804503a6 0x11605880090286 0xc82058c5391dc1 0x25fa05ec7cd10d2))) (q (q (w 0x2f438b8715154a 0x6140d4853b017b 0x70c39c87770a3a 0xcd4195822d03fa) (w 0x9c00f80210e66 0x1d2c1f380190006 0xb840e187610e6a 0x12dc25c845b09ee)) (q (w 0x240a185390932 0x14ec46140c3808a 0x5b606f852f185e 0x30bc461418d917e) (w 0x240c688428337 0x35a061c0c3008a 0x2f920b2c1650256 0x80415c8c1f14aa))))) (q (q (q (q (w 0x8476b822d0462 0x5943738027003e 0x10fc762871f0352 0x70c29c845b0ec2) (w 0x6360da83b88043 0x820dcc26b0461 0x13dc0618e7f0286 0x126425b84b90012)) (q (w 0xf9c3a887128043 0xfc023868d04d3 0x2684000847b09b6 0x59c41a427b8002) (w 0xad6175828b9096 0x2f415a82eb1091 0x9c00f822d03fa 0x70c0b286e70032))) (q (q (w 0x10fc762853b0a5e 0x12dc22d827b0042 0x30c73f84b909ee 0x50c0e18009008a) (w 0x8600485390932 0x3aba05ec50b1e31 0x4b46fd84db080a 0x3b407e8ad70312)) (q (w 0x1cdc76287130eae 0x14540b684990ec2 0x13c428581c31aa2 0x1e6a05ec0bd0a72) (w 0x2b9c061c12f0266 0x19b41758acf13e6 0x21243f088ad1196 0x1ec4518416581be)))) (q (q (q (w 0x212c78c85210a52 0x37c0cd416d81be 0x14e401289a08337 0x60c75c427b8a66) (w 0x2e04244862c8307 0x14842fb85cb1e3a 0x9ec22a8183115e 0x14bc0e1819b129e)) (q (w 0x5b41ef80e502ca 0x3940b280bd096a 0x72c0c440bd8932 0x3447858d0302cb) (w 0x70c1278e7f114e 0x193c2bf416d81ca 0x50c29d80bc8307 0x8601080450012))) (q (q (w 0xc5205ec5bb0afd 0xad63f18861037a 0x37c0de8a670789 0xad615a884a85f3) (w 0xe6205ec5610179 0x37c12e42fb81be 0xc5606f882084bb 0x1fba196c0df12e5)) (q (w 0x37c1b8433581be 0xd8e06f89c0866f 0x25421b6c0df150d 0x37c580437181be) (w 0x10ce06f899c8733 0x2c8221bc0df15e1 0x37c5a0443981be 0x3e06f800e887b)))))) (q (q (q (q (q (w 0x2522229c0df1699 0x37c009445781be 0x5606f80148027 0x30ba22cc0df1635) (w 0x37c579445f81be 0x13ce06f8c4c88c7 0x299a27ac0df186d 0x37c62a451d81be)) (q (w 0x15e606f8a708abf 0xe7a2c9c0df1975 0x37c60a439f81be 0x17c606f8cde8bd3) (w 0xb22309c0df1221 0x37c6d942c981be 0x1aae06f891a8d17 0x393a379c0df189d))) (q (q (w 0x37c4ed46f781be 0x1c1606f89b48df3 0x8206fc0df1c41 0x210a383c21d0d36) (w 0xfc346416d82da 0x67a023c4db008e 0xc2a0bac17502f6 0x11ec023417b866e)) (q (w 0x1bf438087350e22 0x14000810302da 0xa8419b40478386 0x67e0de82f90792) (w 0xbe6170866d1351 0x1a3601281c31341 0xc7a380cbab0fc5 0x19b46e78a2f10d2)))) (q (q (q (w 0x1c263e6885505d6 0xbac1ce8a9b1ce5 0x6f4655897e8e17 0x1c243808bab1bee) (w 0x1f2c4ad85588e03 0x50c02287010e13 0x1c1c10e80090a5e 0x874004853b01ca)) (q (w 0x14740cf86d48e03 0x20043e281bd033f 0x294c3f5451d8fd6 0x1c1c42f87010932) (w 0x43408388fa8e2b 0x1fa428e87c51e3e 0x14bc02281431486 0x1c0438a821d0012))) (q (q (w 0x1c0600787d08a3b 0x14ec10e851d0041 0x9ea28ec21d0012 0x5b425a86ad08ba) (w 0x126407e851706c2 0x50c0e180450012 0x2820b6c51d043a 0x19b4187827b0692)) (q (w 0x3940e187f505d6 0x70c0968e488143 0x28478e883e84f7 0x2413d84db07fe) (w 0xf7c0b68143008a 0x126410e84b5004a 0x91415c82f68143 0x8ac2c88522848b))))) (q (q (q (q (w 0x1a8460f81df0c8a 0x1c3c122834f06be 0x136c23d8ee10ec2 0x12646fc8e4901a2) (w 0x14740a181c3008a 0x144c10e800909e2 0xae429c8772848b 0x9145f382f78566)) (q (w 0x2842788513008e 0x70c02280090932 0x5b428e821d0286 0x229c17c8b8c808f) (w 0x126402388431cfe 0x39410e8707008a 0x70c29c89a0808f 0x2427b84b90286))) (q (q (w 0x126402384b70a26 0xbdc11840a1843a 0x12e45218027003e 0x147402384b70a26) (w 0x8740a181c30012 0x290c3fc80a10932 0x8610e8021008e 0x11e117803f09b5)) (q (w 0x5d426d82891d5d 0x1b7c04f8e87025a 0x27e3b2892d0eb2 0x159c0c48f0b0c89) (w 0x28627c85e50ae2 0x73c2b8809f0d59 0x2e5c3b286df0312 0x70c02280a10a72)))) (q (q (q (w 0x3b410e80090286 0x12d401089ad01fa 0xdaa050cb970932 0x2ed4115416d918a) (w 0x916378892d02eb 0x39ba0bac6f102e9 0x392426d847b048a 0x1a142b885ef0312)) (q (w 0x2460e86a90d5a 0x8740a181c3008a 0x126425a83e3135a 0x1a140b642458042) (w 0x344737855d0c8a 0x1d0c26d8103000a 0x1d9421f827b0dfe 0x3446fc42f78386))) (q (q (w 0x15c42b381890c8a 0xbe60e184f90bca 0x91417c853905ed 0x87400480450286) (w 0x12d41f189ad0142 0x126425b80210932 0x19142ae8e6e8143 0x136c081800501a2)) (q (w 0x70c3b2827b0dfe 0xbde29c869d09e2 0x157476b8b310e3d 0x400d80231d0a) (w 0x70c24c89e905ee 0x8428b85130012 0x12cc10e8143008a 0x11ec73742f78142))))))) (q (q (q (q (q (q (w 0x126400280cf09b6 0x144c00484f10386 0x12cc35185730aba 0x8410e81430142) (w 0x1bf429c873486d7 0x1a8c5d0836b0206 0x2427881c305ee 0x11401085170a26)) (q (w 0xbde050821d0286 0x8ac149828f161d 0x3b5a149c6811732 0x6c0118e850aba) (w 0x1caa011c1030002 0x17bc32282e702ea 0x5d62ae85750d3a 0x125406b818b0171))) (q (q (w 0x1a9c03682970c7a 0x8040b6822f15b6 0x1574002824b176a 0x1a1477b8ee68173) (w 0x15c404b80b9125a 0x39bc2ae8175039e 0x1d0c37a876d09b6 0x1d8439a812b0dde)) (q (w 0x13c40e18765087e 0x1a745b84097800a 0x35e3718b8e8173 0x144c0048539012d) (w 0x126417b84b907c6 0x50c02280a10a2e 0x1c2204bc021043a 0xf7c78d8f311756)))) (q (q (q (w 0x3a1c09684db07fe 0x70c24c87650dbe 0x50c02280090a5e 0x14e401083e3043a) (w 0x144c00484f1012e 0x28424c82f70972 0x15c40ba4097843a 0x34c0b684db0d4e)) (q (w 0x5b62ae864505ce 0x268c72585e30e55 0x15ac14982070456 0x34c05c86450d4e) (w 0x140b68e6f09b6 0x70c3b087970d02 0x1a9c19582e882db 0x6242b585710c8a))) (q (q (w 0x1c843a1816d0dce 0x25c29b86811e1a 0x144c17b84b907c6 0x126405084f10a2e) (w 0x50c0e180450012 0x3ba204bc021043a 0x21643fc85171dd6 0x14bc02280971086)) (q (w 0x25e34d821d0012 0x307c63d806d045d 0x1d943b0892d0dde 0x11ec036ce6f0de2) (w 0x70c00280cf09b6 0x11ec0ff80468143 0x1c0c39a86e3183e 0x70c0818df90dfa))))) (q (q (q (q (w 0xf8c1af82f90142 0x239425a8bb3048a 0x11400481430932 0x11e10e8021135a) (w 0x15c46bf81c300d9 0x136c7378175039e 0x13c40e187610256 0x50c24c8539000a)) (q (w 0x11c10e89ad0012 0x1b601083e3012e 0x15c47578d7f183d 0x4b4743818909b6) (w 0x1d943b087590dbe 0x12641f1806d0a72 0x844d681430386 0x2404b804709e2))) (q (q (w 0x15a42b9406d843a 0x1d84737855d02ea 0x33c06884db08f6 0x8a050c4f1000a) (w 0x28405886ff0e36 0x11424c806d0972 0x844d681430386 0x8740048097008e)) (q (w 0x8ac14787268047 0x62478286df1d6e 0x3b407e85710bde 0x2e5c52184b50d5a) (w 0x1264011851706c2 0x25c01081430386 0x145c3fc4023843a 0x8e0118b91008f)))) (q (q (q (w 0xa2a036c63d0d4d 0x14ec3f587ff1786 0x126425b80e501da 0x874004852f008a) (w 0x2c2445b40978046 0x2122050cbc3177a 0x2d405080b18516 0x20d443d885e8143)) (q (w 0x62474381cb0142 0x14e429987650dbe 0x25c29d852f0386 0x11400483e307c2) (w 0x8c010821d0286 0x12d424c84b701ca 0x32ac3cd40978932 0x205c5df8133025e))) (q (q (w 0x2d72050c717037a 0x28442f8861086e 0x25c285852f0162 0x11401085650046) (w 0x14ec10e81430012 0x1f8a04bc21d0012 0xffc78b40a188be 0x3a1c09688b709b6)) (q (w 0x10fc3ff80ed0dce 0x70c00485390a66 0xf7c25b80230286 0x87425a83e107c6) (w 0x10ca058c0210932 0x27cc18786f715a2 0x14bc05ac2eb0d1e 0x126425b80e50012)))))) (q (q (q (q (q (w 0x1b7a081c669043a 0xbac076831102ca 0x14cc3b281031002 0x50c0e186690a72) (w 0xf8c25b80e50012 0x126410e84b507c2 0x27a081c0b10042 0x3b41d7835d069a)) (q (w 0x6ec3d687e9057e 0x2d6c1c285590346 0x1f2c42585390a66 0x70c02280b10206) (w 0x12dc004852f0286 0x25c25a83e107c6 0x14ec0108499043a 0x1b4a010c21d0012))) (q (q (w 0x25e34788fd12b2 0x8404fc50b129d 0x1e6a010c21d0012 0x4c3d040b1802a) (w 0x66a076c00f002a 0x11442180090a5e 0x8c01088bf043a 0x2610e80090a76)) (q (w 0x8600481430f91 0x275a011c1e702f5 0xb0c0f083770c8e 0x1f3401082eb0be2) (w 0x40e2e28bfc808b 0x12640a1cead096d 0x11629780451756 0x1f8c24c89ff1749)))) (q (q (q (w 0x116297804510c2 0x59641a8e5b0f99 0x5b64258e5b0fc5 0x2a943ec81fd15b5) (w 0x1b54329860b1c06 0x594010839d0586 0x272425b41758932 0x1264022816d02ea)) (q (w 0x39451340458a5e 0x12dc004883302db 0x6f450f819e82eb 0x6f42bc417b8932) (w 0xf2c1bb82fa8337 0xbec1e2419f8792 0x67c16282cf066e 0x206c58187e6833f))) (q (q (w 0x7fe00484991062 0x12da122c1bd12ed 0x7fc24c81bd02da 0x5d20b6c0450336) (w 0x11424c816d037a 0x23c2eb843082db 0x12d40cdc3df02eb 0x2ca4514815e83ff)) (q (w 0x12640ff424b811e 0x23920ffc009103a 0x5b40ff428b81ca 0xddc27a4045808a) (w 0x7fe3eb816d9a1e 0x7fc07a816d0fe9 0x5b601080e50a5e 0x7fe3f180f51001))))) (q (q (q (q (w 0x5220b6c04502da 0x5b425b429380c2 0x3c843e5416d8932 0x1c02174c16d052f) (w 0xba217bc0150026 0x244a0b6c16d1392 0x12da174c5cd03ca 0x5ea0b6c49902da)) (q (w 0x3fc3f3417b8a5e 0x12dc0bd881b05f3 0x5b400484991066 0x9160b6824502f7) (w 0xcae2e681e51b1d 0xdae0f48d5b066d 0x212c24ac0ff1001 0x6f41e5836b09ef))) (q (q (w 0x91445782db0b9a 0x12dc0b6817b008a 0x394603416d8932 0x12640b28009103a) (w 0x12dc022816d10aa 0x126412540458932 0x2440e80e502cb 0x2c4a022c16d008a)) (q (w 0x11425b416d92b2 0x14bc0b340458932 0x254232417b808a 0x5ec0ff84b6812b) (w 0x543c142458932 0x125415a436b801e 0x202215ac13f01ca 0x247c1b983990d56)))) (q (q (q (w 0x5ec15a84b688cb 0x5ee0228499048a 0x91633484371299 0x3bbc41a42b581ca) (w 0x218424c84b7056a 0x36c2022c17b008a 0x5ee382825d05e2 0xad65d98cf10e55)) (q (w 0x77228ecb771b49 0xa241d945678ae2 0x1ab215ac2b50772 0x10c26d456986b6) (w 0x18f417f456b8dce 0x1f844de87ca8af3 0x49c2b58e128b23 0xd8a2b5c49901d6))) (q (q (w 0x4c05845e38c2a 0xd5c39540b1801e 0xa0431b45e58696 0x17c40f082d30616) (w 0x1a1617587e30bae 0x14e42b5c56b087d 0x945cd80450d3b 0x1a864728499096a)) (q (w 0xd2418581e10be1 0xf8422e88af0d5a 0x8460386850d42 0x12d447280e50a5e) (w 0x1f9a342c2eb0932 0x68c15a86a186c2 0x14bc0048b310ab2 0x1a140b280451736))))))))) (q (q (q (q (q (q (q (q (w 0x1fd2342c8e501ca 0xd241b0830f0cda 0x1a141f0845d0d5a 0x11425a88e501ca) (w 0x1a1629982eb0932 0x18f42b4835b1d21 0xf8434e85910f96 0x239425a80251736)) (q (w 0x1a7624c8685008a 0x16542c185bf0fb1 0xbfc23d84810396 0x15a41ad82910bd6) (w 0x1f2c3eb863d0c72 0xf7c5cd88e50b22 0x1a1424c8045096a 0x3332148c69d0042))) (q (q (w 0x15ac23d84db0252 0x945cd829101d6 0x1144728499096a 0x31ec03742918d3a) (w 0x1b6470987270dd6 0x369c42084050dbe 0x2c9c3e580eb07fe 0x1ab43e5883f06be)) (q (w 0x1a74148845d0ad2 0x945d98b9b0012 0x1144728499096a 0xa4629980210d0a) (w 0x15c42c8c5790d51 0x59440d856906b6 0x117459d86ac82cb 0x4fc29c85330d1a)))) (q (q (q (w 0x126425a868502ca 0x2402288e501ca 0x9a40ee41658522 0x14e4299856a84d3) (w 0x12dc25a8c9b07c2 0x59443f80450932 0xc2c13f85f0808b 0x4bc3cd81e70076)) (q (w 0x23c1758cbf02be 0x2441883df0516 0x7f440288b68517 0x1f8414584b48523) (w 0x232c2978499008a 0x287c603404582ca 0x20c424c8045115a 0x12da022c00902ca))) (q (q (w 0x5940228849030e 0x187421940458932 0x17342fb858282cb 0x27cc2f888008517) (w 0x28425b80e501ea 0x19a4297849905d6 0x15742bb40a1808a 0x20cc67785f08ad7)) (q (w 0xbac33480090932 0xbac60388da8d0b 0x37c422f897f143e 0x126433480a10d0a) (w 0xa5a050c0450a5e 0x2240b142979392 0x126414b84b68d0b 0x1a762eb86368d1b))))) (q (q (q (q (w 0x206c4ac85ff05a6 0x92c3f346eb8012 0x12dc07f80e50932 0x2424c8b5b0dd6) (w 0x14bc02280a10d1a 0x212c24a84b6808b 0x126405080450497 0x28633480b4808b)) (q (w 0x90205ac1a50295 0x390a346c2dd0bae 0x2d140ae46eb81ca 0x23ca37accab0de3) (w 0x3a8237bc669086e 0x18c0a746fd87fe 0x1c0e09989448dff 0x1c1e16382d304b9))) (q (q (w 0x2d2384c1271b69 0x6f43f54715824e 0x1c8608f8d548e2f 0x2072022c09f0089) (w 0x275a398c83102ce 0x29b239cc66d03d2 0x39468c473b83c2 0x1cfe08f88d08e7b)) (q (w 0xf0c16282cf02f5 0x266442b417b873a 0x126447f85c707c6 0x207460288d08e87) (w 0x20d23a2c0091036 0x1b3a3acc85f048a 0x107c243876b8912 0x1c164ac87048edb)))) (q (q (q (w 0x18ca3b7c60b11e1 0xdd421987070c3a 0x19a434785fd0d72 0x5400980168ee7) (w 0x9e435e4777801e 0xb4c2ff82430ef7 0x26fc4ac478f8bae 0x1fbe09387c48f2f)) (q (w 0x47c57781270f99 0x202409387ca9013 0x67a404c04511a2 0x1cf4472419f837a) (w 0x205e4688815823e 0x25dc41a48218e8a 0x38b243dc74512b6 0x1fac28b87591b2e))) (q (q (w 0x21ec410850b033e 0x67e02288090e8a 0x239446881270165 0x3d412287e08e8b) (w 0x1d6647280e50e8a 0x6a41dacbb50769 0x3d41b087d70fb2 0x97c3a283850e4e)) (q (w 0x1c1460388cd1b36 0x840cf8bb305d6 0x135c02486df01ca 0x126425a8025019e) (w 0x234408f8b9b11ca 0x1d160228759008a 0x1fba3acc1270fc1 0x1d62404c8d10a2e)))))) (q (q (q (q (q (w 0x47c404870511fa 0x1d14285802111a2 0x37043e54745808a 0x1d1602287450eb3) (w 0xad2341c68309f5 0x70c07e86e50352 0x12dc1b080cf027e 0x4fc25b80b30932)) (q (w 0x234424c84d70092 0x2468c87e68167 0xad6175893281fb 0x3f4083810d002e) (w 0x145c08f80090fce 0x2086158894a9013 0x1fa4059880911a1 0x1e0a059c0b30a2e))) (q (q (w 0x150429481070026 0x23f44f98dbd0a8e 0xbac78a866908be 0x3462404c0091062) (w 0x2054404487b823e 0x1d1405988d1023e 0x206a404c045033e 0x1d144048009102e)) (q (w 0x1a2c4664809808a 0x1a3c334811f15aa 0x2056004883111a2 0x1e6a40bc5d70c69) (w 0x346440a48b3841a 0x2024468811f0a16 0x1d14022819f0166 0x1bdc4598f2291b7)))) (q (q (q (w 0x47c46d8107021a 0x2024285881511a2 0x1140cf87450166 0x1c14047878e902b) (w 0x47c42480091036 0x2024285881511a2 0x1140cf87450166 0x67e013809c8167)) (q (w 0x1d161ab81d705fd 0x1144688b030fdd 0x5ea3c7c0b30932 0x1f343f0868f06f6) (w 0x47c2698705024e 0x8402288d10f1e 0x202617a82968f1f 0x83c08148158166))) (q (q (w 0x1b7c3b284010fb2 0xd642878305004e 0x21d4010812b0f8a 0x234426b804907fe) (w 0x12e425b845b008a 0x2cc3c78499102a 0x366a081c0451b82 0x1cfc6aa478f85e6)) (q (w 0x2438b87e7102b 0x2cc02284991606 0x6f41cf48b38206 0x1db21cfc81d1062) (w 0x34646f98ea1087a 0x1a3c26984b1011e 0xe7c0de885f0e7e 0x241cf88150012))))) (q (q (q (q (w 0x2cc17a80451166 0x6ec3d3439f8206 0x39408f80fc887b 0xb4c31740fd81fe) (w 0x2342459c5c50c2a 0x2cc081804501fa 0x1cac15b80ba81fb 0x3c44038847508fe)) (q (w 0x1b7c04e86ed0eca 0xc1401386dd0dca 0x28741ac850f05c6 0x70c3f387ab0256) (w 0x12e425b845b0092 0x66c25c40718932 0x6ec03880bb8932 0x66e09f80090346))) (q (q (w 0x1f9a15bc01306d5 0x22c214436b8012 0xdac0d4807108eb 0xf7c1ff813f0012) (w 0x126426b80fd0972 0x40c1cf804511a2 0x135c0cd87210166 0x3f4081804511a2)) (q (w 0x1c6059839f0932 0x1f8a059c39704b9 0x3f603880451b82 0xdb2081ca4d1001) (w 0xf8c718419b837a 0x195c2e28b0686d7 0xbac6cd439f9b36 0x126437e84d688ff)))) (q (q (q (w 0x2475088328ddb 0x126426b83ff01fa 0x1bd2022c071008a 0x2440d8021037a) (w 0x6f4707407181ca 0x47c65340fd8042 0x32ac07e852f11a2 0x206c0108071037a)) (q (w 0x14ec02240718012 0x24038881c81fb 0x1f340cc87e080e3 0x1bf60e582a48333) (w 0xb6c2eb8d91102d 0x233c1c288cc8e43 0x236e02288d1023e 0x3940cccdc10331))) (q (q (w 0x148a46dc0fd11b6 0xcc405c86450b1e 0x1a043638a1b1dce 0x19142c78e6e8173) (w 0xf3c024812b06de 0x126426b86c708fa 0x2344289850d0972 0x11424c868111ca)) (q (w 0x1ae42ae82a48a47 0x1f5c23f80df0fb2 0x3b6439c81cb01b2 0x19a41bc8bcb19e6) (w 0x6646e084b10fc2 0x3f446d852300e2 0x6661b587d681bf 0x3f406f8dc10f99))))))) (q (q (q (q (q (q (w 0x2ca06fc0fd0eb2 0x21ec46840b38736 0x135c1ef8ad886d7 0x3940ab84990972) (w 0x3f406f807106d6 0x3f406f8071102a 0x37e0d18b2280e3 0x19a418783490dea)) (q (w 0xdae1758aeb1062 0x11f4737835d14f1 0xe3c0d486cd0766 0x12e43f3850f08b6) (w 0x1241b580e511ca 0x3f45ec88d109ae 0x2424c881f0042 0x1b9a1b5c04500e2))) (q (q (w 0x3b8a291c0eb01f2 0x10fc1f087d703d2 0x1bd61ef80250dce 0x1d66219829d0475) (w 0x184240acaeb0089 0x1bb41b5487b852a 0x11fc3ec48db81fa 0x3bcc2ae8bda91fb)) (q (w 0xe3c0bb87d90fae 0xdac603847f19ca 0x135c02483d1023e 0x33c07284b511b6) (w 0x11446884990972 0x5de03880fd102a 0x205606784b31335 0x163c32280d306dd)))) (q (q (q (w 0x2054472850d1cde 0x31d474c838d08fa 0xf445ec8681119e 0x234424c84d70092) (w 0x1bd2069c04500e2 0x1f8447e86870802 0xf440228ce5147a 0x12408f836b019e)) (q (w 0x1c4468849909ae 0x3f40bb80d311b6 0xf8c65b87d6819f 0x1f8433f8eb10dce) (w 0xf446728a3d071e 0x234424c84d70092 0x142c07e80d311b6 0x1c406788e508b6))) (q (q (w 0x23440958177008a 0x33943e540cf81fa 0x24376881a81a7 0x1c406980fd019e) (w 0xec2038c0cf008a 0xec2067c6c91c96 0x9c2b340d39732 0xd6c353830504d6)) (q (w 0x40436f8ee082ef 0xdae25c84b501de 0x3cb43e281bd1aa9 0xd9409386a70bde) (w 0x1c3c05c81770e56 0x12cc2868ee10ec2 0x2c0c3408e99023e 0xdac1ef829507fe))))) (q (q (q (q (w 0x135c0248c7508fa 0x385a05cc49910ea 0x36ec50d80ef0202 0xa5405c88e7096e) (w 0x234426b8c750092 0x126434088cf10ea 0x3f403880450012 0x47c39e84b88173)) (q (w 0x5de07e849911a2 0xbd424c82970971 0x3bca0bbc17700e2 0x116c1e78d27071e) (w 0xdbe07e86ec86d7 0x17342fb86650305 0xdac0224567996e 0x3f424c84d700e2))) (q (q (w 0x163e3f788d086d7 0x2340a881b10f5d 0x1f343a1842b00c2 0x135c1ff83cf07be) (w 0x10040cc41b18932 0x18dc3ec812b0bee 0x1f8416d839f0bae 0x1241ff811f079e)) (q (w 0x135c02481b1024e 0xdac2c7850f0932 0x2e407e800911a2 0xdbc0bb845b0966) (w 0x38e40fd823c8173 0x4ae4aa839e81fb 0x215a0bbc27d04b9 0x20244724199873e)))) (q (q (q (w 0x2e61b780710172 0x1c40228d270fcd 0x2072022c0b90012 0x842858045193a) (w 0x12da010c0090172 0x1264038802105f2 0x772010c0090172 0x22c2022c30104ce)) (q (w 0xffc20288a71b4e 0x1b1a038c4db1752 0x17742f080b98a76 0x165c45841b18042) (w 0x17740fe820f05f3 0x165c204436b8bbe 0xdbe38e875b040a 0x142c04b8047117d))) (q (q (w 0xdbc76680d111ca 0xdac190811f09b6 0x10ec2f084990c8a 0x20ac2ef85dd049a) (w 0xbac0d888c30012 0x25e29780211086 0xc840ed811f00e1 0x4766836b0e22)) (q (w 0x92424c8097000a 0x210c17580091056 0xdac19040018042 0x8441588d1023e) (w 0x210c17580010012 0x3fc3fc40018042 0x1fe2000c0210002 0xf7c0ba87db0e2a)))))) (q (q (q (q (q (w 0x2441580010972 0x2c5a000c0210932 0x3d43ef400985d6 0x38ac42440218ffa) (w 0x25e3318d7280e3 0x211a0d8ca750b51 0x93600082498bb2 0x25621b5c3a30d15)) (q (w 0xdbe18e823b04e6 0xc2c1b7831b0da5 0xbac559808303ce 0x23240108b1f1a32) (w 0xe7e07283a70002 0x198c00482350ce5 0xe7c4838009934a 0x7fa11ac3a701ca))) (q (q (w 0xe7e0728aed12fe 0x14ec126852f0469 0xe8e57588c6849b 0x346421dcab31be2) (w 0x4010858f8002 0x1cfc576467381ca 0xe9c07286730cc6 0xc7a126c6c3049a)) (q (w 0x2bac03846739526 0x1c6000824d108e 0xdbc107841f18d9 0x4cc04181e70616) (w 0x346417584d31566 0x842a38541128e 0x434d80091192 0x2acc78a424d81ca)))) (q (q (q (w 0x1bd646480210ddb 0x1bd40048245073d 0x23bc4f9831103ce 0x3940008235049a) (w 0x1c412482eb074e 0x66c01040098002 0x29b4576407190ba 0x1cfc0cdc2eb13e6)) (q (w 0x39429d80710cc6 0x203c5a340718d86 0x20d414b8d29037a 0x1c60728071046b) (w 0x2a9455982090045 0x232442e802115de 0x1f32011c2eb01ca 0x1fac78a80f510d2))) (q (q (w 0x375c19b424590c2 0x27cc0f38245049b 0x8c33189a5061e 0x1c411a80e505d6) (w 0x2600080e50012 0x3702011c45b1d89 0x8d63ef80718a76 0x1d62122c0010b1e)) (q (w 0x24cc43e4307860e 0x10ec0868107073f 0x91411a800105d6 0x294c46342358002) (w 0x12645598df1048b 0x100452a443b8002 0x27cc52988ee8b1f 0xbac24c843b0e0a))))) (q (q (q (q (w 0x10ee00087fd0002 0x4340838ab3073d 0xe7e17580010876 0x196c05085031941) (w 0x158c52188ef118e 0x301c17584d30962 0xa4c1b740a18002 0x83c18e895903c2)) (q (w 0xdbe175811f0142 0x27cc21dca4311dd 0x4175836f0e0a 0x25646e580a086df) (w 0xdbc18581e11e2a 0x6cc1d382eb163e 0x45a050c0010ffa 0x134c25880d914b2))) (q (q (w 0x1264219824486df 0x10ec18646638002 0x1c1456a81e10cc6 0xe7c3ef80a106de) (w 0x411a88c90ffa 0x28f2050c2eb0012 0x25c05042358cfe 0xdbe0868a588143)) (q (w 0x3640058133022d 0x198e74d831c873f 0x21f2122cbc30489 0x12c406c839f06de) (w 0x21743fe824509a6 0x255a122c4990002 0xdbe1bb83370166 0xdbc21d873b13ad)))) (q (q (q (w 0x442e87fd048a 0x93204bc09705d6 0x28404b424585d6 0x2bac42440098012) (w 0x40048248812f 0xf0c609862e8013 0x92620f842a8143 0x1a32126c1e513ed)) (q (w 0x18642d3436f811a 0x1a362eb8da28877 0xb1c37ac61f0c65 0x1602388c4330d6a) (w 0x250a38ec5f70b9a 0x1cee0478ea10bae 0x153239fc1bd1aa5 0xff42438743888a))) (q (q (w 0x1d660ba8ea10aa2 0x5d43ac852907f9 0x1d6603b879c87fb 0xc2c17681e104b9) (w 0x18844cb42ed861e 0x18741638abc8c43 0x17e41f585828eb7 0x15042a389468fdf)) (q (w 0x148429482f6902b 0x23f657087fc91b7 0x16aa069c38d01a5 0xfcc2c148ff8c16) (w 0x2d522e8c5d103d6 0x3fc3fe4911804e 0x246e53a83d89227 0x24b248fc5bf1b05)))))))) (q (q (q (q (q (q (w 0x19e2497c5130a1a 0x39f42f945cf8b9e 0x24ce5b3841e8cf3 0x250e750832d02e9) (w 0x52a4a2c6df1e0d 0x29143fe4949836e 0x446380090002 0x25ce52987fc92a3)) (q (w 0x25424cccaeb0f99 0x340431b45d98bb2 0x266e2fd863692a3 0x38c24cec5170f89) (w 0x23fa4d4c4050802 0xd5c0ee48ff87fe 0x12da4dac3010606 0x22011c4b90046))) (q (q (w 0x251a4dec0011226 0x360a4e0c5210a52 0x2ec3ef49db8b8e 0x9724dec9bd0002) (w 0x286e35e89e98bfe 0x1a2a50ecb431b35 0x193c38e468b9706 0x1c1250fc665196e)) (q (w 0x29f44de4a29823e 0x10ec12e4a318012 0x2d540cf83048877 0xfac0c186b6833f) (w 0xc12522c6650c06 0x28242324a4b803a 0x26f407d85d914cf 0x4518885d0012)))) (q (q (q (w 0x99e13387408bb3 0xb6c2ff80b30785 0x5ee347817a937b 0x2d6a1b5c36b16b5) (w 0x28c634786d1091a 0x1c52538c0d90641 0x27347394a7d81ea 0x65c4404a87863a)) (q (w 0x2d607a80b49537 0x2576182895d1071 0x2562567c5ff05f5 0x18d256bc8190bfe) (w 0x13f44a34ad98c2e 0x2bc679487de95cf 0x2bc2579c9070002 0x2b3c3174af1920e))) (q (q (w 0x2b3e2c986151032 0x1612580c07910f9 0x1bca581c3f303e2 0x2ab431786910c2e) (w 0xfac6d0837b05ae 0x15842fb85810afe 0x1f242db87d70cca 0xe644de4b098b5e)) (q (w 0xb6c31b88170c32 0xbd43ec8b090b5e 0x18da584caf315e2 0x16bc31a4b178abe) (w 0xf2e0de83ca9637 0x2c6a584cf291611 0x380258dc55f0c32 0x1aac1204b21841e))))) (q (q (q (q (w 0x17dc5008b16964f 0x2d041b98b169683 0x20a467085f7162f 0x37b44574b438b5e) (w 0x16bc5a08acf169b 0x2d9e3118a0696a3 0x24e25b8c6230b4d 0x2ab41b983990abe)) (q (w 0x1a3c2d78ce10bee 0x2d042db87d69273 0x206a5c7c5af0f92 0xf2a5cdc83f0b6e) (w 0x2e6c3348a730abe 0x2bcc2d78b8f1682 0x18ba5c7cb0915e2 0xe642fb855f0c32))) (q (q (w 0x2e3c1b983791736 0x2c245788af30b5e 0xb6c59087ca971f 0x1a4c290893a973b) (w 0x185c30c825d1b56 0xb6c3f2881712f6 0x2bcc2d78b9d1642 0x2e3e5c782db1612)) (q (w 0x2e762d78b4119c1 0xde45ce873f1051 0x2bcc5c787d91082 0x20a239fcb0915e2) (w 0x260a49cc8b91272 0x2d043eb4af3841e 0x2e3e5a088269613 0x2c245c782db0795)))) (q (q (q (w 0x16d42d880010b5e 0xf2e39f8af10002 0x1f243eb86ab1c65 0x209a584c0010b5e) (w 0xa9c40b4b8f9c66 0x157c5c7808f164e 0xdcc1cc80010b5e 0x16d41e583731612)) (q (w 0x1cfc57880010b62 0x142c32789b08797 0x19942fb8925155a 0x26c603883ca8e7f) (w 0x20e2578c6931405 0x2d9a584c4b716d6 0xbee1cc837b05f6 0x26c44648d8102cd))) (q (q (w 0x2d020b3c9070796 0x33cc05949b18b96 0x2725a0c3c3164f 0x24e204ec87505ca) (w 0x16d410e807116a2 0x2c6c5a149398002 0xe6400085b5043a 0x333249cc93906e6)) (q (w 0x12da5a1c95f1df2 0x2d0e24c8b430a2a 0x2b3e4208acf1095 0x16c456780fb14cd) (w 0x22ba567c0010b5e 0x134c567817b1362 0x2b3e16d8b41027e 0x52c09481231685)))))) (q (q (q (q (w 0x20ca5a0c95f079e 0x14bc49c869b0e62 0xf2c0b380711b82 0x59c0388ace8e63) (w 0x20a2038c7310796 0x3f2398c5b11636 0x1cc435580fd8412 0x1cc600085af0aca)) (q (w 0x42d7855f171d 0xf7c5c18566959f 0x272458dc49912be 0x1aac00085af01fa) (w 0xdec1cc8731159e 0x1c449c837906e6 0x157a038c3cb02ce 0x2cc1e181679402))) (q (q (w 0x185c5bf43cb83da 0x3524556862f0d22 0x11342bf827904e2 0x19942fb85610b02) (w 0x16dc2da885510ae 0x5d2398c5af043a 0x90416981fb0072 0x16c442b820f1b06)) (q (w 0x23c00085af0aca 0x28043838c0a9273 0x1f3440e893910aa 0x241c42e80010e62) (w 0x1c543f5493980e2 0x2d0e07d8071159f 0x2d46290852916fd 0x24e40388b431069)))) (q (w 0xcf419d831c9273 0x285c1208b438e0e 0x20742d787cd011e 0x215c5b3c9390e62) (w 0x241c42e80010b62 0xb6b80e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(4,761165517469425716),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,80273342496796),(16,1116976278525354005),(17,2515281261345102890347479655743508),(34,722987208043732520057752944644),(35,68726658146389),(44,13825794191),(54,68726724984883),(56,1139516814435983424),(74,32644391690834856225513489),(75,9297969730907368071220),(78,247613700556247612757293187076),(79,778333),(80,71335183515811416527331450),(86,292758717542432797),(87,9408830375071331418176),(88,1135026966690889852),(89,12953575596),(90,46731190542358),(91,98967322140813),(92,69827176546391),(93,761192455504306196),(94,1099008066954502340),(97,1134991228871409788),(103,906210496653136089734894305340),(105,572024227247915055),(107,262462633392378466706752110620),(111,88519209394236),(118,1035947774888738918),(126,70126110063690805383889065),(129,9371513511722816806937),(130,207993875794555023565875363844),(140,116560313385109),(142,1031423831812808851),(149,127004935635076),(161,7083964102204933537817),(162,4612176961917619044372),(173,720660063086346375),(178,1148557009240957109),(179,1139536612759666865),(181,9335083946571133788180),(182,17114579116),(186,13154721945),(187,130304611565733),(188,149741855825782718108185127149784916967428),(189,77078356016810342667853976),(192,14899749017),(193,9261364533069216522436),(195,1134975281522974741),(196,3837314625581896466439),(198,292766964349378577),(203,238715522013962260),(204,7305775437236237287488),(205,1144048457918627988),(206,140204511649982),(207,2028451434957260099604201764700166),(208,123315119551120691188826178),(216,8560329705971915210887),(220,4021858608821228085256),(225,548888),(226,292763115857453076),(227,129757942767785),(228,184665178586120209),(236,454892702778163205),(237,10773132750418941878276),(238,10773348923201055662084),(239,10773348927599370608644),(247,8707908163811694452869),(255,1143997876692230165),(258,1324083581899038726),(259,1324114368627269638),(261,127006881996969),(264,1040456870329131143),(282,137997232824385),(284,382835107062489096),(290,106115557138601),(292,70126184003805981636100230),(293,9371756706652786171986),(294,9335097462319832473769),(296,1806001728584532012),(299,7859209275848755560580),(301,91819959591047),(302,12483674284),(307,307041168638452088749129244700),(308,30225949706237499448532996),(311,21103604058727170984022080847278866470),(317,26296055164115835592810500),(325,1139536612960837796),(328,76170812890164860013027398),(329,617010742813704212),(331,98966247743509),(332,140203236565158),(338,1067410293070250020),(346,99517144940679),(347,981897982156013608),(353,140204511576257),(356,16980123793),(362,9003002017000365129797),(372,1099004218327802025),(374,9002857884217687482516),(379,981897982156111924),(380,8485997728696256708646),(381,1148557008704118973),(387,626455393059973521956687487112),(388,118208238657671),(389,103366241058964),(394,65893984233307465667641479),(405,125907236135081),(406,13356277920),(410,127006345101462),(411,106115557138606),(433,1135037963552194764),(437,9408979025752925913308),(438,12953493664),(439,11342758033),(440,105015844151461),(460,139101174472878),(463,116558367203463),(465,9298275975684244037697),(474,257522661737749244834262409248),(485,9335083931727190991013),(486,80273342496835),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(498,1459212463857246212),(499,1459221259950268420),(510,628950012927742989435443290244),(515,1468220762757849094),(516,1468229558850871302),(524,999917328668999815),(527,1035945575865442438),(529,1062975419496824969),(537,139100905971886),(539,140204712632501),(540,140199679328406),(541,8560329705972452130982),(542,88520953921552),(543,15053020595190753755202),(545,112709740839044),(547,69823350833181),(548,113809252466820),(550,604186074354943536044875022504),(551,120406322233476),(552,968391028141875336),(553,9335079428127093751968),(555,9335151500565008490670),(556,140202699489415),(559,140204712902837),(561,140203706032305),(562,139101174309024),(570,108864805740689),(575,127005741097110),(577,38387453479846891496267846),(578,125908847091925),(586,1143983580289343509),(599,981902380739747986),(609,125359158239381),(612,120960574849172),(616,140204712829076),(633,1139548157161939118),(634,140202632290476),(635,1144013269855019029),(639,9003029042996780351666),(654,88859885128367218314510359),(657,15089819494548301324294),(661,140204712829133),(687,12953534641),(689,15436906723),(691,1139536614571671721),(692,563009333223759925),(693,468430992873914404),(700,67623992074276),(705,1062977070777794724),(707,9335115476717939490980),(708,1071984270166614182),(711,17614360247763850483992877236247306267),(712,563000534983155748),(713,140203236270257),(719,129757875667111),(721,131404995559591),(736,16712106215),(740,2040037),(743,16711983273),(744,129757741392005),(748,1116985623300464725),(753,9408974512256821526732),(754,14905446628856040955950),(755,69823350931504),(756,981902929958592644),(760,140202632167596),(761,1639370194458083372),(762,1639378441399271468),(772,1135037413527748780),(776,1648378493358686254),(777,125908511039623),(784,1148557008704356559),(787,1144045712428351662),(815,9335178535360133562461),(817,801732001660903511),(825,801723205567881310),(828,32947139744644019507281964),(830,2040052),(833,4612109407376003186714),(834,761196308224704657),(837,626473226744999724584681488404),(838,96218610172040),(846,15839133865),(848,756673461237555240),(853,106115355779241),(862,139104060407996),(864,382838957635182617),(876,1751936540138848260),(877,127008962699430),(878,1769950938648330244),(879,1787965337157812228),(880,414377898519330836),(881,1751958533056086060),(882,1823994134176776196),(883,1842008532686258180),(884,7748447747163028619411),(885,81919455272985),(886,77078171400739270647906424),(887,3252489),(888,6198826668829361340456),(889,981897982156251301),(890,129756265054383),(891,140204712886453),(892,1040433780048076967),(893,32040297616812779986280454),(894,1067443828376248418),(895,144128933447737351),(896,65894058146388948185825332),(897,104464947290247),(898,140199276650646),(899,12483698857),(900,47832312815641),(901,9408875411621186699424),(903,3252517),(904,9335047910626820530345),(906,47830702170132),(907,88520954216476),(909,3252519),(910,9335151505515360886948),(912,1035945575194304681),(913,1769972931565568044),(914,1787960941393371154),(915,1783483730447679532),(916,120897083408414749952999442),(917,1819512527466643500),(918,1842030525603495980),(920,76471642451064060195110953),(921,1819486138784964626),(922,14352044320389790793794),(923,14499618272979467206722),(924,125906699329705),(925,92919739654279),(926,92919001432085),(927,9335097462317281615954),(928,307041168638452088749129302044),(929,1144036915261587661),(930,454899300049502253),(932,69823350833177),(934,3252549),(935,262474119626695511910847709250),(936,3318085),(938,3187015),(940,76773025234156882953797758),(941,140203101905065),(942,3318087),(944,14942340130748496445506),(945,218259904036963),(946,14610298737421724516418),(947,815235655193903188),(948,139100369068205),(949,1148555358832812231),(950,9408965503956914069638),(951,1076417492459233350),(952,1139548706582134934),(953,1148557006959190185),(954,15839568048),(955,119860593524764),(956,3318109),(957,1139540462862180517),(958,1148557009576632508),(959,1044962122311188615),(960,80273342496875),(961,756685010740740136),(962,1026900988382969956),(965,954843394345042004),(967,127004935635091),(970,864771401797632064),(971,140203706351807),(973,1134987379439861884),(974,1143994578694602878),(975,963850593599782998),(976,1035908187637710950),(977,684627416702812184),(980,792717656788680840),(984,17114833103),(985,657604719426961424),(990,981897982155816976),(995,14899421329),(999,990910129817165977),(1000,810728206269186100),(1006,959354691828908165),(1010,139103791849648),(1015,127558718431396),(1021,35738154827793),(1025,1098994319703179412),(1026,544992186539229222),(1027,139102651064468),(1028,83568588398613),(1029,544996034964398118),(1030,544992186538844167),(1031,761196308224704645),(1032,118208238657684),(1033,9335097462319832539309),(1034,1148554259388268664),(1035,15973351593),(1036,140204712976574),(1040,105015239254048),(1046,8412674663849263308932),(1052,3984965149811403989012),(1058,139102651064516),(1063,15503401095),(1069,118211594215559),(1074,139102516314246),(1076,864775251229179968),(1078,3984965149812410720297),(1080,3837377668281373466665),(1082,5704802357),(1083,138542827675701),(1084,2150098844208105591415719610859524),(1085,1648378493358686271),(1086,1116972980930379896),(1088,2150098844208105591415721020260358),(1090,15369674888),(1095,139102651064453),(1102,122060220448918),(1108,97867675459607),(1113,1148547662855119017),(1118,12752167078),(1120,35738289045529),(1122,468429893160902701),(1126,12752167062),(1127,69827377741886),(1128,51682885672982),(1129,68726255427661),(1130,69825297276990),(1131,1040440378728456328),(1132,1148536116574019782),(1133,1139532215585505332),(1134,140203706269907),(1135,51682885394454),(1136,1148557009576886492),(1137,1148557009039884501),(1138,50583374045204),(1139,69827377725500),(1140,14430101654),(1141,117112082702469),(1142,1067469668241670228),(1143,134702322122872),(1144,495453140528439366),(1145,1148557009576755388),(1146,990909030104211609),(1147,14227628085),(1148,13540387581146570522690),(1149,689133765914558492),(1150,9150157086440144150593),(1151,1044962118283944007),(1152,9335151507164830122180),(1153,9335151507164830122197),(1154,127008023134358),(1155,2072825),(1156,572017632124526614),(1157,106115624304809),(1158,134154714497229),(1159,1148557009576886460),(1160,3136216737647807332357),(1161,1116958683990237205),(1162,249),(1163,9261116804849248575636),(1164,689132662241525788),(1165,109413353537668),(1166,120960574922900),(1167,1040457419346706568),(1168,6198795141428650868776),(1169,136905640345652),(1170,139103590645948),(1171,139104663568468),(1172,139104663273524),(1173,9371635122109512581172),(1174,262470492037476332793191841836),(1175,2535563671855448907461402672087084),(1176,139104663568436),(1177,77077581325628386514960518),(1178,1098995419684708499),(1179,118210855846020),(1180,9334899276988864438336),(1181,1139548159443738805),(1182,134704604430486),(1183,125908847075538),(1184,140200686010518),(1185,11342708889),(1186,262463238002884740209226858500),(1187,1117012568181407864),(1188,292747721150988305),(1189,105007722922016),(1190,134153036538004),(1191,1802335),(1192,1044960472104222896),(1193,139102986543292),(1194,1040440926672175236),(1195,104465350074518),(1196,17114325164),(1197,810736453880905780),(1198,626464154635858883737326747668),(1199,47834460618772),(1200,139104194724069),(1201,562985691710398512),(1202,139102919516314),(1203,1139548161054449852),(1204,16980361421),(1205,46733808001044),(1206,127005405552775),(1207,1144045712428294318),(1208,130857454641349),(1209,9150148076489761505300),(1210,139104060407987),(1211,140200685936800),(1212,129757942751401),(1213,139103791587497),(1214,69823350931481),(1215,1143998428126150782),(1216,1044941227764793480),(1217,106114214838408),(1218,563017029805056029),(1219,720660063086346385),(1220,121508719468666),(1221,1044961022799683748),(1222,9003029041897000100018),(1223,127557644689544),(1224,45633759518740),(1225,274854729019115366590001463342),(1226,69823350833184),(1227,140204713033950),(1228,7084234341275205820440),(1229,127558718193837),(1230,684615869078872088),(1231,69827377741889),(1232,262473514794756239832709087236),(1233,563007134804353069),(1234,136901345706132),(1235,76473561146694288360972484),(1236,2150190460839210870385628521054212),(1237,3837386693623106936873),(1238,563007134804648013),(1239,1126034062429536443),(1240,139103590424764),(1241,3837377660034230853670),(1242,722987208486467894123423760388),(1243,122604070346817),(1244,8560104498502420471974),(1245,16712007861),(1246,1139541010806177961),(1247,15973810349),(1248,1139547059999326328),(1249,140204578291884),(1250,562985691106377760),(1251,1067421839351357493),(1252,98961750958101),(1253,130300517498972),(1254,106115489980583),(1255,184665178586136593),(1256,83015275585556),(1257,563017029805252677),(1258,127558717866117),(1259,134153036538020),(1260,106114617516182),(1261,127004935749768),(1262,105011884277870),(1263,1099004215777730733),(1264,67623992074260),(1265,4612100396326712680473),(1266,1148548761762357311),(1267,563009333223923732),(1268,139104127238318),(1269,68725651431484),(1270,617028885024022548),(1271,382843355278901268),(1272,1098981675319574661),(1273,1098977826827509908),(1274,382835108740366361),(1275,9335097462319832473764),(1276,69825297104947),(1277,47830903496724),(1278,140204176163009),(1279,414377900465430553),(1280,139103590383803),(1281,1126004373065261210),(1282,81915763957782),(1283,140204713033918),(1284,88516524711956),(1285,8560320698775009263749),(1286,238708374114467845),(1287,68725651243059),(1288,563000534983155732),(1289,454896551270359060),(1290,1126034062429560979),(1291,1040437078246555688),(1292,98410317651988),(1293,1139531664621781166),(1294,1148544909915242646),(1295,1139536614571450532),(1296,562985691106394148),(1297,122060220833942),(1298,140203236565207),(1299,92919471218836),(1300,140199276650519),(1301,292766963879641105),(1302,864759852227338293),(1303,76171329511625752231428244),(1304,140204712779966),(1305,14898929697),(1306,120960573808661),(1307,1098996520874180756),(1308,562985690770677785),(1309,122604070322241),(1310,69827176357953),(1311,572025877857533981),(1312,15369044101),(1313,562997787881611284),(1314,1139538264443289805),(1315,959370086870941849),(1316,4058752127208035762198),(1317,270245116042616837),(1318,562997787881611289),(1319,108312164229252),(1320,16980123808),(1321,562996688168656916),(1322,262466865186185465618499870747),(1323,139650863194285),(1324,117657945956485),(1325,16443228326),(1326,118211594543302),(1327,14698602694),(1328,118210788761747),(1329,14430027923),(1330,1117010915222388856),(1331,9334921788939686846484),(1332,680061137596874760),(1333,140204511518913),(1334,106114818867350),(1335,12953551008),(1336,97867676164243),(1337,9003038032051945513128),(1338,13356122247),(1339,74962403673991224975474808),(1340,314470321470415540720478142508),(1341,1818717),(1342,47834460299289),(1343,1071984270167023791),(1344,8486470663286946070681),(1345,2150190453584401461496005454520324),(1346,9002826357370088792197),(1347,8486371573100698812584),(1348,16980222112),(1349,4612235513113438691357),(1350,14430101664),(1351,8486358055704008655001),(1352,1040455769877504071),(1353,105011884302430),(1354,1144052858179518559),(1355,87971199107205),(1356,117107921231941),(1357,2150098844208105591414070947512326),(1358,104465551376407),(1359,140203236565190),(1360,127006345150639),(1361,131400163344446),(1362,140200686010534),(1363,103366240837765),(1364,1044962122310475847),(1365,70125003204989991062126724),(1366,139105000005820),(1367,69827377684542),(1368,1044962122310688903),(1369,1116976830361927800),(1370,117110136438931),(1371,990909030104211589),(1372,140204511650014),(1373,968391031027835033),(1374,15973785776),(1375,140202162569366),(1376,130618134431408136),(1377,127005539614855),(1378,9372080980673323565141),(1379,125355601207437),(1380,1144019871287713966),(1381,9408965481964265341062),(1382,1135012671898640556),(1383,864738961506115604),(1384,16040476847),(1385,140204712542383),(1386,12148138134),(1387,140204713025767),(1388,127558852665520),(1389,495453140528439334),(1390,108312164221061),(1391,140202162667670),(1392,572025877857574941),(1393,11946737727),(1394,468396903785209861),(1395,9150589484786702188664),(1396,468430992873930790),(1397,69827377684545),(1398,9372044973318794821780),(1399,140200686035094),(1400,1139515171947372698),(1401,127006546403464),(1402,127008022667411),(1403,127005338443912),(1404,2039989),(1405,15503769736),(1406,104465551253639),(1407,139102516641940),(1408,9150274191576469110904),(1409,9003056068993060610181),(1410,138551150149807),(1411,1044962122311188649),(1412,5131915126614441855376316378193940),(1413,1071984270167023814),(1414,9002970490149545255045),(1415,69827377872958),(1416,15503261831),(1417,140202632265900),(1418,9335083946570866393257),(1419,1139540463667945665),(1420,130857454837965),(1421,9335083918526272675860),(1422,9335178535360200933549),(1423,1148555906575147156),(1424,1044962118955507865),(1425,69823350931488),(1426,292763116058705949),(1427,1139516821416091817),(1428,13288939656),(1429,571992890360987677),(1430,17282012711237326575327518455906025508),(1431,1148547662922703024),(1432,14942340133497879494722),(1433,1044919236324032644),(1434,117110136447109),(1435,1098977826223325317),(1436,1139510222869659781),(1437,98964435640381),(1438,950352440175247492),(1439,17114562767),(1440,30226355606658117288534036),(1441,103915728478374),(1442,756688860172288040),(1443,810732055700734004),(1444,9261305965378909757502),(1445,103908211294240),(1446,9371972902526926135401),(1447,17614319690374701526303005923556532261),(1448,1139532215585603648),(1449,262468981064678267941168398340),(1450,382843355748802580),(1451,2040021),(1452,2150190453584585897409895756611588),(1453,140204712902846),(1454,9335079442970970595496),(1455,38387453542906633537437732),(1456,138003139313814),(1457,144131132672245765),(1458,140204510666847),(1459,42041521078739789228504505603584426008),(1460,88520819679252),(1461,76471199373403227563753496),(1462,46731391868947),(1463,77078171589914098054824056),(1464,9408884439714182324390),(1465,1139544860908814523),(1466,307041168527758110209454997532),(1467,468430992672219143),(1468,139102516822221),(1469,15053034108739421585474),(1470,14942159953224739758086),(1471,981897982156210240),(1472,1144034165945630846),(1473,121501739794452),(1474,8523595835),(1475,14647097636780345917465),(1476,8560081978854747472005),(1477,9371914346387263750270),(1478,16912310332),(1480,8389484636),(1481,97926090784100853938855945),(1482,68725651243067),(1483,68725651234845),(1484,69827176046639),(1485,8412526037911579992116),(1489,127008492937429),(1491,3099395315889445421062),(1493,140202632290485),(1494,468430990793400358),(1495,1135025313731870844),(1497,68725651284027),(1498,468430992873758767),(1499,382828510462550021),(1500,486445941273698340),(1501,262473817100029646078455365636),(1503,9335079442971306139816),(1504,756651469326983189),(1505,139101174407316),(1506,140203303690416),(1507,486445941273698372),(1509,139101174407332),(1510,140200686092464),(1512,9335043396581295685780),(1513,37480722140567033904218156),(1514,8523702366),(1515,69826371149918),(1516,69825297129531),(1518,134702322122836),(1519,19948161548430509430849540),(1520,140203236540631),(1521,468430992873545735),(1523,468400752277233669),(1524,572025876515348512),(1525,207994783005536658841307095046),(1526,108312969494662),(1528,68723839295520),(1529,1026940575633997924),(1530,3837377657284981891077),(1531,127008023158934),(1532,35737349513248),(1533,76170185763930494244798588),(1534,1148545463832068262),(1535,122604070346814),(1536,1040435979473830023),(1537,427876601364160532),(1539,125906229469332),(1541,16980418736),(1542,69826370846779),(1543,1040424433796546693),(1544,140204712566957),(1547,269902968788186869195566759980),(1548,33551602663459632861003820),(1549,12064648055249806393410),(1550,68725584339004),(1551,14905446628855839596585),(1552,127558852821167),(1553,981902380337037398),(1554,106115489988783),(1555,62266173747773407411372166),(1556,140203236507863),(1557,14430126215),(1558,117111747297416),(1561,752158315127275528),(1562,50583642480708),(1564,563017030409265229),(1565,17114652848),(1566,140203236368577),(1567,131400163344478),(1568,127558852731016),(1569,15503909000),(1570,544994935452770340),(1571,12752216230),(1572,761196308224721044),(1573,1139548161054310573),(1576,127558852665510),(1579,14899929235),(1580,106115489857681),(1581,1012666085185398941849200246788),(1582,959376134184804486),(1583,118211795656837),(1584,127557107253381),(1585,127008492937366),(1586,15570878597),(1587,1044960472104272070),(1588,9002970490152766840979),(1589,108864805724295),(1590,112713230516357),(1591,112713230590085),(1592,14899929223),(1593,1040453574142902404),(1594,69827377872990),(1595,1148556459015700687),(1596,981902380201853007),(1597,4362461201),(1598,562985690770808864),(1599,562996688168656921),(1600,4021863141561068068946),(1601,3837386693622905561120),(1602,14227832899),(1603,1468220762757849127),(1604,4021840609817492029444),(1605,269901155104287026273338302525),(1606,906210193757602915668940144678),(1607,1044928033423687729),(1608,122601385639958),(1609,792721505079378053),(1610,292766964148019217),(1611,104465551450281),(1612,116004651442196),(1613,454914145603756037),(1615,563017030878896181),(1617,7527064310176652861582),(1618,1035950524204638342),(1620,13745371881480),(1622,122604070322238),(1623,9335178535359261147297),(1624,122601385640006),(1625,139102516707476),(1626,140204712960220),(1627,139105000005852),(1628,121504558719036),(1630,127558718431408),(1631,97866803740807),(1632,122060220809369),(1633,815239503753126021),(1634,118210788901017),(1635,950343643813716100),(1636,8117526758670581694612),(1637,87971199090823),(1639,262460819671553603842240454660),(1640,73752887527039391577047172),(1641,959370086871089300),(1642,9003056068993060610221),(1643,9003074085041173471396),(1644,116004785676310),(1645,8117526753722108256404),(1646,959372833770766469),(1648,1035953266741813289),(1649,8486529173794392449040),(1650,69824827367449),(1651,1035925232349929606),(1652,8486358055153648713862),(1653,139104060350652),(1654,106114617499709),(1656,563000535318634528),(1657,1139516820744937641),(1658,9224471042172816867506),(1659,4464575992129231691817),(1660,1098999269653364869),(1661,9002898420463094104198),(1662,238708374383042582),(1663,117111277101189),(1664,1067480670338187462),(1665,125906229428372),(1666,15369183365),(1667,2398355985747239239697),(1668,1071984270166999247),(1669,1148545463832297679),(1670,544991084745760809),(1672,5839020054),(1673,17114456254),(1674,3837386660635610390535),(1675,70126147096801536703266948),(1676,92919001432212),(1677,981901280825409620),(1678,125908377288852),(1679,127558852731013),(1680,129757942751377),(1681,9335097461769137340592),(1682,139102516822164),(1683,69823350874141),(1684,106113140965524),(1685,1098995421161300116),(1686,292768063391268881),(1687,1076417492459208774),(1688,117111747281044),(1689,9224471041622993944754),(1690,35735805804552),(1691,122060220809351),(1693,9335178535359059960005),(1694,68726725238869),(1695,130857454346385),(1696,81917643235378),(1697,292763116192899092),(1698,139102651064525),(1699,127557778342023),(1700,139101979844796),(1701,125908376780947),(1702,17114521760),(1703,35738289143833),(1707,968373436022988947),(1708,17114562775),(1710,130857722962095),(1711,999917328669024391),(1712,118211392774279),(1713,8560140525649903517832),(1714,1148538865957093530),(1715,87971199082632),(1716,8191322758109002350724),(1717,69827377520690),(1718,1139544861982818515),(1719,108864805740677),(1720,47833453633555),(1722,127558718496966),(1723,15369674950),(1724,125908511531215),(1725,1062977070777794597),(1726,1062977069301235887),(1727,68726725025851),(1728,122601385664537),(1730,122060489285782),(1731,125908376821907),(1732,140203236507859),(1733,10738671751),(1734,47834460635158),(1736,1076487869727162564),(1738,139102516822212),(1740,140204713017557),(1741,127005539770518),(1742,14161526934),(1743,959366238378950809),(1746,88859885128367218314510342),(1747,127008962560169),(1748,83019436843090),(1749,981897982155882520),(1750,959366236768223379),(1751,140204713033900),(1754,29139004497942),(1755,792726454290980997),(1756,792726454291046533),(1757,563017029805056045),(1759,69824827506713),(1760,51682885672985),(1761,122060220711065),(1762,9408979022453182972082),(1763,69824827367446),(1764,139102986346669),(1765,127006345150633),(1766,1148557009576820836),(1767,1031423832416788613),(1768,140202162200721),(1769,1324083581899038729),(1770,105007723020320),(1772,562985691710226461),(1773,118211594469529),(1774,118209446748295),(1775,292749920375586836),(1776,35738289143837),(1777,68723839320093),(1778,423386199231766547),(1779,140202162569369),(1780,1044928033289609351),(1781,9371914347487110922366),(1783,103912372183072),(1784,1139510222869700741),(1785,116560313360519),(1786,73752592523266994566766726),(1787,9371621610760874491928),(1790,968373436425642131),(1791,106113140949128),(1794,15503941847),(1795,69826371084375),(1796,69826371051545),(1797,50033618206745),(1798,30830486412040401280090116),(1800,2576128491667288936085707345477676),(1801,47833118089224),(1802,963887431466909782),(1803,262463237744553761983627837444),(1805,1071984270166507670),(1806,8412679160296561352741),(1807,901257829137551587253078556713),(1809,130857454379173),(1810,860223266982592544),(1811,19948751844240868136501252),(1812,32038674249289998237229062),(1813,16980582569),(1815,139104194724045),(1817,139103792046256),(1818,454892702778335252),(1819,69821960097858387293913112),(1820,1044931881915957381),(1821,954809304047886357),(1822,116551789518869),(1823,122060220833945),(1824,262471399174598936929398964252),(1825,47833118089236),(1826,105565801316527),(1827,14647012045846229434372),(1830,562996686692458525),(1832,120960574496901),(1833,120960574865541),(1834,14765531281),(1835,382835107062530056),(1836,3726656680787848798228),(1838,12752142375),(1839,1310813),(1840,69827377856604),(1841,69827377856572),(1843,1463728156904374316),(1845,382843355748802585),(1846,118209446723737),(1847,262474119257666047147430658054),(1848,1310815),(1849,1035932379846656168),(1850,454896551270432809),(1851,68723436593188),(1852,118208238657672),(1853,572025876515299353),(1855,7181320242),(1856,9408843893572164059160),(1857,382838957232390169),(1858,3837377684775725506565),(1861,103912372183065),(1862,15089828501747556081668),(1863,68726724976693),(1865,108307734503444),(1866,14905541226988472623148),(1867,292768064666312721),(1868,563017029469773901),(1870,990909025943101573),(1871,140203236311206),(1872,13288939673),(1873,2398315442904628437009),(1874,554003234286264358),(1875,468430992672546863),(1876,119989023840511190087385094),(1877,391835709247488007),(1878,864737861994487829),(1884,1026920229299519588),(1885,906210194384828244073138995238),(1886,14905261974123822055442),(1888,572025878461669447),(1889,572025877991931983),(1892,21193959383124551851232553808641465355273320431620),(1893,6612323053149729590709282486427670),(1895,14765260895),(1896,563017030409134125),(1900,9335007370533055692946),(1901,999887083911397444),(1904,119688268305299409180672066),(1909,138546988802140),(1912,3689691126247949647876),(1914,105561505751093),(1915,549493036112388155),(1917,292763115253374996),(1918,3726535066004918345748),(1920,810745250981388420),(1923,1783483730917580844),(1924,1837536825003573292),(1925,19949416080169151068422148),(1928,454899300049461268),(1930,140199880654998),(1931,15503769796),(1934,15369552068),(1937,12148064406),(1940,16980123801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755958 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dfa5c7c56f0609 0x1adc19f85fd0a12 0x193c324865504ba 0xffc2978b070416) (w 0x25ec09384db11a2 0x2dac50b8c5116a2 0x16bc24c85b110ae 0x21740008731103a)) (q (w 0x285e0388939120e 0x66642b89550331 0x3914750896f0c59 0x174443481990b16) (w 0x24e436185af0bee 0x20743e68a1710aa 0x241c42e80010e62 0x3ec58d419980e2))) (q (q (w 0x20d450b88550332 0x21740008731103a 0x20ccc071120e 0x1c4483885d16ce) (w 0x1c1413c8d629273 0x17dc55685d110d2 0x24e442b85b110aa 0x20742d787cd011e)) (q (w 0x664430868f0e62 0x1c4483885d0002 0x36bc2ff88b28e63 0x2e0c05748b38c2a) (w 0x126439880fb142e 0x66443088350d36 0x1be45b840af80e2 0xfac4d3419984ba)))) (q (q (q (w 0x115c26188d68df3 0x41c3ca841512da 0x23c57b82ed021a 0x115e40e86690f9a) (w 0x1c1c56c87e516fd 0x2392398c6910d26 0x115c75686bb0a16 0x215c39885650cd2)) (q (w 0x16bc2db881d0b62 0x241c42e8001015e 0xb1c40b445780e2 0x2bc22b84330c32) (w 0x16c442b85b7103a 0x1c4483885d0002 0x1cc630c862c88af 0x235e2fb8a0104ba))) (q (q (w 0x204c46b87310865 0x16bc2da88570ac2 0x71c21947318bee 0x7a42c0864f155a) (w 0x21542fb8731103a 0x217400085af08ae 0x2bc334890700e2 0x1ff407f8b0880e3)) (q (w 0x71e2ff8dae815f 0x135c15883ff12a1 0x6a41c78359075e 0x170442387fd0a76) (w 0x115e03884990962 0x232430a81c7121d 0x2e020e3c4570b82 0x286a22bc6150c2e))))) (q (q (q (q (w 0x1aec32786931842 0x71e2e181c68e63 0x1c246bc1d31d05 0x9cc31749399c86) (w 0x255630a8daf0bfe 0x1efc055808b0f51 0xebc15882bf15b2 0x1ff4722838f0352)) (q (w 0xd242e183a7109e 0x235c4aa88c90fbe 0x170c03885c1108e 0x19d445545c18692) (w 0x71e2e181c70b82 0x34222e0c0851601 0x3fc77d46758c2e 0x24c40e980710ffa))) (q (q (w 0x71c32e88ab0cba 0x235e30e8dae838f 0x2ee24aac0ff1425 0xd24509496d8b66) (w 0x186c57386d2934f 0x17fc2fe8daf12b2 0x285e347890f0d76 0x2be2d98499015d)) (q (w 0x2ba50dc2e50605 0x22ac0e388b5134e 0x211c4898907108e 0x9c42c040af920e) (w 0xcec73941c7889a 0x1584556827306fe 0xa840e3864f0cae 0x17dc3328c0b0c5a)))) (q (q (q (w 0x2bc03883a70b96 0x2bc483882e815f 0x1a4c610825c815f 0x16ec66b49a78c9e) (w 0x1ac0db815095cf 0x2c063b08e9495ef 0xdfa584c065029d 0x1dec4fb4b1b8676)) (q (w 0x188c53f46058c0a 0x1dee0e682fe8c47 0x1fba4fbc2eb1b9d 0x170c62847ef8b96) (w 0x26ae2d989aa94ff 0x2c0a38ec6650e39 0x170c33a4b038cda 0x2d461e98b528ceb))) (q (q (w 0x382a5a9c26517a5 0x70c5ef4b67893e 0x2dc61e88e0c96d7 0x37d213dc12704f5) (w 0xf3c4d04b838cde 0x2e761e88e6e9343 0x348a4d4c3d11351 0x16cc70f4b9f9816)) (q (w 0x2e962d989b29743 0x27a25d4c3671c99 0x27a635d86bd0d26 0x18b25d8c61f0c69) (w 0x119c35b4bb99b22 0x241c49c87de977b 0x2f2605780bb1273 0x142c1ef81830d7d)))))) (q (q (q (q (q (w 0x24062e589008307 0x1efa5e7c079085d 0x2f4e0dd83491a0e 0x2394285855b16ba) (w 0x241c4178bc900e2 0x1ff41c781a90176 0x232403885651272 0x193c40940bb920e)) (q (w 0x10cc5008aad04ba 0x17dc2e5862d0542 0x241c05d88ab1816 0x7b43b840bb9792) (w 0xbac3348aad061a 0x285c0b28dae9027 0x2ec0b2cc110cd2 0x5da05dc9071792))) (q (q (w 0x10dc186890f14e6 0x744181417795a6 0x27c45e98a84886f 0x10a2472c2eb105e) (w 0x156249cc1630986 0x285e2ad89c10a8e 0x5de33482eb02ed 0x196a569caa90d99)) (q (w 0x12bc2a883470d66 0x112c243869302e2 0x107c18c831b04ba 0x276c11f868d0ac6) (w 0xe4006800b15ba 0x2ca40ba83fd12f6 0x10aa18cc08f0bae 0x1a360a784af80c2)))) (q (q (q (w 0x1ace334837514e5 0xbac4fb89f30dd9 0x276e5e087c88ddb 0x7da0bbc177015d) (w 0xbac18889f311ca 0x19a407281a9071e 0x2ec3fe8021015e 0x241c0bb88c900e2)) (q (w 0x241c01080ba82ef 0xa84219881291cb 0x302c682862d1566 0x23940bb85f70b96) (w 0x38ac057c0af120e 0x116400a870082ef 0x1fda380c5470a82 0x902409c7d901ea))) (q (q (w 0xdd421987070412 0x23940478669129a 0x17642d780bb01ca 0x181c00740af815e) (w 0x181e21982ec8bb3 0x211c0bb89130175 0x2be0bb80af02ee 0x338441385b11051)) (q (w 0x257c0c184b68177 0x2bc00085af0932 0xa7454e8d8c82ef 0x18642d5863507fe) (w 0x60e00085af042a 0x239641985b51171 0x45cd8d270fe9 0x257a489c0af00e2))))) (q (q (q (q (w 0x29ce07f8359171e 0x15fc1ef84f712bd 0x158405780010b5e 0x2e0254ec6650bee) (w 0x18b2594c6910cea 0x1a3c55684330c3a 0x16dc15b4b5d8bee 0x38bc3d8854117e6)) (q (w 0x16bc34786151572 0x2e3e05780010176 0x244c2db8a730fcd 0x2e3c5a680711736) (w 0x18da489c0af0002 0x60c12e85ff0ed2 0x16bc48986b305d6 0x60e05780010176))) (q (q (w 0x16bc0e38b2f1539 0x17dc33280af0002 0xada359c1830ac2 0x14a430d80ed0b6a) (w 0x239465a862d0a42 0x115a489c5f70b5e 0x2ca431686b70a42 0x1acc2bf83eb16ba)) (q (w 0x42d789130ac2 0x60c2fb8665015e 0x2b9c13c844c88af 0xac42f3444d8ac2) (w 0x115c39f83491816 0x1c42d784990306 0x135a0c1c0af0002 0x115e1c7853b15a6)))) (q (q (q (w 0x1f8a359c7070c69 0x257c72183df02ea 0x13de0c1807109ee 0x135c1ff820f17f9) (w 0x13dc3478ab90a5e 0x2bc00085af0932 0x16c445c44f78306 0x16c4420473f915e)) (q (w 0x28a426c4913907e 0x25ec4ac8b130a5e 0x1cfc0c185af0932 0x13de27b80af0002) (w 0x363426b8e8d0341 0xf7c22d83e31d92 0x126407d895f096e 0x68643a80010b5e))) (q (q (w 0x136432b811f1b35 0x16bc24c853b08ae 0x1c427b81830002 0xc643ec4a29815e) (w 0x134c2d888b10342 0x60c00084b10d36 0x68605780710d86 0x68467283190fad)) (q (w 0x13dc3618a291226 0x1c400084b109a6 0x2d020d0c183015e 0xc663f487cb052e) (w 0xf7c18281cb0515 0x12640bb84b90692 0x5de2fb86650306 0x3462145c58d09ad))))))) (q (q (q (q (q (q (w 0x1f142e8808f1666 0x3ec07285f70b5e 0x2bc000817701fe 0xc620bbc1a10306) (w 0x236c0da84891d42 0xb743d68b150fd2 0x17dc0bb8c0b0c5a 0x42d781a10aca)) (q (w 0x60c0578071074e 0x6866f8897e82ef 0x36bc246850301d9 0xc66608845f0ee6) (w 0x1f6227bc6690c0d 0x1fd2281c7d70b62 0x140c40980f50b62 0xdbc4a487c28c0f))) (q (q (w 0x11fc10787e3023e 0x5dc0c180711166 0x1cfc18c8dc48ee7 0xc6617586690ac6) (w 0xc6445981ff0ee5 0x5dc34d8eb90b62 0x6840c180af0002 0x16c418c88b308fe)) (q (w 0x2bc000869b1d72 0x1a2a0d0c1770306 0x36341ff820b1692 0x11fc08f86690932) (w 0x83c175831d070a 0x13da18cc18302ee 0xc641ff80e50416 0x5dc23f811f1b1a)))) (q (q (q (w 0x972105c1a10306 0xc66334843316e6 0x338c19182a91945 0x5340d181b7023e) (w 0x1f94120806102a2 0x16bc18c8209058e 0x181c25b850b1b92 0x424c820b0a06)) (q (w 0x2bc038818302ee 0x1c46f883fc80e3 0x12c426981a10d86 0xf72038c1770306) (w 0x1c440098015001e 0x1484294864f155a 0x1c40f48a1f0e3a 0x1aea038c18302ee))) (q (q (w 0x6620bbc64f0c92 0x256418e865705e2 0x37cc68c4183841e 0x2d4a105c41f0343) (w 0x74c4ae42a98696 0x13de09484d887fb 0x2492103c041040d 0x11362dd85f7089a)) (q (w 0x18d2303c3e916fd 0xd4264468b8c32 0x1c761fd8a0b0e23 0x1cc41cc83c10d15) (w 0x1dce293855b0b86 0x1cc2409c2270609 0x2c7447149498b86 0xc924aec6670d1e))))) (q (q (q (q (w 0x16dc41c4a0b85c2 0x136c23d8b70943f 0x28a632182e511be 0x29ce29085291a35) (w 0x15842de88ed0b01 0x72c0e988890cca 0x5340348a290606 0x20ec4118eab024e)) (q (w 0x28a6038858b0d36 0x2a762b085bd1315 0x33e4569c1150995 0x199c34884a5142a) (w 0x2c76293855a962b 0x1f5a504ca291412 0x113618281d3089a 0x1f4c29386671291))) (q (q (w 0x199c226494980e2 0x1f2c03887d30a4e 0x2522226ca090f92 0x1136504844d0692) (w 0x8f471c827d03f5 0x282614e825c9293 0x28a616d89bd0c6d 0x6cc6ef88a90765)) (q (w 0x2ca65a985749153 0x2cbe1ac8a191151 0x2c1a5a0c5270fe1 0x1faa583c3dd07b2) (w 0x2d2672188350e12 0xd761a6835d0e55 0x14c424f868709f5 0xc140eb887896bb)))) (q (q (q (w 0x5ee17d817a83af 0xbee2268a671691 0x2de2533c01f0aed 0x237a5a4c5fd1ada) (w 0x1cc41a483011d9e 0x149c33381a30b8a 0x1cc25b9c0710fa6 0x149c33385c51bde)) (q (w 0x1f2c5b980710fa6 0x1f8a5b9c44d05f6 0x1f342268b731166 0x18f451e4b7385f6) (w 0x171439883490602 0x149c3e58667089a 0x2de603882fb0fa6 0xdfc4ac82f10649))) (q (q (w 0x2de43f188f312ba 0x83c2938b73023e 0x1c43e98667089a 0xc025b9c2fb0f9a) (w 0x195c18e4b7985c6 0xffc30583850b5a 0x136426e890911aa 0x1f8c107853b1213)) (q (w 0x38da0bdc4d302f6 0xc841cb82f30d56 0x2dcc0bd811f0646 0x5ee22682fb041e) (w 0x24fc26484a70229 0xee217dc3ef0a4e 0x11361ab830504c2 0x1faa3a1c4410e85)))))) (q (q (q (q (q (w 0x541eb4b7399ca 0x2e3e1fd83f50026 0x2dce0bd80f316e5 0x1fc45b986670ee5) (w 0x2dce0bd80f300e2 0x20d2584c1291611 0x2f265b98bc199ca 0x1c449487731075)) (q (w 0x307a3b9cb731792 0xe261dc83b30712 0x1ec42fe85410eed 0x20043478d991572) (w 0x1fc43b9817b01e6 0x2dce0bd80f300e2 0x20ec0bd80e509a1 0x2dcc3b9884b00e2))) (q (q (w 0x14c424f84d88ee7 0x2c4432a8ab096e7 0x21942e184cb1563 0x199c0bd80e50a4e) (w 0x5ee3b980710fa6 0x1e3a3b9ca9109ad 0x47c6e3478f825e 0x23543b986cc9523)) (q (w 0xd2411a86ba8ee7 0x2f260d188d59646 0x83c3988b431641 0x1cc629386670b8a) (w 0xff443880e505a9 0x28d418242d58cce 0xcd251ac1d310e2 0x199457343358166)))) (q (q (q (w 0x1ad41e086f495cf 0xb945d34b218732 0x16c44534b43860a 0x2f6e0938cfc97a7) (w 0x28a25efc6590639 0x7841864a298bae 0x5960b2884697cb 0x4c1ed8115099d)) (q (w 0x180c5c78015001e 0x1a445c74bef8cce 0x2c722b3ccb70ace 0xf7c4364bfd837a) (w 0x133e32885eb099e 0x194432082a50d6d 0x149c33382d51cea 0x133c35d42a583a6))) (q (q (w 0x394152834919d6 0xa96293866707fa 0xa9216ac651098d 0x157c37a44cf8b6e) (w 0xdfa1b9c3730732 0x149c4198d65067e 0x3734457437f894a 0xdfe333837f054a)) (q (w 0x2ec436c5411571 0x17fc358837f169a 0x2fcc26782b686ff 0x1ac62938b3e899f) (w 0x22bc5a682a51065 0xdfc26786b117e7 0x238c5f9437f8bfa 0x7da1bfc37f0a4e))))) (q (q (q (q (w 0xde41758bcb13e2 0x1ac607289fa899f 0x2fce5e188e3834a 0x156c69281a31409) (w 0x37242674c058a4e 0x367a604c5270cce 0x32cc32c882d0072 0x304e293811111ea)) (q (w 0x304c3f188d70631 0x1bda46bc5271b92 0x253c26c46f78a4e 0x30562938497024e) (w 0x218460a86eb1a49 0x125c6df4c158dee 0x349432c8cc8985f 0xe644f44c318a4e))) (q (q (w 0x1c1c6be825c93d3 0x17dc3278693049a 0x175c07e424d8b9a 0x95a07ec25305b6) (w 0x2d6a12bc4d108b2 0x25744ac8dab0a82 0x257629387e30a56 0x7ec3988de9083d)) (q (w 0x175c7508e5112f6 0x1cc629384d312ba 0x23d426586eb0fc5 0x18745c08861094a) (w 0xb1c2eb88170fca 0x149c6e486670632 0x42439d83d892bb 0x15340fd84a50996)))) (q (q (q (w 0x70239dcea11ca2 0x121c40b8ea105ba 0x149c2ad8551091a 0x9361268566986f) (w 0x189410b841b0b59 0x106e06c8114842f 0x36522b3c0f307f9 0x199c5c78bef1ada)) (q (w 0x151c31045ad8a4e 0xc666e483188c43 0x250a312c45d07c9 0x6940a74943837a) (w 0x313615983b697df 0x313256cc5c315b1 0x125c6d44c4d871a 0x199c16a86ba989f))) (q (q (w 0x1d1e128874685ab 0x5fe0bf817d0609 0x74c73a8b4310e1 0x2d8e0348b629687) (w 0x230a506c0691419 0x21ec3634c5397aa 0x13640248b9c8d8f 0xacc1ae487b89ae)) (q (w 0xffc26a868c98ab 0x3f607e89e889ab 0x242a346c3930d99 0x215264ec379164e) (w 0x1a2a650c8570b62 0xf6a345c319058e 0x3cc5974ca7801e 0x1b6443986e2965f)))))))) (q (q (q (q (q (q (q (w 0xb9409481dd0e1a 0x1134182828905c6 0xee41d983010296 0x542655c35901e6) (w 0x3cc6558a4b9496 0xa9442a4cab86b2 0x2c745fe895b103a 0x1f5c15287ca97fb)) (q (w 0x32ee5fe8cb38f92 0x15442978cd91809 0x32ec602c1270a4e 0x2f3c207854c9977) (w 0x23d443284d1094a 0x2f3e29385510222 0x30c2604cc090f99 0xdfc4794c318222))) (q (q (w 0xa943dc437f9066 0x2ec65d42a58f5a 0xfbc2e58bb89977 0x30143e64bb98bee) (w 0x32ec6e48c31099e 0x134c5dc85270cce 0x149c333837e9863 0x156c3338bc91036)) (q (w 0xc7a1bfc3a70a4e 0x1aec57f865302a6 0xee41db8349070a 0x199c0dd82a5057e) (w 0x32ca0a9c1a30a4e 0x156c1bf8153180a 0x199c5a441538a4e 0x235446b42a58a4e)))) (q (q (q (w 0x30521bfc5270cce 0xe9c0a9837f19ca 0x68c5dc80bb1862 0xdfe26985270ab6) (w 0xd7257fc03303e5 0x1542134b4996fa 0x24ac3f14bb98862 0xe641de8c969257)) (q (w 0x95c39d4bc98cb2 0x39445e7897b090e 0x175c15285511d42 0x95e293866709a6) (w 0x3274293866701f9 0xdfc12b87cd01fb 0xd646f0473b980a 0x1cc661b873092f7))) (q (q (w 0x1cc63988c3712b9 0x23524aec1130f45 0x2c740d185270cce 0xe9c1bf87310e76) (w 0x4243ac47318e76 0x1cc239dca9702c2 0x12846f24731980a 0x23560d98caa8eb3)) (q (w 0x936293824d196d 0x2fba1bfc73106fe 0xe5c5014731824e 0xdfc5fe817a9407) (w 0xe341d8415382a6 0xdfc12b817a871b 0x95e609815382a6 0x133c60a8c2f1a49))))) (q (q (q (q (w 0x30242938dc90cce 0x235a5e7c15304ae 0xe3c6f048d7982a 0x1aec5f7c3490f8a) (w 0x149c12b8667046a 0x2f3c1d388d719ca 0x133c567423582a6 0x372412b86671812)) (q (w 0x36aa267c52702a6 0x5dc34885fd042e 0xc645f786bb0d7a 0xe9c46b8e430f46) (w 0x3940858113099e 0x149c1bf8667046a 0x10ca0bbc25702a6 0x336c32a8bd11842))) (q (q (w 0x149c6e485c31a4a 0x8d612c8318842f 0xdfc12bc5c70d15 0x54e0bb81530a4e) (w 0x95a0bbc20f1179 0xf6457d42578a4e 0x2194084815704b3 0x149c728855b109e)) (q (w 0x3172267c37f02f6 0x18d414d85ab082a 0x149c18c8619042e 0x54c26782570b5e) (w 0x199c481415386fe 0x54c1bf85610b7a 0x85e2a284e482a7 0x95e30a85930c69)))) (q (q (q (w 0x230c2a28c291161 0x1866447888c899f 0x2562267c4cf1135 0xc744158e3905a6) (w 0x16540fe82250b5e 0x177c2ee814f0b3a 0x47c3698317044b 0xffc5358859035a)) (q (w 0x315c69b878109ca 0x892345cadf0a8a 0x2e2245ec653035a 0x168c16780870bae) (w 0xe7455286d50be2 0x235c45e885891af 0xffc08f868b0ca6 0x315c69b878109ca))) (q (q (w 0x1672345cadf0a8a 0xffc270889d03fa 0x16762a285df0bba 0x53c07d80431e15) (w 0x8943228b6d0296 0x47c09d87810032 0x21640d6859d157e 0x125c2518a6b111a)) (q (w 0x315c34586510cb2 0x21cc2ef824f0bc2 0x133c461889b0a8a 0x3c00a8780844b) (w 0x16d42ca424f8026 0x21ce25184e48d17 0x2b7a112c2250fb5 0x89409b8de70b3a)))))) (q (q (q (q (q (w 0x89644d88c3099e 0x139a267cd9d09cd 0x4dc18f86590a5e 0x17844ee86c318a6) (w 0x16d42cb459d8bba 0x18ca45ec5df0bba 0x3cc3fc48d795a2 0xe641e088d69207)) (q (w 0x235e2fe86bd12ea 0x1fe4446849713fd 0x154443984e50a16 0x8942ce87db0816) (w 0x185c58549ff9136 0x2c2e32584e4959f 0x2adc42183670ff1 0x2f3c023888c979f))) (q (q (w 0x142c09d84e10f02 0x3bac3648385099e 0x17742f085db0d4e 0x3baa267cc57117e) (w 0x133c439888d008e 0x6546014047917e 0x226c0238224832b 0x824183831c808f)) (q (w 0x27c459c84330056 0xbac6ee8c570f02 0x8a417c43078cd2 0x5441dc81fd042a) (w 0x216407a81b31152 0xd2421983790ff2 0x8a617585df0bba 0x93e2908529049d)))) (q (q (q (w 0xe1419282150631 0xbac2ee85e10d92 0x4e44f8878085f3 0xc92267c66905d6) (w 0x22c445e81fd13ba 0xbac2ee85e105f2 0x1e04114861885f3 0xbe409d8139099e)) (q (w 0x8a612783071056 0x240c364819518a5 0x17742f082291086 0x8942ce87db0d86) (w 0x6564ff80471136 0x11c0ca89071175 0x11c2978bd4808f 0x264425b4047844a))) (q (q (w 0x8962858349032b 0x388a114c1a30295 0x93e12984410c4e 0xbe644988851159) (w 0xc1e428815310a5 0x1fc2267c5210aa1 0x6d475144e18e12 0x190c172819e8b3b)) (q (w 0x6b40d587ae833f 0x186602f83248bc3 0x20f2454c53f099d 0x7ea45dc83b00e2) (w 0x15ee120823b0af6 0xbcc2bd807b0279 0x8244ab831d14b2 0xdec1de83c10732))))) (q (q (q (q (w 0x15ee49d86bb0d6e 0x22ec3f88709110d 0x11f42cb48bd8cce 0x1d5c0fe851d080e) (w 0x1b9436e83210e3e 0xfc033811f0242 0x16c42ae81510296 0x252435e49038c9a)) (q (w 0x83c18e83bd077e 0x2646332864d0b8e 0x225c44c82971205 0x221c43387b70faa) (w 0x22f645e87d29207 0x199c332890300e2 0x227c05789269207 0x22f633388bc815f))) (q (q (w 0x1edc14b81c91205 0x240e45e80710faa 0x264441285b707f9 0x1c414b88971206) (w 0x199c45d80af117a 0x1a44290893b0cca 0x6f40df81a31152 0x158c58a40af920e)) (q (w 0x3cc0e448bd927e 0x1fcc3db87d5104a 0x6fc0d1893b107a 0x2bc45481bd0af6) (w 0x1f4a057c6910a42 0x1c40a988bb09c2 0x224425288bc89c3 0x2bc038817b09c2)))) (q (q (q (w 0x22a434885211276 0xb0a057c907037a 0x2bc52842c38a82 0x13862328452815f) (w 0x20ec4838153108d 0x2ab42fb83728af7 0x33ac2be82d486e7 0xb562938bcb06f2)) (q (w 0x154417d84871ca5 0x2bc16a85ad0a4e 0x1ff45ed857a85ab 0x54c52881a30fbe) (w 0x1aac1e142fb920e 0xde45938693117b 0xb5417d893b177e 0x2fcc3e942d58a4e))) (q (q (w 0x15ea17dc2d50fe2 0x1fc40d182fb19fa 0xb543e98a51024e 0x2f2c1bc83ca85ab) (w 0x221c62b8ed885f7 0x13845df85270a9e 0x8b21bcc2d505f6 0x20ec03581d30b6e)) (q (w 0x1ed441188911112 0x86c5fb83cb8fa6 0x29b4190825303fa 0x441bc86770272) (w 0x16dc2b344e185e6 0x241c2b3c89f0fe6 0x1f5441288970a4e 0xb54270883d110e))))))) (q (q (q (q (q (q (w 0xf2a270c2c906f2 0x221c09c832103fa 0xbcc270865d0cce 0xf2e164837905aa) (w 0x1ac2db8c330641 0x208c0e987d30f6a 0x102c27244e19112 0x6ac67e87f08af7)) (q (w 0x1ed4270865d823e 0x199c49389290fa6 0x1ed2270c2c90c9a 0x2ca32ec2c90cba) (w 0xc8c32983bd1896 0x8b40fe8a510642 0x74c44885b70cba 0x222441d867700d6))) (q (q (w 0xde43e987b51046 0x3492270c4e10592 0x1976251888f022a 0x1f544128567112d) (w 0x149c483865d107a 0xde416a83cb09c2 0x138607987f28797 0x1af42c3837b15fd)) (q (w 0xdee1f5860308e2 0x346c2b3c5430aa1 0x19441b9458786f6 0x29cc2a1840b09ca) (w 0xde444380af0b0e 0x35a21b9c3cb05aa 0x16b42a1887318ae 0x1fca2c3c4a3111e)))) (q (q (q (w 0x5422d6c151034a 0x13842d646038346 0x2bc2c3883d0faa 0x1ac72a87b689c3) (w 0x161c3ea882509c2 0xf2c1b98527015e 0x9341b9c2d506f2 0x93407e8372849b)) (q (w 0x82450c831c81fb 0x28a41a483bd0732 0x11943f8883b01e6 0x3b6409c8a6c849b) (w 0x9341bcc2eb19e6 0xdcc07e88870fa6 0xe5c0b940fd85aa 0x12ac09c831f01c6))) (q (q (w 0x176435e424d85e6 0x139c274854f07b2 0xb5623280af11d2 0x194432589bd0d71) (w 0xc7c53683bd05aa 0x2bc12684651bba 0xef44ab839885ab 0xdcc65784e686e7)) (q (w 0xb54329864d0cb2 0xc5c45e42d588ca 0xd1c355431785e2 0xa4c11d43cb8786) (w 0x2cc1df831b04fa 0x11940d186b90796 0xc5c08f80af02e2 0x78c6db82848527))))) (q (q (q (q (w 0x1abc270c4e507b2 0xbda2c3c6510a9e 0x27a22d6c77719fa 0xe6c059831b0b0e) (w 0xa4c34986ab0786 0xa4e09d89c908ca 0x26f435e854f09c1 0xf2c05983bf0636)) (q (w 0xc5c14986470c96 0x2bc126817108ca 0xaba149c2d50276 0xf64007848b0912) (w 0xc5e294854f09ca 0x15442a185fd001d 0x112422185ac8797 0x25d418b81a30796))) (q (q (w 0x2f24104831d062e 0xa4c1de83c10732 0x93416a811f0276 0x2bc23283790232) (w 0x2bc2149c0fd0962 0xb561df86ab0782 0x227218bcea50d91 0xdcc329864d195e)) (q (w 0x119409d8ddd041a 0x36dc4de82848797 0x1224319428583c6 0x14a42a78dab09d6) (w 0x5c416a89bd0d7a 0x12c41bc8119049a 0xa4c23280af01fa 0xf0c05982850636)))) (q (q (q (w 0x1e8c232817105aa 0xde408c824d0796 0x2bc14980fd0962 0x8242eb8e38850b) (w 0x5c416a82850732 0x9341e587a308ca 0x3f425883790232 0x2eea08cc0af0526)) (q (w 0x1af4285852918f2 0x5440338063137a 0x11940d18047015e 0x1fcc07a82c90f6e) (w 0x26c444b417180e2 0x3f403887d502e2 0x27441b941718232 0x1fcc0d180f502e2))) (q (q (w 0x1c408c87d508ca 0x2f0c41e411981fa 0x5c603880e501f6 0x114c3db81a30391) (w 0x46441282fb0592 0x3f403887d502e2 0x225c16f8e32849b 0x302a142c5af0b6e)) (q (w 0x54403587b705be 0x46441287d502e2 0x1b82149c0fd00e2 0x38743ea81710a16) (w 0x93441e81190526 0x225c1fe80fd00e2 0x1ac3db82850526 0x2094483889f02a2)))))) (q (q (q (q (q (w 0x20f43ea81710232 0x5c607e8071049a 0x5c416481ab0f6d 0x5c607e80710faa) (w 0x542126c5430af5 0x3f40d586770042 0x8e4498428580d6 0x1efc07e806b050a)) (q (w 0x46441782c9120e 0xf0435e4239920e 0x315c63283da850b 0x150c205824d18e2) (w 0x241c11c87de8527 0x6ac6da87a68473 0x14a41bd42d58296 0xde60e487bc86e7))) (q (q (w 0x159c126850b1931 0xdec1bc82b686f7 0xbec14b837306f3 0x3f40b88119015e) (w 0x272217dc1bf0346 0x1eb21b9c0e51786 0xdee0e487b907fa 0x1044414855d0a39)) (q (w 0x192c69d43cb87fe 0xf2c27484290ca2 0x47c09086e50e3e 0x52c030806300ce) (w 0x207c41387ab02a2 0xde42948bbf06f6 0x68c0df82fb06e6 0x3f40b88119015e)))) (q (q (q (w 0xbee0358ca880c7 0x47c17d82c90f65 0x3c2f483db09d2 0x2a3415b8013002a) (w 0x46405780631512 0x17a478b406382e2 0x5400780ed07ae 0xa143f242c98026)) (q (w 0xa162948a890bfa 0xdce2d785b50592 0xa4c1b98285056d 0x8e408c80af0b5e) (w 0x235c544428582e2 0x17ac50f43738a52 0x1f5a1bccb210d72 0x1f2c1bc837b8b96))) (q (q (w 0x19443258ed9052e 0x934546829318ae 0xdcc6d585430ace 0x8e414280630f92) (w 0x3f4258811902e2 0x225a031cf29015e 0x2be412889f0b6e 0x3f661180711a35)) (q (w 0x4665b0893d0d6d 0x5c65468b6911d1 0x8e609d813907ad 0xa1663a88ff09ad) (w 0x6e0a7801b0295 0xe921b9c2b918f9 0xc8414e82f10d56 0x15145ad43798646))))) (q (q (q (q (w 0xf2e0df80ca874b 0x131a1fec08b0f59 0x11965c784538a4a 0x139a245c3650ef5) (w 0x1386328867f195a 0x13ae32686591a55 0x166219fc33f0701 0x20340a780410086)) (q (w 0x23141af88ac8703 0x99435388308a3b 0x147628e83b10572 0x15ee1ec83db09c9) (w 0xc1c2c3c00110a5 0xd8448c830e860f 0x157a2d6c2f50692 0x39cc1e485d985e2))) (q (q (w 0x1abe1c38b528cbb 0x1dee5248b6509b9 0x1ee607983670609 0x271c2c147bd83a6) (w 0xc1418081cb0c7a 0x20c583489d86b6 0x1e3c107823f1bd2 0xbb619b82ec917b)) (q (w 0x22ee41e81531175 0x390246bc5f715cd 0x15144cb48ff88c2 0x1ece0d787b29207) (w 0x3aa2493c47b1259 0x127425b493181de 0x156a077c0ef1277 0xd2465c493d8a4a)))) (q (q (q (w 0x26464f584b692af 0x26c62cb847b17ad 0x26f62cb8c870b29 0x15524e8c75307c9) (w 0x39822aac53f0a3e 0x14c427b49dd8bd6 0x3a428d86e5093e 0x1de407b80fb01e6)) (q (w 0x146e020814c89ef 0x1de617586691b89 0x27a607580f90dc9 0x131a4ffc66b0999) (w 0x14fc69b4a198cde 0x171434b86b29453 0x542359cab90c2a 0x1a9a524c14f17d6))) (q (q (w 0x6e61b482bb0372 0x2a9215dc10f0999 0x29461758aef00b6 0x2b9e083810d0f3d) (w 0x1e7a15ac1330569 0x334a578c12f0266 0x3a9c1da4aff8222 0x98466743b58aba)) (q (w 0xecc1998b2d044e 0xc00383b50772 0x88464643338aba 0x1a043cc870d03b6) (w 0xc5ba872d0dc6 0x1a7c2ba41db865e 0x23146418b7503b6 0x39fc27c8333065e))))))))) (q (q (q (q (q (q (q (q (w 0x52c07480d10c8a 0x39d20edc55d029e 0xafc3fd4333941e 0x8bc2028b6a89f3) (w 0x20cc4728b590b32 0x1a7e45c88831186 0x23223fdc417159d 0xe43884a0f922a)) (q (w 0x34741f78d168e23 0x29b4178825c959f 0x1c442858590960f 0x9345c04b158396) (w 0x2c86251890d0a3e 0x14fc5c784531701 0x114e33584a30a86 0x2254242866b1641))) (q (q (w 0x2c9e2298e3e9643 0x2972596c1391715 0x147c0074a5d882e 0x93459cc7110a4a) (w 0x139a5b2c4a3165a 0x2ce62518b390a86 0x2e043ce85430831 0x1334292851f0216)) (q (w 0x2ce40fc866f1432 0x243437944198946 0x128c27385430a7e 0x106401c81f90cde) (w 0x7e644a8b2116ca 0x1066251853f09cd 0x241445c873f0ad5 0xf7c45784a30396)))) (q (q (q (w 0x283c59080390472 0x25bc71146f3912a 0x19bc6344b3984a6 0x104459c81fb16cb) (w 0xb403d879d084e 0x175c21885d70946 0x225459081f90de6 0x24f42aa8b8083f3)) (q (w 0x9941dc46f3951a 0x1cec0ae4b2184da 0x24d4106879c8e77 0xbac3378245063a) (w 0x9160f081e70166 0x296438a80e519a1 0x2004175866f027e 0x22540fc88a3048a))) (q (q (w 0x352c57e879c848b 0x7c4059871501ca 0x2004175824503da 0x91644a81f91146) (w 0x200257ec5610b51 0x54c465884b0f72 0x1a9a59cc1cb1146 0x2ce25b4c59116f6)) (q (w 0x7e444a8a0f048a 0x316c23d8b68848b 0xb9446f80f709b6 0xbfc182863d0c86) (w 0x2dae09382fa96d3 0x6940a580e50335 0x228c400866f024e 0x283c44a82451672))))) (q (q (q (q (w 0x129c5b2424583f2 0x1e7425384cc9673 0x10c4213807b18ba 0xf7c42585d70cde) (w 0xeca5b2c6410aee 0x83c1c2836f0bc2 0xd245b2873f02ee 0x19bc0f386eb129a)) (q (w 0x218445181cb1096 0x1bfc160436f8aca 0x1c8c372872f0252 0xee41d982890e56) (w 0xc1407b81ad0dd7 0xdbc1ad82e505c6 0x72c44188c31066 0x218445181531196))) (q (q (w 0x16dc1ad8b4286df 0xa3c1988e6696cb 0x8ac1d88bf507ca 0x1b8c17386d896eb) (w 0x542173c3e50e96 0xb9c0348025035a 0x228c0c488831186 0x91443081cb03f2)) (q (w 0x230c5ba82b30c86 0x21842db86410aee 0x2dd60e58a0f048a 0x307c52487511725) (w 0x1d547654a49875a 0x1d2c10081230eb2 0x2fd41f282e71e16 0xd3c1b08a490456)))) (q (q (q (w 0x15dc0c48b6516ea 0x17bc2f6836f0b6e 0x232c0e588831186 0x7e4451889502a6) (w 0x1904507824510c2 0x34472142e78c86 0xcc4147872b0dca 0x8c411580691182)) (q (w 0x72c44188c30312 0xfbc05e436f8c86 0x1d2e10e866b11ca 0x1b8c1a783311a9d) (w 0x232c46185f30f12 0x7e4451889502a6 0xb9c507824510c2 0x1d6426a84da8663))) (q (q (w 0x1c941f785cb0246 0x1aa4393835b075a 0xacc19884611766 0x54c46588c306de) (w 0x91443081f91146 0x22bc3a586430c7a 0x225450785eb05ce 0x8c403088848663)) (q (w 0x72c3a583310572 0x283c1228861112a 0xcc617388af0bd6 0x1b940948b3111bd) (w 0xee41d982890e56 0x3dc23081ad1642 0xb9417183050b22 0x20cc0f4884b06b6)))))) (q (q (q (q (q (w 0x230c17388af0662 0x54c46581cb1106 0x21840fc88a3112a 0x2002173ca0f048a) (w 0xb9c353833186c2 0x22540a988cb0c7a 0x91443081f91146 0xcc446542e7941e)) (q (w 0x228c122886102a6 0xdbe44a8a0f03f2 0x21841b781ad0771 0x268c375436f848a) (w 0x7a40bb88af0e7e 0xe1444188c3043a 0x307a1d6c8cb0766 0xeb4419806516fa))) (q (q (w 0x2fc4721801b01ce 0x220c46181271c26 0xeb646583610366 0x20023a5c33f1b59) (w 0x2884425836f075a 0x72c122886105ce 0x7e445181531196 0x135a122ca0f112a)) (q (w 0x1cac4968b310802 0x22e413284610a22 0x190c6e586a70d52 0x220c46182e10c7a) (w 0x25fc3a5879c85cf 0xbac0f081e715fe 0x2fc41738a211096 0x9143f181cb0e06)))) (q (q (q (w 0xecc1448385074e 0x54c46583610772 0x283c0fc88a3112a 0x394182892a85cf) (w 0x1e721b7c2450396 0x361c682888500f2 0x6ec04580cc875b 0xee415882bf0f86)) (q (w 0xd8441983ad158e 0x1f8c17381531196 0x22540fc88a3048a 0x2002173c801141e) (w 0x203a173c2e70352 0x25fc39d4035806a 0x218444a81bd006a 0xd612287e305ce))) (q (q (w 0xb43ce8d8703ed 0x291c6ff8ccb04f2 0x225401a884b1256 0x1f8c1738861037a) (w 0x25fc0ae4035848a 0x2c5239dc1bd075b 0x232c39d880106ce 0xdba39dc8a302a6)) (q (w 0xd439d880106ce 0x9143f182e710c2 0x7e445181531196 0x362a01ac895141e) (w 0x2254084879d037a 0x6320fcc1bd075a 0xd8427c424586c2 0x6ec40087c305cf))))) (q (q (q (q (w 0xdbe0a988cb1066 0xafc0a982451195 0xdbc1d6473b9066 0xdbe44a81f910c2) (w 0xeb61998a9910e1 0xec434f83851801 0xb8c172897f0566 0x2a6c0e882e10c82)) (q (w 0xc14180803d0e76 0x7141ad879d1002 0xdbc072892b0212 0x54c46581f910c2) (w 0x4fc44a88831186 0x3bf445741f99066 0x3944958801164e 0x228c44a8833027e))) (q (q (w 0x2d341d6436f83f2 0x2e3a1d6c833115e 0xeb422989ff1abe 0x128c69288cb0832) (w 0x1e742298c568d3f 0x232c1d68deb0d3e 0x38fa1d6c4a31a4a 0x19bc6958b810a86)) (q (w 0x106425183ad1096 0x7e44518deb06de 0x34944658331112a 0x7e445184a306de) (w 0x6f43794331912a 0x7e4451833110c2 0x14fc6c241f9912a 0x22742b788ae8663)))) (q (q (q (w 0x257c2d783df060a 0xd6c07d88c90002 0xeb616d823c86df 0xaea20cc4111e2d) (w 0x42c26542bb87e2 0xc12229c66f094e 0xec22b7c26304c2 0x1a7e159838f10ee)) (q (w 0x1a2c362851d1741 0x22b43b0855d0f1a 0x22dc68284550b6a 0xffc208857b0162) (w 0x370c6388c5711d2 0x14d454a81370662 0x21fc45f838f0a7a 0x147629788310d86))) (q (q (w 0x2bd4450849908ad 0x172c42785610f36 0x3c0431846c59a0a 0x1b342fc87ef0c16) (w 0x228419888e90162 0x22dc2da8001158a 0xbd42e58d050d8a 0x20c428e838f0d86)) (q (w 0x15d43968f088d8b 0x27e422a86390e8a 0x2c434f8bd90d96 0x2b14450833111d2) (w 0x22b42db81d30002 0x22fc28e838f0d8a 0x34b228ec8310d86 0x180431b469f835e))))))) (q (q (q (q (q (q (w 0x17e42e686368d8b 0x39438a87ca8de7 0x156c26487e9037a 0x441d852507d2) (w 0x18da39dc6370b5e 0xed42c747458ba6 0x2cec34580ad030a 0x24c072855d0fd2)) (q (w 0x11c426481a3107e 0x14941f4855b0b96 0x20ec424881b106a 0x445d869d0e76) (w 0x20dc2698745108e 0x16bc30584551086 0x18cc30a88410c6e 0x1f4409a81148127))) (q (q (w 0x394c2648a6109d2 0x6161f484a30a4a 0xed62f4840b001d 0xbda1fac3f51a61) (w 0xab4055458f8a3e 0x17a61b088e6855b 0x1f42345c1bb0ab5 0x97209ac1350262)) (q (w 0x248c33e42ab8556 0x1d1600581148e77 0x1d2e54688db0ab5 0x1d5609d81390fa1) (w 0x1eb2407cc650fa1 0x6f40df87cb16d6 0x21247388c749247 0x18b430584d31176)))) (q (q (q (w 0x17ac72f8e609257 0x212440d89231256 0x245442384d31176 0x18d414082aa9257) (w 0x31d2155c33b0c6e 0x14ec16d88170c16 0x134c45d88491256 0x163a495c915108e)) (q (w 0x25fe2ad8a8d127a 0x189a4d1c191119d 0x27e631b862d0596 0x1f2c3d682970391) (w 0xa5e0d181bd037e 0x182c352809f18e9 0x1a0431b86350bd6 0x2a1a510c0631092))) (q (q (w 0x291e1df83c105e2 0x157c05982f11ce5 0x288651082cb05ae 0x211a524c5d90785) (w 0x2aa426b4a99922a 0x212c554c53b18ea 0x21242d7849904ae 0x16d4420856100e2)) (q (w 0x2a6410e80011736 0xc7c3298a6a958b 0x20f2563c39d026e 0x2b164258ac50a8a) (w 0x2b1656282970ab1 0x59e165839902cd 0x6363f48b3b0319 0x38141ccc3e905ed))))) (q (q (q (q (w 0x2c562518a5d0832 0x12146bc890d0b1d 0x128c58a89130cd6 0x19ac23282f68b1f) (w 0x2c562fc80bc88cb 0x2c9e1a48b231069 0x2f2156c4910559 0x236c52244918bf6)) (q (w 0x22a4489840b05ee 0x22ec2d78419084e 0x291634d873b108e 0x16bc1dc82b1173d) (w 0x1fa40d9858f0692 0x211c45d89130822 0x1f2a598c69b0e76 0x10445cd8b311d42))) (q (q (w 0x1cec42389131176 0x35246334b318d36 0x163c2d78b31148a 0x211c45d89130822) (w 0x2e7a522c69b0e76 0x16bc522883505b6 0x22ec2088b9b0b1e 0x1a6c39d88471226)) (q (w 0x17dc2d78b16948b 0x302c5224b17948a 0x16d42b088409663 0x2d962d7881b038e) (w 0x1cec42388a91175 0x3a840e04b6b8d36 0x2dd63a58529076a 0xb7458b8b6b196e)))) (q (q (q (w 0x17dc5b287070d26 0x211c45d8a450cca 0x2916598869b0e76 0x1fbc1f582370861) (w 0x2c5e1da842e846f 0x23c2e582370662 0x23a446d4237826a 0x1cec42388bb196e)) (q (w 0x174411b4b318d36 0x1a6c39d88471176 0x341409a42378bee 0x1cec42388bb1662) (w 0x8dc0e3864f0d36 0x8de2e585f70cca 0x195445d824d11b5 0x17dc2e58665038e))) (q (q (w 0x32dc34d873b108e 0x17dc33281c70c9e 0x2d2c35f41c78b96 0x2dd22e8c5f70cca) (w 0x1cec42388bb16d6 0x1a4c0db85d10d36 0x71c16e87070f5a 0x59c41a82370f96)) (q (w 0x944d041678562 0x8de30589bc838f 0x2ef20b3c1671815 0x192c26f842908d2) (w 0x17460428cc689bf 0x1af2349c8db0aa1 0x17f40318b27964e 0x236c2ad83b50346)))))) (q (q (q (q (q (w 0x211c45d840b16d6 0x212a598c69b0e76 0x22ec5988b658a8a 0x1a4c34d873b108e) (w 0x1cec42388bb0816 0x175c69f4b318d36 0x2ba60fe8ae896eb 0x17f40318529164d)) (q (w 0x211c45d874b0346 0x18ca593c69b0e76 0xd74158875d046e 0x10a211bcb23088e) (w 0x2f1c24983df017e 0x1a7c2f586290f5a 0x20d4626838f046e 0x206c42082970aba))) (q (q (w 0x319c3f485d70b86 0x150c2b385271076 0x210c59382f708e6 0x59c41f8a4509a6) (w 0x1d2c0d18b6b1662 0x1a6c39d88471176 0x1ec42a28692817f 0x211c45d80bf1096)) (q (w 0x265a05fc69b0e76 0x1fea0b3c61b0a96 0x1b1c36542378b76 0xbcc09c832086bb) (w 0x1a4e16f86328c53 0x2c32363c4a31855 0x43c74e473b821e 0x4d604281348e97)))) (q (q (q (w 0x24143e882f31501 0x128c363808f010a 0x1b1c1ec4135826a 0x4d4228815f021e) (w 0x4d6251813709d2 0x150c228c52505ed 0x150c1cc44e989fa 0xe6627484c90a7e)) (q (w 0x132427383f10471 0x288a274c3990946 0xe644ff83fb0472 0x3a9c36446c78946) (w 0x15742f68a79125a 0x210c41b86c7107e 0x128c69288490d02 0x1b1e5ab88470b1e))) (q (q (w 0x18cc16d8a470abd 0x14d463a860b12fe 0x20d473085eb0d8e 0x239c59d835506d2) (w 0x11cc3f48d251092 0xbdc2518a5d1082 0x113a1aac50b0a3e 0xed41f8850901ba)) (q (w 0x2c2c2738d370946 0xd5426584c90c8e 0x13a21aac3990946 0x19ca1aac3550a4a) (w 0x7f440243998a5e 0xe14574832489d3 0xffc273852f119e 0x614424864d1082))))) (q (q (q (q (w 0x163c05f890d120a 0x128c2208465107e 0x6165ab8847088a 0x4d43e582291279) (w 0xd540c2811f01ca 0x8a60088744830b 0xbda232c0bf1091 0x288a273c53f0a86)) (q (w 0x1f2c0d2814b023e 0x139c1aa813501ca 0xeda0c2c7e9030a 0x1984263426384c6) (w 0x14260c28b6486ab 0x29ea1b5c68f06d5 0x182c4f245098a12 0x2cec47886a90766))) (q (q (w 0x6144258485107e 0x210405f88490a12 0x1142284c58f1746 0x8e45fb44518a3e) (w 0xe0470b458f87e2 0x1c1a330c55d176a 0x19ce31a86cf0d2e 0x1b1e099812f0f15)) (q (w 0x9ce19d82731411 0xf920d0c05d0341 0x4944a243e5803e 0x48472347458242) (w 0xe2c1c386e28243 0x12dc22d8ef08ff7 0x54c43149458972 0x10543bf497f90fe)))) (q (q (q (w 0x12b625684fe932f 0x13fe336856119a9 0xcee175833b061d 0x36c19d80e11199) (w 0x364466433b8cda 0x196c1a08345129a 0x19b417585610676 0x21441b087f08677)) (q (w 0x85466a825c868b 0x279619d866d0ac2 0x27fe4f282eb14e1 0x7b42c082810625) (w 0x27944ff843b0cda 0xcee17585610676 0x15fa21dc561132d 0x2c0c21d85f707ae))) (q (q (w 0x10ee19d866d0ac2 0x232c4f2cce510bd 0x86458183d893ff 0xcec2b085a70b4a) (w 0x6c2511c6151413 0x6c617585610432 0x1e743cd86810171 0x182c19d81b10f3e)) (q (w 0x2c0c511843b1412 0x10743bf40b98ac2 0xfe430b800e8363 0x1124164443b87ae) (w 0x10ec2c281f10886 0x85427f825d131a 0xbac2c585a90b4a 0x2e40d8833b0cda)))))))) (q (q (q (q (q (q (w 0x16ec05c84110ac2 0x85667287e08173 0x19b4059833713bd 0x10ee0998ac28677) (w 0xbac4f9843915d9 0x1f4c03887d489ff 0x1dfe516885e8b0b 0x20ec42380011079)) (q (w 0x2244038889e931b 0x2de05b847093bf 0x282624d850d0d05 0x16343ec820f0509) (w 0x12642d784d718ea 0x13c44c942858002 0x1b2c364828d0902 0x118434d8b8d0762))) (q (q (w 0xd6c4738681193e 0x42408784488b1b 0x147c29282b69447 0x9041788370948b) (w 0x22f40478d9b0646 0x42c4ae43718b8e 0x19ac1f7849092bb 0xdc610783708923)) (q (w 0x291e5b18b090dbd 0x1a9c067846111f1 0x1aa4278868111ce 0x2c3c46784810d02) (w 0x193c34b8198819f 0x2ae414e89c28333 0x19ac67a429d978a 0x23e669a883489e3)))) (q (q (q (w 0xd7c1d882650d4d 0x233c14a8c7494bb 0x147c2928946852b 0x29ce2938a7294e3) (w 0x2bc21bfc58b06fd 0x19bc49a4a81826e 0x2ba62a084ce926b 0x1be24aec11112b9)) (q (w 0xddc5f246f98cca 0x2bc6292855095db 0x28a2161c6950585 0x172c65e4a298952) (w 0xcee1cd833a9617 0x3062155c2730555 0x19b43764b0d8bba 0x286e0748a1a8ddb))) (q (q (w 0xe0226fc65109bd 0x16c433043818b62 0x31414f80aa8cc3 0x23c217429f819a) (w 0x22dc2d888ac964f 0x7a46f483d89663 0x47675089f7023a 0xe5c05986ab1371)) (q (w 0x22720bbc20f02ee 0x42d780fb1d26 0x16442f58d7a8d57 0xd6c1ef84b30ad2) (w 0x164629b87368ad3 0x36ac1428e9909de 0x1f843ed840d0d02 0x1e1c03888bd1b4e))))) (q (q (q (q (w 0x162c2b2821d0b72 0x1fbc00085af0386 0x1acc6858e808e6f 0x1fbc39b88bd0fc6) (w 0x1ace00085af0ac2 0x1a041428e990b21 0x1c43f087e30fb6 0x213c12c45918386)) (q (w 0x265c3d14737811e 0x1cde00085af0e6e 0x1f8c2c885310509 0x1c439b878f0fc2) (w 0x2f141198298850b 0x16bc35981eb050a 0x8742dc87870ac2 0xa162c585650002))) (q (q (w 0x369c1ff81271b19 0x47c50586448533 0x1a045878d8d070a 0xa6414245318932) (w 0x177c1ea874e850b 0x381c34085311d32 0x2a5424c84d70a6e 0x126403884d309ae)) (q (w 0xffc361858b0aca 0x15842d3860b15fa 0x212214cc0010b5e 0x2dc3f74187830e) (w 0xb5c4cd40b78bf2 0xb5c08f83348a63 0x164629d859f11a2 0x12642c8845710bd)))) (q (q (q (w 0xa642b080010b5e 0x147410a429980e2 0x856038884910be 0x67c4d0840309ad) (w 0xd24182830103a2 0x21fc45f8565068e 0x116c34c84ef00e2 0x67e24c84b9096e)) (q (w 0x1e6c53e8d050fc1 0x14ec3ff819f02de 0x265c10a81870166 0x2e442482851062) (w 0x19d403885f90162 0xa642fd825d05e2 0x42d785611842 0x12dc5c881c682df))) (q (q (w 0x2aa40b74187896a 0x158400085af0932 0x67e29d887a82df 0x257a0e3c3eb1629) (w 0xe00180d11342 0x14ec10acc5310f5 0x34f46458c348533 0x126421a850d183a)) (q (w 0x3c1ec8a9e8807 0x10d65c080150026 0x142c12586150c59 0x10d41f585f9016e) (w 0x16bc24c80b90cea 0x5bc14285610002 0xa1634a886c8497 0x2e44258ba91001)))))) (q (q (q (q (q (w 0x5bc12582851196 0x13f42ad416f80e2 0x10d60de81810497 0x145c74c8ec3030d) (w 0x1c43f087c50d02 0x16d445b44578932 0x1eec17387f68a3b 0x16462da87d90f8e)) (q (w 0x167e1db81a31db5 0x16e642b85b51039 0x9c42c183df0b3e 0x17ec31b82b105a6) (w 0x1504369838512b2 0x16bc2c1c2c30d2a 0x3a84527820a8b3f 0x34144188175023a))) (q (q (w 0x16bc45b87e10b6a 0x3a840d0841e8417 0x115c3f141a1823a 0x16bc25884d30342) (w 0x167c277844b0aca 0x686000849902de 0x3b0c0c385170fcd 0x68447286811d32)) (q (w 0x167c27785650b6a 0x5bc225820b0932 0x134c258800100e2 0x3a6476182988343) (w 0x177e45c84578d02 0x134c2cf820b0342 0x126403880010962 0x686277844b02de)))) (q (q (q (w 0x13bc0b784990bbd 0xa2e1458c748417 0x82c24c80010a76 0x82c08181a08417) (w 0x1c453e87fe8417 0x160c0d0820b0b3f 0x5bc00085af0932 0xfac195816c8343)) (q (w 0x82e339861b0162 0x8cc2c1c959188d 0x1fbc585832b0e0e 0x82c2a380b107d6) (w 0x217c69387fe8417 0x47608e89431092 0x232c08e859f0fc1 0x20c40d085af0416))) (q (q (w 0x40b788b70b6a 0x14c442b411d80e2 0x1fbc076420b82da 0x5b44df81ed0c36) (w 0x360410586ab1082 0x42d787d91172 0x82e08e81a102de 0xb4c13887ef056d)) (q (w 0x17ec4df86370c36 0x16d42d7816d04e3 0x40e081811c8657 0x1f8a298c5fb12f1) (w 0xbc418f41038206 0x116400a825d027a 0x311c383459f8a8e 0x167c3f78b0b0466))))) (q (q (q (q (w 0xcac2d785b504e2 0x37043e4459f8eb6 0xcac29789590b3e 0x16bc269810304e2) (w 0x410585b50342 0x14ec14582148207 0x1a042018e991d86 0x126400081030d86)) (q (w 0x3c72081c11d0aca 0x135c25a83ff07be 0x6042ad852f0a16 0x2cfa105c499037a) (w 0xfac25a82b70a16 0x3a8478e88e507be 0x126426b828b07fe 0x40c08e81a102de))) (q (q (w 0x9ea10ac0010b6a 0x61c22e86ad06c2 0x15a46c6841f08e6 0x10c42dc83ff00f2) (w 0xf7c01281751e3a 0x85404f84b7096a 0x126426984030416 0x4740b785650b5e)) (q (w 0x1cf2012c0010206 0xf7c6c6895f023e 0x27e750817507fe 0x14bc2c842158206) (w 0x20a4081813f0002 0x4740b78025042a 0x144c239887a842b 0xf7c1f584b501da)))) (q (w 0x85426b83ff1e3a 0x6842b284990806 0x5bc01288b1023a 0x3b4105885681db) (w 0x960b78103004a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,2150183033198975198640224734699539),(4,761165517469425716),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,80273342496796),(13,17593863946245),(16,1116976278525354005),(17,2515281261345102890347479655743508),(18,125902202265685),(26,139649050722388),(34,722987208043732520057752944644),(35,876630),(44,13825794191),(49,2072769),(54,68726724984883),(56,16979255381),(73,77077728786972292265205812),(74,32644391690834856225513489),(75,9297969730907368071220),(78,247613700556247612757293187076),(79,92919000916053),(80,71335183515811416527331450),(86,292758717542432797),(87,9150611998933997396054),(88,1135026966690889852),(89,12953575596),(90,46731190542358),(91,8449599690390092808360),(92,15504023733),(93,1035953269896061033),(94,1099008066954502340),(95,16980017204),(97,1134991228871409788),(103,314474552821518694062750154812),(105,572024227247915055),(107,262462633392378466706752110620),(111,88519209394236),(119,50583239565331),(126,9335034403677772824780),(130,207993875794555023565875363844),(140,9335115471769801638038),(144,1787965337627713540),(149,127004935635076),(154,968391029953863732),(161,7083964102204933537817),(162,4612176961917619044372),(169,139102516093015),(173,720660063086346375),(178,1148557009844371508),(179,140204712845519),(181,9335083946571133788180),(182,17114579116),(184,118211391725588),(186,13154721945),(187,1044962120096456873),(188,149741855825782718108185127149784916967428),(189,1139537711398584407),(191,418863904819781661),(192,14899749017),(193,1148545463831855273),(194,968391029953650740),(195,309515236361441714717917298764),(196,3837314625581896466439),(198,6641390852226477850641),(202,414377898989232148),(203,238715522013962260),(204,9408970008657193697449),(205,1144048457918627988),(206,140204511649982),(207,314468810276247540334978515020),(216,1044962122311327879),(220,309521885895968766771362668552),(225,548888),(226,292763115857453076),(227,134155922612429),(228,184665178586120209),(235,2150185501824502583400235148558340),(236,454892702778163205),(237,1159778963442194308749456959122526329247023123),(238,10773348923201055662084),(239,10773348927599370608644),(247,8707908163811694452869),(252,76772988340661038215012436),(255,1143997876692230165),(258,1324083581899038726),(259,1324114368627269641),(264,1040456870329131143),(267,140202162667718),(274,995399427202392084),(276,98966248267911),(282,139102986395829),(283,127008962699471),(284,118210721669252),(290,562985690770677777),(292,70126184003805981636100230),(293,14967070880),(294,14430126287),(295,9371990951015598104741),(296,1806001728584532012),(299,140203303690433),(300,1040411787399315588),(301,91819959591047),(302,12483674284),(305,292768064733552672),(307,307041168638452088749129244700),(308,30225949706237499448532996),(311,21103604058727170984022080847278866470),(313,12819341489),(322,17114652891),(328,76170812890164860013027398),(329,15571017935),(330,69827377741871),(331,7121253948901204328489),(332,628911927115287106962523275340),(334,9408884439713914020012),(335,7600779214032703914118),(338,16980287693),(340,307042075775556673538286297134),(341,15570821309),(342,16040190086),(346,99517144965255),(347,981897982156013608),(349,1098995421160874117),(353,17114554561),(356,981902930092851302),(362,648547485077389332),(371,562985690300915729),(372,1099004218327802025),(374,9002880402215824334996),(379,981897982156111924),(380,1134981881210372180),(381,22541666271249),(387,9335016377178527694912),(388,118208238657671),(389,103366241058964),(394,65893984233307465667641479),(395,4685968447862754230310),(396,139102986346670),(406,13356277920),(408,14698602646),(409,4612140932571314167849),(410,127006546428054),(411,106115557138606),(413,125907034955957),(415,1135012671898615963),(418,954868682508107837),(426,1121517267790217412),(430,13503588686185123004494),(433,1135037963552194764),(437,1148557009576771804),(438,12953493664),(439,5152346095672785232038099371335705),(440,127004935659670),(441,562985690569449504),(444,1144011623473922198),(445,128103306002456),(447,1139527811834110039),(448,36573806527539157284364295),(452,122106193731489567527477280),(454,571992890830880815),(460,1004400583505862781),(463,116558367203463),(465,9298275975684244037697),(466,140204712845502),(470,1044941227764793508),(474,119861197504711),(485,869291494837698696),(486,80273342496835),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(498,1459212463857246217),(499,1459221259950268420),(506,125908377247892),(510,810732054760554512),(513,563004935110320213),(515,1468220762757849094),(516,1468229558850871302),(524,15503909060),(525,810731505945059460),(527,1035945575865442438),(529,1062975419496824969),(537,139100905971886),(538,14698422425),(539,238718270792957957),(540,140199679328406),(541,127005539639431),(542,88520953921552),(543,15053020595190753755202),(545,112709740839044),(547,69823350833181),(548,113809252466820),(550,292763115857379348),(551,120406322233476),(552,995412629463138356),(553,120960574726291),(555,628911927963891379198294138962),(556,140202699489415),(559,140204712902837),(561,140203706032305),(562,12080611380),(570,108864805740689),(575,127005741097110),(577,38387453479846891496267846),(578,125908847091925),(581,562979093835259945),(584,127008962683053),(586,1143983580289343509),(598,9003029042996780089491),(599,127556637982729),(609,125359158239381),(612,120960574849172),(615,16980361435),(616,140204712829076),(618,70124929089215184398188569),(623,9335056922225598374024),(624,1130521714037350462),(627,1004420928095289396),(628,752167665137393734),(629,117111747141780),(632,9224412494277075681458),(633,1139548157161939118),(634,140202632290476),(635,8214690354359640390107274043138069),(636,35738154770449),(639,1098983874342600852),(641,8486529178192438960152),(644,36890539545522817674554752105858891808),(653,175654130839355399),(654,9298194909241751183401),(657,15089819494548301324294),(661,140204712829133),(664,127558718169257),(682,120410953392288),(687,12953534641),(689,15436906723),(691,14765711567),(693,468430992873914404),(695,29140346839060),(700,67623992074276),(701,999917324575228036),(705,140200283308198),(706,1139528367697231896),(707,7896071221203576725568),(708,1071984270166614182),(710,38388006918186353922916405),(711,127008023158981),(713,140203236270257),(718,292763115588919313),(721,131404995559591),(726,604169449632333145829630550077),(736,1116976830026424440),(740,2040037),(743,16711983273),(744,116008745582729),(748,12953477297),(752,105562780213273),(753,9408974512256821526732),(754,14905446628856040955950),(755,69823350931504),(756,572025878327336989),(760,140202632167596),(761,1639370194458083372),(762,1639378441399271468),(769,88512363921416),(770,9335097462319832858797),(771,8043739796120914100288),(772,1135037413527748780),(776,1648378493358686254),(777,125908511039623),(780,896320791397974151),(784,140204712976591),(785,1148545463832322223),(786,1459226208289464324),(787,1144045712428351662),(788,14429765779),(814,8486371573099759206560),(815,9335178535360133562461),(816,1349339381350536310497796526711815125044707332),(817,801732001660903511),(826,15503999183),(828,32947139744644019507281964),(830,2040052),(833,4612109407376003186714),(834,761196308224704657),(837,14765203601),(838,69826371108911),(841,130857722978449),(846,15839133865),(847,35738288988177),(848,756673461237555240),(855,37480722140570883134464046),(856,81919455002649),(862,139104060407996),(864,382838957635182617),(866,127557107581101),(867,954847243776589908),(876,1751936540138848260),(877,127008962699430),(878,1769950938648330244),(879,1787965337157812228),(880,414377898519330836),(881,1751958533056086060),(882,1823994134176776196),(883,1842008532686258180),(884,7748447747163028619411),(885,1182057924753260983506807394971399410128404484),(886,77078171616917000564146296),(887,3252489),(888,6198826668829361340456),(889,125907840139433),(890,129756265054383),(891,140204712829109),(892,1139538264443338957),(893,32040297616812779986280454),(894,1067443828376248418),(895,144128933447737351),(896,1148540514217656372),(897,104464947290247),(898,140199276650646),(900,47832312815641),(901,9408875411621186699424),(903,3252517),(904,120960574595205),(906,47830702170132),(907,88520954216476),(909,3252519),(910,8560320698775479427205),(912,1035945575194304681),(913,1769972931565568044),(914,1787960941393371154),(915,1783483730447679532),(916,120897083408414749952999442),(917,1819512527466643500),(918,1842030525603495980),(920,47830702170120),(921,1819486138784964626),(922,14352044320389790793794),(924,125906699329705),(925,9002970490149880799365),(927,9371981942711529709673),(928,307041168638452088749129302044),(929,139652943757517),(930,262463238002884740209696759812),(931,1436706559140151340),(932,69823350833177),(933,990909026278645893),(934,3252549),(936,3318085),(938,968372886065676340),(940,51682885181459),(942,3318087),(944,14942340130748496445506),(945,218259904036963),(946,14610298737421724516418),(947,815235655193903188),(948,139100369068205),(949,1148555358832812231),(950,9408965503956914069638),(951,1076417492459233350),(952,1139548706582134934),(953,69823804758733514997424190),(954,15839568048),(955,119860593524764),(956,1148557008368713909),(957,77078244840900456597733398),(958,1148557009576632508),(959,1135012663509098549),(960,80273342496875),(961,756685010740740136),(962,1026900988382969956),(965,954843394345042004),(967,127004935659667),(970,864771401797632064),(971,140203706351807),(973,1134987379439861884),(974,1143994578694602878),(975,963850593599782998),(976,1035908187637710950),(977,684627416702812184),(980,792717656788680840),(984,17114833103),(985,5387097861545668386849),(988,562979092895604761),(990,4612140911129562161177),(995,14899421329),(999,990910129817165977),(1000,810728206269186100),(1006,959354691828908165),(1010,139103791849648),(1015,15369609380),(1021,1751958533525987372),(1025,1098994319703179412),(1026,544992186539229222),(1027,139102651064468),(1028,83568588398613),(1029,544996034964398118),(1030,544992186538844167),(1031,8560181061893296799796),(1032,118208238657684),(1033,2213848006566183337993),(1034,1148554259388268664),(1035,15973351593),(1036,140204712976574),(1040,105015239254048),(1046,8412674663849263308932),(1052,3984965149811403989012),(1058,139102651064516),(1063,15503401095),(1069,118211594215559),(1074,139102516314246),(1076,864775251229179968),(1080,3837377668281373466665),(1081,122060220833990),(1082,5704802357),(1083,138542827675701),(1084,2150098844208105591415719610859524),(1086,1116972980930379896),(1088,2150098844208105591415721020260358),(1090,15369674888),(1095,139102651064453),(1102,70126147029208501911461908),(1108,16980336855),(1113,140204712976553),(1117,1139528365549494324),(1120,35738289045529),(1122,468429893160902701),(1126,12752167062),(1127,69827377741886),(1128,51682885672982),(1129,68726255427661),(1130,30226355516597670351446041),(1131,139103724937380),(1132,1148536116574019782),(1133,1139532215585505332),(1134,140203706269907),(1135,51682885394454),(1136,1148557009576886492),(1137,81919454978073),(1139,69827377725500),(1140,14430101654),(1141,117112082702469),(1142,1067469668241670228),(1143,134702322122872),(1144,495453140528439366),(1145,1148557009576755388),(1146,990909030104211609),(1147,14227628085),(1148,7084360400826374733832),(1149,689133765914558492),(1150,9150157086440144150593),(1151,269902968529932455462302138396),(1152,1139544861513105604),(1153,140204713033943),(1154,127008023134358),(1155,2072825),(1156,8523143429417253658646),(1157,106115624304809),(1158,134154714497229),(1159,1148557009576886460),(1160,3136216737647807332357),(1161,8486529193585601749044),(1162,249),(1163,9261116804849248575636),(1164,689132662241525788),(1165,109413353537668),(1166,120960574922900),(1167,1040457419346706568),(1168,6198795141428650868776),(1169,7121253948901338546217),(1170,139103590645948),(1171,2150170653798176453410861072367660),(1172,139104663273524),(1173,8560158543893884493876),(1174,262470492037476332793191841836),(1175,2535563671855448907461402672087084),(1176,14647097636781151133702),(1177,77077581325628386514960518),(1178,117110606307475),(1179,118210855846020),(1180,8412710701991594238088),(1181,50583239294995),(1182,14295867552),(1183,125908847075538),(1184,140200686010518),(1185,12953395353),(1186,30226281806164425760096260),(1187,1117012568181407864),(1188,71637415128336662732808358),(1189,105007722922016),(1190,134153036538004),(1191,1802335),(1192,1044960472104222896),(1193,139102986543292),(1194,3726625141846561857565),(1195,121508719485053),(1196,17114325164),(1197,810736453880905780),(1198,959366236432547864),(1199,47834460618772),(1200,139104194724069),(1201,562985691710398512),(1202,139102919516314),(1203,1139548161054449852),(1204,16980361421),(1205,46733808001044),(1206,486445391383175204),(1207,1144045712428294318),(1208,130857454641349),(1209,9150148076489761505300),(1210,139104060407987),(1211,140200685936800),(1213,35738289086493),(1214,69823350931481),(1215,558512880086581315),(1216,1044941227764793480),(1217,106114214838408),(1218,563017029805056029),(1219,720660063086346385),(1220,121508719468666),(1221,1044961022799683748),(1222,9150548947440507879476),(1223,127557644689544),(1224,563000536660934676),(1225,274854729019115366590001463342),(1226,69823350833184),(1227,127558852821127),(1228,7084234341275205820440),(1230,684615869078872088),(1231,69827377741889),(1232,32040223973969267557703684),(1233,572025876313808919),(1234,136901345706132),(1235,1139548710005170348),(1236,262474421489161483201370275844),(1237,463926291520200745),(1238,563007134804648013),(1239,1126034062429536443),(1240,38387453524891683795820582),(1241,3837377660034230853670),(1242,722987208486467894123423760388),(1243,122604070346817),(1244,8560104498502420471974),(1245,16712007861),(1246,98531513050719486512644174),(1247,15973810349),(1248,1139547059999326328),(1249,140204578291884),(1250,562985691106377760),(1251,1067421839351357493),(1252,98961750958101),(1253,130300517498972),(1254,106115489980583),(1255,184665178586136593),(1256,1837514832556367876),(1257,563017029805252677),(1258,127558717866117),(1259,134153036538020),(1260,106114617516182),(1261,756688305986535445),(1262,130300651741276),(1263,1139547059529613432),(1264,67623992074260),(1265,4612100396326712680473),(1266,9298023774105379725337),(1267,563009333223923732),(1268,14942245541958624911366),(1269,68725651431484),(1270,617028885024022548),(1271,382843355278901268),(1272,1098981675319574661),(1273,1098977826827509908),(1274,382835108740366361),(1275,125906229338245),(1276,9372008966515297206465),(1277,47830903496724),(1278,140204176163009),(1279,9372081002111988064281),(1280,139103590383803),(1281,1126006022332702874),(1282,81915763957782),(1283,140204713033918),(1284,563001636575420442),(1286,238713322386694149),(1287,17046683768),(1288,563000534983155732),(1289,454896551270359060),(1290,1126034062429560979),(1291,1148557009844699256),(1292,990909030104334517),(1293,29139474259987),(1294,1148544909915242646),(1295,4464598510126361813012),(1296,70126183909216093931036724),(1297,959380530352267398),(1298,140203236565207),(1299,92919471218836),(1300,14698602631),(1301,292766963879641105),(1302,864759852227338293),(1303,76171329511625752231428244),(1304,140204712779966),(1305,14898929697),(1306,66498778860209895488528425),(1307,1098996520874180756),(1308,562985690770677785),(1309,122604070322241),(1310,69827176357953),(1311,572025877857533981),(1312,15369044101),(1313,562997787881611284),(1314,995412629463040040),(1315,982950687764323439362969903122),(1316,106115624304819),(1317,2213847997219260760069),(1318,562997787881611289),(1319,108312164229252),(1320,140200686035079),(1321,562996688168656916),(1322,262466865186185465618499870747),(1323,139650863194285),(1324,117657945956485),(1325,16443228326),(1326,563017027993190445),(1327,14698602694),(1328,118210788761747),(1329,14430027923),(1330,1117010915222388856),(1331,3837377684772436910085),(1332,680061137596874760),(1333,140204511518913),(1334,106114818867350),(1335,12953551008),(1336,1117014217918627960),(1337,139103053660244),(1338,13356122247),(1339,74962403673991224975474808),(1340,314470321470415540720478142508),(1341,1818717),(1342,47834460299289),(1343,15503843494),(1344,84122774044758),(1345,2150190453584401461496005454520324),(1346,9002826357370088792197),(1347,8486371573100698812584),(1348,16980222112),(1349,4612235513113438691357),(1350,14430101664),(1351,8486358055704008655001),(1352,83021651435585),(1353,105011884302430),(1355,87971199107205),(1356,12080578612),(1357,2150098844208105591414070947512326),(1358,127008962683044),(1359,140203236565190),(1360,127006345150639),(1361,131400163344446),(1362,140200686010534),(1363,103366240837765),(1365,70125003204989991062126724),(1366,139105000005820),(1367,69827377684542),(1368,127558852698247),(1369,1116976830361927800),(1370,117110136438931),(1371,990909030104211589),(1372,140204511650014),(1373,968391031027835033),(1374,15973785776),(1375,140202162569366),(1376,130618134431408136),(1377,127005539614855),(1378,7121253929659750842409),(1379,140202162528409),(1380,1144019871287713966),(1381,9408965481964265341062),(1382,1135012671898640556),(1383,70126147105799939059515524),(1384,16040476847),(1385,604181237950603209043646496900),(1386,12148138134),(1387,140204713025767),(1388,15503843504),(1389,495453140528439334),(1390,108312164221061),(1391,140202162667670),(1392,572025877857574941),(1393,11946737727),(1394,468396903785209861),(1395,7896021699202881994838),(1396,17114833115),(1397,69827377684545),(1398,9002880402216092803241),(1399,140200686035094),(1400,14899912909),(1401,127006546403464),(1402,127008022667411),(1403,292756517445337105),(1404,2039989),(1405,15503769736),(1406,1044962122512515238),(1407,959370086871089305),(1408,2576128490155799620174094575067180),(1409,1044961022799421573),(1410,138551150149807),(1411,106114550431894),(1412,391835709717291015),(1413,15369609392),(1414,4095636594410358423596),(1415,69827377872958),(1416,15503261831),(1417,140202632265900),(1419,1044954974747459720),(1420,130857454837965),(1421,864796144500637868),(1422,16980287648),(1423,1148555906575147156),(1424,59927746158624),(1425,69823350931488),(1426,292763116058705949),(1427,127556637761689),(1428,2515276312909971341079932716826660),(1429,571992890360987677),(1430,1144032512986611838),(1431,747633275828412441),(1432,9298194966416557285481),(1433,1044919236324032644),(1434,117110136447109),(1435,1098977826223325317),(1436,117111143178387),(1437,98964435640381),(1438,950352440175247492),(1439,17114562767),(1440,139103052660764),(1441,257522056647699677509469937670),(1442,756688860172288040),(1443,810732055700734004),(1444,2150098845719558013830939430526982),(1445,103908211294240),(1446,9371972902526926135401),(1447,17614319690374701526303005923556532261),(1448,32039670540121858879045636),(1449,4575283464424686755886),(1450,382843355748802580),(1451,2040021),(1452,2150190453584585897409895756611588),(1453,140204712902846),(1454,572007736318550042),(1455,38387453542906633537437732),(1456,138003139313814),(1457,184665178854596613),(1459,6107619353),(1460,2535556242401123408411066957504534),(1462,46731391868947),(1463,77078171589914098054824056),(1464,3763487110841554223108),(1465,69825095983126),(1466,15973294225),(1467,468430992672219143),(1468,32989308690452),(1470,14942159953224739758086),(1471,981897982156210240),(1472,1144034165945630846),(1473,8117526774614909689990),(1474,8523595835),(1475,14647097636780345917465),(1476,8560081978854747472005),(1478,16912310332),(1479,1031444175731146949),(1482,68725651243067),(1483,68725651234845),(1484,69827176046639),(1485,8412526037911579992116),(1486,32040297760945562395926534),(1487,1139538263302258864),(1490,3800484171886811750438),(1491,3099395315889445421062),(1492,68725181423645),(1493,140202632290485),(1494,468430990793400358),(1495,1135025313731870844),(1496,127557241798831),(1499,382828510462550021),(1500,15570862215),(1504,7084360442062221770777),(1505,139101174407316),(1506,140203303690416),(1507,486445941273698372),(1510,140200686092464),(1513,1026887242675462247),(1514,8523702366),(1516,69825297129531),(1517,391842306787090457),(1518,134702322122836),(1519,14161526950),(1520,140203236540631),(1521,468430992873545735),(1523,468400752277233669),(1524,572025876515348512),(1526,108312969494662),(1528,68723839295520),(1530,3837377657284981891077),(1531,127008023158934),(1532,35737349513248),(1533,76170185763930494244798588),(1535,122604070346814),(1539,125906229469332),(1541,16980418736),(1542,69826370846779),(1543,1040424433796546693),(1544,140204712566957),(1547,269902968788186869195566759980),(1549,12064648055249806393410),(1551,14905446628855839596585),(1552,127558852821167),(1553,981902380337037398),(1554,106115489988783),(1555,62266173747773407411372166),(1556,140203236507863),(1557,14430126215),(1558,117111747297416),(1562,50583642480708),(1564,563017030409265229),(1565,17114652848),(1566,140203236368577),(1567,131400163344478),(1568,127558852731016),(1569,15503909000),(1570,544994935452770340),(1572,761196308224721044),(1574,571992889958408224),(1575,116008610938967),(1576,127558852665510),(1578,122105418783588687242666013),(1579,14899929235),(1580,106115489857681),(1583,118211795656837),(1584,127557107253381),(1585,127008492937366),(1586,15570878597),(1587,1044960472104272070),(1589,108864805724295),(1590,112713230516357),(1591,112713230590085),(1592,14899929223),(1593,1040453574142902404),(1594,69827377872990),(1595,1148556459015700687),(1597,4362461201),(1599,562996688168656921),(1600,4021863141561068068946),(1601,3837386693622905561120),(1602,14227832899),(1604,4021840609817492029444),(1607,1044928033423687729),(1608,122601385639958),(1609,792721505079378053),(1610,292766964148019217),(1613,454914145603756037),(1615,563017030878896181),(1616,8486529200182671515712),(1617,7527064310176652861582),(1618,1035950524204638342),(1619,8043730788922128744582),(1624,122601385640006),(1626,140204712960220),(1627,139105000005852),(1628,121504558719036),(1631,97866803740807),(1632,122060220809369),(1633,815239503753126021),(1634,118210788901017),(1637,87971199090823),(1640,73752887527039391577047172),(1646,959372833770766469),(1648,1035953266741813289),(1649,8486529173794392449040),(1650,69824827367449),(1651,1035925232349929606),(1652,8486358055153648713862),(1653,139104060350652),(1654,106114617499709),(1656,563000535318634528),(1659,4464575992129231691817),(1661,9002898420463094104198),(1662,238708374383042582),(1663,117111277101189),(1664,1067480670338187462),(1665,125906229428372),(1666,15369183365),(1669,1148545463832297679),(1670,544991084745760809),(1672,5839020054),(1673,17114456254),(1674,3837386660635610390535),(1675,70126147096801536703266948),(1676,92919001432212),(1677,981901280825409620),(1678,125908377288852),(1679,127558852731013),(1680,129757942751377),(1683,69823350874141),(1684,106113140965524),(1686,292768063391268881),(1687,1076417492459208774),(1689,9224471041622993944754),(1694,68726725238869),(1696,81917643235378),(1697,292763116192899092),(1698,139102651064525),(1699,127557778342023),(1701,125908376780947),(1702,17114521760),(1707,968373436022988947),(1708,17114562775),(1710,130857722962095),(1711,999917328669024391),(1712,118211392774279),(1715,87971199082632),(1717,69827377520690),(1719,108864805740677),(1720,47833453633555),(1722,127558718496966),(1723,15369674950),(1725,1062977070777794597),(1727,68726725025851),(1728,122601385664537),(1731,125908376821907),(1732,140203236507859),(1733,10738671751),(1734,47834460635158),(1736,1076487869727162564),(1743,959366238378950809),(1746,88859885128367218314510342),(1747,127008962560169),(1749,981897982155882520),(1751,140204713033900),(1756,792726454291046533),(1757,563017029805056045),(1759,69824827506713),(1761,122060220711065),(1765,127006345150633),(1768,140202162200721),(1769,1324083581899038729),(1770,105007723020320),(1772,562985691710226461),(1773,118211594469529),(1775,292749920375586836),(1776,35738289143837),(1777,68723839320093),(1779,140202162569369),(1783,103912372183072),(1785,116560313360519),(1787,9371621610760874491928),(1790,968373436425642131),(1791,106113140949128),(1794,15503941847),(1796,69826371051545),(1800,2576128491667288936085707345477676),(1801,47833118089224),(1802,963887431466909782),(1805,1071984270166507670),(1810,860223266982592544),(1811,19948751844240868136501252),(1812,32038674249289998237229062),(1818,454892702778335252),(1821,954809304047886357),(1822,116551789518869),(1823,122060220833945),(1825,47833118089236),(1830,562996686692458525),(1832,120960574496901),(1833,120960574865541),(1834,14765531281),(1835,382835107062530056),(1836,3726656680787848798228),(1838,12752142375),(1839,1310813),(1840,69827377856604),(1841,69827377856572),(1845,382843355748802585),(1846,118209446723737),(1849,1035932379846656168),(1850,454896551270432809),(1851,68723436593188),(1852,118208238657672),(1853,572025876515299353),(1857,382838957232390169),(1858,3837377684775725506565),(1861,103912372183065),(1863,68726724976693),(1867,292768064666312721),(1868,563017029469773901),(1871,140203236311206),(1872,13288939673),(1874,554003234286264358),(1875,468430992672546863),(1877,391835709247488007),(1885,906210194384828244073138995238),(1886,14905261974123822055442),(1888,572025878461669447),(1889,572025877991931983),(1896,563017030409134125),(1904,119688268305299409180672066),(1914,105561505751093),(1915,549493036112388155),(1918,3726535066004918345748),(1923,1783483730917580844),(1928,454899300049461268),(1930,140199880654998),(1931,15503769796),(1934,15369552068),(1937,12148064406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755958 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c45988a4d0fed 0x405d89430a06 0x293459840ed804a 0x2ec4a1850300e2) (w 0x16c43fa8001004a 0x3b6012800101da 0x257c0a683df095d 0x36341ff80010b5e)) (q (w 0x6dc0468ce28207 0x2ec2d784d50856 0x2f4c21f411d87fe 0x53c021852316e2) (w 0x12d42868513035a 0x3e4075811d07be 0x23441e8847b0206 0x3b465084991b1a))) (q (q (w 0x403880251662 0x100c2b68c3481d7 0x3b6000850d1a7a 0x140a075c12701d5) (w 0x9405d80eb013e 0x47c1b8409f8002 0x27c75083ff1b1a 0x6bc4a586d081d7)) (q (w 0x164c3d281990f9a 0x2f145ba89bf0562 0x162c0cf41038c2a 0x1f5c46980ed0fb6) (w 0x40c3f18ec3004a 0x126403887e1013e 0x3ae00085af01d6 0x40e0c38c811cc1)))) (q (q (q (w 0x126408ec0ed08ad 0x5be361809f0b16 0x61e45685b71061 0x11ac1ff8cb10aa1) (w 0x18541b1862d1a02 0x3ac0c3816f169a 0x16bc24c80710962 0x3ae04f80250002)) (q (w 0x212a0b7c97106c5 0x232c4008ba902ee 0x16bc03882db178a 0x38220bbc09f0002) (w 0xb6c40b81998c16 0x61a0d0c0eb033f 0x1c400081a1023a 0x27c2c580250932))) (q (q (w 0xd3c399411d8d86 0x6863408e63193e 0x9941358e831d79 0xc0d086a30be6) (w 0x1d843b187890c8a 0x21544538ee10e6a 0x3b0c3408e990206 0xe000849901da)) (q (w 0x3b476188d30531 0x1b0c04f858b0932 0x474075807113ca 0x22b443580028207) (w 0x94038811d0206 0xe075809f0b16 0x193c4e1829b0b4d 0x4764ac86d08207))))) (q (q (q (q (w 0x18545e289bf0206 0x9400085af115e 0x2ae20d0c09f0006 0x18545e281031b02) (w 0x27c07580010b5e 0x10c29c8b9c8417 0x47c7098d8d11a2 0x212c461858b08fe)) (q (w 0x1c4465867106de 0x27c075817710c2 0x3b40128001169a 0xc10588cb11a6) (w 0x5da076c1a100e2 0x26e442541778006 0x83c0bb886106de 0x19c45a688cb05a6))) (q (q (w 0x9400085af00e2 0x3b400180eb013e 0xc30a89be8007 0x42d7809f01da) (w 0x38141f582c88007 0x962c58419046e 0x376a04fc2531599 0x22ba076c3d907b6)) (q (w 0x5de45c88331356 0x15d20d0c0711111 0x2cc18e420b84c2 0x21440018852842b) (w 0xfe405e427190ba 0x1c40a9888a84f7 0xa6623d8ec08517 0xb2623c847718e9)))) (q (q (q (w 0x195c17882e904b9 0x7e60fc87e28657 0xdbe3f8837f0ffd 0xdfe41881531045) (w 0x3321e8c1bb0d09 0x3fc77e43f988da 0x109c2338c668807 0x115e19684308857)) (q (w 0x11de252851f127d 0x228223ccce51141 0x2e2223fc003026e 0xc46344af810e) (w 0x41c3cd44b5922a 0x7ac12144d5821a 0x14e658289cc8a47 0x12d45ee8b370185))) (q (q (w 0x24d44f9833e8ad3 0xcfe25382ef0dd2 0x2cdc51787030f35 0x15a45ee833f05d6) (w 0x15a469484b51126 0x15a62e1841e867f 0x15b639d86591509 0x16460ae81630186)) (q (w 0x13c22cfc0251141 0x2c41788699094a 0x1584610867504ba 0x224c33581c70922) (w 0x20c42da88b7096a 0x22dc2cf85af030e 0x61e41881870b6a 0x71e252851f11e9)))))) (q (q (q (q (q (w 0x22841fb833f19a1 0x13ac1fa87cf0992 0x124633781110a4a 0xbac0998a2f1595) (w 0x44458f866f09fe 0x124405885470302 0x4442c844f1838e 0xe3c34f45918cde)) (q (w 0x6f40dd885f0f82 0x20c427888cb0b22 0x1646591885e89e3 0x1644465876b11b1) (w 0x69c0de809f122e 0x150c3ff83d10f82 0x289c1a4833f1142 0x128c2a18d5f19f6))) (q (q (w 0x13c419f88a11576 0x4440e384910162 0x41c48d433f8cde 0x34621e8c2eb021a) (w 0x224c25a88a1026e 0x104c7504491867e 0x228408681070f36 0x124419f8893096a)) (q (w 0x12d418488a08923 0x2042278c33f1126 0x12d445084f109aa 0x2b7a26ac33f1126) (w 0x164609884f18956 0x224a2cfcaf9118d 0x11fe2cf833f08fe 0x265415f81bb0f81)))) (q (q (q (w 0x13fa2cfc1a31196 0x2b7c55f864b07a2 0x228442f859f08fe 0x20c419f8893096a) (w 0x13540de849109aa 0x84e10982ae867f 0x24e2157c5b1178d 0x83c4c0447f8b96)) (q (w 0x20d415f818c8923 0x21245a382f31282 0x1f4440d83fd017e 0x636047808500f2) (w 0xa0e141846f0c11 0x29e406b81691411 0x2e1422a85ef0c1e 0x139c73086a918ea))) (q (q (w 0x156c2ac850b0a5e 0x614340883b052e 0x35e1d388371086 0x21cc2a8840b08a1) (w 0x212c56285451076 0x210405f884901ae 0x35e2eb881b0b86 0x17b453c8a5516b9)) (q (w 0x398463a82951516 0x11cc2a3884b0d02 0x142c228852f172e 0x248c2ad85590fd2) (w 0x210c06b883d131a 0x2fc4248671106e 0x2a642eb881b0b5e 0x398a06bc5c31082))))) (q (q (q (q (w 0x156214bc5ef118a 0x206a1fec93d0e02 0xfa40ba846f9456 0xc4248b3b1076) (w 0x151c41e88bb05ee 0x245442385450a82 0x6ec3d6895b0346 0x1b544df829c89ab)) (q (w 0x634442429d8c2a 0x375436944e79076 0x2cec66086510b3f 0x15640d180bf1092) (w 0x2e1c78345b98a8a 0x19ce09384dc8bbf 0x39ca1fbc3f70991 0x2bac425468595a2))) (q (q (w 0x1aae0438c608d33 0x3134356cb870e4d 0x345c016898a8d67 0x17ec69046e98caa) (w 0x1c1e0f18c0e8e03 0x83c2e281990b11 0x5ec424820f0cc6 0x248c2ad4199827e)) (q (w 0x6660cc8bc11036 0x170c33a856106c5 0x114430b813f02f6 0xc41d81990a4a) (w 0x6664258915108e 0x203a195c64d0655 0x203a331ca6318e2 0x182c2d5821914c6)))) (q (q (q (w 0x170c331852f18ea 0x664232883d0822 0x150c6e141999096 0x9ea331c4170b57) (w 0x4dc6608c730c96 0x182c58c427b8bf2 0x16ec13d852f18ea 0xcc433182f71096)) (q (w 0x9ee0cc87cb026e 0x1f4463982f30731 0x212c4ad8309152e 0xc260cc87cb026e) (w 0x9ee05f827b1091 0xe6605f86991091 0x1f4410c8a930645 0x212c5a3815d0212))) (q (q (w 0x1332331c1990f96 0x43c1fd8a97189e 0xe644ad853b0cc6 0x20f4001883b0cd6) (w 0x21240cc87cb04f6 0x212c48a8847017e 0x2d1c3a58cdc84f7 0xb5c35483350a16)) (q (w 0xe1453783c90692 0x2bac557883512b6 0x4d441e884b0d02 0x32e219ac1990f96) (w 0x21221ccc4c91676 0x318a19ac0bf066a 0x263409b8309136e 0x212413d8b9b066a))))))) (q (q (q (q (q (q (w 0x2454423884b017e 0x2fe10e81990f96 0x1f440418db902bd 0x4dc6628379083a) (w 0x2fc40d820f0f1e 0x1f2a13dc1990f96 0x2fc40d819906e2 0xcd657588348613)) (q (w 0x2d1c041810f1bfe 0x22ec4c688490612 0x211c425827b107a 0x1f2c05f881b122a) (w 0x124419a427b8332 0x20f445d80831092 0x211c4258137168e 0x1f2c13d85af122a))) (q (q (w 0xdc405f881b0332 0x6643e580bf1036 0x6661078a1d017f 0x8f448f82770845) (w 0x369c2df818303ca 0x184647427b841e 0xe140d688f9076e 0xbcc5528dcb106a)) (q (w 0x1c1c5a387d10f96 0x9ec2e382110306 0x83c05f8199023e 0x193c32b8aca8307) (w 0x185474f85a50432 0x6660c180bf0b86 0x4a426e852f0539 0x20dc0828e428253)))) (q (q (q (w 0x211c41e85b70002 0x8460c1881b122a 0x307c31885eb1afd 0x1b941088a390562) (w 0x170c30a88371086 0x245442388bb1092 0x8460c1881b017e 0x1f4411682f31cb9)) (q (w 0x84400c806903aa 0xffc20a8d710252 0x2fc3e585c30332 0x211c41e881b0b6e) (w 0x2bea00cc183122a 0x141c36b4129831a 0x129c084869501c6 0x2d1c3e882f705e6))) (q (q (w 0x105421883f107d2 0x170c0c68129081a 0x16dc05f8615131a 0x60c48a88471036) (w 0x170c12b40198032 0x2fc00c88350253 0xa1458c82f68033 0x270c4d7418d8c2a)) (q (w 0x342c0c6419984ba 0x20fc2b080bf0b7a 0x151461440198032 0x64108c0bf031b) (w 0x154420b84508033 0xa7212bc54510e6 0x1a7c3d6427b8b86 0xbdc300809305b2))))) (q (q (q (q (w 0x20f4142827b0a8e 0x24e40d883b04ae 0x24c00182111079 0x211c4ac839d106a) (w 0x60c00c8385122a 0xd246f04019817e 0x236c1c286bd0fd2 0x21240b383a50bfe)) (q (w 0x2b6c1c08e288127 0xba441f89130aba 0x206c30586470c9e 0x177c1c586d50da6) (w 0x97c41b8843070a 0x6442081ad02da 0xaba05fc915108e 0x198464d83e30d46))) (q (q (w 0x8462fd869c8307 0x2e1c12bc2b30e4d 0x60c41f82111036 0x2fc1db83b30562) (w 0x1f2c0d68bf116da 0x6442088371086 0x5b412f8915108e 0x24e0b680930b72)) (q (w 0x212c3f48b3b147d 0x1192049c4650126 0x2fe2a2884b136e 0x3414127817503e5) (w 0x5d62e587ef07d6 0x60e1ff876f02dd 0x20f2049c0bf0125 0x245442380930006)))) (q (q (q (w 0x2fe06886448127 0x245442388bb012d 0x20f204bc185107a 0x61445d884915d6) (w 0x24c48a88471076 0x24a4293836a81a3 0x9ee0d183fc8423 0x9ec174c67f0b3d)) (q (w 0x15442858b3b0d52 0x212c29782111092 0x846049883b01a2 0x2cec63b85d708dd) (w 0x15440d187ad08a2 0x20ec1fe87c709ce 0x1144284427b9092 0xffc48a8847049a))) (q (q (w 0x20ec2a281ad09ca 0x1f2c068884b0126 0x2cec17486a88613 0x21242a881ad0a16) (w 0x1f2c068884b05d3 0x245442383091176 0x137400d89a8866b 0x49c5b3845506d7)) (q (w 0x15042a382f7035a 0xc2441e8759066a 0x6442088430f96 0x84610880d11096) (w 0x34442584d507f9 0x9ec049883b0422 0x4d445d80d11096 0x211c049883b0422)))))) (q (q (q (q (q (w 0x20c0af40d1922a 0x129c40d8b3d021e 0x4d6049883b01a2 0x212a108c3f10851) (w 0x1eb40dd83fd012e 0x212409a87e905ce 0x20ec06884a31176 0x4d648a88470126)) (q (w 0xbc1fe83991095 0x128c45d884902aa 0xc260878915108e 0x3294473827b1095) (w 0x3944108850b1676 0x4d45a381330612 0x128c45d88490032 0x211c049883b01a2))) (q (q (w 0x14bc1744135922a 0x25c425812709b2 0x22ec41e87cb092e 0x211c09a80d10946) (w 0x24e049883b122a 0x25e4ec832b063d 0x20ea068c0870a45 0x4f400180e11a3a)) (q (w 0x1d5420d805b107a 0x3444a18097063a 0x2cc1e18b050656 0x18c16d85af0a62) (w 0x206c4898093106a 0x211c00c88410b6a 0x18ec6484097922a 0x17ac14086a709ea)))) (q (q (q (w 0xd243e58637024e 0x212c4bb8bcd037a 0x212416d85d71256 0x386049883500c6) (w 0x248c26983fd1319 0x24540498835012e 0x20fa04bc0e11036 0x24ac06bc0d70b96)) (q (w 0x24c41a80971096 0xd242f580a0812f 0x1fa428b86a90d4a 0x1a0400c8a2105b6) (w 0x24c41a80631092 0x25c41e81851076 0x66049883501ae 0xbdc30080d70c6d))) (q (q (w 0x5b41ce86d50c36 0x29ac34b855f0a8a 0x212c1618097107a 0x6604988350032) (w 0x9e00f80270461 0x3642049cd911631 0xe741e484630c56 0x2861398632812f)) (q (w 0x308c2a3861b0daa 0x17dc55685210a52 0x1af206bc68f196e 0x2a3a050c5fd0142) (w 0x62070c3c90bb2 0x185c44c4135866e 0x6162d785b10c6a 0x2ae4611854f0141))))) (q (q (q (q (w 0x206414286150c42 0x14a461140a18d1e 0x116c4e942118a42 0x15042a38c2284f7) (w 0xbb449a8bfa85d3 0x85217bc66f066e 0xc2633782eb15da 0xbda195c7150ffd)) (q (w 0x54c1848209041a 0xcdc471894c85ef 0xcfc3f087ff0cde 0xcfc19587e08613) (w 0x15ac22e8ba68657 0xcd64568c451a2a 0x12c40a7806105f1 0x72c19a81a50aca))) (q (q (w 0xcac07280e70622 0x19bc2588323023e 0xcfc3f087ff05d6 0xcd42b282f88657) (w 0xc440e5822d00c2 0x19bc25880e501ce 0x7f419f87e10ffe 0xbac55088b70656)) (q (w 0xc2441881870736 0xbe60858bfa830f 0xcfc3f081870e29 0x19f446341878ffe) (w 0x28da0c3c66f030e 0x2ebc17c83110072 0x2284175866f0276 0x66c42d82f88613)))) (q (q (q (w 0x128c1848aef0642 0x19bc17581871142 0xc265728104830f 0x682195c64b09fd) (w 0xd0412e41a182a6 0xd062a58b6e866b 0xfda1b8c58f0859 0x2c7c00c43798a4a)) (q (w 0x19bc0aa856c8733 0xfee1758d9e87ef 0x132c26484a50c0d 0x105e1b38a1287fb) (w 0x107645084b51125 0xcb465280550861 0xcb60d5814680ab 0x3222211c3531729))) (q (q (w 0x149448e445188ba 0x13ea232c11108c7 0x14c214446f893e 0x12bc304405f80be) (w 0x175c31b80d10d56 0x5b2068c06305b6 0x14e458344918a8a 0x12be05988cd0646)) (q (w 0x2c141c1833d1ce5 0xe0e5248a86867b 0x53c3f08e630fc5 0x68c2a784710bd6) (w 0xe0c1a4833d06da 0x31b42e180610052 0x138c0078c6507da 0x2cc06885430a7e)))))))) (q (q (q (q (q (q (q (w 0x12bc09b811f0922 0x11ac304402980c6 0x1a14175833c89ab 0xf0431b86330b86) (w 0x170c68f44e580c6 0xa4c313863489cf 0x159c439852c8a13 0x110422585238a86)) (q (w 0x124a298c62712de 0x1f4a249c40b0a86 0x3940a587e113ce 0x1094285851f0076) (w 0x297c2a8811f0842 0x124c007853f0662 0x17ac300828304fa 0x2a428485310c66))) (q (q (w 0xefc059839d0736 0xe0c0d181bd037e 0x139c031800b14de 0x14c431940a981a2) (w 0x2cc1cd83bb0502 0xf0432e43bb80c6 0x94c29842cb8596 0xf24031863309ca)) (q (w 0x135401485508843 0x1082014c0630502 0x1a12165c3bb0596 0x151453586d50ca6) (w 0xac6814421873a 0xa419e81f11482 0x18c1c182cb0502 0xa606884e70842)))) (q (q (q (w 0x157c28485cb0151 0xa41cb839b0776 0xa627380d10842 0x398a054c3670f89) (w 0x102c29141f186ce 0x38ea165c4410896 0x1fc219ec0191392 0xbd419e86e10f72)) (q (w 0xe6e16b86c4872f 0x7d405b850b072d 0xfb40e582f50736 0x208c20b8888816f) (w 0xbd419e80030fe2 0x221c5d487f283eb 0x172c05b87ee872f 0x92205bc39703ea))) (q (q (w 0x2c2eb808715e6 0x2dc124c3ed0882 0x2de0318029083a 0x3ae3e980eb0fa9) (w 0x214218856918d9 0xeee1f684410016 0x49c41182fb0f69 0x3d40e444178006)) (q (w 0x221c41287f30f6e 0x68c0df81c9882e 0x2dc00c836d0927 0xa41dd824901d6) (w 0x153461e841e816f 0x2dc57885251ca6 0xa40058441088a 0xb0c689800e816f))))) (q (q (q (q (w 0x170c2184249873a 0x394c264841f0056 0xfc4005800f0a3e 0x14262068f1689cb) (w 0xb521dfc3bf19d1 0x398445142d5824e 0x39843f145239142 0x6429182d50fc2)) (q (w 0x9f401d80e50226 0x10942f582830c12 0xefc31a8633157a 0x15440df850b14b2) (w 0x329424481810ab2 0x34403182490016 0xee1f884e50a12 0x17b44968a5508dd))) (q (q (w 0x398454583910726 0x37dc29d8681119e 0x1f6c3ea87c50fae 0x1e9a141c1c30fc2) (w 0x49c398814f0356 0xd9c55380188357 0x6aa16ac8e70692 0xb5445143bf80c2)) (q (w 0xa0a16ac8a10fe6 0xac1d38a59077e 0x142c042806305aa 0x394c67f84290b96) (w 0x1394239803b18ca 0x156201dc24907e2 0x3ac24982498496 0x724075424b886a)))) (q (q (q (w 0x7260d181bd037e 0x156a141c0fb0dc1 0x92c0e482d58a5a 0x2252125c06301a2) (w 0x105a1dfc8a30006 0xec125419f833e 0x35ea014c029016e 0x10d416a403b87be)) (q (w 0x1fc205bc063037a 0x221a125c7f30006 0x6419e8ba90e2a 0x1a7428b89dc867b) (w 0x7240cf82db110e 0x92c19e836d037e 0x67e031841d077e 0x346a05bc0b701d6))) (q (q (w 0x344c0e4cc230006 0x2de05b839d0586 0x1c2c19ec7090031 0x109609f8091037e) (w 0x10946d581bd01c1 0xf5c1ec87210852 0x4c00a87770252 0x3861ce82c31a26)) (q (w 0x36aa212c54d0301 0x10a403084250e62 0x543bb83d707b2 0x1a4a212c0e10026) (w 0x20040d58e610bd6 0x11be1b680188357 0x1ffa0d5c7310355 0x1840d58187067a)))))) (q (q (q (q (q (w 0x18c78b84290e42 0x620d5c55b0a16 0x20c445b88ad19ee 0x33dc3fa433d830e) (w 0xca41b38b0d0fce 0x31d447382951b76 0x11bc0bb8681119e 0x5bc2eb85c3067a)) (q (w 0x121c0d583df07de 0x1564285852f091a 0x5be23980630ab6 0x5de175866f19a1) (w 0x1e9c09382fb0fcd 0x3940bb801901e6 0x68c2eb85cb13f6 0x1e9c09389ce8357))) (q (q (w 0xc8a19ec1a30fce 0x2214243c05300a2 0x27cc0bb84490166 0x5de175866f156a) (w 0x124e1b186170175 0x1ac40bb8bdb0031 0x5de0df81a3067a 0xf0c179831b01c5)) (q (w 0xa04224894902e6 0x182403d82ed04aa 0x12fc260842f0986 0x3644244855107de) (w 0x1a745d88ad9091a 0x6ac0bb82db102e 0x5bc0df842500c6 0x5be05b842501c2)))) (q (q (q (w 0x24b431685ef06f5 0x31d428c85110c16 0x17ac1c983910d52 0x1f6c0e18e63119e) (w 0x162c1c141778d02 0xd241b48c75161a 0x5dc1c283930652 0x1f843e2853b119e)) (q (w 0x5de2398063037a 0xe1435483490789 0x124a176c681119e 0x5721bdc5af1aea) (w 0x1f840618d8b1446 0x1564285852f05da 0x18c0fc81770ab6 0xabc3eb40c38962))) (q (q (w 0x17ac3ec83df07de 0x205c34e8ad91b22 0x30c16d85d71286 0x2dc070842502de) (w 0x189c10783ac8187 0x1a74304825304fa 0x18c16d85d7102e 0x8642d18aaa82df)) (q (w 0x444eb8ad282ef 0x10bc2d480910c92 0x1f8c0f887c48023 0x3cc19e41f98fc2) (w 0x38c08f81f90296 0xbcc50a8431098a 0x2e0c22780910032 0xa0400884150b42))))) (q (q (q (q (w 0x12942f5860904fa 0x141c28282490346 0x18c1b181770aa2 0x3954225847702de) (w 0x157a008c4350a3e 0x4431b83c11406 0x141c282824901c2 0x1822008c51f0aa2)) (q (w 0x4431389f904a6 0x112c070806306c6 0x30e404a401188ee 0x29e428c827b0bda) (w 0xe4414b8c75012b 0x1f6434088cf0aba 0x1f8c3e287d70f4a 0x170c0d581c30fc2))) (q (q (w 0x395429780110b5e 0x147c23b82490aa2 0x38406184ef086a 0x2262008c0b700c6) (w 0x182c1b185c3012a 0x233c1c881b918ea 0x1edc41280af00d6 0x225c0b786810a5e)) (q (w 0x1f5445185511caa 0x10d4161851f08ee 0x1fcc433844b09de 0x2d3a04ac0631142) (w 0x25b45e385190a22 0x182c58740af9cc2 0xac41918633070a 0x1ac214823100a2)))) (q (q (q (w 0x1e7c3db840f00be 0x641b68ab5037e 0x22841ef85710f72 0x17ac41287f300c6) (w 0x187c053821280bf 0x1e7c1de83370782 0xdb43378ab513ae 0x26ac2b580190396)) (q (w 0x2a040ae40a7904a 0x30e0de8d8b1446 0xdb428589850031 0x228c34087f30ab6) (w 0x3642070c0631142 0x205c56c81851c2a 0x103444c416f85b6 0x5bc412837b0b6a))) (q (q (w 0x244442836282df 0x22620bbc40f0912 0x14c44b8a7f014e 0x10bc1ef83ef0122) (w 0x30c0318177084e 0x15442858e6080a7 0x205c34e848d0bd6 0x22840b7805305b6)) (q (w 0x3840df88a300c6 0x29c02f80ae80a7 0x170c41288971132 0x14c2d785d70b96) (w 0x219c02384b11146 0x11cc03188a10fe6 0x344a029c0c30faa 0x2546118053073a))))))) (q (q (q (q (q (q (w 0xa448a80b70022 0x14e1ec84268023 0x17e09d81390472 0x5404ac3d7084d) (w 0x17c19883b50026 0xcc41da40a78526 0x4a057c13914c6 0x2de09d8a2911d2)) (q (w 0xf1c00c83490665 0x156c1c2836d0a16 0x24446781bf05be 0x14bc2a284290f3a) (w 0x1e6c3c283d90f06 0x175c2e580ed0af6 0x18c05380af07ae 0xa400880b7816e))) (q (q (w 0xe6c02f84ae8023 0x189a061c0630bae 0x18042e186330842 0x12bc12982d70d8a) (w 0x386061844100c6 0x38409d81390885 0x2264001888a81c3 0x5bc094819e82df)) (q (w 0x4bc06c846301d6 0x2c44616816e82ef 0x5dc221805d00a2 0x1534528813c82ef) (w 0x118c0de80d90836 0x11142208af1127a 0x6ae5d58018830b 0x105c41282fb0f6d)))) (q (q (q (w 0x7e616f83ca8373 0x3ac0fc89830371 0x4cc02d805700a2 0x7d41cb4057823e) (w 0xdb4585805b8032 0x10740dc81bf05be 0x340434e41f580c6 0x7d416d85d70de6)) (q (w 0x110c20f812f01d6 0x11040bb858b00ae 0x189a02bc185023e 0x276440b839b0e0a) (w 0x110416d85d70256 0x1074577805a8257 0x2e9202dcb0b00c6 0xc94412889703fa))) (q (q (w 0x7cc17881270fde 0xb7c16b855f0372 0xe740b7805b0562 0x4ac0cf8aef0032) (w 0x16e0cf8c3d00ae 0x15342338c3d012d 0x3ac0de81810ab6 0x16e222844100b6)) (q (w 0x243410d82a713f9 0x129c0958c3d064a 0x2bbc08a822905e6 0x118c0de854d073a) (w 0x15c02d8af1127a 0x44220844501c2 0xd9c4c840118052 0x15e27980188053))))) (q (q (q (q (w 0x61a02dc26b0609 0x25e450841d05ee 0x2642070c33f0fc1 0x164c673412b8a2e) (w 0x5de55283c31216 0x225a0c2c28b1131 0x11741f241878342 0x1b020cfcc450ad6)) (q (w 0x17941c441a18696 0x7d637281b9989a 0x7e6180863d193d 0x84e51a850b0665) (w 0x2412145c47d1619 0x1d43ce405f80be 0x142c0a142c38102 0xbb635088308287))) (q (q (w 0x2adc08987111005 0xcde176881c85ef 0xcf642983610fe5 0x32c06282750135) (w 0x214403888528137 0x9d60098ca68197 0xcfe0388a430969 0x131a0f7c27703dd)) (q (w 0x19fc4e54363971e 0x621b6c6cf0c66 0x151c522437b93e2 0x1caa1c4c5590ab6) (w 0x4441743ad96fa 0x390c41243bd922a 0x2a3454482b68783 0x59c4b482b68787)))) (q (q (q (w 0x1b421e2c8a90a8a 0x31fa1e3c61d1aba 0x1d641b543cb93d6 0xbbe177801886d7) (w 0xd2419b85fd19d5 0x19bc17b882c87cb 0xde6087837885ef 0xc7c1708d4109d5)) (q (w 0x2d142b282f70032 0x278449042e186f2 0x17cc1fa86a701ca 0x1fec3c482e1104e) (w 0xecc1dc8385057a 0x1154415868b0f56 0xb8641183a707ca 0x154440e85450781))) (q (q (w 0x54c44642f7877a 0x3cc2264379917e 0x9842bc43c18366 0xd5c59083b9193e) (w 0x2c41b08b7e84c3 0x36456f43578eee 0x78400c40db81b6 0xc36186801883c3)) (q (w 0x62188c3110031 0xc3c00c43e5919a 0xdde1bb8018861f 0x62088c1110031) (w 0xc2c00c43138626 0x45617a81148617 0x6208dc2f50235 0x42c00c4107820e)))))) (q (q (q (q (q (w 0x43608680188217 0x62089c1130031 0x19bc00c43f58cd2 0x106e3368018882f) (w 0x620f3c1e70031 0xdd400c42eb85d6 0x7a60f4801886eb 0x7ca0f6c1ed0031)) (q (w 0xbd40fd41f385ea 0xdf61be801883f7 0x62210c8f50031 0x275c00c442591de) (w 0x11f64d28018888b 0x62244caef0031 0x27cc00c44938ed2 0x13065178018897f))) (q (q (w 0x62219c4330031 0x3c5400c44c594ee 0x13ae56a801889cb 0x62277cbdd0031) (w 0x117c00c44f39786 0x141e608801888bf 0x62291c94d0031 0x355c00c453191d6)) (q (w 0x152e57c80188a73 0x622a7c7670031 0x317c00c455f9b3e 0x15b660380188ad3) (w 0x622bccd030031 0x330c00c45939bfa 0x168617a8df28b3f 0x622d1cb350031)))) (q (q (q (w 0x1dc400c45b993ee 0x171e79180188b7f 0x620cdc19b0031 0x1bb400c45d98e72) (w 0x187e58180188c0f 0x62310c6f70031 0xbd458d462b95fe 0x8d611a80188c8b)) (q (w 0x6218cc3190031 0xbd40bd45ad8b5a 0x114e229801882f7 0x62325ca190031) (w 0x2ce400c42b5856a 0x198e49a80188cbb 0x62334ca510031 0x2e400c466d8ef2))) (q (q (w 0xcee19d80188173 0x6227fc4ff0031 0xbd4114466f92ba 0x71e0e380188453) (w 0x1ba20bac2f502e9 0xf4400c467d85ea 0xfee1fd801887a3 0x62070c0e10031)) (q (w 0x2b9c00c46859376 0x25e04b80188d2f 0x62195c32b0031 0xbe400c43f787ee) (w 0xbd617a8ace85f3 0x76200cc4650031 0x27d20ecc3e312d6 0x74232c4b90c86))))) (q (q (q (q (w 0x2454448401f803e 0x156c23f842e8d33 0x145c014447f837a 0x40448883048053) (w 0x10de07b84368d43 0x44351c915113d 0x1a6403888988d57 0x1ac60e5830a8d33)) (q (w 0xd8a0b9c50102e5 0x1faa1b1c4a30cd6 0x14060728a110a22 0x17ac0f88d5910c1) (w 0xfa4325803108e2 0x118c3f58d4510be 0x7f413746c18946 0xe442f783250a02))) (q (q (w 0x16c446781f1070a 0xffc208886110ae 0x298406c80db0a5e 0xd9c360844318ae) (w 0x213442e885f0fd6 0x1154615848510aa 0x192c1aa84631a8a 0x128c486864d07d2)) (q (w 0x20bc2d98a3481b3 0x4445588b50186 0x192c1aa848506ce 0x104400684a307d2) (w 0x231a061c46314c2 0x351406180db8022 0x30e25183e906aa 0x30c137c0110ff9)))) (q (q (q (w 0x30e25183e906aa 0x36a137c91504dd 0x28d206dc063122a 0x344218882f0b5e) (w 0x15a41b384851156 0x132401580db04de 0x30ac008887d07e2 0x2ba068c9150946)) (q (w 0x1f7a061c0d10186 0xc92068c8c912fa 0x6a41d9838509d2 0x36e40088af1172) (w 0x36c4db897d0fc1 0xd54084887701a2 0x35141f4846301b2 0xbcc2a283ff0822))) (q (q (w 0x315c5318139015e 0x30c24284a308a6 0x2cac6ac88ca81a3 0x192c6a287ff0352) (w 0x30c06c84a307d2 0x11c42f581f881b7 0xd6c072879d0062 0xc625183e90c96)) (q (w 0x36c01889b70aa1 0x118c06180d91ab2 0xc62518c2b01a2 0x934007853f0aa1) (w 0x15ea018c0310946 0x3661c788cf0a5e 0x36e3cd83d71089 0x1e546ac879d01b2))))))))) (q (q (q (q (q (q (q (q (w 0x30c2518c2b0062 0xd9c508403181a2 0x149405740c381e6 0x128c12640d18062) (w 0x1aa405b835681b3 0xf6410b8b810d02 0x364009800f0162 0x149c28f852501a2)) (q (w 0xc625180310a16 0x2c629085290769 0x2b7c1ff8d2f11b9 0x82a05bc545157e) (w 0x1c425a40d184ca 0x149428f8b7e81b3 0x85e01288548417 0x298c02f8ab10f29))) (q (q (w 0x9be20885c309ce 0xd5666081370655 0x10a21abc1bb0b3d 0x92c3fe447187be) (w 0x128e20d8522890b 0xb5225ac1bd08dd 0x156a16ac4410896 0x15fa225ca8d1382)) (q (w 0x13a61f585f90b96 0x327c280c4610be5 0x8c22bdc35b0d52 0x172c21845b380ca) (w 0x17ce35588528bdf 0x227a2dcc5b91501 0x9cc317464b920e 0x16fc556462f940e)))) (q (q (q (w 0x2284540844503da 0x106c251810d067a 0x1fca0f6c349074e 0xe141f244a38352) (w 0x7b425183b30d57 0x4cc34b85788d83 0x1fca2bcc1e90d82 0x1b0615f83b9036a)) (q (w 0x1edc0398697130d 0x15e441285b90d82 0x110404d46c583da 0x16e436281608dc3) (w 0x209436087b70376 0x214a0f6c1ed0af2 0x1a8c0f685798022 0x3a3c0e9850083db))) (q (q (w 0xe0a123c2471cee 0x174444243839216 0x1e41ec45019b0e 0xaec2e58431084e) (w 0xfbc3358d870a02 0x14062f081508577 0x6fc68e802b0121 0x329439085590cfa)) (q (w 0x22142e582bb07de 0xb400a83d88b73 0x17462b08a9d0cea 0x236030808d0a01) (w 0x2442ac80c10c69 0xf646a580e5011a 0x172c6c88ca50576 0x14942e885b907de))))) (q (q (q (q (w 0x2366bb888508ee 0x21c015867d1a39 0x22743e6409187de 0x1f8407285090b72) (w 0xf640468d4b002a 0x221423b85250122 0x172c15d83ef0a4e 0x2212046c0311aee)) (q (w 0x2c11482f500f6 0x2e2e582bb011a 0x1954253871d0229 0x19ac00584c70992) (w 0x2e2e582bb07de 0x2c32e85cb00a5 0x1954298405387de 0x2ee4029408d8c3e))) (q (q (w 0x172c005808d07de 0x129c252827480a7 0x24602e8618811b 0xc0a060c35b03f1) (w 0xdfa08ac2211506 0xef440e41f981b2 0x20940728e430453 0x28c04d42758062)) (q (w 0x288c0dd810f00e6 0x1ce22082750f92 0x1bc204dc1bb02c6 0x6ec039809b00fa) (w 0x1b8401983108137 0x1baa019c2eb018a 0x20ac40e833719e2 0x28e3f38b97103e)))) (q (q (q (w 0x142c05181350a45 0xcc24780a50aa6 0x142c59f88328067 0x6fc40e80a319ca) (w 0x39c20b80610066 0x1c2439881a501e2 0x1f243f381530e2a 0x20940fc80730136)) (q (w 0x144458040338062 0x344c41988e70a32 0x9141d982bd070a 0x20ac40e8337036a) (w 0xef43f38473103e 0xc441281f902a6 0x2072019c0330f56 0x7e434083bd147a))) (q (q (w 0x1f22039c031104a 0x118c07282f705c2 0x68c2a88541056e 0x207403988330712) (w 0x20940fc84b1077a 0xce0198a450062 0xcc039c915105d 0x12e0258e288067)) (q (w 0xf0a04dc34b16f1 0x2494454834901be 0x267c06c8831104a 0x2492051c0331046) (w 0x28c11440a59d16 0xcdc4ed812a8147 0x20c401988230fce 0x28c6ac8832818b)))))) (q (q (q (q (q (w 0xc2e4882e8147 0x208c0518825036b 0x51414140a38066 0x72c232414581f6) (w 0x3ec2bf858107be 0x8a613183b283f3 0x91629a853d087d 0x98e5cc82871d49)) (q (w 0x362051c94f0145 0x6d4411427595c2 0xbb41e541b58066 0x1a6c01988230fce) (w 0x148447482b68507 0x377c418811f0a52 0x276c1de881d0506 0x1f24051850b0fce))) (q (q (w 0x6d441280331046 0xa1e65c80a28507 0x20cc2c88d050f05 0x20941418613050e) (w 0xa1e19b8831036a 0x4c43c183f31add 0x148405882b711d2 0xa0c30980a30a52)) (q (w 0xa1a051c1b5104a 0x762051c0a3077a 0x22a41e141318202 0x208c0018072836b) (w 0x3a2c35e40738066 0x22a415b85290bfa 0x52c08f88e9018a 0x208c3e489db0366)))) (q (q (q (w 0x1cc41287e70066 0xada0ecc3bd103a 0x22a447484e112ce 0xfd409b8073104a) (w 0x1f9c5918b2b0692 0x1cc412838f0346 0x7641de881d036a 0x28fa0dac073104a)) (q (w 0x208c0da8831066e 0xce1de87e70066 0x1cc41281370189 0x2ec2ae80b7078a) (w 0x20cc2a28c291052 0x28c41383bd0066 0x24544178073104a 0x1ce29489528067))) (q (q (w 0x22a45468a891701 0x2ee58e89de8147 0x1f4a062c53f128d 0x227a0dace3d1012) (w 0x293c19541d98022 0x44421087110992 0x1b9c4e8428387f6 0x7d650681f4850f)) (q (w 0xb2430685370905 0xae0158a36856f 0xaf648a80110fbd 0xca164c3610f89) (w 0x378c3e242e18bb2 0xaf43e6838505db 0x225403888a2857b 0xbd6034815080e3))))) (q (q (q (q (w 0xbde03184a310a5 0x214a19bc2b11329 0x35c45180631646 0x18ca17bc2f70692) (w 0xe3c19b834b9546 0x2ab433f87f30352 0x35c2fb88a305ee 0x1fca06bc06310a6)) (q (w 0x18c42982b1088e 0x18d430b818485ef 0x2b6219bc5af0b62 0xcbc77b437f85ee) (w 0x1d241c0866116a2 0x226c0d68b6d12fa 0x328a197c55d10ce 0x1f540dd8559091e))) (q (q (w 0x1a7c0e787b7065e 0xf8c1f085d70066 0x17ac2ff8575055e 0xcdc1c784730882) (w 0x1574031885305ee 0x245444f837f030a 0x1eda0e7c0d7112e 0x18c429869f0f8e)) (q (w 0x307c3a487d4865f 0x26f4019875d065e 0x182c24686890d3a 0x226c0e786330696) (w 0xbdc19b838f08e6 0x6142ae806310a6 0x225c48a889f06fe 0xf8460d41cf81ae)))) (q (q (q (w 0x1b241578687137a 0x18d431b860b0bd6 0xdfc0c2855d039e 0x226c1c782f7066e) (w 0x227c031885310ce 0x11cc06b8897122a 0x175c20f8b26839f 0xcc51888b30e06)) (q (w 0x2c8c27c83851146 0x68c3f9835912f6 0x23841fa81bb0f6e 0x844611855b0bfa) (w 0x156a17bc7b115d2 0x37e17b88a301be 0xd241ac83f50d75 0x15442a6869101be))) (q (q (w 0x37e17b87f30422 0x221c2938b2b0505 0x228c06f81cf0352 0x37e1d387f305ee) (w 0xca0e7c2430065 0x7a401942db85b6 0x41c177831083d3 0xcbe2cf87be85ef)) (q (w 0xc3a19bc13709d5 0xca1bfc6470ca6 0x105c0cd43898b9e 0xf0e2da8000877b) (w 0x1ff203bc0770065 0x1754019433f867e 0x8fe11f8032878b 0x18d212ccaf504b1))))))) (q (q (q (q (q (q (w 0x23121e5c6d11042 0x99c3a083030c82 0xf8e09b84e484cf 0x189a1f7c4811619) (w 0x10fe3168637058e 0xecc1e0828910f1 0x5440a583b9007e 0x308a220c0f306b2)) (q (w 0x4aa223c4fd08d6 0x377c42f412b81ea 0x6a43e244658ffe 0x2473c87f288ef) (w 0x157c2d781a90fe2 0xbac16881e10486 0x1212004c0890346 0x1ea2121c1e708fa))) (q (q (w 0x22422482dd00b2 0x4342d1824285a3 0xc7409781a905a2 0x244ac83e309ca) (w 0x2623b82b505d6 0x56423e81370909 0x4340f385a30106 0x41c62441598346)) (q (w 0x68c0ac87b3025e 0x11dc00481a9056a 0x566197887c8013 0x1ed2121c12f11f5) (w 0x58c121859f07ee 0x167c3cf42439232 0x56412180030f6e 0x4bc09981370a96)))) (q (q (q (w 0x11dc0d481a3035e 0x171c12d821a82b3 0x11dc004815909d6 0x1f12004c1ad0346) (w 0x5a0acc1a9035a 0x90e08681070352 0x6bc00b807d0f4d 0x332c0b1812f0352)) (q (w 0xc8203ec1a302ba 0x444121839f04b6 0x1f60d182eb00fa 0x1edc3df80030f69) (w 0x1f603e815882c7 0x6be2f6827b055d 0x117c4878a31088d 0x141c1fa895911e6))) (q (q (w 0x9ee2e589608487 0xca15ac6651201 0x241c4a342d18ada 0x110c227844902a6) (w 0x36c3cf432f8f36 0x27b421440db865e 0xf6400b80630f2a 0x1e8c3c580fb07ae)) (q (w 0x3f2197c79b01b6 0x110c22780db01da 0xca1cfc79b0892 0xe7c19743e38bae) (w 0xcc2eb843e865f 0x10fe06c897e87ef 0xba21bcc0d906f1 0x61434c42e98a8a))))) (q (q (q (q (w 0xdbe06c836e888f 0x852195c4b50655 0x176c33c421585d6 0xd5625a835488ef) (w 0x16b223ec031173d 0x17744c9448386b6 0x98e1468262891b 0x34a141c4b50505)) (q (w 0x100415b40d38d02 0x9961328c16851b 0xe0200fc0f9003d 0xcd41bf40f98aba) (w 0xade3298647097e 0xca167c2cf0065 0x78c01942d385a6 0x7860f0803283c7))) (q (q (w 0xca162c2c50065 0x171401943358b9a 0xb7616e803286ff 0xca119c2330065) (w 0x22401942c7858e 0x23e04780328113 0xca041c0830065 0x1ec019407f80fe)) (q (w 0x79e0f3803280f7 0xca104c2090065 0x794019420f841e 0x7ae0f5803283cb) (w 0xca043c0870065 0x8f4019420d841a 0x8ee11d8032847b 0x86a019c2410065)))) (q (q (q (w 0x8740fb421b843a 0x7ce10e81f283ef 0x13b408f80b5002d 0x113c07e83d90f16) (w 0x1e8c22180db0892 0x28ec3cd83db073e 0xfd4175865b0cfe 0xf6c1ee866d0f3a)) (q (w 0x13ca10ec79b065e 0xe7c10e8795022e 0x36e19780db0f36 0xca08bc33b07c9) (w 0xf6404a421d85b6 0xf8c21340958b96 0x2142120c3d907ae 0x10b2197c8550576))) (q (q (w 0xe0a1c0c08f07c6 0x14c3c24383873a 0xf5c1ec8380873f 0x84c2db839e8703) (w 0xd9c02987850702 0x18aa1c0c0db002e 0xf6c266439f85d6 0xf5c1c08111082e)) (q (w 0x112407681c88703 0xe061c08443089e 0x174c1c0867b10f9 0x1e121c0c38110fa) (w 0x51441c4401812a 0x3ec06d81d30b6e 0xe043d1891510fa 0xf642d241458802)))))) (q (q (q (q (q (w 0xf763ce83dd0c2a 0xf720a2c1450481 0xc43c543dd86fe 0x1c243cf4145828a) (w 0x5c1c087a3028a 0x2d0c3218188828b 0x245443e418985fe 0x1a0435586ca8803)) (q (w 0x51429785450f3a 0xf6c276444381b6 0x53c08f83d90886 0x10a21edc3810f46) (w 0xf6c03083d707b2 0x1e8c0d2801687b7 0x100200bc3db0702 0xf6e00b879f0006))) (q (q (w 0x4f42448e130f29 0x1e8c00b879f028a 0xf6421480610702 0x1ca2221c3d70f3a) (w 0x1d84708849f0eb2 0x1a042ae828d035e 0x3c5a128c2510e56 0x9443d083d707b2)) (q (w 0x1f46268be91da2 0x1e041e680110f2a 0x1e7c1c087a3028a 0x1a041208401002e) (w 0x2543c2844301b6 0x36e40588ac812b 0x3dc0a6801d0605 0x974178832084a3)))) (q (q (q (w 0xf3601982c705a6 0x16d409d83d780f6 0x2bf402988b7083a 0x217c09d847887b3) (w 0xcc56187e105b6 0x195c465820f0876 0x10542d48e9f00f6 0x22b459885b7041e)) (q (w 0x83410c851c8803 0xf64209841c8433 0x86610c840100a6 0xf660438629002d) (w 0x1ffa200c053083a 0x190c04e4415965e 0x10ee22d83e6813b 0x105442f44438972))) (q (q (w 0x7ac0764415843a 0x8fa076c629047e 0x3b43f0841503d2 0x1b6c45b85b50802) (w 0x232a076c053083a 0x217c18e895919ca 0x7ec17980e10022 0xfc421841eb812a)) (q (w 0x27fa016c02d0803 0xb4c4508c3b0022 0x1f840478032882b 0xb40f582d3082a) (w 0x3b445685b71662 0x16dc11e402d9142 0x7ae01680ed115a 0xc9406e8b4b068d))))) (q (q (q (q (w 0x6dc4ff89591386 0xb6c42f82b11142 0x97417882dd0f82 0x8fa06ec2d3058e) (w 0x21c11f41b7811e 0x6dc3f080dd0f36 0x22b42db802d03d6 0x21c5d7402d81da)) (q (w 0x10442c78bf7085a 0x22b42db8b31005a 0x310420e402d81da 0xb406ec41d07b2) (w 0x3b44568b310b6e 0xc740f180b2805b 0x10472b40ed847e 0x14f401141e3901a))) (q (q (w 0x8e31d86870d9a 0x11020f5c0f51581 0xd1e07983591496 0xd1a016c2190059) (w 0x21fc45f82198366 0x27a449d86e4868f 0x105616981ce87b3 0x10b616982c704b9)) (q (w 0x110604783e3085d 0x2a92062c5430189 0x13c0644449841e 0x4240ae404f819a) (w 0x5760418cdc819b 0x359c0b081330129 0x33609780cc889f 0x116e3f081530fa5)))) (q (q (q (w 0x134c0bd8153088d 0xe1432b8772888f 0x242408f83230642 0x1dc04a4479841e) (w 0x14946d5448f889e 0xe3c2c644a38a3e 0x2260448160894b 0x5862db8bf5050d)) (q (w 0x12602180490299 0xa1e099812f0129 0x129e2db835b0425 0xc72263cc710435) (w 0x32fc260809f0436 0x44425a82eb073e 0xd64726409f882e 0x13360f383fa8993))) (q (q (w 0x73a270c3e30fc9 0x10441b844ed85ba 0x2624187437186fe 0x7ca265c4170996) (w 0xbc4076424f849e 0xb3c16281fb04ba 0xdfc1078033047e 0xcc178842c81db)) (q (w 0xfac2f742cf9cda 0x113e3ee844e89e7 0x13f608681e70615 0x86a015c02f0055) (w 0x4e4314831f0546 0x82412e402f85e6 0x10e44ac82f10646 0x83c1bf80328547)))))))) (q (q (q (q (q (q (q (w 0xbc62db89b28067 0x136221cc35316f1 0xbfa23dc4db08f6 0x118423b42ff975a) (w 0xf5e10683d689b3 0x136e18e82730479 0x21e203fc07f09d9 0x249a276c00501d2)) (q (w 0x1b244788c751d4e 0x1406340855d14f2 0x7aa15ac5610569 0x19a40bb41eb80d6) (w 0x8520bbc39d05d6 0x8561bb81350412 0x17f43be83c70865 0x10b21e3c3f50d1e))) (q (q (w 0x3302283c2330b06 0x872254c5490952 0x142603d83e3041a 0x5a28ec1e10479) (w 0x14840078013002a 0xf441aa40178a52 0x1486031885086ab 0x148e302803903e5)) (q (w 0xcd42fd82d30c6d 0x341430980948a53 0xfb4254852c8a63 0x110404789370862) (w 0x2c62254c59107c6 0x26fc081452d8b76 0x147c2a085568207 0x4c00780948a6f)))) (q (q (q (w 0xb6c5e2400f802a 0x1804319401586fe 0x1f1440480288a93 0x152e3f087d30053) (w 0x123a2a9c93d001d 0x5760de80cd02ba 0x123e54685550aa5 0x14dc2ac8547001d)) (q (w 0x11ac0074537927a 0x92654682490ab6 0x3c48686510da1 0x11ae68986d50a82) (w 0x1de03b80830289 0x51613b827d039d 0x111213bc2f300ed 0x41c27f455383c2))) (q (q (w 0x4ec2e34555825e 0xdf42a94557841a 0x161c428437d87ea 0x157e77a88be8aa7) (w 0x1ffa1e3c3c7001d 0xe521a3c7e1068e 0x375418f43958e8e 0x15fe4b4800e8adb)) (q (w 0xe941c2897b0f89 0xe144bd45818fc2 0x17fc00b86bc8b07 0xd0c4b2458782ce) (w 0x161c30e800f04ba 0xe94481816700e6 0x1a3c093877a8b0f 0x167e03187e08b1b))))) (q (q (q (q (w 0x4847138c7b0e4d 0x21d400f8b6d024a 0x52c07d844d0342 0x11360d680fb02a2) (w 0x154422080b10951 0x15c413444a98a8a 0xc145aa851304d6 0xd6c4f180c10d42)) (q (w 0x59c00b426981f6 0xa601487e082cf 0x59c0148269068d 0xd1a014c5450aa2) (w 0x9a62a2855102ce 0x652014c4a90051 0x154428581670efe 0xa425487cd01f6))) (q (q (w 0x49403740298a8a 0x544182814b003a 0x374c02182fe803b 0x484330814f03ba) (w 0x7407480f70dca 0x1cac377870f0e36 0x7614483871e0e 0x743a286ff0dbd)) (q (w 0x11dc060401d9e0e 0x30c3f840438872 0x1f4c0b388930a16 0xa601484a91ab2) (w 0x37c20e84c90495 0x11343ea406f8006 0xa4001889b00de 0x1be014867104e2)))) (q (q (q (w 0x722060c6c70545 0xe141588a3109c2 0xd640d4897b0772 0x30e3388ae9090a) (w 0x9f4234857d0c11 0x2c941588637039e 0x12141f184310352 0x2144061808f0ce2)) (q (w 0x3c1a061c02900de 0x31ec2f283b3192a 0x3a471386df0dca 0x49c7218e130036) (w 0x22342c68405035a 0x3a400e412190c6 0x9844e2801b0766 0xd6c0d681271c86))) (q (q (w 0x4844498863111a 0x30c3e9888b110e 0x76014806f10a2 0x72458585070fdd) (w 0x25640b68d130a82 0x16c444480c38a52 0xa4037888b003a 0x3e42038da4803b)) (q (w 0xd8409540298aba 0x4860f0841480df 0x52c030811f09ca 0xd546f3412582a2) (w 0x1fc0e0426b8a8a 0x14a41f1842b1236 0xbac2488c5703c2 0x151425485511a9a)))))) (q (q (q (q (q (w 0x1fc12042ff803a 0x124462b81c103c2 0x2b7a03fc5450aae 0x119425b811f092e) (w 0x3532120c7ff01ea 0x60c217407f80fe 0x225c1f180df0862 0x42a9808f03da)) (q (w 0x6cc07a81248307 0x60c3ea83e3090a 0x417f85531132 0x73a0c1c01d0ce2) (w 0xee40a882b100c2 0xb84168834901ca 0x12a403f41b383d2 0x1fe0c185af003a))) (q (q (w 0x5bc2d880c3112d 0x1fe0c1807f0006 0x41425081db0eb1 0x3e40938e430036) (w 0x7840f380c08187 0xc6c139823a8183 0xadc3b684408307 0x73c09982c70a9e)) (q (w 0x23c09080c10546 0xf8c17f807f003a 0x1f41f181b28183 0xecc0688f068243) (w 0x3c45a486df0772 0x3e464187f101ce 0x22242d8855d024a 0x3043e9807d0242)))) (q (q (q (w 0x2234431888b07c6 0x4400e807f10a2 0x6f422b847e803b 0x243a03fc3e3011e) (w 0x30630a8ad70c5e 0xe8403b842d0065 0x162470d831d025e 0x34630a837f041e)) (q (w 0x1522078c5450539 0x1b3c08e82e905a6 0x185410785a70c9e 0x74001811d86fe) (w 0x1ec04383dc8243 0x6ce3d883c6824b 0x1f4c32781ad0795 0x185410780d10b4e))) (q (q (w 0x7400a885106fe 0x10b428e41218242 0x83c18e83a112b2 0x4840edc37f05d6) (w 0xec25e4121803a 0x138c637403b8606 0xade0d48b24853b 0x1b5c19282a70435)) (q (w 0x24c443c40918122 0x1b7c2118726854f 0x1be2163c87501de 0x24217fc5610b7a) (w 0x151456f8abf0ca2 0xc0e129821a8123 0x7f434b86b10455 0xbac1f2831d0266))))) (q (q (q (q (w 0xd1e03286de8457 0x744080802713dd 0xd561f384b88203 0xe861c582a71e0d) (w 0xf921e3c4e9001d 0xa3c10343cb826e 0x81e0e989b30462 0x9e0138be70979)) (q (w 0x1aa4353851308ed 0x193c32384e887bb 0xf9c72e80da87cf 0x182c30a800f116e) (w 0x1b4c36a86530d2a 0xe1468983a50a8a 0x3c1c0d68b8681b7 0x107443380df0faa))) (q (q (w 0xc023812101b6 0x11dc53d86a481b7 0xf9e22a83870716 0x10561dc8a330d51) (w 0x3c33f83e701b5 0x344c2a286d30d2a 0x2fc49d43e7870a 0x15744058b59093a)) (q (w 0x108e66087d8817f 0x2e1c2118027017d 0x11c7838a7b190a 0x10541d5834f0006) (w 0x19fc305861507ce 0x151436986d50ca2 0x2fe06d83850242 0x140b7860b02f1)))) (q (q (q (w 0x404153819d0da2 0xf7403e867f0c72 0xc43383850772 0x3c1c1c583870242) (w 0x8ac5c387d4800b 0x4061a4835b0756 0x219c1c28f07000a 0x402002c1210006)) (q (w 0xe82080c867070a 0x4c44d982070406 0x1c6c08083b900fa 0x48443380471e0e) (w 0x11c06d80bf000a 0x170c08140058006 0x2fe30a819d1876 0x6aa06dc01110bd))) (q (q (w 0x2152080c7cd0a96 0x193c323801109d2 0x344c3698695001e 0xc2f983850a8a) (w 0x5dc42b4103800a 0xe5414782f11016 0x29ec35483490652 0x11c09086c30206)) (q (w 0x36c369867f0c16 0xe942a286d50c2a 0x1400185f3070a 0x193c34a83c6800b) (w 0x3c43698ce10c8e 0x16bc68981210a8a 0x40c05f816e8207 0x2c4a081c1210b6a))))))) (q (q (w 0x202478841778a8a 0x35c06f81b3112e 0x97c0b685410be6 0xee40d4824a833b) (w 0x17cc0ce841d06be 0x40c002825f02ee 0x1f2002c3850006 0xe7442f419d86b6)) (q (w 0xedc0ce83b0840f 0x1f046e88580833b 0xd242c3869f035a 0x15fa115c3b70762) (w 0xa3e2a287b1099e 0x8ae09080050455 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,8120885333),(2,9408794307239032119344),(4,1148544353179172897),(5,15369674805),(7,14631420108),(8,1581177),(9,119860593524871),(10,140203236270120),(11,139103053734094),(12,117111746928692),(13,17593863946245),(14,1148544363044741160),(15,382835107062423557),(16,1116976278525354005),(17,21104009756442891324816042351395045396),(18,15504023767),(19,3837337145229770563589),(20,443777058048177936718159668127329643921433),(21,1098996520873697413),(22,9298203939530951565417),(23,1035946121661300777),(24,1761493),(25,127005405282344),(26,139649050722388),(29,584377824689260301902013677588),(33,309515235771033296773925142548),(34,722987208043732520057752944644),(35,876630),(36,39034340671495),(37,32039153918680209994088487),(39,792721505079361671),(41,1876181),(42,8560325200725436588192),(43,1139548157161881652),(44,13825794191),(45,490925348289355796),(47,1044962121573089412),(49,2072769),(54,68726724984883),(55,562996687027806233),(56,1144053407936053374),(57,16980222140),(59,689131016530862120),(61,9195020328),(62,4362502177),(63,12953264168),(65,84121834528808),(67,9195003944),(68,720660063086321704),(70,117112150016204),(71,10268778536),(72,77077507471084901717164073),(73,8560325204023971520708),(74,9798992004),(75,9298122889581065871412),(77,35738087759892),(78,30226281675577079130800132),(79,9298194958172165668905),(80,9408979015305551683670),(81,1144053408002736254),(82,9335083946566503374873),(83,127557778899076),(84,684615866931126296),(86,292758717542432797),(87,14430077075),(88,139103053734087),(89,12953575596),(90,46731190542358),(91,9408807833982108229730),(92,15504023604),(93,1139547059529187448),(94,1099008066954502340),(95,17114652862),(96,1148557009576853735),(97,11053765911278395350969790935356833112128554762265),(98,1117015317564457080),(101,1139528367697559616),(102,117108727029907),(103,314474552821518694062750154812),(104,1148544908840575016),(105,572025876515356719),(107,139103590596694),(108,8322211925),(109,138546787590208),(110,623991906020719923484565667880),(111,1139528363737268289),(112,138546787024920),(117,963886878691368984),(118,8523422688880852639784),(119,50583239565331),(120,140203303690455),(124,4464575992126815543303),(126,9335034403677772824780),(128,77078319159361435211399192),(129,1148534465963696233),(130,207993875794555023565875363844),(131,84122639949876),(133,117107988783156),(134,84122639835188),(136,117108257234996),(137,117107988668468),(138,17614360195763416514307347751828004868),(139,125907034619956),(140,9335115471769801638038),(141,954845044417790005),(142,140203235393576),(144,140201960611880),(146,1040411787466358824),(148,17114652865),(149,562996686692261913),(152,55531041890309),(154,106115557081140),(161,8154325618442824581145),(162,1067480666646577192),(169,139102516093015),(172,10201079841),(173,720660063086346375),(174,117110941622312),(176,164713448797091595328285988739872333119494),(177,1117010369560313872),(178,1148557009844371508),(179,140204712894679),(181,9335083946571133788180),(182,17114579116),(183,1035945576267456614),(184,118211391725588),(185,14832582811),(186,9371981943266587385909),(187,140202162503852),(188,149741855825782718108185127149784916967428),(189,1139537709519003701),(191,418863904819781661),(192,14899749017),(193,7047507506656709771304),(194,1139537163924217958),(195,1139536064412590180),(196,2109620688964945342835172097466404),(198,17114652887),(202,414377898989232148),(203,238715522013962260),(204,9408938480159857950892),(205,1144048455838236724),(206,68723839320112),(207,802221719300356454291347898377),(208,382841706414252057),(213,140202632290356),(215,4612235524109293625421),(216,1044962122311327879),(217,140204712869940),(218,116558433525781),(219,1044926384022167592),(220,122106193731489567057715232),(225,548888),(226,292763115857453076),(227,120410818682932),(228,8043744303019680432249),(231,1044931881580167208),(235,2150185501824502583400235148558340),(236,136353804722262),(237,140203235115048),(238,10773348923201055662084),(239,10773348927599370608644),(240,95118829191208),(241,299612623073542241224168251399),(242,125905692565544),(243,90718635196456),(244,125905154768936),(245,382828510261223441),(246,1031441972680376372),(247,8560320682279919001733),(248,572025879400980509),(249,774709854475821097),(250,21103644531931258745191346493158735878),(251,1026915284114505769),(252,604186074354943536038498705433),(253,1026915284114505781),(255,1143997876692230165),(258,1324083581899038726),(259,1148556456263385152),(260,11745419304),(261,995412629463236672),(262,11208286248),(263,15503515688),(264,1139532216122589270),(265,64379912048927321551708201),(266,106115556081704),(267,1040449724308291648),(268,3911007016939516305433),(269,1035923583015108649),(270,1044941227563221032),(274,995399427202392084),(276,35738289020960),(277,5172546827225712448712670448099376),(281,97317987590184),(282,139102986395700),(283,127008962699471),(284,118210721669252),(285,792724804889280552),(286,1044931881714614312),(287,1044926384022028328),(288,631425590295144372836017807385),(289,9408979005957957402676),(290,15053115179580162408514),(291,13429792686745225437225),(292,15906562208),(293,117661972242460),(294,14430126287),(295,628943666140936430689460854825),(296,238718269719232517),(299,119687567144357779625836585),(300,8523364120095464931460),(301,91819959591047),(302,12483674284),(304,562985691106353184),(305,572014334193311791),(306,269902968788186869195566759985),(307,168797668373350310025923029484727397744660),(308,9408807835082961723445),(309,140202162200628),(311,127008022986816),(312,1117010369560707136),(313,12819341489),(314,572004987136647197),(315,806228455133192232),(317,16980492517),(321,120960574496820),(322,17114652891),(323,10268893316),(325,4095636590562067726380),(326,572025879065714767),(327,17114833111),(328,76170812890164860013027398),(329,15571017935),(330,69827377741871),(331,4686036001857030864941),(332,69827377619015),(334,8228216243504421150853),(335,7600779214032703914118),(337,140199276494888),(338,16980287693),(340,307042075775556673538286297134),(341,15570821309),(342,16040190086),(343,544994935452770372),(346,139103724937412),(347,35737685065757),(349,15369674905),(350,105013562023960),(353,1143994579432841342),(354,106114751782952),(355,2535563671553217339956758638018564),(356,684615867199627288),(357,16913195215),(359,8560257615390850482216),(360,125904013918248),(361,11879686184),(362,138552693874848),(365,12953460776),(366,11879456808),(368,125906698272808),(371,562985690300915729),(372,140202699489366),(373,1466420),(374,684615867199635480),(375,12013690932),(376,4464566958540355608614),(378,184665178586120197),(379,1098968479300739124),(380,9298118361792853803060),(381,22541666271249),(383,139103724937421),(385,1035923033259294761),(387,9335016377178527694912),(388,17281667831034415822194456043303616518),(389,103365100077108),(390,1098981675118133300),(391,1098981675118002228),(392,1098976176620339252),(393,9002857882567748780084),(394,65893984233307465667641479),(395,4685968447862754230310),(396,139102986289204),(405,950343644082241588),(406,112602086654484488),(407,864775247806234688),(408,14698602646),(409,4612140932571314167849),(410,15638241320),(411,118209245290548),(413,125907034955828),(414,963875881762865213),(415,1116958684124717076),(416,9408956492909435781240),(418,954868682508107837),(419,119988322751631005075972100),(421,1062946277606506558),(426,97926681120450758465191940),(427,84122371399732),(430,13503588686185123004494),(433,8449599697538193727694),(437,2150190462048247420007042351570966),(438,9408911456360788369500),(439,558512881160347676),(440,1040449725717872680),(441,562985690569449504),(442,139100906020916),(443,106115557072948),(444,68177841971287),(445,1098981675117879348),(446,139099831173160),(447,15638257704),(448,84122438516868),(449,140203169161404),(452,16711983144),(454,571992890830880815),(459,963886876879142965),(460,1148555906574876724),(461,127557107720365),(463,117110606078004),(465,9298275975684244037697),(466,140204712845502),(470,2150098843603384418175927833501702),(474,119861197504711),(477,117661502742661),(478,1144031413408006196),(479,1144031967324389497),(480,292763115857354777),(481,544992185599828009),(482,16712015912),(485,118210251923508),(486,1044926383082504232),(488,109411675840564),(491,127553416257576),(492,122407133819733020384477188),(493,80273342496853),(494,309521885748574968614087933996),(497,1908776),(498,12751913012),(503,4095636603756207259692),(506,16980549684),(507,1144044063160909864),(508,8154384215270994616456),(509,117108995465268),(510,73752592523264795073478720),(512,127557644124293),(513,3726625144595340927005),(515,1468220762757849094),(516,1468229558850871302),(523,16443416628),(524,15503909060),(525,16443547700),(526,138552828133500),(527,1035945575865442438),(528,990909030103982132),(530,134698496884788),(533,1044960472708317382),(534,12483698728),(537,139100905914420),(538,14698422425),(539,238718270792998917),(540,68723436593172),(541,1459221261091119108),(542,88520953921552),(543,68177841807427),(544,13288808488),(545,97926681156481205154250756),(546,134153036398644),(547,9334737114967692730421),(548,1148544911525953576),(549,1139547059596296312),(551,117108727029896),(552,490947339595644932),(553,120960574447668),(556,140202699489415),(557,5608368711287790272536),(559,140204712902708),(561,14295867540),(565,1148552061371719870),(567,12953321524),(568,13288669253),(570,108864805740689),(571,4021840609816753848364),(572,1040401339219894312),(573,47834259382294),(574,1139538263503585456),(577,73751042726502088359551037),(578,136353804877852),(579,12751806599),(580,140200685781044),(581,562979093835259945),(582,33551455035463848864268334),(583,14430150816),(584,17114521772),(585,139100100599860),(586,1143983580289343509),(593,995412629462908952),(594,4686036000755170156597),(595,64379912125488515552550953),(596,1148536116707794984),(598,9003029042996780089491),(599,138551418519702),(602,12953264180),(607,1098976177224319028),(608,76171329511625752029855796),(609,125359158239381),(610,74962403673974731160092724),(611,8486502191232848289833),(613,64383048328712067486793780),(614,959350842195345448),(616,140204712829076),(618,1135037413527888044),(620,4021840619162602684460),(621,8560140528398481260584),(623,9335056922225598374024),(627,15503908997),(629,11745280052),(630,2150098844208105591415719946510340),(631,134698496589876),(632,140202162176147),(633,15369609352),(634,140202632290476),(635,8214690354359640390107274043138069),(636,35738154770449),(638,846760851511083048),(639,1098983872262209588),(640,172884213733463819398723349341585698930732),(641,8486529178192438960152),(644,12953116712),(653,175654130839355399),(656,139102448681024),(657,5132024103121443125865275728502825),(661,140204712829133),(662,130857387729101),(664,125908511039634),(667,17114505376),(668,968358592548855860),(676,130855642464429),(679,689132665597231156),(681,7896161332229927927872),(682,1098983872463527988),(683,118206560108584),(687,138551350878261),(689,15436906723),(691,14765711567),(692,118211795263540),(693,468430992873914404),(694,801723201406599200),(695,29140346839060),(700,117655865049152),(701,110016861820443816769265708),(705,105007722962973),(706,1139528367697231896),(707,140204712845500),(711,127008023158981),(712,140202162200723),(713,968361891083739188),(718,292763115588919313),(719,106113073643544),(720,116558232870965),(725,118211393142937),(729,3837138962656105013255),(735,1139548705977974836),(736,1116976830026424440),(739,11141300276),(740,2040037),(751,2150145887743429963707073643675673),(753,9408974512256821526732),(754,14905446628856040955950),(755,69823350931504),(756,572025878327336989),(760,140202632167596),(761,14362001472),(762,1639378441399271468),(769,88512363921416),(771,77078171616901607065583668),(772,1135037413527748780),(776,1648378493358686254),(784,140204712828980),(785,1148545463832322223),(786,1459226208289464324),(787,1144045712428351662),(788,14429765779),(802,864796144500572213),(805,139102583193686),(815,9335178535360133562461),(816,1349339381350536310497796526711815125044707332),(817,117110606028852),(820,140200685658164),(823,959348643239198744),(825,51682885550105),(826,15503999183),(833,4612109407376003186714),(834,16712007732),(837,14765203601),(838,69826371108911),(841,130857722978449),(847,35738288988177),(848,46733271146501),(849,14362280022),(854,2150145887743171632728848044654617),(855,37480722140570883134464046),(857,21103644578973282912289126157457293337),(862,139104060407996),(867,954847243776589908),(876,1751936540138848260),(878,1769950938648330244),(879,1787965337157812228),(881,1751958533056086060),(882,1823994134176776196),(883,1842008532686258180),(885,1182057924753260983506807394971399410128404484),(890,129756265054383),(893,32040297616812779986280454),(894,1067443828376248418),(896,127558718169233),(900,47832312815641),(903,3252517),(904,120960574595205),(906,47830702170132),(907,88520954216476),(909,3252519),(913,1769972931565568044),(914,1787960941393371154),(915,1783483730447679532),(917,1819512527466643500),(918,1842030525603495980),(927,9371981942711529709673),(928,307041168638452088749129302044),(929,139652943757517),(930,262463238002884740209696759812),(932,69823350833177),(934,3252549),(936,3318085),(940,51682885181459),(942,3318087),(946,14610298737421724516418),(954,15839568048),(971,140203706351807),(984,17114833103),(988,562979092895604761),(990,4612140911129562161177),(995,14899421329),(1010,139103791849648),(1015,15369609380),(1026,544992186539229222),(1027,139102651064468),(1029,544996034964398118),(1033,2213848006566183337993),(1034,1148554259388268664),(1036,140204712976574),(1052,3984965149811403989012),(1058,139102651064516),(1063,15503401095),(1074,139102516314246),(1076,864775251229179968),(1080,3837377668281373466665),(1082,5704802357),(1083,138542827675701),(1086,1116972980930379896),(1088,2150098844208105591415721020260358),(1095,139102651064453),(1108,16980336855),(1120,35738289045529),(1127,69827377741886),(1128,51682885672982),(1130,30226355516597670351446041),(1131,139103724937380),(1135,51682885394454),(1139,69827377725500),(1140,14430101654),(1142,1067469668241670228),(1147,14227628085),(1150,9150157086440144150593),(1151,269902968529932455462302138396),(1155,2072825),(1158,134154714497229),(1162,249),(1165,109413353537668),(1170,139103590645948),(1174,262470492037476332793191841836),(1175,2535563671855448907461402672087084),(1177,77077581325628386514960518),(1181,50583239294995),(1182,14295867552),(1186,30226281806164425760096260),(1187,1117012568181407864),(1192,1044960472104222896),(1194,3726625141846561857565),(1195,121508719485053),(1196,17114325164),(1200,139104194724069),(1201,562985691710398512),(1204,16980361421),(1206,486445391383175204),(1209,9150148076489761505300),(1210,139104060407987),(1213,35738289086493),(1214,69823350931481),(1219,720660063086346385),(1223,127557644689544),(1226,69823350833184),(1227,127558852821127),(1228,7084234341275205820440),(1230,684615869078872088),(1232,32040223973969267557703684),(1233,572025876313808919),(1235,1139548710005170348),(1237,463926291520200745),(1238,563007134804648013),(1240,38387453524891683795820582),(1242,722987208486467894123423760388),(1248,1139547059999326328),(1250,562985691106377760),(1251,1067421839351357493),(1258,127558717866117),(1263,1139547059529613432),(1267,563009333223923732),(1268,14942245541958624911366),(1271,382843355278901268),(1274,382835108740366361),(1276,9372008966515297206465),(1280,139103590383803),(1282,81915763957782),(1286,238713322386694149),(1287,17046683768),(1289,454896551270359060),(1290,1126034062429560979),(1291,1148557009844699256),(1293,29139474259987),(1295,4464598510126361813012),(1298,140203236565207),(1302,864759852227338293),(1308,562985690770677785),(1310,69827176357953),(1311,572025877857533981),(1312,15369044101),(1315,982950687764323439362969903122),(1321,562996688168656916),(1323,139650863194285),(1324,117657945956485),(1325,16443228326),(1326,563017027993190445),(1329,14430027923),(1330,1117010915222388856),(1331,3837377684772436910085),(1332,680061137596874760),(1333,140204511518913),(1334,106114818867350),(1336,1117014217918627960),(1337,139103053660244),(1338,13356122247),(1340,314470321470415540720478142508),(1342,47834460299289),(1343,15503843494),(1344,84122774044758),(1345,2150190453584401461496005454520324),(1348,16980222112),(1350,14430101664),(1352,83021651435585),(1357,2150098844208105591414070947512326),(1358,127008962683044),(1359,140203236565190),(1366,139105000005820),(1367,69827377684542),(1369,1116976830361927800),(1372,140204511650014),(1374,15973785776),(1379,140202162528409),(1380,1144019871287713966),(1384,16040476847),(1387,140204713025767),(1389,495453140528439334),(1390,108312164221061),(1393,11946737727),(1397,69827377684545),(1402,127008022667411),(1403,292756517445337105),(1405,15503769736),(1412,391835709717291015),(1413,15369609392),(1415,69827377872958),(1416,15503261831),(1419,1044954974747459720),(1425,69823350931488),(1428,2515276312909971341079932716826660),(1429,571992890360987677),(1430,1144032512986611838),(1432,9298194966416557285481),(1433,1044919236324032644),(1439,17114562767),(1440,139103052660764),(1441,257522056647699677509469937670),(1449,4575283464424686755886),(1451,2040021),(1453,140204712902846),(1455,38387453542906633537437732),(1456,138003139313814),(1457,184665178854596613),(1459,6107619353),(1460,2535556242401123408411066957504534),(1462,46731391868947),(1465,69825095983126),(1467,468430992672219143),(1470,14942159953224739758086),(1474,8523595835),(1475,14647097636780345917465),(1478,16912310332),(1483,68725651234845),(1484,69827176046639),(1492,68725181423645),(1499,382828510462550021),(1500,15570862215),(1514,8523702366),(1516,69825297129531),(1519,14161526950),(1520,140203236540631),(1521,468430992873545735),(1524,572025876515348512),(1526,108312969494662),(1528,68723839295520),(1531,127008023158934),(1532,35737349513248),(1535,122604070346814),(1541,16980418736),(1542,69826370846779),(1551,14905446628855839596585),(1554,106115489988783),(1555,62266173747773407411372166),(1557,14430126215),(1565,17114652848),(1567,131400163344478),(1568,127558852731016),(1569,15503909000),(1570,544994935452770340),(1574,571992889958408224),(1576,127558852665510),(1578,122105418783588687242666013),(1579,14899929235),(1580,106115489857681),(1585,127008492937366),(1589,108864805724295),(1590,112713230516357),(1592,14899929223),(1594,69827377872990),(1595,1148556459015700687),(1599,562996688168656921),(1601,3837386693622905561120),(1609,792721505079378053),(1615,563017030878896181),(1616,8486529200182671515712),(1626,140204712960220),(1627,139105000005852),(1628,121504558719036),(1632,122060220809369),(1648,1035953266741813289),(1650,69824827367449),(1654,106114617499709),(1659,4464575992129231691817),(1662,238708374383042582),(1664,1067480670338187462),(1666,15369183365),(1670,544991084745760809),(1672,5839020054),(1673,17114456254),(1674,3837386660635610390535),(1679,127558852731013),(1683,69823350874141),(1686,292768063391268881),(1689,9224471041622993944754),(1697,292763116192899092),(1699,127557778342023),(1702,17114521760),(1708,17114562775),(1712,118211392774279),(1717,69827377520690),(1720,47833453633555),(1732,140203236507859),(1733,10738671751),(1746,88859885128367218314510342),(1751,140204713033900),(1759,69824827506713),(1761,122060220711065),(1768,140202162200721),(1769,1324083581899038729),(1770,105007723020320),(1772,562985691710226461),(1775,292749920375586836),(1777,68723839320093),(1783,103912372183072),(1796,69826371051545),(1801,47833118089224),(1810,860223266982592544),(1818,454892702778335252),(1823,122060220833945),(1825,47833118089236),(1830,562996686692458525),(1832,120960574496901),(1836,3726656680787848798228),(1839,1310813),(1840,69827377856604),(1841,69827377856572),(1845,382843355748802585),(1846,118209446723737),(1850,454896551270432809),(1853,572025876515299353),(1858,3837377684775725506565),(1863,68726724976693),(1867,292768064666312721),(1877,391835709247488007),(1885,906210194384828244073138995238),(1889,572025877991931983),(1896,563017030409134125),(1914,105561505751093),(1918,3726535066004918345748),(1923,1783483730917580844),(1928,454899300049461268),(1934,15369552068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755958 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14115807d076d 0x37c46087d48457 0x4002822b083a 0x36a002c005033a) (w 0xa3c103854516b6 0x8ae00887ea833b 0x5e2153c19d1752 0x3d4013893b0c7e)) (q (w 0x1fac28b8c7f172e 0x674023884d10ae 0x404305817704be 0x1b5430a82a704d6) (w 0x42f9828f0a8a 0xa9c0d580050242 0x400285f30a8a 0x2ea41ce87ea804f))) (q (q (w 0x47c05b4101833a 0x1fac63f80b50c7e 0x9ac0ce88570f9a 0x42f980270202) (w 0x634013839d000a 0x1600080050be6 0x151413581ab0f99 0x2f8432480c0804f)) (q (w 0x16dc2d78a25115a 0x12d43eb40b78242 0x7040408a408203 0x31c462b853107b6) (w 0x33842a28d4d0022 0x1409085b502de 0x5dc30a879682ef 0x1600281030b5e)))) (q (q (q (w 0x1ab2081c5910a61 0xf84594417797e2 0x39d4438864105c6 0x12cc182417983a6) (w 0x30633280c0831b 0x21c2080c10110a9 0xd6c0e98333031a 0x10740608896831b)) (q (w 0x4842db85af016e 0x3060818268816f 0x22b43fa85830749 0x17ec3ba40c18182) (w 0xac422f88ad0207 0x151424880c1000a 0x225c06b841c8183 0x1ffa060c0030182))) (q (q (w 0x5e41a483590b0e 0x142c12041798566 0x5e422f80e10aa2 0x3040028121074e) (w 0xd2412140c18a8a 0x177c39383b30342 0x37c2c281ad170e 0xae40608867083a)) (q (w 0x11c09080050566 0x6742f940c18006 0x59c65a41798006 0x22dc0b788a502cf) (w 0x3042da85b7016e 0x2de001812102f2 0x2ea424881030fe9 0x30605b80050562))))) (q (q (q (q (w 0x5e63d3806f0f49 0xac40cec1030921 0x5dc3eb41ab800a 0x9ac00481ab10d6) (w 0xae415980b70182 0xc0238121000a 0x2640408c268183 0xb2c0bc8c5707b6)) (q (w 0x1244135825318e2 0x2dc34d82b1031a 0x15140028121057e 0x6b40bb40c18182) (w 0x141588c3a82ef 0x2292060c0c102f3 0x16d42db80f1033a 0xac409080c10b5e))) (q (q (w 0xfe417440c1800a 0x6ec2ad85590116 0x19c40b180030562 0x3040028121057e) (w 0x3c40bb87d481e3 0x1415c82b3016e 0x30400188671136 0x127433040c18242)) (q (w 0x50c42a8b97176e 0x40c3f581a30a16 0x213442b8d4d0aa2 0x9c248801104be) (w 0x141588047054e 0x3042f98545016e 0x160bc81210006 0x1d147838347029d)))) (q (q (q (w 0x52c0348744804f 0x74c0c440b782a2 0xadc1598b528183 0xd2473a87f105c6) (w 0x25b42f5845d0d7a 0x32d44448cf703a6 0x1444987b114e6 0x13b401340f18242)) (q (w 0x27141d98a0d0566 0x1ed46e887d3035a 0x14431888d09f2 0x124412f835b0242) (w 0x50e002888b01e2 0x48427c87c70f69 0x89c4e24177800a 0x49c70981ad16d2))) (q (q (w 0x2c2c444417986b6 0xd6c4e282b10182 0x6a43f8418988aa 0x151c2a081c90312) (w 0x218c0bc87d302ee 0x221c078835b0242 0x144458143000a 0x6cc2a0845e81e3)) (q (w 0x9c07380b68287 0x1f4c3f88de316c6 0xdcc431888d04d6 0x3c40a180091126) (w 0x13e205bc121000a 0xe9c0028177868a 0x11ec06141798242 0x1cac36f8b7d0942)))))) (q (q (q (q (q (w 0x40c4448c830e4e 0x49c7218b090036 0x1ed416c87c70fa6 0x218c4468bf102f2) (w 0x221c090888b06e6 0x240b680b7000a 0x1407881431126 0x30e1d38176816f)) (q (w 0xc7436380591925 0xee41c282b107ca 0x6ec3f883451bc6 0xdaa02cc2eb074e) (w 0x1643e9812716ce 0x72422a80c30f6a 0x151c2a28541110e 0x50c44980b70a5e))) (q (q (w 0x223444580f10012 0x1af2004c121000a 0x29cc007854904e6 0x1ec440c8ad71b5e) (w 0x18ca05bc2850c2a 0x2ae416c867f138e 0x2222078c61502da 0x221c22a852d0182)) (q (w 0x3c42a38545001e 0x4841ad84f90f6a 0x2dc44982850c2a 0xeca060c0050012) (w 0xe9c36a8385068a 0x2405b88930c2a 0x3c600280c100fa 0x6c0138dd90209)))) (q (q (q (w 0x49c7218b090eb2 0x30c3da80590fa6 0x151c2a2888706e6 0x30403e80f10a5e) (w 0x223400480b71126 0x26090800510c6 0x1854142852d001d 0x222454f840d0037)) (q (w 0x242da85b71116 0x2142004c0050242 0x1400480278022 0xac4030823a800b) (w 0x16601880048013 0x215205bc10f0701 0x23c4c740c18426 0xd6c51640c387c6))) (q (q (w 0xb3c314807681e3 0x24b2082c37f041e 0x11da087ca790d1a 0x7e2090c48b1cea) (w 0x50e2b085bb0bee 0x3a0bbca570c89 0x5e64b488a90ace 0x4dc2fe8975063d)) (q (w 0x5e4062807302ee 0x2220bbc6c3074e 0x349c3fe40898376 0x35644644189922a) (w 0x62628589150312 0xd8a0cec2c51849 0x1ff20d5c53f0a86 0x231c01888910a2e))))) (q (q (q (q (w 0x1ef445541b380c6 0x6240d9885c8393 0x6ce4ce87d28313 0x13d20c4c9150311) (w 0x2c2c31b83410bf6 0xcc400742278b96 0x1ac196423b91d2 0x90e0c488e68483)) (q (w 0x13c06482ad0d25 0xf24059827f0502 0x10c2027c1bf18b2 0x25404381cf17da) (w 0xe6c25740b387c6 0x142405980af0272 0x217403182db07c6 0x1ac07981468193))) (q (q (w 0x6fc11d87bf023e 0x1b0c4fc82490bf2 0x3240128293034a 0x1ae2e587df10ba) (w 0x232424882d7044d 0x72442e806b028f 0x32403188c70ffa 0x90a035c7df10ba)) (q (w 0x32603587fd06b2 0x72619a808713a9 0x22a43f283b508f9 0x2c6058842a839f) (w 0x73c113c2dd0381 0x1ac1d383e30896 0x72c3f780a68487 0xc444880fb060a)))) (q (q (q (w 0xf8c1ac81c90fbe 0x239a053c06b0ffa 0x1ff412188c706b2 0x2ca0e4c18900d6) (w 0x104c2488c5705a6 0x23242a28d590856 0xc41f180a70392 0xa841498626814f)) (q (w 0x172c01281c992c2 0x92614782439816 0x92412fcefd1155 0x1f7c018889101f6) (w 0x92603587fd014e 0x32612480c9118d 0x40c04a83f303dd 0x172c2488c7118ae))) (q (q (w 0x32606488c90a8a 0x97a063c2d9018d 0x224407d87fd0192 0x1ac05387df0062) (w 0x29e4e0817680d7 0x93a064c8e7118d 0x172c27987ef010a 0xd9c4aa88aa8207)) (q (w 0x251c03f88c702ea 0x6f421a8063151a 0x1ff4018889100d6 0x4dc47480a682eb) (w 0x21741ac80c900d6 0x1ff40c488c902ea 0xe1432c8090814f 0xafc1d781371982))))))) (q (q (q (q (q (q (w 0x1efc42e835b0346 0x12a456388c71a9a 0x29c14785451ba2 0x21f2048c03100d6) (w 0x24457a884f09ce 0x102c220406b80d6 0x804131822e8123 0x326292800e814f)) (q (w 0x5d671f85430356 0x5de53683030641 0x6260da8efd0f89 0x3b2035c91500d5) (w 0x1b0c22482f3024a 0x4960f2819881db 0x227a027c2df009d 0x1ff43ef806b0e12))) (q (q (w 0x239c47f86a68333 0x149c2a841a38d02 0x51431b41ab93be 0x5160b683e305a6) (w 0x6d606685c1089d 0x83c19082770799 0x42405b41e586fe 0x4260af83d7016f)) (q (w 0x7be29981690d05 0x2172117c12f00ed 0x295c0fd424995d6 0x2dc10681b70646) (w 0x232413a889100a6 0x21743fe806b113e 0x10c456e815f00fe 0x7ee1f18199011e)))) (q (q (q (w 0xa8c1eb82d31265 0xf8c03581e503f6 0x107a0fdc1990882 0x83c18d88c91a26) (w 0xe4448823f04ea 0x7ec559813307e2 0x11043fe807f10ba 0x227c04783e30862)) (q (w 0x92203fc19900d6 0x149c4ef404f809e 0x29c47128d128267 0x24f440a87c683f7) (w 0xe8c42e424f8376 0x60644f81810356 0x23240318b2b10b9 0x6ae3df87fd034e))) (q (q (w 0x10d42a681b505a9 0x231c575885d037a 0x23240cc81810356 0x227a0c0c06b113e) (w 0x6ec05d88c7009e 0x232403581990302 0x3fc1ef84ba809f 0x172c44884310932)) (q (w 0x1ff4035889f00a6 0x154205dc5510a16 0x100c448418183f6 0x2ec45581810357) (w 0x217415f8359034e 0x13c3fe807f037a 0x362410d40bb8332 0x55c179832101c6))))) (q (q (q (q (w 0x2ec03c85c102aa 0x1544129825502e6 0x13c0cc807f02da 0xbcc486811a8177) (w 0xe1418f864d0cb2 0x118c0d540e3875e 0x2acc1ac81a701c6 0x1ac05d88150776)) (q (w 0x1fc0de885d057e 0x38e0cc87fd009e 0x172c1f5801b0125 0x20542a380e31156) (w 0x24e027806b0176 0x172c00d80551e39 0x22aa00dc5590a8e 0x119c07f801b1426))) (q (q (w 0x231c40a889106ce 0x285c2ac855b0a6e 0x13c03f806b0126 0x1740ad401b8ffa) (w 0x119c14f84750b42 0x285c16a881508da 0x6ec127868b0f8e 0x66400d87bf0116)) (q (w 0xaec456401b809e 0x1ec04a404f8fc2 0x34c4404055810e 0x344c30d879680bb) (w 0x1fe02987d680d7 0x107a00dc9150035 0x22da045c4271772 0x54c3f94093830a)))) (q (q (q (w 0x18c42940bb8ffe 0xe440c5833881c7 0x1a041a982e3170a 0x556290889281ff) (w 0x12e2ca804b0b2d 0x2252071c0e31141 0x39407d815b900e 0xefc0a988ca82e7)) (q (w 0x1b4180418189a6 0x62e0c789a280db 0x91c23084f70f19 0x62c0a6418f9d1e) (w 0x8c364418b82a2 0x22e402c88988047 0x50e33281428333 0x69e46580591141))) (q (q (w 0x6ae430805910a5 0x2c3a0dac52702f1 0x61a0fdc60f0726 0x164461424781ae) (w 0x164441424f9136 0x1640b9425590ce 0x16c03641738036 0x15bc3a0405b86ca)) (q (w 0x6c0b981a680db 0x6c60d8809482e7 0x148a12fc1c30949 0x17dc33280bd002e) (w 0x8dc2b085bb11ae 0x8de1c780ce817b 0xc02134c0631159 0x54213ac2e306a2)))))) (q (q (q (q (q (w 0x69a13bc14b007e 0x16444b427f80c6 0x6b45fc4285915e 0xa7e0088856851f) (w 0x9bc01282db12a1 0xa7c1bf84110062 0x73a012c01b01c6 0xdfc153c7490562)) (q (w 0x83c03d80dc855b 0xdfc15680311882 0x9410c87f70fe6 0x28c0308602804b) (w 0x69c02c81731882 0x28429b407b8036 0xdfc03d88a3000a 0x6c0128199034e))) (q (q (w 0xdc44314025808e 0x1044531887500aa 0x6a03dc86f10ce 0x8643fb40a1853e) (w 0x4400d40a18142 0x9603d80248147 0x339403dc0db0035 0x188c0928a9c81bb)) (q (w 0x3b45ef8a5b0ac2 0x107442f8207041e 0x24c06e88cb06fe 0x6c012844709a6) (w 0x49610c80ba81db 0x10fc223841d01da 0x6c01284d306f2 0x3b603187ea804b)))) (q (q (q (w 0x134c023886f0141 0x2db413b81f48143 0x7d607d8173835a 0x1aca103c0a304dd) (w 0x26c3f8829f835a 0x23dc26980470432 0x3ec3f842ad8062 0x23dc10c82ad057f)) (q (w 0x9405082070062 0x1fc2103c4d3008e 0x2182156c38f12f6 0xb1600d80590022) (w 0x163c596802b0851 0x6c02c8bf70cce 0xb0c57d402b8822 0x3ec57b87c314c6))) (q (q (w 0x1044162802b112a 0x16401282070332 0x2152015c4d30036 0x9b450f82078022) (w 0x9c07d8143060a 0x50e0e6801b0062 0x7141e08031057d 0xac01280a10286)) (q (w 0x3ec0b9807b0057 0x22fc0d380311126 0x6c269802b10fe 0x5ec2bc4025804a) (w 0xae00d80250126 0x219c44d82190fe5 0x94049817b0056 0x6c06d802b8036))))) (q (q (q (q (w 0x21fc45f841d024a 0x9600d80250056 0x197a015c0111099 0x3ec180803b0692) (w 0xee33281f90c9e 0x1c2050c379008d 0x1144fa4071800a 0x812022c0fb013a)) (q (w 0x14f456d86cd0726 0x1d5c02280290c1a 0x1b9436e87130e3e 0x54413b801f16da) (w 0x134c0d2801b01f6 0x32da014c03102aa 0x7e43278aad044a 0x81c06dc6650bee))) (q (q (w 0x6c07d85af0b62 0xf6406a8442824b 0x1c3438986d90ea2 0x36a022c0fb008a) (w 0x6c07d820707c6 0x1240f1880481b7 0x73a0a1c01b01f6 0x75c1338327085a)) (q (w 0xe4c01141d787c6 0x4c40a181d70c1e 0x3ec092802901b6 0x134c023803102aa) (w 0xc0a981548047 0x21d40aa402981c6 0x6c01480310046 0x26844d8859a8047)))) (q (q (q (w 0x12e4287851514f2 0x165a06ac0d501de 0x1b9431f872b0c1e 0x283408a80d5128a) (w 0x65c67e815104ee 0x6c2da80fb04ea 0xc40aa80a1034a 0x35600d80230052)) (q (w 0x5fc541866105e1 0x3a1472c8e351436 0x9d406a81d30aba 0x55405080fb032e) (w 0x8c2da80290062 0xb8c03640d58036 0x10dc35080a70462 0x3ec2da806903a2))) (q (q (w 0x1d4421d406d8036 0x1d0439581951cd6 0x2744fa40a781f6 0x6c07d85b51a2a) (w 0x8041c98316813b 0xea06dc5b50c1e 0xb8c10385cb0bee 0x36c04e81cd014e)) (q (w 0x55405080d500da 0x8c00d80290062 0xc1417182668077 0x35401d81d31c6a) (w 0xc40aa80fb0142 0x8c2da80db0052 0x8e00d802b0036 0x134c011827f0355)))))))) (q (q (q (q (q (q (q (w 0x1d22011c01b0052 0xae0a880670582 0x12c6d2860d080d 0x1cbc0d6802a8077) (w 0xae023809b0e46 0x1245bb851b0b31 0x26d432082e50dca 0x1cac371870d0056)) (q (w 0x1d22015c09b008e 0xea015c02b0ade 0x1c8c38c872b0eba 0x8c269802a8077) (w 0x201c05288888097 0x349c02580e51682 0x104402404b8046 0xec5f18049029a))) (q (q (w 0x134c023809b1e22 0x1062ae801b0046 0x1d442b586250ae9 0x25f42ae85e505fa) (w 0x11c025804101ee 0x106012802309a6 0xea024c2630e91 0xac2ae81431e22)) (q (w 0x10407d802b8342 0x8c26980470092 0x349c3f9403b804a 0x1060118ce50046) (w 0xae07d80490055 0xee012803b0081 0x6c01180a10431 0xc43f84041804a)))) (q (q (q (w 0xfc02240418082 0x3ec0a58151003e 0x8c020803f835a 0x9400d803b0b62) (w 0x54c46a824a8083 0x16c4020818701ae 0x94011801b0076 0x219c01888628077)) (q (w 0x10600d843f10ea 0x7d401180310559 0x6c01180410142 0x50c50d86e4808b) (w 0x1260e9855d1d0a 0x61c025cce501ad 0x19e00d8023008a 0x11745a182a902c1))) (q (q (w 0x26ac68a8a1b12da 0x104011806703a6 0x19e00d85b501b6 0x7143958049048d) (w 0x19c00180fb0342 0x16d406d80a1008a 0x9402080230076 0xc444a403b8036)) (q (w 0x14ac174404580b2 0x54c29388a30aa2 0x12600d804500e2 0x93c10c80051001) (w 0xec02484b101b2 0x6c01280230082 0xc406e88a08047 0xfa01dc0231126))))) (q (q (q (q (w 0x21fc03d802b0b62 0xae00d80d9117e 0x3ec015817300f5 0x22fc43f80250076) (w 0x1c241b7402b8046 0x8c01581a70036 0x1fca011c01b004a 0x2252012c80100b2)) (q (w 0x237c128402b800a 0xfe16d86348077 0x10642b826f10a5 0x19e00d80498022) (w 0x44429803110a1 0x27bc40281dc80db 0x10c421783df07fe 0xf8c030801f1ba6))) (q (q (w 0x1c6c0c5801b01f6 0x7ec21c87270e1e 0x19c03680fb00b6 0x6aa00fc0230036) (w 0x6c00f80678022 0x10141ae401f808e 0x1cac14c87990dca 0x8ac00d407b8e5a)) (q (w 0x15041f4800e8137 0x1c2404d409d8116 0x3444375401f803e 0x6b45f8812704c2) (w 0x3dc1d38ef506b6 0x390c011801f01d2 0x39ec011409b803e 0x6c01280a5803e)))) (q (q (q (w 0x322053c0f30136 0x14c2a88c770a3e 0xfa417440c987c6 0x31dc064811d0116) (w 0x228c01883e300a6 0xeca045c69b0062 0x52c02d86a10e8a 0x1444a81ad06b6)) (q (w 0x93c12a808b01ab 0x7c04d80a7014a 0x1b200fc0230036 0x215a045c01b1cf6) (w 0x26e2da85b7042e 0x24bc14c860d0b35 0x215c0fd8115058e 0x18403480651886))) (q (q (w 0x16c43a809b0316 0x4400d80fb0872 0x15e404580470036 0x8c00d801f1cf6) (w 0x1761ad805c80cb 0x21aa021c05b0085 0x1a600d8d0d00a6 0x2f54339848b00f5)) (q (w 0x237c25083910726 0x36fc557853b0076 0xee3408069024e 0x16e755805b00b9) (w 0x190c5b98ec30345 0x63c0dc81210282 0x864230805b09ee 0xd6c4738c9f01a6)))))) (q (q (q (q (q (w 0x223447b8681004e 0x8c01d801b0006 0x84a01dc065003e 0x6c02982850b6e) (w 0x93c1ad80d500b7 0x6c033801b04aa 0x17cc1ad805a80bb 0x17407d80450056)) (q (w 0x6c01d801f0046 0x129c3dc822a808b 0x6c001802b03a6 0x1c2402987f480b7) (w 0x16c00d80030056 0xec022801f0046 0x7c0d988e6803f 0xc400d80590fc6))) (q (q (w 0x1f5400f80a9003e 0x179c3e64023803e 0x7c00d80590fc6 0x1f3415887c506b2) (w 0x1f841f1859f039e 0x443e6403b803e 0x1f54011803a808b 0xfc404a4023803e)) (q (w 0xf8c02a84311622 0xd6c0ac83b28077 0x6c00887cd071e 0x7c011817b0fc2) (w 0x30ec113853680ab 0x1f8c00d80050252 0x266202ac01f00aa 0x7c001845b0022)))) (q (q (q (w 0x31dc04e405b8036 0x14c02d87e30192 0x134c00d80eb02a6 0x7c02a83e30046) (w 0x15606c845a8047 0x16e00d85b70319 0x1184286853d04c9 0x398c47388cf12c6)) (q (w 0x70c1ad805b071e 0xc43e980230fb6 0x6c00f80590fc6 0xc40c4802280b7) (w 0x172c0e4405d803e 0x1743eb80bd1816 0x443e6805b0fc2 0x6c02c8023003e))) (q (q (w 0x16dc054821280b7 0x1f5402a802300fe 0x7c00d805b01d6 0x228406f80e2803f) (w 0x47411b88a28047 0x226c00f813f0386 0x8c2bc835b1132 0x7a02dc01f0036)) (q (w 0x3a5a02ec05b020a 0x1eec1c787f706b2 0x66400f81370112 0x28fc44540658036) (w 0x22dc3fb848f06ce 0x19442b8063037a 0x7c00d805d0332 0x4fc12f405b80b6))))) (q (q (q (q (w 0x7c54881e480bb 0x3c465c406580b6 0x217c041823f0e22 0x83c0f2815d10d2) (w 0xdfc00f801b02a6 0x794117821c80cf 0x19c138837f041e 0x7c269867100ca)) (q (w 0x8fa032c01b00b6 0x79401a812f00ee 0xdfc00f820f01a2 0x6c02d800300ca) (w 0x1ac22c841e80cb 0xf8c06180c9085e 0x61457588b9011e 0x134c032809302de))) (q (q (w 0x19e00f801b00b6 0x5bc033815d10ad 0x6c02d84d300ca 0x7a02dc58b003e) (w 0x2ccc08440658046 0x7c1f1808f0802 0x19c00e83be80cf 0x9c200ec01b00b6)) (q (w 0x19c00d867115d6 0x349c1254069803a 0x6c034841d0196 0x6c008801d00ce) (w 0x3fc52e872c803b 0x70c1c78b23048a 0xd6c340801f027e 0x74033839680d3)))) (q (q (q (w 0x233a00ec01d00ca 0x239c230838f00d2 0x19e340835b193e 0x10c458b846907ed) (w 0xcc404783e30122 0x4dc00d805900b6 0xe3200ec01d003e 0x2a6a02dc01d0566)) (q (w 0x2dc01e83b30716 0x7c00e813f0386 0xd6407284d3008e 0x70c02d8880807b) (w 0x740e2801f027e 0x370c1ff804c80d3 0x87c29781930322 0xe3c59183b10d96))) (q (q (w 0x11c0348305003e 0x74180863d09a6 0x1a627c801c809b 0x16c69380670ffd) (w 0x16e269804710ee 0x7c033c137130d 0x4dc039823a80d7 0x204c0264077803e)) (q (w 0x39403b83490762 0x1a7c21e87a700d6 0x16c00e8d27071e 0x167400e404d803e) (w 0x1ae72f819480b7 0x22540ba82130509 0x9402c801d1752 0x4dc198801b09a6))))))) (q (q (q (q (q (q (w 0x134c0128359003e 0x12540ad40778036 0x1ee00d805901ca 0x19e00f81bb00cd) (w 0x19c01e806b1129 0x1ec03487c30376 0xd640d48077034e 0x164269804d004a)) (q (w 0x30201ec01f0036 0x3c45d4885102ea 0xcc401e87eb003a 0x8ea026c01f026e) (w 0x217c00f81371512 0x30aa033c03d009a 0x4c03c8c7109be 0x217c09b83311ac2))) (q (q (w 0x4e00f803d009a 0x17d40b5883910a9 0x215c06d86e30f12 0x9d41f68c6d0822) (w 0x23a400b801d032e 0x8ec22a804d10be 0x16443087eb026e 0x7c01e88590036)) (q (w 0x7c09b815e807b 0x25457a802e809b 0x13400e801f010a 0x964017404d8026) (w 0x39400e803d0236 0x7c0268013016e 0x4c0ab80668027 0x7a009c01f009a)))) (q (q (q (w 0x2bd404a402f80f2 0x347c12c403d810a 0xbc6a3403d807a 0x40c670402f8b5e) (w 0x16411d802f007a 0x4dc00e801b0b5e 0x4e0518013003e 0x192017c2bb115d)) (q (w 0xaec0c3403d8026 0x19600987f2809b 0x6ec49e40679a4e 0x19c45187c705d2) (w 0x7c032805b0f6e 0x4c2f940678026 0x3934443406780ce 0xf4032836700ce))) (q (q (w 0x4c05d40658026 0x2c3fa40698036 0x1a400e801b094e 0x362c042809480d3) (w 0x1a438b80cd089e 0x349c0c04069803e 0x16c3e081bb0a6e 0x1a4032815310be)) (q (w 0x16e00d8011003e 0x5f40568be908ed 0x239c06985190086 0x10e1b3801d03e2) (w 0x3942a08463001d 0x18f433f8d430da6 0x1b8c68987890af6 0xe1c1c2838b0572))))) (q (q (q (q (w 0x54c2af8de3056e 0x441978043005e 0x16c1b382130002 0x6c00e806500d2) (w 0xab444a4043803e 0x1940008043000a 0x402180270036 0x7a013c0650036)) (q (w 0x9c2db8013009a 0xba021c01d0036 0x2dc23185e315d6 0xcbc0058ce1109e) (w 0x10c02780670022 0x16bc00f813f0962 0x7400d80270b6e 0x1a4425686be8017))) (q (q (w 0x2fb407e827905e6 0x235c33a83f303e6 0x16dc06c88ed056a 0x2c20e82ff0cca) (w 0x4c0498561132e 0x16bc00d801d0b6a 0xefa017c03d004e 0x44138800500ba)) (q (w 0x2c00f802f0ce2 0x7400d85b50026 0xc44b401f804e 0x16dc005801f1112) (w 0x6c00e8013004e 0x4e09b83bc8017 0x6e005823909d5 0x7600583751401)))) (q (q (q (w 0x7e00581ed0fa9 0x9e24f851103dd 0x2c177810b0621 0xf628c8e60805f) (w 0x4a021c00b0611 0x121a009c00b0222 0x83411e823f04e6 0x28e40048150809b)) (q (w 0x132004c00b00fa 0x1364731404d866a 0x2fc41d6404f91ce 0x12d4429405b9c86) (w 0x25202ec00b0faa 0xc32032c0750102 0x2c18840678016 0x1ae00583e480d3))) (q (q (w 0xdda03bc00b061d 0x2c18940798016 0x1fe005830a80f7 0x42a042c00b020d) (w 0x2c08640898016 0x24600581128117 0xfd204dc00b05dd 0x2c20b409d8016)) (q (w 0x296005841a8147 0x77a053c00b05d5 0x2c21040a98016 0x2ee0058424816f) (w 0x4d205ec00b0889 0x2c24440c18016 0x32e005846e8193 0x12fa066c00b0925)))))) (q (q (q (q (q (w 0x2c26040d18016 0x356005843281a7 0x13aa06bc00b0989 0x2c1cc40db8016) (w 0x37e005872481bb 0x15a071c00b09dd 0x2c1bd40578016 0x3ae005853881d3)) (q (w 0x164a077c00b0ad1 0x2c2df40f18016 0x3de00585c681e7 0x59207dc00b0335) (w 0x2c30340fd8016 0x40e005862081ff 0xc62082c00b0469 0x2c22941078016))) (q (q (w 0x42e00586628213 0xcea086c00b0cd1 0x2c27f41138016 0x46e005866e822b) (w 0xf4205cc00b0171 0x2c1fd411d8016 0x38600580e08243 0x25a092c00b0d09)) (q (w 0x2c19540978016 0x4be00582f88253 0x71a00cc00b0031 0x2c2a741318016) (w 0x4460058110826b 0x7a20a0c00b06ad 0x2c25a41438016 0x45e0058116829b)))) (q (q (q (w 0x1f20a8c00b03cd 0x2c141407d8016 0x56600581e082af 0xbda0adc00b066d) (w 0x2c170415d8016 0x59600582d082c3 0x13f20b5c00b073d 0x2c2aa41738016)) (q (w 0x5ee005837c82eb 0x27a0bec00b0995 0x2c2ab409f8016 0x616005821482ff) (w 0x4020c4c00b0999 0x2c13541018016 0x63600581da8317 0xfba005c00b0795))) (q (q (w 0x233c587834f06be 0xa8412e40cf819e 0x7413d8c0b019a 0x29745f8829e819b) (w 0x63e340838f035a 0x13ea0c8c915118d 0x14d4287849b02d2 0x24543ef41698d0e)) (q (w 0x107448a89de8327 0xae0158890832b 0x65e44f80051145 0x6663ef80050fc5) (w 0x294a0cdc1ab10b9 0x65409f84850042 0x4d20d0c89f0932 0x50c02987d3009a))))) (q (q (q (q (w 0x136a09ac16502c2 0x68e06a8209066a 0x5840a180a701c2 0x52c08f856c8353) (w 0x3940b08349014e 0x6a40b2c07d02ca 0x34140ae80948353 0x6620aec143014a)) (q (w 0x5841a4805311ce 0x145c1c4817f02ba 0x4d40bf815d0f8a 0xc00f41a98352) (w 0x1f7c026815c8357 0x6ac2e481610286 0x1360b281350352 0xb6c06082090479))) (q (q (w 0x14c42883350183 0x4d602681610286 0x29c0c281a310bd 0x59602681610286) (w 0x5743e6812b0fd5 0x5841a4817f030a 0x4d60b28135009a 0xcd41c480c104e1)) (q (w 0x1340b0814300a6 0x2d8402b404d826a 0x2a040ba815b1236 0x134c05380a51a0a) (w 0x1944126401d803a 0x29449286b9002e 0x1594476807d1bde 0x14c4498167112a)))) (q (q (q (w 0xdcc1a2804e80af 0x2fa462683a70aca 0x13403e80570056 0x2322027c5c900a6) (w 0x1ffa02bc8c702ce 0x2c8c114829f069a 0x134c023807d071e 0x13c02680e110fe)) (q (w 0x4d633f834a8183 0x30606086c30485 0x14c0028243034d 0x30402b80c109a6) (w 0x1274289835480af 0x3064f486e507b2 0x29c682891b1b85 0x2c0ba838517fe))) (q (q (w 0xb241ee40a5814a 0x2fa4340856506e6 0x29403e804f189a 0x3020a1c3a7009a) (w 0xea406740c18aca 0x1cac0608d150b66 0x1c9c38780a90e9a 0xf745db84d3008e)) (q (w 0x2fa41b986810aca 0x1f40278143189a 0x37c6b540a9809a 0x1c9c0548007800e) (w 0x1f45f48373189a 0x2a62698047009a 0x2a42da886f170d 0x2e41b98c4d0e4e))))))))) (q (q (q (q (q (q (q (q (w 0x1f4027814317d2 0x2a62698047009a 0xe141d983610049 0x134c054807d0016) (w 0x2fc412b83b68183 0x6641b985df170e 0x11c02782550182 0x14c026807d09a6)) (q (w 0x13a054c0570152 0x13e054805711fa 0x172c6a687010381 0x23241d384910316) (w 0x13e2e480a9009e 0x15e0278aeb003d 0x2e445c83c31191 0x2a6029802b009a))) (q (q (w 0x13c02980cd0839 0x14c575802a8183 0xcfa066c04f003e 0x15c46480ff01ca) (w 0x30406680030fbe 0x15e48a804f003e 0x13c029804b0839 0x11c0c7404b80ae)) (q (w 0x221a060c04d00ae 0x219c06040cd99ca 0x14c0278057019a 0x652025c04b15d6) (w 0x682060c41d00e2 0xac0cb80a9000a 0x15c02780530096 0xf0c3ef404b922a)))) (q (q (q (w 0x13e02680b90fb2 0x14c428814d0fa5 0x29442f40578096 0x76025814d003a) (w 0x6cc10d8ced11cd 0x167c08b831d0276 0x14c00e87cd0226 0x12c02680b9014e)) (q (w 0x16d42a9401d803e 0x13c0a6885710ba 0x13405c805309a6 0x66200fc0570096) (w 0x12c029819b029a 0x7600f801d003e 0x14c42880111121 0xda4228401f8096))) (q (q (w 0x2d8c28b89e7097a 0x1fac07a812b034a 0x1594008824310be 0x13e02686c30096) (w 0x15e202bc3911819 0x2af2027c04b009e 0x4ec10d8ad10536 0x227c089806b063a)) (q (w 0x29c00f804f10ba 0x74025804d0172 0x1360d08890803f 0x134c138804f8022) (w 0x740258053003e 0x51c05a8024803f 0x65c0cd8117023e 0x7c015801d0096))))) (q (q (q (q (w 0x844b9404b80a6 0x2a406c8499000a 0x14c00f802b0096 0x762e4801d027e) (w 0x7e04480910129 0x28c048815100d1 0x22409c81148097 0x29c0bf804b012a)) (q (w 0x22c04a40538146 0x4dc047815f010a 0x56412e408b82fe 0x214075807f0686) (w 0x3da052c173012a 0x2a60ad8c63098e 0x2d61c78229053d 0x101c40240b997b2))) (q (q (w 0x15dc373821f0ebe 0x18441f0855d01f2 0x14d43c9876500ae 0x2db45c380b50a7a) (w 0x15e6268bb70e92 0x1fa052cac90149 0x42c04a809102a2 0x2461e2812480ff)) (q (w 0x25205ac13701f5 0x2dc084808d081e 0x2360618e510882 0x215a05bc1510d8d) (w 0x35403f40c388f2 0x217a066c209041a 0x7da06fc85d02a6 0x1543ef40eb81a2)))) (q (q (q (w 0x25e04b88c681f3 0x7445581871159 0x35c423d840881f7 0x3fe58481230942) (w 0x6d41f180b10aa1 0x5c08240b1803a 0x73c058842d0a86 0x4742d580168163)) (q (w 0x1b0c0ad80b5020e 0xac43a440b5813a 0x42e1f182a6820b 0x1fd2089c01d112e) (w 0x14bc05c4117803a 0x3d40b8801702f2 0x229c4358113022e 0x222403e801d112e))) (q (q (w 0x215405a87d70062 0x74456889704d2 0x10ac11c81188227 0x10642e18d1f1a02) (w 0x3ea08bc01d0822 0x22b408984d3120e 0x2ffc0544113803a 0x2c1c281370116)) (q (w 0x1f46ec87f48117 0x1f5c00e800b070a 0x7444b81130202 0x14bc62b80b28153) (w 0xe3c4ca88cf0562 0x7444b817f00fa 0x21ac0188889031e 0x44c00e8897114e)))))) (q (q (q (q (q (w 0x2a600e82070152 0x2a4080c9151155 0x2bac08940a9803a 0x40400e82070152) (w 0x8c3ea40a9803a 0x223c00d88448047 0x38429381070046 0x4c1c782ec8037)) (q (w 0x120c65c41018d86 0x29c08087d502ae 0x6e25880a30036 0x1cc07480af0129) (w 0x1f46f780a7013a 0x96c04a410182fe 0x27409a86b88227 0xabc08b87d88233))) (q (q (w 0x3c239892d07c2 0x17ac3e981c31152 0x1f140b4834d0232 0xac415c834900e6) (w 0x1f4c1c789951646 0x40405a807d189a 0x2a40708023008e 0x6bc496401b8036)) (q (w 0x2e642408535019e 0xe3c4ca8b0f119e 0x2a43408ed117d2 0x6c0e1807d0047) (w 0x1ad437a401b808e 0x382067c0d5002e 0x23f444840b5816a 0x2d448a86c30026)))) (q (q (q (w 0x35416680ce8027 0x1a8c0098192819f 0x22c05a40138036 0xfa00dc01300ba) (w 0x6c022403f87c6 0x245442e401b8026 0x6c0c9814d00bb 0x17ac08c40138026)) (q (w 0xc408588928037 0xabc03284708117 0x1cc2f580af076a 0xac43da83490232) (w 0xe3c3a4869f12fa 0x22a401881171116 0x22e01888930116 0x18a402f83ff0521))) (q (q (w 0x2cc00684ab14c6 0x361f181cf02fe 0x15c05c40af820a 0x6c2b94057835a) (w 0x15c1e783d510fe 0x1d244be82b10692 0x22c057801b871e 0x83c6994057808e)) (q (w 0x12ac09c862901e6 0x5fc0bd80e9012a 0x22e00e809d014e 0x4a057c20901a9) (w 0x2cc202bc0a900ae 0x742d7802d041e 0x15c2d785b70162 0x1c393402d8152))))) (q (q (q (q (w 0x1d245f880231732 0x2a43408ed1035a 0x298c32a81b0800f 0x170c68f841100be) (w 0x1e00380128047 0x1b4016c02d008e 0x2c416d885e80af 0x30fa006c3e3001a)) (q (w 0x1adc319867f0a5e 0x154408385fd059a 0x5c43d78017001e 0x22a407680f503d6) (w 0x2a4006885f013a 0x4c01680570022 0x5a45cb8500801b 0x157414b87eb0a2e))) (q (q (w 0x11c42689ad0082 0xb402b80a9001a 0x16c4024400d8022 0x36054802d001a) (w 0x17ac30581cb16bd 0xd2431b8635017a 0xe3c3a4897d0562 0x2192016c3e3013a)) (q (w 0x141418a4041803e 0x17fc2a886bb00ea 0x46429382a50082 0xac444383490f6e) (w 0x1d2400d897d0d3e 0x228404e889b071e 0x1aea00dc8a1005a 0xc7462882ab0422)))) (q (q (q (w 0x24c0bd820f134e 0x6c2d785b10b6e 0x4c450809d014e 0x3a00dc00d0152) (w 0x226c003402d881a 0x1e00688530036 0xedc03082b10065 0xc8408f807d029e)) (q (w 0x29c107831d070a 0x340ec80068037 0x36c08340078ce2 0x1ea006c8e9002e) (w 0xed42148039006e 0x31200bc8a900e6 0x5c0678551053a 0x7040068a650102))) (q (q (w 0x64405d86770896 0x5e09f83a7014e 0x4c00b806300b9 0x64432580070322) (w 0x6743134017800e 0xf8c1498185007e 0x902019c0230d86 0x31c40bb8037823e)) (q (w 0xe605388cf0a5e 0xe41c2803700d5 0x6fc3df80330046 0x145c2f4885d0196) (w 0x4fc01888910042 0x5c00380130ffa 0x1c3514013922a 0x56c05240078026))))))) (q (q (q (q (q (q (w 0x4e0a6817f0016 0x55c0b5895701c1 0x1bf405e401782a6 0x19fc31c83490d72) (w 0x28f4591841d01c6 0x134c03e801715d6 0x5e00380a90006 0x1c00b8aeb00a9)) (q (w 0x5f443481288047 0x44434080a70312 0x534183827101c2 0x1c011804509a6) (w 0x110400c802c8047 0xce57580e0805b 0x2dc0db403782a6 0x5bc10780a70642))) (q (q (w 0x16bc00184d3006e 0x29fc1198630806f 0x34425184d50c2e 0x26c0448109005e) (w 0x140c34d80a30076 0x16bc00180550fa6 0x4c40164039803a 0x53401b82711942)) (q (w 0x2a401185b10072 0x8e00e800709a6 0x134c01981330119 0xb63ef814d10ba) (w 0xce3ef814d0491 0xb4448800701b2 0x1a011c023000e 0x25c06f402d99ca)))) (q (q (q (w 0x134c0aa8029006f 0x2e1408740038006 0xa6003853b16ce 0x382201cc3d31b7d) (w 0xa5c014403b8bba 0x1a042ae81af051a 0x1c054803b0072 0x2e1414a828a8053)) (q (w 0x1c29d8e090ce6 0xe431f82968073 0x2a400380291b7e 0x4429d80c28053) (w 0x2a400380290b62 0x1c0168003005a 0x339442e402d8046 0xee0c880630073))) (q (q (w 0x1c011802d15d6 0x18243a18550807f 0x1b0c1f1863709aa 0x1e403f4041803a) (w 0x224416d85090082 0xfc42e87fd14fa 0x8c016803b0d36 0x152011c00709a6)) (q (w 0x1c05485b7002e 0x8c575800719ca 0x10c17a4017800e 0x1bec3af80ff0dbe) (w 0xb6584872d0e4e 0xe00b8003000d 0xee3e2814d0fd5 0x216201ec5ed0079))))) (q (q (q (q (w 0x140201fc7db029a 0x8b2020c55d052e 0x1b9437d81d514ce 0x128409682970e56) (w 0xa6426b84dd0c7e 0x31d40138041091a 0x70c29d8295170a 0x1c2db803d007e)) (q (w 0x5c011803b0152 0x16dc01440178006 0x8c00180170152 0x4cc0ab89de8007) (w 0xcc003401789a6 0x1c3ef801701c2 0x3ac03440178006 0xbec3df4027803a))) (q (q (w 0x49c01c80cb037e 0x5c0018023000e 0x5440c14003922a 0x5e0c2807e800f) (w 0x8e3ea80590fc5 0xa60018ebb1015 0x3da011c0030045 0x29c066804b1502)) (q (w 0x22c0578e6c8067 0x29c01180330182 0x1c2019c00301c2 0x38401984d302a6) (w 0x2a0415140338006 0x44402580d11146 0xc05380a300a6 0x1400981968073)))) (q (q (q (w 0xc1d380230072 0x25406e8a148027 0xc74106811b0047 0x12c05182bd0fc6) (w 0x45201cc003014e 0x12c01c8111050e 0x201cc0a70146 0xe401580050e7e)) (q (w 0x158c1d380330026 0x4e001801d0b16 0x5ec06689590639 0xc05381a71146) (w 0x454106812e8077 0xf605180a70642 0xecc1dc845d0d5d 0x72c1a48c450aee))) (q (q (w 0x52c072806900ee 0xec0a9803d023e 0x3ec2ae85b11906 0x14c051801300fa) (w 0x8a01dc0a7074e 0x8340044023803e 0x1a4072801f1002 0x28c25880a7006a)) (q (w 0x28c01140098006 0x47c50280d28047 0x8c1068321063a 0x12c01d869b0012) (w 0x162c2b183a70146 0x74009807d014e 0xecc1048ae28013 0x29c045834901aa)))))) (q (q (q (q (q (w 0x1bc012403b80fa 0x4451803b1196 0x2401580050e7e 0x74001858b0026) (w 0x5640c180bc8013 0xc8418e805112b2 0x28c0258023041a 0x13c404a4013814e)) (q (w 0x4c0cb817f14ca 0x162c2b180091192 0x8e00e8003074e 0x65c04385450289) (w 0xe9c2c585630026 0xc00488c90046 0x23c0af4023803a 0x3dc1068095010a))) (q (q (w 0xeec40a403b9566 0xc04188c9028a 0x8c3ef803b09a6 0x1840a2403b8012) (w 0x8446881490a5e 0xec09f807d024e 0x2446480130056 0x8c1d3858b0ac6)) (q (w 0x12004c01d0006 0xc2b188b90072 0x1c0b94021803a 0xc7415e82870106) (w 0xcc010820f0642 0x4c0024007814e 0x7400185631172 0xe9c00480070036)))) (q (q (q (w 0x2540288182800f 0x29c051802f00ce 0x23240c688b48037 0x2440018009000e) (w 0x218400888c8800f 0x6a004c003000e 0xc74190895902b2 0x6e053804b041e)) (q (w 0x158c009810d002d 0x74004802b0036 0x6141c140138006 0x12c4002885d002a) (w 0x24400380090026 0x2601a8120800f 0xc009c9150055 0xc00487e2802b))) (q (q (w 0x31dc2e1809e8013 0x4c400c800f09a2 0x7400380090222 0xfa4635813c802f) (w 0x7f41ff800f064a 0x157440585950a82 0x1f6430581090aa2 0x344c05f846b0946)) (q (w 0x3e42db80a7057a 0xc433b87d50fbe 0x28c00480170fae 0x2600a801d000e) (w 0x376451c828900b5 0x1f41b98b091002 0x230c0c0801110c2 0xc01888a31106))))) (q (q (q (q (w 0xc0048a0f000e 0x16dc6418028801f 0x8840cf4015800e 0x1d4c00385b7002a) (w 0x320c391872d0f22 0xb4159828e802f 0xdcc7098bf1002e 0x296200bc0070012)) (q (w 0x43400f802701de 0x28c5ab885d0192 0x29a200cc007014e 0x80c111832516fa) (w 0x22643c8801503fa 0xae460f80bf0e46 0xee41c2838b070e 0x95403e80a71bc6))) (q (q (w 0x740038897008e 0xe9c19e87f30006 0xeda00ac003034e 0x291c78383b318aa) (w 0x2b472180e716fa 0x2c2421f80a10ffe 0x5a00dc00700fa 0x1fd43fc80070b6e)) (q (w 0x16a00bc01d0fda 0x28e45c682b31a22 0x2c24093801706c2 0x6c003800906e6) (w 0x1f40188009002a 0x1ea00ac00f0206 0x186c319827d0502 0x15440b68a7105b2)))) (q (q (q (w 0x29c0518463102a 0x20542a8401796ae 0x6e00e83e90986 0x1d400d8a750851) (w 0x70400a8017003e 0x29c004813f0a6e 0x561d3800f16ae 0x5e051820b07f9)) (q (w 0x5b428582d906d9 0x5c2a3861b167e 0x1fac0e0871501ca 0x40c00880370a6e) (w 0x2d5c00a80190be6 0x3c004813f0062 0x12c4004c0030026 0x5040788112801f))) (q (q (w 0xe1469687c30376 0x1f409b800b01ee 0x16dc000819710c2 0x1c00188c9115e) (w 0x2e00e8009001e 0x1bc08f800d034d 0x40ff80251bbe 0x2400188af0b6e)) (q (w 0x2c0cc801d000e 0x23242db8001032e 0x2400388af10c2 0x600e8003001e) (w 0x2ac04c8065018d 0xb2c1298d4d0382 0x62c00280fd0922 0x15146388c57012a)))))))) (q (q (q (w 0x58a004c00f0002 0x65424287c705ce 0x4002885d0012 0x1aa003c00f000e) (w 0x20541dd8ab31baa 0x12141b0807d000e 0x14004819510ba 0x132003c00f0002)) (q (w 0x1c3ef400b801e 0x400280090016 0x534000c915001e 0x1c48a8198800f) (w 0x2003c00f0006 0xe00188c90022 0x17c4323807901ad 0x324053854514d6))) (q (w 0x40018005021a 0x4003804f001e 0x915001e 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h15 h28 h44 h58 h59 h64 h78 h81 h91 h92 h100 h108 h112 h120 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755958 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3960 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,Z1782,(R u120 Z2795 120)⟩,⟨⟨(R u100 Z180 100),Z4100,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u57 Z3106 57)⟩,⟨Z479,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3417⟩,⟨Z689,(R Z1550 u78 78),Z2589,Z3769⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4021,(R u1 Z42 1),(R u1 Z42 1)⟩,Z992,(R u100 Z1847 100),Z2849⟩,⟨⟨(R Z323 u5 5),Z4131,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1159 85),(R u57 Z2080 57),Z3168⟩,⟨(R u15 Z513 15),(R (R (R u91 Z1391 91) u92 92) u123 123),(R u112 Z2358 112),Z3506⟩,⟨(R (R u15 Z748 15) u143 143),(R u91 Z1592 91),Z2632,Z3871⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1040 u92 92),(R u101 Z1889 101),(R u57 Z2927 57)⟩,⟨⟨Z396,Z4159,Z396,Z396⟩,(R Z1205 u56 56),Z2160,(R Z3210 u128 128)⟩,⟨Z566,(R u85 Z1482 85),(R u112 Z2411 112),Z3602⟩,⟨(R (R Z824 u78 78) u79 79),Z1646,(R u120 Z2678 120),Z3916⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,(R u21 Z1077 21),(R u37 Z1913 37),(R u121 Z2975 121)⟩,⟨(R u65 Z447 65),Z1235,Z2211,Z3322⟩,⟨(R (R Z616 u92 92) u108 108),Z1516,(R u121 Z2516 121),Z3661⟩,⟨Z920,Z1729,(R u37 (R u21 Z2720 21) 37),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z967 91),(R Z1788 u36 36),Z2804⟩,⟨⟨Z184,Z4116,Z184,Z184⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u57 Z3118 57)⟩,⟨Z489,Z1334,Z2325,Z3471⟩,⟨(R u15 Z725 15),Z1557,Z2593,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1008,(R (R (R u100 Z1866 100) u104 104) u108 108),(R u120 Z2886 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4143,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1169 85),(R u121 Z2102 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z521,(R u21 Z1449 21),(R u112 Z2369 112),Z3522⟩,⟨(R u15 Z780 15),Z1608,(R Z2644 u123 123),Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1048 21),(R u101 Z1894 101),(R u121 Z2932 121)⟩,⟨⟨(R Z403 u104 104),Z4166,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1216,(R Z2165 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z587 u44 44) u140 140),Z1500,Z2420,Z3613⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1657 u92 92) u128 128),(R u120 Z2684 120),Z3922⟩⟩,⟨⟨⟨Z155,Z4084,Z155,Z155⟩,(R u21 Z1082 21),(R u101 Z1937 101),(R u121 Z2979 121)⟩,⟨Z462,(R Z1256 u27 27),(R (R Z2220 u108 108) u123 123),Z3328⟩,⟨(R u15 Z622 15),Z1520,Z2548,Z3668⟩,⟨Z924,(R u100 Z1749 100),(R u101 (R u85 Z2746 85) 101),(R Z3944 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R u100 Z1799 100),(R Z2829 u56 56)⟩,⟨⟨Z188,Z4121,Z188,Z188⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u121 Z3137 121)⟩,⟨Z501,(R Z1338 u92 92),Z2339,Z3493⟩,⟨(R u15 Z731 15),(R u15 Z1569 15),Z2610,Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4032,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1015 u28 28) u148 148),(R (R (R u100 Z1870 100) u104 104) u108 108),(R u120 (R Z2908 u104 104) 120)⟩,⟨⟨Z364,Z4148,Z364,Z364⟩,Z1182,Z2117,Z3193⟩,⟨Z542,(R u21 Z1458 21),Z2394,Z3547⟩,⟨Z788,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2649,Z3904⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4068,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨(R u1 Z414 1),Z1220,(R Z2169 u108 108),(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1506,(R (R u112 (R (R Z2482 u104 104) u108 108) 112) u128 128),Z3639⟩,⟨Z897,(R u37 (R u1 Z1672 1) 37),(R u100 Z2689 100),Z3927⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4090,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1103 85),(R Z1957 u104 104),Z3052⟩,⟨Z470,(R u121 (R u91 Z1274 91) 121),(R u37 Z2278 37),Z3359⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1527,Z2560,Z3742⟩,⟨Z929,(R u100 Z1753 100),(R Z2774 u56 56),(R Z3950 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4015,Z35,Z35⟩,(R u91 Z982 91),Z1809,(R u120 Z2839 120)⟩,⟨⟨Z285,Z4126,Z285,Z285⟩,(R Z1154 u151 151),(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨(R Z508 u78 78),(R u91 Z1381 91),Z2349,Z3500⟩,⟨(R u15 Z736 15),Z1583,(R (R Z2618 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1034,(R u37 Z1879 37),(R u57 Z2923 57)⟩,⟨⟨(R Z377 u136 136),Z4153,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1193,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3206 u128 128)⟩,⟨(R u91 Z554 91),(R Z1470 u157 157),(R u15 Z2400 15),Z3561⟩,⟨(R Z803 u48 48),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2670 u36 36) u56 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨(R u65 Z434 65),(R u120 Z1224 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨(R Z612 u92 92),Z1512,(R (R u112 (R (R Z2486 u104 104) u108 108) 112) u128 128),Z3645⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),(R u100 Z2693 100),Z3933⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4094,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨Z474,Z1294,(R u37 Z2290 37),Z3388⟩,⟨Z681,Z1539,(R (R Z2567 u58 58) u178 178),Z3747⟩,⟨(R Z933 u81 81),Z1757,(R u120 Z2791 120),(R Z3955 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3981,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,Z1783,Z2796⟩,⟨⟨Z181,Z4101,Z181,Z181⟩,(R u85 Z1112 85),(R u37 Z1974 37),(R u57 Z3111 57)⟩,⟨Z480,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3418⟩,⟨Z690,(R Z1551 u78 78),Z2590,Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,Z995,(R u100 Z1848 100),Z2850⟩,⟨⟨Z333,Z4132,Z333,Z333⟩,(R u85 Z1166 85),(R u121 Z2093 121),Z3178⟩,⟨Z516,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2361,Z3517⟩,⟨Z777,(R u91 Z1597 91),Z2639,Z3872⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1041 u92 92),(R u101 Z1890 101),(R u57 Z2928 57)⟩,⟨⟨Z400,Z4160,Z400,Z400⟩,(R Z1206 u56 56),Z2161,Z3211⟩,⟨Z567,(R u85 Z1487 85),(R u112 Z2413 112),Z3604⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1654 u92 92) u128 128),(R u120 (R u100 Z2679 100) 120),Z3917⟩⟩,⟨⟨⟨Z146,Z4081,Z146,Z146⟩,(R u21 Z1078 21),(R u37 Z1914 37),(R u121 Z2976 121)⟩,⟨Z455,(R u57 Z1242 57),Z2214,Z3323⟩,⟨(R (R Z617 u92 92) u108 108),Z1517,(R Z2537 u81 81),Z3663⟩,⟨Z921,Z1732,(R u101 (R u85 Z2736 85) 101),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3995,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u100 Z1796 100),Z2806⟩,⟨⟨(R u100 Z185 100),Z4117,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1132 21),(R u101 Z1997 101),(R u57 Z3124 57)⟩,⟨Z495,(R Z1335 u92 92),Z2329,Z3475⟩,⟨(R u15 Z728 15),(R u15 Z1561 15),Z2594,Z3811⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1011 u28 28) u148 148),(R (R u100 Z1867 100) u104 104),(R u120 Z2892 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4145,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1170 85),(R u121 Z2106 121),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u15 Z525 15),(R u21 Z1452 21),Z2372,Z3524⟩,⟨(R u15 Z782 15),Z1609,(R Z2645 u123 123),Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R u121 Z2933 121)⟩,⟨⟨(R Z404 u104 104),Z4167,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u120 Z1217 120),(R Z2166 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1501,Z2425,Z3632⟩,⟨Z883,(R (R Z1658 u92 92) u128 128),(R u120 (R u100 Z2685 100) 120),Z3923⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,(R u21 Z1083 21),(R u101 Z1939 101),(R u121 Z2980 121)⟩,⟨Z463,(R u121 (R u91 Z1265 91) 121),(R (R Z2221 u108 108) u123 123),Z3351⟩,⟨(R u15 Z634 15),Z1521,Z2551,Z3670⟩,⟨Z925,(R u100 Z1750 100),Z2753,(R Z3946 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z979 91),(R u100 Z1800 100),(R Z2830 u56 56)⟩,⟨⟨Z247,Z4122,Z247,Z247⟩,(R u21 Z1142 21),(R Z2009 u104 104),(R u121 Z3138 121)⟩,⟨Z505,Z1339,Z2346,Z3495⟩,⟨(R u15 Z733 15),(R u15 Z1573 15),Z2613,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1016,(R u37 Z1873 37),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨⟨Z370,Z4149,Z370,Z370⟩,Z1187,Z2135,Z3203⟩,⟨(R u91 Z546 91),(R u21 Z1462 21),(R u15 Z2395 15),Z3557⟩,⟨Z789,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2651,Z3905⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4069,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨(R u1 Z420 1),(R u120 Z1221 120),Z2170,(R (R Z3260 u123 123) u128 128)⟩,⟨Z592,Z1507,(R u112 (R (R Z2483 u104 104) u108 108) 112),Z3641⟩,⟨Z898,(R u37 (R u1 Z1677 1) 37),(R u120 (R u100 Z2690 100) 120),Z3929⟩⟩,⟨⟨⟨Z172,Z4091,Z172,Z172⟩,(R u85 Z1104 85),Z1958,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨Z471,(R u121 (R u91 Z1277 91) 121),(R u37 Z2284 37),Z3375⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1530,(R (R Z2562 u58 58) u178 178),Z3743⟩,⟨(R Z930 u81 81),(R u100 Z1754 100),(R Z2776 u56 56),(R Z3951 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z985 u81 81),Z1810,(R u120 Z2840 120)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4127,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1156 85),(R u57 Z2070 57),Z3158⟩,⟨(R Z510 u78 78),(R u91 Z1384 91),(R Z2351 u48 48),Z3501⟩,⟨(R u15 Z741 15),(R u91 Z1584 91),(R (R Z2619 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨Z87,Z4039,Z87,Z87⟩,(R Z1036 u92 92),(R u37 Z1880 37),(R u57 Z2924 57)⟩,⟨⟨(R Z378 u136 136),Z4156,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1194,(R (R Z2142 u58 58) u170 170),(R Z3207 u128 128)⟩,⟨(R u91 Z558 91),(R u85 Z1475 85),(R u15 Z2401 15),Z3598⟩,⟨(R u112 Z821 112),Z1634,(R u120 Z2674 120),Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u37 Z1910 37),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u65 Z441 65),(R u120 Z1226 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨(R Z613 u108 108),Z1513,(R (R u112 (R (R Z2487 u104 104) u108 108) 112) u128 128),Z3647⟩,⟨Z904,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3934⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4097,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R (R (R (R Z3103 u92 92) u108 108) u123 123) u128 128)⟩,⟨Z475,Z1296,(R Z2299 u173 173),Z3390⟩,⟨Z683,Z1541,Z2580,Z3749⟩,⟨(R Z934 u81 81),Z1758,(R u120 Z2792 120),(R Z3956 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z957 u27 27),Z1785,Z2797⟩,⟨⟨(R u100 Z182 100),Z4102,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1128,(R Z1983 u167 167),(R u57 Z3112 57)⟩,⟨Z484,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3445⟩,⟨(R Z692 u142 142),Z1553,Z2591,Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,Z999,(R u100 Z1854 100),Z2851⟩,⟨⟨Z336,Z4141,Z336,Z336⟩,(R u85 Z1167 85),(R u121 Z2096 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z517 15),(R (R u91 Z1393 91) u123 123),(R u112 Z2366 112),Z3519⟩,⟨(R u15 Z778 15),(R Z1603 u79 79),(R Z2641 u123 123),Z3895⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1044 21),(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z401 u104 104),Z4161,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1213,Z2163,Z3225⟩,⟨Z576,(R u85 Z1488 85),(R u112 Z2414 112),Z3609⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1655 u92 92) u128 128),(R u120 Z2680 120),(R Z3918 u78 78)⟩⟩,⟨⟨⟨Z149,Z4082,Z149,Z149⟩,(R u21 Z1080 21),(R Z1931 u166 166),(R u121 Z2977 121)⟩,⟨Z459,(R u57 Z1245 57),(R (R Z2217 u108 108) u123 123),Z3325⟩,⟨(R u15 Z619 15),Z1518,Z2541,Z3665⟩,⟨Z922,(R Z1734 u36 36),(R u101 (R u85 Z2742 85) 101),(R Z3941 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z970 91),(R u100 Z1797 100),Z2823⟩,⟨⟨(R u100 Z186 100),Z4118,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1133 21),(R u101 Z1998 101),Z3129⟩,⟨Z499,(R Z1336 u92 92),Z2335,Z3488⟩,⟨(R u15 Z729 15),Z1562,Z2600,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1013 u28 28) u148 148),(R (R u100 Z1868 100) u108 108),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨⟨Z354,Z4146,Z354,Z354⟩,(R u85 Z1171 85),(R u121 Z2109 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z530 15),(R u21 Z1455 21),(R Z2380 u78 78),Z3525⟩,⟨(R u15 Z783 15),Z1620,(R Z2646 u123 123),Z3901⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4065,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1052 21),(R u101 Z1896 101),(R u121 Z2934 121)⟩,⟨(R Z405 u104 104),(R u120 Z1218 120),(R Z2167 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1503,(R Z2434 u79 79),Z3635⟩,⟨Z894,Z1659,(R u120 Z2686 120),Z3925⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4088,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1085 21),(R u101 Z1940 101),(R u121 Z2981 121)⟩,⟨Z466,(R u121 Z1268 121),(R Z2222 u123 123),Z3352⟩,⟨(R Z643 u5 5),Z1524,Z2553,Z3689⟩,⟨Z927,(R u100 Z1751 100),Z2770,(R Z3947 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4011,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z980 91),(R u100 Z1801 100),(R u120 Z2837 120)⟩,⟨⟨Z262,Z4123,Z262,Z262⟩,(R u21 Z1144 21),(R (R (R Z2032 u36 36) u48 48) u56 56),(R u121 Z3143 121)⟩,⟨(R Z506 u78 78),(R Z1340 u92 92),Z2347,Z3496⟩,⟨(R u15 Z734 15),(R Z1575 u27 27),(R (R Z2615 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1019,(R u37 Z1875 37),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨⟨(R Z375 u136 136),Z4151,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1188,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3204⟩,⟨Z547,(R u21 Z1464 21),(R u15 Z2398 15),Z3559⟩,⟨Z791,(R (R Z1630 u64 64) u160 160),Z2656,Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),Z1905,(R u121 Z2942 121)⟩,⟨(R u1 Z421 1),Z1222,Z2188,(R (R Z3262 u123 123) u128 128)⟩,⟨Z596,Z1510,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3642⟩,⟨Z899,(R u37 (R u1 Z1678 1) 37),(R u120 Z2691 120),Z3930⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4092,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨Z472,Z1288,(R u37 Z2285 37),Z3380⟩,⟨Z677,Z1533,(R (R Z2563 u58 58) u178 178),Z3745⟩,⟨(R Z931 u81 81),Z1755,(R Z2777 u56 56),(R Z3953 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4019,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,Z1811,(R u120 Z2841 120)⟩,⟨⟨(R u15 Z308 15),Z4128,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1157 85),(R u57 Z2074 57),Z3166⟩,⟨(R Z511 u78 78),(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2353 u48 48),Z3503⟩,⟨(R u15 Z743 15),(R u91 Z1586 91),(R (R Z2620 u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R Z1037 u92 92),(R u37 Z1885 37),(R u57 Z2925 57)⟩,⟨⟨(R Z379 u136 136),Z4157,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1196,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3208 u128 128)⟩,⟨(R Z560 u79 79),(R u85 Z1478 85),(R u15 Z2402 15),Z3599⟩,⟨(R u112 Z822 112),Z1635,(R u100 Z2676 100),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1911 37),(R u121 Z2973 121)⟩,⟨(R u65 Z443 65),(R u120 Z1227 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨(R (R Z614 u92 92) u108 108),Z1514,(R u57 Z2490 57),Z3649⟩,⟨Z906,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3935⟩⟩,⟨⟨⟨Z178,Z4098,Z178,Z178⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨Z477,Z1305,(R u101 Z2304 101),Z3412⟩,⟨Z684,Z1544,Z2586,Z3756⟩,⟨Z936,Z1763,(R u120 Z2793 120),(R Z3958 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3987,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z962 u27 27),(R Z1787 u36 36),Z2799⟩,⟨⟨(R u100 Z183 100),Z4114,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u57 Z3117 57)⟩,⟨Z488,Z1331,(R u101 Z2317 101),Z3449⟩,⟨(R Z695 u142 142),(R u15 Z1556 15),Z2592,Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,(R (R (R u100 Z1865 100) u104 104) u108 108),Z2858⟩,⟨⟨Z345,Z4142,Z345,Z345⟩,(R u85 Z1168 85),(R u121 Z2100 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z519 15),Z1447,(R u112 Z2367 112),Z3521⟩,⟨(R u15 Z779 15),Z1606,(R Z2642 u123 123),(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R u101 Z1892 101),(R u121 Z2931 121)⟩,⟨⟨(R Z402 u104 104),Z4165,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u120 Z1215 120),(R Z2164 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z586 u28 28) u140 140),Z1496,(R u112 Z2416 112),Z3610⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1656 u128 128),(R u100 Z2683 100),Z3920⟩⟩,⟨⟨⟨Z152,Z4083,Z152,Z152⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u121 Z2978 121)⟩,⟨Z460,(R u57 Z1254 57),(R (R Z2219 u108 108) u123 123),Z3327⟩,⟨(R u15 Z621 15),Z1519,Z2547,Z3666⟩,⟨Z923,(R Z1735 u36 36),(R u101 (R u85 Z2745 85) 101),(R Z3943 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z971 91),(R u100 Z1798 100),Z2824⟩,⟨⟨(R u100 Z187 100),Z4119,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u121 Z3132 121)⟩,⟨Z500,(R Z1337 u92 92),Z2336,Z3491⟩,⟨(R u15 Z730 15),(R u15 Z1563 15),Z2606,Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4031,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1014 u28 28) u148 148),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z359,Z4147,Z359,Z359⟩,Z1180,Z2112,Z3192⟩,⟨(R u91 Z541 91),(R u21 Z1456 21),Z2382,Z3546⟩,⟨(R u15 Z785 15),(R (R Z1627 u28 28) u160 160),Z2647,Z3903⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4066,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1057 21),(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨(R u1 Z408 1),Z1219,Z2168,(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1504,(R u112 Z2465 112),Z3637⟩,⟨Z896,(R u37 (R u1 Z1666 1) 37),Z2688,Z3926⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4089,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1102 u150 150),(R u101 Z1941 101),(R u121 Z2982 121)⟩,⟨Z469,(R u121 Z1271 121),Z2276,Z3353⟩,⟨Z663,Z1525,Z2557,Z3696⟩,⟨Z928,(R u100 Z1752 100),Z2771,(R Z3948 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4013,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z981,Z1808,(R u120 Z2838 120)⟩,⟨⟨(R Z272 u5 5),Z4125,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1145 21),Z2064,(R u121 Z3144 121)⟩,⟨(R Z507 u78 78),(R u91 Z1379 91),Z2348,Z3498⟩,⟨(R u15 Z735 15),(R u91 Z1580 91),(R (R Z2616 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1027,(R u37 Z1876 37),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨(R Z376 u136 136),Z4152,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1190,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3205 u128 128)⟩,⟨(R u91 Z548 91),(R u21 Z1467 21),Z2399,Z3560⟩,⟨Z794,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2662,Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1064 85),(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨(R Z429 u137 137),(R u120 Z1223 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨Z602,Z1511,(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3644⟩,⟨Z901,(R u101 (R u65 Z1692 65) 101),(R u120 (R u100 Z2692 100) 120),Z3932⟩⟩,⟨⟨⟨Z175,Z4093,Z175,Z175⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R (R (R (R Z3101 u92 92) u108 108) u123 123) u128 128)⟩,⟨Z473,Z1293,(R u37 Z2287 37),Z3385⟩,⟨Z678,Z1537,(R (R Z2565 u58 58) u178 178),Z3746⟩,⟨(R Z932 u81 81),Z1756,(R u120 Z2790 120),(R Z3954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,Z1817,(R u120 Z2842 120)⟩,⟨⟨(R u15 Z317 15),Z4130,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u85 Z1158 85),(R u57 Z2076 57),Z3167⟩,⟨Z512,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u112 Z2356 112),Z3505⟩,⟨(R (R u15 Z745 15) u143 143),Z1588,Z2627,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1039 u92 92),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57)⟩,⟨⟨Z384,Z4158,Z384,Z384⟩,Z1199,Z2148,Z3209⟩,⟨Z565,(R u85 Z1481 85),(R u112 Z2409 112),Z3601⟩,⟨(R u112 Z823 112),Z1640,Z2677,Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u37 Z1912 37),(R u121 Z2974 121)⟩,⟨(R u65 Z446 65),(R u120 Z1228 120),Z2207,Z3321⟩,⟨(R (R Z615 u92 92) u108 108),Z1515,Z2511,Z3651⟩,⟨Z908,Z1712,(R u37 (R u21 Z2719 21) 37),Z3937⟩⟩,⟨⟨⟨Z179,Z4099,Z179,Z179⟩,(R u85 Z1110 85),(R u37 Z1971 37),Z3105⟩,⟨Z478,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3415⟩,⟨Z687,(R Z1547 u78 78),Z2588,Z3765⟩,⟨Z942,Z1765,(R u120 Z2794 120),(R Z3959 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
