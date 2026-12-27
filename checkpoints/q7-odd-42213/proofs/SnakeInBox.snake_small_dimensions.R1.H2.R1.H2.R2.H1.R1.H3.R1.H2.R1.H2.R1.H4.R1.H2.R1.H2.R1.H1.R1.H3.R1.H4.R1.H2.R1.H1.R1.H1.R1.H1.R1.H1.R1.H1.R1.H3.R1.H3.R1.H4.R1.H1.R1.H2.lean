import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2693847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107724912) (lf 57349) (lf 57349)) (lf 7315365933) (lf 5704933395) (lf 141303419248833)) (node (lf 918828891648401540) (lf 483379) (lf 6510321697) (lf 3375413)) (node (lf 14698143899) (lf 4362592315) (lf 1958123) (lf 3375461)) (node (lf 99517145063557) (lf 1044949476048404616) (lf 2007251) (lf 126454038577176))) (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 5839151175) (lf 3416479)) (node (lf 7674566190327676371080) (lf 134702322458773) (lf 1603336999258325028) (lf 3350935)) (node (lf 105014031999119) (lf 106115691389105) (lf 139104396091597) (lf 3285391)) (node (lf 96218610196615) (lf 7315529805) (lf 16980549861) (lf 14228414548))) (node (node (node (lf 9666409167489381498887) (lf 16644866148) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 35737416605737) (lf 1794139) (lf 3522835)) (node (lf 46730922074131) (lf 101716973658265) (lf 131407143297191) (lf 3195211)) (node (lf 106113677910169) (lf 1630403) (lf 132507192058063) (lf 3219847)) (node (lf 97318121824421) (lf 663631) (lf 1007675) (lf 117659019165736))) (node (node (lf 9740061023700435124228) (lf 106114751766697) (lf 16980353243) (lf 3326245)) (node (lf 87421443301511) (lf 12819325083) (lf 15638257833) (lf 3473751)) (node (lf 1859747) (lf 12027736546106338197510) (lf 141303419347121) (lf 10604380176)) (node (lf 876591) (lf 12396716465226540220432) (lf 1153060609606910172) (lf 117660629778496)))) (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 14430134419) (lf 1157563658807279808)) (node (lf 113809185431687) (lf 12550824083) (lf 17248821457) (lf 3506485)) (node (lf 981886983952621714) (lf 516155) (lf 62129722662989) (lf 3506533)) (node (lf 125906229502117) (lf 1679555) (lf 2023635) (lf 138548666662936))) (node (node (node (lf 4630814725) (lf 16644751446) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 1843415) (lf 3547567)) (node (lf 7674638256168252833928) (lf 9002839869819446395028) (lf 9003074085041039229092) (lf 3473729)) (node (lf 855771900802187406) (lf 141300197695649) (lf 139104127590573) (lf 3408241)) (node (lf 783718705347707014) (lf 7315628109) (lf 16443416757) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 138553901154406) (lf 13355786375) (lf 13355786375)) (lf 62126769446957) (lf 1126020867820241050) (lf 3424537)) (node (lf 46732801155093) (lf 136902151184553) (lf 9076843046387410583718) (lf 3342667)) (node (lf 123708011454623) (lf 55531042086981) (lf 1080995317913600174) (lf 3441021)) (node (lf 101716705222821) (lf 647183) (lf 1135045110511911098) (lf 105565196386356))) (node (node (lf 10268778631) (lf 132504104607917) (lf 16980353237) (lf 3408169)) (node (lf 1253401) (lf 35738222026805) (lf 16712016101) (lf 3277149)) (node (lf 29139809902597) (lf 14430036103) (lf 9445818464106941382832) (lf 117657408552976)) (node (lf 1532077) (lf 15101206733) (lf 1007679) (lf 12885778496)))) (node (node (node (node (lf 1335431) (lf 126458065109076) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 51132995510293) (lf 3195139)) (node (lf 113810124955783) (lf 29140480991253) (lf 106993846205060452603936802) (lf 3424567)) (node (lf 87971266199692) (lf 105565935583406) (lf 68726792429645) (lf 3424615)) (node (lf 1368103) (lf 1794255) (lf 2056371) (lf 15033679968))) (node (node (node (lf 13221601413) (lf 15033262176) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 1843413) (lf 3227913)) (node (lf 10134659219) (lf 170428463464486) (lf 9003074085041038983332) (lf 3178821)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 1957999) (lf 3539313)) (node (lf 26940786663461) (lf 15906480325) (lf 16712130745) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 138554572243056) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 53332555767885) (lf 3195163)) (node (lf 117110136283283) (lf 1116994424494424216) (lf 136904835916005) (lf 3391829)) (node (lf 123708011454617) (lf 15369609413) (lf 62129856716849) (lf 3359103)) (node (lf 8560118009301034123428) (lf 1071971074416623758) (lf 1711436586065690716) (lf 125356405981236))) (node (node (lf 11342520453) (lf 132503030800529) (lf 794715) (lf 3162411)) (node (lf 153933305774088) (lf 68723839311925) (lf 136905372803241) (lf 3440993)) (node (lf 55528894341157) (lf 14027382981) (lf 1007667) (lf 10939990040)) (node (lf 1532067) (lf 132505178579089) (lf 141304224751841) (lf 14228676692)))) (node (node (node (node (lf 873787397950718084) (lf 16644735060) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 12544200348022960848916) (lf 3293443)) (node (lf 44533509398537) (lf 1387141674136010772) (lf 55531981545509) (lf 3391803)) (node (lf 120957017686156) (lf 1441187619047702576) (lf 110016824868412175078228012) (lf 3178861)) (node (lf 3154436103) (lf 1053962173398220994) (lf 9224480056518695862450) (lf 11275624488))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 26941189333009) (lf 1843353) (lf 3457297)) (node (lf 14161240211) (lf 170428463464486) (lf 1612349146651181094) (lf 3227975)) (node (lf 1297089473536073744) (lf 581699) (lf 7584210991) (lf 3539315)) (node (lf 1333091880732508196) (lf 15906480269) (lf 2056315) (lf 98967321215016))) (node (node (lf 1122313) (lf 132503030849705) (lf 12839366271999406669900) (lf 3178789)) (node (lf 14295670933) (lf 4094124083) (lf 16175145191) (lf 3539285)) (node (lf 811043) (lf 1630279) (lf 1657386792661942320) (lf 3473791)) (node (lf 8560118009301034107016) (lf 62128917192781) (lf 1711436585126035516) (lf 16644472884))) (node (node (lf 9731940485) (lf 1466419) (lf 745559) (lf 3326251)) (node (lf 155037179535378) (lf 11658900736126696767532) (lf 909419) (lf 3539297)) (node (lf 88255274414894044026257412) (lf 1712325) (lf 1666398938913718322) (lf 116558433779736)) (node (lf 4094042157) (lf 132506252353681) (lf 141304224555201) (lf 15033983072))))) (node (node (node (node (node (lf 155653) (lf 2031683) (lf 155653) (lf 155653)) (lf 11879686309) (lf 5839151123) (lf 1157563659344281824)) (node (lf 1216014783430647814) (lf 417811) (lf 6510223393) (lf 3391797)) (node (lf 14698111123) (lf 4362592303) (lf 2056427) (lf 3391845)) (node (lf 125906229469349) (lf 745549) (lf 2007219) (lf 10201423896))) (node (node (node (lf 1409392645) (lf 14362173526) (lf 1409392645) (lf 1409392645)) (lf 11879702671) (lf 188022327492678) (lf 3449251)) (node (lf 7674638247921714299016) (lf 828761849185206420) (lf 1603340847750348836) (lf 3375425)) (node (lf 7010483411371519295630) (lf 141300197744825) (lf 139104396091565) (lf 3309935)) (node (lf 127005338443943) (lf 5436448781) (lf 16980549845) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 138553766936676) (lf 9597689991) (lf 9597689991)) (lf 26941055115281) (lf 761947) (lf 3277077)) (node (lf 46732801122323) (lf 136901614280873) (lf 9076870068535266394310) (lf 3244363)) (node (lf 123705863954585) (lf 1728707) (lf 132507192058031) (lf 3375485)) (node (lf 101716168335525) (lf 7449747535) (lf 8255135803) (lf 123156577386536))) (node (node (lf 92918464454791) (lf 97318390276241) (lf 139103322218701) (lf 3211559)) (node (lf 118208171532435) (lf 12550824091) (lf 136905372803301) (lf 3490135)) (node (lf 1351717) (lf 14430101703) (lf 9445818464107210014928) (lf 10939924496)) (node (lf 10994736881380318609442) (lf 15101206735) (lf 1139548161054703836) (lf 123158187999296)))) (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 14698569875) (lf 1157561459784024256)) (node (lf 96217938927759) (lf 837768498751226002) (lf 1153045214430625952) (lf 3522869)) (node (lf 10805747853) (lf 516143) (lf 62129722662957) (lf 3539301)) (node (lf 125906229436549) (lf 1794253) (lf 2023603) (lf 12080889908))) (node (node (node (lf 78582687194285503361908741) (lf 138552827412566) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040452263) (lf 16711950551) (lf 3358983)) (node (lf 1204243) (lf 1098977826827436180) (lf 8707908163813707907236) (lf 3506497)) (node (lf 855771900802154638) (lf 869299194036617376) (lf 8855504637150434525356) (lf 3441009)) (node (lf 1035923583082487970) (lf 14027432133) (lf 16712130791) (lf 15302156388))) (node (node (node (lf 10134610055) (lf 2031723) (lf 10134610055) (lf 10134610055)) (lf 35737416572945) (lf 1810525) (lf 3473689)) (node (lf 46732801122309) (lf 136902151184537) (lf 9076870068535266164902) (lf 3178833)) (node (lf 12953329817) (lf 55531042021381) (lf 1076488969238724782) (lf 3473789)) (node (lf 128104984289445) (lf 16040730831) (lf 2072701) (lf 13087703092))) (node (node (lf 11342520455) (lf 132503030833297) (lf 16980353229) (lf 3424553)) (node (lf 18143619751945) (lf 68723839311931) (lf 136904835899561) (lf 3318163)) (node (lf 55528894308389) (lf 15503777927) (lf 9445818463007429755056) (lf 123154966773776)) (node (lf 1433763) (lf 16174948557) (lf 909375) (lf 131954281152576)))) (node (node (node (node (lf 1597575) (lf 14227955796) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 1531274456545771588) (lf 3227907)) (node (lf 113811198828687) (lf 1387141674136125476) (lf 15504023779) (lf 3473719)) (node (lf 120957017735316) (lf 1581121) (lf 68726792429613) (lf 3457383)) (node (lf 3154452519) (lf 1925327) (lf 1859795) (lf 15302115428))) (node (node (node (lf 11074183301) (lf 15772418144) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 16711950549) (lf 3326217)) (node (lf 10403111059) (lf 20804255794) (lf 1892455) (lf 3227973)) (node (lf 53328528744465) (lf 1153027619828400288) (lf 7584211047) (lf 3359091)) (node (lf 22542605918217) (lf 13758931085) (lf 17249018041) (lf 2031651))) (node (node (node (lf 13355901063) (lf 16913465468) (lf 13355901063) (lf 13355901063)) (lf 91882494582086001678942224) (lf 68725987057749) (lf 3277083)) (node (lf 12147957909) (lf 1116998273120665752) (lf 15638257893) (lf 3424597)) (node (lf 123708011454609) (lf 13758931077) (lf 1657386792662171728) (lf 3383707)) (node (lf 8560081976655523119240) (lf 1712209) (lf 1711436586065690684) (lf 12080472116))) (node (node (lf 11342585993) (lf 132504104607889) (lf 6510272591) (lf 3195179)) (node (lf 153933775577096) (lf 68723839311917) (lf 16175145129) (lf 3473761)) (node (lf 55528894275589) (lf 1630405) (lf 811091) (lf 92369177608216)) (node (lf 1053944579064430754) (lf 16175079633) (lf 141304224751809) (lf 14362001475)))) (node (node (node (node (lf 1089541) (lf 138552693194836) (lf 1089541) (lf 1089541)) (lf 4228243471) (lf 1531274456545656852) (lf 3318163)) (node (lf 82209907429036952849072136) (lf 101716973740197) (lf 59930162274341) (lf 3178813)) (node (lf 88521357615247) (lf 1441187619047702560) (lf 139104396091621) (lf 3309933)) (node (lf 6912598055) (lf 1679437) (lf 16980582645) (lf 12080930868))) (node (node (node (lf 2617319431) (lf 126459138850916) (lf 2617319431) (lf 2617319431)) (lf 62125695688745) (lf 16711950489) (lf 3522833)) (node (lf 7748434236364146507923) (lf 106115288703145) (lf 1612345298024710182) (lf 3293511)) (node (lf 10805829777) (lf 680003) (lf 7449927759) (lf 3252619)) (node (lf 1333088032240467976) (lf 8707854109071898083468) (lf 1024123) (lf 105564391079976))) (node (node (lf 22541666164743) (lf 106114751783057) (lf 12839492374438441861196) (lf 3195173)) (node (lf 117110136283269) (lf 8254890043) (lf 132506789404841) (lf 3359063)) (node (lf 1351843) (lf 56630687948871) (lf 1657386792527724592) (lf 3506559)) (node (lf 385069) (lf 53331750395921) (lf 139105067180253) (lf 12885450816))) (node (node (lf 11611021453) (lf 434227) (lf 712783) (lf 3178801)) (node (lf 155037179789339) (lf 11658900734477227950124) (lf 876643) (lf 3228003)) (node (lf 99517413531813) (lf 1908933) (lf 2023669) (lf 117657945423896)) (node (lf 7315267629) (lf 1728595) (lf 141303956250849) (lf 15302418532))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2031811) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 6107586579) (lf 1157563659344281792)) (node (lf 87420906365063) (lf 12550840499) (lf 53332555735073) (lf 3424565)) (node (lf 14698373275) (lf 532543) (lf 1941613) (lf 3424613)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 2056439) (lf 131951596797976))) (node (node (node (lf 2483200005) (lf 15772336214) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 1108003719927611542) (lf 3457285)) (node (lf 7674638256168252850316) (lf 1098979476296319140) (lf 130307497435301) (lf 3408193)) (node (lf 720663361889681550) (lf 141300197744817) (lf 132507057627309) (lf 3342703)) (node (lf 127004935774343) (lf 6241755205) (lf 16980549813) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 15435915366) (lf 10134560903) (lf 10134560903)) (lf 62125695672361) (lf 745555) (lf 3375385)) (node (lf 29138736029701) (lf 136901614280857) (lf 9076870068535266394278) (lf 3260747)) (node (lf 106113677910161) (lf 1859779) (lf 132507191861423) (lf 3391869)) (node (lf 101716705222823) (lf 647239) (lf 16980599003) (lf 11275165736))) (node (node (lf 9731907719) (lf 132503030833321) (lf 15101305037) (lf 3309863)) (node (lf 118208171532423) (lf 16845856923) (lf 16175145189) (lf 3539287)) (node (lf 29140078370853) (lf 15503843527) (lf 9445818464107210014896) (lf 105562780467216)) (node (lf 1433773) (lf 16174948559) (lf 1153060609204256988) (lf 125357211287616)))) (node (node (node (node (lf 1597573) (lf 123159530176596) (lf 1597573) (lf 1597573)) (lf 1062946280693858444) (lf 8043744303020015894674) (lf 3162371)) (node (lf 113810124972175) (lf 1482805) (lf 1859683) (lf 3359031)) (node (lf 14832378005) (lf 106115691405471) (lf 68727060930637) (lf 3359079)) (node (lf 6641602578041397330052) (lf 1925325) (lf 2056419) (lf 14228373588))) (node (node (node (lf 10000375941) (lf 125359358771296) (lf 10000375941) (lf 10000375941)) (lf 12819226767) (lf 2040023) (lf 3383707)) (node (lf 5570207763) (lf 1098979476296204436) (lf 9003056068993060733092) (lf 3522881)) (node (lf 855771350710796430) (lf 1153027620231119024) (lf 9298240007368015970476) (lf 3457393)) (node (lf 1035923583015338118) (lf 15906513101) (lf 16577781975) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 2031851) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 53332555817045) (lf 3490073)) (node (lf 10182981059645083369476) (lf 136901614182553) (lf 9076870067985174806694) (lf 3211601)) (node (lf 12953329809) (lf 11953868503918561476612) (lf 1974385) (lf 3506557)) (node (lf 128105521160357) (lf 16040714439) (lf 68727732019293) (lf 117659824472116))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 9298167940976811344076) (lf 3457321)) (node (lf 1261025489527668744) (lf 68723570860085) (lf 15638241449) (lf 3375457)) (node (lf 55528088969221) (lf 127008023109831) (lf 1007715) (lf 15771762704)) (node (lf 1532079) (lf 14027432081) (lf 210014909087806) (lf 16644571200)))) (node (node (node (node (lf 1335443) (lf 15772319828) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 1531274456545771540) (lf 3252619)) (node (lf 927837190414786694) (lf 1387141674136125460) (lf 1876069) (lf 3506487)) (node (lf 120957017735308) (lf 35738356260913) (lf 110016382146554406048989228) (lf 3506535)) (node (lf 2751782919) (lf 1794243) (lf 1859763) (lf 15436333158))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 2040021) (lf 3211535)) (node (lf 14161207443) (lf 20804157478) (lf 61029808136231) (lf 3260741)) (node (lf 53330676293657) (lf 1597507) (lf 62129856897071) (lf 3391859)) (node (lf 26940786663433) (lf 15906611405) (lf 16712016057) (lf 2031779))) (node (node (lf 13356032135) (lf 106114751783081) (lf 68725987057741) (lf 3211553)) (node (lf 99516071190661) (lf 1531963) (lf 128108608659625) (lf 3473749)) (node (lf 303139) (lf 15369543813) (lf 1657386792662171696) (lf 3408255)) (node (lf 8560118005452542083208) (lf 62128917192783) (lf 1711436586065559612) (lf 15772057652))) (node (node (lf 11342651529) (lf 8855301943827497320616) (lf 794711) (lf 3244331)) (node (lf 1261025489527668744) (lf 68723570810925) (lf 16712016041) (lf 3490145)) (node (lf 88253503491431971867082756) (lf 1712327) (lf 811059) (lf 105563317338136)) (node (lf 1417261) (lf 15101206673) (lf 141304224686305) (lf 14362894422)))) (node (node (node (node (lf 1409359877) (lf 123159664394326) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 9003002017000365523092) (lf 3326211)) (node (lf 82209907429036952849055752) (lf 99517816152213) (lf 1603340847750594628) (lf 3309885)) (node (lf 105014032031895) (lf 1441187619047604256) (lf 132507057823949) (lf 3342701)) (node (lf 6912532487) (lf 5436448837) (lf 16712114405) (lf 12886237248))) (node (node (node (lf 4764803079) (lf 15301697636) (lf 4764803079) (lf 4764803079)) (lf 35737416622097) (lf 2039961) (lf 3358995)) (node (lf 1220629) (lf 106115288703129) (lf 128108608413863) (lf 3342663)) (node (lf 12953329823) (lf 811075) (lf 7449927727) (lf 3449251)) (node (lf 1333091880732508168) (lf 1695823) (lf 8389615707) (lf 13087604776))) (node (node (lf 22541666164741) (lf 132504104607919) (lf 139103322218715) (lf 3227941)) (node (lf 7822230218758660702340) (lf 8254906427) (lf 16712016103) (lf 3408215)) (node (lf 1368227) (lf 56630687883271) (lf 141303419363565) (lf 3539327)) (node (lf 483373) (lf 62128917192721) (lf 1153060609606975724) (lf 13087801408))) (node (node (lf 13758505101) (lf 3959857203) (lf 1843297) (lf 3211569)) (node (lf 10671579283) (lf 1564735) (lf 1007723) (lf 3309923)) (node (lf 95119098552453) (lf 1613961) (lf 2056437) (lf 123155503644696)) (node (lf 4094009381) (lf 5839167571) (lf 141303956250817) (lf 15436636262))))) (node (node (node (node (node (lf 1106053) (lf 16912449603) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 14698602707) (lf 1157563659344150720)) (node (lf 96216999387271) (lf 12148170899) (lf 1585320401323032608) (lf 3473717)) (node (lf 102815008776339) (lf 4362592303) (lf 68727060930661) (lf 3457381)) (node (lf 99517413499013) (lf 1695949) (lf 2023651) (lf 16644243480))) (node (node (node (lf 4630683653) (lf 131955757547606) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 1761493) (lf 3514795)) (node (lf 7674638256168252850312) (lf 1098979476296319124) (lf 9003074085041039229124) (lf 3440961)) (node (lf 855771900802187414) (lf 141300197695665) (lf 139104127590605) (lf 3375473)) (node (lf 127005338427527) (lf 7315497029) (lf 16443547829) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 16644882534) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 14698569883) (lf 3408153)) (node (lf 46730922074117) (lf 106115288604825) (lf 8781695141208057757862) (lf 3293515)) (node (lf 123705863954577) (lf 1613893) (lf 131407143362735) (lf 3416479)) (node (lf 101716168335497) (lf 7449731143) (lf 16980598971) (lf 16644374568))) (node (node (lf 92919001325703) (lf 106114751766673) (lf 16980386013) (lf 3375401)) (node (lf 963853893275631750) (lf 1126004372998078618) (lf 132506789388457) (lf 3178845)) (node (lf 55528357437477) (lf 15503909063) (lf 8892402629997261095088) (lf 13087408144)) (node (lf 1417379) (lf 14027448465) (lf 8255299647) (lf 126456722931776)))) (node (node (node (node (lf 1204359) (lf 125358553464916) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 1744981) (lf 3187075)) (node (lf 96217938911367) (lf 33538661834789) (lf 6913040483) (lf 3408183)) (node (lf 14832279693) (lf 106115691307167) (lf 68727060930605) (lf 3408231)) (node (lf 8412490009117514285188) (lf 1695939) (lf 2056403) (lf 14362591318))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 1761433) (lf 3211529)) (node (lf 10109185075051814354963) (lf 4228276263) (lf 9003074083391570215076) (lf 3547567)) (node (lf 1318945) (lf 1153027620231119008) (lf 9298226494919463764140) (lf 3482023)) (node (lf 1384489) (lf 14832738501) (lf 17249018103) (lf 1335403))) (node (node (node (lf 13355835527) (lf 16644964464) (lf 13355835527) (lf 13355835527)) (lf 62125695639569) (lf 68725718605909) (lf 3522841)) (node (lf 12147925139) (lf 864792845361676440) (lf 132506789404901) (lf 3375445)) (node (lf 15101075617) (lf 11953940561512599404548) (lf 62129856946225) (lf 3539325)) (node (lf 6789194545579406164104) (lf 16040714383) (lf 68726792364093) (lf 123157382692916))) (node (node (lf 9731907717) (lf 132504104607913) (lf 6510305367) (lf 3522857)) (node (lf 153933775577108) (lf 35738221977645) (lf 16712081641) (lf 3408225)) (node (lf 29140078338053) (lf 127008023044231) (lf 1007699) (lf 16644177936)) (node (lf 1925295) (lf 132506252353741) (lf 141304224751857) (lf 138551351017536)))) (node (node (node (node (lf 1597587) (lf 131955623329876) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 1531270608053633044) (lf 3260675)) (node (lf 1187857) (lf 1387137825643986964) (lf 59930162520101) (lf 3522871)) (node (lf 120956615032972) (lf 35738221944865) (lf 110016824881924623630434348) (lf 3539303)) (node (lf 6912548903) (lf 1925339) (lf 1728691) (lf 2031774))) (node (node (node (lf 13221798021) (lf 16644833376) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 2040033) (lf 3440913)) (node (lf 12013756563) (lf 20804255782) (lf 1612349146651181126) (lf 3293509)) (node (lf 53330676293649) (lf 565315) (lf 7584211023) (lf 3424627)) (node (lf 10920688686960707141640) (lf 14832738445) (lf 9445854497302812360888) (lf 16912769148))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 68725718556749) (lf 3326241)) (node (lf 12147925125) (lf 4228358203) (lf 136905372803303) (lf 3490133)) (node (lf 319523) (lf 8412670172895966150788) (lf 13577312605488510795824) (lf 3441023)) (node (lf 8560118009301034123400) (lf 62127843434513) (lf 14020088513050138345532) (lf 131953475846196))) (node (node (lf 1155085) (lf 8855301943827497320592) (lf 794703) (lf 3309867)) (node (lf 6789122479188201341064) (lf 11658630518499585720364) (lf 893035) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 1630345) (lf 679987) (lf 13087473688)) (node (lf 3288703013) (lf 16174948497) (lf 141304224686273) (lf 15033172035)))) (node (node (node (node (lf 2483101701) (lf 125358687682646) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 1761367) (lf 3350935)) (node (lf 6493974569610265067656) (lf 101716973625493) (lf 1603340847750594596) (lf 3326269)) (node (lf 105014032031887) (lf 1441187618913386528) (lf 132507057823917) (lf 3211631)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 16712114357) (lf 1335363))) (node (node (node (lf 4765048839) (lf 15772450916) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 1117015867253227672) (lf 3391763)) (node (lf 29138736029715) (lf 136902151184565) (lf 127008828350631) (lf 3162443)) (node (lf 15100813471) (lf 1614019) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 1333091880732491784) (lf 5436465223) (lf 8389615675) (lf 116559507521576))) (node (node (lf 22541666230281) (lf 132503030849681) (lf 15101305051) (lf 3309861)) (node (lf 87421443301523) (lf 94905178124558541550665754) (lf 136904835915945) (lf 3424599)) (node (lf 1466531) (lf 12027664488512300269574) (lf 141303419363505) (lf 83572547584016)) (node (lf 483375) (lf 12396644407632502292496) (lf 1153060609606975708) (lf 116561118134336))) (node (node (lf 13758472325) (lf 3557187603) (lf 6510321745) (lf 3309873)) (node (lf 12550660251) (lf 4362592315) (lf 1941739) (lf 3342691)) (node (lf 125905692598437) (lf 1908945) (lf 2007267) (lf 125354526933016)) (node (lf 7315234853) (lf 6107603027) (lf 141303956119745) (lf 1597547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192442ac73d0de1 0xa8c2c182ac90af 0x216606b81870547 0x216e06b81810545) (w 0x424095805307a1 0x21760f68221044a 0x1c0a42fc4e10701 0x218e39488618e8e)) (q (w 0x1782432c3b30101 0xa522f0c5e50afa 0x219e13d85e58192 0x1b6a434c2bd054d) (w 0x1d4c34646db8ea6 0xacc436c64510d7 0x21c613d886f81de 0x1d1c3a248738192))) (q (q (w 0x1243bc6ef10eb 0x12c243cc05b00ba 0x252255c4ab0afe 0x165426244b18462) (w 0x14cc2f6487b8b16 0x21fe36d864490fb 0x1d42440c27b0565 0x22163a188838ea6)) (q (w 0x221e07e80cf0221 0x154c2e888750e51 0x1fb416687ba9113 0x167c2d288528f77) (w 0x17cc2f887e29117 0x20e42ff87ee911b 0xc3c0f9488f911a 0x10d43ef4891861a)))) (q (q (q (w 0x10e441b48938fda 0x1df244bc43d112b 0x226644b8787086e 0x20dc3cb81490fd9) (w 0x22763a386a49137 0x1b0244fc2cb0f75 0xb1c3e348a18e82 0x73a3ddc7bb113e)) (q (w 0x15e244fc26102f6 0x1f1a399c62d0e66 0x1a12451c2c1058a 0xda402b48a58e7a) (w 0x1c4c39786e0914f 0x22ae43586809153 0x1bd2456c7470da1 0x22be35586f58dee))) (q (q (w 0xa5a458c89d0d05 0x1e1a459c6210d06 0x1eec3b987750592 0x22d639e86d28f77) (w 0x1b5c3138689052d 0x22e62dd85ec916f 0x228c3dc82cd0fb1 0x22ee3a986a29147)) (q (w 0xc72328c7410ca1 0x17b43a8862d0d46 0x22fe3a98742917b 0xa9a460c86b0d45) (w 0x9840f948c38b16 0x231e182831c918b 0x178a464c26f0665 0x1a3415848cb8772))))) (q (q (q (q (w 0x233e13d8296919b 0x1c34468c7530e4d 0x23562b885ec91a7 0x177246bc51b0bc1) (w 0x1ca246cc5830b22 0x1bac36348db8e8e 0x23760f183850cee 0x237e2d2859b0fb1)) (q (w 0x62470c287054d 0x5ec15148e386d2 0x239e2d285de91cb 0x19e60f1861f0cf1) (w 0x7ca474c5750941 0x80c0f948eb8b8e 0x23be3a3868291db 0x20163da88050031))) (q (q (w 0x1782478c5810bbd 0x1a22479c46b0a42 0x105a47ac6d70dee 0x23de13d88b7916e) (w 0x23e6217843d1051 0x23ee383872f0da9 0x1d4247ec4a1082e 0x1bdc36b48bb9176)) (q (w 0x240616185b691ff 0x752471c34111c5 0x1782481c15b02ba 0x1d4c38649058a0a) (w 0x24262bb8416920f 0x1d42485c67703c5 0x23462f6875191a2 0x243627081a503ad)))) (q (q (q (w 0x1122487c46711cd 0x762081c40b0206 0x15aa205c26102f6 0xada488c52304ca) (w 0x230418d4913860a 0x245e4528748922b 0x175248cc73d0e91 0xc1418d491b922e)) (q (w 0x247e2dd85d4923b 0x1a34490c3050561 0x87c19549238c5a 0x24541584925844e) (w 0x22743a24915860a 0x249e3a38668913b 0x1a8a494c3b10a59 0x1c7a491c8c71246))) (q (q (w 0x1c7e29f83851142 0x1a4236fc73d0dbd 0x184a348c7570e7a 0x1433a88a18e76) (w 0x12b4104852c9257 0x1cf4335492d894e 0x1b0a498c72b125f 0x22861c280051142)) (q (w 0x1122499c73b0d85 0x18b4466493588c2 0x24d60808934919b 0xac249bc527094d) (w 0x9ec15849398aea 0x49417083109277 0x187c30e493d8256 0x8142b089288c3b)))))) (q (q (q (q (q (w 0x60c25481d9095a 0x15cc24e461f8586 0x188436887030826 0x24a636d87428e07) (w 0x1a5449fc6f70dc5 0x238606788e09283 0x6e24a1c85b0032 0x11d43bd494582d6)) (q (w 0x17424a4c367128f 0xc1449d494b8b76 0x21de43b8486929b 0xbc414a88b10635) (w 0x1f94064827b026a 0x1a3449d48b18fa2 0x1f324a7c7430c5a 0x22c24a7c94f06ce))) (q (q (w 0x174428285070952 0x158a458c453129e 0xc724a8c569040a 0x25442974953849a) (w 0x7140d449518ac6 0x22742e94955843e 0x24524abc2f1063e 0x245613d813505e2)) (q (w 0xb0c16487cd0fc2 0x25660c8815d0352 0xad24adc4351015 0x143c2e9495d9282) (w 0x258623a895a92bf 0x2582327c6290c9d 0xdd42b1496186ce 0x259609e833292c7)))) (q (q (q (w 0x259e1308891065d 0x202a4b4c13d12ca 0x87c0d4496b86ce 0x259e09e896692db) (w 0x259c3e48135118d 0x1d1431086a50f16 0x1f5a3eac2350faa 0x1744282850712c6)) (q (w 0x1f562dd84530faa 0x141428385650fad 0x11d4182894e92c7 0x17443c589650f92) (w 0x6440ae87d512c6 0x167c22984c1097a 0xd9c4ac478b8b76 0x68c02a878b08ea))) (q (q (w 0x1bbc1e984868f17 0x1d143eb86210ad2 0xc143eac5d11162 0x258c2dd813508ea) (w 0xb240e181c50f92 0x16ac3c585b70586 0x12fc26084bd0322 0x14143ea478b88a6)) (q (w 0x12a409a8475060a 0xb240e181c50f92 0x1f442dd859d0b6e 0x130425e81910b56) (w 0x1e2e3c58453097e 0x1d223e4c59f1201 0x174420d87d5916a 0x12a42568505068e))))) (q (q (q (q (w 0x18b434682b49163 0x24060c88743116b 0x141428385650fd5 0x22c43f289010ba2) (w 0x13040c885bb122a 0x12f40648453097e 0x15bc20a490184f6 0x189c3a486d70baa)) (q (w 0x253e34286890c46 0xb243e489010f15 0x16ac2db81c50386 0x15dc15a4901897a) (w 0x1a34369841512c7 0x1d0c3a4862d0c46 0x4f419749678192 0xd9c4ac87e10f1e))) (q (q (w 0x18b434682b105fa 0x15424d82970d02 0x106c0c8827b0346 0x114c064841507fa) (w 0x20fc164896892b3 0x124b4c7e50f26 0x1b3a4b7c6150c26 0x9ec4b48959116a)) (q (w 0x259c2e8891502ba 0x16742dd84530322 0x16ac3e4878b1202 0x1674458478b897a) (w 0x188c36984149203 0x175414a87490aee 0x16742534915929e 0x5744b6856492b3)))) (q (q (q (w 0x11d440f496980aa 0x141428381630956 0x1d2434485d1052e 0x1b4c36b86230c4e) (w 0x1b4e2dd8453082a 0x14142838959103d 0x5ac480881e92db 0x1a1414b890182c6)) (q (w 0x25b42e887490c46 0x16ec22986d307fa 0x14141a38969104e 0x1d2436b85d10836) (w 0x1a1434486230c4e 0xd9c13d8901052e 0x11d425f84c1097a 0x1b42313c4530b76))) (q (q (w 0x15dc20a4685924e 0x89c10f83308da7 0x3243c586268daf 0x1f02313c9611292) (w 0x1e2c23a862706ce 0x14ba313c94912c2 0x14be2b28569075a 0x1f32480c0ff024d)) (q (w 0x25a61b3892788ea 0x25b441349718b3e 0xd9c1b9847512e7 0x7bc10f852f097e) (w 0x25843c581a903ca 0x172c02a815d1292 0x1f024bac4bd0982 0x4d423a830512a6))))))) (q (q (q (q (q (q (w 0x25de23a87e092a7 0x25dc23a8953104d 0x1d1431086a506ce 0x87c29789750ba2) (w 0xafc0d481e503de 0x1540ae85bb12d2 0x16dc22985cb0982 0x25843c5862712e2)) (q (w 0x14be25e85ab1292 0x3ca4bac5710569 0x11d43c7497980be 0x2d405c812d12f7) (w 0x641c585c90b32 0x15a414d818b0a5a 0xdcc1ba84a7095a 0x87c1b385cb0682))) (q (q (w 0x7b40f78229044e 0x14bc4b481a903ca 0x1e2c31389710b6e 0x1540ae85ab12c2) (w 0x252425f84c1097a 0x3241788914816b 0xf4c2828566825b 0x1bb43a184870ba2)) (q (w 0xe9c2e841ef88a6 0x7bc11a831c8537 0x2f420d41ef8d46 0x14be42a866a8717) (w 0x1a5a313c6290cdd 0xa1c00c466b8c52 0x7ca337c2a710b6 0x3fc08a46978346)))) (q (q (q (w 0x215606488ce8f17 0x78a314c6290d15 0x14142e848cf9256 0x15c44a782949257) (w 0x4b417880c9129f 0x258633a81e2825b 0x25a62e887d50829 0x1d0c20a856f0ba1)) (q (w 0x15dc4b449718d9e 0x1b0c1c2497d8ae2 0x19be161866e8d87 0x1cb24bfc89d0bb1) (w 0x156c379872d8e5e 0x16441554981890e 0x191a4c2c8e71307 0x25124c3c6830e8e))) (q (q (w 0x32414b4945849a 0x17cc16485b69313 0x2dc145498b8b36 0xa2e353831c816f) (w 0x3ca4c6c5290951 0x191a436c2b710da 0x264620b898f915a 0x1836307860d0009)) (q (w 0x1052307c2c31285 0x250e32386210da2 0xa924c9c3730959 0x1a024cac2b504f2) (w 0x1cbc33649978db6 0x108a4ccc64b0cdb 0x21fe1fe80ef10fe 0x266e1b384751055))))) (q (q (q (q (w 0x17424aec95d0845 0x16ec283896792ce 0x4b43f085fd104e 0x114c0c887cd103e) (w 0x267623a859d0b3e 0x10544cfc98f01dd 0xdcc4b989669343 0x4b43f085fd0b76)) (q (w 0x114c25f84bd0322 0x25241b380b508ea 0x248443581ee92cf 0x1f8423e8609060a) (w 0x26820f7c7e1026a 0x268e09a84530aee 0x1f844d185bb03dd 0x25c44be88b483df))) (q (q (w 0x17f4413837312da 0x130425e819103de 0x2d423a8453097e 0x7be4a483671336) (w 0x19be0ae866f0351 0x25b6099824b1245 0x24944d1c13d0f1d 0x28c3b4896d0fc2)) (q (w 0x9e41438019005e 0x6440ae82a70546 0x247a4b6c21f0452 0x1a9431089a58e8a) (w 0xddc4b649a7923a 0x25b602a834106ea 0x25cc1ff83470825 0x14141d08567070a)))) (q (q (q (w 0x25ce1e988230fe6 0xf244b989750ba1 0x1a343788041090e 0x192431686230c56) (w 0x21e400280f30c8a 0x185430d86130d8e 0xbac0f186750cee 0x1b443a289a505e6)) (q (w 0x208c3d187f308a6 0x21e40794041826a 0x78c33a86150c26 0x1a9448e82f305d6) (w 0x4d402086210c8e 0x1f044b682bf0fc2 0x19bc107821f0346 0x7bc05e80c1018e))) (q (q (w 0x1e8c41189670f9a 0xd044ce84750fe6 0x12f402a819106b2 0xd9c4a484bf0982) (w 0x25da020c99b016a 0x2d602085f306ce 0x4d40f7c30510e5 0x12fe39e86488793)) (q (w 0xc7407786138d4e 0x18b434682b68c2b 0x254c311c6a30c37 0x11d4413860f060a) (w 0x17bc05a83c9124e 0x1540c8815d0682 0x25241b380410b36 0x183e0ae8954816b)))))) (q (q (q (q (q (w 0x18ae34681911225 0x7bc4a982c30f99 0x15a409a8475104e 0x18ac31686a30c1e) (w 0x16dc4a484c100aa 0x1042cd80b506ea 0x7be1b384bd0b56 0x11d43c7813d0dad)) (q (w 0x25dc0ae898b0352 0xd9c02080b503de 0x10625e80550b56 0x2d607a8987052d) (w 0x25aa0f7c27b0569 0x164079437588ea 0x13064b18422897b 0xdd2315c5770845))) (q (q (w 0x292020c4350082 0x15c42ea437580f6 0x18843418745052a 0x18b645784868c43) (w 0x10f40204649863a 0x1a343a986668083 0x15a233ac9450cdf 0x23ec20a46778bde)) (q (w 0x141c2e84683893e 0xb9417185988d1b 0x143c17a85d285cb 0x25611480948da3) (w 0xae443cc9410845 0x22be3a6868c8573 0xc72455c8ab0529 0xec425446238c46)))) (q (q (q (w 0x104a48ec4ad1227 0x15d424f49418faa 0x1a2c3828949852e 0x1d3c3a486af0e7a) (w 0x234646885548d17 0x17742c882030549 0x22c0534953840a 0x258e39e875692ab)) (q (w 0x16ac26884930991 0x246648c870492cf 0x3b24b5c56d0ba1 0x22fc38640ed9286) (w 0x123c28384b90ba6 0xa140c782a48e1b 0x53c19948bf83d2 0x25b61e685489287))) (q (q (w 0x14ee29d853d11b9 0x1caa4b9c5730975 0x12e438885550e7a 0x1c324c5c50712eb) (w 0x262a386c5bb0a66 0x15524c5c48f0a66 0x1c5425d499b90c6 0x1b8e37185750dee)) (q (w 0x15524cec533096d 0x1b8c15c49a58a66 0x1f542eb42b98846 0x10661a485110832) (w 0x1272371c73d0e09 0x258c388470591f6 0xccc13488908fab 0x1cbc38948fb865e))))) (q (q (q (q (w 0x258e28385d28e27 0x2242383c72f0e0d 0x26a6197833304ce 0x108a4d5c591054d) (w 0x119c2ef497392e6 0x26be07f82e6935b 0x26c611380510351 0x243a4d9c51b0bb9)) (q (w 0x88447649b58bf2 0x12602484c891db 0xa9c156828511d9 0x165415242ad8666) (w 0x165415449b78afe 0x187400249b98afe 0x26ee17e832e8c3b 0x29a4dec7290aa5))) (q (q (w 0x62c15449bf810a 0x123c25c49c18b4e 0x1d1446d85549387 0x1ab635786ac8e8b) (w 0x177246dc02f0231 0xf424e2c5050b72 0x1cf438849c7811a 0x272624984c28e23)) (q (w 0xd3c1c289330d65 0x272e13483329267 0x1772257c58d095d 0xa9c156859109fe) (w 0x81c0c742ad865e 0xf3c25849cd805e 0xc601888648963 0x26c204ac04d0129)))) (q (q (q (w 0x56c4e6486582ba 0x6ae0ae81aa9363 0x152a2e4c5030b91 0xd0c206454b8a02) (w 0xd5e19f83568687 0x6b20d4c15d0351 0x14042a441ad82ba 0x14ae27f852a881b)) (q (w 0x63a27fc4ff0a59 0x56c0c6418f82b6 0x2de17180b6831b 0x25b2171c15b11d9) (w 0x34c43445018a02 0x146627b85188a5b 0x145228bc4f70a2d 0x55c0cf451589ee))) (q (q (w 0x67e19b834e82af 0xd821a7c33906bd 0x5540ba435f8672 0xd3619b834c82eb) (w 0x12421b0c4f90a7d 0x5540bb449189f6 0x5560aa817882ef 0x102a0bcc06b1219)) (q (w 0x16844c6440b8576 0x7c60f888be8a7f 0x10622a4c1451351 0x13e429d441988ae) (w 0x88e111885c8a77 0x1230fc59f0c3d 0x184400246198c32 0x1630b80048c23)))))))) (q (q (q (q (q (q (q (w 0x2ba015c6250055 0x18fc05746178c7a 0x2be32080ae8c4b 0x78a31ec67103c5) (w 0x1a6416f41e38ce6 0x18fe35f838485bf 0xe12320c6c10709 0x1b1c1c246718d8a)) (q (w 0xe1636483848ce7 0x124234cc6fb0921 0x1bf424846bf8dfe 0x1b0639a85788923) (w 0x15e2362c7370af1 0x1d4c30b45798e72 0x18963a386248c2f 0x1b0216fc74705bd))) (q (q (w 0x1cbc31c46c18e8e 0xae397802a8c73 0x1932362c73d0d89 0x1abc31d464d8dee) (w 0x2be35780ae8c77 0x18fa31ec73f0c79 0x1d0432d463f8e7e 0x18463a086108cb7)) (q (w 0x19020f1c74103c5 0x1cec31846418e82 0x197639d865c8c63 0x1ae2357c73b0d65) (w 0x1cec34c46b38e76 0x1ad639086b48d33 0x19c2002c7210009 0x1bac35b46718e42)))) (q (q (q (w 0x1ae637586ba8d6f 0x19ca30cc6eb0c31 0x1a8433046738dd6 0x18ce35086328cc3) (w 0x195a34fc6a10d3d 0xe3c00c46578d42 0xcfe19f8018871f 0x62350c7ff0031)) (q (w 0xd0400c4335866a 0xd161a280188683 0x621c4c3890031 0x1ef400c4395872a) (w 0x1b1e3fd80188d77 0x62364c7f10031 0x202400c46eb8fba 0x1bee40080188def))) (q (q (w 0x6237ec7f50031 0x1ddc00c46ff8ffa 0x1cbe3fc80188e43 0x6239ac7cb0031) (w 0x5c1cc40198ece 0x360068398802f 0x2da009c0130731 0x1ebc35040b782be)) (q (w 0xcd63cf83348733 0x1afa1a2c1610689 0x56424846a182b2 0x5660ac86988923) (w 0x1b1a34cc7990d75 0x1e8436446bb8f56 0x1b1e3ce86ea8d7f 0x1bea364c7b70ded))))) (q (q (q (q (w 0x1e9437e46eb8f62 0x1bee3d686fe8def 0x1cba37ec7710e41 0x1e6c39a46ff8f52) (w 0x663b180188e43 0x88a397c5a512a5 0x13ac30f4223801e 0x1cd60b589488c3f)) (q (w 0x1cde0b588e90525 0x1ce613f827d119d 0x1cde47788610e6d 0x3400980171009) (w 0x19ac159473b909a 0x60c14382a88e7b 0x7ec1d388dc8e7f 0x1d0624f84a109ee))) (q (q (w 0x127a3a3c9310ab5 0x15b434387538e0e 0x1dde13c82b28ecf 0xa143cec0330549) (w 0x8840f981f183e2 0xab4199832f0e5e 0x1eae358834c855b 0x127c24e863f02da)) (q (w 0x16f4229845507aa 0x258c2ec855b0ada 0x1aa443088750e5a 0x934283831f0d4a) (w 0x1d3c35688c68f7b 0x127a3e5c5bb0ba2 0x1f76430887512d6 0x4d412685070f95)))) (q (q (q (w 0x10041ff88a08f97 0x1fd64c7841a8fe3 0xa941da82090a55 0x16142c585dd0bbe) (w 0x133443284248ff3 0x14c42ee858d0b1e 0x13362ad85590a0a 0x23bc45689090529)) (q (w 0x177c10288ea8ff7 0x253c48a47fd8bc2 0xab62d282ac8fff 0xa9c0198209031d) (w 0x17842ef8591054a 0xa140f882a69003 0x99c12d81f283e3 0x217617e832a9013))) (q (q (w 0x29c116807b03e5 0x21960d781f10152 0x21a62ba82810e81 0x22860428065013d) (w 0x123c29981970971 0xf541ec8384917f 0x125c2f386c091d3 0x2b4241855b0ab2)) (q (w 0xacc184890b0c32 0x6540c982ab04f2 0x6f40b1816702da 0x2b605e80eb037e) (w 0xaac29585910bc5 0x4644d8807b00fa 0x14242a945e78b4a 0x3c40da82b691d7)))))) (q (q (q (q (q (w 0x23b60cb89c2836b 0x26ba484c3af06ad 0x24562e3890d850a 0x233a498c3311012) (w 0x27142f649498502 0x17ac2ac494f8aa6 0x18f434d82fa92a7 0x25ae3f8841485f7)) (q (w 0xf5624283d507b2 0x121602e805b01d6 0x5b40ca80c1119d 0x6fc0de80f102ce) (w 0xe14226841492db 0x142429b86790fe2 0x12142ad85590a16 0x1216075805b00ba))) (q (q (w 0x3f414385c505cd 0x22c402873b03e6 0x1f403d8085011a 0x1ed405480a700f2) (w 0xf4c4a9498d909a 0xbf44b68059131a 0x1ecc184830b025e 0x1dbc3cb88031096)) (q (w 0x126c20b49a98266 0xf544b7855b0802 0x59c0b6819512c2 0x2b424281bf037a) (w 0x191c32288ad10d6 0xc2418585a51352 0x2b6401884b0f66 0xf562e284071269)))) (q (q (q (w 0x12161f383ed0e75 0x1cc249ac059131a 0xc2c056896d0c9e 0x200c42587b30612) (w 0x102407180ba815b 0x102606780fd050e 0x1bc4b6c0651009 0x254c4c6c3d3131a)) (q (w 0x2b4497872b0812 0x1e5c3b783d5126a 0x4cc09782fd1082 0x20243b740ad864e) (w 0xcac4d4c7b5109a 0x4bc09980ad03e2 0x2b617e85a5035e 0x20224e2c64f01e5))) (q (q (w 0x26324e6c32703e2 0x1e5c17e898d8812 0x254e3988952939f 0x271449ac3d51269) (w 0x1e5c17e89cf12a6 0xc9c0f889a8939f 0x16940d78097139e 0xf744e28952812f)) (q (w 0x51404b495380be 0x2b43cb89530ede 0x1ddc15540979032 0x14624e8c0bd015b) (w 0x25b228cc6730e36 0xc8c448886510b2 0x21344e683d3131a 0x10240d785a50f6a))))) (q (q (q (q (w 0x58c4e880f08647 0x193c33585a5037e 0x64c0fa88ce90cb 0xadc44882810506) (w 0x17402d89350566 0x212c3d987b5025e 0x21964328803109a 0x4cc3b787970cd6)) (q (w 0x6543f88412919f 0x6fc0de816d0936 0x16c075896a926b 0x14dc240893500ba) (w 0x1cc42ad85590a12 0x4bc19188cf0db2 0x1e5c401884b0f66 0x4cc3b7884d139a))) (q (q (w 0x21040d785a50f6a 0x233e14082b28647 0x14e41c289358cf2 0x156428585090a6e) (w 0x1cac23884830ab6 0xc8c333892f10d6 0x1ecc42588031082 0x25ae06080ee8647)) (q (w 0x25b602e805b0c39 0xe124b5c96b01e6 0x23a4243845108ee 0xe124e8c96b131b) (w 0x156c2ac85090a6e 0x23a4379872d13a7 0x24d24e8c96b13a2 0x6fc0de81670326)))) (q (q (q (w 0x275614182b2926b 0x24d64ea896d1269 0x21ac378898d0cda 0x2744322864b097e) (w 0x200c42086f188e2 0x206419187b31096 0x104a04bc829012e 0x112c4824323889a)) (q (w 0x19ac313886492db 0x2196099876f0f2e 0x211c2d683670999 0xbf40d7894f0a66) (w 0x2194241875d0e62 0xbf444882670b4a 0x4cc3b787971262 0x13363da884d025e))) (q (q (w 0x17741dac3b50a55 0x96c2e387fd10cb 0x5144e789a904ce 0x15344a987970ede) (w 0x133442687b50b4a 0x212c3d984cd0de2 0xaca266c8411006 0x133441446f18aee)) (q (w 0x274204bc819012e 0xc7423886a7097e 0x200c42587b3060a 0x13363f681351082) (w 0x1332498c4711319 0x274a04bc819012e 0x133649a847111d2 0x1d92002c0050c85))))))) (q (q (q (q (q (q (w 0x109c41446438276 0x123c4ce4097812e 0x253e2b882b08ecb 0xad2434c1b110d1) (w 0x6544a44953832a 0x6d415b82b3018e 0x1bc05441b593aa 0x1944df494980f2)) (q (w 0x26761f380a8931b 0x1be03c806f001a 0x35c037846b0bcd 0x179e03d809e80df) (w 0x1d824e7c3d9090d 0x29a3b0c14d027a 0x20140328085090a 0xf54204884d00de))) (q (q (w 0x15340d78797028a 0x1fb4127876f046a 0x220c322406f849a 0x25c0378828890b) (w 0x91411d81b480df 0x6d6283849c812f 0x258a4e8c453090d 0x1a6c17b49d38b76)) (q (w 0x276616d863d13af 0x276e28384530fb9 0x193c498c96b1261 0x13f44ec49dd8dea) (w 0x17424ecc5d90ba2 0x16fc2ea49df89fa 0x154c2f5809693c3 0x193c33588031096)))) (q (q (q (w 0x27643a5872d0e9e 0x141c122823b0f66 0x214c4208453049a 0x201204bc28d00de) (w 0x25a4f1c949131a 0x1dbc11a89e307a6 0x1e5c204812f049e 0x10244f140979052)) (q (w 0x121c1e9814d0f2e 0x1fb4127876f046a 0x27964298453049a 0x2794377887513b1) (w 0x1ecc1468453012e 0x214c42085071052 0x91411d824d00de 0x27962138818812f))) (q (q (w 0x252a04bc829012e 0x120c2ad494b8a0e 0x141c4a5874b0e5a 0x276c323896a8907) (w 0x212c2de88e90f66 0x59c17b49db9006 0xb6c146831313b6 0x16f4474869f0bb2)) (q (w 0x120c4c0884b0ba2 0xa8a16dc8030a0e 0x1f2c3f6469f85a6 0x24c216dc85305b6) (w 0x1bd4401884b0f66 0xb6c3a7874d0c9e 0x201216dc8530906 0x2792241c0e301ca))))) (q (q (q (q (w 0x1bc420882905b6 0x114c4f24097812e 0x20a4429809705b7 0x8542f6406f80de) (w 0x16c07940978426 0x18fc38c85168f97 0x58c0dd498189ee 0x8444a7809693b7)) (q (w 0x9c25149e78426 0xf8431f86ca93d3 0x145e0fd851687c3 0x1b2e1098211056d) (w 0x17624efc4f713bd 0xd2438149eb83f2 0xbac4f049ed8a22 0x1600280cc93c3))) (q (q (w 0x33610a82111385 0x27be02e80c701e9 0x128a4f4c16d13d1 0x22424f8c3a50752) (w 0x19e438e49f38a46 0x12724fac4f70a2e 0x16944c249f78752 0x27e61b384c2930b)) (q (w 0x1cca4fdc3010635 0xcfa2e6c5cd092e 0x148c0c749fd806e 0x280605e82aa93ff) (w 0x1aea012c0250375 0x280e00680170026 0x6fa4f5c1fb13d5 0x3ba502c16d00ba)))) (q (q (q (w 0x26640df4a078c9a 0xd5a505c0f51413 0x283e1c08a0d8766 0x27f2508c13d0211) (w 0xe8438149fd82b6 0xb5c1594703873a 0x284e2e085ec85af 0x1d8c0f988911229)) (q (w 0x9a4139825d0eda 0x1db600b83408ec7 0x2456339871b0a29 0x15aa392c72506c1) (w 0x15aa50ac5d10a0a 0x27ea4f9c33113e6 0x90448549fb85d6 0x4c37b4a17846e))) (q (q (w 0x28664128017001a 0x102450dc13b13c5 0x278444e89fa943b 0x1744f4802a913b) (w 0x25bc1ce83a302da 0x1bd44ea87cb090e 0x1d34335864f0dc6 0x17443a787490e96)) (q (w 0x9044b088dd0a22 0x14441c2402b846e 0x21d449785d1126a 0x1a8c35286a710d6) (w 0x11dc238802b063a 0xae44e83050b76 0xe8e25f86a70635 0x1cea309c61301e9)))))) (q (q (q (q (q (w 0x178a44ec46b08c2 0xfdc50e49e98b8e 0x8d4125876f143f 0x12fc353831d1443) (w 0x1ecc228838512d6 0xe12511c8031096 0x1bd44b584870e06 0x1a9435386ab097e)) (q (w 0x20645118a21063a 0x11dc2388797084e 0xc14401884b0f66 0x1bc42788410fda) (w 0x15b42eb4a219052 0x7ec0fb81f9093e 0x19e22ebc87510c2 0x24d428983090616))) (q (q (w 0x21d4435866d0ba2 0x16ec32386450c96 0x174448c849c9447 0x9cc50f4919873a) (w 0x2896427805f0ede 0x206250fca1f109d 0x1444213838512d6 0x1bbc32788750ba2)) (q (w 0x200c42587b30df2 0x242c18488ce944f 0x288c43585d70d96 0x19cc07986470c8a) (w 0x200c42587b3070a 0x1dbc1398a1e8baf 0x289c24385d707b6 0x175e16d85bb109e)))) (q (q (q (w 0x20a2467c5111231 0xf941e845d78bae 0x1cec2a2809306c6 0x148c2e385c503e6) (w 0x1ed42f085df0a42 0x271437c4919909a 0xacc0c98868938b 0x21ac33682b7126a)) (q (w 0x191c322864b10c2 0x212c3d9838512d6 0x1bc420948699006 0x191c32288ad10d6) (w 0x2064434834901e6 0x59c5044869884e 0xe1446e896b0486 0x1d8c50e424387c2))) (q (q (w 0xf4c12183db0ede 0x21a4184830b090e 0x1ecc2138819138a 0x11c423b88031096) (w 0x1e5c2fb89190896 0x17ac4764243909e 0x19144358907056e 0xcc23b1c19701e6)) (q (w 0x90a434c273028a 0x11dc2eb88531116 0x90e3cb882908e2 0x9cc1fb814513e5) (w 0x289412145d78bee 0x1bc41488410f2e 0xf1c25d42439442 0x24660cb848f11da))))) (q (q (q (q (w 0x7ca16dc2db10a5 0x171c26484c30456 0x17842ef85230b1a 0x27162a0873a926b) (w 0x27ce1f283eb0e75 0x102413983f713c5 0x4cc3f687970ede 0x213c121812f026a)) (q (w 0x1772037c06f1052 0x114c01542438b8e 0x278e2a184ca8057 0x6ea309c6130639) (w 0x148c2ee4a099332 0x4c4fe4a1d83e6 0x11dc2388672943f 0x11dc23886c29443))) (q (q (w 0x15041b284ca9447 0xc8e1ff8322944b 0x23ca466c8cd0ccd 0xf6c2434a278bde) (w 0x9a412e81f29453 0x57c0ad82a49457 0x28be0a68332945b 0x28c621285930991)) (q (w 0x1db61b183690ed9 0x28ce15589b10221 0x28d6351886b0565 0xbcc287897f063d) (w 0x130c11581a892ff 0x12fc1454a378992 0x1e763ce82a68517 0x155251cc42d00dd)))) (q (q (q (w 0x1cb424f89c30362 0x1c5c4ee87148363 0x277638886a68e2b 0x1bc4ad81350055) (w 0x1f8441187f30f46 0xae51c881f1056 0xa2a51dc2870555 0xe1433b896b046a)) (q (w 0x7cc1de83e50a8a 0x171c2e285231432 0xc1451388e70bc2 0x10d44058451089a) (w 0x1e8c3d288250896 0x17bc09a88230fe6 0x28642a28a1c92d7 0xaac2ed8461050a))) (q (q (w 0x14843d28825130a 0x33c4c686f6943b 0x4ec4a4818f143a 0x15ac33b852307ee) (w 0x8d4125876907ee 0x1e3c2f7859f035e 0x28e43f0806f0056 0x25bc3818a228cef)) (q (w 0x27544f787cb090e 0x1aac43584bf0dea 0xc7435186a50d4e 0x10d440583050cee) (w 0x1fcc3d1806f12d6 0x1f8409a881f1046 0x1332015c02b1472 0x1aa4435892f0e5a))))))))) (q (q (q (q (q (q (q (q (w 0xc1418e86a30d4e 0x1e8c0158827049a 0x4d440f88230fe6 0xc72015ca390fc2) (w 0x93418288bf13ba 0x13bc26e88271042 0x1bc3f081350056 0x1d8a015ca39103e)) (q (w 0x15243b4805f0266 0x16dc2d588210f1e 0x207c3d288250b3e 0x1bc01582bf1472) (w 0x1bc01585fd09de 0x19de2a48768899b 0x17743ce89ff0549 0x1e3a3b1c5850b16))) (q (q (w 0x256a33bc1330cee 0x24c4405492f88a6 0x1d3432786f5086a 0x1e8c49785d10e9e) (w 0x16ec28388230fe6 0x207c266882700de 0xf2c206492f9472 0x221c45086f69263)) (q (w 0xcac448885900f6 0x4cc3c78769139a 0x167c0d7892f025e 0xac15f87a5104a) (w 0x19da450ca3900de 0x24bc33bc7a5104a 0xac15f8a391142 0x1c5445f482580de)))) (q (q (q (w 0x137421a88211016 0x17cc3fc86770b6e 0x133441388251056 0x208c40f802b057e) (w 0x167c51c87a30fe6 0x2804077402b80de 0xd3e01f834e80df 0x14540cf86b70e35)) (q (w 0x1c2447f8412899b 0x18640ce82b48cef 0x91c18f47099216 0xd2c063841a8e2b) (w 0x228617885d2904b 0x2222497c0d3054d 0x1d524b5c5330b76 0x43c05049cd8d82))) (q (q (w 0x141c2dd88d0821f 0x126023804891a3 0x1fe24eec08b0245 0x26e425647638ec6) (w 0x1834358819e93ff 0x176643b85d88d63 0x12a243bc5290bc5 0x16da50ec51f0312)) (q (w 0x1042624a398b56 0x124c25440418986 0x13442498958947b 0x1552520c505147f) (w 0x124c0204a43846a 0x16da020c5ab09a2 0xcca522c5ab09a2 0x6d2523c14d1012))))) (q (q (q (q (w 0x22a425d41b5891e 0x1d463a885529153 0x29260a288090655 0x17b2525c3f30ad5) (w 0x1c1420b4a4d8faa 0x270606b89c0949f 0xc7a528c48f093d 0x10524f5c2f313d6)) (q (w 0x2322222c443088a 0xb841714a538576 0xa52170c333065e 0xc141594a5584f6) (w 0xa54503868894af 0x29662dd86c0940f 0x1c4c25d4a5b8d1e 0x1fd40774a5d8d26))) (q (q (w 0xa9c14389fc8feb 0x9ec52c49fd8546 0x297e09a80ee94b3 0x177a4fec9fd0839) (w 0x23d414a4a618be6 0x17d41fc848a91eb 0x298e1b284c287f3 0x299616081830545)) (q (w 0x1cfa533c5ad13f1 0xb84151473f8b4e 0x29a6252841c85c3 0x1e72487c5f1121d) (w 0x18a43854a6b857e 0xb1616282a694db 0x29be39986810529 0x1a3a538c2bf054d)))) (q (q (q (w 0x28d418d4a738d82 0xb162cf82c494eb 0x122a53bc27b0d81 0x9c40e94a79829e) (w 0x29f6072842494f7 0x154a53fc51b0951 0x29c2431c49d10c6 0x19ac4904a718b3e)) (q (w 0x22441954a818e2e 0x23c62c788f09507 0x122a542c0910255 0x146c1214a8787e6) (w 0x2a2624984ac8487 0x105a4d9c5a11365 0xd9c26548f591ea 0xbcc4af4a8b8b5a))) (q (q (w 0x2a3613d8a5692bf 0x200a547c45f0891 0x16ec4b44a91886e 0x1cb42ab4a938192) (w 0x162c2d882a6952b 0x2a4423a87f68b63 0x2a2548c42d0fe6 0x3c21f8c3f100fa)) (q (w 0xafc2db498f931e 0xf2c2b24a978b3e 0x2a444014a998ad6 0x52c06981129523) (w 0x2a760d281d49537 0x16da54fc5f511ad 0x135c550c59b0bde 0x81e103818c9547)))))) (q (q (q (q (q (w 0x3ba083c10705cd 0x5c35f4aa58192 0x205640a8013001a 0xa92553c2250819) (w 0x2312554c183050a 0x9640eb48c584aa 0x110c1c24aab8346 0xc2c46e4aad8752)) (q (w 0xdc0c64aaf8612 0x2ace2f788d69563 0x7ca4e3c3e7138d 0x32c30e49e993d2) (w 0xfa40094ab58186 0x1ce414a4ab787c6 0x1e8e23a87a28e73 0x184a1d1c3a301dd))) (q (q (w 0x28a309c05f0496 0x2ea051c0a70216 0x534195410b8b02 0x2aee02f80f49573) (w 0x2af6231852b0bb9 0x1e8a55fc4370f65 0x1e8e55f87a7085a 0x1eca3d3c1890a7d)) (q (w 0x124c4fc47a38f46 0x27e634885ec8f67 0x163c2124abf860a 0x2b0e05e88b09583) (w 0x278a562c6dd0845 0x50454149e38346 0x2aa62d38aa89507 0x82c2954ac78576)))) (q (q (q (w 0x1d407b4ac98772 0x273e22889ce9597 0x1072566c4690bbd 0xe7c2ad4acf8b1e) (w 0x8142954ad18752 0x1ffe22987fe95a7 0x15942b583cb0a95 0x4042e485988797)) (q (w 0x1242172c2e5016e 0xcf40ac4491867a 0xcf619e86a082b3 0x90a2b2c5f711e5) (w 0x167c53542438b42 0x1a862cf8a608b93 0x2ab2479c4db1555 0x15ec2d84a6189ee))) (q (q (w 0x278e26d89e28b63 0x88a4f6c45713d9 0x15ec3fc42238722 0x146627b85188ff3) (w 0x1d8a467c39f119d 0x169440047638af6 0x16a62d489fc9003 0x25fa309c1310c25)) (q (w 0x161c265497f8492 0xe7c38144c7898e 0x1f1c039876e8997 0x1f1c03588048e07) (w 0xebc1d9811493fb 0x11342288384875f 0x29ae23388d68767 0x17844c2858f14d1))))) (q (q (q (q (w 0x29a606c84690bbe 0x151450fc017143d 0x7340e483790ad2 0xdc1d8818f0a56) (w 0x82420e82a703e6 0x16442e385c502b6 0x26142f085030b1e 0x168c23480d911ce)) (q (w 0x7265648118806f 0x19ac15a41cd8bc2 0x6e2281c19704f6 0x65c066821d119a) (w 0x22d4333458f91da 0x15e2466c19704f6 0x18641a685bd0802 0x841d3854f0a2e))) (q (q (w 0x1c2c250849f0e82 0x6ec0dc803d0a06 0x18f435b8719119a 0x12ec48c8a911216) (w 0x9ec2c7848f032e 0x1e8c47684f902d6 0x170c20285788a2f 0xd343f88578880b)) (q (w 0x1b0c4c086af0b7e 0x1eaa1a6c7a3074e 0x10142bc860d07fe 0x7ec28b834d0b86) (w 0x128424f83a70a9e 0x246454885030e16 0xf40dc88ed09f2 0x123c0cb84bb0376)))) (q (q (q (w 0xcf4399434d8f46 0x12ee0b98296880b 0x1f8a281c7a30d61 0x163e21b854f88ea) (w 0x464004813f0211 0x264d8818f022e 0x4262e2846111cd 0x1f822e1c4f11541)) (q (w 0x1abe23a860d885a 0x1282358c4030845 0x12e238cc29714da 0x20fc50147419272) (w 0x20fe160892e8f57 0x104a24ec5090939 0x18742818385089e 0xa0c15a48cd8f46))) (q (q (w 0x115c14d84129233 0x552497c875115a 0x11d4414493983ee 0x280e23385e29303) (w 0xfbe1f784650915 0x1462536c8610e69 0x14662a9855903f6 0x1c52550c2f30ba9)) (q (w 0x28d418c47158262 0xd7a51ac30504f6 0x11ec46e4aab8d7a 0xc62556c7a308f2) (w 0x179256ac74f0d5a 0x1e8c29d45e584fa 0x18463d186108a77 0x18723f8c7a30fe1))))))) (q (q (q (q (q (q (w 0x1e8c4b7461d8f46 0x18663d1861892df 0x19e2485c7a31215 0x1e8c4b046798f46) (w 0x18f63d1863c92c3 0x27620f1c7a303c5 0x1e8c46e49d98f46 0x285e3d18a1691bb)) (q (w 0x1217dc7a305f5 0x1e8c4fa40058f46 0x1c263d1870893eb 0x1ce2557c7a3155d) (w 0x1e8c55a47398f46 0x1ece26987b28f47 0x237255ac6191215 0x1f02123c3e1048e))) (q (q (w 0x159a56bc81f02d6 0x4c37f454b8a96 0x2b664198017001a 0x285a56dc61d0709) (w 0x2b7618d831f05fe 0x241c15a85750971 0x24ea570c66b15bf 0x66c29e830b13f2)) (q (w 0x2b8e0b5829693f3 0x16542c584e10989 0x2b9e105811895cb 0x116234bc15d0d2d) (w 0xd8222cc63f0dce 0x13a425446e7842a 0x2bae335888095d3 0xd7a419c4371065)))) (q (q (q (w 0x29f2576c6c30d66 0x65c49d436f86de 0x2bc629d85ec95df 0x2342579c5bb10f9) (w 0x13942534af58a66 0x11d42168a1895ef 0x2bee28788dc95f3 0xe5c1c9838d15f1)) (q (w 0xe364268833109a 0xa4c18482010a2d 0x21ac477827b15de 0x218424f8667120e) (w 0xe4e247816b0cd2 0x241c15b85eb1385 0x17c0de866710d6 0xd642634397832e))) (q (q (w 0x20ce02f81bc8a2f 0x1552426c61d1555 0x2ac42534aab8a0e 0x1440d44af98952) (w 0x14c027893c95fb 0x2bfe229812c809f 0xc724b9c35d12e5 0x19744b04b01826a)) (q (w 0x16f422785d09607 0x2c1e0cb82b0960b 0x2c262bd858b0549 0x2c2e340886b1101) (w 0x1d2c48386e30361 0x6c624787430e92 0x258c2aa831510f9 0x1c4c43a87270eb2))))) (q (q (q (q (w 0x14cc283870f120e 0x142446e43158b76 0xc543b246e38a16 0x1d9656a89628eb3) (w 0x22ee57988bb0631 0x2c360b38241037d 0x1282587c0c101e1 0xe12588c16d0696)) (q (w 0x132c2ad4b1388f6 0x16b43d944cb8a12 0x2c560ca861c8f67 0x156258bc4570ba1) (w 0x25ba1e0c3c10a6e 0x284a2acc961032a 0x154446e8b198612 0x16fc17685d28aa3))) (q (q (w 0x92418c4b1b91ba 0x114446e4b1d85e6 0x19c4374845a963f 0xf14591c3a51643) (w 0xf401d84c0964b 0x2c9e1fa848a8983 0x198a594c1750945 0x242a595c15703c6)) (q (w 0x24ba596c3070602 0x119c2f04b2f87fa 0x15b425c4b318bf2 0x18f434d82f89667) (w 0x28a622a8a288d37 0x12e24b9c19d12e5 0x12a210ec217043a 0x59c4854b358b42)))) (q (q (q (w 0x2cde02d80f082cf 0xd7c01e803f0379 0x18741ae84229673 0x2cf62fa89ac9677) (w 0x27de1a489f70825 0x10fa59fc13100c1 0x1825a0c38107e6 0x174a5a1c3850c66)) (q (w 0xd242094b458a26 0x2d26548884c968f 0x6ea0dfc05f037d 0x27dc5564b4b807e) (w 0x119c54381cc969b 0x13225a7c14f0bf2 0x17d45354b518322 0x2d4e2df85d294d7))) (q (q (w 0x1e4219bc3370a05 0x17b25aac13d029e 0x13945a04b57860a 0x6ec49c81bc96b3) (w 0x140e1d285028377 0x3c41e280211265 0x3fc09140218846 0xe9422280208247)) (q (w 0x861fe8415082e 0x11ec2dd8b2f0709 0x34040493988f2 0x149c2e283e307ea) (w 0x177c24581190416 0x17e42338b310b42 0xa62105c38d029e 0x2cfa5adc2ef02e2)))))) (q (q (q (q (q (w 0xbcc5a24b3f807a 0x2d76140890a968b 0xd7c39986b90921 0x2d861758b5296bf) (w 0x925b1c5f90665 0xf1c2a9401d803a 0x1adc0cf4025877e 0x15e0428056877f)) (q (w 0x116c37486b5033d 0x10e43bf419f874a 0x115c22786c2878f 0x1054281841688b7) (w 0x86e10d80828a07 0xac615882dd0e65 0x2d2a16ec2bd0545 0x2c8235ac423007a))) (q (q (w 0xbc10346b795a2 0xf0422186b6840f 0xa3e14787328d6f 0x1012374c2050655) (w 0xad415981970bd2 0x17a65488932880b 0x133c2534027804e 0x2b460cb835e9267)) (q (w 0x7ca499c4931265 0xe3444841f3871a 0x187e1c6861e9123 0x2542496c38d1259) (w 0xe3447d4951871a 0xb8e1c682e291f7 0xab2006c38d0019 0xe343fe42ad871a)))) (q (q (q (w 0x20261c688088ffb 0x5a009c38d0025 0xe342eb4017871a 0x24d61c689348baf) (w 0x28aa2a4c38d0a91 0xe343b64a2b871a 0x29261c68a488edb 0x291a170c38d05c1)) (q (w 0xe344624a47871a 0x2ade1c68ab6918b 0x2a0a4f4c38d13d1 0xe3450f4a83871a) (w 0xe361c68696943f 0xac234bc2810e65 0x7fc0aa42b18502 0x2d9610085149697))) (q (q (w 0x14b234bc5bf0d2d 0x180447d452d8b4e 0x2da6126855a96cf 0x14aa4ebc63d13ad) (w 0x18640b34b6b95ce 0x5c00986fa82cf 0x4f43214b6d801a 0x2dbe0a78a528c87)) (q (w 0xaaa5b8c5a713fd 0xcaa5b9c4ad0b2a 0x2af25bac891118a 0x23143fe8ac70b8e) (w 0x2d8c52982550e5e 0x15ec461472f8b4a 0x294e01e84229187 0x2af60c184ed16e1))))) (q (q (q (q (w 0x2a224ffc4ed13fd 0xbbc48544d589aa 0x3243e74b6385d2 0x56c1544b718efa) (w 0x3243eb4b7782be 0x3243bf47d78f0a 0x1f429547d18fa2 0x4642f1807b16f3)) (q (w 0xf9c1b2885e96f7 0x9c427981d696fb 0x128e28384a296ff 0x2e062d3818309a9) (w 0x2e0e12c826503e5 0x1ec5c2c0ff03e5 0x2dea5c3c1190226 0xa9c15185910306))) (q (q (w 0xee40404b898b4a 0x5ec59e8b7b0bc6 0x299408c82a30b22 0xb04069885b107e) (w 0x160c4d742c18b4a 0x20fe0c189fe8773 0x12a21d6c3ad0701 0xd2c4b749ff8b2a)) (q (w 0xfcc279856894cb 0x2dee1a58ada967b 0x232a0abc21702ad 0x2e240bd80810b22) (w 0x16941518119054e 0x12c09348cb90b6 0x3fc5ba4b898252 0x2dd44488b8896eb)))) (q (q (q (w 0x2e2e5ba81129713 0x2025c6c32b04c2 0x44419583b704da 0x2e2e5ba88911716) (w 0x1a0a397c5f90e5d 0x2dba341c44b0a0a 0x23140ec4b6f8c02 0x2b1e0c18ac709da)) (q (w 0x19e03380e101ed 0x22425c7c5c703e5 0x31c30e4b9184c2 0x14e42f64b938182) (w 0x22b424789f6972b 0x60c5444b9790c2 0x2e660ff82929513 0x1b9e2f686e70631))) (q (q (w 0x21325cdc0970631 0x7f40bb4025804a 0x2f41058b4e973b 0x2d3e28084c48417) (w 0x28e25cfc5f11359 0x1140734ba189be 0x2e8e15181d50162 0x27b436082811559)) (q (w 0x1d544e182110492 0xc54579853315ea 0x13844278847091e 0xc142dd83fd09e6) (w 0x2e0c4fe81d68423 0x6bc07f80b3174b 0x1cc5bf4ba78f6a 0x44408983b70102)))))))) (q (q (q (q (q (q (q (w 0x2bcc4234ba9974e 0x1f740398b7d0eaa 0x117c1ab80810e76 0x44408983b70896) (w 0x122a5bec507092a 0x14c55b83811212 0x40405980e713fa 0x2ea4427860516fa)) (q (w 0x2e8c0b1817b0542 0x172c24a81af10b6 0x10e409f83050626 0x8a411381289213) (w 0xd6429884c3035a 0x24fc3ae84230bda 0x39c34a866b0166 0x24240c88051056e))) (q (q (w 0x103c21c813f0422 0x16ec20f8a9107fa 0xc142bf857b0f2e 0x37c07088048453) (w 0x5ec1508b8a81c3 0x2dd4173490990b6 0x73c13088c51122 0x2c407389fd00a2)) (q (w 0x10e4484885b0546 0x160c2be87b5035e 0x11f411487ed1136 0x23f20e7c797083e) (w 0xa941538163017a 0xb9e1d783568453 0x39c4fe80530702 0x2e9c0bd8ba90162)))) (q (q (q (w 0x6bc1f9885b1746 0x75a1d7c439027e 0x6bc11a82510e06 0xa9c05e89689213) (w 0x211c5568ae508ae 0xbac17985310a72 0x24243b288d115ea 0x103c1d7884f0a0e)) (q (w 0x125420f8a9107fa 0xebe18287970b76 0x39c14380b1054d 0x10e410883af00a2) (w 0x73e548841f039e 0xebe42d88e51715 0x27f4028889f1711 0xebc42d80b101ce))) (q (q (w 0x1ed40d7841f0872 0x20dc0e787ed1136 0x1cea0e7c79708ea 0x3f45d248e588be) (w 0x2b963da81af01fe 0x7545bec0cf13f9 0x2e8e42d81af0546 0xedc22f80910e75)) (q (w 0x2ec0888113100a 0x24609f85810542 0x201402782e71681 0x24415380cf13fa) (w 0x49c1168311050a 0x4fc0d78ae5024a 0x2ee5d1885b0872 0x131c4f683591589))))) (q (q (q (q (w 0x14c429c884711ba 0x234457a82eb05e6 0x2ec42789090eca 0x107c54883fd081e) (w 0x11ec23c8313092a 0x2ee2dd8797060a 0x2e4c1418a65082d 0xff4247835d0d82)) (q (w 0x244151422d915a 0xa1c06780fd054e 0x68c0d2893d100a 0x1b0c211822d108e) (w 0x1a544f68939127e 0x2ec0c882b70d1e 0x11e423d821110b6 0xff409f84390f0e))) (q (q (w 0xc4c3cb85bb1522 0x11d441b4091860a 0x2460e780910177 0x270a0e7c13d1711) (w 0x211c2998af30faa 0xcac0bc819105fa 0x27f40e78261113e 0x11d441b8b6f109e)) (q (w 0x216c1d780cf100a 0x1e5c3da81af027a 0x105a048c0910fda 0x286a0e7c3fd133e) (w 0x108a108c3f504c6 0x42c153422d9152 0x42e14380cf01fa 0xa8612c81a103ad)))) (q (q (q (w 0x27a2173c3f910a5 0x21412b80a116f2 0x33c40282111436 0x1c0c1fa82e71196) (w 0x216c3c381310ede 0x12543da81af0582 0xb9e09788531116 0x2a1a188c44b106e)) (q (w 0xfe609f88530bea 0x11ec3eac3491641 0x232c05e81cf08f2 0x4fc160878707f2) (w 0xc44225883710a6 0x50e0a182c08623 0x50a160ca910621 0x50e41b885308ce))) (q (q (w 0xfe446580bd1341 0x1e1c233813f05ce 0xff441b82c10286 0x50e3cb847510a6) (w 0x1ed441b814f0e5d 0x4cc3b742c18fda 0xc46053876e85cf 0x50c42984750581)) (q (w 0x13fc25540918122 0x122c1f4837f06f2 0x172c3028797027e 0x24fc01041438626) (w 0x1a3c34a88ad0c9a 0x2f413c8a570583 0x10e43c382a3054a 0x21040c185a71522)))))) (q (q (q (q (q (w 0xdfe0488475106e 0x1ed40d789fd158d 0x60c15180cf10b6 0xdfc3f680911082) (w 0xdfe29481f28123 0x2a72397c53f03e5 0x26dc397489f89c2 0x7540ec821f1552)) (q (w 0x22a612b81d68e5f 0x1cc2465c43d0121 0x19dc25049098d5a 0x60c481872e8cef) (w 0x270c1578af28e5f 0x240e48388830e66 0x1cf24cfc225098d 0x299636c873d8aea))) (q (q (w 0x108c54ec03f1099 0x1c0433586db056e 0x1a3c1594aa98e16 0x10442ba87dd158b) (w 0x31c55484a3093e 0x108a251c3fd0182 0x24fc07780f1167e 0xd2433b4ac78c9a)) (q (w 0x2e4c4b7838508b6 0x2ba33bc0c1018e 0x26ac48740af81f6 0x1552487c59f017a) (w 0x67415c4ae583ee 0x27345094b3f86ba 0xaca2e0c5c10502 0x2356335888311aa)))) (q (q (q (w 0x1df24e6c4370121 0x27344658b6f88ea 0x227e035889e96f3 0x24c41c3835710bd) (w 0xdac2638225154e 0x2e8e03581a502f2 0xdde479837713c5 0xa8c142817b03e5)) (q (w 0x16ac1bb48f3854e 0xaa4347877686ef 0x19dc5c981631272 0x11ec1fe848f167e) (w 0x182233bc0bd08f2 0x19dc4178ba106ee 0x20e42cf80bd11e6 0x157c26346778f52))) (q (q (w 0x1dde0d2817906d6 0x23cc42d80cf0dfe 0x13d42cf8ba106ee 0xfdc4aa43778f52) (w 0x4bc098876b00e6 0x115c556495584b2 0x268417582f313c7 0xff410789550746)) (q (w 0x2b1c34a89d492ab 0x9e42e64ba58c3a 0x23f452782290d9e 0x18c45d2834b082e) (w 0xff422b845b070a 0x9c41fb89be8453 0x268409781310ed6 0x33c37f806b0452))))) (q (q (q (q (w 0x2cfc4aa88f310b6 0x6bc1bb882f091e 0x11ec3c887a90b3e 0x11d41fe830508f2) (w 0x334124890a8453 0x14cc57a86730b82 0x20bc22b848f062a 0x18242838ba112d2)) (q (w 0x16ec33b8229106a 0x20e4416847b08f2 0xff4189830508ea 0x102c5c440cd8b3e) (w 0x216c06786ff00d6 0x1f8c3c88b55075e 0x11d406684f50f52 0x2de44e680911522))) (q (q (w 0x8a622989a0819b 0xe1218ac0fd0251 0x2e4c417868f172e 0x170c01c8ba30566) (w 0x1bfc23d847904f2 0x216c47082a71186 0xff4207882d060a 0x2f427a859f1522)) (q (w 0x2e8c37f437788ea 0x16ac2e1885b11c2 0x13d42cf840f105e 0xd241d48a4e875f) (w 0xebc2478b210b87 0xebe41685cb07fa 0x17b45d184b5105d 0x6442b886ff16fe)))) (q (q (q (w 0x108c42d88e100e6 0x220c3b582b70566 0x1b3c098866b0db6 0xebc20a89a10db2) (w 0x103c182847b08f2 0x13d42cf8a9107fa 0x1a0a1bbc37708ea 0x17743508163017a)) (q (w 0x161458488c3091e 0x1f8c5d085b7105e 0x11d42cf882d111a 0x27345bc80cd06ee) (w 0x33604884f507fa 0x26e41bbc37d0c3d 0x1f242cf8183107e 0x66c25c43af89ea))) (q (q (w 0x143457d45358a6a 0x19de21b8b6e8c3f 0x167c154858b075d 0x6444ca42a98306) (w 0x35c37f806b03aa 0x2f454882c1019e 0x13d42cf867708ea 0xaa421b8183092a)) (q (w 0xaa606680911196 0x11d437f80cf0e7d 0x1cbc0358071086e 0x24427a80cd0552) (w 0x117c23280168123 0xebe38284128553 0xebc47f856d115d 0xc7233bc5070826))))))) (q (q (q (q (q (q (w 0x4c4128855b1212 0x1a8621b87d88d07 0x11d43e747058122 0x263a048c0910e0a) (w 0x23f4382c417003e 0x18c45c98ba50696 0x123c22b845b070a 0x2bc241fc3fd167e)) (q (w 0x144c28888830d2e 0x123c20983af0d9e 0x2e4c5d243af8b76 0xd241a583850c66) (w 0x11e423d883f075e 0xff43c38305167e 0x1cec2a28b3c875f 0x17142908b8303e6))) (q (q (w 0x1ed42ef85e10b8e 0x17d427983f31222 0x222c42984670a27 0xaec3f68a91075e) (w 0x24416181af1146 0x20fe10c85ec8d2f 0x173e17985cf1651 0xd8435181990c35)) (q (w 0x186e18285ed0dce 0x1b7c15b803f0845 0x1b9e3ae87570cd6 0x2e4c55485cf0c36) (w 0x11ec1fe80c1018e 0xd7a2e7c5bb060a 0x1b6c07884230982 0x1b64367866b0c9e)))) (q (q (q (w 0x11ec1fe85cf082e 0x17b410c83608b9f 0x2b1c34a875b056e 0x1c8c2e7834b0822) (w 0x19cc318865d0d66 0x16ec22b845b070a 0xc1423c847b07fa 0x222c28988528823)) (q (w 0x15343c3844b0822 0xb0c15d87ed0d2e 0x2a4404881af1146 0x8642888aac8823) (w 0x17b42e889e11542 0x19ac441874d056e 0xc1436c86cf11fe 0x71426345138b76))) (q (q (w 0x1414211856706b2 0x1a3c34a87dd127e 0xbcc0cc8175056e 0x17b430d853106c2) (w 0x136c2a68305035e 0x2e4c39186e70b76 0xd241c286730cc2 0x144c2098415104a)) (q (w 0x11e423d8a9107fa 0x1e1c15d87ed060a 0xb0c42381af1146 0x119c1fc41998122) (w 0x10440cc8853038b 0xb0c3cb869707e6 0x1a0c3b741998122 0x4fc24583d307ea))))) (q (q (q (q (w 0x1fb42e585070c0a 0x280a1b0c84f0f0e 0xfe6155859116d6 0xfe4554816313e1) (w 0xff405e80c1018e 0x170a208c39b0896 0x4fc208841714ca 0x20dc42083fd1642)) (q (w 0x26f2208c8531116 0x14cc5cb83a9073e 0xd843ea84111642 0x1e5c54883fd0896) (w 0x1fb4182847908f6 0x6bc45187870576 0x210441b8199109e 0x5d21b0c0910586))) (q (q (w 0xe143568661163a 0x20941a4874f0946 0x141c33b868d082a 0xff42dd83af0a26) (w 0x1e1c182847908f6 0xfc24e8aec82eb 0xadc15984230aea 0x1b5433586db0e0e)) (q (w 0xff420986d90d9e 0x60403f83f8875f 0x44c01c80fd100a 0x4fc05e8b930232) (w 0x130407843f988ce 0x1b3c34a864f0db6 0x10545638ba50db2 0xd2c1c2863307f2)))) (q (q (q (w 0x21040d783fd0692 0x1b3c29988d487f3 0xfe420983af0db2 0xd840ba888b10a6) (w 0x11ec23c8199109e 0x2a441fe83050f2e 0x228c3c382bb0fda 0xb0c41b8841035e)) (q (w 0x20120bac4750122 0x211c54483551476 0x116c4b78039167e 0x60c2d383fd08f6) (w 0x1e1c06380c1017a 0x27fa0ccc2c309ce 0x1e5c09f82ab15ce 0x13b41b0c5a70286))) (q (q (w 0x1fb40c180bd0332 0x112c16188370576 0x1dbc3818a7a8333 0x1c45be43f9835e) (w 0xd1c1ac8b590556 0xfe409881cf10fe 0x6bc20f840f09ce 0x10463c381830b4e)) (q (w 0x24c424ec4c7108d 0x2014245819b009e 0x7940fa813f0cf2 0x1e5c1c280cf01ae) (w 0x11ec1b086050286 0x112c3f685cb1522 0x13b40c8844f08ae 0x64413c82810822)))))) (q (q (q (q (q (w 0x66416082b70566 0x1fb40c184951522 0xb0c41b87870576 0xb0c15d87ed060a) (w 0xfe4098806e809f 0xadc159819104f2 0x74a037c64f0cd6 0xc6409882350e06)) (q (w 0x1e5a0ccc1af0636 0xa2c0794361827e 0xfe613c82aa8517 0x2dca056c66b0159) (w 0x1b64208c413068e 0x13b40c185a7015a 0x8440878142815b 0x1dbc3cb83f5010a))) (q (q (w 0x1b64097813100de 0x10544d089fd100a 0x2b405e80cf01ae 0x60c2d381af07fa) (w 0xb0c3c382bb0fda 0x20dc027830509da 0x13e16182bb0fda 0x4d411480bd0159)) (q (w 0x2132037c45307fa 0xfe44f584c10e12 0x1b6c3a680f30846 0x23fc356866b0c9e) (w 0x13b420886d90d9e 0x11cc03782ff0606 0x8a405e80c1018e 0xff4027813508a6)))) (q (q (q (w 0x1e1c15d87ed1522 0x13e0c185a70586 0x74c08c82570061 0x20144fe813f0342) (w 0x12b40f983550f2e 0x165414282870a7e 0x6bc05e84670556 0x13b40c185a70f6a)) (q (w 0x66418b86b68063 0x1b540c886ad0e5a 0x105c0e782b70db2 0x2c841d283fd0582) (w 0x125454f884f08f6 0x13b441b88530306 0xc43c384430896 0x211a037c853106e))) (q (q (w 0x21f421185310a2e 0x15c436d88830bda 0xadc15986cf0322 0x213c1fe82c1082a) (w 0x1bc24a8467153e 0x20dc42987870062 0x13c23a830509da 0xaec16187ed02ea)) (q (w 0x6bc04888a31522 0x13e35087ce8063 0x10dc3e740318062 0xc623a803080df) (w 0x24642981c5106d 0x2242056c46511c9 0x50e2ee832f0a52 0x1b0420b82910941))))) (q (q (q (w 0x23da0bac8ad10c2 0x2cec530419982e6 0x5cc2e6827f08f6 0x23f452786dd0d9e) (w 0x16ec1fe8175082e 0x27f20bac0c9091e 0xd640558b4100e2 0x6bc20f84231676)) (q (w 0x126c45042119006 0x18a443a82918532 0xc5e17886e50dba 0xd2c18b82111625) (w 0x10642278175068e 0x103c3c380c9025a 0xc4178880307fa 0x5d623e88970b76))) (q (q (w 0x2bb2108c47d112d 0x3c4211847b007a 0xc5e1fe86470dba 0x23bc43a82910ff5) (w 0x4b420c844f062e 0xff410887870192 0x5d42dd82f11006 0x5d627988410062)) (w 0x1ce4148c3071735 0x18a414c8b5b02e6 0x1fec35287550db2 0x3f9882e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389877416323669033009156),(4,4624946529149222974768519838998676),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,1333088032240345093),(16,56831393532348857358355310152226381844),(18,7464206541237453797132598775955460),(19,32040223973969267557703701),(21,8412530502476195242009),(24,761166616981053492),(27,1153060608130326709),(32,1121527164602982497),(36,9076843046387410083975),(39,12080382004),(43,59847953106111429574983815),(51,55616823422433217687486599),(55,136901278040116),(72,1117025209410355296),(74,113260906021007),(75,210014908588079),(81,7674638250120938897544),(86,136354543149262),(87,1072141306612205409745814847507),(90,16020111946448387969286152),(91,12081062043),(93,16644833367),(102,68915560935097436474105941),(112,1116980129031184516),(118,27808430166941764950327304),(129,137453719216275),(131,9224227823600260079763),(132,140754468692149),(133,828761847910023315),(135,66800826099900788803485832),(145,7010605009111549657230),(150,4612100396326712680473),(161,42540427933790804372703796065765425311),(170,10773348927599370608644),(171,10847144917140509089798),(172,218259904036963),(179,17614319630945720442027993338986151940),(186,41210956494615538339639423548533678145),(187,10773348923201055662084),(188,1040432680804884615),(198,810742502202318980),(199,1026915284316102788),(204,30528513261094473681764357),(207,37480390189264943884836868),(212,95668787273862),(213,126455515512999),(214,126455515504774),(216,115154353777909426801123369),(218,13134644792563942072388),(221,732948758531360015135107252228),(223,10920688686960572833809),(226,9335169526510872944764),(228,8855504633851362410644),(230,77380587588826833874059412),(231,3210116312179331506196),(241,1769972931565568044),(247,20804182054),(248,9003038031501988372648),(249,102266259734690),(259,98967322140813),(261,139103321989141),(264,1843353),(269,1216014784571498502),(270,1612345298024652847),(273,62871780369240584889786503),(276,37782510914158511813500948),(278,3800470679781909250086),(289,1153060609002873019),(291,152464114477142015958780054190553332850734),(325,2398355979149565435912),(327,124826092322162294972129317),(328,14094753691269427855407),(333,14020088513049064480837),(336,72846340749790159054110855),(337,101167217803412),(340,123709890871443),(342,5192923325110599020957758645354656),(344,15238406774650147659814),(348,3800421137436423733286),(352,770030744659466993303550107668),(354,1121495824964198548),(363,170428396429362),(365,1135043459968409693),(366,869294244891926676),(367,126035017979635242799349786),(368,77378373727310567045292180),(369,105015844151461),(370,623996137740766995190251774107),(371,1116971878934913049),(381,37480611392548597437677612),(392,74961075454363176883257360),(394,855771900802130062),(395,69122005968800584523338127358726184980),(401,1531277205727518788),(410,80273342496835),(411,3689691126247949647876),(414,224307217989731),(415,887298196832829572),(416,896305396087570564),(417,981902380739747986),(418,124804368744580),(422,7261835529744121292993717613133828),(423,1468220762757849127),(427,1026937276964839556),(431,1468229558850871302),(432,16644841633),(439,9076838533990616129671),(442,7674638263316085088398),(443,636377351706831180216216756393),(447,9335119980315284979874),(450,15053020595190753755202),(452,923326993851793540),(453,1531305793096949828),(454,1040433780048076967),(455,932334193106534532),(457,1337625720956297257),(458,986377388634980484),(459,3800484169137562787857),(460,80273342496875),(465,2398355985746635202580),(470,8744801638765108428936),(471,1260136400390260382841094021042159602939478078),(473,123314344747336099095494722),(474,1080994217999442092),(476,1126034609769242783),(479,1824012829767278596),(480,202317723459632),(483,125359425880088),(484,436895897461628953),(485,77380144848956866029813934),(490,139102919516319),(496,277330608654923736974124138512),(503,1153054010859167904),(504,8892253978219376681096),(508,1360489753617170144185781189860499247757164550),(514,124836644814545474852110377),(516,118209647992979),(517,8560158544446727987336),(518,131957436039342),(546,186923084324884),(556,262472305979671137239970709570),(557,119688268305299409180672066),(577,1117010915759415428),(578,3137817),(584,222108194734179),(590,9150657044827889516646),(597,1062977070777794724),(599,9261364533069014925476),(600,131401304367238),(605,11363649242107861958661),(606,153940822065177),(607,3449113),(608,1540401502701559815),(611,1071984270166769830),(613,126044094007425630628061232),(614,33853944789819434383802372),(618,9003051565391419875492),(639,1135039063399170220),(640,131957435981998),(641,6896266878942124250284575321800708),(650,13429734148748914294828),(652,61147003104704680988997221355635703874),(661,1080994217999302828),(662,1031430429688086681),(663,2892073),(666,1612350795918622767),(669,33551491928950896100589612),(676,9445602261633315627153),(677,596758434119235748101247860910),(679,123158187925568),(680,519970234150792705786515481399957096087596),(684,2150098843603384418182525842767876),(690,139104395829441),(700,1945622115810689074),(711,136902083272768),(724,66498779337637093843304582),(728,136905775030420),(736,495449840583950395),(740,1121502422235496581),(747,76473450466210050599018641),(748,37782916796576829731733536),(752,140754468831452),(754,11363577188362718978073),(755,6494033124651959435400),(756,32040223973969267557703684),(774,136902083264576),(775,101716705206406),(776,1769950938648330244),(777,2398355975300804935697),(778,2398355979149565435924),(779,15237379927543069704211),(780,1823994134176776196),(782,1842008532686258180),(783,2535581007852476998544656895000622),(784,15385147558008749203476),(785,292768063861080096),(786,15384953880132746117139),(787,3547433),(788,3547445),(789,188022327394355),(790,1445708812874547232),(796,3481873),(797,3547409),(798,1751958533056086060),(799,14352044320389790793794),(800,14499618272979467206722),(801,88521356869648),(804,29319845686888028522807328),(806,3514649),(807,3547417),(808,3219739),(811,3350817),(813,3219749),(814,3252517),(821,3547447),(822,3481897),(823,2548009),(824,14794766178158820032578),(825,14942340130748496445506),(826,93998151894097376741498918),(828,1842030525603495980),(834,2793769),(837,14056905428455328612372),(838,14020088513050473963612),(840,3137847),(844,756685010740740136),(845,37480611406061045989883948),(847,74960485181075215837495444),(854,3547457),(855,136902083354688),(856,188022327394323),(857,3252551),(858,103374078441400680801665031),(860,3318087),(861,1026900988382969956),(863,954843394345042004),(864,1878068121400131634),(865,14610298737421724516418),(866,1896082519909613618),(867,864771401797632064),(868,1134987379439861884),(869,20804149295),(872,14020088513050473570349),(873,1531274456545517588),(875,1153027619224346784),(877,3383639),(879,3449175),(881,2292182188181463838263381710028846),(884,8744625990132364058784),(885,1080944183911415920),(888,20804427838),(890,3514721),(891,963850593599782998),(893,1035908187637710950),(894,684627416702812184),(895,1008886589873487968),(897,136348636086288),(898,25692699239104075633164293),(899,3481957),(902,4612194981816908087334),(904,3449191),(905,3481959),(906,11806208974138261053457),(908,30528992813381748808515604),(911,2271904730338006202848682145497134),(912,810728206269186100),(914,15053047628335000698926),(918,3481969),(919,76473118411300978417803400),(921,1860053722890649650),(922,107605761626495690282967060),(923,15385039458423552778281),(925,136354073264332),(926,29058949182),(927,8449437547607555735699),(928,13209264933140576059430),(930,1715933587817988144),(931,1337631218984419376),(936,1724940787072729168),(937,1914089222039158820),(940,4612194981816908169281),(944,12953329680),(945,77380587620352028849905832),(946,309521886228262374873621823536),(947,1391679912071176228),(950,8043748802220791185540),(955,77682376285845571971129479),(965,990894733097427084),(974,1098979476296319109),(977,15089819494550180372486),(979,9335097462319832539309),(981,1026940575633997924),(985,130857387729111),(989,101709120864280),(990,20771479608898340437291402634765606944),(996,9445854497302006636713),(997,1261030437799796743),(1000,8412526029114077519893),(1002,20605184120177088693891282883716882498),(1003,8855247886883912065045),(1016,262468981064678267941168398340),(1018,3394583752916427022356),(1020,77380587620358628872487093),(1021,15384967400829514850324),(1022,77380587606836831451463842),(1023,4612122914324513988628),(1024,77380587534779237883355304),(1026,136349240836228),(1028,869296994543485073),(1034,981901280825409620),(1042,12544240884268098854917),(1049,10920688686960707051537),(1055,1720442132025958439),(1066,1387155418031357977),(1067,2892057),(1068,101167217877125),(1069,101167217844357),(1070,869295894964731967),(1071,8523332619641111781512),(1072,3416421),(1073,34156213174253781957345348),(1074,633901773896676373164203942060),(1075,1387155418501259289),(1076,9445818439365110784145),(1077,3383607),(1078,279244069765586952),(1079,279250666835353620),(1080,279252316102795284),(1081,382840056743985177),(1082,3416445),(1083,9335178535359664062637),(1084,170979897262150),(1085,1071984270166614182),(1086,1720442135448969278),(1087,3210116313278843133972),(1088,20804255797),(1089,3383679),(1090,3137917),(1091,815239504155795596),(1092,37783433377478385121067088),(1093,16443154556),(1095,1157562001754161216),(1096,869299742987010207),(1097,12885590080),(1098,16644251744),(1099,1253472),(1100,786456),(1101,136350247157824),(1102,139104865722574),(1103,1040432680335081607),(1104,14020088513050138124341),(1106,3449141),(1107,7932847631706153353351),(1108,70124486727690471911596168),(1109,1400652473018236948),(1110,3416405),(1112,40546159957512829663711936759556907028),(1113,1878030185027371028),(1114,27716370470),(1115,25692699239112873404039188),(1116,210015110414398),(1117,37783101291024319976538160),(1118,4501500985682430394400),(1119,1612350795918647337),(1120,2629943),(1121,135802035544212),(1122,869296994543542434),(1123,175926222913568),(1124,9445818439364708212896),(1126,3791296842547965798877896812522907600360095748),(1127,4612235513113841639501),(1128,4612194985665198800944),(1129,3023207),(1131,1153060609002873052),(1132,140754468831411),(1133,990882638469431429),(1134,262470492037476332793191841836),(1135,16980549684),(1136,134152768102547),(1137,968383332164452484),(1139,1153060609606779061),(1140,123314603042287727034376258),(1141,13577312605488041033805),(1142,1612349146651205673),(1143,3416373),(1144,140754468700371),(1145,73751264213558706180472980),(1146,25692699239116721896177684),(1148,1253462),(1149,77380144655275689210282143),(1150,30528992889958886600376340),(1151,3514709),(1152,855786744276312214),(1153,8376944688194368188018378387767378),(1154,140754468700269),(1155,3383655),(1157,1819512527466643500),(1158,1126004372998103199),(1159,9335174021311656009749),(1161,73753035317191154129739940),(1162,2271899778577775274351287710793772),(1163,3121461),(1164,20804059155),(1165,1391681012522254396),(1166,9003056068993060806820),(1167,208915598639164),(1168,170428664791078),(1169,292761466791313440),(1170,869295894897680544),(1171,117659824562228),(1172,3121495),(1173,1711498158918287452),(1174,623995533130310267332200071364),(1175,15385147574503101579341),(1176,131957436063918),(1177,9003096605238333579460),(1178,42540427923887284501318277863484997794),(1179,76473561146694288360972484),(1180,126045569800997471833989186),(1181,170428463489062),(1182,7084333438611232047246),(1183,3514711),(1184,1715922041267961924),(1185,1153045212618490032),(1186,89464680070542517336350758),(1187,117657945514008),(1188,936845490254913669),(1189,1711436585461653596),(1190,170428664815654),(1191,170432557203494),(1192,633901471333153050184327495884),(1193,170427658084359),(1195,37783433354935644281241632),(1196,9187541525778134745284),(1197,136903559659604),(1198,391858252256002086),(1199,14020088513050473668653),(1200,1783483730447679532),(1201,14020088513050473963580),(1202,1153027619828400287),(1203,1121523316177813670),(1204,37783433354950489835978772),(1205,4612194984565821636688),(1206,140754467790941),(1207,1787965337157812228),(1208,15200680126069894455316),(1209,1612476689999912967),(1210,34156213174254881468710950),(1211,117660629868608),(1212,1261030437799796753),(1213,14362591329),(1214,4612172457770383466516),(1215,4612194975767178092576),(1216,16644751457),(1217,1130537659036631188),(1218,9445872497403442266260),(1219,2531609),(1220,11363577184513824161817),(1221,4612194981816907989030),(1222,7674638256169192398983),(1224,1265558230038773780),(1225,9003056068993060757668),(1227,2810165),(1228,2433305),(1229,1607847196761096240),(1230,7637744768020833730696),(1231,8560329690578685386918),(1232,3394583760613008416788),(1233,117660697501782),(1234,1657386792527913008),(1235,563000535318757408),(1236,1116998822943662096),(1237,1130537659238097044),(1238,1153060609606975713),(1239,1126004372998078623),(1240,125355601207437),(1241,1153060609606951141),(1242,1139548159779283125),(1243,124806919266468),(1244,1022418282630906004),(1245,1153027619828269119),(1248,1031425481885761669),(1249,1612349146651205670),(1250,9150670559477277343948),(1251,1071970524056510609),(1252,9076870068535266418886),(1253,9445818439364708245664),(1255,12987016787981436035104),(1256,12987070831176964505632),(1257,1711436585461653564),(1258,20804255763),(1259,32038895677780574549164076),(1260,940872212773663052359887339564),(1261,1333156202162733064),(1262,57430433512784046031290513),(1263,208915598762076),(1264,1711436584052072507),(1265,2535563671855522725962894901887020),(1266,16644759636),(1267,210027525054511),(1268,76473561164703735578198178),(1270,1878069770868924493),(1271,10330559509787811454981),(1273,136355616866513),(1274,307042983687456031321362907180),(1275,107606942186589563183054925),(1276,67077121941551),(1277,1441220604597854240),(1280,1098977826827436053),(1281,1139548161054703841),(1282,10920927381589449711621),(1283,2213848007115335213076),(1284,1265534037829910536),(1285,14508622630536774728974344),(1286,1026937276494618756),(1287,574473094822490826252609454212),(1288,8043649713130834190482),(1289,210014103388219),(1290,7707949547534089733677800754200668),(1291,14905446628855839596585),(1292,981902380337037398),(1293,9150521906050125414545),(1294,73753367372096930460377261),(1295,981897982156251301),(1296,1824016129711505474),(1297,1783483733065171010),(1298,9076883579334148350118),(1299,139104932995277),(1300,12987070831176427241489),(1301,1085473625552068770),(1302,134152768102563),(1303,1153027619828400273),(1304,74357498235999620187865238),(1305,604183654621506695799975919764),(1306,35738154868784),(1307,74357498236005667501834374),(1308,9445854496202495418552),(1310,9003074085041173471396),(1311,1121526065091354820),(1312,1121523316177797229),(1313,1657421977235603564),(1314,9445854496202428293304),(1315,9445602262734303674513),(1316,58337681396924563942793361),(1317,9445818463007429894320),(1318,197370525368382),(1320,1603340847884836900),(1321,1540278906819518471),(1322,169328817643540),(1323,20804280370),(1324,1878069770667573301),(1325,1400688210166300722),(1326,1400676115538296870),(1327,1261061226339966996),(1328,1837528577592639554),(1329,9076870068535266394319),(1331,1071984270166999255),(1332,9445872510600803426485),(1333,139104396026081),(1334,126041880375618785197236244),(1335,36875853429412795251048468),(1336,1121502422235496596),(1337,1400686560898859058),(1338,292768064666484768),(1339,1878068121400131637),(1340,1153045214430625985),(1342,9076766473646993825927),(1343,76473561187228334476247204),(1344,197366699671590),(1345,58337459990953086084702361),(1346,7637807818416556523655),(1347,1153054010859290784),(1349,1071984270166909094),(1350,20804280373),(1351,1126023616599310490),(1352,67),(1353,37782916774054983438344217),(1354,15680241429891399680048),(1355,9445854497302006735029),(1356,9445818463007429746864),(1357,990898033041555609),(1358,30830486412040402689474564),(1361,9335174032860353716408),(1362,1261054628464951321),(1363,131957436039345),(1365,13577366650333441073200),(1366,32039744295566358048260140),(1367,32039854985043497655459884),(1368,887308094182588581),(1369,1139547611097506012),(1370,262463237744553761983627837444),(1371,123709689569415),(1372,869299194036617361),(1373,10330361346455935025169),(1374,8449491592453157101716),(1375,170982246301761),(1376,1130538760830238870),(1377,40546159957512829663820024801894563925),(1378,27917795378),(1380,131957302001805),(1381,6789163015433339715732),(1382,1153060609606975701),(1383,9261364524271848161428),(1384,12027628455864977121286),(1385,1080994217999302833),(1386,1715907196317302832),(1387,8412679160296561352741),(1388,1008926177124515936),(1389,262470492037476332790507159556),(1390,122113314174702019414401056),(1391,1860157077789138982),(1392,1950285695185379366),(1393,11363649242107862130708),(1394,13577312605488510509093),(1395,1067474069577007252),(1396,9187577556774176964772),(1397,29058646069),(1398,262474119257666047147430658054),(1399,1396172513494868009),(1401,1720443784716410942),(1402,4612194981816908103728),(1403,9003096605238199337156),(1404,604186074354943536044875022504),(1406,95668787273879),(1407,4612122914324849532953),(1408,11806353092076257017881),(1409,1319612968828518444),(1410,1711436585126027349),(1411,1396172513494843433),(1412,135802035544228),(1413,20737146933),(1414,10920927390935567114248),(1415,1261054626585796616),(1416,13134536697925339521029),(1418,15089733912412425437188),(1419,14020088513050138288205),(1420,25636487227),(1421,517249969098023311461261407400700556984364),(1423,17614238568165740802326436309092384812),(1424,307041169819187842248950251586),(1425,307041169819187842248950194242),(1426,307041169819187842248480432194),(1427,1153045214430232721),(1429,262474118076930293647676858374),(1430,1819512527936544812),(1431,15385147574503235821645),(1432,139104060448961),(1433,1612356293946564646),(1434,9335115478367811158180),(1435,1261030437329993735),(1436,98538375230493961503506473),(1437,1012738319093439253098075930628),(1439,463918595878404103),(1441,17614096554156082120555970151365787652),(1442,14020088513049668362285),(1443,12544240884268099321933),(1444,3763487110841554223108),(1445,10773389486384832880644),(1446,3969995446971783105686317149512753826549317676),(1447,609139043437913678974176051366),(1448,9076843046387410583591),(1449,1711436585125773371),(1450,12953329760),(1451,210014909087809),(1453,11363649248705133256724),(1454,1819512526996881452),(1455,8376937254509023636203131195768838),(1456,1711436585125814331),(1457,14905446628856040955950),(1458,13429734148748914294845),(1459,72846082535910471099482271),(1460,13577312604387119996969),(1462,1035947774888738918),(1464,8264952076524132671509),(1466,477900472098300217817390375067),(1467,1098979476296196244),(1469,17614319690375003757757909580850020358),(1472,1040457421158785193),(1474,783720904035393691),(1475,66497340275413366768566417),(1477,3914960667429275384360061952491652),(1478,4462608015089297244765925464596628),(1479,1139548706112372898),(1480,7121303497298836471967),(1481,15089819494548301324294),(1482,1720442135448633391),(1483,15385048483766427336781),(1484,11363685274753373192237),(1486,10773348932546904498180),(1487,1139548161390313697),(1488,9445854496202427924649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693847,get4 s2693847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc06180cb0049 0xad414a8423091e 0x18a436d87330e5a 0x1d3c3a1874b0cd6) (w 0x9ec28383fd12c6 0x214c0ba8604804b 0x2c2c43341758626 0x14c42634411860a)) (q (w 0x23f414786ce8833 0x10dc0ba428f882e 0x126e160888082eb 0x229439544a1860a) (w 0x12444b987a28947 0x1c4c49f8673052a 0x23bc49c86c1165e 0x1a4c34a847b08f2))) (q (q (w 0x16ec18282b30d1e 0x144e13d82f107fa 0xc44018517892a 0x8229fc17510a6) (w 0x1a2436d864d11fe 0x170e43380218d02 0x145a2e6c64701e1 0x145e0ba80311522)) (q (w 0x10ec3c480c90941 0xc429f8517100e 0x12b20bac175092a 0x2a7221dc57b0b0e) (w 0xff421182b5078a 0x5d418986068943 0xa4c24b85d28a2f 0x125e47788750d82)))) (q (q (q (w 0x8d40c8807503ad 0x1a9434783191242 0x9ec2dd8305092e 0x11d417883fd105a) (w 0xc4c018860909e2 0x1d628b82cd02ea 0x1df2166ca4d1385 0xc417881750822)) (q (w 0x145a03ac47500ea 0x2d6c46e4517887a 0x14fe17f830311de 0x268432383a5078a) (w 0x2a940e7887f10e6 0x3242378843100e 0x1e2409a803107fa 0x5d403a88390a2e))) (q (q (w 0x1df4010829480eb 0xa3413d889716e2 0xbc403a849502ea 0xad203aca910062) (w 0x11d403a45178322 0x173e23a883880eb 0x17b203ac17500ea 0x4740894175955e)) (q (w 0x1c06e411d971a 0x82303c0b101ce 0x960648867004a 0x11e42868aaf15d5) (w 0x25a41de86d90c37 0x47422580ad082a 0x226c303802505ea 0x32442785bb0f2e))))) (q (q (q (q (w 0x1ed43f687870c02 0xff420f840f1006 0x225c03a8031051a 0x115c22788dc8c63) (w 0x141c4f189688c67 0x186a330c5bb07fa 0x10544b486d908f6 0x10dc318461b8896)) (q (w 0x16ec4fc86608c63 0x211c506885e8cc3 0x1c03580530cc2 0x44c059848901ce) (w 0x141c4b4844b0232 0x181c40183fd092a 0x16ec207841f051a 0xa44c840538062))) (q (q (w 0x196402c817701e2 0x6440b1863d03a6 0x220415a88550616 0x2104160802109da) (w 0x9417682f500a6 0xc9c42785bb04f6 0x200c3f686010652 0x6bc3dd80c907fa)) (q (w 0x1d431885b30062 0x186c08e4053912e 0x181c01282f516aa 0x17f441a85bb0f22) (w 0x1f8c5b8877d0592 0x14c41b87f70f52 0xa341fe841f081e 0x14e44b80750062)))) (q (q (q (w 0x1b0442a8499082d 0x113c18b88ef115a 0x141c330896908ae 0xbb413d80c907fa) (w 0x4762dd802505ea 0x19640bb80290e09 0x220442a830b0c7a 0xbd408e82c10042)) (q (w 0xc9e2dd802505da 0x1e1c30080c9109e 0x6bc1fe88030fda 0x32419343298062) (w 0x17ec3ed87eb0eea 0x6bc1fe83290bfe 0x49a194c0750062 0xbf4195826116ea))) (q (q (w 0x2d5408e82c11102 0xb242fe88350f22 0x1ea43f18b710efa 0x14c19488370fee) (w 0x1d4018828d112e 0x14c447885280a7 0x2902029c47500ea 0x10f43c44075868e)) (q (w 0x4cc1ee84868653 0xacc24b868e8913 0x16ec17883fd0a26 0x1e1a24bc30504f6) (w 0x2a1a24cc475112a 0x1e5c096844b027e 0x9442745138062 0xbc440185bb0a26)))))) (q (q (q (q (q (w 0x214c02988370062 0x126457f87ed0932 0x9642980310fda 0x324543844b12d1) (w 0xff428285bb029e 0x144e279826f1496 0x2ea1f5c3eb0ad5 0x9402988530a26)) (q (w 0xc9a012c0310932 0x32440181af07fa 0x213c24c88530062 0xc9e21b8025804a) (w 0x170a208c2f10821 0x10f43be45138192 0x13ac2ce85b68b87 0x181e23a85c28bf7))) (q (q (w 0x153c54884970061 0xca40124497864e 0x11bc29f4329892e 0x21cc3238349078a) (w 0x201c55281cf10fe 0xca409a80310192 0xc9c24b88390fde 0xba41818b1e8a7f)) (q (w 0x26841e2846f05de 0x14fc43f851310e6 0x1fbc19480c9026a 0xc9c24b8839100e) (w 0x2262194c03107fa 0x5740e8449788ea 0x25943c8451382b6 0x14c164843704de)))) (q (q (q (w 0x47229fc0250652 0x14fc21b88350fee 0x11d40188497004a 0x14fe21e877e823b) (w 0x220417e8b55065d 0xb240298a910582 0x32408e80250652 0x9623a8031092e)) (q (w 0x9601283270b9d 0x14e1ae835b15b5 0x2ea08ec3590831 0xa420b42118422) (w 0x23bc45682970a06 0x4dc128831c864f 0xd6e04680a68653 0x105220cc419108d))) (q (q (w 0x140e45684170faa 0x67a2a7c34916f5 0xa5c20b84150052 0xacc34788ef115a) (w 0x66230dc27b07fa 0x17e405d41998696 0x2bc30846318fda 0x12ec030862f0ca2)) (q (w 0x23d436c82e90c52 0xd2c5a140af882e 0x3c409880af0692 0x324281864701de) (w 0x15c414783f8815f 0x2bc13f854f0aea 0x942e581af07fa 0x3c2057c0310192))))) (q (q (q (q (w 0xa3e32386dd14a6 0x172c1fe80af0a06 0x126431880c91006 0x9423c847b0062) (w 0x5dc32d862e815f 0x3c4098801f00c2 0xc0cf406181de 0x22b41938417082a)) (q (w 0x262417780610c8e 0x32401083fd052a 0x105c59184148007 0x6bc13d800280c3) (w 0x126431888030b96 0x2bc01284790062 0xa3c45680608007 0xff423d84790006))) (q (q (w 0x9406488030b96 0xe23a80310932 0x11e418285031589 0x2be13d83fd08f6) (w 0x67e23c83050c35 0x21fc4d084411649 0xf8c098873b039e 0x2c9c245876f07d2)) (q (w 0x4fc40185cb07fa 0x32441b8467106e 0xbbc43341cf8f2e 0xbfc18188ef0cf2) (w 0x21cc4d086470766 0xc9e09a8a5f08e6 0x200c01283fd039e 0xc424b80c90006)))) (q (q (q (w 0x177c2c08448839f 0x1cec1fcc5c50202 0x52424583e907c6 0x1e5c41b8467106e) (w 0x12660fe869a87d3 0x1fb400183e90049 0x762001c475039e 0x17c42e143e980e6)) (q (w 0x67a281c003004a 0x140c06480af815e 0x1fdc2e5888f0062 0x11d400180250be2) (w 0xc406488988a07 0x2bc018454f88ea 0x94548854f0b96 0xff4193402588ea))) (q (q (w 0xcba193c0c91522 0x153e09e89651722 0x140c21b87a90f22 0x170c21b87e28b87) (w 0xb242c745c388ea 0x10f43b945c38b86 0x18be483834c8c37 0xa5c38c86810696)) (q (w 0x9ec0b5848f0726 0x88611087fc8727 0x44232dc891024d 0xf3c49e4661805e) (w 0x8c409546778a8e 0x18ba341c40d045e 0x127c38587010c4e 0x18be13d848f02d6))))))) (q (q (q (q (q (q (w 0x1a0a158c86b0561 0x4cc4bc46838cee 0x1a6e0998aba8d2f 0x105a350c8910661) (w 0x23bc47f83170692 0xc5e0b588550d12 0xb04477816b10a9 0x32444086b78d1e)) (q (w 0x3241fe83168dcf 0xd640c88966862f 0x10dc18b882c8e0b 0x259a384c4791522) (w 0x21540c881631326 0x9ec1608021056a 0x124c24a8a910192 0x3c420286448e47))) (q (q (w 0x21540b281b30cf2 0x84184830b056a 0xff413d86e70582 0x1c8c38440218192) (w 0x101626e84b30b36 0x1014384c4370f85 0x20bc1c98020880b 0xc5a391ca910192)) (q (w 0x1c8a18bc0c90726 0xe4e3848405086e 0x2a5c2748b550559 0x17cc3e787a9057e) (w 0x170c23a8393086e 0x11e418b42ad892e 0x1c2424b8a910042 0x1d8a18bc4750b86)))) (q (q (q (w 0x2e7a1c9c5f3057e 0xe4c3e784058b36 0x282407743938b0a 0x50c3b5812f00be) (w 0x2f40b187910a92 0x65c15f8a71054a 0x166c3d4882f0f9e 0x16141c984050be6)) (q (w 0x125c2e185ab0b16 0xe4e18b8475055a 0xe4c3dc89b50f85 0xab42c28475062e) (w 0x1c1c39a42ad8b86 0xc5e36c86d50c52 0xe4e13d86b70569 0x1cd2202c3170829))) (q (q (w 0xab42c745c3920a 0x163e4d88982855b 0x20c21c9c0c90725 0xab61568475086e) (w 0xe0235bc541098d 0x1c023872386ae 0x1ce64c380f08e57 0x28ac2b4c5410ad1)) (q (w 0x17142e3873b13e6 0x26bc515474b8f6a 0x22443cb47638662 0x23e04781f28ee7) (w 0x3da3bac2ad0c61 0x1a640280e100d2 0x3de1aa818b0959 0x287a3bfc0510991))))) (q (q (q (q (w 0x171451583511532 0x29fa253c4a9094e 0x163425347898b42 0x146c2d089b30486) (w 0xd540c284d4894f 0x1c4c588834c89ab 0x1a3c34988610cda 0xd3613d816b091e)) (q (w 0x1e5a3ddc0030f8d 0x25b439a47cf827a 0x23bc4568861082a 0x1f565a784c88e6b) (w 0xb460d7828d05a1 0x1f6e156849701d2 0x1f3c19782fd0dcd 0x125c3ed88031096))) (q (q (w 0x212c00147cf855a 0xab43e787c7055a 0x1d2c4da843e8f9f 0x107c20784d90aca) (w 0x10fe156849701d2 0x122a3a5c4751135 0x35c0678805156e 0x12540848467039a)) (q (w 0x10fc3a58475106e 0xab43e787d9108e 0x8941b284c6887f 0x149c3fe873b0dae) (w 0x1ed40848b3108ce 0xf8c39d46d789a6 0x11d436b883687c7 0x1e9c3a587730662)))) (q (q (q (w 0x1ed442084d30926 0x237c423843f055a 0x10fe15687cf0fb2 0x1f439d83e71435) (w 0x44c08c810101fa 0x1d2e186890c8daf 0xf8a21fc775087d 0x2cc41fc848b0a4e)) (q (w 0xe4a1f1c84108ce 0x17ac25c4393832e 0x1b3c3358907056e 0x93c1cb43f98db2) (w 0x2c9c543876f109e 0x123c1fc84150896 0x11d441b819707fa 0xfe627284a6872f))) (q (q (w 0x1e5c105839707c5 0x125c23a88371136 0xab442587bb055a 0x82e156843f0c62) (w 0xe5e42a8b9d10cd 0x1ada1f1ca770fa5 0xd4449b443f86ca 0x15a61f28568894f)) (q (w 0x82e156820b0fd9 0xab621e82cf1471 0x176c39d83651269 0x176e2c287b50b8a) (w 0xab610583130559 0x176e29085db1359 0x158c231845d1389 0x20dc1f985db0bc2)))))) (q (q (q (q (q (w 0x7ca156c2ad08ea 0x1364156445d8a46 0x118e2fa80ba855b 0x1122156c2ad0bde) (w 0x4162c0857d020a 0x125a224c54114c5 0x200c42583050dce 0xab42cd88df0416)) (q (w 0xb3e21e82ce855b 0xd36182834d15dd 0xb3c2db45818f02 0x1be23a806e859f) (w 0xc1437384390b01 0x2a441058845105e 0xf1a2c0c20b069a 0x20ec41e882d0726))) (q (q (w 0xab454884750b02 0xd34423439380de 0xab41c987d91082 0x80c2b542ad8416) (w 0x17bc2c289b28727 0x82c18982ce878f 0x138c2d085ef078e 0xe4c25443c7855a)) (q (w 0x11842c689f315f2 0x146c2d085e10bba 0xab61e382ad09ca 0xe4e2e284610bc5) (w 0xab208ec1910239 0x186a156c3c708c6 0x1f143dc820b064e 0xab43e384370f86)))) (q (q (q (w 0xc9e2678a3c855b 0x1b3c36d83fd0845 0x10161fe8404878f 0x20d44a284dd16a1) (w 0x14142ee858d08ea 0x189c2d5859b080a 0xd641fe84150db2 0x11d441644638416)) (q (w 0x10541e384630ad7 0x10f43e843c787fa 0x11d421e8b7088c7 0x20ba1e3c3c70b03) (w 0x15ac1058475069a 0xd36156844b078e 0x166c18984dd059d 0x1552167c20b0b56))) (q (q (w 0x93429987350e52 0x141423a8835105e 0x15ac10583fd0bc2 0x16041a682ad059e) (w 0x266c52842cf886e 0xf1e23a8708869b 0x1a1420b42cf859e 0x2d8a2b5c34b140a)) (q (w 0x1ad418c81930c32 0x19b4352894d13aa 0x1a1c477886b0db6 0x66418282970d02) (w 0x9340b583fd04f6 0x20b43fb88310333 0x17c41058475106a 0x24ea2c0c2cf055a))))) (q (q (q (q (w 0xc0c0c989450cde 0x186e21e87d68bb7 0xd2439b86a50631 0x1e8c30c838516c6) (w 0x30e54880c30196 0x30c0ca86751519 0x11e412683050bb6 0x186c23a883108f6)) (q (w 0x160423185f10416 0x1f0a061c2cf055a 0xb3c2f880c308ea 0x32e2e3837e8187) (w 0x67a167c0c9092d 0x125410585cb08ea 0x6e2061c0c3059e 0x25cc29a8b1102ce))) (q (q (w 0x1be061806e82cf 0x1782061c27d11b9 0x2d8a065c5df0196 0x1f41dd419f847e) (w 0x149c1a8846b07da 0xa4e0b2829286ff 0x1f1c42588030331 0x82c3ec82ad109e)) (q (w 0x843c3419980de 0x1f1c0cc88031096 0x11d444b806f0fb2 0x8603787d9059e) (w 0x2e605c84470685 0x29a20ccc4d9087d 0x169c07b42ad8b4e 0xb3e26c844881ef)))) (q (q (q (w 0x27d219dc33b0fe1 0x16b4518434383f6 0x111e5bb88f2887f 0x2bb2065c5a10195) (w 0x13dc30f44498672 0x149e27b86e288c7 0x2dd2029c33900a5 0xc242e04339827a)) (q (w 0x160609e8b8a8a6b 0x1b5a0a1c5a10285 0xcec46645c18276 0x128654884a08bb7) (w 0x14aa30dc5a511c1 0xec41be837b0542 0x63c516828503e6 0x12942d480070412))) (q (q (w 0x16442f18597083a 0xa8c2d28469054e 0xab401b42a181b2 0xab62d58aa2806f) (w 0x59a1bdc72b0c1d 0x241c15887071232 0x1b5433586270db6 0x65c1fe86d90d9e)) (q (w 0xdec2b44167891e 0x2b641f283650332 0x10dc26e8109144e 0x108a158c2ad0bde) (w 0x1b6c14789d51692 0x1b3c456828f8cd6 0x11ec2b580610db2 0xac441a824d08f2)))))))) (q (q (q (q (q (q (q (w 0xff420785cb105a 0x20c425983051522 0xdee1058475086e 0xc9c2e28351143d) (w 0x146c4d982cf147e 0x124c2d5859b0bde 0x28dc0288682859f 0x16ac1b289c712ce)) (q (w 0x49220ec49309ba 0xdac042896700a2 0x11840808103072a 0x4ec20e8ad90b8a) (w 0x14621b87a906fe 0x3dc16786130ed6 0x10dc3c8837b0926 0x11d4182831309ba))) (q (q (w 0x110c59041038416 0x1a3c4568b97082a 0x20b40cb82b708f6 0xc141fe882f1062) (w 0x82c2e5843708ea 0x65c16082b6824b 0xc14417883106f7 0x10dc24a820b08ea)) (q (w 0x40e5488103024a 0x1bc08184370c0d 0x171c22e4103878e 0xc2092c5df0bc2) (w 0x1e0c01243c78fa6 0x13f427d8578804b 0x9ec44080af0cd6 0x11d4548830507fa)))) (q (q (q (w 0x40c10585cb078e 0xa344188030815f 0x40c057843708ea 0x17745698332815f) (w 0x82c0e780208207 0x178a20ec0af1096 0x73c3e344438b1a 0x1e5c2e581c488bb)) (q (w 0x172c048884e838b 0x24605784750f2e 0x1b3c4568167051d 0x9342b580610db2) (w 0x172c048845d07fa 0x11d418288031096 0x11e423d820b0f0e 0x71441b4061815e))) (q (q (w 0x267a048c0af08ea 0x201413a836b034e 0x124c26980f70f4e 0x59c1bd884682cf) (w 0x1dbc1fa88e11436 0x212c3e382d30c26 0xc142d283131006 0x210423a88370f2e)) (q (w 0x1074105809100c2 0x212c0e780af0f0e 0x2bc10880af0416 0x132c0ca844880c3) (w 0x1cb415b8423117e 0x1aa443586db120e 0x11ec1fe86a30d4a 0x22d4322409188f2))))) (q (q (q (q (w 0x59e0b48296815f 0x158c3d3854503e5 0x11e402941c58b1a 0xae415b868f172e) (w 0x20b4158882f032e 0xc1441883fd081e 0x90c0e241cf8416 0xf940e7851b1366)) (q (w 0x304513810915b2 0x11d43be87c3018e 0x1ea20e2c4ef0bde 0x25720e2c1c508ea) (w 0x259a0e7c22d0aea 0x28ca0d3c36b034e 0x132407385950166 0x19dc1c08afd008a))) (q (q (w 0xebc1e883470a8e 0x2a4420f84b306ca 0x25d42848052808b 0x65c299848f0572) (w 0x2341f38045105e 0x1dac225846b15b2 0xc740978131039a 0x20c41fe882d0122)) (q (w 0x1e4441a87c3049a 0x1df4182847908f6 0x116084820b0626 0x4c44b3819110d9) (w 0x2b643b5836500be 0x124c07b84a700a2 0xc4c3be87c30b36 0x7f40aa4051860a)))) (q (q (q (w 0x19b435181b90632 0x1864349886b0cbe 0x20bc0cb8b3f056e 0x424022849500a2) (w 0x166c1fe85b50b66 0x1f0c1268a91051a 0xc143c885b1106a 0x65c5a440458416)) (q (w 0xc7407581b7032a 0x19b449f86a30846 0xacc349869510d6 0xa9c151827902c6) (w 0x934182847b008a 0x1f0c41a80c70182 0x1bc0e284750efa 0x18405e83fd0416))) (q (q (w 0x4c414540458b36 0x10f4022405180be 0x18b419440458176 0x22037c13707ba) (w 0x17844c285c70412 0x4fc24540098212 0x2ce34882b68123 0x239a084c4370089)) (q (w 0x280a004c4670012 0x16940e481190b1e 0xd8400485f508ce 0x4240228061017a) (w 0xb4c15340098042 0x1f6418988e70b22 0x1e1c06484670416 0x4240228061017a)))))) (q (q (q (q (q (w 0x22620e2c0090b42 0x3a402281c988fa 0x1cea0e2c1c5039b 0x1dbc1bf85c10446) (w 0x7cc55b830500a2 0x40407e80ff100a 0x9343da813f0226 0x6240c5879708ce)) (q (w 0x18405e87870d3e 0x1f1c2fc87ed0012 0x1140e285f5109e 0x260e680210212) (w 0x3ca010cb3310f9 0x21ac36d84bf0982 0x22022c6a30d4e 0x3240124109878e))) (q (q (w 0x82c00480610212 0x1ac19f4025887a 0x2af439f872f06aa 0x33423a88308213) (w 0x166c1618b770212 0x9427a8061017a 0x243c03040cd8012 0x2406680250586)) (q (w 0x92411f8678804b 0x212c001800880c3 0x16942234009804a 0x16342bf85de804b) (w 0x2d60b580b4819b 0x42647788610b85 0xc6a0e2c8ef14d9 0x10dc40641cd965a)))) (q (q (q (w 0x15a108c8190417 0x10d4108405780ca 0x88e42b80ee8423 0xcc2116c431106d) (w 0xc72092c12504ba 0x67e596831b033e 0xcca12ec08d0255 0x2e82110c32f0442)) (q (w 0x2cb213ac2c90be6 0xa3e18d831f0492 0x67c14781db16c5 0xac613e8294833f) (w 0xbbc14c81f7063d 0xbbe21888188573 0x11d41084329886e 0xdee0a7822086c3))) (q (q (w 0x24116c22d1031 0x10c405d43af88ea 0x119c2fc837a8177 0xebc004821086f7) (w 0x4ec5c3421188ea 0x28604280a0878f 0x1c92033c2c700cd 0x1684193441d8cf2)) (q (w 0x3bc4c38a5488bb 0x122e16485fa88cf 0x189c314801d15c5 0x5ac3178a510e16) (w 0x2b3200ec19704f6 0x15cc52e44a58b46 0x1322260c95d056a 0x15dc26044cb8a2e))))) (q (q (q (q (w 0x13060cb81cf839e 0x45a284c8ab1101 0x8dc18e45179422 0x158e26c85688a8f) (w 0x7ca2a3c3070a8d 0x234094456984be 0x15e6516879a8ad7 0x1872265c3590995)) (q (w 0xd6a2bfc0c5017e 0x1ae4332435b87ce 0x15cc21084b68b1f 0x151404982328843) (w 0x6fe12781be8467 0x1fb22d4c5b91729 0x19ea2d8c5ef0bee 0xa2a2dac2530c7a))) (q (q (w 0x15044e4428b860a 0x17063008a788b73 0x170e14084630ba5 0x14522acc1930ab1) (w 0x66c1664515874e 0x15f41dc42cd8616 0x130c02a81a88773 0x162c4d74055898a)) (q (w 0x51c59345f98b0a 0x181e29185e08bf7 0x424571844b0da5 0x42632388ef115a) (w 0x454089802d0101 0x28640048814805b 0x6741ae81ce8c1f 0xbcc1758aac833b)))) (q (q (q (w 0x54e0a980a6839f 0x16ac24984d10985 0x41e2e381068c3b 0xf82149c2f50525) (w 0x1d921f0c23d047e 0x23aa30fc3050b76 0x1344256462d87b2 0xe1c1d5854a8c5f)) (q (w 0x142613d85088757 0x1f022a5c2bb088d 0x18f63e686318056 0xd9c0ae81610991) (w 0x2d32332c7a50b5a 0xbb417a8881043a 0x1a3c38786cf0e02 0x32453b873314de))) (q (q (w 0x16ec1fe848f04f6 0xe6400487b70af2 0x10f43da421d866a 0x146c22e43358ee2) (w 0x1e6c2d2857888bb 0x19be2cf8a2c8af3 0x13fc0b0815b1239 0x5840ad81e70952)) (q (w 0x19de18584628ceb 0x1e6a33dc4270ded 0x57c05e80c90556 0xd3c25b468382b6) (w 0x16943cd434f8972 0x201225bc0c90d06 0x1a0e008800b002a 0x18ec07a80230139))))))) (q (q (q (q (q (q (w 0x4cc2ad87310c9e 0x1cc11a801907ba 0x13d40ea851300b2 0x4400580150592) (w 0x8e341815d02b6 0x2f40628a710f35 0x167433a468582be 0x10b437b467589d2)) (q (w 0x1aec0e285cc8d0f 0x153434185cb0cea 0x54008800b0d32 0x19be15f866e8d3f) (w 0x174342869f0f36 0x2c00a80230d32 0x282a011c6830022 0x1740b6824d1402))) (q (q (w 0x19d435d815b02be 0x2c00a854d0b96 0x1a0c2cf81350022 0x144c03982768d0b) (w 0x13d4161827783aa 0x153434285138f32 0x7ac0ae815b03ce 0x2c00a86c70d06)) (q (w 0x15b43a946858022 0xa643b385d28d3f 0x31417881730d16 0x8c36386850e42) (w 0x15342e586750d76 0x1a0c008800b002a 0x2c00a86868047 0x10d435f41738022)))) (q (q (q (w 0x4400a800b0012 0x1edc342c1730d06 0x15e2011c6830046 0x2ba22bcc28d057e) (w 0xa2a345c16102b6 0x1b1c09a805d049a 0x2c00a86830af2 0x15342bc85130022)) (q (w 0x7ac0ae815b03ce 0x141c3db428b8d06 0x167c34586bb0516 0x1a0c008800b002a) (w 0x1aea145c0230a0a 0x15343db86750a0e 0x1a0c008800b002a 0x56c0f382768a27))) (q (q (w 0x297a0f3c1eb02ba 0x9ec25d86890c9a 0x4400580150d8e 0x8743d041eb818a) (w 0x10b421a86fb0f4a 0x540f582c904ea 0x7ae2cd80110016 0x31413d87390975)) (q (w 0x1aec0f5869900ba 0x1c84289859b0d16 0x5401185050516 0x8e34180110016) (w 0x1e8422980c90809 0x1eb426e8665086a 0x4cc07641eb803a 0x6422980c907fa))))) (q (q (q (q (w 0x16403987a10f4a 0xb240ea8435085a 0x540f5879909ea 0x5740ad80110016) (w 0x144c35d866f0e42 0x153434287b70cea 0x1a0c008800b002a 0x193c25e81d281db)) (q (w 0x174c4ab874f046a 0x620f5c15d02b6 0x8d412881d300e6 0x56c008800b002a) (w 0x16ec0f5401982ba 0x13d40f382c30e42 0x1ebc3cf87bd0f32 0x19d435d85130f6e))) (q (q (w 0x1b1c09a854d0d06 0x54008800b01da 0x1e841fe822882bb 0xaac0b980bd01b2) (w 0x574178879b0b3e 0x1a0c0ad815f0f6e 0x5407686c7026a 0x2c020aec0110016)) (q (w 0x620afc2b31182 0x1a0c126879909ea 0x275413d80048033 0x3cc01d84b702be) (w 0x21ac25f82b714be 0x1e7c58086a30d4e 0x8c1828019026a 0x5407686c702ba)))) (q (q (q (w 0x1619a80110016 0x1ea200cc9970845 0x544028005086e 0x2cb2002c0110016) (w 0x31c30c402385e6 0x118c2e840ed8182 0x10320aec47108ee 0x57e26484c30456)) (q (w 0x5ce19782e30665 0x28da0f3c42d1009 0x167449641eb89ba 0x10dc39d421d89d2) (w 0x141ca8389071e 0x105428383168457 0x1b2410e84530d76 0x183c37e83fd0192))) (q (q (w 0x153421a843d0d7e 0x79c50c833f068a 0xe241c7822b15b2 0x1b52115c005072a) (w 0x9de20a89690d3e 0x2012115c22b1009 0x874001428b886a 0xe641a2854d0f56)) (q (w 0x1afc1158699067e 0x79c145860f1432 0x141c78389072a 0x28641cc8002862f) (w 0xe241ca81e70d7e 0x2a4a001c005071e 0x10f456c86fd08a6 0xc5c2838003086e)))))) (q (q (q (q (q (w 0x28641fe822b0d32 0xa2c30786c90d7e 0xe3c1c4839503ce 0xc435f4003800a) (w 0x79c50c8399086a 0x141c4838f072a 0x7aa001c8050006 0x241c45f86fb0b56)) (q (w 0xd042dd868d0e86 0x87435d80030d32 0xe3c1ca85cb0e76 0xd14002833f0712) (w 0x10dc56c40038a9a 0xe3c21a86bf08a6 0xc00283950712 0x10d439d4003900a))) (q (q (w 0x79c00186c90c1e 0x141c4838f072a 0x7ae05f86108007 0x219a050c0650141) (w 0x26aa00cc3fd0032 0xdb42dc422b8b4a 0x80c10483ca8517 0x5344ce431783ca)) (q (w 0xcfe12681b8866b 0x1c621a0c77f146d 0x22441954345891e 0xe661e2844886db) (w 0xf0621183c11671 0x18ba1a2c16b0689 0xa62202c59d0926 0x2c020fbc1f903ee)))) (q (q (q (w 0x28844854237846e 0xfaa25dc547096f 0xd8c00643eb8a4a 0x26ec57a43638eda) (w 0x12f411a8332897b 0x144e52688ec897b 0x14dc17582f30c65 0xc1412688d10c3e)) (q (w 0x15e629b86328a4b 0xa0c48c840314e5 0x16e63598a228b4b 0x19ac0cb894f0a25) (w 0x14aa289c8ed0e2e 0x1c443a0452b870e 0x53c25e462f8cd6 0x1d3c5708742897b))) (q (q (w 0x19d614085588cdf 0x275a341c24f1065 0x1d5a342c3090616 0x18be2f6875d0c5e) (w 0x241c1a7c5b9069d 0x1a2e08081288b73 0x249a34cc13d11f5 0x291234fc7d9085a)) (q (w 0x1a7c02746a98b3a 0xb9605c82e4809f 0x24ca145c5ad0515 0x88c243469f8a3a) (w 0x1a1618286848d6b 0x1ade2f1855d0bbd 0xeea30bc0fb0c2d 0xa2a1a9c35300fe))))) (q (q (q (q (w 0xcec209428b899e 0x234c2a943bb818e 0x1ae63c588088aa7 0x2b2a117c22f0819) (w 0x19ca163c2c70282 0x175423d8b2d0752 0x1d3c23c85ed0ba6 0x16ec34086291106)) (q (w 0x7ae06281ea8753 0x48a050c3ed0141 0x48e09d8809061a 0x1aee2d381890555) (w 0x56c002845d0f61 0x169c50e445d8f6e 0x1b5e00186ea8dab 0x1b5a371c0050f61))) (q (q (w 0x1f02373c0cf01ae 0x20a2375c7bf0012 0x28fa37dc8190012 0x1241b58351075a) (w 0xeb624984d10b56 0xd7e1af858f02ad 0x62c15382870005 0x2cd22c7c2a30b4e)) (q (w 0x5840ad851b09ca 0xad2002c0050f62 0x106a0abc2b302ae 0x7ec2e941618776) (w 0xada1ddc2f30632 0x4a2383c3fd10f2 0x166c13a470981fe 0x129e2d084a684eb)))) (q (q (q (w 0x19a0a3c14704b9 0xc3408340678282 0x9762be81f0820f 0xd7a186c5f707f1) (w 0x13e420e435f807e 0xeae1d883aa87f3 0x14220ec14d0d71 0x17dc09240518496)) (q (w 0x91c0f083e0824b 0x13f427d83e283c3 0x10544ef8026848f 0xd4434f40278826) (w 0x131410f80548497 0x117c04843e18ace 0xf8e17987148123 0x1b5a209cb2f004d))) (q (q (w 0x17f454b44fb801a 0x207c004880e8d3f 0x134c1aa84ac8d73 0xb5e16c82d68e1f) (w 0x26ca06ac0d505b9 0x16842fb851b095e 0x28603e80a085b3 0x2244257c07b0229)) (q (w 0x60c1b883e08e23 0xc9c24985ad0986 0xdc62d384cf1266 0x115c22781970731) (w 0x10544a982b50846 0x1914456886b0db6 0x32413d83fd0c8e 0xe661cc842287c3))))))))) (q (q (q (q (q (q (q (q (w 0x2cbc02e80c70b99 0x2372261c4491692 0x1ab443a8b2f0776 0x130c21186e50dba) (w 0x11e40c98197032a 0xff418282b708f6 0x2b74011831c8987 0x1f2c07780ed142e)) (q (w 0x3c2011c64f0d5a 0x15622e6c05d018e 0xa042b882af0776 0x14944a547158506) (w 0xacc38a82b68a4b 0xfa238aca91060a 0x94446343e984da 0x14cc28947178262))) (q (q (w 0x65c299862e8a27 0x1c860808a8e8e33 0xaec0eb840b0719 0x173c21b885283af) (w 0x102e2bb8b06871b 0x2d4a2e7cb9301dd 0xc06175830115aa 0x29d2392c13513a1)) (q (w 0xaca395c2eb0502 0x18ae43586db0c56 0x11b22b4c26b0ad1 0x16621c8c3870722) (w 0x21da05bc0b9016e 0x160c2f140b98b42 0x9cc1fb898c88db 0x115c227871e8b33)))) (q (q (q (w 0xcba0efc1df13c2 0x2b3c25245a18bfa 0xe9414d44a58b46 0x22440c482a28537) (w 0x124c26786d48b47 0x28609d80a0899f 0x202413388910e11 0x19d614186748dab)) (q (w 0x20aa06fc0df0dad 0x25ec3c8471f871a 0x272c2d088910e67 0x10dc21682bf0bfa) (w 0x16862cf82bf145a 0x10b441a8475104d 0x13c2d08735886e 0x1cde22984148b43))) (q (q (w 0x232239fc42d104d 0x1ffa3a0c5fd0592 0x145420d47538192 0x1a3c43588ad12e2) (w 0x27e433c871d056a 0x22c42498821032e 0x58c56b859d0b76 0x2154571829305da)) (q (w 0x114c06484ef14aa 0x9ec3a087c11046 0x9cc1fb8a148527 0x1a6c20a87690ade) (w 0x18a432688ff0e9e 0x11d43e082930d12 0x1d0427785fd08a6 0x175c3b442938192))))) (q (q (q (q (w 0x1a24326869b0f1e 0x3241868ad710aa 0x1c7c37580090f4a 0xa4e3a084ef0526) (w 0x10d414984751015 0x1d8a149c5a10e6a 0xa4a28ac5830afa 0x147c1e54293885a)) (q (w 0x147e1908891061e 0x10f4149842d128d 0x1bfc05586108527 0xfdc2cc89490caa) (w 0x17c3b5813904e6 0x17345528b3701e2 0x243c8883907c2 0x10d440e880d0192))) (q (q (w 0x10dc41887c3085a 0x226418987411522 0xa4e2d087350526 0xc32113c2270359) (w 0x11d45aa4005800a 0xa4c21689a30526 0x191c2bb88b28527 0x8a60648aa50452)) (q (w 0x2032186c53b07f1 0x85c24c43e188ea 0xfe615a82b305ae 0x133229dc293109d) (w 0x19ac37843a7874e 0xb1c03380de899b 0xfaa033c2dd0302 0x53c1f740df84d2)))) (q (q (q (w 0x61e0c380d4858f 0x1e321f5c3630849 0x28da1f7c78f0012 0x824007895906e6) (w 0x16ac019818d01ba 0x1032007c4d10926 0xf3c1ba40338bfa 0x6360f28931081a)) (q (w 0x2e021e7c5f3152d 0x17921bbc49306ee 0x10b438f42e985d2 0x160e216877a8afb) (w 0x1e144288aff102d 0x17962b888a08b43 0x207232ac4371071 0x2440e46eb886e))) (q (q (w 0x93c3a381be8de3 0x17962f28294837f 0x13a29dc53b0fd5 0x4bc552402b8056) (w 0x1cd61fe89688e3b 0x1d06232845f0019 0x1d1e20f8aff12ed 0x2d223b1caff0055)) (q (w 0x108c1e284cb0506 0x193c36d8b370b9a 0xb0420b86d90d9e 0x1d961fe8a910966) (w 0x1a7a3b3c24d1555 0x74226bc5ab09ae 0x12a234fc1a304aa 0xf41cc455d8aba)))))) (q (q (q (q (q (w 0xbfe17f872a807b 0x2c6a395c43d0ef1 0x1b6c250476d8da2 0x12863a787430cd6) (w 0x171c0f488650199 0x1bc6378880c819b 0xc1446885390a49 0x149643a824d1522)) (q (w 0x2a441598675056d 0x17cc15f88008ee3 0x145e28b81188ee7 0x125e21e84970b05) (w 0x13a2c1c9130809 0x34c02742c5858a 0xacc5ca85c281a7 0x1a94435888310ea))) (q (q (w 0x16ec54883190d46 0x173438a45c3860a 0x1a8c3a186450cd6 0xc14211862b0dca) (w 0x17343b8471587fa 0x170e12685c28eeb 0x281227dc01309f5 0x19a23bcc5cd1332)) (q (w 0x12845b045258a4a 0x128654886750ab2 0x27b436d8b050731 0x3c4323864510ea) (w 0x6f40ca84a10182 0x6f63bc83fd161a 0x1194154845f09f5 0x13ee00b84fa8943)))) (q (q (q (w 0x12ea2acc9cf15b5 0x1aac58c8b010482 0x2a44322864d1106 0x108a120c135060a) (w 0x19ac36f82b70e0a 0xc145ab875d0eae 0x12ec266875c8977 0x160a25dc30516ae)) (q (w 0x12ea266c4d10926 0xddc3e444bb8b76 0xdde268804f0b56 0x13141ac81910e0d) (w 0xc1425d85310c3a 0x1f8c40e86f1071a 0x124c2d58437101a 0x2ad225dc42d09a2))) (q (q (w 0x151c4ea87cb13de 0x1ab4335864f13f6 0x1f222a3c3051522 0x1cc41e0458389be) (w 0x1af417f80230dca 0xff45488b9301d6 0x1892011c05b049a 0x194c36e828301f6)) (q (w 0x116c338839912de 0xff45488457089e 0x25f40d988b481f7 0x3ea0d9c27712e2) (w 0x1d9c5b483c316c2 0x1b7437088750e5a 0x6cc22b844f0732 0x1de40de805b0046))))) (q (q (q (q (w 0xff4283824d0a4a 0x19ac4ea84c28047 0x2a445ab85350eba 0x3ee18285bb07fa) (w 0x2ab401c820f0351 0x1a8c0ef83bb0892 0x1a3c4358875165e 0x14c42638191056e)) (q (w 0xc142dd8a910966 0x6ce1ac847908f6 0x2d5c07d873d0eb9 0x16ec18287150366) (w 0x20c425987c30046 0x20741c6882d09ba 0x25043464023892e 0x8a07dc4570692))) (q (q (w 0x1f8c40e86f10062 0x10dc21684bb1062 0x16ac2c140238416 0x8e21a80228063) (w 0x6ce262892500a9 0x36c06881a50dad 0x1a7c4db854b0faa 0x172412a818e81a3)) (q (w 0x894262887b136e 0x12545aa832b124a 0x1e4418781e5057e 0x8c02785ab09ba) (w 0x3dc47086d681b7 0x36c4168493034e 0x137426b82bf0b3e 0x4aa06dc023009e)))) (q (q (q (w 0x1d9405e85a316aa 0x1240268381068e 0x6a457e85011262 0xddc3ea87c300aa) (w 0x1b8c15f882d0926 0x20343c8883109ae 0x125c21a84dd0de2 0x13c2d58023083e)) (q (w 0xe1c391405581b6 0x1240af81a79262 0x1dc20d4c36b0366 0xd2c38582fd0cd6) (w 0x2f447e849f0656 0x26dc15381630406 0x1b5c0d48595091a 0x7c40f981f510b2))) (q (q (w 0x125440688310f86 0x26ba0d4c6e311c2 0xa7419288c50b1a 0x69444f81790faa) (w 0x2d540d484470dce 0x1e4406d80550a0e 0xe341fe84dd152e 0x107c21a880d0de2)) (q (w 0x1b8c15f859f0b56 0x13c01184d7106a 0x156216881c8047 0x75a011c4370046) (w 0x7b412a85950092 0x23842a58a710dae 0x137c068818101b2 0x16ac2cf82bf09ae))))))) (q (q (q (q (q (q (w 0x60c2ae80408093 0x1f24011859f0926 0x34626f85ab009e 0x202c06dc4750045) (w 0x18c20d4c435085a 0x8c0278497085a 0x26cc2a18b8e8367 0x6cc020845d099e)) (q (w 0x1cfc15685ef0586 0x8c02785cb0012 0x151c3ae41bd8352 0x16ec4d385ed05e6) (w 0x34429887c1060a 0x125c09a84530082 0x8c0d481bd0afa 0x1bda068c8230e7e))) (q (q (w 0x1f2442d88e10eee 0x1cfc06886310586 0x8c027859f0b56 0x36c21684dd092e) (w 0x10b406d87e081a3 0xca068c29301a2 0xdac2638255034e 0xc0d2817900d6)) (q (w 0x167c470804910b6 0x1f2416180d10a9a 0x182426f85ab009e 0x13c3e4802308fa) (w 0x172c1bb84df0b56 0x17b2019c0d10a9a 0x1d343ad85d10cee 0x208a024c5bb1522)))) (q (q (q (w 0x27bc19d41a7885a 0x21d425f80270f96 0x2cb458086a50d4e 0x9e09a8a910ce6) (w 0xf642868a950de5 0x1f2c2e741a9939e 0x2c6402441bd9522 0x126367888311fe)) (q (w 0x6cc020853101a2 0x75e06d80330046 0x9344bf81a9004d 0x168c0954027826a) (w 0x106c3c780bd027a 0xd0410e804d068e 0x1b5c1b583ad12ce 0x9c3f082bf11c2))) (q (q (w 0x10b407b87c103ae 0x1b8c027859f0b56 0x125c2e580d10a9a 0x14c42688493092a) (w 0x8c01981b30082 0x1f02013c0db034e 0x276c266404d885a 0x65451b83cd09f6)) (q (w 0x167c2d5803900b6 0x1344249854d009e 0xcc02681b30082 0x19a4013844101b6) (w 0x6a601180d1092e 0x75e06080c70bb5 0xc0c11b41df8e6e 0x79634e890b05ee))))) (q (q (q (q (w 0x275c0c9823b0371 0x14c458c41f194be 0x3b40b181f08407 0x143c254820303ca) (w 0x1d3458285d50a0a 0x1d540d481df11fe 0x2a4435286470cd2 0x125c068804f0b3e)) (q (w 0x1042688493092a 0x1340d380230366 0xffc1c180db0066 0x2c120d4c0270b7a) (w 0x22b443a832300ea 0x6cc01180270352 0x8c23b80db0066 0x10d4216880a804f))) (q (q (w 0xcc22980268067 0x1542013c02301b6 0x231c23b8249047e 0x4d423889cf090e) (w 0x1d5437786a51522 0x137c26881b280eb 0x273c19b816081b7 0x1bd44ea87cb13de)) (q (w 0x1aac23b886b097e 0x93446386a30d4e 0x4d40d9804d092a 0x1f8403a88ad060a) (w 0x13c06d842d079e 0x15f400481a70b56 0x125c01180d1004e 0x6a60d188a882c3)))) (q (q (q (w 0x2f420a857710dd 0x58403981a9088e 0xc14456806f0ed2 0x69c2cf85b300ea) (w 0xf3c3f0813501a2 0x242d5804f01b6 0x8c21680270afa 0xc40b04075892e)) (q (w 0x206a018c04f00ea 0xc40198211086a 0x1aa43b94031804e 0x13c15f82750be6) (w 0xeca03ac0310896 0x4d41208477037a 0x10b402087e10a62 0xcc0d9804d08a2))) (q (q (w 0x125c5488475034e 0x8e03a80230062 0x1d6397837d1701 0x1634553852b0bc5) (w 0xdac0bd84c9098e 0x1b5c0d2889f02f2 0x167c2d5861b10b6 0xc422580d10a9a)) (q (w 0x13c26f82c300ea 0x8e013857d0046 0x4a2013c2110dd5 0x1a24326878f0e3a) (w 0x8c4202816310aa 0x57c206822f06e6 0x16ac50c85c5016e 0x84401984350b36)))))) (q (q (q (q (q (w 0x124c25380270082 0x125c21682cf09ba 0x1a02018c023051a 0x5d203ac27b116a) (w 0x106c20b84510ade 0x19ac456875d0646 0x10141a381ef0d1e 0x219c4c481fd02c6)) (q (w 0xd944b3819100ea 0x1042988031077a 0x3240d3827b1522 0x10b401382110066) (w 0x1f82018c023092e 0x262456b827514be 0x1a3c34a88ef0c9a 0x8c10880c904f6))) (q (q (w 0x2a343f04041892e 0x9ec4c48ad704ea 0x2de24b80230422 0x96c40480cd0fa9) (w 0x1da42f985d70662 0x4cc17e87e10322 0x220454682b5025e 0x2dc344864d154a)) (q (w 0x137401880410f1e 0xcc21687a5004e 0x8442cd827b0b56 0x13ea013c4970046) (w 0x202a018c46108d6 0xec595404195fe 0x22040788ae3042e 0x1b94335864f0c52)))) (q (q (q (w 0x108c4ae82f505da 0x203406483fd0032 0x9ec40e8831105a 0x16ec55f8a8c8077) (w 0x1a0443584ca816f 0x6613d801910ce 0x22dc20a83a50731 0xff44a984451062)) (q (w 0x21ac064827b08ea 0x1a2447f86810db6 0x1a3414940cd90aa 0x114c39b87e10ade) (w 0x1d3c066881d0ec6 0x2154344862911fe 0x10dc24b84b30192 0x1254013857d085a))) (q (q (w 0x224a068c02302d6 0xd8401940db8526 0x296c15940d181a2 0xf14264835f091a) (w 0x16ac259842306b2 0x9c2be84dd04f6 0x2caa097c1910046 0xa5c52a817105da)) (q (w 0x55c10b866303d6 0x1b9433586291102 0x9ec54884b3025e 0x34401180270afa) (w 0x11d401d4157892e 0x10d421b84970966 0x8c013857d085a 0x91c36e403b892a))))) (q (q (q (q (w 0xec01f812f02ae 0xfe0688023051a 0x12240b183e90ed1 0x18a4377812f90aa) (w 0x1b6445682930592 0x2bfc06487370fc2 0x207440587c108a6 0x10d421b84dd092e)) (q (w 0x8c013857d085a 0x3c422b803c82af 0x32420a8445048e 0x24fc1f088ad051a) (w 0xad434786950c9a 0x12cc0ab803b007e 0x10dc24b802304f6 0x344013857d086a))) (q (q (w 0x18a437a812e8077 0xb24346874f0e9a 0x114c57f87e10526 0x125c40e880b0f82) (w 0x10d421b84dd0046 0x344013857d085a 0xf8201ec03b0ade 0x10dc01d803d07fa)) (q (w 0x140c245403b886a 0x124c00c82f10fc6 0x11d441887c3105a 0x137424b85ab06c2) (w 0x8c013857d086e 0x2c409340198076 0x1604448833901ba 0x22c44d1817f0f1e)))) (q (q (q (w 0x13542b787e10592 0x2bfc064859d0926 0x207c3e0815708a6 0x64332881d1016) (w 0x125c011828d01d2 0x10b421a843709ba 0x6601d80270afa 0x81c00782e50221)) (q (w 0x16ec4d188b10f1e 0x137414680e90b56 0x3242298019035e 0xec40f84930b3a) (w 0x10dc40e8aff0fc2 0x125c01180270afa 0x3e21684351016 0x101424983470ec9))) (q (q (w 0x11d40b18831105a 0x16ac25980c9019a 0x10dc26e84970046 0xf8400780190076) (w 0x3e21a8437001e 0x6609e85fd11f5 0x1222011c22313a1 0x28ba013c69b10ae)) (q (w 0x245c52a403b84da 0x1d0c4a5403d8ba6 0x2e642e9403f8896 0xb0c02740b185ea) (w 0x34644289d2819b 0x22243a183d90b71 0x123c29985070d1a 0x154c1a7412f8b76)))))))) (q (q (q (q (q (q (w 0x11dc097845508fe 0x4be2998507091e 0x13a0abc197067d 0x1534149415f857e) (w 0x13623a804c82c3 0x13a0b8c0fd024d 0x136454541758f3a 0x142c572849e82f3)) (q (w 0x6a621b87c6834f 0x176206cc0d9009d 0x13a0d9c3d90a1a 0x30c14a41df850e) (w 0xc6c18f82130572 0x7962fb86068187 0x1c420f5c2bd009d 0x22441338375023e))) (q (q (w 0x5ee0bd804e823f 0x13a0f8c2a5009d 0xaac0274203854e 0x82e151804e840f) (w 0x372108c887009d 0x35c02740dd851a 0x33e067804e81af 0x13a109c29f009d)) (q (w 0xaec02742178b4e 0x6060c0804e843b 0x13a111c285009d 0x62402741838306) (w 0x62e0c5804e8313 0x13a117c88b009d 0x1f24027423191ce 0x8ee4db804e846f)))) (q (q (q (w 0x13a11fc9b9009d 0x1fe402742418812 0x96e4c2804e848f 0x13a133c2e1009d) (w 0x2a6c02742759382 0xde01b804e84ef 0x13a141c28d1561 0xa345b842859612)) (q (w 0xa36296804e850f 0x13a085c10b009d 0xa84027429d9186 0xa8630d804e853f) (w 0x13a07bc0f7009d 0xb740274025804a 0x8ae115804e8547 0x13a12ec25d009d))) (q (q (w 0x1b9c02742a58d76 0xaae2c7804e854f 0x13a156c371009d 0x19c02740d581aa) (w 0x61e0c3804e80cf 0x13a15cc4cf009d 0x3c408404f8e96 0x124c38742bb9032)) (q (w 0xafe4f688dc857b 0x100419b856f0535 0x1e3a161c4150836 0x15cc25c42cf8d32) (w 0x146c2c6895885bb 0x1052170c4e31366 0x1a4c456871305ba 0x209c29981ef0d1e))))) (q (q (q (q (w 0x21540b18ad705b2 0x112c234880b0192 0xb243e0819702be 0x126216cc00f1042) (w 0x1d7414a82971632 0x172c13d88230cd6 0x14cc3d280cb041e 0x7440f82e1104e)) (q (w 0x1f040af85e10a0a 0x20842f983130592 0x1294405401d801e 0x7bc00e80bd0192) (w 0x1f040cb815f05b2 0x17cc00788210592 0x32e0648032803b 0x105c019429782be))) (q (q (w 0x209c29984b90ae6 0xd1c00788211566 0x1a4c389868f115a 0x11a420d880a85b3) (w 0x1f040cb82d90896 0xd1c00788210592 0x207c34788ad052e 0x57c13d8297068a)) (q (w 0x20841a382c90f82 0x57c13d82b5001e 0x208416487c1032e 0x23bc00e4297801e) (w 0x9ec15a82970d1e 0xb243e0819702be 0x57a00ec00f1042 0xb243e0819700ea)))) (q (q (q (w 0xb0a03ac00f1042 0x22b443a864d166e 0x114c15a868f0d2a 0x21540b48437103a) (w 0x65c21a880b0192 0xb243e0800f1042 0x9ec00e882b00ea 0x59a00ec49502be)) (q (w 0x21544ad40c5818a 0x2b5a03ac07502be 0x57c1648075003a 0xec437484fe803b) (w 0x13a42c3843b0952 0x18bc3c782fd027a 0x65c00e85cb0b76 0x6bc56b859d02c6))) (q (q (w 0x3c41085330a9a 0x65c17e862e80eb 0x59e00788210a66 0x14140b38a430659) (w 0x1cb425c856d0bba 0x17cc0f786930e26 0x161429980751056 0x2b5c2ce8197003a)) (q (w 0x1d60078821035e 0x23a423184551111 0x11c423b867911ba 0x14cc31789f90612) (w 0x17fc415881d0b76 0x65c3f988230be6 0x596007882102ca 0x740b284e90b6d)))))) (q (q (q (q (q (w 0x6bc56b859d00ea 0x209c2fe82ce80eb 0x1d600e87a500ea 0x1d603a88550065) (w 0x1d20b2c0c912b5 0x1da43e0869b130e 0x20743c785490a9e 0x743d285af086e)) (q (w 0x153c3c7407582ca 0x2441041658f4a 0x88c10341678576 0x7be09f831482d3) (w 0xc4211fc23f0959 0x2d2a14bc3d307ba 0xb0e283850f1606 0x17920d9c4550365))) (q (q (w 0xe32164c8ef10ea 0x26a42f342cf8012 0x2bda16cc1e90ede 0xbea16ec3510a3a) (w 0x1b2c16b85770e6e 0x1914456886b0566 0x297c30a81f90c8e 0x2f406c880b0746)) (q (w 0x1dea06cc1351046 0x144a00ec01d0596 0x17dc47d42cb860a 0x3460688af285af) (w 0xb962b88a811665 0x1a4c31787131665 0x65c182862e85ef 0x2bba17fc53305f7)))) (q (q (q (w 0x2d9a17bc19705ee 0x2ec41443038292 0x10d4188c4270177 0x20dc2138980862b) (w 0x65c24e431b886a 0xf9c27d43238322 0xce642e8880866f 0x1b4219dc0e51509)) (q (w 0x18a41d4833f8e9e 0x80418c43418b76 0x462124c2490aaa 0x1f1a1a2c07901ae) (w 0xe2c103404d809a 0x22b443a84128697 0x1f0a1a7c2cf07fa 0x13a026c04d0352))) (q (q (w 0x10dc37d41a98b8e 0x2db21afc4310852 0x177a1b0c73b001e 0x4521b2c5dd076a) (w 0x20fc49d436b9592 0xdc6185886b1106 0x14cc48388830041 0x8e06480228043)) (q (w 0x21840e289f70685 0x9f41278239115a 0x282c32385750aee 0x5ac064869b016a) (w 0x1ae4099805f0056 0x199a05ac80b0b96 0x8618281570042 0x1514049c09307a1))))) (q (q (q (q (w 0x183c1f7837306f2 0xb842e281f306a2 0x209c2f789b30486 0x1e940b181890042) (w 0x1772010c00f02ce 0x138c2f784a90b1a 0x237c31e81578a36 0x14cc17282fa82cf)) (q (w 0x5ae0078821104e 0x32e47c80cb0ef5 0x23e43bd813501de 0xcc0848437103a) (w 0xa0a065c5ef0196 0x3c0ab82e1062e 0x207a084c5ef0b36 0x6bc27781090196))) (q (q (w 0x23e40b3877a8197 0x32c0d78437103a 0xac18a80208213 0x10dc40e88f90ef6) (w 0x3c41080cb032e 0xf2440540218212 0x23e43bd80cb886a 0x362084c437103a)) (q (w 0x33411b829d060a 0x13427885ef0212 0x207447c877b0042 0xa4c3f04021886e) (w 0x25ea010c54d0042 0x1d414e810d0286 0x1dec27485b70b0a 0xdec40e85f311f2)))) (q (q (q (w 0x1d600e87a50b36 0x53452385c70205 0x11ac03a80b50ed2 0x8447c877b08d2) (w 0xdec40e85f3009a 0x1d600e87a50b36 0x1e9403a89a30441 0x1d600e85f30b36)) (q (w 0x1d43f0819702d5 0x840078821009a 0x1d427a823680eb 0x91c0c18284816b) (w 0x1d40668021016a 0x40e3a885ec816b 0x18b41248a13096d 0x19ac39686a30eba))) (q (w 0x207c159869310d6 0x80c107818304f2 0x208c06c80250416 0x208441385330fe6) (w 0x207418280cd001e 0x166c01080750be2 0x17cc3f088f90ef6 0x21816a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,80273342496881),(2,139104396026049),(4,16979255381),(6,119860593524869),(7,2040039),(9,119860593524871),(11,119860593524883),(12,9187564022332774432927),(14,1121513967912951894),(16,1139547609284395060),(17,37782510914157413711216665),(19,34155733486817281222803473),(21,8412152194057900466201),(22,8117486221324924960912),(24,139104328851662),(25,16710811732),(27,140754468642868),(29,1153027619828342929),(30,4612235516959581970452),(31,1855604550901047397),(32,529902414494705247877689942041),(34,1445703311289425927),(36,103065538317132801738752078),(38,1376296),(39,1126006022265364532),(40,292768063391211537),(41,262474421489161483201370275844),(42,136904230830166),(43,7305658338148367868039),(48,15089945617330784911409),(51,72542670381285960838185012),(52,614073875976925149342383358084),(55,4169401060404111065105),(58,1139547609285066838),(71,6862963503626974257287),(72,1153045214363517087),(73,8781587041620982096031),(74,113260906021007),(75,210014908588079),(80,112710613344391),(81,7674638250120938897544),(86,136354543149262),(87,18858000422),(88,114859316620756203868667949),(89,25703202854),(91,68726859243573),(92,1139548160047939757),(93,16644751573),(97,3568538477255042852988783921808678113652244500),(98,11363433067675876794373),(101,75263527914370661030993945),(102,136901614182452),(103,10000425012),(104,4612194981816908103740),(105,10268876852),(106,869284898304729140),(107,10000310324),(109,136896714539072),(110,7822104116319625445429),(111,9445818460806594437293),(112,1116980129031184516),(118,14942245541958624911366),(123,1044961022799028276),(125,37783433377473435775156301),(129,4501514521223411400766),(130,134704940146875),(131,9334921798841399500947),(132,1121513960731320373),(133,828749752678113332),(135,66800826099900788803485832),(142,1044962114592628775),(143,544756488549490770724594638993),(145,58337201673478511736791182),(146,626471413245720453040263413920),(150,4612100396326712680473),(151,309519165886922851918858076226),(163,8301967182756440096913),(169,68009752068149049088393352),(170,10773348927599370608644),(172,218259904036963),(174,7707625171273863005475274276421678),(175,136902151184436),(176,16712081601),(178,9445696842174769209430),(180,1098981124422664244),(184,855771900802154643),(185,9445602262734303699104),(186,1098979476094623796),(187,10773348923201055662084),(188,1085498367583903910),(189,95119098552372),(192,92919806599220),(193,125905424130100),(195,869289846107054132),(196,125905692565556),(197,125905155432500),(198,8855513612460160712849),(199,1026915284316102788),(204,132506654990502),(206,6912925703),(207,122113314206249757130006560),(211,111234309995293603084910637),(212,1139516821147476020),(213,126455515512999),(214,126455515504774),(216,115154353777909426801123369),(217,4612194978516762591264),(218,13134644792563942072388),(221,732948758531360015135107252228),(222,15090697706922072866841),(223,34156139261143708042731537),(228,1843224),(230,122113314174702019414425632),(231,309517049565640635083299201070),(235,462804790350093481308189430282136003452934),(239,12013690932),(240,18611342099260499994968268333807779889),(241,1769972931565568044),(242,1139543211641413805),(243,118207298977924),(245,106115288473652),(247,1013414380434514062),(248,1098979476094877748),(249,102266259734690),(251,1387137825576951828),(259,1098976176620339252),(261,101166076821556),(264,720663361419837492),(265,101715899752500),(267,16443547700),(269,1216014784571498502),(270,106115288604724),(273,12550823988),(275,126456656355462),(276,37782510914142569163391001),(277,1139548706783264820),(278,16643784788),(279,16442687540),(280,1153060609606778932),(281,72845418439608621499465887),(285,124806919127092),(287,604184865318294815094921658420),(288,118208171499572),(289,1153060609002873019),(293,1099010815733571789),(301,9445872497402301284404),(302,9261292448533921988660),(307,77378373727299021837598772),(314,1031425481684066356),(315,990898031229607988),(322,135802035404852),(323,8264825944947502260245),(325,1085494519158989007),(326,1031430429486555188),(327,122113314206249757130063904),(328,14094753691269427855407),(329,16711688304),(331,614071458125209349542170599505),(333,1711436586065436741),(335,139102516609076),(336,139100570148916),(337,869284898304852020),(338,1031422182813761588),(339,131951395651636),(340,123709890871443),(341,8449437529463264780340),(342,72846562344937014544752692),(344,1387141674538803220),(348,1085494519158644788),(349,14227914836),(350,1099005318040682629),(351,567611759361745005446402918074190282473516),(352,770030744659466993303550107668),(353,2535581007852476854415173825634308),(354,1121494174018994228),(355,1153054010859167937),(356,126035128867268016761905172),(357,508963389520224297),(358,549499634591768623),(359,8322211925),(360,1116994422614433833),(363,76473450290564717329252511),(364,74960522038530166714597392),(365,1135043459968409693),(366,1099010815599329485),(367,126035017979635242799349786),(369,105015844151461),(370,554003234218844198),(371,1116971878934913049),(372,11363577191111498047513),(375,16644841556),(379,495452588020768809),(383,549501283858915369),(384,563009331411771440),(385,8892344059559383679135),(390,2271904725501417417617634327117868),(392,2031829),(394,213),(397,1835221),(401,9150657044827888492583),(403,9003096605238333579428),(404,1843284),(410,7637821338010592051336),(411,1080983771363770513),(412,11437850621594886733877),(413,7933032301282316247175),(414,224307217989731),(415,15938549896716266938413),(416,51343966918200530299349478621498015797),(418,990879888683606068),(421,841872977756834610473790373940),(422,34156213174254881670037540),(423,1032478868691268590847188967502),(425,1062970472298815621),(427,1026937276964839556),(429,7637744768021773295752),(431,2072801),(432,119860593524838),(433,981902929958592674),(434,77380587633871627583520940),(437,8855504633851362410650),(438,58337459990953086084710559),(439,9076838533990616129671),(440,227057338851375),(442,7674638263316085088398),(447,139103590523025),(450,15053020595190753755202),(452,923326993851793540),(455,932334193106534532),(456,1135030266232471759),(457,139104597410011),(458,986377388634980484),(459,762659319474357767117593583620),(467,4132561619850535206916),(469,72846340956972236466946222),(471,16980574295),(473,123314344747336099095494722),(476,134702926618783),(477,114859759342613973703311405),(479,1824012829767278596),(483,8117351107838478549137),(484,436895897461628953),(485,77380144848956866029813934),(490,139102919516319),(496,123159530102868),(497,11806479192864682352657),(501,74356981655105213906043030),(504,8892253978219376681096),(508,93696326290080789975941157),(517,1396172514904227881),(520,562996687028002841),(524,9150630004536279687270),(526,66498041319243261653688460),(528,1612349146651091027),(543,8560329699925943435414),(545,1139544861982875868),(548,32040297760945562395926534),(556,262472305979671137239970709570),(557,119688268305299409180672066),(561,309519165997544756919495245870),(563,270245116848054292),(566,1139548160517701811),(577,1117010915759415428),(578,3137817),(580,12987016787981905371153),(584,222108194734179),(589,2150183032292206961375767458684948),(592,131956496638158),(593,3023157),(597,1062977070777794724),(599,990887036515991697),(600,131401304367238),(603,32040113230447832239292460),(606,633893309312739967149812801637),(607,3449113),(608,56630687875113),(637,131956026753228),(639,1135039063399170220),(644,34088887427092),(650,633899355712766039505866326175),(651,66498963728517734570541196),(652,61147003104704680988997221355635703874),(655,42540184500305487898016371450104266911),(659,279807395833728110513388732462),(663,2892073),(666,60479716868155),(669,16107044928),(671,136904499298328),(675,8782592875430665097676256128008217),(676,9445602261633315627153),(684,3925084980185476497832361012339828235668865028),(689,1153054011261837488),(690,139104395829441),(692,1085469776657268881),(693,7637807818416556556433),(700,20771479621279251839931340023090495532),(703,15089733919008555704326),(716,8892199926227688104071),(720,623994323171112632275012427829),(722,549493036447744019),(724,1720513053948624943),(728,141304224686144),(730,277330607474187983474303238160),(736,1085491220020068545),(737,37783101232484671847628841),(742,1261054627659587589),(749,462804790350093481308189430282135533568004),(756,32040223973969267557703684),(764,135802438246559),(765,1153045214430224529),(774,136902083264576),(775,9335034403677772824780),(776,1769950938648330244),(777,2398355975300804935697),(779,1022623705040790198749849878547),(780,1823994134176776196),(783,4612194980714980540464),(784,15385147558008749203476),(785,292768063861080096),(787,3547433),(788,3547445),(789,227054990180414),(791,549499634591449126),(793,2535563671855448907461402672087084),(796,3481873),(797,3547409),(799,14352044320389790793794),(800,14499618272979467206722),(801,88521356869648),(804,29319845686888028522807328),(806,3514649),(807,3547417),(808,3219739),(810,138555176222816),(811,3350817),(813,58337017206038325001142422),(814,3252517),(816,743181909782331525),(821,3547447),(822,3481897),(823,209464347910182),(824,14794766178158820032578),(825,14942340130748496445506),(828,1842030525603495980),(829,959346993972412502),(833,10920981420936486133777),(834,477416199211614252),(835,1121476580557750358),(837,986392782737498254),(840,3137847),(843,1261061224729354257),(844,9445818439364708155551),(845,10330613552982870097937),(848,77378373691276822358261919),(854,3547457),(855,136902083354688),(856,188022327394323),(857,3252551),(858,3579082725447983898644),(859,9335178535360469524700),(863,954843394345042004),(864,1878068121400131634),(865,14610298737421724516418),(866,1896082519909613618),(867,864771401797632064),(868,1134987379439861884),(869,20804149295),(872,14020088513050473570349),(873,1531274456545517588),(874,58337201673479062096584846),(875,131951194325124),(877,3383639),(888,1139533865390080096),(890,3514721),(891,963850593599782998),(893,139104865665236),(894,684627416702812184),(895,1008886589873487968),(897,136348636086288),(899,391859901523542054),(900,855786744276312206),(902,4612194981816908087334),(906,309517049565681169678968627225),(907,1441214007527809041),(908,549501283858890793),(911,16913186940),(912,1126023616599310495),(914,106390084249001693230407705),(917,136903425425432),(921,15034138782),(922,37783433354950489970221076),(923,12544348973407935283220),(924,169876224376840),(925,136354073264332),(928,123709890871429),(930,1715933587817988144),(931,58033051464417626089234457),(937,4612122914324513988633),(940,4612194981816908169281),(944,12953329680),(950,4237311749177297981555786200275051154778791982),(954,767607453075401378162251472921),(964,9335137996365948010660),(985,130857387729111),(997,1261030437799796743),(1002,74357793388417197140197542),(1018,3394583752916427022356),(1021,15384967400829514850324),(1026,136349240836228),(1028,869296994543485073),(1042,12544240884268098854917),(1066,1387155418031357977),(1072,3416421),(1073,34156213174253781957345348),(1075,1387155418501259289),(1076,9445818439365110784145),(1077,3383607),(1078,279244069765586952),(1080,279252316102795284),(1081,382840056743985177),(1082,3416445),(1088,20804255797),(1089,3383679),(1090,3137917),(1096,869299742987010207),(1100,786456),(1101,136350247157824),(1102,139104865722574),(1107,7932847631706153353351),(1110,3416405),(1112,40546159957512829663711936759556907028),(1116,210015110414398),(1117,37783101291024319976538160),(1118,4501500985682430394400),(1123,175926222913568),(1127,4612235513113841639501),(1128,4612194985665198800944),(1131,1153060609002873052),(1132,140754468831411),(1133,990882638469431429),(1134,262470492037476332793191841836),(1135,16980549684),(1137,968383332164452484),(1140,123314603042287727034376258),(1143,3416373),(1144,140754468700371),(1148,1253462),(1151,3514709),(1152,855786744276312214),(1153,8376944688194368188018378387767378),(1155,3383655),(1157,1819512527466643500),(1162,2271899778577775274351287710793772),(1164,20804059155),(1165,1391681012522254396),(1167,208915598639164),(1168,170428664791078),(1169,292761466791313440),(1172,3121495),(1173,1711498158918287452),(1175,15385147574503101579341),(1185,1153045212618490032),(1188,936845490254913669),(1189,1711436585461653596),(1192,633901471333153050184327495884),(1199,14020088513050473668653),(1200,1783483730447679532),(1202,1153027619828400287),(1204,37783433354950489835978772),(1205,4612194984565821636688),(1207,1787965337157812228),(1208,15200680126069894455316),(1216,16644751457),(1220,11363577184513824161817),(1221,4612194981816907989030),(1232,3394583760613008416788),(1234,1657386792527913008),(1235,563000535318757408),(1236,1116998822943662096),(1240,125355601207437),(1251,1071970524056510609),(1255,12987016787981436035104),(1257,1711436585461653564),(1258,20804255763),(1259,32038895677780574549164076),(1260,940872212773663052359887339564),(1262,57430433512784046031290513),(1263,208915598762076),(1265,2535563671855522725962894901887020),(1266,16644759636),(1267,210027525054511),(1268,76473561164703735578198178),(1270,1878069770868924493),(1271,10330559509787811454981),(1273,136355616866513),(1275,107606942186589563183054925),(1276,67077121941551),(1277,1441220604597854240),(1282,10920927381589449711621),(1283,2213848007115335213076),(1287,574473094822490826252609454212),(1293,9150521906050125414545),(1296,1824016129711505474),(1298,9076883579334148350118),(1300,12987070831176427241489),(1301,1085473625552068770),(1306,35738154868784),(1316,58337681396924563942793361),(1322,169328817643540),(1323,20804280370),(1324,1878069770667573301),(1328,1837528577592639554),(1331,1071984270166999255),(1333,139104396026081),(1335,36875853429412795251048468),(1337,1400686560898859058),(1342,9076766473646993825927),(1345,58337459990953086084702361),(1347,1153054010859290784),(1350,20804280373),(1352,67),(1362,1261054628464951321),(1365,13577366650333441073200),(1366,32039744295566358048260140),(1367,32039854985043497655459884),(1372,869299194036617361),(1376,1130538760830238870),(1377,40546159957512829663820024801894563925),(1384,12027628455864977121286),(1391,1860157077789138982),(1393,11363649242107862130708),(1395,1067474069577007252),(1401,1720443784716410942),(1402,4612194981816908103728),(1407,4612122914324849532953),(1410,1711436585126027349),(1415,1261054626585796616),(1418,15089733912412425437188),(1419,14020088513050138288205),(1420,25636487227),(1427,1153045214430232721),(1430,1819512527936544812),(1431,15385147574503235821645),(1437,1012738319093439253098075930628),(1442,14020088513049668362285),(1443,12544240884268099321933),(1444,3763487110841554223108),(1451,210014909087809),(1453,11363649248705133256724),(1454,1819512526996881452),(1455,8376937254509023636203131195768838),(1456,1711436585125814331),(1458,13429734148748914294845),(1474,783720904035393691),(1481,15089819494548301324294),(1483,15385048483766427336781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2012c0c9140d 0x1d600e85f302ca 0x8403a81090fc1 0x1d60ec804c8043) (w 0xa8a05ac1830099 0x62c06a40d981a6 0xcbc11182e281ab 0x52c06c828d0666)) (q (w 0xa7c37d40d983d6 0x42647c81eb083e 0x1a60f5814100d1 0x5ec033826f1505) (w 0x19e151815b03d6 0x180c515825d009d 0x3544488a83065e 0x19c0f58141030e))) (q (q (w 0x19e08482a302b6 0x19c03480e10215 0xec040406783d6 0x44401789b1076e) (w 0x5cc13381e904ee 0x52c15181eb01b2 0xbc21e8602805f 0x2414f878c8077)) (q (w 0x2647c81eb0076 0x2401785ff0f2d 0xbe16287968013 0x2421c843d00cd) (w 0x10f403387328013 0xba01dc8f9083e 0x180418181730446 0x56c004803b02a2)))) (q (q (q (w 0x2606981eb0546 0x81a017c1d50099 0x3c410403b81ae 0x1d7c09a876a80cf) (w 0x4c409b877c80d3 0x3f4067811281a7 0x36621a87b481ab 0x1afc16781e70ded)) (q (w 0x11d437f40d981b2 0xe3c39d843301c3 0x19ec06c8389072a 0x4240f3860e8213) (w 0x3641c78389072a 0x13cc02640d98d92 0x42e21586fe8213 0x1a2083c289020d))) (q (q (w 0x5142cc406981a6 0x43659782ce81a7 0xb32088c217047d 0x13dc48a41138a7a) (w 0x50609e86d4826f 0xb0a0a1c2f10591 0x16ec148414b89ee 0x55e09e851482a3)) (q (w 0x1320adc0c90935 0x98c026416584c2 0x5ae132804c82cf 0x1320b9c17d0099) (w 0x954026417b82f6 0x60e136804c82fb 0x1320c3c26f0099 0x13d402641c589d6))))) (q (q (q (q (w 0x766273804c83ab 0x1320f3c4ed0099 0x138402641eb89b6 0x87610e804c8407) (w 0x132110c2710099 0x96402641c18382 0x8e612b804c846f 0x1320e5c1cb0099)) (q (w 0x1b4026407380e6 0x18e031804c80db 0x132035c06b0099 0x68402641818302) (w 0x68e0d1804c8343 0x1320d2c1a50099 0x614026417f82fe 0x1c6038804c830b))) (q (q (w 0x1320e3c1c70099 0x33402641c38386 0x7460e8804c819b 0x6aa026c1d30099) (w 0x6bc0c741ab835e 0x6be0d782d2831f 0x74e10b80b50959 0x74a11fc89102ad)) (q (w 0x10f440241d383b2 0x2bfc14986c6848f 0x91c37e80d90006 0x732001c8050216) (w 0x38206cc13107c6 0x20143438805086e 0x42e04b85b481c3 0x161c0e6c3730849)))) (q (q (q (w 0x732123c4ab0952 0xd5424182470af6 0x3c42241cd8956 0x87419642479096) (w 0x5ac11b81f28493 0x9562d888d6846f 0x10e05480430149 0x382052c16b00e9)) (q (w 0x4ac07e80ff011e 0x14cc1a0408f824e 0x95e21e883682d7 0x108a12cc2ed0561) (w 0x14f445c425d878a 0x1ce414c4261860e 0x5ce0b9804c84c7 0x11c0f9817b00e9))) (q (q (w 0x53c19840478342 0x11e02381d0829f 0x5c009800d01c1 0x1ec0b3820c801b) (w 0x82403a401382fe 0x1841c24017840a 0x1f404484fa80c3 0x32021c043014e)) (q (w 0xa0416f4089811a 0x19440f180f90b7e 0x4a07cc2530cfa 0x5ec05240138a52) (w 0xa9c1b48a7c814b 0x78e0f8820b0b2e 0x12a41a385950695 0x382102c2170956)))))) (q (q (q (q (q (w 0x2e00a800b0022 0x60c4a480430005 0xc1f683368007 0x460c18ab88007) (w 0xaf200ac2570ef9 0x88c0f84185830a 0x1ec0b380a88413 0x12243b440a98276)) (q (w 0x1b5c4718a7c84af 0x35c46d820684cb 0x996005826484cf 0x132136c2a70555) (w 0x29a137c0b503b2 0x88409d83f10112 0x13f427c8b568113 0x9c62218788814f))) (q (q (w 0x17a213bc3bf082d 0x10bc3c3427d8052 0x23bc35580c28507 0x1e1a061c6470c9a) (w 0x107c1e4828991f2 0x1644236428d885a 0xa645ad827c8523 0x1dba13ec8ef0ff6)) (q (w 0x2264f987030112 0x279214ec64f1549 0x107c019429f851a 0x382146c29f051a) (w 0x2841a9811501fa 0x4ec39d852100fa 0x6aa050c3f707aa 0x10a441b41ab843e)))) (q (q (q (w 0x32146c42d051a 0x2244092407d80fa 0x49600581e5027a 0x40a14fc4a30a31) (w 0x18c11341038a66 0x58c00881d100ea 0x2372008c18310aa 0x18e52a825905ea)) (q (w 0x143c36881f70e89 0x4f4187833083ef 0x22c08381f2844f 0x6440578aa48117) (w 0x121458c40af84f6 0x7f400f82f901ea 0x3244338855072e 0x2a9200fc69d0cbe))) (q (q (w 0x14cc00f86890c9a 0x14c414f801e81eb 0x288407a88470f66 0x212c146847f08ee) (w 0x213c228844d1006 0x1e1c2e58481092a 0x10b441b84271032 0x3d62f58872803f)) (q (w 0x149c2ab81f90049 0x178a012c20f1216 0x171c07f83b906d6 0xa7e5578872841f) (w 0x7d4448820f03e5 0x3d458c8025053e 0x288414e87310eba 0x112c23f848108ee))))) (q (q (q (q (w 0x114422688031096 0x4f413d8841109e 0x2c14687ed0f2e 0xa5c054808a804b) (w 0x1dbc38181831436 0x2c09e83d307ba 0x206401288368117 0x10b42138787003e)) (q (w 0x219c1fc8854803f 0x191c32288ef10d6 0x120423b83b3037a 0x1e406e402584f6) (w 0x7b4083841d078e 0x2c09e8a490656 0x200c425802481bb 0x7c40c87870b96))) (q (q (w 0x10b441b8427051a 0x79411f8124803f 0x7c2d887970016 0xa3421687ed0896) (w 0x7e216883705b6 0x12ba012c2f5155d 0x10a400f40f5829a 0x49629c8578803f)) (q (w 0xcd200fc42f003d 0x4ac241807900da 0x1b60c1813d011a 0x277203cc0c90d69) (w 0x41c07a81f31122 0x1c0c00180e301fa 0x22c03c81330ede 0x7c3cb813d07aa)))) (q (q (q (w 0x206441b800b109e 0xb62001c787084e 0x234036889100e6 0x22c03c81330ede) (w 0x213c00f8797027a 0x1e1c41b84271032 0xe0058003113a 0x8a03cc0e30849)) (q (w 0x25c2045c47111d2 0x1ec441820d0a0a 0xbf44488af302fe 0x4cc3b781830662) (w 0xbd442086790116 0x3243a9812f05da 0x211c4fc84271032 0x200c425801f083e))) (q (q (w 0x1e5c09e85bb109e 0x2a4350408b8016 0xf743b787030306 0x1e5c09e802307a6) (w 0x48421240238016 0x1c0c533809f0b26 0x63403d820306ce 0x1dbc0c183311122)) (q (w 0x109c40c80230266 0x1e5c09e808b0b5a 0x213c00188530c06 0xe0058787106e) (w 0x148c08485630795 0x89c198873b1122 0x16c40c3813d07aa 0x2c00185650626))))))) (q (q (q (q (q (q (w 0x246c52a40238f2e 0x27e05782328117 0xb60058b850059 0x382057c07102e5) (w 0x6b4057848302e2 0xe4404f802d0676 0x2882057c8190212 0x1fd400d81770692)) (q (w 0x212c00f84830452 0x1b4057401b9006 0x61c09381010e76 0x21c2036c427027a) (w 0x28841cd806d05fa 0x197448588030036 0x211c4fc82f512c2 0x20dc2dd808b05da))) (q (q (w 0x20644258853003e 0x38c32d406d884e 0xfdc50d81010152 0x4cc3b780890e06) (w 0x61c41b878700da 0x2c09e80230006 0x2b9c01a835680db 0xb40e385670702)) (q (w 0x289404f828b0a82 0x7ac2d6839107ca 0x12c40bc402d86ce 0x101c345836f012a) (w 0x61c195802d001a 0x23a016c5ad027a 0x19744a480a90036 0x258448583f700e6)))) (q (q (q (w 0x21c417e830b005a 0xbb409e81871096 0x20dc2dd808b05ea 0x2c40c8853003e) (w 0x12dc18588708037 0x200c425801b0736 0x16ec04582f505da 0x6e429801f106e)) (q (w 0xfdc50d840700f1 0x6c099876f0112 0x1b42d6842706ce 0xc0c388370f0e) (w 0xbd44b040038046 0x3244f2401b85da 0xe3cb87870006 0x1e1c21383c91031))) (q (q (w 0xe41b80030fda 0x1be40cf89cf1441 0x8e326864f0d56 0x23bc45686d315c5) (w 0x5041ba836c805b 0x1cec168808d07ce 0xd600583d5029a 0xfb408f82d101b9)) (q (w 0x1dbc0a6803508d6 0x32401387970016 0x20dc427801f1032 0x1e1c00187ed084e) (w 0x2c1688548806b 0x1dbc01a86030f2e 0x7c40c80c9004e 0x1fb42138837109e))))) (q (q (q (q (w 0x2a9201ac7870006 0x4d4401884b0046 0x109c40c884f106e 0xce2011c0350f0e) (w 0xb4416b403585a2 0x4da036c00b027a 0x121c238839d08ee 0x21d437c841b0ba2)) (q (w 0x16ec323864f115a 0x7c5528647005a 0xbd4064854d1006 0x3141d340798ea6) (w 0x105420d85d10aee 0x32447788ad10ea 0x1a3c01a87ec8117 0x15343c3801f0116))) (q (q (w 0x4f403688530b76 0x22e3b787ed04e6 0x324016868f0069 0x1dbc139808b0f0e) (w 0x1d4c17a80790266 0x7c09e806d10a6 0x206441b80230006 0x1e5c3f68787084e)) (q (w 0x1b644e80a0806b 0xfec4c481630399 0x23bc45684150aee 0x2a9203cc0c9003e) (w 0x1e2045c1350c8e 0xb442084e50a36 0x2bfc42980c90116 0x206401a8797003e)))) (q (q (q (w 0x20dc3c38023084e 0x7ca001c4290006 0x2c448401f8016 0xb600588088047) (w 0xd8a01ac00b1455 0x2c4f440798016 0x25600581228117 0x147a04fc00b0ad1)) (q (w 0x2c34c40a18016 0x2be00583ea8153 0x55a062c00b0281 0x2c00c40dd8016) (w 0x38e00588e28033 0x8da047c00b011d 0x2c02340f58016 0x11e011832e8017))) (q (q (w 0x11a001c42f0005 0x11e4b2813d02ca 0xa080c029072d 0xa6c5104003885a) (w 0x23fc3a7890b0836 0x1a04344862906e2 0x572083c5bb1522 0xc240cb8a910cde)) (q (w 0x16ec4fc853305ee 0x204457f8848823f 0x20a41d788528243 0x2602093c0030247) (w 0x18a419f412b8006 0x27e40ad8063155e 0x2372031c0c90b76 0x1d3c314825903ee)))))) (q (q (q (q (q (w 0x113c03141418eda 0x1254188881908ae 0x200c42580031052 0x18e001882908f6) (w 0x5361d2839f10c5 0x116406481130281 0x5342dd884b1006 0x11e42998507091e)) (q (w 0x20a4031884108f6 0x9453740638006 0x3242dd827b02b6 0x200c361815907fa) (w 0xc4440c84951096 0x115c23d80031052 0xc41483111032 0x220434888b8804b))) (q (q (w 0xbd40928aaf0283 0x3242dd803d05da 0x212c401822d08ae 0x11ec42788410a0e) (w 0x18c0018829004a 0x1e1c42781270256 0x9422782ee804b 0x96093812b106e)) (q (w 0x2cea01ec0030175 0x2cb413e816f0dba 0xa64030827f1176 0xbc40b582e9052a) (w 0xe1433983fd0192 0x2abc29c814080c7 0xbd4176847b155a 0x105447f874d0baa)))) (q (q (q (w 0xf440c80c907fa 0x20a43c3884b1006 0x16ec42780250006 0x32439a40bb824e) (w 0x2ec286803d1032 0x943c380031052 0x11e409385bb109e 0x2a2012c0031052)) (q (w 0x1804198403d85a2 0x1a3a05dc025030e 0x56c440848f14b2 0x20641fe80bb05fa) (w 0x20a442588030862 0xd7c42980030f0e 0x20dc44d8601007a 0x1fb401288470256))) (q (q (w 0x53c06f8022807b 0xb440c385630e76 0xfcc30080910152 0xf426c812b106e) (w 0xf63cb87ed004a 0xc7c53081fb0cf1 0x247c2e9826113f6 0x193443a88830d56)) (q (w 0x2462dd86470c8a 0x21d405f80b101f1 0x1a3c284821511de 0x2a341828a35016e) (w 0x2c62dd82f104f6 0x29840ff81510cf1 0x50c44186ab04b2 0x191432688ef0c42))))) (q (q (q (q (w 0xbc407882630c8e 0x3bc17880c2816f 0x2ee09684570192 0x2ec098854d0161) (w 0x10c440c847b08f2 0x48c4148475106e 0x1e1c01e8003004a 0x185a058c8031096)) (q (w 0xa5404f868105aa 0x25bc055827f1436 0x2dc058805b00ba 0x194c05d81310ede) (w 0x4b422b845b0ce2 0x10c440c80c907fa 0x11ec41b879707e6 0x212c401847508f2))) (q (q (w 0x48c17887871052 0x9601e8003004a 0xf61fb82211435 0x23a02ec165003d) (w 0x10e401240b18046 0x252012c12b106e 0xc844804095810a 0xd7c42940b7806a)) (q (w 0x2fe47c877a8177 0x2c642e9847b08c5 0x18a4441874f08f2 0x9ec4fc82950d02) (w 0x92061c5bb0a66 0x8441540df886e 0x3e602387948043 0xf84091c4350049)))) (q (q (q (w 0x9401082cf024f 0xf9c006412b8006 0x50e23a80208283 0x382095c0df0255) (w 0x15fa038c07100d6 0xbc4233828f008a 0x6cc5488673070a 0x11cc23782f1026a)) (q (w 0x106020881c808b 0x95a090c121105d 0x22b431486ef0022 0xc00e800f0db2) (w 0x19740804011804a 0x27e4083801b1312 0x9400788211046 0x9ec22980c90006))) (q (q (w 0x4bc3a982f505da 0x4439b841b0ade 0x3c41088230fe6 0x48c40584530192) (w 0x75401280030256 0x1f84229811f004a 0xc40e88211016 0x48c0958025001e)) (q (w 0x2ab200dc4750023 0xbd44f189690a1a 0x16ec06189f905da 0xa1c41887f707fa) (w 0x2034007882f01d2 0x4ac01280110036 0x11d405f40118246 0x30e00a80030037)))))))) (q (q (q (q (q (q (q (w 0x204c02240118022 0x2bfc09180030082 0x18a022c12b0022 0x4b4227845708f6) (w 0x1143fb8831101a 0x3c00180410242 0x4409185cb004a 0x14ec008c0c30256)) (q (w 0x168421e8024808b 0x4ac2e58835008a 0x4606f80110246 0x1f8400e80190f1d) (w 0x6601280110006 0xc00c80cb0049 0x74219881c803b 0x76001880b004a))) (q (q (w 0x8400c84370081 0x742078003004a 0x442a680da8033 0x584008401d804a) (w 0x1d1c3f14011804a 0x740088019059e 0x49c00c401181be 0x1044167401d81be)) (q (w 0x4600e80110032 0x5200cc03901c1 0xc00880bf08ea 0x206a001c025086e) (w 0x5f402e401186be 0x9630080a8803b 0x502008c0111019 0xf7404e404187da)))) (q (q (q (w 0x11602f8133049e 0x9cc069894901c1 0x194021405d828a 0x172021c94901c2) (w 0x104021405d87ee 0x18e25a8b568087 0xda054c17d003d 0x5a400f40378006)) (q (w 0x30e11d84a8817f 0xadc159819316b9 0x1ac412e8ad08193 0x1acc4b784031232) (w 0xe8409b40cb9522 0x19cc55780c881a7 0x21ac56f40c99522 0xbfc0cb82e481b7))) (q (q (w 0x69407040df8a66 0x4060018217030a 0x2d410b80170185 0x11d414440178006) (w 0x28e03280a28187 0x96c2c280d704c9 0xc120823111e2 0x43c11280be820f)) (q (w 0x1044e3808d06b6 0x11ac009813b00f2 0x2d410b83d50062 0x34a009c00300e6) (w 0xc623b848708e2 0x10a020c0030351 0xb400183d50482 0x2a205fc1450082))))) (q (q (q (q (w 0x1ac1118075002e 0x2d410b826d03e2 0x2a6001821d03ce 0x114c429851b04e1) (w 0xc5440c82170896 0x34e00181d9016a 0x22b443a892b0409 0xf6c186410f8006)) (q (w 0x1c945ab89e70216 0x1a3c3778755118e 0x11c423b810f0d4a 0x4d44d382eb05e6) (w 0x42e00185bb016a 0x47e105823b1585 0x16ec08587ed043a 0x212c18a8819042e))) (q (q (w 0x213c06981d9016a 0x7343cb40d38006 0x20a428d87890b26 0x76406982cf10a6) (w 0x213c18a8819016a 0x27cc05140d38006 0x22c3b7825f010e 0x2f40c480e10c26)) (q (w 0xc1411581f104ea 0xa841c985e30522 0x112c22988530a36 0xc18a8819042e) (w 0x1d3c01885d0810f 0x269c17985470df2 0x47a018c1350b76 0xc2051c003042e)))) (q (q (q (w 0x212c18a8819092a 0x3a418981af010e 0x30c4278a9101a6 0x27c2af8242810f) (w 0x286c03c808d07a2 0x1443b7837f00da 0x146c1c989f3060a 0xa843cb8003042e)) (q (w 0x21c16788531052 0xc5440c8313035e 0x3a454880d3109e 0x214a036c0030186) (w 0x2064225845304aa 0x2d942ea4087862a 0x6f432388750ba2 0x28a451083850e36))) (q (q (w 0x20a4120805d0ede 0x212c238847508ee 0xc3cb85bb109e 0x47c02e82e6823f) (w 0x20a41208797109e 0x34c24a879708ea 0x214c42787ed010e 0x17600183151032)) (q (w 0xab4497840b108d 0x22e423b8531026e 0x1414100868508e2 0x11d42e885d51052) (w 0x21c42584950b76 0xc5440c8853109e 0x1bbc43a86f90cd6 0x1b402e86ed1106)))))) (q (q (q (q (q (w 0xc54880c301a6 0x213c03687ed000a 0x214c0838796800b 0x11f4305844b08a6) (w 0xc5440c84751052 0x2d4009810680bb 0xec13240138006 0x85c2c385950b26)) (q (w 0x18201dc0030482 0x1bbc4638061939e 0xbac23b810f0d4a 0x4c42985bb134e) (w 0x17403787970ede 0x182c0f380b51096 0x11d4414847d0a9a 0xc5440c830508e2))) (q (q (w 0x4e00187ed026a 0x4c02ec54d0151 0x4e00280c31522 0x275423b89ef0ab1) (w 0xe443584bf0dea 0x9b435186a70d56 0xc140d788c708e2 0x2a441898135049a)) (q (w 0x153442583151032 0xc06180e9000a 0x20c10d85a880db 0x120c05880390172) (w 0x1dc28b80d7054e 0x18e431a809d0136 0x192c23b86411106 0x112c22684510c8a)))) (q (q (q (w 0x93c1ee80270d36 0x2fc3b7813300be 0x4f41ea82410082 0x212c18a88190f2e) (w 0x1a5a043c0030a9a 0x1dc0228637097e 0x6da022c44b0a2e 0x20c0ed819302aa)) (q (w 0x18d428b889d077a 0x3b430880770cbe 0x18ec3e5809d0136 0x122437c864f0c4e) (w 0x17c12783dd008a 0x10405f876f0266 0x3043cb83d50482 0x1fb404380bd018e))) (q (q (w 0xb3c429882900da 0xc5440c8a91092a 0x30c00980050a9a 0x25419840418006) (w 0x62c01180e10906 0xc09d82410312 0x38c2418056808b 0x6ac0b480d7054e)) (q (w 0x18bc17e8331005a 0x134c4238533032e 0x4ec022803b1162 0x1e5c414876f0482) (w 0x30c10b8475004e 0x16ec18a881908a6 0x142a685cb0c06 0x10403687ed08fa))))) (q (q (q (q (w 0x992013c0030026 0x26a2016c00301ee 0x118c198896b07ba 0x11c417e83090616) (w 0x14cc0cb862f08ee 0x165c01684d3108e 0x5a4103858b0b2a 0xc5440c8453042e)) (q (w 0x15342e586030b76 0xc09e824108fa 0x8c241808e805b 0x4f401681890316) (w 0x2f441487970006 0x1b43f6802708ea 0x4c0028a910082 0x14216801a800b))) (q (q (w 0x6e21681428027 0x9e167842d0041 0x822016c01b0009 0x11d4019403b8006) (w 0x11d4411810a8067 0xcc271842d08a6 0x277c44280a68083 0x104018c4530062)) (q (w 0x28a020c4950066 0x10435740458b76 0x140098a910526 0x9c40b402d805a) (w 0x2f41054027862a 0x10b441383fd1342 0xc5440b80b5019a 0x9c22980310006)))) (q (q (q (w 0x205c24a853b026a 0x2a44009802d062a 0xa9c0884027800a 0xc05a806b06fa) (w 0xbfc2b88922805b 0x1a0a018c197049a 0x12020c4890a5e 0x114c02240578066)) (q (w 0x7a022c4750042 0x1d400b802f043e 0x2d410b803b005a 0x11402b40178006) (w 0x10b427480b5019a 0x82016c003000a 0xc4016402f859e 0xc60138013026a))) (q (q (w 0xc4022c4751041 0xc6002800f085a 0x1e3c3b480850189 0x9b43b0842d0656) (w 0x18bc17e860d02be 0x6c22985bb0082 0x15340cb84750a66 0x11200dc0030066)) (q (w 0xb4007801b085a 0xc40098027000a 0x4e00181f0800b 0x81a00dc00302bd) (w 0xc10540278006 0xc60018210805b 0x77a019c0030425 0xc46f40418006))))))) (q (q (q (q (q (q (w 0x15e0018216808b 0x8ba035c0030445 0xc118406d8006 0x20e001824080ef) (w 0x5d2015c0030055 0xc14240878006 0x25600181ba811f 0xa8204dc00313ad)) (q (w 0xc07b409d8006 0x29e00189d88147 0xa92054c0030d09 0xc15c40b98006) (w 0x30e00180ce817f 0xa9a027c003009d 0xc06b40cf8006 0x35e001834481a7))) (q (q (w 0x52a076c00302d1 0xc06640f78006 0x2d600180b4819b 0x872004c0030011) (w 0xc0c041078006 0x35600180d48217 0x922087c00302f5 0xc0f141118006)) (q (w 0x29600180a4823f 0x74a005c0030015 0xc10241218006 0x49e00182668247) (w 0x2262001c00304dd 0x10b441b412b800a 0x1cc034412d800a 0x74402c819110da)))) (q (q (q (w 0xec07a830500ea 0x3a402b80b5019a 0x24bc0eb406989c6 0xd7434782c1115a) (w 0x16ec38a82b708f6 0x1a40cb83fd060a 0x20bc4188a91092a 0xc54002880d001e)) (q (w 0x1a414987e280d3 0x20dc096802f103a 0x1418a880d106a 0x1ce21480698256) (w 0x1c7a03ac0d301c1 0x4340e7413394d6 0x11ec2dd86470122 0x3b407a80028123))) (q (q (w 0x3bc07980bd00b2 0x15c0c8819b0122 0x4340eb4059816a 0xd7434782c1115a) (w 0xa048c707056e 0x4c43b787030442 0x1254048819100b2 0x11ec42585bb060a)) (q (w 0x2a1a02cc3151032 0x66400180ad0ac2 0x2d402b8327086e 0x7c06180ec8007) (w 0x2d402b81a30202 0x3bc1be800281df 0x211c24980bf0242 0x20a43cb813f00b2))))) (q (q (q (q (w 0x1cc0998a91086e 0x2062001c12b00d2 0x65c0484059886e 0x16142c487208243) (w 0x4de0cc84c906c2 0x112432c805b0129 0x43433680c70c7e 0xadc34786930582)) (q (w 0x124c12581370322 0x11e423d8121108e 0x20a438a879706b2 0x2a4402b84951096) (w 0x139402c85bb060a 0x1cc09983150006 0x1a421b812b00d2 0x16621b87ec8007))) (q (q (w 0x2c4384804b01c1 0x28c16e80810062 0xd4134804f0b1a 0x180402b833110d2) (w 0x94050805789ca 0x139414987971136 0x1425980590c02 0x1fb202cc0690006)) (q (w 0x15a02dc7e7001e 0x2fc3cb889b0046 0x16402d8293108e 0xe0348003000a) (w 0x1a40018437109d 0xc2a680168007 0x1441b80cd038a 0x6e407b89a4802f)))) (q (q (q (w 0x190c11a832a80af 0x1c9c2e6868300ae 0x6c06d86450cce 0x1f8c17e83090616) (w 0x14cc17f847b0122 0x20dc007882f032e 0x1c7c2dd8791002e 0x4b4378881d002a)) (q (w 0xc5424a880d1062 0x5600180051522 0x195442940178852 0x116c28785d08037) (w 0x16630c896f1216 0xbe38f802f0df5 0xc145ab8af30831 0x220c31583590b76))) (q (q (w 0x13fc0914069860a 0x17ec0b3844b08ca 0x1c5c381876f009a 0x2d403486a30d9e) (w 0x15342e5860503ce 0xc54017805d0fda 0x10405c40699052 0xb0408080ef017a)) (q (w 0x64404882b7108e 0x1fb4182847b00d2 0x20a4425879700ba 0x16ec0958a91092a) (w 0xca418a8017005e 0x5421b8003002a 0x17603388288083 0xd3c34786470ee9)))))) (q (q (q (q (q (w 0x17ec2e1844b05e6 0x14423c847b0ede 0x125430288990f2e 0xc4c2e5854d000a) (w 0xbfc02e8247060a 0xca418a802f0b76 0xc00a80170082 0x286a002c015086e)) (q (w 0x1dbc11a80ab07ea 0x1734341805700b2 0xc2c32286670e4e 0x19bc0ce80db0612) (w 0x65c299871908f6 0x20a4425802f0b76 0xd64298832280af 0x220c31582b71172))) (q (q (w 0x774053406790d6 0x176c02c845b0a1a 0xb044ea406992de 0x64c03440738182) (w 0x3540704069832a 0x2d241a780390896 0x1a415b87070d1e 0x191436785cd00e6)) (q (w 0x11e423d80670e86 0x212c2dd8a91092a 0x243c387970292 0x104194802f1052) (w 0x5400b87ed0006 0x2d7a033c005062a 0x62034c195055e 0x112c2e6805901aa)))) (q (q (q (w 0x23fc024864f0e9a 0x105200cc5bb0db2 0x4063844908ae 0x119404680808003) (w 0xc40f780b90942 0xe407080cf01aa 0x9e400c80011692 0x17ac0348919056a)) (q (w 0x1b6c12e84790846 0x1534548849510d6 0x5241fe884b0b76 0x20a400487870f2e) (w 0xc0208329005e 0xc5400a80170fda 0xc2c18482fd000a 0x2e4c13b400180ce))) (q (q (w 0x434360833d0922 0x116c2e8401987fa 0x32c12e847908c6 0xabc00c868f0dba) (w 0xc241fe85bb032a 0x3ac0db40198616 0x17a412281bd082e 0x115c31981fd070a)) (q (w 0x11ec23185d10ba6 0x1b3c2e6801908f2 0x43a186450cce 0x28c03383090616) (w 0x15c423849309a6 0xff400487870f2e 0x1254414884b0fda 0xc5401785bb1522))))) (q (q (q (q (w 0x5400b80410652 0x5421b80050006 0xe06980268003 0x63a002c9e51051) (w 0x171c00f4015810e 0x1140b3823906ca 0x4ec04180430002 0x5401d401787aa)) (q (w 0x283a00ac00100d6 0x2ba00cc00101c6 0x49c03f858b0b2e 0xbe04181190032) (w 0x3d445381a10755 0x45c1ab80ff0236 0x38c07080190702 0x404180710212))) (q (q (w 0xa4429080ae8073 0xe2020c58b0b2e 0x70c08580e3087e 0x1c4084802f004e) (w 0x22a017c9f30106 0x3d4026820d0342 0xd5c29085e30b8e 0x38c07080190702)) (q (w 0x1c4084803301a6 0x10401740198002 0x20c1ea89f30032 0xbe04c80f28033) (w 0x14842f185851581 0x21c071838106ae 0x1c408480410032 0x41ea89f30106)))) (q (q (q (w 0x34049801e8033 0x1adc290852300f2 0x3b401385910522 0x64241810b01a6) (w 0x1b43cb83d513e6 0x103c225845310a6 0x8f415f400d909e 0x4d439286490dde)) (q (w 0x22f410c8622803f 0x7c1ed81e111ba 0x16ec4d382f305d6 0xc1409a847110a6) (w 0x20c01e876f08ee 0x21040068797109e 0x441b8a911096 0xe042358356803f))) (q (q (w 0x42424180e30032 0x27cc022808300e2 0x121a00cc00107aa 0x1a5432686f5005e) (w 0x1340c889211246 0x3b401380f504f2 0x11400c810b01a6 0x1c401e876f003e)) (q (w 0x103c00687970106 0x213c0848837026a 0x9940858002801b 0x16142c887970106) (w 0x214c03688f100ee 0xe2a6844b08a6 0xc7200bc01710a5 0xbac35686f500c2))))))))) (q (q (q (q (q (q (q (w 0x252c4d3874f0e9a 0x1dbc23b8017060a 0x182c001806f0f2e 0x212c548800d0a9a) (w 0x20dc09a84711082 0xa0c0158001060a 0x1fb40008005106e 0x8c19540039052)) (q (w 0x17dc0884005827a 0x42c016400d830e 0x23c08f401781c2 0x5e06780168033) (w 0x61c08480a50009 0x20c02380710c06 0x2364009401f820e 0x34011810f0a46))) (q (q (w 0x3602281070bee 0x2c52009c0c300e9 0x4e402f8683161e 0xbe1c28657037a) (w 0x20dc015801f0f2d 0xc00487871052 0x343cb401f8002 0x2c40878018801b)) (q (w 0x1143cb813d01ca 0x41c04e8017000e 0xc00f8829001a 0x2441b87870056) (w 0x1c92001c0010006 0x23744f688cf0dde 0xbcc24785bb0226 0x10b4001400785d6)))) (q (q (q (w 0x269c23b8006801b 0x10d4405845308e2 0x1dec09a88230fe6 0x17440f802111f2) (w 0x343f080010006 0x1fcc097805c800f 0x440f88230042 0xc0038054802f)) (q (w 0x207400b80030526 0x2a2001c003001a 0x65c38c898b048a 0x141c0d889d30b76) (w 0x11d400140078a66 0x260048786801b 0x4c002810f0059 0x19840c74017820e))) (q (q (w 0x18ac03182b68033 0xc14001886b1106 0x18cc5a38aac803f 0xff416788310fee) (w 0x20b418d880d0006 0x295a010c001001a 0xb3c2dd83fd14e6 0xc006831b101a)) (q (w 0x9840cd80b28057 0xeec01582810042 0x11ec35187430d9e 0xa4c3f1801f060a) (w 0x20dc007882f091e 0x203416785bb105a 0x4001800d0636 0x16ec1fe8902803f))))) (q (q (q (q (w 0x20bc299848f059e 0xc6c4068837001e 0x7c006882d0006 0x69c4f140218002) (w 0x1d0c38087271296 0x1fdc29a81130042 0xb3c2dd83fd1062 0x3c4178533091e)) (q (w 0xc18d880d106e 0x400f800d105a 0x14fa006c4290007 0x10cc001401f8002) (w 0xae21b80028043 0x250a016c0011082 0xce0c381070c02 0x193c43a83bb0ee9))) (q (q (w 0x1d743aa86ad0cd6 0xf62888b168073 0xc00684371051 0x10621c8002801b) (w 0xdc37d40438f0e 0x47445c40378bea 0x21ac441862b056e 0xadc25a88b8808b)) (q (w 0x12643588830c56 0xc6433f80d904a5 0x2d144fb81cf0ce6 0x1a8c3a186cf0e02) (w 0xb424781130092 0x11ec1fe85bb060a 0x6a024c00d08f2 0x107c001847d006e)))) (q (q (q (w 0x25c34886ca809b 0x286c22f80d480ab 0x88409f83f30112 0x15446381310ede) (w 0x1a8c3cb8003039e 0x7ac0228743007a 0x212c4018049108e 0x16ec18a8819060a)) (q (w 0xb40068043009a 0x36402a825280af 0x19fc18285bb0632 0xf45a2867300ae) (w 0x7ac02286a30e86 0x11ec23c8049108e 0x200c425802d060a 0xc5440c804d0b76))) (q (q (w 0x1fb201ec043001a 0xce001803d0066 0xf623c847b0d85 0x286a024c1c90005) (w 0x136056813f01aa 0x5408a810500f9 0x13404f826b01fe 0x1dbc29889c7015a)) (q (w 0xe4028835916ae 0x10c440c871507e6 0x214c2dd8797027e 0xc4c18281af006e) (w 0x212c019841f0006 0x56006804901d2 0x22b45cb882500a5 0x65c2d282b70d1e)))))) (q (q (q (q (q (w 0xde1fe848f0982 0x211c26c854112a1 0xb1c22580ad006e 0xcc00684790b82) (w 0x16ec30080491096 0x543f6835f10a6 0xfcc18a8819005a 0x9a016c0010006)) (q (w 0x1c2200cc0010032 0x6400980b70096 0xd4134806b01fe 0x9430080dd0662) (w 0xbf401640138292 0x1fb43cb80330026 0xc21b8003002a 0x2600487ec8027))) (q (q (w 0x4e0158013109d 0x441d801581be 0x252c5b081248033 0x220c43a88b912be) (w 0x141c2dd86a30d4a 0x5415d40258026 0x1e0038012802b 0x4420800f0031)) (q (w 0x1b3401486108033 0xf7c4ea81b5093e 0x944467866b10c2 0x2bd4081875d0eaa) (w 0xc23e830516ae 0x14cc23d85070b76 0x4c3ac835d091e 0x1cac40c4027801a)))) (q (q (q (w 0x1e02014c00d059e 0xa400f8041004e 0x10c18a8a91001e 0x11401f8b26803f) (w 0x1c5c101813f0ede 0x9c01288470f2e 0x181440c801b060a 0x11f437d884b1082)) (q (w 0x3420f854d0006 0xc5400983131522 0x6e0158001003e 0xbcc29c80fb1559) (w 0xb2c30f88d1048e 0x16ec2838301060a 0x6400a82cf07fa 0x4c18a801b049a))) (q (q (w 0x4200aca91001a 0x11f416780bb0866 0x1b12008c00d0006 0x1d2415789070842) (w 0x274c068870d0e86 0xbf404d80d08033 0x4c002832b03ea 0xea00dc0030292)) (q (w 0xc941a683b902c6 0x14d400d8235003a 0x16ec299848f0226 0x11c00880130a0e) (w 0x80c005401b820e 0x1400b81e9021e 0x7043ea4005820e 0xee401d858d0396))))) (q (q (q (q (w 0x74192804f0bf2 0x6c423800502fa 0x20641fe8797008e 0x212c4208107062a) (w 0x54006854d0fda 0x32002c0010026 0x4c29985bb0032 0x84002400b891e)) (q (w 0x7e40fe834c802f 0x14cc08985350136 0x141c247800b07fa 0x1f943f487df00b6) (w 0x400985bb001a 0x402387928017 0x3e40098003097a 0x44001800b0bfe))) (q (q (w 0x1400b80cd001e 0x1940a94005802a 0x4a2005c3f5010a 0xaa403d808d0046) (w 0x286c06a80fd0062 0x8d4127876f07ea 0x3e00181490026 0x19b43268a05005d)) (q (w 0x11e406486930d2a 0x8c46881f50a6e 0xc548847d05fa 0x3ec002884b0fda) (w 0xff400a80090f2e 0x16ec00683151032 0x400980111082 0x19ac36d80ca802f)))) (q (q (q (w 0x5b43988727007a 0x212c54881bf0ab6 0x16ec1fe800f01f6 0x20643cb88410a0e) (w 0x4c008800d0012 0x1400a87ed062a 0x2c1401740198002 0x193c31388750b9a)) (q (w 0x2a4423e87310e52 0x3ec002884b0006 0x20641fe80150012 0x141c2dd800d062a) (w 0x400980111082 0x1914224862a8037 0x25a4078844f0bd6 0x7600683fd0b76))) (q (q (w 0xe1421189291609 0x31c0608b931692 0xf5c00d8aab003a 0x2a4442580070032) (w 0x16ec1fe800f01f6 0x20643cb88410a0e 0xc540098011001a 0x24002805f0fda)) (q (w 0x2aaa003c001002a 0x21ac39882b70bd6 0x65434186670c4e 0x1e5c420800f000e) (w 0x1fb400980110012 0x60008005002a 0xc04280c50015 0x3f42b582a8800f))))))) (q (q (w 0x51c3a0400b81aa 0x2c07080e701ae 0x5c000876f000e 0x5240748005001e) (w 0x107c00180090f2e 0x10dc00a87ed001a 0x6 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h14 h15 h27 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h94 h100 h108 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4096,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1085 21),(R u57 Z2074 57),Z3310⟩,⟨(R Z296 u69 69),(R u57 (R u27 Z1248 27) 57),(R u47 Z2439 47),Z3563⟩,⟨(R u78 Z648 78),(R u63 Z1557 63),(R u101 (R u85 Z2742 85) 101),Z3775⟩,⟨Z923,(R u100 Z1867 100),(R u121 Z2933 121),Z3933⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),(R u47 Z2181 47),Z3331⟩,⟨Z401,Z1334,(R (R Z2565 u52 52) u58 58),Z3613⟩,⟨Z767,Z1637,Z2793,Z3823⟩,⟨Z968,(R u37 Z1908 37),(R u121 Z2977 121),Z3996⟩⟩,⟨⟨⟨(R Z113 u11 11),(R Z4145 u60 60),(R Z113 u11 11),(R Z113 u11 11)⟩,Z1193,Z2276,Z3410⟩,⟨Z463,Z1434,Z2639,Z3663⟩,⟨Z809,(R u101 (R u65 Z1698 65) 101),Z2838,Z3868⟩,⟨Z1016,(R u47 (R u37 Z1960 37) 47),(R u63 (R u57 Z3118 57) 63),Z4024⟩⟩,⟨⟨(R Z164 u36 36),Z1219,(R u78 Z2365 78),Z3496⟩,⟨Z543,(R u85 Z1487 85),(R u100 Z2683 100),Z3721⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1788 u36 36),Z2900,(R Z3897 u15 15)⟩,⟨(R u21 Z1052 21),(R Z2034 u36 36),(R Z3208 u94 94),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u121 Z2106 121),(R Z3314 u127 127)⟩,⟨Z333,(R u121 Z1280 121),(R u108 Z2478 108),Z3569⟩,⟨(R Z670 u69 69),(R u63 (R u27 Z1566 27) 63),Z2765,Z3782⟩,⟨Z927,(R u101 Z1890 101),(R u121 Z2937 121),Z3938⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),(R u108 (R u100 Z2254 100) 108),Z3339⟩,⟨Z405,Z1338,Z2589,Z3617⟩,⟨(R Z774 u111 111),Z1651,Z2797,Z3827⟩,⟨(R Z983 u91 91),(R u37 Z1913 37),(R u121 Z2982 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1197,(R Z2325 u111 111),Z3434⟩,⟨Z475,Z1438,Z2644,Z3670⟩,⟨Z813,Z1729,(R Z2856 u127 127),Z3876⟩,⟨Z1026,(R u47 (R u37 Z1973 37) 47),(R Z3155 u127 127),Z4035⟩⟩,⟨⟨(R u100 Z176 100),Z1223,(R u78 Z2374 78),Z3509⟩,⟨Z565,Z1501,(R u100 Z2687 100),Z3746⟩,⟨Z897,(R u100 Z1800 100),Z2910,Z3908⟩,⟨(R u85 Z1062 85),(R u100 Z2048 100),(R u63 (R u47 Z3227 47) 63),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),Z2135,Z3319⟩,⟨Z344,Z1296,Z2511,Z3575⟩,⟨(R (R u78 Z718 78) u94 94),(R (R Z1601 u91 91) u127 127),Z2770,Z3787⟩,⟨Z936,(R u101 Z1895 101),(R u121 Z2941 121),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),(R u108 (R u100 Z2260 100) 108),Z3353⟩,⟨(R u65 Z434 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2593,Z3632⟩,⟨Z794,(R Z1656 u94 94),Z2806,Z3832⟩,⟨Z990,(R u101 Z1937 101),(R u108 Z3088 108),Z4010⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,Z2340,Z3443⟩,⟨Z495,(R Z1444 u91 91),Z2675,Z3708⟩,⟨Z822,(R u100 Z1750 100),Z2869,Z3880⟩,⟨Z1037,(R Z2009 u111 111),(R (R Z3179 u58 58) u64 64),Z4042⟩⟩,⟨⟨(R u100 Z183 100),Z1227,(R u63 (R u47 Z2385 47) 63),Z3517⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1513,Z2691,Z3760⟩,⟨Z901,(R u100 Z1845 100),(R u57 Z2925 57),Z3921⟩,⟨(R u85 Z1069 85),Z2053,Z3302,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4121 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),(R Z2142 u58 58),Z3325⟩,⟨Z372,(R (R Z1314 u28 28) u58 58),Z2551,Z3591⟩,⟨(R (R u78 Z723 78) u94 94),(R (R Z1628 u28 28) u64 64),Z2778,Z3810⟩,⟨(R u27 Z953 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2945 121),Z3982⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,Z1188,(R u108 (R u100 Z2267 100) 108),Z3395⟩,⟨(R u65 Z450 65),(R (R u27 (R Z1367 u11 11) 27) u59 59),(R (R Z2616 u52 52) u59 59),Z3645⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 (R u1 Z1672 1) 37),(R u63 Z2815 63),Z3841⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1941 101),Z3105,Z4017⟩⟩,⟨⟨Z141,Z1215,(R Z2351 u14 14),Z3488⟩,⟨(R u78 Z504 78),(R u21 Z1452 21),(R u100 Z2679 100),Z3715⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R (R Z2884 u52 52) u64 64),Z3884⟩,⟨Z1041,Z2025,(R (R Z3184 u58 58) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨(R u78 Z284 78),Z1235,(R u63 (R u47 Z2394 47) 63),Z3525⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1524 u14 14),(R u37 (R u21 Z2716 21) 37),Z3764⟩,⟨Z908,(R u108 (R u100 Z1855 100) 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3929⟩,⟨(R u21 Z1078 21),Z2057,Z3306,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4097 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R Z3311 u127 127)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 (R u27 Z1251 27) 57),(R u47 Z2444 47),Z3564⟩,⟨(R u78 Z651 78),(R u27 Z1558 27),(R u101 (R u85 Z2746 85) 101),Z3776⟩,⟨Z924,(R u37 Z1875 37),(R u121 Z2934 121),Z3934⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4127,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1158 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3333⟩,⟨Z402,(R Z1335 u94 94),(R (R Z2567 u52 52) u58 58),Z3614⟩,⟨Z771,Z1639,Z2794,Z3824⟩,⟨Z969,(R u37 Z1909 37),(R u121 Z2978 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1194,(R u47 (R u37 Z2278 37) 47),Z3417⟩,⟨Z469,Z1435,Z2641,Z3665⟩,⟨Z810,(R u101 (R u65 Z1703 65) 101),Z2839,Z3873⟩,⟨Z1017,(R u37 Z1961 37),(R u57 Z3124 57),Z4025⟩⟩,⟨⟨Z173,Z1220,Z2369,Z3500⟩,⟨Z551,(R u85 Z1490 85),Z2684,Z3722⟩,⟨Z883,(R u100 Z1796 100),Z2906,Z3899⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2042 100),(R Z3209 u94 94),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),(R u121 Z2109 121),(R Z3315 u127 127)⟩,⟨Z334,(R Z1282 u91 91),(R Z2485 u111 111),Z3570⟩,⟨(R u78 Z708 78),(R u63 (R u27 Z1571 27) 63),Z2766,Z3783⟩,⟨Z929,(R u101 Z1891 101),(R u121 Z2938 121),(R Z3964 u15 15)⟩⟩,⟨⟨⟨Z61,Z4131,Z61,Z61⟩,(R u85 Z1168 85),(R u108 Z2255 108),Z3340⟩,⟨Z406,(R Z1339 u94 94),Z2590,Z3618⟩,⟨(R Z775 u111 111),(R Z1653 u94 94),Z2802,Z3828⟩,⟨(R Z984 u91 91),(R u101 Z1932 101),(R u121 Z3027 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4156 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1199,Z2329,Z3436⟩,⟨Z479,Z1439,Z2645,Z3689⟩,⟨(R u78 Z815 78),Z1732,(R Z2858 u127 127),Z3877⟩,⟨Z1028,(R u101 Z1987 101),Z3158,Z4037⟩⟩,⟨⟨(R u100 Z177 100),Z1224,(R u78 Z2375 78),Z3510⟩,⟨Z576,Z1504,Z2688,Z3756⟩,⟨Z898,(R u100 Z1801 100),Z2911,Z3909⟩,⟨(R u85 Z1065 85),(R u100 Z2049 100),(R u63 (R u47 Z3231 47) 63),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R (R Z2138 u44 44) u58 58),Z3321⟩,⟨Z346,(R (R Z1310 u28 28) u58 58),(R u121 Z2516 121),Z3577⟩,⟨(R (R u78 Z720 78) u94 94),Z1606,Z2771,Z3789⟩,⟨(R u27 Z941 27),(R u101 Z1896 101),(R u121 Z2942 121),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4136,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,(R u108 Z2261 108),Z3359⟩,⟨(R u65 Z443 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2594,Z3635⟩,⟨Z795,(R Z1658 u94 94),(R u63 Z2811 63),Z3833⟩,⟨Z992,(R u101 Z1938 101),(R u108 Z3097 108),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4165 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1205,Z2341,Z3446⟩,⟨(R u78 Z497 78),(R Z1445 u91 91),(R u100 Z2676 100),Z3710⟩,⟨Z823,(R u100 Z1751 100),(R (R Z2880 u52 52) u64 64),Z3881⟩,⟨Z1038,Z2011,(R (R Z3180 u58 58) u64 64),Z4044⟩⟩,⟨⟨(R u100 Z186 100),Z1228,(R u47 Z2387 47),Z3519⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1515,(R u100 Z2692 100),Z3761⟩,⟨Z903,(R u108 (R u100 Z1846 100) 108),(R u57 Z2926 57),Z3922⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2054 100),Z3303,Z4083⟩⟩⟩,⟨⟨⟨⟨Z35,Z4122,Z35,Z35⟩,(R u21 Z1143 21),(R (R Z2143 u44 44) u58 58),Z3326⟩,⟨Z378,Z1316,Z2560,Z3598⟩,⟨Z752,(R (R Z1629 u28 28) u64 64),Z2790,Z3816⟩,⟨(R u27 Z954 27),Z1905,(R u121 Z2973 121),Z3984⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4141,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1189,(R u108 Z2268 108),Z3399⟩,⟨Z455,Z1431,(R (R Z2618 u52 52) u59 59),Z3649⟩,⟨(R u78 Z805 78),(R u37 (R u1 Z1677 1) 37),(R u63 Z2823 63),Z3854⟩,⟨(R (R Z1013 u28 28) u52 52),Z1957,(R u63 (R u57 Z3106 57) 63),Z4019⟩⟩,⟨⟨Z149,Z1216,(R Z2353 u14 14),Z3489⟩,⟨Z505,(R u21 Z1456 21),Z2680,Z3716⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,(R (R Z2885 u52 52) u64 64),Z3885⟩,⟨(R u21 Z1044 21),Z2026,Z3192,Z4065⟩⟩,⟨⟨(R u78 Z287 78),(R u57 (R u27 Z1239 27) 57),(R u63 (R u47 Z2399 47) 63),Z3545⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1525 u14 14),(R u37 (R u21 Z2719 21) 37),Z3769⟩,⟨Z920,(R u108 (R u100 Z1858 100) 108),(R u121 Z2930 121),Z3930⟩,⟨(R u21 Z1080 21),Z2064,Z3307,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4098 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R u57 Z2083 57),(R Z3312 u127 127)⟩,⟨Z331,(R u121 Z1268 121),Z2450,Z3566⟩,⟨(R u78 Z654 78),(R u63 (R u27 Z1560 27) 63),Z2753,Z3778⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z3936⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4128,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),(R Z2222 u111 111),Z3334⟩,⟨Z403,(R Z1336 u94 94),Z2586,Z3615⟩,⟨(R Z772 u111 111),Z1641,Z2795,Z3825⟩,⟨Z972,(R u37 Z1910 37),(R u121 Z2979 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1195,(R u47 (R u37 Z2287 37) 47),Z3432⟩,⟨Z473,Z1436,Z2642,Z3666⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),Z2842,Z3874⟩,⟨Z1020,(R u47 (R u37 Z1969 37) 47),(R u121 Z3137 121),Z4028⟩⟩,⟨⟨(R u100 Z174 100),Z1221,(R u78 Z2370 78),Z3505⟩,⟨Z556,(R u85 Z1493 85),(R u100 Z2685 100),Z3724⟩,⟨Z894,(R u100 Z1797 100),Z2907,Z3903⟩,⟨(R u85 Z1060 85),(R u100 Z2043 100),(R Z3210 u94 94),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1128 u94 94),Z2112,Z3317⟩,⟨Z335,Z1288,Z2488,Z3572⟩,⟨(R u78 Z710 78),Z1582,Z2767,Z3784⟩,⟨Z930,(R u101 Z1892 101),(R u121 Z2939 121),(R Z3970 u15 15)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4133,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1169 85),(R u108 (R u100 Z2257 100) 108),Z3341⟩,⟨(R u1 Z415 1),(R Z1340 u94 94),Z2591,Z3619⟩,⟨(R Z776 u111 111),(R Z1654 u94 94),Z2803,Z3829⟩,⟨(R Z988 u91 91),(R u101 Z1934 101),(R u121 Z3039 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4157 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,Z2330,Z3437⟩,⟨(R Z484 u14 14),Z1440,Z2646,Z3690⟩,⟨(R u78 Z817 78),(R Z1734 u36 36),Z2859,Z3878⟩,⟨Z1030,(R u101 Z1996 101),Z3166,Z4040⟩⟩,⟨⟨Z179,Z1225,Z2376,Z3512⟩,⟨(R (R Z587 u11 11) u44 44),Z1507,(R u100 Z2689 100),Z3758⟩,⟨Z899,Z1808,(R u57 Z2923 57),Z3913⟩,⟨(R u85 Z1066 85),(R u100 Z2050 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R (R Z2140 u44 44) u58 58),Z3322⟩,⟨(R Z349 u69 69),(R (R Z1311 u28 28) u58 58),Z2541,Z3578⟩,⟨(R (R u78 Z721 78) u94 94),Z1608,Z2776,Z3791⟩,⟨(R u27 Z944 27),(R u101 Z1898 101),(R u121 Z2943 121),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4137,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,(R u108 (R u100 Z2263 100) 108),Z3384⟩,⟨(R u65 Z447 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2613,Z3637⟩,⟨Z796,Z1659,Z2813,Z3835⟩,⟨Z995,(R u101 Z1939 101),(R u108 Z3098 108),(R Z4012 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),Z1213,Z2343,Z3470⟩,⟨Z499,Z1447,Z2677,Z3712⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1754 100),(R (R Z2881 u52 52) u64 64),Z3882⟩,⟨Z1039,Z2019,(R (R Z3181 u58 58) u64 64),Z4045⟩⟩,⟨⟨(R u100 Z187 100),Z1230,(R u63 (R u47 Z2388 47) 63),Z3521⟩,⟨(R (R Z591 u28 28) u44 44),Z1518,(R u100 Z2693 100),Z3762⟩,⟨Z904,(R u108 (R u100 Z1849 100) 108),(R u57 Z2927 57),Z3925⟩,⟨Z1076,(R u100 Z2055 100),Z3304,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1144 21),Z2168,Z3327⟩,⟨Z379,Z1322,(R (R Z2562 u52 52) u58 58),Z3603⟩,⟨Z762,(R (R Z1631 u28 28) u64 64),Z2791,Z3817⟩,⟨(R u27 Z956 27),(R u37 Z1906 37),(R u121 Z2974 121),Z3988⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1190,(R u108 (R u100 Z2269 100) 108),Z3401⟩,⟨Z459,Z1432,Z2630,Z3651⟩,⟨(R u78 Z806 78),(R u37 (R u1 Z1678 1) 37),(R u63 Z2824 63),Z3861⟩,⟨(R (R Z1014 u28 28) u52 52),Z1958,(R u57 Z3111 57),Z4021⟩⟩,⟨⟨Z155,Z1217,Z2358,Z3491⟩,⟨Z509,(R u21 Z1462 21),(R u100 Z2681 100),Z3718⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2887,Z3886⟩,⟨(R u21 Z1046 21),Z2031,(R Z3206 u94 94),Z4066⟩⟩,⟨⟨(R u78 Z288 78),(R u57 Z1242 57),Z2435,Z3546⟩,⟨(R u78 Z645 78),Z1553,(R u37 (R u21 Z2720 21) 37),Z3773⟩,⟨Z921,(R u108 (R u100 Z1859 100) 108),(R u121 Z2931 121),Z3931⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),Z3308,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u121 Z2102 121),(R Z3313 u127 127)⟩,⟨Z332,(R u121 Z1271 121),(R (R Z2461 u44 44) u64 64),Z3568⟩,⟨Z656,(R u63 Z1562 63),Z2764,Z3780⟩,⟨Z926,(R u101 Z1889 101),(R u121 Z2936 121),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4129,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),(R u108 (R u100 Z2251 100) 108),Z3337⟩,⟨Z404,(R Z1337 u94 94),Z2588,Z3616⟩,⟨(R Z773 u111 111),Z1650,Z2796,Z3826⟩,⟨Z981,(R u37 Z1911 37),(R u121 Z2981 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4151 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,(R u101 Z2320 101),Z3433⟩,⟨Z474,Z1437,Z2643,Z3668⟩,⟨Z812,Z1712,Z2851,Z3875⟩,⟨Z1023,(R u37 Z1970 37),(R u121 Z3138 121),(R Z4031 u60 60)⟩⟩,⟨⟨Z175,Z1222,(R u78 Z2371 78),Z3508⟩,⟨(R Z562 u91 91),(R Z1496 u94 94),Z2686,Z3742⟩,⟨Z896,(R u100 Z1799 100),Z2908,Z3905⟩,⟨(R u85 Z1061 85),(R u100 Z2044 100),(R u63 Z3226 63),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2117,Z3318⟩,⟨Z343,Z1293,(R u57 Z2490 57),Z3574⟩,⟨(R u78 Z715 78),Z1587,Z2768,Z3786⟩,⟨Z932,(R u101 Z1894 101),(R u121 Z2940 121),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),(R u108 (R u100 Z2258 100) 108),Z3352⟩,⟨(R Z429 u11 11),(R u27 Z1352 27),Z2592,Z3620⟩,⟨Z777,(R Z1655 u94 94),Z2804,Z3830⟩,⟨Z989,(R u101 Z1936 101),(R u108 Z3084 108),Z4007⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4162 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1201,Z2335,Z3439⟩,⟨(R u78 Z491 78),(R Z1441 u91 91),Z2674,Z3707⟩,⟨(R u78 Z819 78),(R Z1735 u36 36),Z2863,Z3879⟩,⟨Z1036,(R u101 Z2000 101),Z3178,Z4041⟩⟩,⟨⟨(R u100 Z180 100),Z1226,(R u47 Z2383 47),Z3515⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1511,(R u100 Z2690 100),Z3759⟩,⟨Z900,Z1811,(R u57 Z2924 57),(R Z3915 u60 60)⟩,⟨(R u85 Z1068 85),Z2051,Z3301,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),Z3323⟩,⟨Z353,(R (R Z1312 u28 28) u58 58),Z2548,Z3579⟩,⟨(R (R u78 Z722 78) u94 94),Z1620,Z2777,Z3792⟩,⟨(R u27 Z945 27),(R u101 Z1901 101),(R u121 Z2944 121),(R (R Z3978 u15 15) u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,(R u108 (R u100 Z2266 100) 108),Z3394⟩,⟨(R u65 Z449 65),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R (R Z2615 u52 52) u59 59),Z3639⟩,⟨Z797,(R u37 (R u1 Z1666 1) 37),(R u63 Z2814 63),Z3837⟩,⟨(R Z1010 u28 28),(R u101 Z1940 101),Z3100,Z4014⟩⟩,⟨⟨Z139,Z1214,Z2346,Z3475⟩,⟨(R u78 Z502 78),(R u21 Z1449 21),Z2678,Z3713⟩,⟨(R u21 (R u1 Z842 1) 21),Z1763,(R Z2883 u64 64),Z3883⟩,⟨Z1040,Z2021,(R Z3183 u58 58),Z4046⟩⟩,⟨⟨Z247,Z1232,(R u63 (R u47 Z2390 47) 63),Z3524⟩,⟨Z612,(R Z1521 u14 14),(R u37 (R u21 Z2710 21) 37),Z3763⟩,⟨Z906,(R u108 (R u100 Z1853 100) 108),(R u57 Z2928 57),Z3927⟩,⟨(R u21 Z1077 21),(R u100 Z2056 100),Z3305,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4125,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),Z2170,Z3328⟩,⟨Z400,Z1328,(R (R Z2563 u52 52) u58 58),Z3604⟩,⟨Z764,(R (R Z1632 u28 28) u64 64),Z2792,Z3820⟩,⟨Z959,(R u37 Z1907 37),(R u121 Z2976 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,(R u108 Z2272 108),Z3403⟩,⟨Z462,Z1433,Z2636,Z3661⟩,⟨(R u78 Z807 78),(R u101 (R u65 Z1692 65) 101),Z2829,Z3866⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1959 37),(R u57 Z3112 57),Z4023⟩⟩,⟨⟨Z158,Z1218,(R u78 Z2359 78),Z3495⟩,⟨Z539,Z1470,Z2682,Z3719⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1787 u36 36),Z2894,Z3895⟩,⟨(R u21 Z1050 21),(R Z2033 u36 36),(R Z3207 u94 94),Z4068⟩⟩,⟨⟨(R u78 Z291 78),(R u57 Z1245 57),(R u47 Z2437 47),Z3550⟩,⟨(R u78 Z647 78),(R u27 Z1554 27),(R u101 (R u85 Z2736 85) 101),Z3774⟩,⟨Z922,(R u108 (R u100 Z1861 100) 108),(R u121 Z2932 121),Z3932⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),Z3309,Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
