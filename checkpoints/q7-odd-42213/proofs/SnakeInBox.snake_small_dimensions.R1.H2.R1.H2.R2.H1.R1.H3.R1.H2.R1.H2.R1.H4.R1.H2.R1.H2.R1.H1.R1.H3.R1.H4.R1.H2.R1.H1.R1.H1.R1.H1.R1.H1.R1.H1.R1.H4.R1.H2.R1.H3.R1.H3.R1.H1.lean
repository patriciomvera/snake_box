import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550840499) (lf 778319) (lf 3350935)) (node (lf 9961593105863934074886) (lf 106115691389105) (lf 876643) (lf 3342701)) (node (lf 319523) (lf 12175328519692063703106) (lf 811091) (lf 16107462768)) (node (lf 1925307) (lf 123709085556881) (lf 3195139) (lf 125357748158536))) (node (node (lf 2483200005) (lf 2539570) (lf 9445746397716005126304) (lf 3457353)) (node (lf 12013756563) (lf 1630403) (lf 110016824881924623630434348) (lf 3424633)) (node (lf 88255274414894044026257412) (lf 7315497029) (lf 16980549861) (lf 11275272232)) (node (lf 15906218125) (lf 6241689621) (lf 3211535) (lf 126458870415456))) (node (node (lf 2617368583) (lf 68723839311931) (lf 9003074085041039229092) (lf 3490133)) (node (lf 153933775536136) (lf 1026930679425286276) (lf 7584211023) (lf 3408255)) (node (lf 88859811084653856798556166) (lf 7449731143) (lf 16980599003) (lf 13087801408)) (node (lf 62126769446959) (lf 1794139) (lf 3309861) (lf 16107044971))) (node (node (lf 4899086345) (lf 12953559221) (lf 9076870067985174806694) (lf 3228003)) (node (lf 1318945) (lf 1646665) (lf 1657386792662171728) (lf 9664659472)) (node (lf 6789194545579406164104) (lf 62128917192777) (lf 9335178535360133824700) (lf 15033983072)) (node (lf 132503030849681) (lf 15101305051) (lf 3178801) (lf 132503030849681)))) (node (node (node (lf 1204357) (lf 33538661720085) (lf 53332690051153) (lf 3473729)) (node (lf 26939175854089) (lf 141300197630113) (lf 1925347) (lf 3309935)) (node (lf 1368227) (lf 1925325) (lf 2023669) (lf 98967321215016)) (node (lf 4094042157) (lf 132506252353681) (lf 3326211) (lf 131954818023496))) (node (node (lf 10000343173) (lf 106115288703145) (lf 15504023779) (lf 3195211)) (node (lf 3556941843) (lf 5167980613) (lf 132507057823917) (lf 3539321)) (node (lf 125906229469349) (lf 15906513101) (lf 3080313) (lf 13087703092)) (node (lf 3154436111) (lf 186923151294484) (lf 3375385) (lf 15033368672))) (node (node (lf 13355786375) (lf 68723839311917) (lf 9003074085041038983332) (lf 3490135)) (node (lf 14698111123) (lf 43435608825863) (lf 7449731119) (lf 3539327)) (node (lf 1384489) (lf 16040730831) (lf 2072701) (lf 125357211287616)) (node (lf 62126769446957) (lf 8255168603) (lf 3309863) (lf 16912449643))) (node (node (lf 110510650499207) (lf 16980123837) (lf 132506789404873) (lf 3424613)) (node (lf 4362346513) (lf 1477220814650114056) (lf 132507192107185) (lf 12886237248)) (node (lf 8560118009301034107016) (lf 101553310987325458780586000) (lf 25636585566) (lf 15436636262)) (node (lf 132504104607917) (lf 16980386013) (lf 3424565) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 1387141674136010772) (lf 1585320401457348688) (lf 3178821)) (node (lf 82209907429036952849072136) (lf 9445602264933327044768) (lf 62129722662989) (lf 3441009)) (node (lf 55528357437477) (lf 1925339) (lf 2056439) (lf 109962437656616)) (node (lf 7315365933) (lf 745555) (lf 3449251) (lf 125358687682646))) (node (node (lf 13221601413) (lf 4094124059) (lf 59930162274341) (lf 3342667)) (node (lf 12147925139) (lf 55530236715013) (lf 139104127590573) (lf 3391869)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 3080313) (lf 125356405981236)) (node (lf 16040468655) (lf 1540282755446358086) (lf 3490073) (lf 15772450916))) (node (node (lf 2751537159) (lf 11658900734477227950124) (lf 1612349146651181094) (lf 3318163)) (node (lf 990895282853200020) (lf 98531217821735768159698950) (lf 132507191861423) (lf 9664225296)) (node (lf 1333091880732508196) (lf 1712209) (lf 1711436586065690684) (lf 131954281152576)) (node (lf 62126769446929) (lf 6510321755) (lf 3424553) (lf 16912449656))) (node (node (lf 110512261177481) (lf 16980091053) (lf 132506789388457) (lf 3359079)) (node (lf 6509830161) (lf 15638012103) (lf 9445818464107210014896) (lf 13423108168)) (node (lf 10994736881380318609442) (lf 132505178595529) (lf 141304224686305) (lf 16107044931)) (node (lf 132503030800529) (lf 6510338139) (lf 3408183) (lf 132503030800529)))) (node (node (node (lf 873787397950718084) (lf 9002839869819446395028) (lf 1585320401323032608) (lf 3342663)) (node (lf 7674638256168252850312) (lf 581699) (lf 62129722466349) (lf 3391859)) (node (lf 55528894275589) (lf 6241787981) (lf 2056403) (lf 126455112319016)) (node (lf 12684992677) (lf 14430134419) (lf 3547567) (lf 131955757547606))) (node (node (lf 1105927) (lf 12550824091) (lf 13134568224772871192612) (lf 3375445)) (node (lf 2214764553) (lf 125907840344261) (lf 1957999) (lf 3506557)) (node (lf 6912548903) (lf 6376005711) (lf 8389615707) (lf 131953475846196)) (node (lf 16040583343) (lf 15101255881) (lf 3490079) (lf 15435915366))) (node (node (lf 2751537157) (lf 12685107381) (lf 9076870068535266394278) (lf 3473761)) (node (lf 157232310468622) (lf 118210990497927) (lf 62129856946257) (lf 125353990062096)) (node (lf 97318121824421) (lf 62128917192783) (lf 9445872513900345131228) (lf 13423370312)) (node (lf 106114751783081) (lf 68725987057741) (lf 3195179) (lf 106114751783081))) (node (node (lf 13758505101) (lf 175926223011888) (lf 1080992018976014504) (lf 3178861)) (node (lf 15100813457) (lf 630851) (lf 9445818463007429755056) (lf 15302156388)) (node (lf 1925293) (lf 123709085556937) (lf 141304157438144) (lf 16912449603)) (node (lf 434227) (lf 794719) (lf 3522871) (lf 434227))))) (node (node (node (node (lf 548871) (lf 12148170899) (lf 123710025195735) (lf 3375425)) (node (lf 96216999387271) (lf 141300197728433) (lf 1007723) (lf 3211631)) (node (lf 417827) (lf 1695949) (lf 811059) (lf 983075)) (node (lf 1053944579064430754) (lf 132505178579089) (lf 3227907) (lf 126457259802696))) (node (node (lf 4630683653) (lf 20804157478) (lf 1859683) (lf 3490121)) (node (lf 14161240211) (lf 1728707) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 99517413531813) (lf 7315628109) (lf 16980549813) (lf 138549740404776)) (node (lf 1433647) (lf 186923151409220) (lf 3293455) (lf 15033262176))) (node (node (lf 4765048839) (lf 68723570860085) (lf 8707908163813707907236) (lf 3539285)) (node (lf 1269787) (lf 1026932878448541828) (lf 7584210991) (lf 3441023)) (node (lf 127005338443943) (lf 7449862223) (lf 16980598971) (lf 109964048269376)) (node (lf 35737416605737) (lf 6376104027) (lf 3326245) (lf 16108052592))) (node (node (lf 40134926016521) (lf 139101174472885) (lf 132506789404901) (lf 3309923)) (node (lf 270353) (lf 44535120453701) (lf 1657386792662171696) (lf 138548129792016)) (node (lf 8560118009301034123428) (lf 53331750363153) (lf 9445872510601273245884) (lf 15301640259)) (node (lf 106114751766697) (lf 16980353243) (lf 3211569) (lf 106114751766697)))) (node (node (node (lf 1335429) (lf 1387141674136125476) (lf 53332690051105) (lf 3506497)) (node (lf 26940249612297) (lf 7121298999747529801888) (lf 2056427) (lf 3342703)) (node (lf 1466531) (lf 1695939) (lf 2056437) (lf 105564391079976)) (node (lf 7315267629) (lf 8265082710607389065360) (lf 3350935) (lf 13422755912))) (node (node (lf 11074084997) (lf 12416614568) (lf 1876069) (lf 3244363)) (node (lf 172037) (lf 55530505183301) (lf 139104396091597) (lf 3187075)) (node (lf 125906229502117) (lf 14832738501) (lf 3080313) (lf 109963242962996)) (node (lf 7449468967) (lf 1761367) (lf 3408153) (lf 138553498501216))) (node (node (lf 13356032135) (lf 68723570810925) (lf 1892455) (lf 3178845)) (node (lf 14698373275) (lf 56629748359175) (lf 110620845065368920025317422) (lf 10939924496)) (node (lf 26940786663461) (lf 14966972615) (lf 68727732019293) (lf 126456722931776)) (node (lf 35737416572945) (lf 14832853147) (lf 3326247) (lf 16913358972))) (node (node (lf 110512261111943) (lf 12685058221) (lf 132506789404841) (lf 3457381)) (node (lf 6509830161) (lf 1477224663142154248) (lf 132507057856721) (lf 548899)) (node (lf 385069) (lf 101553901283135817486237712) (lf 210014909087838) (lf 876611)) (node (lf 132503030833297) (lf 16980353229) (lf 3506485) (lf 132503030833297)))) (node (node (node (lf 1597575) (lf 6936804533563976614036) (lf 12986944728738600452128) (lf 3227973)) (node (lf 82209907429036952849055752) (lf 9445602263833815416992) (lf 62129722662957) (lf 3457393)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 2023651) (lf 117659019165736)) (node (lf 11879686309) (lf 679955) (lf 3457285) (lf 126458199326806))) (node (node (lf 11074183301) (lf 8254890043) (lf 1603340847750594628) (lf 3178833)) (node (lf 12147925125) (lf 6778626117) (lf 8855504637150434525356) (lf 3416479)) (node (lf 1368103) (lf 15906480269) (lf 3080313) (lf 126455917625396)) (node (lf 12819226791) (lf 14967038163) (lf 3522841) (lf 131956697071716))) (node (node (lf 4899020807) (lf 106115557187765) (lf 1612345298024710182) (lf 3375457)) (node (lf 990895282853200012) (lf 118211393167559) (lf 1080995317913600174) (lf 13087408144)) (node (lf 1333088032240467976) (lf 53331750412361) (lf 1711436586065559612) (lf 12885884992)) (node (lf 91880723694654925561987088) (lf 8389369947) (lf 3457321) (lf 91880723694654925561987088))) (node (node (lf 1207006484530069517) (lf 12819316910) (lf 128108474212521) (lf 3408231)) (node (lf 6510092321) (lf 15638077641) (lf 8892402629997261095088) (lf 14362632278)) (node (lf 1433773) (lf 114912858284177) (lf 141304224686273) (lf 16107724912)) (node (lf 132504104607889) (lf 6510338135) (lf 3424567) (lf 132504104607889)))) (node (node (node (lf 1409359877) (lf 9002857884217955877012) (lf 15101321377) (lf 3375433)) (node (lf 7674638256168252833928) (lf 680003) (lf 68726792429645) (lf 3252619)) (node (lf 88253503491431971867082756) (lf 7315529805) (lf 2056371) (lf 11275165736)) (node (lf 11611185293) (lf 6241804357) (lf 3383707) (lf 14362280022))) (node (node (lf 1006706695) (lf 16845856923) (lf 1603340847750348836) (lf 3391829)) (node (lf 18790744084) (lf 125907571875973) (lf 7584211047) (lf 3539325)) (node (lf 3154436103) (lf 7449747535) (lf 8389615675) (lf 12080578612)) (node (lf 1450033) (lf 1753288) (lf 3522847) (lf 15772467302))) (node (node (lf 4899020805) (lf 139100906021045) (lf 8781695141208057757862) (lf 3490145)) (node (lf 157236471267354) (lf 127008023109831) (lf 62129856946225) (lf 126453501706256)) (node (lf 128104984289447) (lf 53331750395977) (lf 9445872513900345131196) (lf 14362001475)) (node (lf 97318524493969) (lf 8389369933) (lf 3244331) (lf 97318524493969))) (node (node (lf 11610988677) (lf 175926223011872) (lf 1925227) (lf 3195245)) (node (lf 15101075617) (lf 745549) (lf 1007715) (lf 15436374118)) (node (lf 1433763) (lf 132505178579145) (lf 141303352131776) (lf 16913031292)) (node (lf 3959857203) (lf 778331) (lf 3178813) (lf 3959857203))))) (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 123710025162959) (lf 3408193)) (node (lf 113811198713999) (lf 141300197695665) (lf 1941739) (lf 3244399)) (node (lf 811043) (lf 1679555) (lf 679987) (lf 1335416)) (node (lf 1417261) (lf 132506252353737) (lf 3252619) (lf 13422649416))) (node (node (lf 4630814725) (lf 2539558) (lf 6913040483) (lf 3539273)) (node (lf 1220629) (lf 1859779) (lf 139104396091621) (lf 3473785)) (node (lf 125905692598437) (lf 6241755149) (lf 16443547829) (lf 105565196386356)) (node (lf 3288719399) (lf 186923151409172) (lf 3522833) (lf 15772418144))) (node (node (lf 9597689991) (lf 35738221977645) (lf 9003056068993060733092) (lf 3359063)) (node (lf 3959644179) (lf 1630279) (lf 7449927759) (lf 3473791)) (node (lf 783718705347707014) (lf 7449731087) (lf 16846119099) (lf 117660629778496)) (node (lf 62125695672361) (lf 8255152219) (lf 3211559) (lf 983147))) (node (node (lf 4899282953) (lf 12953559213) (lf 128108608659657) (lf 3375461)) (node (lf 532513) (lf 1477224663142154308) (lf 1657386792661942320) (lf 11275624488)) (node (lf 8560081976655523119240) (lf 62127843385361) (lf 210014909087838) (lf 15302418532)) (node (lf 97318390276241) (lf 139103322218701) (lf 3244337) (lf 97318390276241)))) (node (node (node (lf 1597573) (lf 1387141674136125460) (lf 53332689952801) (lf 3522881)) (node (lf 44533509398537) (lf 9445602264933595545760) (lf 1941613) (lf 3375473)) (node (lf 1859747) (lf 1925327) (lf 2007267) (lf 11274838056)) (node (lf 4094009381) (lf 1728595) (lf 3391749) (lf 138551887888456))) (node (node (lf 13221568645) (lf 12886417576) (lf 59930162520101) (lf 3260747)) (node (lf 434197) (lf 6778593349) (lf 139104396091565) (lf 3219847)) (node (lf 125906229436549) (lf 15906480325) (lf 3080313) (lf 117659824472116)) (node (lf 11879702695) (lf 188022797295698) (lf 3424537) (lf 126459138850916))) (node (node (lf 1122313) (lf 11658630518499585720364) (lf 61029808136231) (lf 3277149)) (node (lf 119859250946194) (lf 98530627489893313900199942) (lf 132507192058063) (lf 92368640737296)) (node (lf 26940786663433) (lf 16040714439) (lf 68726792364093) (lf 12885778496)) (node (lf 62126769446953) (lf 16846119067) (lf 3375401) (lf 16107110512))) (node (node (lf 110510650499205) (lf 139100905971885) (lf 128108608430249) (lf 3506533)) (node (lf 6510092321) (lf 1477224663142137864) (lf 141303419314353) (lf 1335363)) (node (lf 483373) (lf 101553901350691461298487312) (lf 25636487262) (lf 1925187)) (node (lf 106114751733905) (lf 1826911) (lf 3522869) (lf 106114751733905)))) (node (node (node (lf 1335443) (lf 9002857885867424759972) (lf 1585320401457348640) (lf 3211591)) (node (lf 7674638247921714299016) (lf 1597507) (lf 68727060930637) (lf 3482023)) (node (lf 55528088969221) (lf 1679437) (lf 2023603) (lf 123156577386536)) (node (lf 12685025453) (lf 5839151123) (lf 3482023) (lf 14362173526))) (node (node (lf 13221666949) (lf 12819341499) (lf 1603340847750594596) (lf 3211601)) (node (lf 98966046916740) (lf 6778560517) (lf 9298240007368015970476) (lf 3441021)) (node (lf 3154452519) (lf 1695823) (lf 2056315) (lf 12080472116)) (node (lf 16040452263) (lf 14430036119) (lf 3326235) (lf 15301804132))) (node (node (lf 40134925950983) (lf 12953559227) (lf 1612349146650951718) (lf 3408225)) (node (lf 990895282450497676) (lf 127007486189767) (lf 1076488969238724782) (lf 109960827043856)) (node (lf 1333091880732508168) (lf 62127843434569) (lf 14020088513050138345532) (lf 138551351017536)) (node (lf 91882494582086001678942224) (lf 6510321741) (lf 3522857) (lf 91882494582086001678942224))) (node (node (lf 9731940485) (lf 1581121) (lf 132506789159081) (lf 3424615)) (node (lf 53330676293649) (lf 8560226109437932765320) (lf 9445818464107209818288) (lf 15033720928)) (node (lf 1417379) (lf 132506252353743) (lf 141304224555201) (lf 983107)) (node (lf 8855234388183685070992) (lf 6510338127) (lf 3473719) (lf 8855234388183685070992)))) (node (node (node (lf 2483101701) (lf 9002857885867424645268) (lf 15101304993) (lf 3408201)) (node (lf 10109185075051814354963) (lf 811075) (lf 68726792429613) (lf 3375481)) (node (lf 88255274414894044227608610) (lf 5436448781) (lf 1859763) (lf 15771959336)) (node (lf 15906218149) (lf 6241804309) (lf 3178761) (lf 138552827412566))) (node (node (lf 2617319431) (lf 1548349) (lf 130307766132901) (lf 3424597)) (node (lf 18790645768) (lf 125907840311429) (lf 62129856897103) (lf 3359103)) (node (lf 6912598055) (lf 5436465167) (lf 1007707) (lf 138550545711156)) (node (lf 35737416622121) (lf 15034138824) (lf 3178789) (lf 131956831289446))) (node (node (lf 40134925950981) (lf 16980091067) (lf 9076843046387410583718) (lf 3514795)) (node (lf 1288081172622163982) (lf 127008023044231) (lf 62129856716849) (lf 15771762704)) (node (lf 128105521225897) (lf 62127843418185) (lf 9445872513900345000124) (lf 14362894422)) (node (lf 106114751783057) (lf 12839492374438441861196) (lf 3309867) (lf 106114751783057))) (node (node (lf 918828891648401540) (lf 175926222913568) (lf 893035) (lf 3244397)) (node (lf 123708011454609) (lf 647235) (lf 1007699) (lf 1335403)) (node (lf 1925295) (lf 114912724066449) (lf 3162371) (lf 117661166649416)) (node (lf 483379) (lf 6376054863) (lf 3244349) (lf 483379))))) (node (node (node (node (lf 1106053) (lf 29140480991253) (lf 1843297) (lf 3440961)) (node (lf 1187857) (lf 141300197695649) (lf 1958123) (lf 3285391)) (node (lf 1351843) (lf 1794253) (lf 1666398938913718322) (lf 16912769148)) (node (lf 3288703013) (lf 132505178546321) (lf 3293443) (lf 15772221512))) (node (node (lf 78582687194285503361908741) (lf 20804157478) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 172051) (lf 1613893) (lf 132507057823949) (lf 3506553)) (node (lf 99517145063557) (lf 14027432133) (lf 16577781975) (lf 12080144436)) (node (lf 7449485359) (lf 186922480205844) (lf 3490067) (lf 131956428636256))) (node (node (lf 11208302727) (lf 68723839311925) (lf 9003074083391570215076) (lf 3424599)) (node (lf 1270064576834265106) (lf 56630151028807) (lf 7449927727) (lf 3506559)) (node (lf 1035923583015338118) (lf 14027448519) (lf 1135045110511911098) (lf 123158187999296)) (node (lf 35737416605713) (lf 6376087635) (lf 3227943) (lf 1925240))) (node (node (lf 79791760605864921497911300) (lf 139101174472877) (lf 128108608659625) (lf 3391845)) (node (lf 794657) (lf 12101424440460528091144) (lf 1657386792527724592) (lf 12080930868)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 25636585582) (lf 15435874371)) (node (lf 106114751766673) (lf 15101305037) (lf 3391797) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 1387137825643986964) (lf 53332555735073) (lf 3547567)) (node (lf 44533509529617) (lf 9445602264933595480224) (lf 68727060930661) (lf 3408241)) (node (lf 1351717) (lf 1794243) (lf 2007219) (lf 13087604776)) (node (lf 7315234853) (lf 712787) (lf 3416479) (lf 123159664394326))) (node (node (lf 11074117765) (lf 4094124083) (lf 55531981545509) (lf 3293515)) (node (lf 3556941829) (lf 4899512325) (lf 139104127590605) (lf 3375485)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 3080313) (lf 123157382692916)) (node (lf 12819243183) (lf 188022327492678) (lf 3473689) (lf 15301697636))) (node (node (lf 1140924423) (lf 11658900736126696767532) (lf 1612349146651181126) (lf 3293533)) (node (lf 10805747853) (lf 98531217785703672605851654) (lf 132507192058031) (lf 98965710602256)) (node (lf 26940786647049) (lf 16040845519) (lf 1711436586065690716) (lf 15772155968)) (node (lf 62125695639569) (lf 1810525) (lf 3408169) (lf 138554572243056))) (node (node (lf 110512261111941) (lf 16980091061) (lf 132506789388489) (lf 3539301)) (node (lf 4362346513) (lf 114912455614661) (lf 9445818464107210014928) (lf 1597603)) (node (lf 483375) (lf 123709085573321) (lf 210014909087838) (lf 1597547)) (node (lf 132504104607913) (lf 6510338139) (lf 3359031) (lf 132504104607913)))) (node (node (node (lf 1597587) (lf 9002857885867424759956) (lf 1585320401457250336) (lf 3227975)) (node (lf 7674638256168252850316) (lf 565315) (lf 68727060930605) (lf 3359091)) (node (lf 55528894341157) (lf 5436448837) (lf 2056419) (lf 125355600674856)) (node (lf 15906250925) (lf 14698602707) (lf 3514795) (lf 15772336214))) (node (node (lf 13221798021) (lf 12819325083) (lf 1603336999258325028) (lf 3342673)) (node (lf 10134634630) (lf 97926681079912863791333380) (lf 9298226494919463764140) (lf 3473789)) (node (lf 2751782919) (lf 5436465223) (lf 1024123) (lf 15772057652)) (node (lf 12819226767) (lf 9076798001593970114710) (lf 3359007) (lf 138553766936676))) (node (node (lf 1140924421) (lf 139101174472891) (lf 9076870068535266394310) (lf 3440993)) (node (lf 990895282853150860) (lf 127008023060679) (lf 1974385) (lf 117657408552976)) (node (lf 1333091880732491784) (lf 44535523123217) (lf 141304224768189) (lf 13422362691)) (node (lf 91882494649641645491191824) (lf 8389402717) (lf 3162411) (lf 91882494649641645491191824))) (node (node (lf 11611021453) (lf 35738221944865) (lf 1049465172316979368) (lf 3539303)) (node (lf 12953329809) (lf 647245) (lf 9445818464106941382832) (lf 15301640227)) (node (lf 1532077) (lf 123709085573265) (lf 141303419248833) (lf 1597560)) (node (lf 1466419) (lf 6510338127) (lf 3506487) (lf 1466419)))) (node (node (node (lf 1409392645) (lf 20804157478) (lf 15101206689) (lf 3424585)) (node (lf 10403094675) (lf 1614019) (lf 110016382146554406048989228) (lf 3408249)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 9224480056518695862450) (lf 131952670539816)) (node (lf 15906349229) (lf 5570600981) (lf 3326221) (lf 125359358771296))) (node (node (lf 4764803079) (lf 35738222026805) (lf 9003074085041039229124) (lf 3473749)) (node (lf 18790744072) (lf 918844288368394372) (lf 62129856897071) (lf 3383707)) (node (lf 6912532487) (lf 6375989319) (lf 1007675) (lf 12885450816)) (node (lf 62125695688745) (lf 1835208) (lf 3227941) (lf 15436021862))) (node (node (lf 2751602697) (lf 106115557138605) (lf 9076870068535266164902) (lf 3539297)) (node (lf 157236471267342) (lf 7896134315035445444742) (lf 62129722499121) (lf 131951059927056)) (node (lf 128105521160329) (lf 62128917192781) (lf 9445872513899808129212) (lf 15033172035)) (node (lf 132504104607919) (lf 139103322218715) (lf 3326251) (lf 132504104607919))) (node (node (lf 1171471) (lf 1441187618913386528) (lf 909419) (lf 3309933)) (node (lf 303139) (lf 745551) (lf 1007667) (lf 1925283)) (node (lf 1532067) (lf 132506252353741) (lf 3187075) (lf 123158724870216)) (node (lf 417811) (lf 778327) (lf 3309885) (lf 417811))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84e109850f0439 0x15a23e9c0b3024e 0xe3c1d647d58a6e 0x153c27e83a28faf) (w 0x1f6e27e85688fb3 0x157a3eec6b30ccd 0x832285c5630a16 0x158e0fc855f815a)) (q (w 0x88a322c6bf0c89 0x1f8622987df8a06 0x16a43f1c6bf0bdd 0x7e405d82210fcb) (w 0xfe43ea47e7815a 0x1fae35986b08fd3 0x110e221850d0891 0x112628a851d08b1))) (q (q (w 0x8823f6c4bb0acd 0x17dc3f7c56909fe 0x19242c885970d86 0x14141d647f18c8e) (w 0x1fd60fc82208fe7 0xeb23fbc6bf0d79 0x1fe61c783ff0fe2 0x13842a787eb0d1d)) (q (w 0x1cf425287308ff7 0x148c3e847fd8e72 0x1af435f869c8fff 0x1a8429748018a5a) (w 0x201632b88038b22 0x18a2403c6b30c09 0x1afc32948098d5a 0x1a5c283480b8d7a)))) (q (q (q (w 0x1af42b446978b36 0x10da406c6030b36 0x1acc31d480f8a02 0x1172409c6551023) (w 0x197432d481585ae 0x205e20b860b0cb7 0x18f240cc5370ac9 0x13f42b2481b8d46)) (q (w 0x163c34f852e903b 0xe9c410c63b103f 0x159a412c38f1047 0x1ec40c148278a6e) (w 0x48e08381230252 0x9f4414c8030c0d 0x166c301827c9057 0x78c0c1482d8d7a))) (q (q (w 0x207e40f85e683c7 0x87a417c1ef0525 0x7e410748318bde 0xf3c24685609067) (w 0x20de252850a906b 0x18ba41cc805082d 0x5c418085dd0ca2 0x20f610182169077)) (q (w 0x148c41fc2630ab9 0x5c42c585de9083 0x210e28184368bbf 0x211613785230ab9) (w 0x1f52423c5430305 0x12ec2b648499016 0x21360c981829097 0x622f3c6b30bcd))))) (q (q (q (q (w 0x142a3bbc7050eee 0x18fa427c3eb0956 0xe9c31fc66b0d2a 0x20b42b64851886e) (w 0x123c25d87fa905b 0x123428547fb8a6e 0x215635186a090a7 0x204434f48578c0e)) (q (w 0x19c635f867090b3 0x15a242dc53d0ad1 0x14141d3485d89fe 0x17762ee817090bf) (w 0x1a4c29585950d49 0xfa4422459589ca 0x218e2bb84f690c3 0x1ad2432c7db0759))) (q (q (w 0x14dc2a948678d46 0x21ae29b855090d3 0x1af43f4486d891a 0xfb42b4486f8b36) (w 0x166c35e87d490e3 0x20c62cd88308d7b 0x147a403c8070d61 0x202434145458a8a)) (q (w 0x202626586838602 0x191a439c2a705c9 0x9f2323c6c30d46 0x1a8c30f487581da) (w 0x17ca43cc65710ef 0x21ee36185f38d46 0x160a43ec569043e 0x142ed887f8d36)))) (q (q (q (w 0x4240a481449103 0x221613681829107 0x22122e8c6a30ba1 0x21fc315488584b6) (w 0x82a43fc301000a 0x1a6c315488783f2 0x222e27d84349113 0x105a446c1f9043d)) (q (w 0x9c40c1488f87f2 0x44c21b425d84ba 0x16262c5858884e3 0xe8c2c5c5010865) (w 0x199e2c7863b0cce 0x512448c86f0d5d 0x224e02581458212 0x20f2324c65d0c91))) (q (q (w 0x14d42b4483d8162 0x225e29b854e912b 0x15a244cc5410a3d 0xd8420c489b87f2) (w 0x227e4038550913b 0x188a450c4970aa1 0x16642d948a38cba 0x229603282ea8b67)) (q (w 0xe8a453c367082d 0x206c35a48a9855a 0xa9c2a783a91037 0x22ae2208445091a) (w 0x19042a984fd0749 0x17ac2c885970d6a 0x160c00245978bd2 0x18f41d245838b0a)))))) (q (q (q (q (q (w 0x83435a85050b22 0xe922c2c5970aa6 0xa3a2c8c20f0a0a 0x12da2f4c1b3035a) (w 0x17ae27884f70652 0x105231ec2ad05d1 0x13fc111464187f2 0x15161cb8544915b)) (q (w 0x1cc2457c06505d1 0x153a458c72b055a 0x4cc11248b38642 0x22de05283a8916b) (w 0x17e22eac5990ba9 0x136c2b345f98b32 0x20ce05688329173 0x20cc2ccc5990bd9))) (q (q (w 0x22040b845ed8c86 0x22ee246854e9103 0x165e27f85970419 0x153a2edc5db02e1) (w 0x10ca45ec3a509fa 0x18ac18048bf89f6 0x230612981828c57 0x9ae13582590305)) (q (w 0x1ac41d184fd0aa5 0x1a4a31dc58f0c76 0xab417246938d2a 0x231628d821a9187) (w 0x1f7430e48c7908a 0x232e45182e49193 0x159a466c0ad041d 0x1a5431048cf89fa)))) (q (q (q (w 0x234642e821e8c43 0x223a469c0e70fcd 0x18436648d581ce 0x17bc11248d780ca) (w 0x1f9405f459b8b36 0x20442d545ef844a 0x15fc2be800491b3 0x15fe34a85d28afb)) (q (w 0x1ac443445d38b5e 0x163e13d86050b1e 0x181c2d6c6a30b59 0x236e13e80bb0d63) (w 0x2fa46ec0e10fcd 0x19405f48df8d62 0x155629b855491c3 0x147a471c48f0a9d))) (q (q (w 0x230211cc23b0472 0x9940c1423b84be 0xcb4220425584aa 0x17540a84265888a) (w 0x23961ff85689183 0x239e10785030869 0x111a474c06502a9 0x64c10a48eb8a3a)) (q (w 0x64e0cb855b0a36 0x35a476c4bb0ac9 0x106c1db48ef81f6 0x10cc27d854e8837) (w 0x19402f86d491e3 0x23d6153844691e7 0x5dc10081310429 0x23e607d829291ef))))) (q (q (q (q (w 0x134a47dc10f0425 0x131c41d434d869a 0x1a8c34844d3898a 0x1a8c36185668d23) (w 0xffc3ea48fd8cea 0x240625d84e291ff 0x19a2481c0fd0841 0xb8c1d146698d46)) (q (w 0x19b632e866c85c7 0x154231fc63f0865 0x1a543354905891e 0x139c348861e8cd7) (w 0x18e031836505da 0x1a8230fc1ad0521 0x219e294855310ce 0x191434e49078a6e))) (q (q (w 0x242e29483ad1213 0x1f5a486c3e90ab9 0x20043ea46478c8e 0xa40158212921f) (w 0xae05288fa8053 0xe3c29488590749 0x23ee252855a90b3 0x2132488c57510c1)) (q (w 0x191c47f484d835e 0x874100884c8c8f 0x14a210ec293042e 0x188e311865d0d4e) (w 0x852426c9090a51 0xbb2484c50d0a3a 0x149c230491386ca 0x11bc1c284f6922b)))) (q (q (q (w 0x16262c48004922f 0x10a4231852708b9 0x149409682189233 0x247621284509237) (w 0x1a8248fc69d0a51 0x183c30646918d22 0x1a861c4809a8c1b 0x248624685350ac1)) (q (w 0x16c2491c19d0a15 0x73c36a466d8cda 0x1a8c33a49258f12 0x99c12b81828ceb) (w 0x1a8e214845684af 0x184a2ddc60f0b75 0x184e15b83011112 0x97e12f81e90525))) (q (q (w 0x156a444c517088d 0x85c10e851b090a 0x1eda10ec263051a 0x4c2493c78d055a) (w 0x24a6083802f0336 0x13522a3c48b0a8d 0xa8416f44d5890e 0xb0e14f82c285bf)) (q (w 0xb0215fc29f057d 0x4240a342c1853e 0x12ce24284b2828f 0x12da25ac4850969) (w 0x41c09844b7890a 0x4be083812e8263 0x128a1a6c4870699 0x11f425044a388fa))))))) (q (q (q (q (q (q (w 0x127e23e849e8943 0xada0a0c1010281 0xa6416642b7852e 0xb4614c82d0859b) (w 0x46a167c299059d 0x11fc265411b81fe 0x109e24084268997 0x48208fc0ff023d)) (q (w 0x3fc08e412181fe 0x64e1368192823b 0x17ba0bfc17f11ed 0x73c03148f781ca) (w 0x134e23f84d280c7 0x122c3c5870009 0x163401340058b02 0x9e2c980268b03))) (q (q (w 0x5c204ec5a70139 0x17640b8458d8bae 0x164e313830082e3 0xc022d3c6290601) (w 0x18bc18045d78c5a 0xc0631883008bb3 0x109a313c661084d 0x1a6428344278cc6)) (q (w 0x16de35f85b68a0f 0x141a2c0c6b30b01 0x1a5401345078d66 0x16c632e85b0804f) (w 0x2722dcc65d0b71 0x183c2d2409d8cba 0x1636355858c8b4b 0x19ea2c9c6ab0b25)))) (q (q (q (w 0x1ab4002460f8d5a 0x5c63568170800b 0x16fa2d3c6ad0b4d 0x1a6c2e345bf8d36) (w 0x185e34d86168b8f 0x175a313c69b0c4d 0x19442d145d78d0e 0x18a6328864e8b47)) (q (w 0x17622c3c6510b0d 0x18042e145d98ca2 0x16d630085b48b87 0x167a2e5c6010b95) (w 0xc2c00c459f8c02 0xa8e15180188617 0x6214fc29f0031 0xa5400c46018ede))) (q (q (w 0xa861508018852b 0x62152c2a50031 0xc3c00c4305860a 0x18b63878018861f) (w 0x62317c7650031 0x1d0400c46318eb2 0x19463bd80188c9f 0x6232ec7730031)) (q (w 0x1da400c46618eba 0x19ee3b080188cc7 0x62343c7290031 0x5c18940198da6) (w 0x1a563778312802f 0xc4a006c00d0625 0x1bfc34a40138026 0x180637e86008627))))) (q (q (q (q (w 0xa9214ac6ed0529 0x41421342a5821a 0x189e0828626884f 0x18ba316c6e50c59) (w 0x1bc4318462f8df2 0x193e374864e8c63 0x1972328c7070ca1 0x1bcc330465d8e02)) (q (w 0x198e37d86628cc3 0x1a1a33dc6f50cf5 0x1b2c00c46878dce 0x64e29181928033) (w 0x82a34ac11311cd 0x5c3bb46999086 0x1a6e3e3800d0026 0x86609482030431))) (q (q (w 0x1aae296885704f5 0x1ab639c84bb0e65 0x139a359c1d11055 0x1a461b285290d22) (w 0x14d423084b90acd 0x7dc11046bf8a2e 0x1b4e079889c8d97 0x804377c0330429)) (q (w 0x6bc0c1817f82fe 0x874149828d0326 0x84c49480d6843b 0xe4c1c8887e8e1f) (w 0x1d061b082ec8e53 0x1d6606088d90751 0x1404109810f086d 0x1d761d483a3014a)))) (q (q (q (w 0x8323b0c8110fba 0x1d962f3881110be 0x142c2ae8197108d 0x165e2cb85848ed3) (w 0x87613185230439 0x85c019819d0261 0x142c2ae851b042a 0x8040bf82168edf)) (q (w 0x79c0ee818282ff 0x55c026809a83cf 0x1dce0a4810f1252 0x109425d813908a1) (w 0x118416b84788ef7 0x211e1f7885a9087 0x215e1ac835f0601 0x86c259851b0ac1))) (q (q (w 0x35c494807700f2 0x534112487f8a46 0x4e448e489d817a 0x106441a84e691b3) (w 0xfc61f88414906b 0x1aa42fc83f90fdd 0x239e299869d0fee 0x1162495c5350ab9)) (q (w 0x52c21a84231086 0x2202421c1490266 0x136c421488183fa 0x210e29384d70972) (w 0x24b62c685fb04a1 0x138a497c0f31055 0x542498c47d08fe 0x21fa499c10101fe)))))) (q (q (q (q (q (w 0xe9c1d180a5079e 0x24d614d82970da2 0x128a49bc6cb0435 0x2ea49cc5d90cfe) (w 0x1442c4493b814e 0x24ec05f893d80b2 0xf541fa8300927f 0x250642b8419082e)) (q (w 0x23142b04943927e 0x12341e780a5128b 0x10cc1d183a7021e 0xa5c14e8763086e) (w 0x211c49889430536 0x1fdc32d86931266 0x16cc2ea88110fba 0x1a7c34e86a70d4a))) (q (q (w 0x14ce29185330d52 0x211c405c80b0829 0xc024a3c3d107de 0x139c27284910982) (w 0x250c42b86590d26 0x7f41104659927e 0x55408881350bbe 0x7fc110494982ae)) (q (w 0x252c49e89489297 0x195c4a0857f127b 0x16a42d785ad0fc6 0x1dd43da89470cb2) (w 0x39c29987030f8a 0x19662d980be8a67 0xe8a4a4c0a5074d 0xf441f8494d87a2)))) (q (q (q (w 0x253e1e7885287e3 0x8824a8c3310965 0x25561d289538a0a 0x16ac2d488110fc6) (w 0xac21b49578176 0xa5c14e8763074e 0x24ec2c149598536 0x18ac32c805900a2)) (q (w 0xd7c1ac85b307e2 0x25762a1855c92b7 0x114a4a0c3f11281 0xfe42b6495f8272) (w 0x4c00b864e92c3 0x9bc2994963801a 0x138449085648a67 0x14fc1ea883a9243))) (q (q (w 0x15b42b484110982 0x40c1114965908e 0x15924b3c5f90202 0x120c23f84e1081a) (w 0xab4176496988fa 0x22024b6c06512d7 0x89411080ab026e 0x26a440c94b113a)) (q (w 0x1062036c07500da 0x14fc44d489d86be 0x25be02880be9137 0x13824b8c9670d51) (w 0x25c44a1847d08fe 0x1a9434986a90b66 0x14c4353865b07e2 0x41421a86f692e3))))) (q (q (q (q (w 0x120c2b340ff81fe 0x137426f80ff1286 0x1aa42d983f112e2 0x1a743fb869f0fba) (w 0x3fe29886a70cb6 0x3fa082c34309c1 0x73c26b8149126a 0x24d6298869f1022)) (q (w 0xe8c2198287129d 0xa743b189590e7e 0x24d407f829b052e 0x1f744088533039a) (w 0x9bc07385310d3e 0x159c42187be850f 0x19c43fb821f0ef6 0x14fc0fe87dd0fc6))) (q (q (w 0x250c2ef85ab0b52 0x7140df83f11282 0x1ed43ba87c50e06 0x17e42d988809087) (w 0x7140df88430cbe 0x39c3ba87c50e06 0x15a43fb85a89087 0x25063fb87ee926b)) (q (w 0x250e32f86530bf2 0xa1c29988430f35 0x7140df8880850f 0x210e24784328a67) (w 0xa5c14e88818ef2 0x22e42a745338a66 0x14cc3db83d70a6e 0x1fac3ee85b30bf2)))) (q (q (q (w 0x1a9434989690d3e 0x1aa44b3869d0fee 0x22043b145338a62 0x3fa440c297053a) (w 0x1a7c3ee88810a66 0x14dc48240ff8a62 0x22e62fd824c8a67 0x22e207fc28701fd)) (q (w 0x256c447494f8b26 0x196c49885d51266 0x1a7c3ee88810d4e 0x14c435286930d52) (w 0x3fe07f828701ce 0x154a447c1fd0a0d 0x196c32049318a76 0x256e3f5889692b3))) (q (q (w 0x22444b3c48f112d 0xa1c07f87d10f6a 0xa1c07f87d107ae 0xa1e0d3856681ff) (w 0x224614d82970745 0x13d24b4c1a70ad9 0x8b410949718972 0x25d6073864092e7)) (q (w 0x25de29886a70cb6 0x75c250860f0bc5 0x25e60c5831b0c1f 0x25ee2c986790941) (w 0x256629889590d4d 0x62c4bdc47d12f5 0x694456828692fb 0x25fe2c685e0915b)))))))) (q (q (q (q (q (q (q (w 0x18ca011c0230875 0x260e1b589818b26 0x88a4c2c18b0941 0x16cc2fc80bf029a) (w 0xa6414b88ae930f 0x262e0d181d69313 0x22124c6c4810869 0x22160848487036a)) (q (w 0x199a4c7c1a50449 0x24c24c8c49b0566 0xc5c47849318482 0x2ac06048f18936) (w 0x19ac352499380b2 0xea41598728932b 0x113a4cbc891074a 0x1aa24ccc33f0686))) (q (q (w 0x267605f899b8b66 0x25e421a499f8a5e 0x261c4c7814f0a06 0x25e62d985f9017e) (w 0x8a4c3c4250865 0xbec1b54023822a 0xc8c21d42fb85fe 0x29c2c142ff863e)) (q (w 0x15cc39f436b8c56 0x183a4d0c7790ee2 0x17e4112460f8316 0x15a24d2c14b1347) (w 0x183c4d3c43509f6 0x1f7407889a505fe 0x1a743fb88ad0d3e 0x183e29886a90bf2)))) (q (q (q (w 0x1aa434f87dd12f1 0x17c05f49798a62 0x183c20b8979134b 0x16cc4bb80ff07f2) (w 0x14c4353865b0d52 0x148c13188c68c1f 0x10cc131885292f3 0x25f6191897c9353)) (q (w 0x11f44c285df0d01 0x26b611e827a9357 0x53c06080a512e6 0x16cc3068149021e) (w 0x14c407982750d52 0x269c423897c829f 0x1a743fb869f0fba 0xcec2b649738a62))) (q (q (w 0x1a743fb897312fb 0xfe420b814f0a62 0x1a9c32d897701fe 0x53e30780f30a62) (w 0x26aa4b9c53f0ad1 0xa7417c84331136 0x70c0a786eb052e 0x1f743fb860f037a)) (q (w 0x3fc298869f0d3a 0xbe61918432829f 0x183e1e883d50601 0x231a44dc99b0a61) (w 0xb5c22b48c78a46 0x9ec11880dc934f 0x3764b785830bb6 0xfd420b833b0ac9))))) (q (q (q (q (w 0x263623e898c8463 0x26ae24e81890aa1 0xa7a45fc8bf0aa1 0x90413d49af806e) (w 0x127444589aa9363 0x25dc1eb814e9117 0x26ae09c8152829f 0x109c4d9c39d0d2d)) (q (w 0x8cc0a681390182 0x17740fe827b043e 0x25bc2c381c3037a 0x8c24dac9931276) (w 0x1d242b988450a6a 0x196c49f8301136a 0x18342fc85b30fee 0x14bc354869d0d4e))) (q (q (w 0x1bdc3d783d507a2 0x39c3db83cf0ec6 0x3fc0a787b307ae 0x5c009862e829f) (w 0x53c4bb49b5801a 0x45402c8156829f 0x26e60a7882a936f 0x2ea4ddc3f9121d)) (q (w 0x228c353489b9136 0x26fe1f6890e937b 0x8c2437c86f0d39 0x1e142b9862b1256) (w 0x26a2495c78d0f12 0xa5c14e87791342 0xfd44be84169343 0x1cfc3a685830c56)))) (q (q (q (w 0x1a9c32d869d0fee 0x175449985b312de 0x19423a6c52f0d52 0x80410181830106) (w 0x2ea4bec7cb0e0e 0x270610d89a9814a 0x26404d807712fa 0xe1c0f9806d0ee6)) (q (w 0x9843e786e301ee 0x332036c05f009a 0x24a409880d50012 0x25e425685430a82) (w 0x1dce2b9850b108a 0x1dcc36f80f710fd 0x1b402f81491352 0x160c353865b1256))) (q (q (w 0x24cc4c9893b12de 0x175434e87f700ca 0x98429786a90b66 0x1fc1fb80de80db) (w 0x3dc1c381f30132 0x1f243c686e30c56 0x17c03685230f9e 0x160c2dd804d00ca)) (q (w 0x264c2ea89331276 0x14bc35485b312de 0x24ec3a689a1017e 0x1a7c2d987dd1326) (w 0xf541e8852f0d52 0x53c07f89b907ae 0x294068406d879e 0x1b6073806c8dbf)))))) (q (q (q (q (q (w 0x258a371c107135d 0xc6c333474d8e9e 0x1b44ac4773862e 0xfd42b4406d81ce) (w 0x1f3e29f85668f93 0x1d2243fc0170541 0x53e036814f125e 0x24ae18b831b0fb1)) (q (w 0x24ce2ec867f093d 0x153c49589598322 0xfc41eb8419120e 0x1ebc29b82310a6e) (w 0x1a7c3f588110ec6 0x1a9c32d869d0fee 0x1a2c26549638a62 0xc041ea86408d17))) (q (q (w 0x14d411883f1127e 0x1d8c37b87af0aba 0x16cc13187b30ae6 0xf3c32042318a46) (w 0x1aa44b187b70462 0x1a9c32d869d0fee 0x1b40a780e70a62 0x4c330406d81fe)) (q (w 0x53e3cb8017001a 0xbb2118c0f70131 0x26c2320c41710f2 0x21a237bc931100e) (w 0x8c0134807847a 0xc5c18e811500b2 0x252c4b784190b06 0x17e42d986690cb6)))) (q (q (q (w 0x1aec35a86b70d72 0x176c41d849b0a9e 0xc02011c1bd0386 0x17442a7893d0936) (w 0x181430387e30fd6 0xfbc011827d0c06 0x8e37b853707ea 0xf5c011880b0ad1)) (q (w 0x1dd43e287030a6e 0x8e03687530f6a 0x20ea013c80d04f5 0xe441d1431792e6) (w 0x16b4303827a863b 0x1b242d9893e8d73 0x70c0de83170602 0x1dd43e2870307a2))) (q (q (w 0x15a429f892c862f 0x1bde13d81bd0386 0x15aa358c6b10181 0x9ec1a2892d0a7e) (w 0x16cc306893b01ba 0x194c3fb865f0b76 0x1c0c10281c3037a 0x1a6a1a2c7750f8a)) (q (w 0x16cc4c9456b87c6 0x3721a2c65f068a 0x16cc2dd89931276 0xcf42b686c90c1a) (w 0x70c1a284170676 0x1dd43e28703037a 0xcf62a1856081bb 0xc5a1a2c5a10101))))) (q (q (q (q (w 0xc0206ec3d501ba 0x196c49f84170676 0x20b4303860b0b5a 0x1c0c1ea80dd04fa) (w 0x3764a387750f8a 0x18343fb86f704f9 0x37420a865f0ca6 0x1f14381820507f2)) (q (w 0x8e03687530046 0xba206ec7e31281 0x212420a43178562 0x1bde1fc85a187ae) (w 0x157429a8935017d 0x202e2b98065079e 0x19420986590cbd 0x168c34484ca901b))) (q (q (w 0x4d427f80810ade 0x89411080410272 0x16dc3f187f701be 0xd8c1a980bf0b52) (w 0x98c1fc880b101a 0x19437b87d10ffe 0x3fc03687cd0f16 0x12344b840818046)) (q (w 0xd0422945a391b2 0x16de09c842511b2 0x1f42405c9a30ced 0x153a406c5730b42) (w 0x194c3f586710b46 0x14dc1eb84150caa 0x13dc25c85648b47 0x1efc32984690fee)))) (q (q (q (w 0x14dc1eb85a3082a 0xd401b821a8b47 0x12ac0c182c30402 0x13e417a84cf095a) (w 0x20b623482d709ee 0x60c34d80850131 0x12ac2a1854101ee 0xf3c285855d095a)) (q (w 0x2160f987c70e0a 0x16dc22986190599 0x194c2d98671127e 0x212609c84250cbe) (w 0xb343b9867308a5 0xbec30c84251306 0x202c2db42fb8c6e 0x20444cb45b78272))) (q (q (w 0x162449f80a70b56 0x212420985b705f6 0x20b43df8139010a 0x168c3e887ff04c6) (w 0x1f143818705101a 0xb843da87750f8e 0x164026879b07f2 0xe1c01181f300a2)) (q (w 0x1b43e6805f0dc2 0x60a042c08101fe 0x150c22e8457036a 0x142c2ae84ad0a2e) (w 0x12ac266856a85f7 0x156a2b5c4f909ee 0x4cc2a1845f09d2 0x7a40ef81550306))))))) (q (q (q (q (q (q (w 0xd4420944e98376 0x15fc27486570ad6 0xf3c05f85af0b5a 0x149c23482d705f6) (w 0xbee13187c70e0a 0x1efc209c1390bdd 0x16843e887ff05f6 0x2143e6879b101a)) (q (w 0x20401180ff00da 0xdec34d402387f2 0x39c011406d86e2 0x2062a1855a8047) (w 0x160a042c6b104f9 0x3fe4b7893b1326 0x19da17dc0130dc5 0x9ea1bdc21f0bf2))) (q (q (w 0xfbc2ec44e9913e 0xfbc315456b87ea 0xe444a645a187ea 0x16de13788c68b47) (w 0x1892339c7f711a1 0x60a33bc2ed0cb2 0x1902358c1e903be 0x41c10a480b86c6)) (q (w 0x1854168480d8216 0xf5c2478666905b 0x21a60f982929093 0xb6616982d910fd) (w 0x21e630187e30441 0xa8408588990625 0x6d40a2487f854a 0x86a0a2c45d08ae)))) (q (q (q (w 0x204c1d2489f84de 0x1bbc10b4813882a 0x24740a584e28ddf 0xe64151414b886a) (w 0x109425d814a91a3 0x236630c82d08297 0x46a49ac5c30235 0x14c168493d8b7e)) (q (w 0x105a49fc2ed05ca 0x10c16649419332 0x25364bf81d4859b 0x17742c3813f0445) (w 0xcec19b844e92c7 0x9fa4a0c94112e3 0xfdc20b427f838e 0x25f60c7811a87ef))) (q (q (w 0xea24bfc4070af1 0x15424ccc2b50156 0x196c35349a1848e 0x3c41b184169353) (w 0x26e628386c0935f 0x10ca2acc4a50ab1 0xd8441c49c3891a 0x12f4163844e9073)) (q (w 0x15f430882b6938b 0x12a40958440856f 0x271e21484408c23 0x210a4e4c4c10ac9) (w 0x16fc3154843884a 0x1ce03985809397 0x13e22c0c0611225 0x2cc48d4913870a))))) (q (q (q (q (w 0x27362c583a69237 0x159a4e7c2ad0751 0xe924e8c5371002 0x1b421e3c3c3078e) (w 0xe2417389d380c2 0xb9e14b829906a2 0x38407c89d3017d 0x184124894c93a7)) (q (w 0x9f405f827b029a 0x10842bb873f01ca 0x1dc437582e713a6 0xb9e42683ae829b) (w 0x14a24a6c29b0532 0x220644089d5932a 0xa5c14d80ad1045 0x129421c876293af))) (q (q (w 0x231c285810f091a 0x276614e82970ae6 0x2fa417c229105d 0x1b444edc05f01c6) (w 0x5343ab49dd83e6 0x1a5c1f6891703fa 0x1f5411281a30372 0xbc09881830a6e)) (q (w 0xa6c3b686ed0336 0x15dc3fb829d0ed6 0x11a4489414d8ee2 0x22bc2198757091a) (w 0x86c3b385250ec6 0x88411281f70272 0x53414e82970532 0x1c344ee828f046e)))) (q (q (q (w 0x3ec06b80d1105e 0x1de41eb875f0aee 0xf3c052826113b2 0x1f744518891074e) (w 0x18342fc85b31022 0x1aa434f869d0d4e 0xa5c14d87710a5a 0x1a720a6c9d70e4e)) (q (w 0x8de296819b8fc6 0xfe406d49138442 0x27660fc820c922f 0x22424eec5370a0d) (w 0x3cc05d49df87ae 0xa5c14c82e893c3 0xffc3f883b093c7 0x229a1d8c29b0532))) (q (q (w 0x20844ef40eb81d6 0x14b44ee869e8fe3 0x12d4475821a914f 0x1ec01780310a4a) (w 0x244414a80d71102 0x294064826101f6 0x135c34f8811074e 0xa5c14d814d0a5a)) (q (w 0x1ee1e583cd060e 0x1c9a064c94d0eb5 0x1dd403d830793ae 0x1aa42dd891680f7) (w 0x23ae07380c30a5a 0x1ee3ba807b0ebe 0x3b413d8209086d 0x183440887dd074e)))))) (q (q (q (q (q (w 0x1c9c29686a90d3e 0xa6c29085230ec6 0x245e3bc829d052e 0x275c11081fd1259) (w 0x9f413d81890382 0x1aa430685f901da 0x27763b586eb0a5a 0x1d8a4efc9ad0ac1)) (q (w 0x149c22c49e58866 0x20a641489de93cf 0x123425287dd13c9 0x3b429688290d3e) (w 0xa5c48b89dd0ee2 0x1de41e583cd053a 0x245e4ca84329053 0x15c42ae823d0d55))) (q (q (w 0x14aa4eec3cb079a 0xa7414b8917922e 0x294094893693cb 0xa6c4eb83a70e4e) (w 0x204435485f9052e 0x734386852d0d3e 0x27943b189ad1056 0x1aa430689df091a)) (q (w 0x1dc41e583cd0a5a 0x1de4414875f13ba 0x15c41c484208797 0xf2e07283ca9053) (w 0xf2c49bc523060d 0x1ec39f87750ef2 0x5c404483448797 0x263c05f80d90492)))) (q (q (q (w 0x16cc2dd827b1362 0x20ac354860d0bf2 0x1dac37582fd0a5a 0xe06180e50006) (w 0x1dd403d873f0796 0x2263f8875e80f7 0xa7414d8233111d 0x36629389a68187)) (q (w 0x8ce29689bd05d1 0x10da10cc5250431 0x1d8c17ec52f132a 0xf2e134850a868b) (w 0x223e14e829912bd 0x257e09482290425 0x188e032862313c5 0x223c22284650ecd))) (q (q (w 0x1a743ab86710576 0xaee386852d0c46 0x1d7c15d82e70045 0x80c38682951222) (w 0x86c114851b0a3a 0x148c14d82990426 0xa5c17e42bb84c6 0x1d8c08782fd853a)) (q (w 0xb5c2328144932b 0x223c3b384290a4e 0x1d6c34e87570ce2 0x1c344a6852d0c46) (w 0x98c15d899512be 0x147c11c85468577 0x223c3b384290a4e 0x1ec297869d0ce2))))) (q (q (q (q (w 0x28c05080c90e1a 0x14940968129052a 0xbf43b140a38576 0x43c051834485fb) (w 0x1d7a051c29d052e 0x1d6c01187570772 0x191445183af1312 0x1c34297869d0d4e)) (q (w 0xa6413082130452 0x7dc45343458536 0xa7414d82610436 0x28c1a285250ef2) (w 0x29441140a38576 0xc1c14b829b0146 0xe00187788147 0xbf215dc0a30e7e))) (q (q (w 0x86c116810f0252 0x28404f826f042e 0x27e15d80a30a46 0xc1a050c1f91225) (w 0x49c116409f813e 0x33217ec2170436 0x29413782fd0402 0x1a7c2918811074e)) (q (w 0xa6c4eb852d0e4e 0xaec051807b052e 0x24b203dc09f052a 0x22b404fc0c30312) (w 0x150c06640a384f6 0xaee2cc866e8187 0xbf607989430829 0x22321a2c87904f5)))) (q (q (q (w 0x39413e48238272 0x1dd2447c60d10f3 0x73443c407b80f6 0x253607d8420914f) (w 0x17da4c4c0ad074d 0x129422045b98b72 0x26b61e78890932b 0x262614b829b1311)) (q (w 0x9f413d898f013d 0x17e4306876b0dd6 0x26f627f8912813f 0x30a475c8eb0ee9) (w 0x15a2007c3cd001e 0x14842ac40c39002 0x3c43083068ab3 0x2e404f400f8aea))) (q (q (w 0x204445183a705d2 0x14b4354869f0d4e 0xa641dc875713ae 0x1cfc2a482970536) (w 0x1dd41d8875b001e 0x3e475875f00f6 0x1dac37580a304f9 0x36c2dc822080f7)) (q (w 0x3c0018774813f 0x28e25d89d08007 0x1c9c052826112bd 0x5344eb83a71102) (w 0x14b4386869f1022 0x1d5c14b829b0c46 0xee406440db8eea 0xc39f80db0193))))))))) (q (q (q (q (q (q (q (q (w 0x1dd4475875f001e 0x3ec13080d08007 0x36e072827a801f 0x16cc4e980d1047a) (w 0xc29686a90c1a 0xa6c4a480c90eae 0x14b434f8811052e 0x1a7c40889ac8193)) (q (w 0x1c9a064c52d0192 0x26241e780a5001e 0xa5c14d8891074e 0x32439f80031042) (w 0x20625280808193 0x20fa183c1a10969 0x148447d43b18aea 0x188e12488a08b73))) (q (q (w 0x1dd2375c19f0969 0x1e404d40c98192 0x9bc41b43838706 0x1dae4eb87748eaf) (w 0x5363ba84d70299 0x18342fc87f700f5 0x14b4354869f0d3a 0x3243af87f101e6)) (q (w 0x1cfa3b5c76b0eea 0x2220a6c76b029a 0x1b7a044c7750192 0x9a444883a7079e) (w 0xa6c07080f30e7e 0x2243bc8003052e 0x1d7c296869f1022 0x1b42064c7750192)))) (q (q (q (w 0x257c07b870d134a 0x1b4403d873e8da3 0x1c9c052826f01a2 0x22444eb83a7079e) (w 0x1de400182970536 0x16cc2fc860d0112 0x1fdc34f88110d52 0x3243ba852d0d3a)) (q (w 0x204414d89488007 0x1dd414b852d0d3e 0x1c9c137894480f7 0x2794246807b13ae) (w 0x10dc0878881126e 0xa74296869f0fba 0x1d8c0a68771052e 0x20444d687750006))) (q (q (w 0xe3ba852d0d3e 0x20da03dc14908ed 0x1fdc47240898ae2 0x32629b85290d3a) (w 0x8520a6c7f30445 0x78a368c1290402 0xe3c17341e383b2 0x116c29382de85cf)) (q (w 0xf0c18042df88b2 0xdc09746df8646 0x1dae24789168e7f 0x1dc613485730a15) (w 0xcf60c1825d0679 0x1de605480af0b11 0x8823f8c3d70c75 0x1fce32287e30fe6))))) (q (q (q (q (w 0x20862fb86490fad 0x21341d688010fb5 0x2ea41fc3ff1003 0x72c04246b98d72) (w 0x33c04a408580be 0xab421b40998132 0x14b44cd80c0819f 0x218607286aa909b)) (q (w 0x87a40ec81d0759 0x40c0808237846e 0x12cc2ad41018e06 0x10a44d3410387ca) (w 0x220619082e48e07 0x22aa448c32d057d 0xd1c16f48a1814a 0x94c36842df88b6))) (q (q (w 0x12ca129c2290a4a 0x2272368c3330342 0xdc15f489d87aa 0x22ae134884e806f) (w 0x109a146c23d0519 0xa743134427853a 0xc1e1998306853b 0x202313c5731155)) (q (w 0x148c1d840818a42 0x1b7e23e86de8763 0x37a455c3db1321 0x11f449c48e581ca) (w 0x1dbe291876e91d7 0x1afa042c0ef0109 0x61c44546bf8a22 0x116c289845e9117)))) (q (q (q (w 0x117e18c877288b7 0x24aa3b9c31911e1 0x1c437048f187b6 0x1ac3bb40718e42) (w 0xcbc06948fb8e42 0x109413840d38656 0x1d5e1f487569257 0x35a17dc01705f5)) (q (w 0x24e628589378da2 0x251629787650d3d 0xada08cc119041d 0xf8c42242b78202) (w 0x19140a6495f8a82 0xaec21b414d8fc6 0xe141dd420f841e 0x8bc10f42bb8842))) (q (q (w 0x1f7e3ef84509313 0x1ec44da4991834e 0x12b4136850a9337 0x14a44d4841884db) (w 0xc041e983a2934b 0xade0808589056e 0x20441ed88b30745 0x61c09049a78fd6)) (q (w 0x1f0c2478690935b 0x1fdc1ff8864936b 0x79c36a48658c8a 0x79e1b083670f0e) (w 0x10dc219818f0941 0x5c00c49d38a02 0x275e36e8013001a 0x10824eec3e90ac1)))))) (q (q (q (q (q (w 0x13924efc37f07ce 0x27224f1c1a50356 0x1f7434a49c989fa 0x14bc354869f0b32) (w 0x62c4754695815a 0x9fa4f2c4e109ca 0x124c41d427f81de 0x40421b84350642)) (q (w 0x20761ff881c93d3 0xb3a4f5c9bd0acd 0x232c35342cf8c32 0x183413c48cb8a5a) (w 0x7ec2af46bb8d76 0x27b607280be8abf 0x27be20b83190829 0x134a4f8c6670d3d))) (q (q (w 0x4044b244d38202 0x15f6080857c92cb 0x1ca2002c1010009 0x4042c447298202) (w 0x160e08085828b13 0x17722c3c1010b0d 0x4042ef45dd8202 0x176e08085da8bbf)) (q (w 0x5c22c6c1010b19 0x4044cb41718202 0x20ee080883a932f 0x3fa496c1011259) (w 0x4041b540ff8202 0x258e080896286d7 0x502080c1010ef1 0x1c0a2e4c5870b92)))) (q (q (q (w 0x161c2ee470388ca 0x132c2c186848ef3 0x135626a84f28d0b 0xcc01780cd01a9) (w 0x15f42ce402f8012 0xd84272403380ce 0x34009867a80cf 0xc02066c7a5002e)) (q (w 0x95447c40d58b12 0x167607b828e84ab 0x1a742fc86710fbd 0x65c14748f98d52) (w 0xce427049f3833e 0x1a743fb84c10aca 0x132a4fac6a50d26 0xaa406a41a7834e))) (q (q (w 0xeb61ff83ac81ab 0x1a7c2cc88110b21 0x14842ad45918d52 0x11024fbc4850916) (w 0x1214184843f006e 0x5f413940378912 0x4cc23049f98302 0x1b740f987c293f7)) (q (w 0x1164025845693fb 0x7bc4da89d68097 0xc3418481bb03da 0x230435449b58622) (w 0x145437748c18a56 0x148c2ad49ff8a12 0x266a500c4850916 0x134c2b34a038226))))) (q (q (q (q (w 0x281e07180c0940b 0x266c504c1130b21 0xc2428589f7079e 0x27de2428311061a) (w 0x1fb2505c1390449 0xfe40664a0d8a6e 0xbb408788f4941f 0x1a9c2ea88a302ae)) (q (w 0x1224242852f0d52 0x284e09c81549423 0x104250ac0ad0179 0x26041b44a1787f2) (w 0x286e24b883a9433 0x1cdc05689f70a5d 0x166c2e649f79402 0x14ac4d186a88b37))) (q (q (w 0x1f1c500c1391347 0x20743cb4a1d8e3a 0x13941b387a50772 0x1a9432287f70d26) (w 0x1f1c25d85290d3a 0x7b44eb81ef0f86 0x28741848311061a 0xd942ca481d8376)) (q (w 0x6ec3e3881d0f0e 0xc4418681ed13ae 0x7bc3e184bb0612 0xfcc0a64595943a) (w 0x115c09985270f2e 0x2076244848708b6 0x1c7403081ed0db9 0x266a50ec8a505d6)))) (q (q (q (w 0x43c1538443055a 0x1c74032815705d2 0x1f0c1b286dd03da 0x228c50e835109de) (w 0x14bc35486a70baa 0xc3418481bb0f0e 0x1f1c24384850622 0xb9c3cb44ef858a)) (q (w 0x122416284ef01b2 0x1f1c2ca87bb090e 0x287e09989a289df 0x16543dd84ef08b6) (w 0x1f1a277c7c7090e 0x1c72400c3ff1002 0x1e1c099815b11d2 0x53c29383b908c2))) (q (q (w 0x175424481bb1002 0x16543dd852f0d52 0xc443e384ef090e 0xb3a510c309061a) (w 0xe544e489b70b12 0x10c38e87c31336 0x11a4232814d1216 0xfcc17382e108da)) (q (w 0x11842938797077a 0x6ec51080cd116a 0x17542fc876d0912 0x14bc34e87f70d52) (w 0x13bc24385950f76 0xc2418683110f8e 0x79c1b189fc829b 0x79e3c381810dfe))))))) (q (q (q (q (q (q (w 0x266c167c2ad115d 0xc240f784630e3a 0x16543dd8311061a 0x8ac146856285cf) (w 0xa9c22385250e6e 0x1940ab82e9021e 0x7b407e871d08f2 0xb9c3e183650dba)) (q (w 0x1e1c50e81e70f4a 0x6ec0a682c505e2 0x16642ea8489090a 0x14bc35388a30d52) (w 0x5363e384ef13f2 0x3f405f806113ad 0xc44186830901c2 0x8ae0328a1083cf))) (q (q (w 0x275c3c383651439 0xc3418481ed08da 0xa362ca87bb0622 0x11ec1e983d71431) (w 0xd8e45e82e78eda 0x22ac27384e30676 0x204429187cb091e 0x20441b143958fd6)) (q (w 0x216401143638fd6 0x15d42b080cd079e 0xc4418683090916 0xcec1b143bd890a) (w 0x138c273836388be 0xe541de87cb091e 0xc3418483111336 0x14c434f86a50d26)))) (q (q (q (w 0x1cdc10980a5072b 0x266c170810f0226 0xef618683090622 0x1e5a178c2f108c1) (w 0xb1416b839f075e 0x27fc1e784610eba 0x29410981310e1e 0x4cc4198737072a)) (q (w 0x11944cd83bd1182 0x122424381bb05c2 0x1f0c14482850506 0x1f7440886a90b32) (w 0x14c434e86450d3e 0xc443e385950f76 0x21c38e8309061a 0x13b40be817903ea))) (q (q (w 0xd415f4179829a 0x1494109844703eb 0xa2624484850612 0xa0c1448a150e6d) (w 0x13b423c85b3050a 0x1e1c0328157021e 0x14c435485d502f2 0x1c740dd87c7029a)) (q (w 0x3341f989ae82f3 0x1f2c29385750f2e 0x266c16289b508c2 0x56c14689d70f0e) (w 0x5e40f6846d08ce 0x14c435388a30cb6 0x122424384ed0f86 0xc3418887c7029a))))) (q (q (q (q (w 0x56e2ca87bb0612 0x145410a888d0e6d 0x115c09981590a12 0xd9450e82c508b6) (w 0x7b40f789d70f86 0xa141418489090e 0x228c35485f902b6 0x1eec0a685310d4e)) (q (w 0xc3418887c70b2a 0x280c39b41598612 0x112428482150882 0x55c099810f08b2) (w 0x56438e806502aa 0x6ec29886a90baa 0xa0c2448485090e 0xc443e3814d050a))) (q (q (w 0x16543dd8309061a 0x123c271414d82b6 0x364432879682b3 0x12240ad814d0f0e) (w 0x247c2ca87bb090e 0x1c0c3c3414d8f8e 0x110439f843e82b7 0x102439483a282f3)) (q (w 0xa0e3b6847b07ea 0x1f1a142c0e51055 0x6ec41542899056 0xc4649787c6851b) (w 0x1aa434e85f90ce5 0xe7e10483a8872b 0x10d21d7c0210235 0x176a1dec18d0322)))) (q (q (q (w 0xf4c2a744498b7e 0x4e410f446d8a72 0x6ec44786a889db 0x1f1c298814d0e9e) (w 0x13be0328156829b 0x1d9228ac2610525 0x23241724595815a 0xbc09846738866)) (q (w 0x124c248883a805f 0x153c40d88a88dff 0x1cfe15683a68e1f 0x142c1e780ad139d) (w 0x3dc28a475d84d2 0x53418683090716 0x17c07880be9037 0x25b2078c3870dba))) (q (q (w 0x1f1c29786a71146 0x11ac38e878706a2 0x11a427a84630f62 0x1214243814d09e2) (w 0x79c28a48598f86 0x3c438e41e7829a 0x8a440d40f188ea 0x1d76242875c8a2b)) (q (w 0x1cdc3ae87e90f95 0x204423887b10a2a 0x1e1c34e87f70d3e 0x14a435485b301e2) (w 0x13d427887a50f8e 0x14560a68485090e 0x942f1894b0009 0xb2c0c3899103ae)))))) (q (q (q (q (q (w 0x22940aa815305da 0x145438e813900ca 0x3c43c3838b010e 0xd443b6830d0612) (w 0x16cc2fc87bb09ea 0x1a7433886a90baa 0x13c429486a71146 0x1d3c2428487029a)) (q (w 0x3c63e387a50f86 0x121c27a82f309e1 0x79a0ebc14d090a 0x14bc35485b30452) (w 0x13d41c287870f8e 0x79e2428487029a 0x14940a9810f088d 0x79c38e84770272))) (q (q (w 0x1aa42ea87bb0912 0x1a9c45182ed054e 0x1841a887c70a5e 0x1e1c27883890dba) (w 0x121424384f5070a 0x208c38e41e7829a 0x1cdc15687b108e2 0x17e445182ed03ce)) (q (w 0x13c429786a90d4e 0x1843e387bb06a2 0xe143c383890dba 0x534242848709ea) (w 0x1f0c3a7885901e2 0x10dc4be843281e3 0x15cc4dd87ca83cf 0x1f0c3e385770f4a)))) (q (q (q (w 0x14560fd820a85e7 0x3c607882f30e9d 0xbce2a4827512fd 0x3bc05f475d81e2) (w 0x1b7440dc0610fd3 0x121424384f30712 0x222c3bc4823829a 0x2744415894b098e)) (q (w 0x1f742fc876d08f6 0x18344d8869f0fd6 0x21663e3852d0d52 0x16cc05f805b00a6) (w 0x21963e3852d0d52 0x170408d488b81ca 0x22f61e9831c911f 0x222c3d848c1855a))) (q (q (w 0x208c23584710f76 0x1e9429686a90b66 0x19e2411c7c70f86 0x267c3e3488b8b1a) (w 0x2326072871d00ca 0x242e08881c302ad 0x14b435480650cb1 0x247e4c0836c8cb3)) (q (w 0x3c43ae88231191 0x13cc1c285788ebb 0x534242848708ea 0x15e63c3854904ea) (w 0x2162411c113110d 0x16cc05f805100b2 0x1c743e3852b0d52 0x29c05e48598f76))))) (q (q (q (q (w 0x1ec40728858910f 0xe14279846f08d2 0x1e1c2bc82f30f4a 0x53424284870eba) (w 0x1b72179c0f10f86 0x3cc07787a50712 0x75e0eb8786870b 0x14c435485b311c2)) (q (w 0x121c27a83850f8e 0x21922bcc14d090a 0x1eec23a8787070a 0x1c7423887b108d6) (w 0x53427884f50af2 0xbcc3e18485090e 0x2b405d42f381e2 0x8c39b86a90b66))) (q (q (w 0x13cc23788010af3 0x1c740a68485090e 0x3c4298878701e6 0xbcc3e585710f4a) (w 0xdaa3aec7c70f86 0x304020801f064a 0x17c048809302aa 0x1b741e183f50396)) (q (w 0xd441c38419082e 0x17542d2865b0eba 0x14c435486a70b66 0x3cc38e876d08f6) (w 0x1f2c2b887a501e2 0x1e1c3e387c305e6 0x15c43d280f30cb2 0x1f2c3e380f10f86)))) (q (q (q (w 0xa2200fc71d05e6 0x1c741c486dd0396 0x7c27a80f1070a 0x1f0c0a68485090e) (w 0x1ec44b681d68083 0x196c20c83cf0ab2 0x1e9429886a71146 0x13d41a883850082)) (q (w 0x121c245871d003e 0x3c43e1814d090a 0x7e17987cb0f8e 0x11ec020c36b0175) (w 0xf541fa83c30eda 0x1b744ce8057009e 0xd441c389a5082e 0x121c3c3847509e6))) (q (q (w 0x1aa42d9814d090a 0x1f1c29886a70cb6 0xab405383a6809f 0x160c3b6847b0e52) (w 0x168405f805b00a6 0x106202bc76d08f6 0x2461ad82ab05f2 0x10543fb83c50ad1)) (q (w 0x16c02980408127 0x15c0498041817e 0x11ec21289410122 0x1aa42d980f30eda) (w 0x19c434f87dd1022 0x14c4353865b0d3a 0x148401b40578f8e 0x178a01bc7b108e2)))))))) (q (q (q (q (q (q (q (w 0x75402d8053000a 0x22b40c482eb0123 0x9f413d894b058a 0xd441c5881d010e) (w 0x15c3dd846b09e6 0x228c02782e1006e 0x1a9c30685f90fee 0x121c29886a90d3a)) (q (w 0x1db4242830d0612 0x1e940798149029a 0x1f1c3e187cb0ae2 0x1b74030896a806f) (w 0x1e92027c3510712 0x1a9c451804f00ae 0x1e1c3dd87b10a5e 0x13d423a846b08e2))) (q (q (w 0xbcc00f803709e2 0x121424387c301e2 0x251200fc7c7029a 0x9bc4ee4037815a) (w 0x13e242848b0a46 0x1c740e682850f8d 0x13644e84057803e 0x15d413489f68127)) (q (w 0x1af434e40f18f8e 0x15c3a780f10f96 0x1f1c38e85310f4a 0x17c05c83628397) (w 0x1f1c298869f00ca 0xa2607182e683af 0xb8423c89e70775 0x75c0aa81330512)))) (q (q (q (w 0x121c27184e70ee6 0x1f742ea84d70912 0x27d421586a50d26 0x14dc3f5848f0a9e) (w 0x15c3a780f10f96 0x1e9429886a90d3e 0x75e3e3871d003e 0x1e1c47f83b90f2d)) (q (w 0x1a743fb87a512da 0x3c43e586a71146 0x1f1c3d285310e9e 0xaae26e89d08513) (w 0x3c43e581d70512 0x7c3d280570e9e 0x1eea0ebc7c70e3a 0x1f7424781d70296))) (q (q (w 0x1a94349869d0ce2 0x15c3a780f10f96 0x7c3d285310d3e 0x1e1a0a5c7c70e3a) (w 0x17c17341d78456 0x20ec0c6815700ca 0xc643b6847b07a6 0x3c448787ca80bf)) (q (w 0xa2605c81568457 0x1e5c153810f104a 0x119406c843f0882 0x1f1c2448485090e) (w 0x1aa42ea81d701b3 0x157a0ebc7c70a62 0x2b41e3883b0486 0x13040eb85250e6e))))) (q (q (q (q (w 0x139424b84950986 0x16643b6847b09ce 0x1a4c34f88110d52 0x1f1c00f85310d4a) (w 0x14dc049855085cf 0x1e943a780f10f96 0x7c298869f0fd6 0x19405e40938f8e)) (q (w 0x149406c878705e7 0x109c2838737073a 0x17c2ec822f0486 0x130c26c854f0786) (w 0x11ec478809313a2 0x1fac2ea85b30eda 0x1eec17383390a6e 0x1d3c07887cb0f62))) (q (q (w 0x14c4354869f1022 0x72c00f87c70f4a 0x28340a5871d00ae 0x3c43e5869d0fee) (w 0x1e9429880570e9e 0x17e38e801f0f8e 0x2742049c90f0f8d 0x14dc2a881cb89b6)) (q (w 0x1f1c298869f0fd6 0x8be117822085cf 0x136c2a783c31076 0x1db423d82e713a2) (w 0x71404985370bf2 0x1d3c07887cb037e 0x1a7c3f587a50d52 0xb9e00f87c70a62)))) (q (q (q (w 0x1e5c452852702b5 0x56e24383fd067e 0x1254184c3db0a9d 0x24c0ad82e7061b) (w 0x14dc35388a30fd6 0x1a7c3a780f10f96 0x1ec43e387a50a62 0x1fdc50687bb003e)) (q (w 0x1d3c07887cb0d3a 0x1f1c3d2853100ae 0x7c38e805f0296 0x3c43e5805f0556) (w 0x1f1c3d280570e9e 0x1f1a02fc71d003e 0x3fc315414b8456 0x1db423d83fb02b7))) (q (q (w 0x1f1c29886a90b66 0x8ae3d2874f0296 0xce4155c4c109c9 0xb9c186822a85cf) (w 0x1a9434987eb0296 0x1d3c07887cb0a6e 0x1f1c3d285310d3e 0x1c7402b805f003e)) (q (w 0x3c40e587ca8297 0x72e00f87c70e9e 0x153c1e183db02b5 0x11ec04981cb13ea) (w 0x14dc3f585b30eda 0x1aa434f80f10f96 0x1d3c00f87c70a62 0x19417640f18f4a)))))) (q (q (q (q (q (w 0x17c078814a8397 0x1cda02bc71d00ae 0x157c39b405f809e 0xf442b0883b0a46) (w 0x130c26c8411079e 0x1db4242847b0916 0x3c600f84910926 0xe8c1d284310511)) (q (w 0x13942b2840f09fa 0x52c26080f08297 0x204435485990baa 0x196c34e87f70d3e) (w 0x14c435286930d4e 0x1d3c13487c7003e 0x157c41d40f18622 0x139401184c30e6e))) (q (q (w 0x10341f783f507e6 0x10ac249849101e2 0x1aa42cc876d08f6 0x7c29886a50d26) (w 0x2ac30940f18f8e 0x13f429e83a3074a 0xd7c1ac84d90aca 0x1db423d841106c2)) (q (w 0x12ec3dd422b803e 0x103427281d783ae 0x14842b083cf0456 0x122c13480f10f62) (w 0x1fdc34f8811090a 0x1a4c353865b0d3a 0x1f1c00f85310d4a 0x56a078c3110e9e)))) (q (q (q (w 0x1db423d841706b2 0x196c1f886a90b66 0x12443e385310d4e 0x208c39b4289803e) (w 0x10ac14483f30046 0x1f1c29886a90b32 0xf3c1348560861b 0xc96242848b082a)) (q (w 0xd8e24582691069 0xa0c0ab803d02a1 0xd7c4758613031e 0xc941fa836306c2) (w 0x264c18687b10a42 0x1db423d80f107e2 0x204435485d50b66 0x1a4c353865b0d3e))) (q (q (w 0x1f2c00f85310d4a 0x3c6188874f0f8e 0x52c26184d912c9 0x1aa42ea876d08f6) (w 0x1a743fb869f1022 0x1a9434986a70cb6 0x6443e3801f0a62 0x2b4504414b81e2)) (q (w 0x102c1f980230e6e 0x10ac3e385310296 0xa241f985788297 0x1f1c298842b0296) (w 0x13940eb88348297 0xfbc1fa88eb06be 0x14842b083cf0456 0x8f40c8814b0f62))))) (q (q (q (q (w 0x1db4242848b01e2 0x1a743fb869f1022 0x1a9434986a70cb6 0x1f1c3e5801f0a62) (w 0x52e073805681e3 0xfbc1fa87cf1075 0x105a0abc76d08f6 0x14c4353865b0296)) (q (w 0x55a0a5c7c700ae 0x14c434e87f70922 0x160a0abc7c7003e 0x8ae2ed81d7826e) (w 0x102c141c8cf0745 0xa2419189a48513 0xfd40ab89e50642 0x136c26f814b07de))) (q (q (w 0x1db407881bf038a 0x1a743fb869f1022 0x15c29886a50d26 0x3c63e3801f0e3a) (w 0x1a5439b87d70045 0x3620a5c7c70856 0x17540a587b10a42 0x14c434e86450d52)) (q (w 0x56a06cc7cb0f8e 0x11ec06c815787e2 0x196c35485b30eda 0x130448087bb0d4e) (w 0xd843c3835f09c6 0x14c4352869309ce 0x1cda06cc01f0f8e 0x1c0c3d880230d2a)))) (q (q (q (w 0x3641f987970a4e 0x139c3dd83610f0e 0x1a9434984871202 0x3663e3801f0a62) (w 0x159429e853f1075 0x11ec1af835909ba 0x14842b0415b8eda 0x52c1e787b104d2)) (q (w 0x1214245815b0822 0x196c34e87f70c8a 0x1f2c3e385310d4e 0x7343a781c5037e) (w 0x3c41fc801f01b2 0x24a06cc71d00ae 0x15e02b80d907f2 0x24e29c83c30a9d))) (q (q (w 0x36629d82430aa1 0x15a2078c4c30bb5 0x14b434e87f7137a 0x160a0adc7c70297) (w 0x149422342898036 0x9e2091c7b10246 0x17a186c2490392 0x19341ee405f815a)) (q (w 0xc9618f83118bae 0xc7c2738277006d 0x1a9434983190646 0x7042ee42778a52) (w 0x130417387cf0392 0xf7432586290b26 0x7c3b6847b04ee 0x1a94349869d0fee))))))) (q (q (q (q (q (q (w 0x14a434f8811078e 0x1cdc3e3805f02b6 0x25543d287cb009e 0x204435485f900be) (w 0x1e943e585290d3e 0x27e4147404f8f8e 0x13c3a7857504d2 0x1e943e5814d01c2)) (q (w 0x14a435485b30176 0x1f1c3d287cb00be 0x17e1ea8418809f 0x13c13bc3f902b5) (w 0x123c1538122809f 0x5f41e18093063a 0x15c24484850302 0x48e00f804f02b6))) (q (q (w 0x5f413082730515 0x15c114814d0302 0x53619f82e480af 0x3943a780e100ad) (w 0x136c184883a82b7 0x11ec091882b0382 0x7c3e386230eda 0x26c42b384c1009e)) (q (w 0x7e0278537003e 0x13e3d280fb00ad 0x1d3a02bc3390299 0x1fac3fb801f009e) (w 0x1a7c34e860d1022 0x56c3e3852b0d52 0x7e448987c6803f 0x7e13b801f0e6e)))) (q (q (q (w 0x13e2ba83e90795 0x1142091c38909e9 0x12ec476814d89f6 0x5f619d883a82b7) (w 0x6062c685fb049d 0x203a127c1a51075 0x14842204277855a 0xb9e05785828517)) (q (w 0x2432184c0ef0d65 0xe8a1afc57104de 0x16da17cc2b305f2 0x20621b1c57107d2) (w 0x219a1b5c33f0682 0x12742a843858a72 0x14602880bc870f 0x15421c5c5710ead))) (q (q (w 0x26b40aa43cb8a76 0x9241c343d182a6 0xf7612083ca870f 0xff613185750525) (w 0x102e24184810d2d 0x103619b834109c1 0x109a207c4c30ad9 0x6fc2ed44198bb2)) (q (w 0xf4c3154427838a 0x90c28a447b87b6 0x121627f854e8903 0x10fa243c517087d) (w 0x60a244c42908c6 0x7c2f54183803e 0x97600f825c8917 0x8ea135c01f04d5))))) (q (q (q (q (w 0x7c12b423b803e 0x3600f800c84af 0x1da210ec01f0439 0x7c00944df803e) (w 0x5e00f80168027 0xb6228ac01f0d61 0x7c0f142d9803e 0xcf600f833c83c7)) (q (w 0x95217dc01f05f5 0x34343401f803e 0x157e0e684e684ab 0x198a2bcc58d1171) (w 0x169600680170026 0x16de13080fb105d 0x95229dc53b0af1 0x18b212ac0170026))) (q (q (w 0x40a2ebc00d002e 0x78c26f82530a86 0xff441781d90326 0x1772081c52304c6) (w 0x139a0c9c23f048a 0x109421b41e386d2 0x94e12086aa848b 0xe8a1fec48f0875)) (q (w 0x4c2eb45eb88f6 0x40e2ba81028baf 0x40a2dbc5770b6d 0x13c2081c523101a) (w 0x1ce439887fd08e2 0x35615780d48bf7 0x1622309c5cb0281 0xc92314c0a70156)))) (q (q (q (w 0x130c2b34645852e 0x159c0d382788c97 0x15c41ba8420834f 0x196626184e28c9b) (w 0x11c42528521090d 0x63408f44878ab2 0xc6618c82e48d2b 0x11621a6c34d08b1)) (q (w 0xf8434d46b1899e 0xddc1c0869a8d67 0x184e309860e8d7b 0x110236ec5710ab1) (w 0x60a38ec4a508e2 0x124c21d47378962 0x1d5e14386588e9f 0x22423aec18709c5))) (q (q (w 0xd62228441006a 0x14fc0fe89b90f9d 0x12fc09e84508ed3 0x1e1e24a8a1a8edb) (w 0x27a231fc63f0745 0x9a4392479789f6 0x1ec60d585668f4b 0x1aca3ddc37700f9)) (q (w 0xab431f46b387ce 0x1f0e03086ce8c7f 0x1f1e07080f9017e 0x1f2e1ef83e504a9) (w 0x2f23ebc1c10cb1 0x23f448e47fd80a6 0xf6c1e9883a9003 0x10be21783a6901f)))))) (q (q (q (q (w 0x1f9a40ec88b093d 0xbe4188482381ca 0x3d40e8827c85f3 0x20961ae830083a3) (w 0xd9c07a881703a1 0xe9c19283a481eb 0xf7c1f2869a83a3 0xd9e1f48420864b)) (q (w 0x1dba1efc35d0621 0x876131821d083a 0xba06ac29701a9 0x231c2858543033a) (w 0xa5e49488c4805f 0xbd21f2c4cd08b5 0x13043cb42f58586 0x25cc2b685690986))) (q (q (w 0xbec1b884f8883b 0x10fc2a085150572 0x14844ca42fb8882 0x20428b82fa8f2f) (w 0xbee25285210b72 0x56e33887f702b5 0xbea40bc34d08b9 0x4c31842fb88de)) (q (w 0x158a417c017001a 0x145234ac8330d2a 0xb541f248338102 0xf96256818285ab) (w 0x20861ff88210449 0x20d62a083e30ac1 0x271a42cc5410bad 0x150c39b486588c6)))) (q (q (q (w 0x1cde12e855d0a16 0x149c381489187d2 0xb5623482d48e07 0x1c721afc52306bd) (w 0xa6c394471d8a42 0x40e11481028537 0x1cda075c3f901d5 0x148444847298a42)) (q (w 0x1e1e23e87868e6f 0x264237fc47d0dfd 0x15d410e4891827a 0x22e64c689e8843b) (w 0x20f215bc29b056d 0x40a462c52304de 0x10f4285410384c6 0x142c2a183e49193))) (w 0x30212ec25d0aba 0x1f2c0ef00c2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1769950938648330244),(6,119860593524869),(7,8302025731202339782804),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,77379554359465331444269218),(17,1026920227353051177),(19,549490835948273696),(20,846777897163235461),(21,846777897162416149),(23,42540427936261848416067296963075571860),(25,178283314408939000453610389508),(26,73753035317191153793925269),(27,66525017374773),(32,693278461854797997441634811936),(37,9076870068535266394247),(39,139104060448961),(40,153934379515911),(43,1477232909882040388),(47,1585320400517701664),(49,4169450589554852831249),(51,13577312605487772540976),(54,1085487370991116408),(56,905298849701363728),(57,69291445154249957856571430430310465541),(61,1049465172316979241),(64,9445872508951535780027),(66,35736879530001),(68,9335137994716412084412),(72,18610672720312785016853357643666948105),(73,1711436585126060123),(76,7674638250120938897544),(78,15827675737901775355923),(79,51680402210842),(80,991285),(81,68727597834343),(97,8188272734),(100,8389599319),(102,1008926177124515936),(103,1603336999258365988),(105,923346238124064922),(106,32039854985041848588976134),(108,1711436585125765173),(109,21475369020),(110,3383390),(117,193521630584849),(120,14610330274165867102252),(122,508960090515578897),(127,1788082988123496480),(128,1842008535035191302),(129,9335065917328211648672),(130,13577312604388126752847),(140,11363649242107861958661),(141,10773132750418941878276),(142,10773348927599370633253),(143,10773348923201055662084),(144,10773348927599370608644),(145,77380144857966263972266129),(151,810742502202318980),(152,1026915284316102788),(160,10847144907794660253702),(162,74357498236005667501834374),(163,126455515504774),(165,991326),(166,1612356293946564646),(167,981902380337037398),(171,7140101458947501041643905551245344),(172,13577366650333441073200),(173,1860048775423967270),(184,1769972931565568044),(188,604186074354943536044875022504),(190,2251609936497483573855380341899308),(191,73752887558569537844977832),(192,37480611406061045989883948),(193,102266259734690),(201,14905446628856040955950),(205,3088695),(211,7748786737422262079492633850814524),(229,1477224663142137897),(232,6896326306411387118469117458792468),(235,14647012054643396198404),(241,61151302975540050532589292873689989136),(243,881501563282706316697627066372),(250,112163609419925),(263,30528992813381748808515604),(265,846777897163456660),(268,8449437547607555735699),(270,626466576952024582026513678498),(277,2150098843603384418182525842767876),(279,20804247611),(280,7674714826158011170952),(281,544975691784421384),(283,8120582182),(284,9076897086833086128283),(285,869298644079460514),(290,1603338098971279396),(295,2150158270771006118241827769647143),(297,563016478237351968),(298,981897982156111924),(299,1139516821281816738),(302,77380587606848379209236642),(303,77380144655275690485457056),(306,9003056068993060806820),(309,103915996954786),(310,9445872508950931742893),(312,13134536697924198768681),(315,1603336998251733028),(319,1441187618913361937),(321,1720561982014980164),(322,8120705072),(323,210014908588079),(324,14647012043646870560774),(325,9335115478367811158180),(326,97314899763232),(330,80273342496835),(331,621519652608819464237596442765),(333,3911083585281550499844),(334,218259904036963),(335,887298196832829572),(336,896305396087570564),(337,950348591616016516),(338,124804368744580),(341,1657386790648668208),(347,462804790350093479192495440965841130143748),(349,77380144799411771899822240),(351,112163609419908),(352,125357748953220),(353,125358017388676),(358,12027664488512367419431),(359,1477236208014245929),(360,12027736550504854511622),(362,1085494517682479270),(364,65894390187793823386845316),(367,589329584920792349826102902918),(369,12544200346373626339399),(371,14647012061239258005510),(376,74357719605944501929582758),(377,153936527171604),(378,574473094674898860917516206212),(380,3969995449962647515681361309492583741323329602),(381,633901773564567404400195633314),(382,53332622934081),(383,1603336998922854436),(384,15053020595190753755202),(386,923326993851793540),(387,138554573168781),(388,66528037314577),(389,932334193106534532),(390,1441220607819128877),(391,986377388634980484),(392,307041169819187842248950251586),(393,119860593524899),(395,12101519016052702380037),(396,12101482989454908506180),(398,186923151482948),(402,1139534415615606904),(414,76473561164703735578198178),(418,35738154844192),(422,609139043437913678974176051366),(431,1139548160853287093),(433,9335137992514435580052),(435,9445872500154973159584),(437,210015110160455),(445,24092491814),(449,8892253978219376681096),(450,563016480049553468),(451,14020088513049668362285),(453,1139543212245655733),(458,25300811814),(463,12544200338675702603813),(470,22951944274),(471,10773132750418941878293),(472,9335178524913699397813),(478,1603336999258267693),(483,186923352809492),(485,1711436585125773371),(488,732948758531360015135107252228),(494,1711436585125814331),(495,20605326109423714648438051064443904066),(498,1261048032200392721),(504,193520556793888),(507,1585320400517718048),(510,13134644792563807584292),(517,227056332455986),(518,1657386792527716423),(519,210014304976943),(521,56627600556040),(524,262474119626695511910847709250),(525,74357239909522245437104278),(526,7748761916058974861475724229361700),(531,14610330271413866733609),(535,12544240888116188323860),(545,1062977070777794724),(548,1319612968828518444),(557,1071984270166769830),(559,229254953050189),(566,208915598770267),(573,14610384314611744227394),(576,1387177408666705956),(578,1711436585126035507),(579,77380587593330983257538729),(580,9003096605238333579460),(581,633901471333153050184327233708),(591,13429734148748914294828),(592,13429788193594314162220),(593,13429788191944442740780),(601,1080994217999302828),(602,1135039063399170220),(603,1135037413527748780),(613,13503521126143398363182),(617,33551491928950896100589612),(618,596758434119235748101247860910),(623,633901773675207329297907171490),(628,4612235516959917572128),(630,170431214927913),(631,1333105625097642020),(643,1878068121400131634),(645,1153060608667254972),(650,1085473625552068770),(665,1711436585461653564),(669,309522188201296226113074610220),(674,74357940935341591244529842),(675,138555311210682),(682,1711436585126035516),(684,9445872513900143747292),(687,13577312604387119996969),(689,20670021685),(693,14942340134597927993410),(700,32038895677780574549164076),(702,1751936540138848260),(703,3481897),(704,1477242805083996177),(705,1787965337157812228),(706,4612235508163488948244),(707,1823994134176776196),(708,1842008532686258180),(709,1603340847750471748),(710,1751958533056086060),(711,563000535318757408),(712,1697907640610619412),(713,14352044320389790793794),(714,229252738285621),(715,563000534983155732),(716,3547445),(717,2433062),(718,9445602264933595480209),(719,3350797),(720,14610298741271156064322),(721,186923487027268),(722,1035947774888738918),(723,14499618272979467206722),(726,3449113),(728,3514649),(729,3547417),(730,3350811),(731,1085491218207908009),(732,9445872513900143747260),(733,3547423),(735,3252517),(737,3350821),(739,3252519),(740,252559716987521837668862312452),(741,3350823),(744,3449129),(745,2433305),(746,3547433),(747,981897982156013608),(748,14942340130748496445506),(749,1783483730447679532),(750,1819512527466643500),(751,1842030525603495980),(755,3416373),(756,9445602263833211363488),(757,980551274420851866273057374274),(758,22884556836),(759,2550398984),(761,3449143),(764,3547447),(765,5192886172401683367290121199845428),(768,80273342496875),(774,3547457),(775,15053020599040051101762),(776,73753367372096930460377261),(777,17614339990118185811017837992636375046),(779,3252551),(783,77378373754333815083688096),(784,3481929),(785,14020088513050473668653),(787,139104395829441),(788,224854557237254),(789,14610298737421724516418),(790,756685010740740136),(791,1026900988382969956),(792,900800198816596040),(797,1878069770264805436),(798,1477236208014245896),(799,3984951637365872017481),(800,29319919473868721810046984),(802,37480611550193828399530053),(803,8389378135),(804,3514711),(805,210014909112367),(806,76473450434700800018735264),(807,864771401797632064),(808,1134987379439861884),(812,1657386792527462447),(813,3514721),(814,1080944183911415920),(816,963850593599782998),(817,1035908187637710950),(819,1878060425020145732),(820,3449189),(821,3481957),(822,2924825),(824,3383655),(825,32644723813294625893433412),(826,3449191),(827,360328106927718408),(829,1008886589873487968),(833,13540387581146570522690),(834,2271904729128194831414527776571396),(835,810728206269186100),(837,15053047628335000698926),(840,4464621031974131597329),(841,3481969),(842,11364509455475414466564),(843,1860053722890649650),(844,107605761594952351419375652),(845,119860593524856),(848,72846082459336082153635976),(849,9076870068535266418886),(853,66524816048160),(854,1080990366486618164),(856,74357830281905344559308966),(857,123709890871416),(860,35738154696724),(861,209461327659056),(862,1013429776952729720),(863,1720513061868585126),(869,2539699),(872,131957302001805),(873,12987016787981905764417),(878,9335178533710396661980),(879,15053034108739421585474),(881,108312969494662),(885,1135039063399170237),(887,9002857885867424759941),(891,8389402656),(895,279807395833728110513388732462),(897,1071983720276877513),(903,37783433354955438108065865),(910,9335137994716478775460),(916,9445872502353861918882),(923,9445872502354197463202),(927,1531279404146696212),(928,12101573072442572177416),(934,981897982156210240),(935,13134590742768994590756),(939,14094969864054763257903),(940,414368551261077512),(942,13577312605488510509093),(944,126037453499358650271760452),(946,1878038432035807252),(948,60479716868155),(949,4612231016111485501508),(950,1612350795918622767),(951,633901773084911518939671339176),(952,1139543212715376833),(953,14021128846212858519629),(955,80273342496888),(956,262463237744553761983627837444),(957,1612350795918647337),(963,309519165997544756919495245870),(971,9335137996365948010660),(978,1139514621653680180),(984,210014908571687),(989,68009789024702986265403524),(993,810727102663262217),(995,10331190090160358891572),(996,210014908981327),(997,9335065932723052249140),(999,25636487227),(1001,846777897163497605),(1002,25636610142),(1003,1657386792527601711),(1004,14021056788619290443844),(1005,25636356179),(1006,3416421),(1007,1612459098283761702),(1008,1612459097813729318),(1009,3383607),(1010,2547993),(1011,434208),(1012,153935990104072),(1013,3416445),(1014,210014909112423),(1015,25638125662),(1016,1878069770600349756),(1017,27716730967),(1018,2539573),(1019,3383679),(1020,87),(1021,4612194981816908349520),(1022,153936526999559),(1023,134702322122872),(1024,549499634591768614),(1025,3448953),(1026,2891897),(1027,208919893876828),(1028,2271904730338006202848682145497134),(1029,29319919442340773223342088),(1030,1098981675520925859),(1031,309517049787010571166598676524),(1032,3416405),(1033,3579091739247663906836),(1034,74357498236005668642955430),(1035,74357793388417197140197542),(1036,210015110414430),(1037,153936527368209),(1038,277331515939669825596911108140),(1039,2531449),(1040,712742),(1041,532533),(1042,1010193228122389529720215117890),(1043,25636610158),(1044,76473450434700800018350225),(1045,66524815949856),(1046,14462706768234515324934),(1047,981897982156275784),(1048,27716370470),(1049,633901773564567400001813487778),(1050,1139544861982810300),(1051,9445872508951536042172),(1052,4464621025928227135520),(1053,262470492037476332793191841836),(1054,1098981675520925843),(1055,991319),(1056,9445872513898734166197),(1057,13134644792563942072388),(1058,1153060609606779061),(1059,25636380763),(1060,15385147569556373119044),(1061,210014305050718),(1062,66522601127944),(1063,1153060609002676412),(1064,3726683700737352171540),(1065,1153060607593250925),(1066,3449209),(1067,123314603042287727034376258),(1068,9335183018066892357672),(1069,25636356187),(1070,25636356147),(1071,186921540542484),(1072,8120705084),(1073,72846562326919316090921136),(1074,9003096605238333579428),(1075,563017031751532604),(1076,77380144655277889709932689),(1077,208915598770236),(1078,208923115102268),(1079,25301065825),(1080,25637412986),(1081,1477288985042165830),(1082,175928370536496),(1083,3449161),(1084,21475369008),(1085,3137847),(1086,67076517937190),(1087,42041825443638678169279933591151755396),(1088,12101555048698482335814),(1089,95668719894569),(1090,1139542110049312935),(1091,18790637576),(1092,9261364533069014925476),(1093,1643872141999194156),(1094,20804182054),(1095,14905203422929881440260),(1096,1612459097813557295),(1097,109413085282471),(1098,25637642334),(1099,208915598770268),(1100,76473634987712128990462130),(1101,8120434708),(1102,1585329197751574560),(1103,9335151479123860553876),(1104,4949482416688577839821780371325020),(1105,3514697),(1106,1477224663142154281),(1107,175929444278313),(1108,1531279404817858633),(1109,229256563826765),(1110,210027525054511),(1111,1477220814650114089),(1112,1026930678283411508),(1113,14020088513049064480837),(1114,2539687),(1115,186926976696388),(1116,59152937974807478921969944492704645156),(1117,1711498158918287452),(1118,186925366075460),(1119,114861087508179586625601596),(1120,1531292599561445449),(1121,1477236208484032582),(1122,139100570427539),(1123,77380587498732848476881044),(1124,77380587557302186238509221),(1125,544979540276461636),(1126,169328347856932),(1128,968389929234120836),(1129,794677),(1130,23623114832),(1131,92368641007625),(1132,15053002578593220976646),(1133,35737349390356),(1134,1318965),(1135,21542207496),(1137,14020088513050473963612),(1138,157236471537678),(1139,991329),(1140,1333105625097642022),(1141,307042076661112988414421516332),(1143,8302025731202809495692),(1144,1711554783766782029),(1145,109960826789897),(1146,9003074083391569952837),(1147,4362387464),(1148,207265324654630),(1149,7416248718502241697832),(1152,1657386792527913008),(1153,77379554490089513994952849),(1154,14020088513050473963580),(1155,68727597662268),(1156,1022420481855627428),(1157,10920927390935567114248),(1159,8389599326),(1160,1139548159779283125),(1162,8781690634858913120422),(1163,544994935318528068),(1164,8892371100950437871782),(1165,1031425481885761669),(1167,2271892347914856037619194541916176),(1168,63478101351935289216685842487411720272),(1169,9445872497403912102053),(1170,8855337954475728314409),(1171,1135032463845720133),(1173,13134545706772720951337),(1174,37480611392548597437677612),(1176,1711436584052072507),(1177,2271899778577775274351287710793772),(1178,15089670863666976956420),(1179,72544293960510362747142292),(1180,633901773527669423098173849748),(1181,18790744083),(1182,14646949005897947717636),(1183,812187196989031197201966637124),(1184,108211847827261846859669536),(1185,2891870),(1187,6510305312),(1188,186926976614468),(1189,2539539),(1190,9445746397716005126337),(1191,17614096554156082120664081284723015724),(1192,1080994217999442092),(1193,2539603),(1195,6174277652),(1196,2271899778577775274351287710793789),(1197,229256563884124),(1198,9445872510600199241915),(1199,140754468692149),(1200,25636487265),(1201,51509735027119074660946957828498800644),(1203,1711436585461653596),(1204,210013029539887),(1206,1477236208484032553),(1207,153934379614215),(1208,1612345298024800335),(1209,25636356155),(1210,23623114844),(1211,8120967260),(1212,77380587498735597255950484),(1213,307042983687519092713074475052),(1217,2271892346101135253292025345753104),(1218,13429788193594314162225),(1219,1603340847884836932),(1220,170428396429350),(1221,91884819155575961547014160),(1222,195720251220004),(1223,20804149295),(1225,153934379614213),(1227,841831266974935051541877407748),(1228,186923755470853),(1229,1026940575633997924),(1231,8120434696),(1232,14020088513050138124341),(1233,991270),(1235,1878069772278186061),(1236,3088737),(1237,1333122117302255624),(1238,10773348927599706152964),(1240,1441220604597854240),(1241,15237560097920940130325),(1243,1333121018260430853),(1245,8389599329),(1246,1007737),(1247,14966300793),(1248,84633810230908260185309216),(1249,1603411766250586180),(1250,13208377720165357969481),(1253,10810269458237556883522),(1254,13135613063734913171476),(1256,8389599342),(1257,901327947572999531092253442116),(1258,2924665),(1260,169328817643540),(1261,18790817809),(1262,9335178535360133865660),(1263,9445818456959444689056),(1264,153938137980948),(1265,1657386790648406055),(1269,25636577390),(1270,18791014408),(1271,1585320401457225760),(1272,1697916439925325892),(1273,9445800424966601416864),(1274,1697924137312157775),(1277,9076870067985174806567),(1280,8121016361),(1282,945823066051963421149261938732),(1283,153932970205192),(1285,20804591657),(1286,210015110439015),(1287,1008926177124515935),(1289,1333122117772058632),(1290,18790916104),(1291,193520556802128),(1295,1368185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a2467c5170ac1 0x257c01748319062 0x35c3dd8420805f 0xfa401788448f77) (w 0xa5c4ee402f84de 0xfa4291893701ae 0xbe017857104de 0xa5e1778327057d)) (q (w 0x10a4432819902f1 0x9bc4ae818282f3 0x14342ae41998a46 0x77426f42ef8a2e) (w 0x19442641dd851e 0x6be0d7818289bf 0xd3628b834d0d7d 0x13da0fdc1fb0419))) (q (q (w 0x3e4414450d83e6 0x172602985c88d7f 0x1b4e29489a90da5 0x139c272849901e1) (w 0x3c6315842706ba 0x23d2213c5df0d15 0x118c0bc4499891a 0x23e42974179894a)) (q (w 0x1b84030878a8d17 0x5cc0bb82729053 0x145e28b85b882ef 0xdd4326834f09e9) (w 0x454158843691c3 0x98c11482148563 0x1de2476c1070216 0x29405e48f583fa)))) (q (q (q (w 0x9b6136819891f3 0x15620dec1bd04f9 0x14c434e87f7112a 0x23f60f08182912b) (w 0x56a3d2c26f0f49 0x2034373415b8272 0x16fc00e8120901b 0x4e450985db02a2)) (q (w 0x15cc38f4121897e 0x7b40b044bf8e16 0x23fe012843282c3 0x2402486c0e10d55) (w 0x16c18b49018392 0x9bc4918198862f 0x247619980969227 0x1d4a486c23d1219))) (q (q (w 0x16342f049238ae6 0x216c20e41d583aa 0x17861568848883b 0x2142424c0f90841) (w 0x44c156820f0a0a 0x216e26686a290a3 0x8aa494c5771299 0x12344d0422b826a)) (q (w 0xc86190849e925f 0x115a400c13d1001 0x187a449c4591126 0x20fc3a241b38366) (w 0x22c44e687308c3f 0x42c086851e926f 0x12b4133850a928b 0x25363fc879a84cf))))) (q (q (q (q (w 0x13a4aac83f0de5 0xab44c3495d891a 0x162a4b5c7dd12cb 0x1f7428583a7091a) (w 0x23cc388497d9022 0x1fe40a7497f91ae 0xfd4260856c9303 0x2fc00d80ba9323)) (q (w 0xf401f8452932b 0x66c4c74453817e 0x1de20cdc82b0a5a 0x265405f81fd007a) (w 0x16cc0cd8221044a 0x14b435485f91296 0x155429d854e8337 0x1ad44ea88be8a77))) (q (q (w 0x1a0425145559006 0x174c47444a38bbe 0x13fc49784428ba7 0x91c108820d021e) (w 0x1cac0e58708841b 0x140439f42119162 0x43422e480390a2 0x1bcc29382d70212)) (q (w 0x214641f872c88bb 0x2452497c3e10625 0x24ba48ac10d0212 0x12e44e8492f87ce) (w 0xc6618f8318931f 0x21aa4cec2d71229 0x2686294869f0fd6 0x26964b882c705c9)))) (q (q (q (w 0xc4a4d4c4af088d 0x129422349af872e 0x26d608681070a42 0x160a173c0a905cd) (w 0xb2c22a49b98596 0x41c1324455827e 0x110425a8265821a 0x1534082883a938f)) (q (w 0x1bf4376825307b2 0x1a4c1e180f30d56 0x21d40e081c90d4a 0x41629886a90c1a) (w 0x64c37385231381 0x1bb4083810b0bb2 0xfd41ea823d0dfa 0x21d40e081050e0e))) (q (q (w 0x1aa41e1860d0b66 0x1aac29888390da6 0x21fa082c0f306c2 0x5423082db135e) (w 0x43408480110016 0x41608287048327 0x271a129c5290eed 0xf66086810702ea)) (q (w 0x12bc1628873088d 0x1bec2938193122a 0x9a449084bb0972 0xf3c1eb87070a42) (w 0x228c32d86930822 0x1a7435386a50fee 0xd8408681070a5e 0x1fe433081050dd2)))))) (q (q (q (q (q (w 0x1b4e00880150016 0x12ec25c89150df5 0x113444648739242 0x5425c84610cc6) (w 0x43408480110016 0x9c40e9487f858a 0x22b40b884fb0bc6 0x124c04589730aca)) (q (w 0x1a1c43f84e100ce 0x9a443985090a46 0x230c3a08707058a 0x1ba437e82ad0bc2) (w 0x20e43fc8661020a 0x1a7c3ee86a90bf2 0x1a4c451869d0fee 0x196c20883cf0d4a))) (q (q (w 0x1b4c317852b0d4e 0xd84008800b002a 0x200a033c3f90e0a 0x12543ec408b815a) (w 0x1fdc4b041058552 0x12ec0b8c5290d3a 0x2b444f86e683a7 0x9c6083810b014a)) (q (w 0xb3622882cd089d 0x2b413885230dcd 0x267425c817084e3 0x20fc33081d30df6) (w 0x2c3bb80670de2 0x1172033c011002a 0x1a7a0b8c465107e 0x22a0e9c53112b6)))) (q (q (q (w 0x26a045c1130bda 0x44e15f832f064e 0x12d418383290135 0x44e07c8113088e) (w 0x54005889b0eed 0x57408943078022 0x1dda089c22d02be 0x4400a800b10c2)) (q (w 0x19c1dc86f4864f 0x123c15685548653 0x294179862c88a3 0x1494406821b0452) (w 0x41c08584510df2 0x1aa42d98261040a 0x1ba429483290c62 0x440058777064e))) (q (q (w 0x22442bc4327802a 0x4843454329838a 0x26241948151031a 0x2c3bb86fd0272) (w 0x4861028011002a 0x5c40a8c2f30c61 0x8a431681210df6 0x86c052842b04ea)) (q (w 0x16cc2fc81070216 0x1a7433886a90baa 0x8f4292880d0a62 0x2c3bb8205064e) (w 0x62090c011002a 0x11cc318811307ca 0x16cc090864f045a 0x86c05285310d52))))) (q (q (q (q (w 0x135c29283d9101a 0x434083810b02ea 0x152410280670dea 0x4400a800b0eee) (w 0xc1a089c327047a 0x54327812181ca 0x1daa0b8c0110016 0x123c28184850742)) (q (w 0xc1e1d0889682eb 0x18c4029840d0c79 0x16f41dc857d0b26 0x199c1fe83d30236) (w 0x1bb41168149060e 0x81403386f50dfa 0x22ac3f587dd091e 0x1a4c35388a30d3e))) (q (q (w 0x4400580150d4a 0x18bc0b880a70156 0x193c12487770a62 0x5c6008800b002a) (w 0x5c410980a50241 0x2c11e81070c9e 0x582090c011002a 0x1bc20b0c109020e)) (q (w 0x18b40b8c0650772 0x134071801902c2 0x19c37a80bd0176 0x29400a80110016) (w 0x16cc11e81070426 0x2c3bb85310d52 0x5860908011002a 0x19c37a81710179)))) (q (q (q (w 0x1ddc29886a90b66 0x5c600880150016 0x18b40b881750441 0x1fac09081610452) (w 0x14c4354869f0bf2 0x2c00a862f0eee 0x44e19381130022 0x23b41dc81510c59)) (q (w 0x148c008800b002a 0xe5c2a089448243 0x1fb41e2864482a3 0x119c1898663066a) (w 0x1cfc37c8035095e 0x25141c683a7074a 0x1bf408681070ac2 0x2c318870700ce))) (q (q (w 0x26a0b0c0150022 0x57403c81718702 0x12e41a6819302be 0x14d43f685670df6) (w 0x3e426b817b0212 0x5820aec0670dea 0xfa40a8815d0772 0x54603386f50e0e)) (q (w 0x13f41e4833903a1 0x12ec3f6884b09c2 0x149c2b08663091a 0xc2400c81510a22) (w 0xfa437e86ed045a 0x1fdc34f881104e2 0x14b435286930d3a 0x1ddc03386f50e0e))))))) (q (q (q (q (q (q (w 0x4400580150c9e 0x14b435485b30242 0x9bc138880d0436 0x42c08987070a46) (w 0x81403386f5020e 0x4400a800b0eee 0x2c00a877712aa 0x214c21940678022)) (q (w 0x19c05086868227 0x4400a800b0eee 0x4861e9855280cf 0x54605f89950b91) (w 0x252c110805311e9 0x16b42f980bf132a 0x57e05b83b682bb 0x7240cd416187da))) (q (q (w 0x1aa4306817584fa 0x39414a860104a6 0xf6c082417b8eee 0x29c0558586820b) (w 0xb3630b82cc8327 0x352184c0651429 0x149c0af431380a6 0x1a743fb8a0d0cc6)) (q (w 0x1944487852907da 0x1ddc03382a30542 0x14d40b0856882bf 0x19c15182a10a22) (w 0x14bc34e87f71222 0xc3c185817b0e9a 0x57c3bb8067060a 0xc3c1858305141e)))) (q (q (q (w 0x4cc1ca415f80ce 0x198c25c852708c2 0x14b40af884b0ada 0x19c3bb82a1054a) (w 0x57c3fa868682bf 0x1aa434e85f90fee 0xc3c4c087770a56 0x57e033830b060a)) (q (w 0x153c27e84fb0c7d 0x146c2ab821682c3 0x9dc1d1417b8a46 0x216a13bc8110fba) (w 0x20c405f42a385b6 0x26aa193c053027e 0x14c4cf432980ca 0xe36121822a869b))) (q (q (w 0xe9c11e85010225 0x44e40887dd0b2a 0x58a1cac35507bd 0x1baa1e2c22903de) (w 0xb4c00643c984c6 0x18c36742d385b2 0x1ad4334896485b3 0x10cc280870e87b3)) (q (w 0xf7e47186b50cd2 0x60a228c4c1101d 0xb342ed41b98372 0x155e08888b8859b) (w 0x172611081fd1259 0x22c22f0c62907c9 0x1f7a243c2a7090e 0x21a22f1c5f90cea))))) (q (q (q (q (w 0xdfc12a45ed81ee 0x3e416c45f386ea 0x1ce42858939091a 0x13dc0cf81b885b3) (w 0x27420dcc23509f2 0xb2c174463f8d5a 0x1a1e02d82ec8c8b 0x22ba345c1fd0455)) (q (w 0xb1416b872b1162 0x1b242f186c28da7 0xf640b045e38ace 0xfce1f9864682c3) (w 0x151a323c1c509cd 0xf3611c851f079a 0x95e0ef82571065 0x1222151c5270545))) (q (q (w 0x14c2c1451f894e 0x1324445454780b6 0x1bfa264c97b0942 0x63c26489910986) (w 0x1cea264c433086e 0xee439746ed8296 0x1bd61dc872a8de3 0x15cc12b46f980c2)) (q (w 0x1bb61fc86ec84af 0x1bee39d86f110a1 0x285a37ec9d3074d 0x1bb437d470f88be) (w 0x16760f9859c8df7 0x15a2151c4630545 0xd0417244098812 0xd061fa83530aca)))) (q (q (q (w 0x10423a6c2d105d1 0x1cb2208c3f506a6 0xa6c1d1476b8192 0x15dc09147df8156) (w 0x63421d412383e6 0x20361e789749007 0x956201840504a9 0xfda418c18904f9)) (q (w 0x1fac45f483386a6 0xcbc15f48398fba 0x123c49b40318062 0x214e3ee88110e62) (w 0xab4247858b0e7d 0x6ba2c5c7dd1022 0x11e20d7c235032a 0x4cc22d84610852))) (q (q (w 0xba426e82c502aa 0x1940a482e10396 0x216e4bf80bc846b 0xe9c2828501041d) (w 0x11040cf821a841f 0x18420cfc5250256 0x57c32e46118a4a 0x8ce03282328cbb)) (q (w 0x2262430c0670e01 0xaf44d44397872e 0xaf6292812d001a 0x2c605880b30cb9) (w 0x21a643c80e511bd 0x1cea439c7f90e25 0x27c4298487f90a2 0xc8c341488b855a)))))) (q (q (q (q (q (w 0x14dc4838551034e 0x183429b85530786 0x1fdc34f87eb0d52 0x243c1a1852b0d3a) (w 0x80c0af41a793a2 0x84c292812d042e 0x1294237828a8407 0x19c380810d020e)) (q (w 0x4361c4884880cf 0x15f40c983930e7d 0x14c02d85bd0b82 0xa2e0e6828480b7) (w 0x1542237c7df0751 0x1a0e12482790316 0xc6444b831b1101 0x1a9c451869f0fd6))) (q (q (w 0x26d443043198a52 0x1afe1f486be8637 0xbea380c1071225 0x14840bc42fb8ae6) (w 0x128e23e84a282f3 0x109a0d7c1af0371 0x15c447041b988fe 0x9de1568276884f)) (q (w 0x1072089c0ad0225 0xae428f441d931a 0x11640d688928573 0xf8449441ad89e6) (w 0x212611e886c8fbf 0x197213fc24904fd 0x10642834861801a 0xf5c433440b8816)))) (q (q (q (w 0x14e41e185528833 0x17e1ad805e8a0f 0x2fc02986290175 0x10e6247843880a7) (w 0x21b61f4826f01ad 0x205230fc61f0ea5 0x1196293842908ca 0x15cc25288890b71)) (q (w 0xe0441748158a42 0xa5c0d6482f86ee 0x149c22b812d0252 0x118c24488650852) (w 0x2ac05e41ad8a4a 0xe042d2405980b2 0x21b4399429786ee 0x2ea1c0c0a5015a))) (q (q (w 0x14c435485b301ca 0x1efc07c80790702 0x10841f6814a8703 0xfa41c0874b0aea) (w 0x176a1c0c7bf01f2 0x2b411f884d0a8e 0x24ec0e081c90b92 0x1d9c072828501b6)) (q (w 0x18343de85490f72 0x14bc35485b30bf2 0x10842ba874b047f 0xe042d284050d7e) (w 0x1e0c07c83e9052e 0x1fe43c987bf0772 0x24443fa8732852f 0x8fc354874b0bf2))))) (q (q (q (q (w 0x100c2a086bf0a5e 0xee43c187bf052e 0x1e4a11fc7f90f26 0x38c4cf42978ff2) (w 0xee43c1838180c2 0x8fc36d87bf052e 0xcec19c8818847f 0x64424a894e852f)) (q (w 0x16962a9854f045e 0x18ac14d85470c89 0x19161c88393134a 0x162236dc7f90f39) (w 0x1f74067476780b2 0x8ac48581110b9e 0x884112850303fa 0x4e425d85e28457))) (q (q (w 0x166e2cd88e88b9f 0x1a742fc86710fc1 0x141427647838d52 0xe441c980d489db) (w 0x245a3dec3a9074a 0xc8c14d47e1884a 0x206615683a90e7e 0x21361e983db123d)) (q (w 0x247a440c2e10775 0x23044b683370fd2 0x1a9c40888ab1146 0xab429882330d3e) (w 0x18a446c423380ca 0x68419984b68fd3 0x12741de886a9113 0xf2a1dec7eb0fba)))) (q (q (q (w 0x1cea1e5c2410d76 0x188c35a88550a56 0x1e9416c46bb8a6e 0x24dc33380a5079e) (w 0x204415684d70856 0x1cac297869f0fba 0x1cf439d85750df6 0x1c9439e895d0e4a)) (q (w 0x1cbc1b0896c85b3 0x14bc35388a305b2 0xa2c37d873b0e56 0x24c48742d98e76) (w 0x157c32c87731076 0x27d43ee87eb0d26 0xf2c297869f0d4a 0x1c9c39a85370d76))) (q (q (w 0x1cec0e682d9091e 0xf5c07183688797 0x164c319896705c2 0x1cd40ac84e70676) (w 0x1a9434988ab0e4e 0x14c434f87eb08da 0x56616c873b091e 0x71429d83d70de1)) (q (w 0x123c39a8159037e 0x14c434f87eb10fe 0x56616c83cb0e76 0x1fa421180390289) (w 0x214c457843306aa 0x1cac23c88b10422 0x135c0a4872702b2 0x1f74293883f091e)))))))) (q (q (q (q (q (q (q (w 0x1a9c45186d30d3e 0x21fc21582d90a62 0x18aa0a2c7330e76 0x1cd429b80ff13ea) (w 0x11b435485b30e4e 0x1cec298869f0fd6 0x14c434f88ab028a 0x51616c873b091e)) (q (w 0x54a07fc0e301fd 0xac408a842313f6 0x9040fe8344822b 0x6fe0f588fc82b3) (w 0x11b20f5c1930bb9 0xac63408301093e 0x27d423d818d1279 0x259c48283fd0156))) (q (q (w 0x1cd429b858b091e 0x1a7c3f587dd0e4e 0xb66156873b0a5e 0xc4429e83c30ad1) (w 0x17c41980408623 0x143c2b0433b87e2 0xcee073833a868b 0x1cba1b4c6270e79)) (q (w 0x1541e843cb8dda 0x1c9c2df8583026e 0x14ee24b86468a1f 0x10a40dc81a31125) (w 0x12e41a1824108c6 0x1a0c3ea81a70e62 0x1cd429b823313a2 0x183426b84070e4e)))) (q (q (q (w 0x1a7c3f586a90b66 0x1c94296869d0fee 0x20fc39687330a4e 0x69e1e5873b0e12) (w 0x8aa0bcc179106d 0x1944a584b9022a 0xcdc1888282822b 0x84431e845f022a)) (q (w 0x5e439888b10da6 0x69c39e857107d2 0x1c9c39a87330a4e 0xf2c41f872d080e) (w 0x204435485d50bf2 0x1a743fb869f0fba 0x1c9429686a71146 0x1c24032873b05c2))) (q (q (w 0x14b435485f91416 0x1cb437a873b0e12 0x45639d83cb107e 0xbb20a3c047028d) (w 0x13d41a883890f86 0x1cc44588965091a 0x203a0bcc72b0796 0x131c262889707ba)) (q (w 0x14dc4e8848d0d06 0x10ac23885fb09e2 0x135c393873502f2 0x1aa43068733022a) (w 0x228c34f87eb0fba 0x1cec392852d0d4e 0x9f407786ce82f3 0x1c9408a81bb03e2))))) (q (q (q (q (w 0x26c41a681ea834f 0x1a0c2d980ef07ca 0x183434f87eb0a6e 0x7520ddc52d0d52) (w 0x6ec072827d1362 0x14dc4e88683098e 0x1cac0bc85710e7a 0x135c1e587270e6a)) (q (w 0x1fac39981150292 0x1aa430681a70d3e 0x1bec39d87250a5a 0x1a743fb89ea82f3) (w 0x84625c81bb8a5a 0x1b3a0bcc73b02f2 0xd441c482ed0df2 0x69c4f584b909ee))) (q (q (w 0x1a9c30687f71146 0xfa424386a90d3a 0x21442b8872b0a5a 0x5e423583cb0df6) (w 0x89208ac73b022a 0x69e1a181b90356 0x24c41ed83d31011 0x1f541a181a702de)) (q (w 0x17e43f587f70d06 0x1aa434f869d0c1a 0x1cf429b852d13a2 0x135c3938735022a) (w 0x5e4225873b0e4a 0x5e61e58929022b 0xfb412a890f06d1 0x1cec08a83cb02f2)))) (q (q (q (w 0x22c208ac73b10a2 0x5e61e585410dba 0xaa418080e300a5 0x1aa42d987270e6a) (w 0x1cf41b5873b0a5e 0x228c17682eb02f2 0x14bc34e86a70fee 0x17cc36783c100c2)) (q (w 0x1cac08a83510712 0x45637d873b0796 0xaa406a813f1011 0x141420083fb0746) (w 0x8842b485670356 0x20443fb82251296 0x1aa434f869d0bf2 0x1c9c39a89bd0a5a))) (q (q (w 0x1cac08a83cf09ae 0x1ef208ac73b0df6 0xc340cd41798ffa 0x14b4354860d01ca) (w 0x15440c484e2834f 0x8ce117824c8457 0xe8428788670bfa 0x14ec0e580bd014e)) (q (w 0xa2c0a2806500b2 0x1aa42ea85b30bf2 0x1a9434986a71146 0x1cec08a87390a56) (w 0x9360dd873a828b 0x140c39888b10865 0x4cc2f482230e6e 0x13c177848d08c2)))))) (q (q (q (q (q (w 0x1b9c39287a50aea 0xfa434f87dd0bf2 0x93435685270972 0x14bc35485b30f8e) (w 0x45437d872b0796 0x93639d873d10a2 0x9340bac0e502e9 0x183439c87270e6a)) (q (w 0x45439d852f0d52 0x119c16c8730849b 0x95608a87390292 0x51405e84d9060d) (w 0x112c29b8065046a 0x17542d985270972 0x228c34f87eb0d52 0x45439c852b0d4e))) (q (q (w 0x1a8c39841458e76 0x51438482d904aa 0x12e412681150e72 0x5161e586f50a4e) (w 0x51439680c90499 0x274412640c98e76 0x45431f873b0192 0x1cea064c24d0e76)) (q (w 0xe8405e41458ed6 0x151c17481a70b4a 0xc641fd862b1296 0x243c0a282d70e56) (w 0x32416287270e6a 0x16cc2fc84c10a6e 0x228c34f87eb0d52 0x45439c852b0d4e)))) (q (q (q (w 0x51639d89d10e76 0xd44175831305c9 0xfb41fd80fd0842 0xe0442e84c10d9e) (w 0x1cd42ba822113d6 0x32416d87cb058a 0x228c34e87f70796 0x1aa42fc894b0d4e)) (q (w 0x45439c88510a5e 0x51439e86fb0e56 0x5d439241458e76 0x14bc354860d028a) (w 0x1c9c39d81150e72 0x13ec2b341458e6a 0x1a7433887f7089e 0x51439986ad0a62))) (q (q (w 0x1cec08a80c9058a 0x95c0bf85148193 0x4560f782630a46 0x7f40d589a71075) (w 0x274411082250a0a 0x1aa430686830bf2 0x100434f87eb0a6e 0x1a743fb87d507f6)) (q (w 0x6240be41458a5a 0x211c4b989ef082e 0x196c13d896112d2 0x1a74353860d0fee) (w 0x3b6076882b0d52 0x3220beca0b0f25 0xb540be417f8476 0x150425585e91302))))) (q (q (q (q (w 0x1bcc1d8850b04da 0xfa4081871304c6 0x1aa42fc88810efa 0xc7c459417d8a56) (w 0x3c62c180f0834f 0x8d621484630c21 0x24ca11dc81f0ac5 0x159c1a1883b0c96)) (q (w 0x7fc345424d8faa 0x9b613080c884ab 0x45613181150525 0x98e1eb8999132d) (w 0x1f52141c4b9104d 0x1e6216ac7f510f6 0x1e243e683b9107e 0xb5c47387a685af))) (q (q (w 0xcc425b42d78f9a 0xc1e056859085b3 0x277a188c46908b9 0xef441d431381f6) (w 0xcc641f878e863f 0x1e3a1a6c83f0f21 0xf3c4be43698ff2 0x30606087590b56)) (q (w 0x3221e5c2490bbd 0x95411240238046 0x20e212ac0030442 0xf7a20bc48f055a) (w 0xf7e29b82ad091e 0x2bc001824b0719 0xab438840a98152 0x12e445a8458871b)))) (q (q (q (w 0x11a6009886088bb 0x11a2243c0dd0b51 0x10341724469802e 0x1036347861d06aa) (w 0x252c4b789930ef1 0x17e42d989b1037a 0xaa0dec0030c1a 0x105c2c583fd047a)) (q (w 0x322015c2ad0fba 0x125c242426b84d6 0x1ef21fec22104aa 0x250c46a44859022) (w 0x143e1b084b787f2 0x157e3fa87e50611 0x10e63c884390f31 0x1f9a2b1c3ed05a9))) (q (q (w 0xa9c106459181c6 0x1fac4078966841b 0x17ee072870a8be7 0x3222fec8d705d9) (w 0x98611e82610476 0x7aa308c6ef0191 0x1c8a0f5c13d027e 0x21ca319c3ed121e)) (q (w 0x20fc389463f8772 0x18fc47387148c8f 0x10bc46646598e42 0x1aa42cc85030a02) (w 0x10be056869f1022 0x10d6249875d0869 0x1322061c0c30e41 0x10c42b6853f0a7a))))))) (q (q (q (q (q (q (w 0x166438d870d0416 0x1a743fb87dd0d52 0x1a7c06184ff0922 0x1392105c7210a56) (w 0x82c0c084c312d2 0x1a743fb82750e36 0x14fc24986a50d26 0x30e390852b0186)) (q (w 0x1fdc06184d90ad9 0x30e390852b0d3a 0x1c8c061804f0e29 0x74a061c48f091a) (w 0xf5c18c841912b2 0x6061fa83ef0a6e 0x1c82076c3f901d9 0xfa4494420b8a5a))) (q (q (w 0x79a218c40506ea 0x1f7446089991396 0xa1c27244c99022 0x15cc133456d8986) (w 0x69c1ae82ec84cf 0x85610a80c88d17 0x32210bc2170191 0x84c064421b8436)) (q (w 0x1a8e3e980c88427 0x32205ac2050169 0x148c06440b38166 0x149629280c88a47) (w 0x322114c2290191 0x8040644127824e 0x96612c80c88403 0x32212dc25b0191)))) (q (q (q (w 0x4ac06441298252 0x4b609680c88257 0x322097c205025d 0x1ffc064420584de) (w 0x1ab642280c884df 0x32212fc25f0191 0x242406440298052 0x1b3e3b080c88d77)) (q (w 0x32210cc2190191 0x231c06446d392f2 0x1bb644280c88dcf 0x322377c76f0191) (w 0x2104064400f801e 0xec61d880c88de3 0x32237ac91b0191 0x257c064438b8716))) (q (q (w 0xd7e1af80c88df3 0x3221b1c3630191 0x16dc06441038206 0x87610e80c88b6f) (w 0x32237dc83d0191 0x2314064402f805e 0x6660cc80c88e13 0x322380c7010191)) (q (w 0x5ec06443c98792 0xf161e280c882f7 0x32215ec2bd0191 0x2c4064419f833e) (w 0x80e10180c88163 0x3220d6c1ad0191 0x454064472590da 0x5f60be80c8822b))))) (q (q (q (q (w 0x32211ac2350191 0x217c08c402b8056 0x15d40be40c9856a 0x56c230879282fb) (w 0x10841f6834b069e 0x26040cc836f0bd2 0x1c4c37984af0962 0x9a4177850b0206)) (q (w 0x15d437885410a22 0x12e4178845882b7 0x17a421083ed0aca 0x142c259819906f2) (w 0x14d4288826905de 0x27ca0ccc5750de2 0x1e4c0cc817304e6 0x1e640ad834d0ef6))) (q (q (w 0x1c4c285854302fa 0x28408182690de2 0x1fdc33885750de6 0xeec1f4852d0d3a) (w 0xf1c126415b81f6 0x8641d0843882fb 0xf433080b1017a 0x15440c681410072)) (q (w 0x1e1c2d2883b0b8a 0x1e6450683fb0b4e 0x269c13085b70d46 0xd0c281850503fa) (w 0x1f5411082250356 0x1d6c3ca82750ace 0x1f7435485b30bf2 0x1a743fb869f0fd6)))) (q (q (q (w 0x14dc11481490a5a 0x6660ad86db0142 0x71407f84ef03c5 0x86c4078787021e) (w 0x102c29281f703fa 0x16cc34e869f0f22 0x1a9434986a90baa 0x169c31a847b0a5a)) (q (w 0xf4c3ad83db0f2a 0x7161ce80a504da 0x123c21985030441 0x1aa42fc83a1038a) (w 0x1c4c296869f0fba 0x252c0288766838b 0x192c50680a1038a 0x1c4c35485b30bf2))) (q (q (w 0x100418085370332 0x14b434e87f70faa 0xf4c3ad83db080e 0x1463ca815b0db6) (w 0x1443cc85770575 0x1b6c1e787d507da 0x1a743fb80fb02b6 0x3fc31540518a5a)) (q (w 0x1aa42d9875b0f2a 0x1b5c1a181990e26 0x14dc2b384b90246 0x14444b848d0f32) (w 0x1f541fd869f0fd6 0x1a743fb815b0db6 0x254c4d341c58a5a 0x14dc35485f9038a)))))) (q (q (q (q (q (w 0x56c36d852d0d3e 0x90c054817c838b 0x1f540c88537111a 0x1e5413a85788153) (w 0x192c054822f0322 0x225c0e28967092a 0x1e5429b80510aa6 0x17e40ad86db0eb6)) (q (w 0x1a7c3f588110d52 0x1c4c296869d0fee 0x96410d40518332 0x9041e540a98402) (w 0x161c18b849e82b7 0x16342ee80930cf2 0x4fc0fe831909a6 0x131c1128221089a))) (q (q (w 0x228c34f87eb13a2 0x1aa42fc894b0d4e 0x14b434e87f70faa 0x146c0fa821a8127) (w 0x16e417d88150656 0x14941348573106e 0x9ec3fa85c882fb 0x5320ccc60d0bf2)) (q (w 0x7162f184ff06f6 0x5820f1c5370b9d 0x17c410f4161891e 0x9b414941f583ee) (w 0x21bc105421981fa 0xad642a820a84b3 0x8f411d42bb8d86 0x1c842ba83b10aba)))) (q (q (q (w 0x138c0c882788477 0x10c442c42798392 0x24a2178c6dd0c4e 0x1c84323840506ea) (w 0xc04314885a862f 0xbb417582a90596 0xe242eb88d70782 0x1c3438d835106fe)) (q (w 0x203c1c2434b8e22 0x2b41f2434d9076 0x2b41068594869f 0x1c8a106c7eb048e) (w 0x8ee29a85370476 0xd3643584970699 0x35a0a5c14b0e41 0x108203ac0750166))) (q (q (w 0xfe438a40b38ae2 0xac21b7c14b0772 0xfe40a542b18672 0xedc01c88d086f3) (w 0x112c1d582c505a2 0x287c390437b8a4e 0xe761aa84e0870b 0x149c214838508b1)) (q (w 0x12e40dd8720870b 0xed42304385870a 0x27ac11284b90266 0x1aa42fc85270852) (w 0x1c84298869d0fee 0xed609686d28763 0xaf4316822d0e11 0xe5c23082dd05b6))))) (q (q (q (q (w 0x89425c81f70266 0x10a44f587f50442 0x1fdc35485f90a4e 0x148439085310d3a) (w 0x1c6c38581450e46 0xba215ec7210e1a 0xdec05e83978742 0x18542a380f700ea)) (q (w 0x1a442d3862b0d9a 0x125c0c4846d03a6 0x1c34372871b0af2 0x1a9c45186a90b66) (w 0x1fac408810504ea 0x1fdc29b864b0d3e 0x7fc39085310d3a 0xec41f6826d03fa))) (q (q (w 0xd0c0fe834d057a 0x14dc325814b13a2 0x2044082869d0fee 0x1c7c298869f0fd6) (w 0xdbc388838508c6 0x7e438d870d0e42 0x14c435485f90442 0x15d4464434d8e42)) (q (w 0xfbc05287150436 0x9a4290814b078e 0x142c2ba83be86f7 0x9a4290821b087a) (w 0x35401c80b08763 0xdec1d880a5074e 0x14140ff85670686 0x52c38d81f709fe)))) (q (q (q (w 0x1fdc34f881108c6 0x1c441c285310d3a 0x1c8c15e872106de 0x1aa42fc8221069a) (w 0x17e43fa87210a62 0xaf639085310d52 0x240a1a6c615127d 0x36c1bdc70b0aea)) (q (w 0x13941a883650d9a 0x183425d81910316 0x14a435286930d52 0x6c1c989b88317) (w 0xea41d182ed05ca 0x128c36f82a906ba 0x1c8c0c585db0bbe 0xfb4386871b0f0e))) (q (q (w 0x1a9c451869f1022 0x24041bd401b8a52 0xd741b2883b0d9a 0x2744270872306a2) (w 0xfb4386871b0036 0x1a9434987150976 0x52c1fc83fb0a52 0xaf438c87210856)) (q (w 0x1f3a00dc14b0802 0x62e38c84bb0576 0x12ec2b689e30299 0x1a4c34e87f70ce2) (w 0x8ec385414d8d4a 0x1a4c29087d70ace 0x1a9439188eb0fee 0x1c8429489d10d3a))))))))) (q (q (q (q (q (q (q (q (w 0x1c6425d870d06ba 0xfec1fc871502d6 0xaf40c5801b0802 0x82a0b5c42b0296) (w 0x62c00d816b029a 0x1b7200dc2bd0e32 0x27442b387230a6a 0x1c84294869d0fee)) (q (w 0x1c64263801b0e3e 0xde438a414d857a 0xd6c172414d829a 0x20c4355416b8552) (w 0x1afc1a786cc8317 0x224178870b040a 0x52c1f683790e2a 0x1c8429486a90b66))) (q (q (w 0xac2105c01b0e3e 0x160c16582eb0632 0x2ac4d885db0bbe 0xf94077827f014e) (w 0x1c2c08686cd11ae 0x1c7c1f6870d0e36 0x1fac35485b30c1a 0x14a435388a30d3e)) (q (w 0xcfc1a540ef8e46 0xd441c488d705d6 0x10ac07783171252 0x534170814b07da) (w 0x1a9c45186a90b66 0x6c38f87210a52 0x3be10582bd0e32 0xd6c02f80b905d9)))) (q (q (q (w 0x6443de89330552 0x10640c081d30596 0x20441f783f507ae 0x1a9c32d88a30d3e) (w 0xa2205cc5370a52 0xc641c982ed0596 0x127c1d483a311e2 0x1fac40881d30642)) (q (w 0x14a435388a30d3e 0xf6c1e18a048303 0x56c2ed86810302 0x1a743fb82410492) (w 0x1f3a0c0c5370a52 0x1a0c499881d0686 0x2684283890707b6 0x3bc2bb870b0302))) (q (q (w 0x1c8c29b80b90e2a 0x18343f587f70416 0x1aa434f869d029a 0x6c38f87210a52) (w 0x52c215870d0e36 0xc0200dc2bd0e32 0x1c4205cc3fb0802 0x1c4a00dc01b06de)) (q (w 0x6e0a5801b07fe 0x1c8c386871b0289 0x3be00d872107d2 0x47c1c882a91395) (w 0xc1c1d283a9004a 0x9634f8811015a 0x8bc112813b0af1 0x64c2ff8232823f))))) (q (q (q (q (w 0x1c6c0128179023e 0x219c0c8842b0e1a 0x6c1e781d30a6e 0x204435485b30bf2) (w 0x3bc390852d0d3e 0xf8439185d7066a 0x1c4400d83e907ce 0x9412c8714804b)) (q (w 0x285c15a865681df 0x9438a83cf06c2 0x285a09dc01b0e22 0x14b4353865b079e) (w 0x9438a814b8e42 0x95c27a414d8036 0xd44076870b097e 0x1b9438d84b9029a))) (q (q (w 0x4ec38f84a50e1a 0x1c8429680ef0e46 0x113a0a6c0250e2a 0x159427d84fd05c6) (w 0x19c434f881107f2 0x5340a5869d0fee 0x1c541e787210a5a 0xa8c38c8711004a)) (q (w 0xfac2eb813b0e3e 0x1c4c391801b07c6 0x86a012c0ef0ff2 0x203400d40ef916e) (w 0x1c8429686a70cb6 0x6c31f87148037 0x56c05c401b804a 0x4ee052821a804b)))) (q (q (q (w 0x1f6c49682090e7d 0x17ec13d818b083a 0x1aa4306870d0e36 0x9d434f87dd1022) (w 0x1a743fb840f12e6 0x1c4400d87170a62 0xba0a5c5490cb2 0x53600d80a5015a)) (q (w 0xf743eb89f50be5 0x1fac24785370c46 0x5e635286930d3e 0x10bc08d80210e7d) (w 0x2044219843b0a02 0x52a0c0c69f0fba 0x20441c6831d0786 0x14c40bc87230d3e))) (q (q (w 0x1c3400d87170cb2 0x70443c418b8e36 0x11240c0420b8dfe 0x1aa4306820b0fae) (w 0x82e29886a50d26 0x16c22b82c50c79 0x204421981810846 0x1a9c451869f0fba)) (q (w 0x8be2d3834c8303 0x149c0c0849109b2 0x1f3c3f684b90e32 0x1c3438d820b0a7e) (w 0x228c34e87f70756 0x6c38b85310d4e 0x139c1b083948303 0x1a4c24981c91116)))))) (q (q (q (q (q (w 0x52a105c5310d4a 0x62c105818100ae 0x228c26b8479071a 0x14c40bc87230d4e) (w 0x6c38b86590e22 0x1c5202bc71b0e1a 0xd8439186e70aea 0x139c4d0826d014a)) (q (w 0x61c0c681170e7e 0x10ec28083cf021e 0xe3424984331116 0x1a4c34f87dd1022) (w 0x1c5c38885310d4a 0x10c111414b8036 0x170402d81930c7a 0x6c38b870d0236))) (q (q (w 0x140439f80ad0042 0xe34219843b0a06 0x1f7440886a90bf2 0x14c435388a30d3e) (w 0x52c00d87170e22 0x52e32c80570e16 0xfd42d082e71031 0x1c6c216801d0186)) (q (w 0x14c434f88110e1a 0x30e00d87170922 0xb9c27d83410c55 0x1c6c061820f086e) (w 0x1a743fb87dd0e1a 0x1a7c40885a30922 0xd841728741007e 0x14c435388a3071a)))) (q (q (q (w 0x30e388801b0e2e 0x14041a087e90e7d 0x1c3421b824509f6 0x6c38b838d0756) (w 0x1fdc34f87dd1022 0x14c435388a30d3a 0x79a0bcc6590e22 0x10b400e818180b6)) (q (w 0xb9401f80c302f2 0x13c38a83610e82 0x52c246848f0e46 0xe3438680570e16) (w 0x228c34f87dd1022 0x196438885310d4e 0x32202bc01b0e2e 0x15c39040af815e))) (q (q (w 0x84104893480af 0x9dc2d183a90602 0x126c24e869f1022 0x74c48384110a62) (w 0x1c8c1eb8721100a 0x1c5c1c6870d0e36 0x15f2061c7110036 0x5ac2de82ed007e)) (q (w 0x25ec08d80c988be 0x22a40c880210726 0x168c333841104ee 0xebc21d414b9022) (w 0xf54307897b0b86 0x13ec4e1856082d7 0x64440141798a6a 0x5ac33c86fc8317))))) (q (q (q (q (w 0xf540bc83410b26 0x8f42d18549079e 0xea20b5c5230316 0x20442a4816b0296) (w 0xe7c13b414b8fba 0x13ec1a0416b9022 0x82e21d843712f6 0x14041a0897b0865)) (q (w 0x82c10483a709fa 0x62c0a5816b07aa 0x20442d187dd0a92 0x13ec204893e8297) (w 0x169c4b284330c2a 0x19f20c5c3d512f6 0x10cc16484a105ce 0xd041a984fb05ca))) (q (q (w 0x25ea104c3d50316 0x82433384110e1e 0x1c6c3b28699022e 0x1aa42cc83ab0e1a) (w 0x228c34e87f70fba 0x20442d186a70cb6 0x6c38b85310d3e 0xe4c06481e6822f)) (q (w 0x22a4216897b0042 0x1f7433384110752 0xd02064c8110b46 0x3241e7818b02f2) (w 0x20442d187dd0a92 0x102411740c98a46 0x13ec1ea818b8682 0x1f744b284331116)))) (q (q (q (w 0x1a9c451869d0fee 0x14c434f88110b46 0x3260c780c88413 0x9dc17f84fb0315) (w 0x8240648437048a 0x168c0a58117040a 0x1f743fb88a30cb6 0x1a7c34e86a71022)) (q (w 0xeac386871b0a62 0x15c00d8717071a 0x196406185490e22 0x5ac2ca40c38e42) (w 0x19641c687110646 0x14c434f801b0e2e 0x40439f40c98e42 0xfc49f85010c32))) (q (q (w 0xb9417689650866 0x1f7445180c908be 0x14c434f86a71022 0x1c441d5870d0e42) (w 0x6c38b8659071a 0x8b4377403f85ee 0x1c8c2b883e9040a 0x1c84298869f1156)) (q (w 0x15c38f801b0e2e 0x9d401f80c30e2a 0x2ac0c9888e807f 0x2f400e86448193) (w 0x16fc2f54101874e 0x53408d86450e46 0x1b3407c81010156 0x1c54386871b1036))))))) (q (q (q (q (q (q (w 0x1aa42d9803f0186 0x1a7433889a51022 0x1c4435388a3084a 0x1a7c3ee8245031e) (w 0x19641c687e10a62 0x2ae00d87170e42 0x2b40578645074d 0x1c44386871b0156)) (q (w 0x1c5c212803f071a 0x204435485990036 0x228c34e86710d3e 0x196439085310d4e) (w 0x74168863c8157 0x170c30a81e70002 0x33c1c883010b4e 0xcdc31e40af8a02))) (q (q (w 0xf4111410185da 0x7408d85bd0afa 0x10cc0c780af0202 0x14142808393019e) (w 0x1c441d5870d0e36 0xfc00d8717071a 0x1a7c3ee86a90bf2 0x1c8429886a71146)) (q (w 0x60200ec6590156 0x841c687dd0e1a 0x204400d87170e7e 0x196438885310d3e) (w 0xe1c02d811a807b 0x1fac386803d09f6 0x43c1b187230042 0x1cfc05280c30e2a)))) (q (q (q (w 0x204400d8717003a 0x1c4439085310d3e 0xf602b871f0cb2 0x79c08d84fb070d) (w 0xf408083010b86 0x841b18723117a 0xe34386871b021e 0x30c38a80570e3e)) (q (w 0x228c3f587dd007e 0x7439f80a50d4e 0x1a7c408801b0e2e 0x196438887210a62) (w 0xf640d884c8043 0xfe2b882050a15 0x11ec30b803d127d 0x1a9c45186a90b66))) (q (q (w 0xa5c465403d8a62 0xfc391803d06d6 0xf3c010843b091a 0x1c3438d801d0746) (w 0x1c5c1c687110756 0x1c5402b871f0036 0x1a7c3ee88110186 0x1c84298869d0fee)) (q (w 0x26ca00ec6590156 0x18ec216854b040e 0x91c2aa86990eca 0x1a7400d8717071a) (w 0x1a7c3ee86a90b32 0x7432c87210a62 0x15c41f481128043 0x1a7c00e80210e46))))) (q (q (q (q (w 0x1c5c1c687210a62 0x1c5402b871f0036 0x18ca00ec6590186 0x1c7c2bb89df0c4e) (w 0x1c2c39080fb00ae 0x860618715003a 0x1f7c08683510bf9 0x1c4418b85d70806)) (q (w 0x15dc00d8717071a 0x1a9c45180570e3e 0x1c2c32c87210a62 0x840618715003a) (w 0x2b419a84c8803b 0x1c8c2eb849b085a 0xf8444582770752 0x8400e83cf07d2))) (q (q (w 0x1c84298869f1022 0xe34388870d0e36 0x30c38a801b0e2e 0x14200dc8730cb2) (w 0x25341dc801d8ff2 0xddc1b340218772 0x38407186e1007b 0x15d44a684050fce)) (q (w 0xafc18d40578142 0x100c34d40ab8016 0x1b8431386bf015f 0x253402b87e701c6) (w 0x5c425940c38142 0x150423440cf8da2 0x33c29084af0aba 0x2f4147804d02ee)))) (q (q (q (w 0x16c40f6804f04d2 0x38c00d85f70dc2 0x2b43f3855f0fea 0x842ba878b064a) (w 0x28446e80c300ae 0x1fe400e879a80af 0x1e2c15680c0803b 0x3ec08140c18f6a)) (q (w 0x29401740c380ae 0x33c07180c0819f 0x194134857501f6 0x2f2060c01b0f16) (w 0x118411f81390ba6 0x73c2108349068e 0x17a423487cd080a 0xe2c17784af0a22))) (q (q (w 0x13c35686f90e52 0x1c14134857507d2 0x8402b878b00ca 0x1b8406080c30036) (w 0x33e01080570186 0xccc0d083b500f9 0x29439283e9009e 0x1b840608575019e)) (q (w 0x3ec01080570186 0x15d4202803c809f 0x11a201ec04f01fa 0x142c0448541095e) (w 0x15d401e83250de2 0x247201ec05704d2 0x1014139869b036e 0x150c14086bd0842)))))) (q (q (q (q (q (w 0x1bc428581dd0a82 0x1c1429182690aea 0xf410e83e901fa 0x30c02b8705009e) (w 0x1b4c2808948807b 0x3415681310866 0x22413384ab1336 0x142c24686f10a82)) (q (w 0xbca027c2690aea 0x6c29786a90b66 0xba03ec03d0186 0x12bc03e80a501f6) (w 0x9a4285804f08d2 0x15c1f486f10a82 0x1a7c3ee88110aea 0x13e01e80c30a5e))) (q (q (w 0x2dc23b82db0835 0x1344004800709ee 0x4c432683750a2a 0x101418185750966) (w 0x1eea004c19d020e 0x674004812d01f6 0x8405286d30e02 0x146428882690a16)) (q (w 0x15c1f486f10a86 0x101418180c30aea 0x281a004c07d009e 0x23cc36a802f014a) (w 0x14bc35485b30036 0x20bc4388420805f 0x1a743fb80fb005e 0x1bc42a085350a5e)))) (q (q (q (w 0x2494273402f8aea 0x1a941a883770d26 0x3ec202852f0842 0x1294257846905ae) (w 0x15042468009005e 0xf41f486f10a16 0x842ba80c30036 0x2600e805704d2)) (q (w 0x157200ec00302e9 0x2232010c55b12a2 0xbe3f187f70f62 0x1f6201ec5390241) (w 0x832027c8110fd6 0x14b4354869f0b32 0x1f602182e880af 0x225205bc5bb0d91))) (q (q (w 0x109a060c79b0ae2 0x1e6c0048745051a 0xfb406040c3894a 0x53c059c37f0166) (w 0xfa42ac85410186 0x3a436b40c18ae2 0x2cc0a78427037e 0x1bcc2ac85410a86)) (q (w 0x129400487450ae2 0x1d1448683e90182 0x222059c79b0012 0x6a044c0b307d2) (w 0x9a410b40b382d2 0x4a400d40c18a46 0x15dc0ef82928187 0x3a62b98114819f))))) (q (q (q (q (w 0x40e1f484ad007d 0xee414f8265057d 0x8f4477864e8227 0x2d43b280570656) (w 0x1a7c01882bf015a 0xa9c089852d0a4a 0x1e5c32887770772 0xc632e82a50dc6)) (q (w 0x22f442685e10601 0xe4448f411388de 0x1c1c13883e5074e 0x3fc23d41138226) (w 0x193c0048651109a 0xcdc165846f0226 0x204445181cb05d2 0x1aa434f86a70b66))) (q (q (w 0x19415f852f062a 0x11c4231801b0cc6 0x57c32e87770062 0xa7c15382950c02) (w 0xb041dc8631080e 0x1fe433040318772 0x8a018c03101ff 0x32413141139256)) (q (w 0x3cc4a0845312f6 0x109408483c50dd2 0x1a7c40886a90b66 0x1a9c32d869d0ce2) (w 0x32600d818f0a52 0xf5c070894112f5 0x2b411e83a901ae 0x11d40648037016a)))) (q (q (q (w 0x261c0c781130036 0x19c432d85a3048a 0x1a7435388110fba 0x198c21285290d3e) (w 0x18040af865d0622 0xa7c37182a7052a 0xcac18a862f0582 0x19ec3bb82c3065e)) (q (w 0x4ea01bc7f90062 0x20443f883a9047a 0x2b41d440b587ae 0x1a7c40880b50193) (w 0x2d608583d70a52 0x137c07987710c9d 0x18c400d832b04e2 0x19c38e84a50156))) (q (q (w 0x1b8c152865d0e0e 0xa7c01b80310cf6 0x204406440ab8eee 0x2d429485250d3e) (w 0x1b8c15380ab07ae 0xdc3bb80310cf6 0x11d400d4031853e 0x2ae0508776806f)) (q (w 0xfa033c06705f5 0x131c400403f87d2 0x32614c87e8816b 0x24ca084c47f1011) (w 0xf5c426411388fa 0x45e0f2801a822b 0x6a090c1d90035 0x7bc00d412983da)))))))) (q (q (q (q (q (q (w 0x52e238801a8277 0x6a0a6c4670035 0x11ac00d414f88e6 0x5ae114801a82d3) (w 0x6a0b8c1f10035 0x1ac00d417583b6 0x49e093801a80d7 0x6a0a1c1430035)) (q (w 0x1bc00d4125824a 0x58e0b1801a80df 0x6a0b3c1670035 0x524098401b82ca) (w 0x4be0a4812e8263 0x9320a4c1490459 0x239c3bb416588fa 0x36c0c4819a8303))) (q (q (w 0x63e072818b90f2 0x64e29686a90c1a 0x60433d80090c9e 0x1ddc32882950c02) (w 0x1ddc50086628303 0x66e32e814b08c6 0x68629280c30889 0x4cc48c83290cc5)) (q (w 0x43c32e82a102a6 0xc41528525088a 0x198a0dbc0650336 0x89450581331232) (w 0x6dc2e687e30cba 0x67409741b78542 0xf4c163824e837f 0x13bc0a9830707b6)))) (q (q (q (w 0xd4408788a50902 0x7a425484d50886 0xa543008173030a 0x194225830b0cba) (w 0x228c35485990baa 0xc43bb852b0d4e 0x134c4e841858302 0x36412583db07a6)) (q (w 0x110c24681d31342 0x1a7c3f58185025e 0x1ddc0c082950a56 0x366018819b036e) (w 0x10fa066c9bb0199 0x193a097c445037e 0x1ddc0c080d900ae 0x115a02bc19b036e))) (q (q (w 0x142402b8663131e 0xa940db8777025e 0x66c15081810062 0x66c05081a080af) (w 0x15e02b82a50062 0x15c31883b90199 0xc2c18783050302 0x52c0d040578eee)) (q (w 0x3664cf8776819b 0xa14097c28703a9 0x180429b89b1070e 0x334317818102be) (w 0x1ddc32e8031054a 0x36403280610156 0x1a7c3f586a90c1a 0x193c129869d0fee))))) (q (q (q (q (w 0x6161c3812e819b 0x3342bb816b0431 0x18400c81710156 0x33632e80d900ca) (w 0x33406cc3b90c61 0x6413685ec819b 0x334055865d01c6 0x9b200cc65d0aee)) (q (w 0xcd43de419b8156 0x24a43fe83cf125e 0x111c10d84eb014a 0x41c0858525088a) (w 0x55409b846e820f 0x247c494808f079e 0x23044b6810106a2 0x19420382ad1156))) (q (q (w 0x1a7c40886a90baa 0x23e29786a71146 0x23c317810700ad 0x19740af8601052a) (w 0x3340c082a50062 0x204435485b302d6 0x1ddc055852f0d3e 0x6044df819b0032)) (q (w 0x33200cc0d90eee 0x6600c864f01ca 0x19ec1eb89770eed 0x6607f81810032) (w 0xc60b880f90d41 0x20da02bc3f905f9 0x1014057408f9246 0x2be25e839c8157)))) (q (q (q (w 0x11604d8045012d 0x209a04bc24303f5 0x50c358409b898e 0x145c3cb40cd82d2) (w 0x3660a580c3040a 0x5c009800d0031 0x334214848a801b 0x97c149817f099e)) (q (w 0x4e0b5813b02d2 0xb7c22d804902cd 0x6bc28984cf0286 0xa44149801302fe) (w 0x4e0b5813b02d2 0x148425881250881 0x65c0ce80b2802f 0x394001818a8093))) (q (q (w 0xb2c09f878281ff 0x41e1ac83f68203 0x1104153851d01dd 0x62077c5250886) (w 0x2e00a800b0022 0x4624682a7009d 0xd419683c90425 0x30c2928441088a)) (q (w 0x560b58429029a 0xbaa027c0ff0ea9 0x1561aa80550592 0x41e44e810702ad) (w 0x204445e849908d9 0x1aec01a410b8fd6 0x55e0588202824b 0x55a0afc2010a89)))))) (q (q (q (q (w 0xe4c34b415784da 0xd5429d416783fe 0x219c0c8854e82ff 0x18603080908303) (w 0x246061814b0035 0x62e30687a301fd 0x65e241847f0acd 0x3b20cdc8cf0f2d)) (q (w 0x1a743fb8003032e 0x146c1a240ed8a62 0x16cc32d8106833b 0x20ea083c6c90d8e) (w 0x25e4ec80970496 0x1a520d7c8d30f51 0x192c04b41b78b7e 0x17c42fc85e70d92))) (q (q (w 0x14dc16a87f50802 0x2b43e687750f8a 0x243e883db07a6 0x25e0d788230ea6) (w 0x11420dfc2af0d0d 0xee43c541cb8986 0x4342c886e0839f 0x1d4c0d78577079e)) (q (w 0x1f442b180971046 0x6bc41187530012 0x4363b682cc812f 0x756121824b0bb5) (w 0x153c1c882a90225 0x20443f583a50752 0x75415781b683b3 0x179c408802f0752)))) (q (w 0x2b42c285ab0b52 0x12142f841b78a6e 0x1ff416a87f50802 0xf7c05687c5036e) (w 0x6bc3a980090fa2 0x6de3e680970f16 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,1769950938648330244),(4,16980385985),(5,163),(6,14631420108),(7,8302025731200527794228),(8,1878131349962858588),(9,42540407629094349935071611255595106344),(10,72544072604074083078275112),(11,9335097462319832473640),(12,9798992004),(13,8560081975006121230376),(14,1441218408796209217),(15,77379554359465331444269218),(16,633901773896676373164203671724),(17,1026874047126208553),(18,309517049860788540262652026926),(19,549490835948273696),(20,846777894210412596),(21,126037305659656299184988212),(23,227057338851375),(24,8892344033168151609384),(25,178283314408939000453610389508),(26,73753035317191153793925269),(27,132506789158952),(30,208915598630972),(31,1139543212715417652),(32,693278461854797997441634811936),(34,7674638256168252833927),(36,8744801627218558124072),(37,9076870068535266394247),(39,11807051219841649156202),(40,1013427576855535702),(41,1842126184121909280),(42,12101573062546967306247),(43,6510313537),(44,18790817797),(45,12545105580343551344649),(47,1585320400316342304),(48,2271810634803806764752607134236681),(49,4169450589554852831249),(51,9335137994714801250492),(53,110510113611816),(54,1085487370991116408),(55,110510113595432),(56,905298849701363728),(57,69291445154249957856571430430310465541),(58,8117414157132810461236),(61,1049465172316979241),(62,12101392912512276561927),(64,9445872508951535780027),(66,35736879530001),(68,9335137994716412035158),(69,55530236583977),(71,76473450452714096868393024),(72,72846230033291969760231464),(73,309521583959936521958505070636),(75,8053825589),(76,7674638250120938897544),(77,210015110357039),(78,15827675737901775355923),(79,51680402210842),(80,991285),(81,68727597834343),(84,1098981124422664244),(85,1013432526134935672),(87,13577312604388663615561),(88,131951395651636),(89,8560118009300698333224),(90,67077122334767),(91,3137823),(92,1837526928459399234),(96,9334921797192131969076),(97,125905154768936),(100,3763523143490420776966),(102,9076883578784056729640),(103,72846082535912671599255712),(105,923346238124064922),(106,32039854985041848588976134),(108,9445872508951534665768),(109,21475369020),(110,3383390),(116,76473450290564717329252404),(117,193521630584849),(118,8120967233),(119,841870561897736527933711548468),(120,4103490941773579476383233033762195393608728580),(122,508960090515578897),(127,175929981485121),(128,207264854646791),(129,1139543211976794164),(130,14021056788619625865289),(131,115758816669696293081522208),(132,277332120254960645426268094510),(133,126039519737381632212967515),(134,487303127007551872439725255637096854929452),(137,277331515718263861816842534956),(138,309518863655422901268899184656),(139,97318390079528),(140,11363649242107861958661),(141,10773132750418941878276),(142,10773348927599370633253),(143,93695662018141302211051527),(144,106114751782952),(145,8892402629996791210129),(146,4949482416687618717235582602485812),(147,90718635196456),(148,106114751537192),(149,125905692565556),(150,125905155432500),(151,7748182559818357654923888069771280),(152,1026915284114505769),(157,132504104607784),(160,10847144907794660253702),(161,127005338427432),(162,563016480988872769),(163,126455515504777),(164,12886417449),(165,132506789388328),(166,128108608659496),(167,128108474212392),(168,5679327250855813321653597589733394),(171,72543998654959401602785332),(172,68723839295520),(173,15089999660526313381934),(174,127243353552982406831898656),(175,74357940935341591244529716),(176,4612194981816908349513),(177,8560118009300832780328),(178,63473172402020505893931246749439442988),(179,227057339219987),(180,132506789404712),(181,106115287646248),(184,132503030603816),(186,97318524297256),(187,1564845),(188,881489781532283384274107539524),(189,9482766002593492795444),(190,76473450452699251851149364),(191,111225787599514504962351145),(192,14020088513051010760749),(193,102266259734690),(194,4259959582888731011939351598072878221628866576),(197,1950181792074694721),(199,1441218408326119489),(201,66527567560769),(203,3129451),(204,130870795243231185847287840),(205,5132053817309532422778026429218980),(206,1139540462862303411),(207,70126147164345635039248436),(208,8560320698773867495464),(211,1711436586065436741),(214,72846562344937014544752692),(215,15033368629),(217,9445602261634188107936),(219,8855337941281051942952),(220,33854018585804027250196524),(221,991342),(222,130870832136719333132148768),(223,180325276262405),(226,7382818854),(229,309519166071403799054708588588),(231,123709487513672),(232,6896326306411387118469117458792468),(233,68727597793372),(234,14610384314609596538926),(235,14647012054643396198404),(236,567611759686290796808266726680847781822484),(241,68727060881449),(245,32040334546336321494114325),(250,27918753830),(256,12550823988),(258,16980090932),(264,1958009),(265,846777896022474804),(266,9002857885867223318580),(269,9002857882567748780084),(277,940945655644529074519124312109),(280,7674714826158011170952),(282,1085494519158644788),(283,8120582182),(284,9076897086833086128283),(298,1396174161554251780),(301,139100906020916),(302,77380587606848379209236642),(304,12953559161),(309,103915527094324),(310,12953559092),(311,134698496884788),(316,13578244852260778025005),(321,25637544061),(325,66528037314601),(333,3911083585281550499844),(334,218259904036963),(337,1085494519158989007),(341,1657386790648668208),(347,462804790350093479192495440965841130143748),(348,9003096602489420095689),(351,112163609419908),(359,1477236208014245929),(361,8043748802220925706402),(362,8389378101),(364,1135037413527888044),(375,1153060608063275196),(378,574473094674898860917516206212),(380,3969995449962647515681361309492583741323329602),(384,15053020595190753755202),(388,153936527269929),(390,1441220607819128877),(393,9445818456959444689089),(398,186923151482948),(399,567611759361745007864439024749683822510126),(403,463910897149280263),(404,1333122119449780260),(408,123159664599136),(413,12987768894067814506562),(414,76473561164703735578198178),(431,1139548160853286964),(436,15034138720),(448,8120770577),(449,8892253978219376681096),(453,1139543212245655604),(459,12101482987255683522568),(470,22951944274),(478,1878069770869030957),(486,76171403532808471092543643),(488,732948758531360015135107252228),(492,1715930838569099337),(494,1711436585125814331),(495,563012082607030345),(504,193520556793888),(505,8389402711),(510,940928126220104126149945532420),(518,15348200035463169908804),(521,56627600556040),(523,15385147569556372922428),(538,111234309995293603084910637),(554,1612349146650976263),(558,11438089338767107965039),(559,229254953050189),(562,1040457422434017446),(566,208915598770267),(573,14610384314611744227394),(579,2302046),(580,9003096605238333579460),(588,9003042556540749717573),(602,1135039063399170220),(603,794704),(613,13503521126143398363182),(628,4612235516959917572128),(630,170431215198249),(645,1153060608667254972),(646,77380144857964063808299153),(647,7584096329),(655,9003096602489420095684),(657,16980549684),(658,16443547700),(665,1711436585461653564),(675,1787969188669833225),(683,484580867889622867328777785284236453191721),(693,14942340134597927993410),(700,32038895677780574549164076),(703,3481897),(704,1477242805083996177),(705,1787965337157812228),(708,1842008532686258180),(709,15385147569556372922388),(711,563000535318757408),(713,14352044320389790793794),(715,563000534983155732),(716,3547445),(717,40135395975206),(718,9445818439365111021713),(719,3350797),(726,3449113),(728,3514649),(729,3547417),(730,3350811),(733,3547423),(735,3252517),(739,3252519),(741,3350823),(743,67077793439785),(744,3449129),(746,3547433),(748,14942340130748496445506),(756,9445602263833211363488),(758,9445818439364976771217),(759,2550398984),(764,3547447),(774,3547457),(775,15053020599040051101762),(776,9002857885867223064628),(777,17614339990118185811017837992636375046),(779,3252551),(783,14362869824),(784,3481929),(785,14020088513050473668653),(787,139104395829441),(788,224854557237254),(789,14610298737421724516418),(797,1878069770264805436),(800,29319919473868721810046984),(804,3514711),(805,210014909112367),(813,3514721),(820,3449189),(821,3481957),(822,2924825),(824,3383655),(825,32644723813294625893433412),(826,3449191),(827,360328106927718408),(833,14020966716627682336813),(834,2271904729128194831414527776571396),(837,940933566386332928225162371080),(841,3481969),(845,119860593524856),(854,1153060609606778932),(857,123709890871416),(860,35738154696724),(861,1022420481855488052),(863,1139543211977195665),(869,2539699),(871,126037453499314669202473012),(872,131957302001805),(877,16913186940),(883,77380587498732847335899188),(885,1135039063399170237),(886,1139542110049198132),(890,1031425481684066356),(891,8389402656),(892,140754468692020),(893,1098981675520647220),(895,279807395833728110513388732462),(897,1071983720276877513),(900,139100570148916),(927,1531279404146696212),(934,6653437517734143558468562321473542),(935,13134590742768994590756),(939,14094969864054763257903),(948,60479716868155),(963,309519165997544756919495245870),(990,102762605791361157845647366),(996,210014908981327),(999,25636487227),(1002,25636610142),(1006,3416421),(1009,3383607),(1013,3416445),(1014,210014909112423),(1015,25638125662),(1017,27716730967),(1018,2539573),(1019,3383679),(1020,87),(1021,4612194981816908349520),(1022,153936526999559),(1027,208919893876828),(1029,29319919442340773223342088),(1031,309517049787010571166598676524),(1032,3416405),(1033,3579091739247663906836),(1035,74357793388417197140197542),(1037,153936527368209),(1040,712742),(1041,532533),(1042,1010193228122389529720215117890),(1043,25636610158),(1044,109960827437065),(1046,14462706768234515324934),(1050,1139544861982810300),(1053,262470492037476332793191841836),(1055,991319),(1057,13134644792563942072388),(1059,25636380763),(1060,208923115626621),(1061,210014305050718),(1063,1153060609002676412),(1067,123314603042287727034376258),(1070,25636356147),(1073,72846562326919316090921136),(1074,9003096605238333579428),(1076,4362469384),(1077,208915598770236),(1082,175928370536496),(1083,3449161),(1084,21475369008),(1086,67076517937190),(1089,95668719894569),(1091,18790637576),(1092,138554371768461),(1099,208915598770268),(1104,4949482416688577839821780371325020),(1105,3514697),(1107,175929444278313),(1108,1531279404817858633),(1109,229256563826765),(1111,1477220814650114089),(1116,59152937974807478921969944492704645156),(1117,1711498158918287452),(1130,23623114832),(1133,35737349390356),(1138,157236471537678),(1139,991329),(1140,1333105625097642022),(1147,4362387464),(1148,18791702536),(1149,7416248718502241697832),(1151,13134568224772870938629),(1155,68727597662268),(1159,8389599326),(1171,1135032463845720133),(1172,8892344075504718577857),(1174,37480611392548597437677612),(1181,18790744083),(1185,2891870),(1187,6510305312),(1189,2539539),(1190,1753208),(1193,2539603),(1195,6174277652),(1201,51509735027119074660946957828498800644),(1202,1603340847884836937),(1203,1711436585461653596),(1205,1878060425154437193),(1206,1477236208484032553),(1208,1612345298024800335),(1209,25636356155),(1210,23623114844),(1217,2271892346101135253292025345753104),(1218,13429788193594314162225),(1219,1603340847884836932),(1220,170428396429350),(1221,91884819155575961547014160),(1224,210014305001551),(1226,18790744069),(1233,991270),(1235,1878069772278186061),(1238,10773348927599706152964),(1240,1441220604597854240),(1243,1333121018260430853),(1246,1007737),(1250,13208377720165357969481),(1256,8389599342),(1261,18790817809),(1262,9335178535360133865660),(1264,153938137980948),(1269,25636577390),(1270,18791014408),(1280,8121016361),(1285,20804591657),(1286,210015110439015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4142a7839102c9 0x20443f587f7074a 0x90c04585ab0b52 0x14dc05685970496) (w 0x25c3ba87cd0f16 0x243e8878b0612 0xee43a981b7035e 0x2c0c1408b835e)) (q (w 0x60e005826a82cb 0xcf20dbc00b05a5 0x2c00f41db8016 0x776005825c803f) (w 0x5f2074c00b01d1 0x2c009417d8016 0x4642c181d48017 0x1664017894b0ffa))) (q (q (w 0x190c31c85f90b66 0x165c0fc82ad0752 0x762009c537015a 0x1fd416a85f10802) (w 0x1dd43e285370026 0x1e2c2cb824b09ae 0x243e88097015a 0xee43a9808b035e)) (q (w 0x2ca009c823035e 0x2532017c163028e 0x243a940138026 0xdcc006408b8fa2) (w 0x1bc0358018812f 0x4e050801280df 0x2863ce80090e89 0x1f04056c60d01fd)))) (q (q (q (w 0x46629486a90ea2 0x25a0a3c0a10f1d 0x243bf409786fa 0x126c4c341af8e86) (w 0x4ec43141a7834e 0x7661dc874483ab 0x19a028c0510e89 0x6ac08441df84d2)) (q (w 0x57e009815e8213 0x4840b241e582ca 0x79e25d81ba8243 0x2020f4c06511ed) (w 0x1102040c01304b6 0x65c0c741ed8d76 0x1fdc354860d0006 0x2420f7c52d0d3a))) (q (q (w 0x4c026882902e2 0x7c6287878a8123 0x14940ca804903d9 0x12600980c30166) (w 0x32034c0690131 0x1c0c15c84cf03ca 0x1bec01480188133 0x2cc023801304da)) (q (w 0x52c0b5813b02c6 0xa600985250186 0x482020c3f10081 0x1ac10080b30092) (w 0x14941368157042a 0x4c0b5814f0186 0x1294102819a808f 0x14941e783d70fa2))))) (q (q (q (q (w 0x126009814b0186 0x20443f588bb01dd 0x1aec450406b8026 0x15c3a940ef8426) (w 0x1263e680490052 0x20c1df806d00d1 0x2140ed86e103c2 0x1bd4052812b0032)) (q (w 0x15840ce817b042a 0x81438488350a16 0xf3c1eb87d1094a 0x1a600984070a4a) (w 0x1b6009852501dd 0x9d40a4806900ad 0x1a647380490f9a 0xf3c1eb808f0fa1))) (q (q (w 0x21631487bc8107 0x1d4c136808312e9 0x1efa047c0130f9a 0x44c0d689a709da) (w 0x211c41387c90972 0x154c3cd848d0322 0x10ac29b83f30a9e 0x1f343a9826d0106)) (q (w 0x1fac32f85f90fa2 0x23c32987f70caa 0xc473804900d2 0x19c1df40498026) (w 0x1d4c024801304da 0x239c3e6840700d2 0xfe424389e08093 0x1f4410286e7014a)))) (q (q (q (w 0x101c2bd83cf07ae 0x30c02b80130ea6 0x19e009875309ae 0x19c023c4d7008d) (w 0x1fba033c04911ce 0x2ec08385a90fc6 0x1a63e280e707f2 0x21742da80c7013d)) (q (w 0x41c4a3885712e6 0x29c07384b707f2 0x1243e2800300d2 0x1102033c8e700ce) (w 0x4c29284450022 0x12403381f08023 0x7d410d404991ce 0xd400985250022))) (q (q (w 0xcea008c0130a4a 0x19e4a180dd0b52 0x1b2034c1250425 0x1b629b858f047a) (w 0x16b432d805f0081 0x10607986070c16 0x17e009852500d1 0x852034c01304d9)) (q (w 0x4c10d40838026 0x27e0098212811f 0x46a063c01304a1 0x4c29140ef8026) (w 0x44e0098524820f 0x96a08dc0130401 0x4c08e41218026 0x496009812c823b)))))) (q (q (q (q (q (w 0x9ba095c0130409 0x4c356412d8026 0x55e0098182829f 0x1b3a0bdc0130d75) (w 0x4c49641838026 0x65600986ec8323 0x1842011c0130045 0x4c007419b8026)) (q (w 0x676009838a801f 0x26b20edc0130df1 0x4c1e841e18026 0x7c6009835e83db) (w 0x1bea0fac0130af1 0x4c38441f98026 0x67e009819e83f7 0x3a20d6c0130359))) (q (q (w 0x4c11a40e98026 0x2c600980b08403 0x5f2015c0130055 0x4c03a417d8026) (w 0x2a600980a880eb 0x68208fc013023d 0x4c06141a18026 0x5ae009816a8187)) (q (w 0xfa060c0130181 0x4c081403f8026 0x49e00981268207 0x362005c0130015) (w 0x4c00a40d98026 0x57c0d181648027 0x6b42678164802b 0xe641e642038402)))) (q (q (q (w 0xf6c00a883a840b 0x225c23683dd001a 0x1f5424684a70686 0x1fac3fb81ad0d06) (w 0x1a7c34e84b90c1a 0x44c29689d10d52 0x14dc10084290006 0x220a00ac5270546)) (q (w 0x81e22c804b0bd2 0x124296818b0d51 0x30c194877e8413 0x1d1c0be81df021e) (w 0x14b435485d50412 0xc0a2417d8092 0x1e9c0be87ab0f46 0x282c01441458092))) (q (q (w 0x1aa42fc81450e8e 0x51602487a70a5a 0x57c2b0832b0019 0x122410181210a86) (w 0x1e3c25282a30a4e 0x12408987f90f56 0x44c04c41218852 0x149c15182010852)) (q (w 0x26240c681f48133 0x220c43581530346 0x12c22c848d0266 0x149c2318429035a) (w 0x1aa42ea85f90422 0xa404c877f00ca 0x4843d180150e8e 0x124296869f0fd6))))) (q (q (q (q (w 0x1243d381450f42 0x1243d480490662 0x2662b880d8802b 0x183413a819d009d) (w 0x1a743fb81970d52 0x2643e880150a5a 0x11fc0c7404f802a 0x14b435489d10c1a)) (q (w 0x56c06d40d98006 0x48626384c50602 0x394112813d02b9 0x17e43f58683028b) (w 0x209c36486c10d86 0xc1ed83d30242 0xee43c587c50a6e 0x48600a804f01b2))) (q (q (w 0x29c03081eb11ed 0x255c43c89b10492 0x1aa030c0e50b1e 0x29e29b87eb100e) (w 0x162431b881b06d9 0xba417582af0552 0x4cc09f844d0122 0x2463c580490006)) (q (w 0x1f14001809b00c1 0x1b0402780d90f16 0x13c1dc8121014e 0x26e00a80c30296) (w 0x209c26280910449 0x1fdc43b85ad1296 0x26c30186070fc6 0x5402780d90772)))) (q (q (q (w 0x129c0af869a8123 0x149c066886502ca 0x1efc21482010546 0x36404dc0c30226) (w 0x1f42027c04f0122 0x80a048ca01033a 0x1f4425285710102 0x20604881ef0f7e)) (q (w 0x24600a804f01b2 0x4e41dc81e90f15 0x29e00a804f0122 0x16a4407840101b9) (w 0x27b40ac81350386 0x394090c8f710d2 0x19404087c50006 0x12a09fc3b90f16))) (q (q (w 0x6f400c86c90506 0x8f4124812503f2 0x10a4089858f00da 0x118c293813f01ca) (w 0x2443e280a70f7e 0x13c04082750292 0x1fe4044404b802a 0x13c06c86da809f)) (q (w 0x12c4a6804b002a 0xbc0da81628097 0x13e0b5813b03aa 0xb92036c0290ea9) (w 0x3542268181022a 0xfec11281010126 0x1a7c3f587430702 0x1fdc2b486a71146))))))) (q (q (q (q (q (q (w 0x17e44a585370d3a 0x131423f852d0d52 0x2124278408193a2 0x15dc0b5813b00be) (w 0x30c4e884b90102 0x14b434f87eb0296 0x1ae11e806a80bf 0x2063f583d3007a)) (q (w 0x1ae29b806b120d 0xee4036800300bd 0x17e00a804b0132 0x27441a181090449) (w 0xf6c02f85370ad2 0xc29b808100d6 0x1a7c2fc814b0186 0x1aa4036869d0fee))) (q (q (w 0x5402580990a5a 0x13c20f81b280bf 0x4ec2258163005e 0x1d4c04d857702d6) (w 0x12c061814b00be 0x1004342402f802a 0x27ac4a58137026a 0x17e411287ef00b2)) (q (w 0x1a743fb86a90b66 0x2804017404f8a5a 0x17e001802f009e 0x16fc13985e51315) (w 0x7840c3859d0152 0x16403488f9021e 0x16c4370832902aa 0x17d42fb80e30afe)))) (q (q (q (w 0x44c21582250bde 0x1e2c09c80650aee 0x17c02587530772 0x8e2035c02f002a) (w 0x147c18980d30766 0x133c0b2815f0d36 0x44c03480fb040e 0x118c10084290aee)) (q (w 0x1ac3df85270546 0x17c0258753005e 0x20fc028402f802a 0x17c410879a80bf) (w 0xbc30f80290272 0x1432035c0150096 0x15bc37084b90712 0x19242d486c713b6))) (q (q (w 0x15dc1ff83ad0fe6 0x1e6c3df838f08c6 0xa400486db0a6e 0xbc02f806b0c3e) (w 0x46400ac0150096 0xa600a87cd04ea 0x5ac03486cb0105 0x17e408980c3005f)) (q (w 0x12e3e6852d0d52 0x1f340258a01009d 0x5400180290ea2 0x12410487a8802b) (w 0x1e840f387a88053 0xa43a380470026 0xa6024801509ae 0x1e82023c28b0029))))) (q (q (q (q (w 0x268c099813908ca 0x1243d480490052 0xd0c0fe80f08097 0xfec02c894b026e) (w 0x8943f782210376 0x1fdc35485b30bf2 0x14a435286930d3a 0x1dfc3d1800300bf)) (q (w 0x12401480150096 0x1241b480490f52 0x52025c3b90053 0x2094270406b83ce) (w 0x27740e8848d0c52 0x183400e406d8256 0x1ee400a85310d52 0x8f40bd401d80d6))) (q (q (w 0x1fac089803d0216 0x74017874a807b 0x14c435485f900d6 0x1b200ec0c30226) (w 0x17c42fa88110d26 0x3941108401064e 0x13fc42584bb0f8a 0x1fb429e84fd0a6a)) (q (w 0xbe3e880090ea6 0x1efc02480030226 0xa400a804b0f16 0x9e40a2406b803a) (w 0x1b1430685f90d26 0x1ac036c6c90d86 0xc3e880090ea6 0x1e2c3df84bb0f8a)))) (q (q (q (w 0xa400a804b003a 0xb94211849880d7 0xd5416389c5015e 0x1b0c33a88770226) (w 0x1fb2040c6c50d26 0x12ec3e2800300da 0x1aa036c0150a6e 0x743df8015141a)) (q (w 0x203c3c3822a8113 0x354062809c8123 0x16040394093874e 0xe4c1cd829b0a8e) (w 0x2440b6811d0126 0x17043158227027a 0x214314859f0bb2 0x20443f581050602))) (q (q (w 0x1154034808303ee 0xf443b86750d26 0x1b1436380810bf2 0x22436486c10d86) (w 0x14dc036875302d6 0x1efc3c584bb00d6 0x10ac025801d0f8a 0x30c00a80030226)) (q (w 0x59408d808e803b 0x17e422e81ba807b 0x53429385290d52 0x1a6a025c01d0852) (w 0x116416d814303ca 0xf2035c52708ae 0x6a01ec1950286 0x1ac01e88170362)))))) (q (q (q (q (q (w 0x149c02587d1002e 0xcb415f802d006a 0xee408980c30882 0x68400a84d70052) (w 0x5e00e8429029a 0x1b242a8864b0049 0x17c42fc83db0fd6 0x1d4c10f801110fa)) (q (w 0x7dc09982370f8a 0x1bac0b9819f102e 0x5c2a48537096a 0x11040d0848d065a) (w 0xee40a680350026 0x30c00e84290a4e 0x5426b80030226 0x4e02380118052))) (q (q (w 0xee43c5806510d1 0xa40088015039a 0x6bc3c640138026 0x8940b381d6802f) (w 0xaaa00dc29d137a 0x65c02f401d86aa 0x5c001869d0fee 0x4c00a852b0772)) (q (w 0x22c01480110092 0x1efa012c0290026 0x16415b402d8b9e 0x14140ff89a700be) (w 0x1ee44d18221026e 0x10ac48780a30802 0x16cc2fc85370006 0x14bc34f88110d52)))) (q (q (q (w 0xd60088025002a 0x141409b89a7056d 0x8944a5840100b2 0x204429b890f0442) (w 0x1aa42fc85b30f0a 0x44012852f0d3e 0xa41dc842b0006 0x174157874c807b)) (q (w 0x18ac30b801b0002 0x274420083fb08fe 0x112c01e8105121e 0x20443f588a3006a) (w 0x1a7c34e86a70bf2 0xc215852f0d52 0x5401280110756 0x40e780288003))) (q (q (w 0x9429b802c8037 0xb600880150002 0x1d400782050031 0x1acc07e80690162) (w 0x18c16e82db0dc2 0x12e43c380d508c2 0x4cc09b840107f6 0x209c32581f703fa)) (q (w 0x884112894b0faa 0x152426b87e30fee 0x3e3e285270a6e 0xff412a817f08f5) (w 0x2e43ea86c90bf2 0x164a01ac6290b06 0x17c408785bd0216 0x154112815303da))))) (q (q (q (q (w 0x1643458035026e 0x186c3468887017a 0x3c35785a90b9a 0x14dc00181130856) (w 0x1f142148015004a 0x4c3a980650052 0x6c0088001005a 0x1e540c980508003)) (q (w 0x40148003107e 0x3c000894c801f 0x3e47387528003 0x5d4010854302c9) (w 0x460008107022e 0x14b435480ed0315 0x5611e81828027 0x5e43e480b711c9))) (q (q (w 0xcc1d089830076 0x24ec4f08995011a 0x16a4332887513da 0x251c25b80dd0c06) (w 0xc1ea83cf01e6 0x4ac09687b50f8a 0xfe400083d70fa2 0x239200dc7a900ae)) (q (w 0x25c2dd809500fe 0x1b8403886c90022 0x4ac26b80f50ad2 0x1b4429a83f903b6) (w 0x1f44095850b029e 0x426b83cf07ae 0x6c26b857b00ae 0x19a008c7a90f16)))) (q (q (q (w 0x2594265401b8f8a 0x1f743fb816f0f9e 0x6242d585a9018e 0x9f413d8053130a) (w 0x183c2ff867f0d12 0x6c1fa856b0082 0x1ed43e283d707aa 0xc02b800101e6)) (q (w 0x8c3d480110a1e 0x4600080130f52 0x3e008800f0e8d 0x2c400c8127013d) (w 0x4e05280c08023 0x1cfa00cc4cd00f5 0xdc417a401b8192 0x2cc0db800d024e))) (q (q (w 0x15cc01b862703b6 0x5ac0fd806f0276 0x22ac18f40218002 0x8840fe85030d3e) (w 0x6ac3f783fb0802 0x89434e87f713d6 0x9629686a90bf2 0x943d5801303a1)) (q (w 0x7dc282840107f6 0x1d7c3cf82210fde 0x204435485f90f46 0x14b434e87f70d3e) (w 0x239c007816b0002 0xa600080228027 0x17e43af8a0b009d 0x155a016c52b0d52)))))))) (q (q (q (q (q (q (q (w 0x13041fd850303fa 0x16412a89bd0c96 0x17e40dd87ef0442 0x1a7c3ee86a90b66) (w 0xb4295869d0fee 0x43cf87a30ebe 0x1bda009c0130052 0x4c3e887a901ce)) (q (w 0xfe4156880a8053 0x1e2c07086e11052 0x15cc01080e90bda 0x5ac13487a90f6a) (w 0x3dc02240218002 0x3ac1a886e10252 0x6a4309402d91aa 0x89c06f89911096))) (q (q (w 0x194c2fc85bb0fee 0x1f143ba802d0cbe 0xf3c2b086d10072 0x7ec00887cd020e) (w 0x14d427f816b04d2 0x2644180402d8002 0x20443fb83a30566 0x204c32a86530c52)) (q (w 0x1f143ba802d082a 0x4401c87cd0f6a 0x13f40b5826903f6 0x39c1fc80010a7a) (w 0x4c3cd80210f52 0x8c2016c00f0052 0x1fc1a886e10252 0x196c06f88d501d6)))) (q (q (q (w 0x15a436486c70b76 0x1f3447d80e70067 0x9a40fd8011000e 0x134019400782d6) (w 0xab41b080e70c82 0x1ea43da80070f16 0xfe400080210f9a 0x4c3cd87a9005a)) (q (w 0x1ea40118029001e 0x25aa003c0010026 0x1f5401386c10a9a 0xce4339400f8a6e) (w 0x9242a6880f058e 0x4615684250482 0x181c24e87e30289 0x4413d84e90c06))) (q (q (w 0x39429b80b5001e 0x4600a863a801f 0x1aa2003c7f9000d 0x4e3d78531015a) (w 0x400380090e92 0x43db80010f6a 0x4e0008012802b 0x400383b90f21)) (q (w 0x1b6413085ec8043 0x28042bb816b0702 0x843c080130e92 0x8e00080070f66) (w 0x2a013c3b9000d 0x15243b1804f01f6 0x1c2bb87ad002a 0x1d2401080010f66))))) (q (q (q (q (w 0x1ed400080230026 0x20ea005c7f90002 0xf642a74013834e 0x6ec23f8024802b) (w 0xbe445440218006 0x140c282840107f6 0x1c20382210fde 0x204435485f90006)) (q (w 0x1a743fb869f0fba 0x65c00bc0170a56 0x1fdc0f78007080e 0x9c005852b0d3a) (w 0xef400981b88047 0xfec0d5850303fa 0x894110847f0802 0x17e400181bb121e))) (q (q (w 0x1a7c3f587dd0d52 0x4e29b800b0a56 0x33c00f40238046 0x5ac2bb80fb00d2) (w 0x1d1200fc0070276 0x51a012c02303de 0x101c01282750026 0x206a009c023000e)) (q (w 0x1efc37089650cda 0x123405580cd0d7e 0x213c0ee82ef0a22 0xfa409581f1007e) (w 0xee43c58571025a 0x4c404140238fa2 0x7c428d81490336 0x4004812b0206)))) (q (q (q (w 0x1f44096800b0046 0x243a980070026 0x1e6c00380130fa2 0x57430340238026) (w 0x2d400a8061093a 0xc29b800b001e 0x20ec407831c801f 0xd5c0d281c71022)) (q (w 0x23dc43485ab08be 0x1b84414881b0cee 0x3940ac87c50006 0x4ba00ac78b055a) (w 0x1ae42d482490fee 0x9629b88db0176 0x59400680cb01a1 0x13cc26784cd02ae))) (q (q (w 0xc41c1888900ee 0x3e40b8838902d2 0x1fdc0c2400d8002 0x21a42d585a90fd6) (w 0xa629b800b13da 0x222435984cd09e5 0xa40268031001a 0xe240b88025014a)) (q (w 0x1efc0b48015010e 0x1f142a48007001e 0x56400580270f16 0x4011801301ca) (w 0x27b400885aa801b 0x1f1400182ad0242 0x39413a814900ca 0x1e2c00680130016)))))) (q (q (q (q (q (w 0x360098023004e 0xba428283370035 0x20443f186210442 0x4dc2d585a90b5e) (w 0x17bc05f84130cee 0x1cfa007c2ad00ca 0x16a440887e312a6 0x2aa008c0bd0b56)) (q (w 0xe2449480d700f2 0x13e200ac06901f6 0x1acc16c81230032 0x1a42ce8177002a) (w 0x7cc00383890aee 0x1b8400880a50002 0x1942a4800f01c6 0x1e2c0068753003e))) (q (q (w 0x4c0058023004e 0x1409c882c8017 0x1600189b702aa 0x2e00580130f35) (w 0x1fe400580130f99 0x36310896c8017 0x1b0a007c1110e9d 0x724017801382ba)) (q (w 0x1f1400180e510f2 0x1e2c0038407025a 0x2c25d81c5027a 0x1bfc47f8962802b) (w 0x13fc29e84351172 0x252c4e287ed0f9e 0x19c43fb87dd0d26 0x180c30286090fc6)))) (q (q (q (w 0x10940e2813d002a 0x1ed4001800b0976 0x56000878b0f8a 0x6fc21d805b01dd) (w 0x19bc26e84db05da 0x6643e786250c86 0x57436182ad0322 0x2c0e480e50382)) (q (w 0x1ed4001887901b6 0x9c000878b0f8a 0x544112401983de 0xfa40bc80e50c96) (w 0x16b44a582ad0256 0x181c3f187f70fba 0x5400c86030c0a 0xc00580270f16))) (q (q (w 0x1c3e8812d0f6a 0x2a00ac00103de 0x141674019914e 0x252c474801d026e) (w 0x1f8c43b85d10d26 0x6430186070c12 0x734013878b00ca 0x2c0f787b5002a)) (q (w 0x5606c80058002 0x72c0e08013104d 0xc3407289b110f2 0x9c3c583df0016) (w 0x400587b50f8a 0x259c1ee81ca8027 0x1fdc3f588270c46 0x123c29b86030c0a))))) (q (q (q (q (w 0x1ed43e280130016 0x40018005002a 0x18343ca80fe800b 0x143cd852b0d52) (w 0x1edc0048748800b 0x76400b40138002 0x101c0cb80050026 0xee44934015800e)) (q (w 0x7f41fd86ff0866 0x1fbc26184c10a06 0x17e400181bb0442 0x1fdc34f87dd0d52) (w 0x4c005852b0d3a 0x5400080070012 0x14ac34e87f70142 0x140458007000a))) (q (q (w 0x28c0054009800e 0x10c1cb40138012 0x151c0e98141017a 0x7f431587870b96) (w 0xfec20080b91296 0x88411287ef0c96 0x1aa42d985f90a6e 0x1a9c451869d0fee)) (q (w 0x1a7c3f58811020a 0x243d7800b0a5a 0xc01387810002 0x2401080010026) (w 0x9c02f87808027 0x4c001800b0f5e 0x8400440138002 0x43da40138026)))) (q (q (q (w 0x5600287528003 0x5e21a87cf0219 0x7d200cca0d0015 0x10d4299839b0ed2) (w 0x1f743f586931086 0x1f1400c86c10d8a 0x405a84250976 0x5a00cc5370016)) (q (w 0x1fdc334869312e2 0x1abc35a86b70ce2 0xb8400c89670ff6 0x421284bb0f8a) (w 0x24200bc00b000a 0x1a3c36086b70f9e 0xac1e9866b081a 0x1e2c0b08965055a))) (q (q (w 0x14dc25d80b5002e 0x5ac0058001091e 0x151c03e40178f8a 0x171c112894b0282) (w 0x1b04206862b0eae 0xf6c2f8861d0d1e 0xab41ef802b07a6 0x1f1400b80270f16)) (q (w 0xc29b801502d6 0x2c0098001091e 0x78c00540158012 0x17d426e800c802f) (w 0x18a409b82250b36 0x19400880b9104e 0x1f5400583df07b6 0x9c3c580030f8a))))))) (q (q (w 0x2400980150002 0xd5408f80c88007 0x21dc007896d115e 0x17e43ee84170b16) (w 0xc36486c10d86 0x5c013878b055a 0x4c00080150f8a 0x60058009000a)) (q (w 0x40028051000d 0x3fc80010f36 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h27 h28 h42 h44 h52 h58 h59 h63 h64 h78 h91 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1268 121),(R u63 (R u15 Z2402 15) 63),Z3613⟩,⟨(R Z323 u5 5),Z1637,(R u37 (R u21 Z2719 21) 37),Z3817⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4010⟩,⟨(R u85 Z1073 85),Z2052,Z3319,Z4106⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59),Z2485,Z3656⟩,⟨(R u65 Z449 65),(R u101 (R u65 Z1698 65) 101),Z2777,Z3860⟩,⟨Z908,(R u37 Z1911 37),(R u121 Z2977 121),(R Z4031 u124 124)⟩,⟨(R u85 Z1112 85),(R u42 Z2135 42),Z3384,Z4134⟩⟩,⟨⟨(R u1 Z100 1),Z1504,Z2589,Z3713⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R Z1762 u106 106),(R u63 Z2814 63),Z3882⟩,⟨Z959,(R u37 Z1970 37),(R u121 Z3137 121),Z4066⟩,⟨Z1191,Z2276,Z3495,Z4154⟩⟩,⟨⟨(R u12 Z159 12),(R u78 Z1538 78),Z2646,Z3769⟩,⟨Z777,Z1818,(R (R Z2880 u52 52) u64 64),(R Z3915 u124 124)⟩,⟨Z1036,Z2028,Z3209,Z4086⟩,⟨Z1218,(R u78 Z2359 78),Z3545,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1305,Z2437,Z3617⟩,⟨Z359,Z1652,(R u101 (R u85 Z2745 85) 101),Z3824⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),(R u121 Z2930 121),Z4017⟩,⟨(R u21 Z1078 21),Z2057,Z3327,Z4110⟩⟩,⟨⟨(R u65 Z63 65),Z1431,(R u121 Z2516 121),Z3663⟩,⟨(R u42 Z469 42),(R u42 Z1723 42),Z2792,Z3864⟩,⟨Z924,(R u101 Z1934 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4037⟩,⟨(R u21 Z1141 21),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3432,(R Z4138 u124 124)⟩⟩,⟨⟨(R u65 Z118 65),Z1515,Z2593,Z3722⟩,⟨(R u78 Z651 78),Z1772,(R u63 Z2826 63),Z3886⟩,⟨Z989,(R u101 Z1987 101),Z3158,Z4071⟩,⟨Z1197,(R u37 Z2290 37),Z3505,Z4158⟩⟩,⟨⟨Z174,(R u78 Z1542 78),Z2679,Z3778⟩,⟨(R u15 Z785 15),(R (R Z1842 u44 44) u52 52),Z2889,Z3988⟩,⟨Z1041,Z2033,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4090⟩,⟨Z1223,(R u78 Z2371 78),Z3566,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1314 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3632⟩,⟨Z378,Z1657,Z2765,Z3828⟩,⟨Z896,(R u101 Z1901 101),(R u121 Z2935 121),Z4022⟩,⟨(R u21 Z1085 21),(R u57 (R u42 Z2070 42) 57),Z3333,Z4125⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1455 21),Z2560,Z3670⟩,⟨(R u78 Z491 78),Z1728,Z2797,Z3874⟩,⟨Z932,(R u101 Z1939 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4042⟩,⟨(R u85 Z1159 85),(R (R Z2196 u11 11) u59 59),Z3437,Z4143⟩⟩,⟨⟨(R u12 Z149 12),(R Z1525 u14 14),(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨(R u78 Z720 78),Z1791,Z2842,Z3904⟩,⟨(R (R Z1011 u28 28) u52 52),Z2011,(R (R Z3180 u58 58) u64 64),Z4075⟩,⟨Z1202,(R u42 Z2330 42),Z3510,(R Z4165 u124 124)⟩⟩,⟨⟨Z186,(R u78 Z1546 78),Z2686,Z3784⟩,⟨(R u12 Z795 12),(R u108 Z1852 108),Z2907,Z3994⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2043,Z3304,Z4095⟩,⟨Z1227,(R u15 Z2386 15),Z3574,Z1227⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1338,(R (R Z2461 u44 44) u64 64),Z3651⟩,⟨Z404,(R u37 (R u1 Z1672 1) 37),Z2769,Z3835⟩,⟨Z903,(R u37 Z1907 37),(R u121 Z2940 121),Z4027⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),Z3339,Z4129⟩⟩,⟨⟨Z88,(R u85 Z1490 85),(R Z2566 u58 58),Z3707⟩,⟨(R u12 Z576 12),Z1750,Z2806,Z3878⟩,⟨(R u27 Z945 27),(R u37 Z1960 37),(R u57 Z3111 57),Z4046⟩,⟨(R u85 Z1170 85),(R u108 Z2254 108),Z3465,Z4148⟩⟩,⟨⟨(R u12 Z155 12),(R u78 Z1532 78),Z2642,Z3761⟩,⟨(R (R u15 (R Z745 u11 11) 15) u31 31),Z1800,Z2862,Z3910⟩,⟨Z1016,Z2019,Z3205,Z4080⟩,⟨Z1213,Z2343,Z3519,Z1213⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2699 u124 124),Z3810⟩,⟨(R u78 Z818 78),(R u37 Z1874 37),Z2911,Z4002⟩,⟨(R u85 Z1064 85),Z2048,(R (R Z3313 u124 124) u127 127),Z4099⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u63 (R u15 Z2392 15) 63),Z3579,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z1271 121),Z2409,Z3614⟩,⟨Z332,Z1647,(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),(R u57 Z2927 57),(R Z4011 u124 124)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2053,Z3321,Z4107⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2488,Z3658⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1703 65) 101),Z2778,Z3861⟩,⟨Z920,(R u37 Z1913 37),(R u121 Z2979 121),Z4032⟩,⟨Z1129,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3388,Z4135⟩⟩,⟨⟨(R u1 Z104 1),Z1507,Z2590,Z3715⟩,⟨Z618,(R Z1763 u106 106),(R u63 Z2815 63),Z3883⟩,⟨Z969,(R u37 Z1972 37),(R u121 Z3138 121),Z4067⟩,⟨Z1193,(R u37 Z2278 37),Z3496,Z4155⟩⟩,⟨⟨Z160,Z1539,Z2674,Z3773⟩,⟨(R u15 (R u12 Z782 12) 15),Z1819,(R (R Z2881 u52 52) u64 64),Z3916⟩,⟨Z1037,Z2029,Z3210,Z4087⟩,⟨Z1219,(R u78 Z2365 78),Z3546,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1310 u28 28) u58 58),Z2439,Z3618⟩,⟨Z370,Z1653,(R u101 (R u85 Z2746 85) 101),Z3825⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),(R u121 Z2931 121),Z4019⟩,⟨(R u21 Z1080 21),Z2059,Z3328,(R Z4111 u124 124)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2541,Z3665⟩,⟨(R u42 (R u12 Z474 12) 42),Z1724,Z2793,Z3866⟩,⟨Z927,(R u101 Z1936 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4038⟩,⟨(R u21 Z1142 21),Z2170,Z3433,Z4139⟩⟩,⟨⟨(R u65 Z130 65),Z1518,Z2594,Z3742⟩,⟨(R u78 Z654 78),Z1775,Z2829,Z3899⟩,⟨Z990,(R u101 Z1995 101),Z3166,Z4072⟩,⟨Z1199,(R u101 Z2311 101),Z3506,Z4159⟩⟩,⟨⟨Z177,(R u78 Z1543 78),Z2680,Z3780⟩,⟨(R u15 Z786 15),(R (R Z1843 u44 44) u52 52),Z2897,Z3989⟩,⟨(R u21 Z1044 21),Z2034,(R (R u63 (R Z3235 u31 31) 63) u64 64),Z4091⟩,⟨Z1224,(R u78 Z2375 78),Z3569,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1335,(R Z2457 u44 44),Z3635⟩,⟨Z379,Z1658,Z2766,Z3829⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4024⟩,⟨(R u85 Z1103 85),(R u57 (R u42 Z2074 42) 57),Z3334,Z4126⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1456 21),(R (R Z2562 u52 52) u58 58),Z3689⟩,⟨(R u78 Z502 78),(R u42 Z1729 42),Z2802,Z3875⟩,⟨Z936,(R u101 Z1941 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4043⟩,⟨(R u85 Z1166 85),(R u108 Z2197 108),Z3439,Z4144⟩⟩,⟨⟨(R u12 Z150 12),Z1527,(R (R Z2618 u52 52) u59 59),Z3758⟩,⟨(R u78 Z721 78),Z1796,(R Z2856 u127 127),Z3905⟩,⟨(R (R Z1013 u28 28) u52 52),Z2016,(R (R Z3181 u58 58) u64 64),(R Z4076 u124 124)⟩,⟨Z1203,(R u42 Z2335 42),Z3512,Z1203⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R (R (R Z1605 u79 79) u91 91) u127 127),Z2689,Z3786⟩,⟨(R u12 Z796 12),(R u108 Z1861 108),Z2908,Z3998⟩,⟨(R u85 Z1060 85),Z2044,Z3305,Z4096⟩,⟨Z1228,(R u63 Z2388 63),Z3575,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1339,(R u108 Z2468 108),Z3652⟩,⟨Z405,(R u37 (R u1 Z1677 1) 37),Z2770,Z3854⟩,⟨Z904,(R u37 Z1908 37),(R u121 Z2941 121),Z4028⟩,⟨(R u85 Z1108 85),(R u42 Z2122 42),Z3341,(R Z4130 u124 124)⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1493 85),(R (R Z2567 u52 52) u58 58),Z3708⟩,⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),Z1754,(R u63 Z2811 63),Z3879⟩,⟨(R u27 Z953 27),(R u37 Z1961 37),(R u57 Z3112 57),(R Z4047 u124 124)⟩,⟨Z1182,(R (R u108 (R (R Z2273 u76 76) u106 106) 108) u124 124),Z3467,Z4149⟩⟩,⟨⟨(R u12 Z156 12),Z1533,Z2643,Z3762⟩,⟨(R (R u15 (R Z747 u11 11) 15) u31 31),Z1808,Z2863,Z3911⟩,⟨Z1022,Z2022,Z3206,Z4083⟩,⟨Z1214,(R u42 Z2346 42),Z3521,Z1214⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2700,Z3811⟩,⟨(R u78 Z819 78),(R u37 Z1875 37),(R u57 Z2923 57),Z4004⟩,⟨(R u85 Z1065 85),Z2049,(R (R Z3315 u124 124) u127 127),Z4100⟩,⟨(R u57 Z1242 57),(R u63 (R u15 Z2398 15) 63),Z3598,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,Z2413,Z3615⟩,⟨Z336,Z1650,(R u101 (R u85 Z2736 85) 101),Z3821⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R u57 Z2928 57),(R Z4012 u124 124)⟩,⟨Z1076,Z2054,Z3322,Z4108⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59),(R u57 Z2490 57),Z3660⟩,⟨Z459,(R u101 (R u65 Z1704 65) 101),Z2790,Z3862⟩,⟨Z922,(R u37 Z1914 37),(R u121 Z2981 121),Z4035⟩,⟨(R u21 Z1130 21),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3399,Z4136⟩⟩,⟨⟨(R u65 Z115 65),Z1511,Z2591,Z3716⟩,⟨(R u15 Z630 15),Z1765,(R u63 Z2823 63),Z3884⟩,⟨(R Z983 u91 91),(R u37 Z1974 37),(R u121 Z3150 121),Z4069⟩,⟨Z1195,(R u37 Z2284 37),Z3500,(R Z4156 u124 124)⟩⟩,⟨⟨(R u12 Z161 12),(R u78 Z1540 78),Z2676,Z3775⟩,⟨(R u15 (R u12 Z783 12) 15),(R (R Z1839 u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z3982⟩,⟨Z1038,Z2030,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4088⟩,⟨Z1220,Z2369,Z3547,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1311 u28 28) u58 58),Z2444,Z3619⟩,⟨Z372,Z1655,Z2753,Z3826⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),(R u121 Z2932 121),Z4020⟩,⟨(R u21 Z1081 21),Z2064,Z3330,Z4112⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2548,Z3666⟩,⟨(R u42 (R u12 Z475 12) 42),(R u42 Z1726 42),Z2794,Z3868⟩,⟨Z929,(R u101 Z1937 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4040⟩,⟨(R u85 Z1156 85),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3434,Z4141⟩⟩,⟨⟨Z141,(R Z1521 u14 14),Z2613,Z3746⟩,⟨(R (R Z670 u69 69) u79 79),Z1787,Z2838,Z3900⟩,⟨Z995,(R u101 Z1996 101),Z3178,Z4073⟩,⟨Z1200,(R u101 Z2322 101),Z3508,(R Z4162 u124 124)⟩⟩,⟨⟨Z180,Z1544,Z2683,Z3782⟩,⟨(R u15 Z787 15),(R (R Z1844 u44 44) u52 52),Z2903,Z3991⟩,⟨(R u21 Z1046 21),Z2035,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4092⟩,⟨Z1225,Z2382,Z3570,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1336,(R (R Z2458 u44 44) u64 64),Z3644⟩,⟨Z402,Z1659,Z2767,Z3830⟩,⟨Z899,Z1905,(R u121 Z2938 121),Z4025⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),Z3335,Z4127⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1475 85),(R (R Z2563 u52 52) u58 58),Z3690⟩,⟨(R (R Z509 u76 76) u106 106),(R u42 Z1732 42),Z2803,Z3876⟩,⟨(R u27 Z941 27),Z1958,Z3105,Z4044⟩,⟨(R u85 Z1168 85),(R u108 Z2205 108),Z3449,(R Z4145 u124 124)⟩⟩,⟨⟨Z151,(R u78 Z1529 78),(R (R Z2619 u52 52) u59 59),Z3759⟩,⟨(R u78 Z722 78),Z1797,(R Z2858 u127 127),Z3906⟩,⟨(R (R Z1014 u28 28) u52 52),Z2017,(R Z3182 u64 64),Z4077⟩,⟨Z1205,(R u42 Z2340 42),Z3515,Z1205⟩⟩,⟨⟨(R u78 Z284 78),Z1606,Z2692,Z3787⟩,⟨Z797,Z1867,Z2909,Z4000⟩,⟨(R u85 Z1061 85),Z2045,Z3306,(R Z4097 u124 124)⟩,⟨Z1231,(R u63 Z2390 63),Z3577,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1340,(R u108 Z2474 108),Z3653⟩,⟨(R Z429 u11 11),(R u37 (R u1 Z1678 1) 37),Z2771,Z3858⟩,⟨Z905,(R u37 Z1909 37),(R u121 Z2943 121),Z4029⟩,⟨(R u85 Z1109 85),(R u42 Z2124 42),Z3351,Z4131⟩⟩,⟨⟨(R u1 Z91 1),Z1500,Z2580,Z3710⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1757,Z2812,Z3880⟩,⟨(R u27 Z954 27),(R u37 Z1962 37),(R u63 (R u57 Z3117 57) 63),Z4048⟩,⟨Z1187,(R (R u108 (R Z2274 u76 76) 108) u124 124),Z3488,Z4150⟩⟩,⟨⟨Z157,(R u78 Z1536 78),Z2644,Z3763⟩,⟨(R (R u15 Z748 15) u31 31),Z1811,Z2869,Z3913⟩,⟨Z1033,Z2023,Z3207,Z4084⟩,⟨Z1216,(R Z2353 u14 14),Z3524,Z1216⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1631 u28 28) u31 31) u64 64),(R u37 (R u21 Z2710 21) 37),Z3813⟩,⟨Z823,(R u37 Z1878 37),(R u57 Z2924 57),Z4007⟩,⟨(R u85 Z1068 85),Z2050,Z3317,Z4104⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u63 Z2399 63),Z3601,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1296,Z2435,Z3616⟩,⟨Z353,Z1651,(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4014⟩,⟨(R u21 Z1077 21),Z2056,Z3325,Z4109⟩⟩,⟨⟨Z61,(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),Z2511,Z3661⟩,⟨(R u42 (R u12 Z463 12) 42),Z1712,Z2791,Z3863⟩,⟨Z923,(R u101 Z1932 101),(R u121 Z3039 121),Z4036⟩,⟨(R u21 Z1133 21),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3408,Z4137⟩⟩,⟨⟨(R u65 Z117 65),Z1513,Z2592,Z3719⟩,⟨(R (R Z643 u5 5) u14 14),Z1771,(R u63 Z2824 63),Z3885⟩,⟨(R Z988 u91 91),(R u101 Z1985 101),(R Z3155 u127 127),Z4070⟩,⟨Z1196,(R u37 Z2287 37),Z3501,(R Z4157 u124 124)⟩⟩,⟨⟨Z164,Z1541,Z2677,Z3776⟩,⟨(R u15 (R u12 Z784 12) 15),(R Z1840 u44 44),(R (R Z2885 u52 52) u64 64),Z3984⟩,⟨Z1040,Z2031,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4089⟩,⟨Z1222,(R u78 Z2370 78),Z3564,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1312 u28 28) u58 58),Z2450,Z3620⟩,⟨Z373,Z1656,Z2764,Z3827⟩,⟨Z883,(R u101 Z1898 101),(R u121 Z2934 121),Z4021⟩,⟨(R u21 Z1083 21),(R u57 (R u42 Z2067 42) 57),Z3331,Z4124⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1452 21),Z2551,Z3668⟩,⟨(R u42 Z479 42),(R u42 Z1727 42),Z2796,Z3873⟩,⟨Z930,(R u101 Z1938 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4041⟩,⟨(R u85 Z1157 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3436,Z4142⟩⟩,⟨⟨(R u12 Z146 12),(R Z1524 u14 14),(R (R Z2615 u52 52) u59 59),Z3747⟩,⟨(R u78 Z708 78),Z1788,Z2839,Z3901⟩,⟨Z1001,(R u101 Z1998 101),(R (R Z3179 u58 58) u64 64),Z4074⟩,⟨Z1201,Z2329,Z3509,Z4163⟩⟩,⟨⟨Z183,(R u78 Z1545 78),Z2685,Z3783⟩,⟨(R u12 Z794 12),Z1845,Z2906,Z3992⟩,⟨(R u21 Z1050 21),Z2042,(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4093⟩,⟨Z1226,(R u63 Z2385 63),Z3572,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1337,(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨Z403,(R u37 (R u1 Z1666 1) 37),Z2768,Z3833⟩,⟨Z901,(R u37 Z1906 37),(R u121 Z2939 121),Z4026⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),Z3337,Z4128⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1487 85),(R (R Z2565 u52 52) u58 58),Z3696⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1735,Z2804,Z3877⟩,⟨(R u27 Z944 27),(R u37 Z1959 37),(R u63 (R u57 Z3106 57) 63),Z4045⟩,⟨(R u85 Z1169 85),Z2222,Z3460,Z4146⟩⟩,⟨⟨(R u12 Z152 12),Z1530,Z2641,Z3760⟩,⟨(R u78 Z723 78),Z1799,Z2859,Z3908⟩,⟨(R (R Z1015 u28 28) u52 52),Z2018,Z3188,Z4079⟩,⟨Z1206,(R u42 Z2341 42),Z3517,Z1206⟩⟩,⟨⟨(R u78 Z287 78),Z1620,(R Z2697 u124 124),Z3792⟩,⟨(R u78 Z817 78),(R u37 Z1873 37),Z2910,Z4001⟩,⟨(R u85 Z1062 85),Z2046,Z3310,(R Z4098 u124 124)⟩,⟨Z1235,(R u15 Z2391 15),Z3578,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u108 Z2479 108),Z3654⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1692 65) 101),Z2776,Z3859⟩,⟨Z906,(R u37 Z1910 37),(R u121 Z2945 121),Z4030⟩,⟨(R u85 Z1111 85),(R u42 Z2126 42),Z3380,Z4133⟩⟩,⟨⟨(R u1 Z92 1),Z1501,Z2588,Z3712⟩,⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R Z1760 u106 106),Z2813,Z3881⟩,⟨(R u27 Z956 27),(R u37 Z1969 37),(R u63 (R u57 Z3118 57) 63),Z4065⟩,⟨Z1189,(R (R u108 (R (R Z2275 u76 76) u106 106) 108) u124 124),Z3491,(R Z4151 u124 124)⟩⟩,⟨⟨(R u12 Z158 12),Z1537,Z2645,Z3764⟩,⟨(R (R u15 (R Z749 u11 11) 15) u31 31),Z1813,Z2875,Z3914⟩,⟨Z1035,Z2025,Z3208,Z4085⟩,⟨Z1217,Z2358,Z3525,Z1217⟩⟩,⟨⟨Z300,(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1879 37),(R u57 Z2925 57),Z4008⟩,⟨(R u85 Z1069 85),Z2051,Z3318,Z4105⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u63 (R u15 Z2401 15) 63),Z3603,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
